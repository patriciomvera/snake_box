import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2265268 : Store4 := (node (node (node (node (node (lf 17314234372) (lf 129754184654988) (lf 14832738501) (lf 3162371)) (node (lf 5570224147) (lf 34638441930791) (lf 119311441666201) (lf 3375413)) (node (lf 50031738724379) (lf 103916399665309) (lf 123710025162911) (lf 3318163)) (node (lf 53330676293657) (lf 4362543153) (lf 8523735087) (lf 123157516910646))) (node (node (lf 40134926016521) (lf 16040583343) (lf 14027399313) (lf 3547567)) (node (lf 29139004465157) (lf 35737953558581) (lf 14832853147) (lf 3522875)) (node (lf 85837127663781805736280084) (lf 9298023808194401697964) (lf 123710025179345) (lf 3539307)) (node (lf 7084274890716363292816) (lf 5704884293) (lf 974899) (lf 7084274890716363292816))) (node (node (lf 42334217805837) (lf 12953460911) (lf 121510330671253) (lf 3277079)) (node (lf 47832446984211) (lf 105016045559963) (lf 68725718491165) (lf 3375433)) (node (lf 1302559) (lf 69823216705591) (lf 1603340847951675428) (lf 3187075)) (node (lf 1384489) (lf 99135754527527676485877828) (lf 8523833403) (lf 1384489))) (node (node (lf 1140957193) (lf 1482805) (lf 1777753) (lf 3490079)) (node (lf 84628054252196339615170568) (lf 68723570860061) (lf 139103053717661) (lf 3342675)) (node (lf 14966579351) (lf 140200551866543) (lf 1941613) (lf 105563317338136)) (node (lf 32438747504683) (lf 8560262142083443753096) (lf 8523833439) (lf 32438747504683)))) (node (node (node (lf 4630585349) (lf 3288719399) (lf 14832738445) (lf 3252619)) (node (lf 15944596496403) (lf 65424633159703) (lf 123709622395033) (lf 3506485)) (node (lf 120407194837147) (lf 139100906021021) (lf 140202699579551) (lf 3391845)) (node (lf 106113677910169) (lf 106115691421857) (lf 16040960233) (lf 117660227125306))) (node (node (lf 9740205152083120300036) (lf 35737416622125) (lf 5704933395) (lf 3178765)) (node (lf 99516339658901) (lf 35737953558553) (lf 53332555817045) (lf 3408193)) (node (lf 103914386186381) (lf 1564735) (lf 123709622460577) (lf 3285391)) (node (lf 24741763391493) (lf 117111747322053) (lf 1666398940255895602) (lf 24741763391493))) (node (node (lf 112710479126669) (lf 12953460909) (lf 118761551593620) (lf 3424537)) (node (lf 100615985504407) (lf 12617998490) (lf 139103322218715) (lf 3539273)) (node (lf 4228112411) (lf 96114251522628260181950494) (lf 1612353544764571686) (lf 3416479)) (node (lf 57727649128457) (lf 114912455614661) (lf 8389615709) (lf 57727649128457))) (node (node (lf 5435957257) (lf 93089501971846011145191444) (lf 53332287348809) (lf 3408169)) (node (lf 84122774184073) (lf 35738221912093) (lf 1826911) (lf 3473749)) (node (lf 18144022470681) (lf 7084410014100092207262) (lf 8389501005) (lf 123155772080156)) (node (lf 1417261) (lf 1679437) (lf 115457101795695841518534718) (lf 1417261)))) (node (node (node (lf 4630683653) (lf 4228243499) (lf 53331750395977) (lf 3326211)) (node (lf 46731190509587) (lf 93696104703966975552176150) (lf 1794139) (lf 3424567)) (node (lf 119859250954395) (lf 106115557073053) (lf 53332690051105) (lf 3539301)) (node (lf 123705863938201) (lf 869299194305052832) (lf 15906513073) (lf 1736788))) (node (node (lf 110512261243017) (lf 35737416605713) (lf 1744981) (lf 3244303)) (node (lf 98966516727957) (lf 31339638497305) (lf 53332555767885) (lf 3178821)) (node (lf 121506840682637) (lf 69823350956091) (lf 1013431976446263456) (lf 3359091)) (node (lf 3557138469) (lf 5839069255) (lf 974903) (lf 3557138469))) (node (node (lf 112161729937549) (lf 11879653521) (lf 103367511432038939215151174) (lf 3244315)) (node (lf 100066162573463) (lf 35738222026797) (lf 123709890928845) (lf 3260747)) (node (lf 10805829787) (lf 140200686117051) (lf 860201) (lf 3539325)) (node (lf 89464347826477860678582280) (lf 114912455598217) (lf 16980476124) (lf 89464347826477860678582280))) (node (node (lf 10805715081) (lf 11363464594523139899412) (lf 53332287332377) (lf 3309867)) (node (lf 720660063086346376) (lf 68723570810925) (lf 69825364451415) (lf 3408215)) (node (lf 53330676293663) (lf 9371806279240076607646) (lf 13429788191944845393964) (lf 1409068)) (node (lf 59926403964965) (lf 7315497029) (lf 17114579134) (lf 59926403964965)))) (node (node (node (lf 22541666164741) (lf 7449600047) (lf 15101206733) (lf 3482023)) (node (lf 46731190542357) (lf 1556663) (lf 6376087579) (lf 3277113)) (node (lf 15944730714125) (lf 139100905971885) (lf 106389051217826615441096736) (lf 3506535)) (node (lf 106113677861009) (lf 5167980613) (lf 130857454665904) (lf 1835104))) (node (node (lf 109962438312073) (lf 106114751783085) (lf 12544200349672429731860) (lf 3358995)) (node (lf 47830433718291) (lf 94902964506261946789871642) (lf 53332555702301) (lf 3162439)) (node (lf 6936696433977169445004) (lf 69823350956079) (lf 195720318353444) (lf 3506547)) (node (lf 3154452519) (lf 1646665) (lf 8389615707) (lf 3154452519))) (node (node (lf 1433745) (lf 3557187603) (lf 122060287959238) (lf 3440925)) (node (lf 48930482233353) (lf 33539064504349) (lf 123709890863261) (lf 3457357)) (node (lf 10671579287) (lf 140200686117039) (lf 15638003880) (lf 3211649)) (node (lf 127555161366664) (lf 7969930299079227113608) (lf 139104060407996) (lf 127555161366664))) (node (node (lf 14027071633) (lf 12617949332) (lf 119311441764553) (lf 3359023)) (node (lf 972865490711117960) (lf 106115557187757) (lf 123710025195735) (lf 3359067)) (node (lf 35736342732817) (lf 4362592305) (lf 139104127393965) (lf 1474612)) (node (lf 90673421238059478307602444) (lf 14027432133) (lf 8523620417) (lf 90673421238059478307602444))))) (node (node (node (node (lf 872488965) (lf 1062952877965025420) (lf 15906480325) (lf 3187075)) (node (lf 5570256915) (lf 31339772698647) (lf 123709622493385) (lf 3391797)) (node (lf 32437673615379) (lf 139100906021045) (lf 140202833862815) (lf 3490145)) (node (lf 53330676293649) (lf 4362477601) (lf 1648386740300103726) (lf 1490998))) (node (node (lf 40134926082057) (lf 130854635831471) (lf 15101206673) (lf 3178761)) (node (lf 46731190509573) (lf 31339772813353) (lf 14967070875) (lf 3277119)) (node (lf 85837127663780156267462668) (lf 9298023808194401697948) (lf 123710025179297) (lf 3309933)) (node (lf 8265006124671624773784) (lf 46734412128261) (lf 1007699) (lf 8265006124671624773784))) (node (node (lf 9887797112474236461060) (lf 106114751766697) (lf 120960776315076) (lf 3326231)) (node (lf 47832447049751) (lf 104466222637210) (lf 105180088500219139439820828) (lf 3408201)) (node (lf 2214846487) (lf 69823216705583) (lf 7047012391) (lf 3219847)) (node (lf 22542605918217) (lf 99135754527523827993837576) (lf 8255266875) (lf 22542605918217))) (node (node (lf 3288473613) (lf 31339638579237) (lf 53332287348821) (lf 3522847)) (node (lf 84628054252200188107210760) (lf 35738221977645) (lf 139103053652125) (lf 3375445)) (node (lf 14966841503) (lf 140200551866527) (lf 8389501035) (lf 1245208)) (node (lf 58827831877675) (lf 181426532859980) (lf 8523735135) (lf 58827831877675)))) (node (node (node (lf 1409392645) (lf 4228259887) (lf 15906480269) (lf 3260675)) (node (lf 29138736029715) (lf 93694038668630720082395158) (lf 977398781112287384) (lf 3522869)) (node (lf 120409073885339) (lf 106115557138605) (lf 1008928926708973726) (lf 3424613)) (node (lf 123705863954585) (lf 869299194305052832) (lf 16040960209) (lf 1523770))) (node (node (lf 92919001391241) (lf 35737416622121) (lf 6107619411) (lf 3244301)) (node (lf 117108525703317) (lf 31339772715033) (lf 68725718605909) (lf 3440961)) (node (lf 121508719730843) (lf 35738356244535) (lf 1013431976714764496) (lf 3309935)) (node (lf 3020234789) (lf 13691846853) (lf 1040503) (lf 3020234789))) (node (node (lf 112711552868493) (lf 11879686289) (lf 120960574849172) (lf 3490073)) (node (lf 118208171548823) (lf 12752216218) (lf 123709890977949) (lf 3162443)) (node (lf 6375596059) (lf 106115691405495) (lf 1612353545167224870) (lf 3441021)) (node (lf 89464347826477860678582308) (lf 119311039013063) (lf 8389501021) (lf 89464347826477860678582308))) (node (node (lf 5436088337) (lf 11363464596172608782372) (lf 53332287348761) (lf 3424553)) (node (lf 119307280507029) (lf 68723839311917) (lf 69825498701915) (lf 3490133)) (node (lf 35736342749213) (lf 9371810785588751548590) (lf 8389500973) (lf 1277980)) (node (lf 26941055131685) (lf 5436448837) (lf 140203773386943) (lf 26941055131685)))) (node (node (node (lf 4630814725) (lf 7449468971) (lf 1513262256791060496) (lf 3350935)) (node (lf 46732801122323) (lf 93696104730989123407757334) (lf 6241869907) (lf 3473719)) (node (lf 119859250970779) (lf 139101174472877) (lf 6510338129) (lf 3359079)) (node (lf 106113677893777) (lf 106115624206496) (lf 130857723298000) (lf 1753174))) (node (node (lf 92369178460297) (lf 35737416572945) (lf 51132995624981) (lf 3260687)) (node (lf 116558702772373) (lf 35737953443865) (lf 68725987057749) (lf 3195205)) (node (lf 121508719763613) (lf 35738356211759) (lf 1013430876934635680) (lf 3391859)) (node (lf 3020201989) (lf 179226167279687) (lf 7986667575) (lf 3020201989))) (node (node (lf 112161730035853) (lf 12953460881) (lf 103367511432038939215151126) (lf 3277083)) (node (lf 117658348617879) (lf 35738222026781) (lf 139103322218709) (lf 3293515)) (node (lf 10805829783) (lf 106115691372719) (lf 7047028777) (lf 3359103)) (node (lf 89464347826477860678565896) (lf 128106595131529) (lf 16980476092) (lf 89464347826477860678565896))) (node (node (lf 11879456905) (lf 11363464596172608667668) (lf 48933972287513) (lf 3440941)) (node (lf 972865490711134356) (lf 68723570810909) (lf 52232909938719) (lf 3473751)) (node (lf 18143888220177) (lf 1581121) (lf 16980484301) (lf 100067638165556)) (node (lf 59926672416781) (lf 5167947789) (lf 140203706269886) (lf 59926672416781)))) (node (node (node (lf 40133852209157) (lf 91277957943850287122169894) (lf 14027432081) (lf 3490053)) (node (lf 29138736029701) (lf 12752183446) (lf 6107586587) (lf 3359035)) (node (lf 51129237069845) (lf 139100905971869) (lf 123710025212121) (lf 3539303)) (node (lf 123705863905425) (lf 5704851525) (lf 129757943038128) (lf 2064508))) (node (node (lf 1155085) (lf 11879702701) (lf 12544182333624451366932) (lf 3522835)) (node (lf 30238650343447) (lf 94905178124558541550665770) (lf 68725987057693) (lf 3211591)) (node (lf 8117414157133615939732) (lf 69823350956063) (lf 1603340847951675428) (lf 3539315)) (node (lf 3691323431) (lf 40136939708425) (lf 8389615675) (lf 3691323431))) (node (node (lf 1433759) (lf 3959873587) (lf 122060287959190) (lf 3490077)) (node (lf 84626873552489231146975240) (lf 68723570860085) (lf 139103322218653) (lf 3178833)) (node (lf 12819095707) (lf 140200686117023) (lf 7315742763) (lf 3244417)) (node (lf 15570641032) (lf 8560226109437932765320) (lf 139104060407996) (lf 15570641032))) (node (node (lf 7674638256168252833928) (lf 1482900) (lf 119311441764505) (lf 3178801)) (node (lf 1269787) (lf 106115557187741) (lf 140202833862875) (lf 3277149)) (node (lf 53330676293661) (lf 4362592289) (lf 138554371571884) (lf 102266795671606)) (node (lf 130304812884109) (lf 14832771277) (lf 8389402689) (lf 130304812884109))))) (node (node (node (node (lf 1409359877) (lf 1433647) (lf 13758931085) (lf 3195139)) (node (lf 82814444134824463330082835) (lf 34638307680295) (lf 123709622493337) (lf 3424565)) (node (lf 10404368998033204142098) (lf 103916399599773) (lf 140202699612375) (lf 3514795)) (node (lf 106113677910173) (lf 96716463925156082222497824) (lf 17114718383) (lf 138550679928886))) (node (node (lf 9740061028098951421956) (lf 1450033) (lf 5839167571) (lf 3211529)) (node (lf 46732801187861) (lf 31339772813337) (lf 122060556427418) (lf 3350935)) (node (lf 85837127663781805736230924) (lf 9298023808194401632412) (lf 123709890961617) (lf 3162479)) (node (lf 8265006124671490523280) (lf 5704818693) (lf 1007667) (lf 8265006124671490523280))) (node (node (lf 9887797121270329483268) (lf 11879686313) (lf 990910679573102740) (lf 3375385)) (node (lf 10256777031044749778962) (lf 12752224443) (lf 105181121531399715726917660) (lf 3457353)) (node (lf 4228128799) (lf 69823216705567) (lf 1612353545167503430) (lf 3375485)) (node (lf 26940786663433) (lf 99135754527527676485877768) (lf 8255135803) (lf 26940786663433))) (node (node (lf 5435957261) (lf 31339638579221) (lf 48934106603593) (lf 3260711)) (node (lf 84628054252200188107194376) (lf 35738221977629) (lf 8265136760400524181660) (lf 3391829)) (node (lf 8191210140627843104918) (lf 140200551833775) (lf 7315742765) (lf 94568469331996)) (node (lf 58827831894059) (lf 1794253) (lf 8523735103) (lf 58827831894059)))) (node (node (node (lf 4630618117) (lf 7449485359) (lf 8707854109071898083468) (lf 3285391)) (node (lf 46730922074131) (lf 93696104730989123407855654) (lf 1008925627905540248) (lf 3359031)) (node (lf 102265185861787) (lf 106115557138589) (lf 1144036915530088606) (lf 3457381)) (node (lf 123708011454623) (lf 106115624304816) (lf 16040960177) (lf 1572928))) (node (node (lf 110511187435657) (lf 35737416605737) (lf 5839151123) (lf 3162383)) (node (lf 117110136316053) (lf 35737953542185) (lf 51133398294557) (lf 3522881)) (node (lf 103914654638229) (lf 35738356244527) (lf 1013431976714764448) (lf 3342703)) (node (lf 3557105701) (lf 14228750533) (lf 8523800631) (lf 3557105701))) (node (node (lf 112711552966797) (lf 106114751733905) (lf 990910679573102740) (lf 3522841)) (node (lf 118209782161559) (lf 1548349) (lf 139103053766869) (lf 3195211)) (node (lf 4228112407) (lf 106115691405487) (lf 1908841) (lf 3473789)) (node (lf 89464347790445215167578120) (lf 128107668906183) (lf 14020088513050138345532) (lf 89464347790445215167578120))) (node (node (lf 9731940489) (lf 11363464596172608782356) (lf 48934106505241) (lf 3457321)) (node (lf 88520954929289) (lf 68723839311901) (lf 69825498701911) (lf 3539285)) (node (lf 35736342749209) (lf 9371810785588751548574) (lf 7315497005) (lf 1376296)) (node (lf 26941055131661) (lf 6241787981) (lf 17114710238) (lf 26941055131661)))) (node (node (node (lf 78582687194285503361908741) (lf 4228243495) (lf 123709085556937) (lf 3449251)) (node (lf 15944596496389) (lf 93696104730988573316399126) (lf 6241869851) (lf 3506487)) (node (lf 1286173) (lf 139101174472861) (lf 6510321753) (lf 3408231)) (node (lf 123705863938193) (lf 106115489988768) (lf 130857723297968) (lf 138552827412566))) (node (node (lf 109961364504713) (lf 11215841098488869093392) (lf 51133264076869) (lf 3293455)) (node (lf 1237015) (lf 11511025036863824265240) (lf 53332555767837) (lf 3227973)) (node (lf 121506572181645) (lf 35738356211743) (lf 7315431461) (lf 3424627)) (node (lf 3557072901) (lf 1638599) (lf 8523849851) (lf 3557072901))) (node (node (lf 148437157003280) (lf 3691421747) (lf 103367511405016791359471638) (lf 3326235)) (node (lf 117659959279767) (lf 68723839311931) (lf 123709890928797) (lf 3342667)) (node (lf 12819112095) (lf 106115691372703) (lf 7047028777) (lf 3383707)) (node (lf 11812544648) (lf 119311039013001) (lf 16980345020) (lf 11812544648))) (node (node (lf 14026940553) (lf 12617949332) (lf 53332287234073) (lf 3457325)) (node (lf 972861642219094152) (lf 68723570745373) (lf 69825364418591) (lf 3490135)) (node (lf 35736342732825) (lf 4362592317) (lf 16980484269) (lf 105565196386356)) (node (lf 90673421238059478307651620) (lf 7315496973) (lf 8523849825) (lf 90673421238059478307651620)))) (node (node (node (lf 22541666230281) (lf 12819243183) (lf 15101206729) (lf 3514795)) (node (lf 46730922074117) (lf 1499286) (lf 104576584825608357357961242) (lf 3391803)) (node (lf 51129237069837) (lf 139100905906333) (lf 123710025212113) (lf 3359083)) (node (lf 123708011454617) (lf 46734143692805) (lf 1007735) (lf 2080894))) (node (node (lf 24740957921293) (lf 106114751783081) (lf 12544200348022960848916) (lf 3211543)) (node (lf 47830836387863) (lf 94905178124558541550665754) (lf 68725718556749) (lf 3227975)) (node (lf 8117414157133615939724) (lf 34638576148527) (lf 195720049623076) (lf 3252619)) (node (lf 3691372583) (lf 57729259986953) (lf 8523833451) (lf 3691372583))) (node (node (lf 11678236816) (lf 3691405331) (lf 118761685827734) (lf 3522845)) (node (lf 84628054144109948558278664) (lf 33539064438813) (lf 139103053717709) (lf 3227987)) (node (lf 14966579355) (lf 105015911309487) (lf 7449960491) (lf 98966247473176)) (node (lf 127555161366664) (lf 8560262138234951729288) (lf 2089087) (lf 127555161366664))) (node (node (lf 1812111379) (lf 12617949332) (lf 123709622509769) (lf 3244337)) (node (lf 32437673631771) (lf 139101174472891) (lf 123710025195679) (lf 3211615)) (node (lf 35736342700049) (lf 4362575929) (lf 1957999) (lf 105565330604086)) (node (lf 103365905588364) (lf 15906513101) (lf 211114689265760) (lf 103365905588364))))) (node (node (node (node (lf 2483101701) (lf 3288719403) (lf 15906611405) (lf 3227907)) (node (lf 1220629) (lf 34638307581975) (lf 119311307448473) (lf 3473717)) (node (lf 102815008792731) (lf 139100906021037) (lf 140202699612319) (lf 3375461)) (node (lf 123705863954589) (lf 106115691421873) (lf 17047609518) (lf 139650191573046))) (node (node (lf 9740205143287027277828) (lf 26941189365801) (lf 6107603027) (lf 3227913)) (node (lf 46732801122309) (lf 35737953558569) (lf 1810525) (lf 3375425)) (node (lf 103914654638235) (lf 9298010295745849426076) (lf 123709890896033) (lf 3211631)) (node (lf 29140078370853) (lf 11953868503918762827780) (lf 679987) (lf 29140078370853))) (node (node (lf 95118293082253) (lf 106114751766673) (lf 120960776315028) (lf 3408153)) (node (lf 10256777044239291965458) (lf 104466222637210) (lf 123709890978005) (lf 3490121)) (node (lf 2080595991) (lf 69823216672815) (lf 1612353545167503398) (lf 3391869)) (node (lf 31338833174537) (lf 99135754527527676485861384) (lf 2072701) (lf 31338833174537))) (node (node (lf 3288473609) (lf 31339638464533) (lf 48934106603545) (lf 3375401)) (node (lf 88520954929301) (lf 68723839311925) (lf 9298154428528259072156) (lf 3424597)) (node (lf 1318945) (lf 140200551833759) (lf 68726792478765) (lf 100066027552796)) (node (lf 1342130966160048171) (lf 1786060) (lf 8523604031) (lf 1342130966160048171)))) (node (node (node (lf 2483200005) (lf 3154468903) (lf 1712209) (lf 3293443)) (node (lf 29139004465171) (lf 93696104730989123407855638) (lf 1008925627771322520) (lf 3408183)) (node (lf 119857371906203) (lf 139101174472885) (lf 1843297) (lf 3506533)) (node (lf 106113677893785) (lf 106115624304800) (lf 16040927409) (lf 1638472))) (node (node (lf 110512261177481) (lf 26941055115281) (lf 12470404365078758055954) (lf 3211535)) (node (lf 117110136348821) (lf 35737953542169) (lf 68725718605853) (lf 3547567)) (node (lf 121506840682645) (lf 35738356244511) (lf 1013431976714698912) (lf 3482023)) (node (lf 2751766533) (lf 1630279) (lf 974935) (lf 2751766533))) (node (node (lf 112160656195725) (lf 12953460905) (lf 1761367) (lf 3195163)) (node (lf 118209782210711) (lf 35738222026805) (lf 139103053766813) (lf 3244363)) (node (lf 86441664369572614550798358) (lf 106115691405471) (lf 860233) (lf 3506557)) (node (lf 89464347826474012186542088) (lf 128106595147913) (lf 139104127525053) (lf 89464347826474012186542088))) (node (node (lf 10805715085) (lf 11363446580124630417428) (lf 53332287332425) (lf 3522857)) (node (lf 88520954912905) (lf 33538661785629) (lf 53332690001951) (lf 3359063)) (node (lf 53328528793625) (lf 9371810785588751483038) (lf 68726792233005) (lf 100067101294636)) (node (lf 59926672416811) (lf 6241755205) (lf 17114710206) (lf 59926672416811)))) (node (node (node (lf 1122313) (lf 7449468967) (lf 14027432137) (lf 3457285)) (node (lf 29139004497941) (lf 12752183446) (lf 8255168603) (lf 3522871)) (node (lf 18143888236557) (lf 103915996946589) (lf 6510321697) (lf 3457383)) (node (lf 123708011454621) (lf 1613893) (lf 130857723101360) (lf 139652339056726))) (node (node (lf 109962438246537) (lf 11215908654132681342992) (lf 12544200349672429731908) (lf 3326223)) (node (lf 30238247673875) (lf 1531963) (lf 68725987057741) (lf 3260741)) (node (lf 121508719730837) (lf 69823350956087) (lf 195720318353476) (lf 3473779)) (node (lf 30239724216359) (lf 1753287) (lf 8389615723) (lf 30239724216359))) (node (node (lf 1302673) (lf 3959857203) (lf 103367511432038939215052822) (lf 3391773)) (node (lf 1253401) (lf 33539064504365) (lf 139103322218701) (lf 3440973)) (node (lf 14966595743) (lf 140200686117047) (lf 15638012073) (lf 3473791)) (node (lf 15570698409) (lf 8560262142083443769540) (lf 139104060407996) (lf 15570698409))) (node (node (lf 11879587985) (lf 1540277) (lf 123709622509781) (lf 3522861)) (node (lf 972865490711134344) (lf 106115557187765) (lf 12913288357932669026334) (lf 3539287)) (node (lf 53328528777241) (lf 4362592313) (lf 15906480301) (lf 117659824472116)) (node (lf 90673421238057828838834188) (lf 100344827939109294114897932) (lf 8523849793) (lf 90673421238057828838834188)))) (node (node (node (lf 40133852274697) (lf 16040468655) (lf 123709085524113) (lf 3522821)) (node (lf 46732801155093) (lf 12752183446) (lf 14967087323) (lf 3440955)) (node (lf 85835946946058649289785356) (lf 7084401006900703232156) (lf 123710025212065) (lf 3506539)) (node (lf 123708011454609) (lf 4899512325) (lf 974931) (lf 123708011454609))) (node (node (lf 24740957888517) (lf 11879702697) (lf 12544200349672429617172) (lf 3227927)) (node (lf 47832447000599) (lf 94905178115550791936065562) (lf 68725718556701) (lf 3342663)) (node (lf 8117414157133615890572) (lf 34638576148511) (lf 195720318058532) (lf 3449251)) (node (lf 1324087980348211239) (lf 57729259970569) (lf 8523833435) (lf 1324087980348211239))) (node (node (lf 1187857) (lf 3959840787) (lf 122060220711062) (lf 3440927)) (node (lf 84628054252200188107210772) (lf 68723570860077) (lf 121510330736797) (lf 3277139)) (node (lf 12819095703) (lf 140200551866551) (lf 13355992209000642732074) (lf 100065759117336)) (node (lf 127555161366664) (lf 8560262142083443769480) (lf 8523833455) (lf 127555161366664))) (node (node (lf 1812127763) (lf 1499191) (lf 123709622509721) (lf 3309873)) (node (lf 32437539397651) (lf 103916399665325) (lf 140202833862871) (lf 3277151)) (node (lf 53328528744465) (lf 4362575921) (lf 8523735147) (lf 117659958689846)) (node (lf 129754989985965) (lf 14027432077) (lf 211114689036352) (lf 129754989985965))))))
set_option maxRecDepth 524288 in
private def p2265268 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f543f6c68106db1d543f6436b86da016c1b54951819e0a6a4a7c49f0be12106420826c929b1b8c389c7550e2615124a5c03101f125261fd84070b2d18ce3948632928f095445c47db8aee165a398c7550e621f6a4a2c1670721139e08a84e69287109421c47ef8fde24a24a0c59b127f101c1f3493d82be017249dc49f08b124e61aa835300b924de17d8766926b0ca445c47c191ee1f02499c2550fc524c627f8458925f093441f492d86ca0d9c02e492b819a03da494c02b00f52486490853e924f0d9c492c0c90535248e2d0859f122124861cb83e0923f094448ec02f03b9246e12b82db04e118063a0860100011ad639e86b4923300c40ee4917816e0382313c73d0c4d24562b985d081df01c40778032922701c40778034922309b43f98438921f1384225490d812e240a36ac6d507c5242e136868301b52426238809f1205241e17f827c920b154445b88d70a71240e07289018d0609b247fc257059e09b247ec255052123ee12b832b11c923e626684a491ef16942e6864d0a7123d625984388f930aa4195825b070a1f2447248f38b4610e2478c255115d23be05d80b70f8523b60d688eb84aa09ba3eac2db0fa923a6157827291cf0e6c29b48418b4e10e2336c8410cd9224e2e688930871239605f85b3051d0b0e08382c291c70ec42a44851848e08e402e470d8a6e1936428870c8c931cfc32446218c421932317c62f00a9238634180e491bf0ec42a248dd815a09e246dc3290725186630c866c8cd71cfc33546cf8d9e0f8a46cc5650f591fd6247845c8dcb1fd437248d78e1219a246ac4250b5e10ec3ed86e30eaa1cc2469c0cd08b9144628880de91a311c40c080de919f0294466c4b5119311bc46448cb89d2146241cc39b107123261cd843e918f033414d48c5813e10ea461c1b1113214da076c0ed03a923062ab859a8da31bec306c3e30c1a1b4245fc1b7067a0a32325c7050c9522f630c870d0a711fc60c587f09177033414e48b98b6206ec14648b78aa206ec0e548b58376154c0e748b3899a112a458c09f04e51bbe3aa86ee915f0bc413546a3833209341c9434980aa0d2431987290d4522b60ab807700b922ae27c852a915313e422c48a78f8e1d12452c25304820172451c57307cd1b2e03b821f00b9180e30186cb07c5228612b82cf04d5227e147828d018206f43e141a582b604320d1c1a300ae0692034c3c300d20f0244ec09f08e609b42d3843a9137170415d48998f7a09aa44bc1ad0ef122562c2823f0b31224e3a586e78e7e1b9a448c5ad06820a3a366c6cd07c5223e17f82c6911b0d74162465b8ac2174230ec61d0cb52166167885891170d841b1805c911313fc2f8434f8aae217a1a6c34d069d05460a882c8910f02a413c488589c2220e18485d491030d84162487f89b621f618d85d490f7216c1d648798bf61e6a43bc4150a6521d62708873862a1752438c4db032221be20e84890a6521b61ac835b00b921ae1a5829a90d31fcc21d486786be0a6a432c4e1088d218e3f9827090c30c4c2ea46578e92195a2edc3190aea176a42fc2450aea166a42ec52b0a66055c0d0485b880610042e8485986560e1242bc23f00b9215612281de90a70d5c14d48518e5e1d32427c0b304f521361ab85ee909709bc424c7bd0a790d3e1a7805c908f1c3439786e8908b08740aa805c90870d4c14b48418c321a1a32ec6210cb919d63978674907f08f402e47098e921c2240cc56b103120f6189883690770bcc25d81249073109421d48378aea174a41ac4ff08b520ce2b0853e90630bcc25f85cc905f100c2cd482d8c7a193e3a1864e9057090c0ea4827894e110a134c2e5104e09a4414c7a70d51209e1728384904b0c2c13b4823863209da410c41d07bd207e2438790903b1074299481983f2206429d481b83f214fc40cc6730e171cfc3854817861e1752226c0ad089920562408792902713fc2f64811849e1662332c7290cc9203e19587ca8ccf1f1c333415d82ba043a406c4010755202e06f868d8d1a1d54322480980aa0f8c31787430d99201e14c829d02be034a402c3970891200e26a8446900313842ea47ff865213a42f847fd89a6111a381c7050e051fee16682768d2f188434b47538eaa1d4a3fcc15901a11fde08584a48d231cfc348468b8c421a2a341c6830feb1d2432347f38dd61a223f8c19b00b91fbe20480528fdb1cc42d447eb849e06241c947e980aa00a431687410c451f9e057827c8fcb0c0413e46378d7e184e02a86130c6d1f8e0d3826a8fc30bc43efc1b104d51ed63da84388fbb06b413547db884a16a23ecc2570b9a09b43ebc6150e951bae30e86ea8fab095c13647478e921d1a3e9c4230a5d1f4608684a48f9f16c40d581bb0a72151c38387cd8eaa1c4a3e5c5b1054e08b40dd8385051a1f2635387c78eaa1a323e2c125024200fc07f80fd0f87000402a86050e8618ba304c1250242011407f862b0c0f000430486068f8309ac3dfc5390f7b1a1c3ddc72f0e191ee612a826c8f6f0e14356c6210d591ed635487b38e921b923d8c05700b20da23d7c3a10f5b00041f186070e7a1b3a3d5c4d30ba11a1618785d28c2b185434247a9884609442cc46118002184c30847a78e921a0a33dc055046a18b43a0867a8f4b06540c3805c8f4716142f747a18376151a3cfc2a10ef11d7615082a90eb9) (ReplayFast.packedGroup 6 0x134c2238443010e0e5c4248272946f15d43d54a35841a08242a34a33835a1502518c4e30ae61762516c193145928be12781d6945b061402e4a2b883a1662514c18f0729289e1ab838f071a28343654a2582121292511c709137928860cb8394942b16c405f846d0762285422a85a70522287e4e88548942b16c450a86f2943b169c22a4a1b8ac61eb250cc08d013a181250bc0890c0d25d629b89750781285636e854894271b7437449c589d22712508c08704f5283e157809702ea2384474471791d209ac04d8716941b054c14d46038736180a505c397089526de4db83c6904f0e5c4134a09810e111a503c0ad04f5279e4f38456940b15443d045358dae0db434586e30e8a09c421e85350b99280e04384489017202c38049ff88ba27fc22c4a018af217624ffc16101a127f6212845093f7133422349f98632174a4fbc7130e0d087e2cd8593043e161a4bbc1ad12ed070e2a781c29203240406f47dd84aa1f724fac4070ba926c64d889b483871bc437987090d8a1b7429e83c3038615224d8c4a70ba923263f988c8907f27d44d88939030a20fc1c649f5832627ce126839493e306b429e49ef813e1c924f6c537108f211c21b49eb836209ca301c09f0c051b960ba84390dca037a4b8c45312e2037a4f4c17701bd279e36f871893cb1aac1c2480d901a111a42dc85b075527164e285ec93c71b4c3a549d78fe609b2009c181055e2422003c09b000e039432387a70f6609bc00988c4937306d41374007800e00244eb46a591ca26e4352485784a2215a4f0c01b0f85277e17283370e49277612a8337051d276e17f8276913b1e9c3d9889c93b30e5c1ec46038562180a4ebc86904dd180e0d686028c6f151c2a281b90c6e0eca4eac41d07c1274e055844693a31b7434949cf8756110a4e6c5650e6d272e215842d0f5913ce36784f30c35272605e80b90f85271e12e86048fb7092c20d87da938b15f42a249c38fc6069c3438619116927061248311072126fe124830b072926f62b5873693770e6c2aa853693731b7c34a49b78d8a1ba24dac467128526ce07e8169024126c649c838e91eb11c447a49af867e0cf430d449d820212724d6c74b0dce10fa4d5c74b0dce10da4d4c4290875269e1048236917f096c45f49a184b602ec4d049a58e1219fe1d281af0a7908de02a867f046d1c8e1f187228da3109c21b44c38da2130a4c4c39513120e3a0dbc28d036e0a3a4d1c17d0c35006600c81af03a5268619f828e933f0d5c14c499d845e074a4cdc4190a5d266620e852e932f08941c8499584ae1cfa4c9c1150165264637d84c491ff1b3437dc43907de10ea262c60d0df61312275c09f11fd127621384a909d612723abc7570dba15124c7c1b50a792636424827093170c4c4c1498986aa22924c3c427095210e24c2c03b00f518a62be85ee8c0714f4388870f0d161bac13785a71189010e0fc81f50086078c301862893070e541c7835510a1260605a829e8c571ad4315497f8c32074a4bec66d03a525ee18e85d492f30c742ec46bd8d7a1c5c1d9826f0a8a0cee36e868686730ce419d861a92ef154429c496d92da0f0a4bac7090d8525ce388853c8ed306040ba876892e31bbc322496f88e2026425a843892db1b0c384853c838f071c1e1496b863602ca4b4c5b1037615442a44511817e109423886810d121bbc32586eb0d4a144421c4967873614f24b2c01d02fe03924b1c019039d203e2be87ce8c5b10a405b862c8eab08bc01e81f88e930b342ea4743885210e23a0c5c305751cfe04f826c8e7b1574000c0010ce2079a089c113027906de0db88ee8e770ca42f8473983c21f0a39bc1ab0a710e761ce843e8e6b06ac0e947338b5a0a32397c4fb09491ca61a582f907162494428472584aa1c0413687218f4e1a3a38fc35f05951c76016842100f51c5e12c86068e0b101c201844a85870d34161805c8e03095414746f984aa0a3237ac6070ad21b3a370c25b101d1a962d989628cab1a9432a46438d4a190a1f1c70107c50156380805480031c04000460b8e52182a35bc7290d6d10be39e842e8c7f1cf431f46bd8e7a1af2366c7430d9918163a186048d671d0c359461f8e82187a35cc7410e491abe3a086b8829f1abc0a740858d5e021200ac6af002919be357866e8cef1abc33b46d38e7e1b4a33cc7490cf11a763a4869c8c631c14318460f8e0a183a36fc7050de91b1e38286c68c731cbc31c46178e5e185a36ec72f0e2d1b1639786c48cc71d54331449d8eaa127210dc755043518b63aa862c8b531cdc2d446d98e7216a236bc73b0b511b4e39a85a88cf31ccc2d4455f8e3e157a331c71d0abd1986390855e893b1be424e442f8dba10ba32fc6e1085d18ee36f842e87ef1b5c1fb46398db20fda1f1c6d307c5086e33c821a829f198c0a746358cbe053a318c661029d021631d80848c5b18e404240558c6a015230fc62d00a9186e3188054802b187c00a46178c2e0052307c61b0029000630780008c17182c000489f8b5e227a3e2c2dd0f89203e168880e8f9f15443e7496388ce258a42cc2a110b1247e2ab891e9123096c4484963884a02fc22946338c660152302c605000125860dd81ce92bf02d422e46a18d5e1a824aec2bd0d021a6e3aa869a908b01dc422495b89f617c24acc4ff083a255e23e852a92ab092c11d805c92a7)) (q (ReplayFast.packedGroup 6 0x9bc34486eb0c061e3c2cf874312af129c20e85af0f2613fc4ab4abd8b42134c55e87ab04d6158434387bb0a7214fc2aa83970f1e120c221474995c609842cf85a10eda1e343cc879108e2060404f85fb0f36225c13786890c2a192c37586ab11a225bc3a180b50ed6129c573874912f61dc4116838506520a5a573c5b10f052b8e571878d15cb21e43cc4ae38eda2b8c2e3843104c216843c687990f1e225c0118475141e2afc55e8ad295c71db456f884b88f2098444b855110b6212a570c4cd07cd2b7e2d7879295bb16ac3ce4adb925a17c42f7850915b3161402e4a27876a1162486c5a112192136513884c95af1fcc55d48bd8d0e158445e4ad5829a038a3cbc5af0f2d2b4e32d895c957711cc55d43bf877e14e2568c4cd02dd2b3e269816e959b16c42d7877e934f0c744004965829a0d22468c09f055e2342432c087012e21943b5485b899a05fe26e83e682df216c221414382fe038c0b787c281c3155401182b10b4209bc34486870c9618643dd896501c203940e981cf137a050c4d3484b8b42110c2238087072e212a565c4cb0fed2b263b584a710e52b1e16d82f305e22b163c5876b158701343b8482d80fe041441680c6958311cc3c7466d8b4219b40e94abf8f221dac270879a8c7f18fc0634abd859a0b9c172879b10021daa55dc39b11892ae617e82c68c23022c04d8610956f02b407c803110192ad605f89ee956700d40ea4627876211421f6c3ed1011043e08a810e804f189c01348878636221a486c17712192ac60d3827294f7136c53d4aaf804e189c30d4aad88ee11623f2c0af0fc920162438804851706ec145473384b61cca555c47b08b12aa61a5838e954b0a8c4824a79835a0a8c0e749478546251a530c1750f91288611681a703e924ce151893284bb097405b829093eb06b44bb87bd114125760d6889912ed0a4e12a82a104d50a2e14985a105151a0e15187828c471a0c06f43398b560ab40e98019003a1af419c4305855a0cdc18246018c02188a333c09f0ec50c1645b8667128d013618282c5009a25740ad895492bb0c14164475f84aa2392026c04d060a07f2026c75f009a0f9a3c3c9f50ba51cce1a087328f031a0c139475f860a042c1644743813e10e209cc08d0e8504be09c8197145a04bc3c085d50ebe1e121fec59907fa165201cc03900f504e609c824907291dbe16f81b112b904e63b781388e57042c09e43ff896610fa09cc13907290b0e12b8a5e827329843c3812f114a0e3c0ad8163027a014420583ff14f214bc1618784825f04bc39584d9032e2884452824904a604e41c74a2194421cae395878714c32984552818511491cae1618aa882ff05fc00e80e280ab01543954aa5872a0e3c129886c8273056c028813894cf15ac533476f84a60e523afc5f50ebe1e1a161c5f50f0104be13b8aa5025e090412982c30ef61dbc554ca9f0f091dbe3b9876f010e129c553c2f10ad606c4551412f825e0e52551c5bb15452a9609a824903f92a8e48d87d70b992a8608582c6953f28c454ec4cf07cd24f61ca838f043a01cc49e49e58c661904063471785ce1c5a346c68d051d19ae33589e48e6b155439a45498aa215224eec5ad13b915262d881bb11da0cec2a44a9b8aee0f9a54cc4b5014a10942318910952f13342e846e581321b924e1c2a3138527be15289ee93bf0a844ef47dd85461f72275c2af09d518b6046862c836f0aac0db49c384aa270a548c5af1521279e23689e690170a9440547a18b621e824efc5ad13bd1c4e2d78712941f0b9450742c385f60b0a506c367141923b615188ec893b171424e462d84ba18b2542c2ab1509239e2a788e68e5f131c3974a7f94fe1db254ac48913a92a4e4728a138d2e1b5a372c4bf0dc919b6336826a887710941d8846507361524509843a952311941d884250a9e0e6c29e87070e1e1bbc36386eb08aa0f0c21d80b5002e021c07a4a8f8cde072a546c36d0e0d27a605f846b13d12a2e32685cc95130c0c2ea4a8583762a12543c0570056035407b498f873e263a542c55314292406236890080ef108c298852b00ee2502541c54f0a7111a6230847508d21d8c469879295030e6c21d43cd88be0f3422d4a7f85621de253ec34b053129ee18485d8936f26dc21b4a79862a138c2eb483f862a20fa53bc779054a1e0a53ac099119929ce114865294e3153c2a44a6f83c6198a536c7470b9929ae377845091c7153c4714a69850615223bac399073e1eb23b0c29d02be0a623aec7750eba1d82533c39b0e1929961af85ee94c7115436cc6df0db129861ca838d06b228b250fc425097e026444942958b62287c14a49e78b620ec405f89e70a891c3638685cc94bf0bc40d88270949b132c252480d901a112238fca4d0e3d29761b2829894b70ec41e0415382a6034a52cc7cd0a95295e18182c694ab1c2c29f4a5388060eb23afc3590f451d763ae875e94a30c5c13a477594a21dd43be4a51855e29423bac775054a1d82528c75d0ee5194e3198653101204142e182bc949f0c0c187878b06621e32526c15901a5079636781e50c35292e23b87fc949300dc07b4a478e1614e2522c4bf1369180e23985550c05290e23b84d3139d257612b85bb12ba22ba520c2dd05792076241881c8fcf0c5c3f34a3f819a11ec22e4a3d8c021ac41d34a3b8a7a14e41f883a69473) (q (ReplayFast.packedGroup 6 0xe6c29e87070e1e1f3436381c715222c7645d879296370dcc5884a958062155c20e8a9514a6087a58cc8e703e214f258bc42508ca29a258ac46108fe1e4c2128a6896271d2c38588e696230a9c3b6426388ca0e6c548826704c62352587c4890fe203cc07c80c90b392c362e08b0b8f162c261818b078baa174c26488a2960b11fc46941c788c211fc3c983b1038e238a410c55710412c0e3c78a3b8062155c51d81de9603109423286268877153c21d4aff8eda2bf6156877895f7154439b417d82fa18ba57cc25b0f152bde159876295eb195c3234991932223ca579c76110ae0752578c22d0e692b9e18d898494af0c0c52b85d50f0e12841f34215842a151a0ecc01703b120a6157822d034e0e1441488e88e57109c2148104899f133c3954ae3874210fa528c0a914a1275e04989d713512b86424829294d30ec42a7867914c61c545344ac9860e1752434c0a7074a21a45644add814e0e9456487f3087d2b2605389b89353024c4d44ac7844a0762491c30912450316212842901891c8e0dd87328ae31c8c2b84ac38376238a55ec0a50f710a9e3c682a70f05248e0858922953f16ec3f64a9b88c61e42525c54f0f1d28ee42b80c9053928ae2ab8a2a8fdb095c3f6480d815a2032515c42107bd28860a68452941b15444de49f1860609da4d3c6d30d3d211e1cd88470a791fb63f688a0930b2a7c2ea41c38736070a420c7a70f6621024abc5c104ae0db24a8c3b508bd250e1718a209247133c09d490f896a02944a1490d8b760db247ac16b02f2186a461c39b0e1227c243bc05702aa00dc078486b8ba61e6a2a0c64d0a812196172827288bb0754074845c909b0f0c0348024909706640c4805c906f03344354045808a2b9a416ca9b0ee11fde28285ec8feb17643b54797906e1dc23a4c3070ba505fe2e88a9702fd0116022876311762b7a365c05d125a25422d0c92d0531167e2be84e90be51676016805c895317dc3cd426f8f3a02c63c680778bf21e62025c5ab0f2d0116022826114ee16ac3ce82af133e1e32022c045009609ba022c26f0b561e7456f84ff095201142cf859d0b4202c43cd80770f221cfc34486150dd61d2c55d878f08fa155c20e852b094e17342b0856b0b36163e122877080ef163c2d8878304de16ac3ce8adf09fe0114218847715c6116c06785850aae107402e8077098e14aa2c7c5b10f0609bc2d5879d15be13fc25480450b3e168436587910e7e1a243758abb0f1e155c2c746cb8b621e0c13785ab0f3a2b7c27f8045086211dc571845b019e215c2ab8a2a816316c43c1826f0b561e7456f84ff0952035c130859f0b4202c44448791125a1cfc34486eb15761e3c23e841f15d518ae4ad83e68b1f17cc3d4892c895319b43c6426f84de2b7402287990f22027c23885b10f0612a43c6862b124612cc25a879b107e1daa254c5b10f062b7c2278add04de1e4404f879908e216742d0866d0e7e248c3408689096a12a434d864b11a2163c194835f0f160af40a3882c8b1f1e6413787910b422b742d887830cda1cfc344864b11a202d456f80d70b1e0ed43fa458f808a17ec3cd8adb04a210842ab85f10b1e166a336c2e505c60b3c562462b859a21322ecc4cf09c60f9a137cadd04de16c44cf87828b1f141445145198f7a14fa1d4c3a907cd09be3c687990bf61e342188add0b421e6c2d885af0f061e4c1378adb0b1e1e3c2a78519010e025c3b58abf121e269c2e883970ee2158446145198f321e6c56e85af0f2610c43c6826f0b621e0c56d858f0f1e11d41da804504a2060406b85a104da240c34480170c96187438180df016a117c2748505114617442538abf09c2146409281a3081e26122c7c04504a2168423c8557005e1084432859b07c2217c1368561072e1dc434381b109bf1eec29f426f8f360b3417282e3059e1dac55f87710f1617642bc83e70a0a1fda022c0450ed9050e4448792826313442418876808b0114098804b80962b72070c47d0a61012e2d78793111216c41ab8782808b1e640228471013e04c4130859f0b42225c13786890dd623d44b7874315921e6a022c79902620dcc130879115be01143c7802308ea012c3cd88970aaa038404d809701161dac2d5879d00961e6c2d084df04d619b434486870c9618640e78209028602d414488530f05137e16d82f10b1d012e09982cd062a24343b54045826216ac3ce85b10f060d5c3c8884b0aa2098444b879b0772168456d8ac70be2017c210895d04d614141f385610ad215ac344868707521dc430e87bb009614f420684df0ed6025c0bb883b001a01143158a3a8b1f2b0c3c541338baa1e1c57040b189fe11dc2698a4b0baa14b409680b082631d2456e80d704c216742d0878d157a1e6c173895708c22bc439f846708e618543c9878f0e9613fc20e852b0a62129c2d885cd0f06158450686cb0ad61dc440988890b1e0d7c0988323034201bc1014131826604c410146cb8b361b2c2c949578f1a2af43cd82e70eda1d2456e8af1013e180c49189570f1d2bc63a48add15c61e44241841d0b5e1e4c27f852b15df134426383e695db15443b64ae38f220ed42d78aad8f2613fc5564abd8f1a1db43a48add04c2225c55e87910c061e3c571846108ce1e4c27f841d15d714ac26b8ae989920f9a571c5a104c21db444b87490f1a2b7455e8791013e) (ReplayFast.packedGroup 6 0x1de43e3895f110d070e1b9826f02f21e44244847f0f1e1e4c2a7806882f30b3c17182e50f161dc43b5857514f501a61cd8ae1095a06c405287710ed615d41bb40258ec6009c51d80250ec6009c0e080a30f221de43c783b50a9e0e6c4698793152211941d88179036a1b04371884d13521802012c763004e070405187910ef217741b9826f08c2122423f878f0f26153c1cd83b102f21b043718707078601a44d4898f0c0200920bcc3b1008a071a013c0a30ef21db40138783066e0b541bf8304804f1d8c0518779008a17741b9826f0f221db40d681c30aa2032c2fb879b0cda0f0434086870c2a1a6c30c87bb0d5619fc4bb853d0ac20e5c1d0839b0f1e13c44388763019a1dac2b080a30ef201143cd80cb004e07a43a4878b0662170412b82bd057604042ad8570804f1dac3b8822d03a6072c0dc829f06520e140bc802711e913c60518779008a17741b9826f0f2210740658793076e10941ec801703a608b43b883ed0f160df618385d706fa2ba21f6c5c10fd90f0645082730f16021c052876b032229ec49188a283871544230848908fe1e3c3c983b1073610940e1853d108e25cc383870f09e213d43e686c711c615141e08069037215fc1f643a38aa206b416a8a390f090b563ee8721128d086e50988b8842f281c3c840a384c2028c2fb87630f221e6c05685dd06e609bc24287fc814716ac56187790bee1e6c03b8b0706321dc4181878b06361dac1668b0d0ec609942ee843101461e0c12d821b0eda2a543c7854f0736085c34788910e6606f416a869f0e161b4c29e88e7084e10a40d9856d11b10b5610b86a904ca226c15e80ff01fa0b541c2817911ea0e8c0d9860685ab08c40f7863311ce190438380c506d9086e58383030f16096c18c877106361dac1668b0d045a22e4370868f0d261a7430c889b057a078407f88f50c0e06a445b40a38bee1e6c051876d11762c0c3c9854f08ca0ec40b587b314220e020b5c7150de215142f189fc814701dc58383190ee217740d5855106061e2c13280a30a7a27341cd878f083a12244378b0f04362bac45d805b04be1434248816a84372c1c18c87710aa22734586821b0d3e1b4c213842902d5028e58383190ee208b416687070e22028c3db421b960e0c643b883030f160c6c3b582cd161a226c15e81e301fe04040b5c551035614f433f87ae81472c1c181878b06321dc4116821b0d360c6c3b582cd161a05ac0bc855103560e8c2d3825f0145086e0f081b90b02086a051c1ab0c36181c05183a5007e19fc40d870f0ada159437582d510110e8e44d82bd03c2078c07f8101022e18bc3028809074615b440d4ac58ad214da561c7790bc317842544ab593b61dc2552c54d0a8927960a3807f13c91a36154868d0b7d098e131827a954711f41da4a9f8b3a0f62549c0a505ca1ee2534c309060e1d9200ac095002929860228a9e908f153c4234a058b622812487c463121d0ce62a883388d7b011435e42178a9e085a2dec5b50b7928ae2d78a68918715544614535808a14d2500c5b3152500561cf801490530b8c41447ed808a1fb238bc2af0e2d21de0af887693eb0ab44fa4305835a0c12405c04510151c96022872493af0c744c2425984b2275a4f7c5b3158527762d98ab493470b4c5304991835a2a924bfc2db154525e602289ee899f0c2426749738b5e2c024b5c02f1455238e2d788e2929b0bfc0ff491d861a09da443c2a113b91c0602287008df3011437c4839861e09da410c30b04e91cfe20283aa8d331dc441187788ccb096413645e1949e09da2dfc1750132037a2dec5bd0b7e168c4c845df9302038a07ac2eb01e916a62ba8748895b11943dc87f3107111761cd897482fb05b40be443b84aa1cfa1c0c46510710df626b8a0086ef136c4bc436b87362b8216ac4ad08790ad6343838312fd099e0b689a283a3008c0e840b384f62c1c18d843101ae02ca132c0cb055e1de4254826504f5005601f81b3003600544b9426581ae10c4131c96b04ed08fe48e805c81eb0b541768ac48197032c07a878304f61e7a10bc39b0d3a1c2458c82ba819703d43c185f70f361e7c58d876304ee0c0c3c5825b063217741b9836b110e01dc5868431152a1e3c1da8b17162a032c3c941bf91460f9c088c4d70ba1032e4548111019608fc22e40cb8fe206fc065850102c906fe3f8885700ba108c3f7853281eb01dc1c0837d06ee17dc3cd81bf15fe1d8c13180f5042e1e3a07ac4890062208407a80cd076d085e03b838106fa0ddc2fb879b037e1de43b183b90a9e0e6c10b83b504ce099429e87070f761bbc15a8b050f250ad62128b010bc216a2131c08700ee0e041be83770bee1e6c0df8aff0ec62c0c10bc07707020df41bb85f70f3606fc3bc87630772153c1da821711a61e4c1d8826308ca20e42ef894c842f1d8c03b846108fe1e4c1d888390dc6071e37787cd1602178c2a241bf84fe1d8c13081c703820ad434c866511761e4c0e0827f1606153c13d84650762021c41c843b0dc606fc3e682170a89071e3b68b0706061e2c4118771110e1dac58685dd038e15440d5878f0912107457584e910de22ec587879300b610942868491099217442b087370e0e1c443a9836d0cee17a412f81f90afe00fc02087ac90df22ec244841d15d6177414e876101ce1434264886e838f208c3b881ab0aa2)))) (q (q (ReplayFast.packedGroup 6 0x110c1cb82630ef2009c28c88e884c7009406b80d3095217741b9830306de0a5a0bcc02f0ed9012e3c884a900fa0094025878305520cdc03b841d04c61dac26d897b0ee221fc3bc802702f2277414987930c2a11f435585330a56059c27c838511460ce2131c07d0f0616b403b841d09520cdc01282a9022a05d404c82630ef2009c12a8179052609a40598681044a1f3413287710aea166c2cb85570afa28143b64265883a035c1b9882906721db4451891f09922172131c02502ea01f42d68077083a12a419b82a9161a2c1c166830306321e2c3b8825b01660cc43528793038a0ce41c286a70ea617a42be85930aae1b843b641c59146173c45540b388c211f434680bf0f25012e3c884a900fa0094132804b0166098c3bc804500ee027c0bc850f083a009c45886810d1218543a986eb0d5607143b584db12f614cc295877102ce13a441483850eda089419c85571146166427c857d0f2617a423385bc838b00943c882630ef2099402284a900ee05e403e841d004e22c430a86ab0d0e1eec344861d0c961a043e6809f0166012c13f8175070a08941bc8793038a283c06d80b506fa1dc42ba859b0a9a155c51a853d0eda10d411989e502410df620e8339114613e422d41c5844a011400b837d0ee215d42cd85970a9a155c2be8547038a1db21bec82906721db42b0855712410de6012846707d90cc620e833086730894116859b0aae1db2198c4e915d502ce3c88265095201f401285e10ef201dc20e8027016605e445840b3804a01f4254879100960ca4198878b0bc21de403b809f083a009c1be876b0bca0de40ba826507721a24343864b0c321eec05984670f260a6c05a80cf0672036c3b680170aae215c1f0859b072e20ca059c6890c961e444c085be81470ebc1ec404b8f220994254807d0772009423085f90f32107423e8793084a012c0598779004e027c0bc88b10d121a1c30a864b0dd619d43558743118a129c1d283ed0ed625ec3b883bf02ce0e0c0518a7b0ac2228c0fc803b099d0efe1d180df070a02f41df43ed884a009445886890dd623141d28743094e027c30a86ab0c9612a403e83b902ea283c2df8385017a0fb43c583bf15921dc21dfc067105208a43f440b3895202cc012404b8f2201f42fc879908fa1e4c21285dd00961184132802506520dec2f385e10ef2027c4c08970804f1de444b81b1004e1db21bec30914f62a8445142cf8bf61e620b5c063024902c620e896b10b901f603b84a9160e12a4058807d02d601da058c2cd004a0b3c3bc82af0f1e12a41b98791016211cc04f837d077e1e2c19885c104ae13ac34086890d0e185434d86eb0f761aac15e82bb08261dc418e876b02ea03f44818385003e081c33d44138f16143c3bc87910f1e171c0f481e3063e045404f847303620e6c55d843f084e14fc2b684c4877f12a416787790f220b343c78025060e1dc404f82af03620e6c13986870f76153c29e437d859e1de40128791013e1e3c23982cd055e0114254802306fa1e2c19885c104ae13ac481868102ea05b434d876b05760af418e877103c205f4327872b06d90df618383090ee21dac0d38a0e818f031c302863c859f01dc1678b0709510b3e01284a906361dac0ba83190ee20c0c3c58a4f00fa1e3c06b85dd06e60b3c1be876d04c6134c23b8a4308861064201885d00b209442c3859684c7009425480d704c50df60118412859f12a403e82650f2205ae23b8ace80fb01dc25480250f1e1e4c03e877902d61e2c1be87910b820cc451b878f0f261de43c58257059e0abc3b881b111421a0434d82bb03c606c445086870f76153c54187ed131e15b44e5437d884a2b5c275416b80fa1de43c984a902d61e4426985d509520094157878f08da0b3418383090ee21dac0d88097141e09cc34387bb0f5615841df853e82d70094157878f0952109455d81790dda1a2c45881b10ee215d41be407d80ee12a43c780250f2611b406b856f0f160cc42e0816b09a62c1c2ed82cd06361dc43b58175100e1e0c154825b017e1f24472822904621a4434a869f0c960af407180df01fa01f44f0416b89521e3c012879308da17740258791160e0c6c3b5809907021ecc2a783b102d515be58484a88acf1dac4eb87708ab7112c38283aa89eb05d404b880a88270b4420944f1835a15544be84ad835a2282209c22d0cd61cd21e0c09707472384139437f88be1fe425243778fce1daa1aec56f0ace1b521a7c0af04f50c1606b880685cb0e5c29f42658b560992137c73f0895087e30f86db082501a605f87c70dde01a20e3c0970e49070e2bb859a81470fb43c54069943a2392013c34f0ee100963b185dd06e609bc01284a909a601a40138031103a062c06540698ec6009405187790bba0dcc13784a9090a1db403487830f3e0cdc2e381790745032e2ab885703b901a625480270ec6009405185dd06e609bc2698485083a1ff4583881d01561fc4073829706ba2114110831f0aea165a013c4a9004a17741b9876304de121456740258f22028c3bc8045019617741b9876304de009c2fb879b004a1e0c0bc81c300d200c42ab841d13aa217c1cb877103620a4c34387bb0a7e158410f40698bba028c3bc8763008a1e4406581c306e609bc0bc878f076a153c1cd806915c21e4c0d887710aea071c34087b9014a0ddc3b541c78146) (q (ReplayFast.packedGroup 6 0x1dc22788891026222c2be805f0b6202cc372843901761b8c37687c70f9a1ab4310865d070a039409284350cf6000c0de8027077a271c35d4435897e026421c86e30f8e16c402f856b1126169401f8026816716c427f80770b4e04b434683b5016a02cc22d412d80ee169c22f80b50d19004e00982af025a1e6c3bc831d95ce1daa096c2cf0026099406b876b14ba201c27f83370d95004e3b5812d0bb210d42e4812d0baa220c18e878b09c613ac34085cf0d121bac04f864b0c2a1aac34d825700ee1dc43cc87930302004c4688987084a0e1403380b9017a1bec53944e3886a172409688830f1613ac34486150d56192c2e885d50c9e0c7403b87710f32228c56d818111a21fdc2828385016a162c252845f076a049c0948178886b1dac096864f09b6138c1f38435125a13ec0ca87d2896312c4571464f8b9204b43b584e3153a098403b83730c02042644184e307ce1fdc28284a50b0a17c408483688c83095412b877a8b9317243bc45e789d21a921bfc50506fd17263b58ae702590b162d9806882b705541b4412d825a1e6a0a5c02f07b504b6167814b02b61de4022809f0bce109432086890dd626d42e482c5025a1e2a070c41d09fe0382320c4eb0f160b161af82c48b7b24b4198415b82960b3c0ad80770ef21e0c2de89790f2602d427f847d08b518f63bc843b0f05056e31e815b0ed518f603b86018f2616f63bc89dd0f05056e1b9844f09fe18040b385bd02b613fc56583e68c030ed4498846100ee17e63bc87830f1e011404f843b04aa1a0448187c70bef007c00d80268bcb22e44e889688bc30d7c14c43018b7610942f0414b84ee052c3cd80d70bce113c403414b8f3601dc012876b0f060c0418b878b0ee216ec12d85fb0bee109423386a511ca1a3c34e87b305760af40f18499029617922fbc5fb0bb61e620adc15b0ae1179e2fd87990ed61e4c27f888906ca0cdc49645e589ee1bf450c88fe8bc72664245852c8bc3096c50045db8ae20dcc3b5879302b713fc409822106d21e940ad85bd149a0f9a2e7c4710f3116f626c899a866f1e943e984cb066e0f9a2b8c79311122b92267c6490b7d0df60ba809902410dd604c862101ca02640ba86210cba16fc090812500c2279203bc077053700943ce415d80ce08b43f4407786f60dd414d82af00ee0df404f8467008a109419487830be213a44b880b50172219c3c584eb04ae1a0434480070dd61bec12b804506da170c2e287ac80ef0ca4267837b0f260dd42e7815d0536027c15783290ae21e0c2de86470f4e210445884eb094e12d43c581b100ed15c6194829b013e0abc0228333066a095421d89030d021a243e6864b01be0a1c39d85ef0a1215f42c2805d00be15c22e7c329098916f64c080de8ae3184c35f83bc85370a6c1328329053115be01e87e8877f2c1c3cc429b877e057414d877889c715cc27185d08837060404c85bf15ea0fb214dc3290ade0a6c05a8467084a113c20d85f115be1dac27485bc8adf15bc2278acd0ae2173c3b48467084a0ca42f884e912e202643b545cf8652106a2b8c329089e2b3423384250be221fc27485710b7b05d404c89708ae31d9c1958b0a8adf02fc3c143bf86520efc267c4710f2613164448798877f0efc3c9443592b606fa088c5730221106e18d8434877f05741df841b0ef112a6213843888370ca4195832d083510d651885d5129e0f9a20dc8890f061e640c08adb0be2017c28288a30ba6174418d8319094e1dac3b88099053e02d42df86470827195c3e2415d82ba1e6a1f6c4b502410efe194815d077e1e543bb8a570f110efe3c5815d0652098e3bc824b8be214143cd83e706061e1a0aec0250f3a057416741c38836092c0e1415d8652098c0ae8143055e17c42748045013e0dec233842512e202d41df85bb02590efe433878a82bb05743bc426384c60cac3c1426384c60b3a1dec54b0a8e0ef41d9438387ce0fa4404437d813e10ec2338379817e188a131c32906f2098c233814286f30ccc3c142638652222456685f109d20dec0ae837301ae1d7401283790ee6098c04f8331084a25c402f896486f30ca44448acd0be213a40ae837301ae1d743bc8143013e109405f897086df154450681ab151e1c4219bc7a509b21f4a198c5f10bde140c56c415d804a1e740ae878b06560ca42fd87830f320b1644485f10a060a6c06b80d2822717c42f7895b0a06044a0bcc225045a05e403d41138b0a1e9402e83e709b20124089415d804a1e7419482c50be20b2c251815c858b0ca418082c484d30c043b5426585521e0a131c8890efd07160658a1b0a6d04b612b89528097155c02540cb89561b4203ec0a510c901de53485d70aea228c5508764809700c442a40258952012c1328024804f0a3414781bd11dd0096131804b0952099403b80cb0ef2009c3c184a9009601f40128483025a1dac04b89df017e17443c9841d0389032e02584a9019609962698076819701dc01284a906361dac0ba83030f160c643b882cd004e1e0c025807d01ae0dcc24185d1083a207429581c510ba055c038879301961f24116876c84c71754254402780ee12a42e3804b0862009c55f876b0baa04b603e804b090612a43fe812d1039009e03b8025022a12a4025807d01ae0dcc26984830ffa107458380870f56207442e852b038a0b342b0815700b2) (ReplayFast.packedGroup 6 0x1ee207ac791016a02fc3c98477106903460da86068167141c5124003800619b40598003059a03443b582e90f2d03463bc8ae70165031e2be8a0481671e6c07a800380060a6a03bc05d11161e8a009c0991489000e00981150862035c00182af109e1de2003c4211181000e00383050005001e001827f002602cc3cc84b50b9e02640ba8077089e001c1c286a90d56195c3d9864907da049421f85bf028e01fc00680c6800f004c08a80b315ca000c0888adb089e09fc3cc84b506e6035c0d185cf02ea001c2f680d10aea15cc2c5877104520dd43768a7502721e3a068c003002602cc57285f106be1e2c2f6857d044a04540888adb00be1e6425a837301ae068c2e7809902ea10c42e9812d07ce12440aa80b50b7e106c323864b01fa195c3d98841024a23cc21f877907e603420aac45b08be0c0424783cb0b3504b6112805f096a02640ba83e907f6102403d801701ca191c32586570f6621041f68125136623cc3bc810101a30c643b8822903e607b42af8808800f089400980b300060454218850509ca25242f5829880071e0c00980b30f3212d42e7809902ea01dc2d88007070a1a9c35486ab0f8e195c3d98649024a03940018061004e169c4b74007802602cc57281c902aa17b42c285f10f061e6425a809902ea01dc1b98225000e1e2c1b4815f08be0c0422d83b50796166c2b085750ee208a411880d108261a3a068c25b0b62026401381b3074a1f1452a8658800f004c0598ae50392055400385ed0be20dcc08a80d70346222c1b1812d0aea162c3b880d108be0ed409cc05302f104b600980b315ca05542f8888b0b9e05d403b85d30e920c0c3b885f908420ce2003c1550f0616c4009811501662b940e481110f3212d42e7809902ea01dc3c3857307f6102400383850d4e1aa435587c70cae1e9c32481250c7a03940018061060604e2003cae50bda16142f88373022a035c0d185cf044a166c003836902be0c02003c7830b6205d403b800711160c0c096807b079e17e20aac373002604540598ae5039204443c185cf02ea01dc21885050a12228c27285d307f610240aa85eb0b2e215c10e89550eda0da43b880070b4e1f2a0aac7830b622b942e38799096a173c04c817500ee17bc2c2805d00be055435386a90d561f1c32b87a70c92049431e80e50006092c09c415580be16c457285c70f3212d41b9811501ae068c2e7809902ea01dc1c2822500f6005c07286450c8e1f1c32b87b31082049421f8263001a04e63c5825b004d04462ea85d11146141425285f105820692059c0b30026045409c81bf02220edc21880d7099213ec4ad85d10bc617b449685890b1601c4295848b10f60f6a088c11103ca22241b381bf09920dfa09cc01302ea1e6c25f809902721e4c4da86ed0cba0494233862101ca000c03b86ad070a019c21280b302aa07943c585bb112607cc1fa860883cb0d7c31541558272004c0ba879b097e02643c989b50dda197409284670c42039400180770d5a0e14033842507d205543c585bb112607cc30441558272004c3cd8793084a119c37280b510ce02ca09cc0b302aa01143bc84ff0026045421883731112204c56d813906be108c23084730a621e3c422807100de081c100832504ed055605984ff0f36004c218888910262b6c1af857d00be108c3c5813908c211cc298852b0f1e2114038806f02aa0f9c45483af123e1db40f282078b12294c4ea41e58b36153455287150e1208044de877082ab16ec25f809902ea01dc1f2840112820f642ab83af0eda2a9438d87150d5a19743a3838513660df42e6822b0202158c1c1413981662b6c211888906be13fc3cd80130272169c37280b502aa117a09cc79b0f1616ec02f844f097e09fc0ba807702720e140f285610b9a1d143a8869b06ea081c15d41e58f360454218837301ae07944278322827316ec25f809902ea1aa409c86570e8e0ef609283f50b99079625f809902ea08940f2859b00760c0409280b5099e19621bfc4ff0fa10c0622f83cd07690796112878b04ee080c3bc8aa70ee104e62dd84bf013201dc35386a90d561a6c32b8649057626cc2df87b3087204e4213863f03c9072604c80770f0618043c98467017e16cc34685bf04b6191c3c587b3060626c2070c88909fe17b411081c902b60da4070815f12a1072608884ff11120f9c26484a5058217520aacaa308b502ce287801300ee035c3c180b3077e055430087930606119c05f85b30f16096c3464155837e13244ac83b506fd001e3c185b10606222c3bc863d00be095400386810f8e009a059c78300261e6c0598793084a119c21a40b386021db43cd8783002601dc059878b04b605542308931075e17920aac44f02a902ce180876d00261e6c25f878302ea01dc409857d0166118449883af03921dc42f2825513b61de20e4c1bb0b6208b41c28a590d4d02ce04c817500ee02cc21c86e30dda1f3435686210f420e140e480e486031e6c3c1801300ee0dcc1de878b06021e4c0aa84730f1e10740708557112a056c2b841558f261e0c3c5825b097e02640ba807706e6050c409858501660da42d8843902aa1b8c37680e10f8e18843c785f701c90ef63c1801308620ef4230847308ce1e3c3c98143083a03842ab888b108a01c42cd8a5307c10ef61de8793084a10d605f86e4877b070425f809902ea))) (q (ReplayFast.packedGroup 6 0x10141d6421d808a255a0f2c1e51419081e1ca838d03320d320f9c5c1057a226c07e80ff0e7107b60cc839483d703840f2c56b151507663848679131e071a0a0c2a3028107461e98448838f10b421589cb0eea2b120d2c7570bd1068e0d882ef131a09c41cc839f0d02272c535417d94da1a3a0bcca77017e071a0b7c2e313d505b61d4844282bb15b40fc83f30a75040e026879c803308b40ae8003024e1a1c3dd86190d021f3430a82d70362095c022855112ba14f405889cd0032072c1f8801d037228f41d386b10d661ad435786b90b0615141d9861f02fa2724279832f020618d20aec02309e105160dd814482ab025c4f4409d813a0e720a5c55303a1051636b86970521050e022855113ee25da0a0c8ed0d0e1eec30c8555035a152445a83bb0a7904e627489fc8263278c2e6412988421662093c25703620b5c1354113809a1d8a088c06714f104261f2857a81c315544de40b38bf61e32058c1ad03a502560a28ad480ab01542c140778a0a23e2034c6230f71013603480770f36013400180d70212201a026c069009a01de00187910aea05fa026c78302221e6c03b87790eda01a4122804d0aae075a026c25505ce09143c980bf0b661e3c23680b30ebe1c9434786950136022c34e864b0dbe181c32881d5002e038c0b684f50ed601343c585bb057a041424d849908a501de3cd8111059e01a43b680030f220ddc08a837301ae01dc2418aef076e02c203bc0690eda000c3c8824506ee05d43c987830f1e025423680bf0b660ec403b864503b2038a04ac46d00d2000c3c8837702ea02fc2d981e90a9a28541d881bd00ee191406f80e3010e0254044801f120e181c3c5867d046a268a059c3290a9e049a034c069060a02cc088800301c21e42088c79b00060426167844f0f22044c08483b480d301a43b64077817e1bbc16287ff08ad01a603480b30ee21dac174878300061e4403b81110ef2025c070879313d2191c3d381de823f0a1c538411180061e44099876b00ee143c3c180d7060603843c5879302220ee423580bf0b6605d44d1832b04b608a414786950c9627a4071809502ba13bc07e86308223216c09440f5914605fa070c85b022101de0ba82e900061e443c185c70bba0dcc3cc83bf01ea1eac26980e111461e4c27d84a501f601dc3c5830305821de42f98255012e162c480852b09061e3a03bc5b302ea0ba44d1832b04b60a3c34786570d3a0ae40f685fd023e1d6c04a8a1680d302cc00187710f061dac3cd817505d215ac0348779012e09540ef81b10bf6055434086890d0e1e643e3864b0cea03d438080db01be0ca41998335002e0774112814303f211b401f856e80d31e6c3b880b30bf61e0c3b580770f32000c3c8837301ae01a43c7841d090604241db80b107ae110413d410995de2562034c0030f3203d417481750772153c1da8015022604241d8846d0b6201a432286a701c60e1400b8ac680ef000c3cc80f502ea06942ab878b0f1e0ed4089846d0a9a28540de83b1002a04242d880030f3203d42ee87910ad60ba40ba80690c8a1c1c3a280df01c614dc0438089003e0e5c13e86050e4e18bc0a0813109d2153403b8423024e0b0439785ed15de0f9c2c487d300de1032098c3b10b62115c4f386f70b06053c2db811b0b99049e2f781390be1044e5568790821316c4001879901ea17740ba832906660cd40a1846d076228541428109003e038c32286ef0e26167c22b41098c66186c37f8607011210b453189710b7213da059c10900061db43c887710226138432d80030f222b9c3bc81310f3206040d882e309c2035c0d1878b11421a1c30a87bb0d56174445180b302960ca4496816f024e0e120b7c1290aae00bc21083b705ca0f6a094c48d02dd049e27085d1114626143fb85050b1623e40948127150605e43c7414b914617bc2f885850b16162428283b700ba2a0c29f878f072e052a0d1c003110a1e42098c0030f221eac2de88a300b213ec19b41138f36044c001879109aa0b3a089c1090eda1e6c2fd87710f36068c3bc83730f3204c43c5832104ae044c2de815503d504c63cc87710f36068c3bc81b10ad6000c3c8835f0ae217bc2be858503ca1e94098878f0a9e2a0c1d887130e0d07ae0ca87a90bd61f4a0d1c003069e1e42084c1a300061e443b8810905c60b443bc87e50f1504263c181eb0ef2077c3bc80030f2204542e38abf0f060dcc34087c7110a04243c588fb0f2507ae00181150b8e2afc43e41df83620a4a0d1c879034507262b581bf83622a0a0d1c1a30ee21e643cd837b037e1e2c3c180030f2213540b3881d0f1e03d4175856b0b76096c2d8854f051e1a3c34e87090e8e19e415d82bd0a6e1734041849303c61dd20dfc0030f221e0c07a879b0fca1de412a87010d1e1e9c3f041a38eda1dc40d181150f3615ac3c180030f321e2c2dd825b06560bac2ed87c911ca1a3c34e87090e8e0aec15e85cd03c607ac24a84c307de14fa0d2c5bb04b60cac175854d0b6215ac147868f0f8e1a7438486a7057614e40f583848347000c3c1879b0ee21e443f2877904aa055400187910f3203d417581a30e4a1c0404386950f8e192c3538385044a077c00b80e308c2200a0d1c2550f320ca42b581b10fc21a1c3dd8331123e2a0c3c741558aae1e3c2b581b10fc21ef4541413989d215f44f3412d86f2) (q (ReplayFast.packedGroup 6 0xce438387110e160db4345874b0586173404584930c22197a19cc779036214e42a681d68403113c100833906ae0d3e2fa879c840307a42e382010ef206c4227856b03d2171c02286b106720d5449c834b0712247c21183270f1e134c2a7851d0d1a04242864339852e054c1c9420186ae17841c9838d032e0c9a03bc4670ad6287a01ac06d0eda1cac37f81d510721e6c0eb899f0a6629f414c8807006a1e2c03a88250ee20b7c13b830d0ed61dc43c7879b0f3a16d42a682b90f220ce42cb857b080e100c22185f508ed01b639586ff0ec61db43c6802500061c9c3ce87910ef20d3c13b8a5d0bc21d8402e8807021a01dc19281d500da075c10085770b121fdc1f3407780ee03d20acc15909491cae3b6876110ad1c9e01282af02051bfe37f876c8e2722cc08446ff81da1e34012879d0b4200ac579462d8aae18b2378c5e10f390a6e493829a826b066c015807b01f21bc409a85028c5b00c4244862c8dfb040407e88088df7108c28146f18fde140a1fac3990ada25d21c3c19d090a03e21a1c2570685098e2a78966847b20543c740f78062122407b40ed81da098c1fa892f070e2492076c23d01d9142e24f850a87eb0754076802b07e918ae23b862a8db7121426989d28317066c0c5805c898b11fc26285ed00f21b6c28d431f83d20c7a372c5ed0be21b6e496888b0442056a36bc19b083e147a118c2310452186a368c4cf0ba91b2e24186bf883a140a35dc48912951ae621680c108a508f611e884a8d6b06741c946b3804208cc05846b1849e191c1c646af8ee624743b346a9855606ac50688d706f51a960238404835f06bc4b14691808a23f2346c5970afa0ec44fb8a828cfb1c243a38537104e173233ac477088d19ae20f89d887c3155c20e83e08ccf12a42e8466587be0fe41ee411180aa044445b465b894e147232cc18d09e2147a32bc5571129193e02f802689ab13542e84151871a0e3c0a8892e8c9324bc1c946479272067c13146458d3607ca31fc0ff02021eb231ec6dd018f031c2cb463588fa141a319c9550b2d18c60c6819f00b918b620e83de8c57136422c46278846147a311c1bb06f6052c0d48227045e23ba1e0c0b5050e0f0422d461f8f7a0722304c5bb0fb1149e2ab85268c030bcc09645fd85f2091c1c6819f069917e61c985f7924a229221ac0570869178e066819d01ee00b449c88c68bb702b407945d98b7607922e9c5030832273a2e7c0ff011204822e4c19f04a60e422dfc3a70d6a1b3a2dec4db07cd169621284650871167e33387908b0310642814571833e24e21fdc3fb131115be20f83d88abf136423f84588a93107c0cf851e8a670a64298c761127224bc01781d48a5f22b428343d7883a0f5a296c4c707cd14ae20c84d10a0d14a6211886c80f3146c03c85068a4b13542924527883a166a292c4c907cd148e25485d486eb12240ce8502804f16c4013417984c205e20a2c5b10289086e2d8821a834b16bc0d241a7834e0dd2096c2a502590066156801880d30a94034444185e611021bdc55306f514861508a9287e316bc3134155854a05521e7c55707e106660cc83ce8a1f0a943af41df85c6077a256c2ad095910ee152843a89cb143c272448d8a1e1232285c50f0a15147e29887988a3b14bc3cc451b8a5a1e62283c52b0f31140e29987988337066c3cc419f833e1e620c3c1870f31062e0c58798831b06343cc44f989f21e62265c4cb0f3113262648798898f131c3cc419d833a1e62280c5230f3111de23b879888ff11fc3cc447d88fa1e62244c4890f3113fe290879889fb149c3cc44fb8a4a1e6227bc5290f31108e2118798883f107c3cc441d883a1e6227ac51f0f3113ce28e879889e314043cc44eb8a061e62271c4fd0f31136e27d879889b313fc3cc441988321e62268c4d10f31135e26c879889ab135c3cc4415882a1e62269c4d50f3106460c88798832b06543cc44cf89b61e62261c51b0f31121624287988953134c3cc4197832e1e62241c4830f31126617e824f040d0cee3ee833b1409123e17787de87e3093c48c43d385f20f4a1b5c7dd0d0e186434087c7035a0dac2a883f115c10dae0d6855306d5108647b842081db212c07688428903090c185838c88f3155c48c446b84b6243222fca8d1505110605284bf122110d60648a4888431efc138441b85561c8a209ca230cd10fee1fd818983122292204c25705b209aa202c34d058d0fee4c4838d06a6212a1fac93907250fce17789ea87e30e9410543ef844a22da1edc329016a1c021a1c2d904e106962e083430b020692105c1bb054609540228291128e053445b8a790416019c55743d3848e081c0c48850879f093449441f385ba07ca1e6c2ef156104be3be812f0ecd036e00b80da8797025c17987b8878313a42f443b38b0a0d642f943ad897e0294179838304e21a2430a86eb0e960e7647985cc870716942d3889286ff12ac254437d85b22af21bdc02312c10de604d89b886ef1eec07043758ad61efc47b87e2867308842c3433788f2116a199c0d10d9d0cc6240892a848f0e541c7824706990c8e12b82db04d50a1617d8321032628b41a6828486430e3c1ca830584a60d32180c4cd11450b4607f862c859f02ec0b480de857312fc533428584820e3213ec0fd0579098e1ca838f06aa24ba125c177078109160458664846b) (ReplayFast.packedGroup 6 0xf2440346e58a4a1b9428e4773808a16b43b947df804a1e32057c0af0ed51f6e45286b486bb16ec34f874b05760af42e681e1020203f41ae47d9810e02a4466876a875b06c41d643f3814a0fca338c68b06850f8e1f186708da31b443b547d383221daa079c93d01e5001615180048fa3090c1898394815702ac3b547cb845e1daa3b0c4c90ec100260048a7885c70b8c17786478c8e1daa269c4d30ed51efe04b876a8db71b6c3b5442185e612fc05284208f7b065c3b544098f1606b420442c7892e0b1a3dbc631049104a62ab812886430c8429843c98c5611dc1e483b4812b108c319408d80460aac046809489170bcc3b541c58e121ecc4d2808d03890cb6281851d09f2122a0fcc6ad0cee0e143aa81f903ea0cbc196862f0082078c36647af88ee131c4e747ab86820b52320c37304aa190449b812e8877027c25f82f3087e1fcc21d47a986821e2a1aec61306b9137e2b5839b013e06c426f8abb0b4e146452f44df836215ac26f86e886430d340cf832085730bd415c407785ea01da3d2c1270f151e8e17b8304866b005c05840c381860cd23d0c39b08de1c4a182c7a1060a081a1d6c56b07591e861c78189040d1e662b0879593ea1e2a002c55100091e2603883b707bd154e2a988de8ee312cc1ce4713814a0222300c0970c010246214809108710c063c483010ba9087e26883e6817b02f41cc821e849309243b8410b82161dc20f4c1e90e2504d60f481348c6718cc3b8478993f21dc22fec5fd0ee112062408770848f091c3b8410983d204223c3c83d0ee116a62d487708097012c3b8478594a21dc23c0c8210ee11ca644787708c47260c3b8457b93821dc22bcc8510ee115de39487708aeb25543b8437b90561dc2023c0470ee108ee11d8770847308e43b8405383d2014a0fdc1fb0ee10c9e0f4857a8487090c3b8405183d20142192c5790ee107fe0ff87708407080c3b8431783d20c92188c1e9064d0c2e2bb8770860f15d43b842ff860e1dc2145c2ff0ee108be1888770844f0c5c3b841a986161dc200ec01d1339052e4128770812b06ec011837b0c46052c0d4828b045e089c30380950c35023604689168eff06ec14843d387a61dc23bec94d0ee1193e194864f06991dee23f851a8c8726b42e64089897e10fc376868b0c860d0a042c25f01fe022421680850dee1152350c097054a1c92321c6e70e961b8c0da80450b76095c418836d0ac615a43504001836a00020fec1fd0ee107c61178054818b109c06286430da907be16f85bb04b606ec45c868f0d261a743a38619057617340f881ef03951dde0ce8769937e1dc2002c1bb140a06b438d868b0d2e19bc00288ec8ecf062c2c04005800a082a36cc47713fd0fd620883f488a31b64228431986321dc23b2c93907191d8627c851a8ebf146c03c86e48ebb14942e842c384ae0b0a3abc7db0ee11d2626c85f2898b208c3b844a9883a12a217cc4d90989092612482f907211d0e1ba849f0a3d1cee1a085e886eb10741ba47318e621e4a352c5b50ad61732085c2f9032e132c08586a50279196e32d85cc8e730bbc54c407382aa025c3c0403780e600da277c4ef144112a60c5851e88b3096c1a0889a879312a422184d908b20f24283472f8eea14f2395c98b0ee1003e011855508e60e6c4db83c70d861ecc38489a5001d1c9e2d783b10dde1f344e289728e3f09243b846f3925a17c226ec4dd12291b164308770892f0be43b841c383861dc2189c3130ee10fc60e0803483071bbc215836d092e0fc20b8c171030618ba350c429084e1eb210ac21904291a462e0863f1481191e32387908d1b098453f87628cc3098432fca770ec5191e40083150f19191623a87628c2300d43c145e1930e1eb21a3c7e9068e009a1ebc489033a03e21d3c48307ad0cd619a828e80230e9c008800901c9161e2db85b90d9d003e2148ac503890016002800f039d14ce42583318b3a0cc2298c38f071a063445244cd884614721d9c3b30c62147224dc4dd0ba1125623b8442885f1074283440383761a421f5c4cd08850e2611288da823b0b7c2dd85390e0e1c44385869b0cee1d2c15f81f7023a1732040c081017e10ba19cc03f007a096c0f9413186720af424a849b02610ce634f869b0da61d1424985cc866715fc0f186610d42226a100c71f10cd01b61a1878a80d711dc22c403580da1cac37f876d006a1de403587910b3e0a64100834b0f16095c49c891f0f1e153c1cd82c30ee20c4c2ba81fe84031de41a5878b04ae1e6c29881d70666129c10043338f1e15341cd82c30ee221843cd8201096612fc35883110ed50b0e16b81b11319080616d85bb0f1e15341cd85350e1a26342138429034b158c2b4833280d700d43b6806d0dfe1d8c03582990f361de4194893906ae0d2c02f879d0f16247c41f81330f1e1dac16683130ee2025c12b81b10a9e09c400a86450d0101ae01a87790eda01b439586ff0ec608043b8829912720d5c1a9834b00be1e743c582c3069e067c32383110ed6108c28e80970a0613a4230847709061e4c3c783b100d6161c05c80bd03ae15340d2861b0a9a03442cb88bd12350b0e1ab834f01bb1344296406b8bea025c02283b108ae1bdc37986210d8a075c0ea854d002e06941e283c301ba01ac1f58169043d08063bc82f1086201143b1856b040229f43c582570b76))))) (q (q (q (ReplayFast.packedGroup 6 0x1c63ef879d008e1e0c01a81ad018a0f9c20c87930f1a01b43cd8a650f1627d453085610ad610942cb8791047613442974047806601b43cd878d05ce1f7c3ce83b7008e0ca4038878f0c5a1db4314833a80e303141f384190f2600cc3ef879d0f1a0114036879b0762153c01c830b01a21c6c345807100b6161431940d18a9e0ec44f785450eda15f42c7859680e3062c185841900da1e6c17380450fba1db42c785970afa151438c86df00e21d9c2c0851d0f22118409c407189a2135c3c885210ed5011e1db8255018a0f9c20c83e90f2600cc036879b0f1a0b9c3ef879d008a0b543b6862d0f1e0ec42a780390b1e0c2c2cb857d0a8a161438d871503161a2c13586970a9e1c244c7874704aa0b9c02280c3051e0304068889f0b0e017c0ec805d0ac613ac32d40398362187c4784033818a1e343b180030f22087c3c687df0f3a044c3b180030f220314036879b05ce00e402380330279011e23b852b07cd00ce06287930dfa1e343ef879d02260314019878f0aaa1a1c30c86b300721d8c036879b05ce14740b3819080731e343ef879d02260314019878f0aaa1d8c01181c1035a01b43cd82e709b213ac3c9846d141e1dac03884ff0a02042c02e813d0d0e18640e98af1044a011c01c4191804615540d686870c32074c11586890c9611b41d1809b1392038a09ec1ad095a0a4c3c582010f05042e3b1846d0f1a1f7c3ce8113004606b417382050b0a042c1d1809b027a12b4149878b14ca1e0a09ec46d0aaa008c34486870c96186407186b31391042e2aa8023035a099c15a871680e31d8c3c687df0f3a044c06280330f1e01b43cd84d90f26000c3c882e700e2059c2c083e680e311b401181ad14120e8a019c78d0ec6000c3c881ad00da1e6c17387df0f3a107424186cb0a0e13640198789032a01c42a6876b076e025c1ec88e9072e2122019c1c10f1a00cc3b180030f220edc1d483d8818b1f7c3ce878d09b60314085876300061e442638483085d042e20e87df0f3a136c036879b0f1a0b9c06b84890dae12a428386f30cae131c3c1876d06d61e42062c7df0f3a136c00d8791098e0314242875e818b01b43cd87df0f3a1e3c00d8791076a18ac0628793098e136c3c682e70ec6044c2368023035a2a141d1878302ce133437940c58f260ec43ef879d098e153c3c680870112118424287630226008c0d68a0b12d90226263844680371e3c1cd843100361a043608089010e167c052876b0322132c062879308ca042c28e840f0a9e296a085c4cb09b6128c3ce813b0fbe08bc17d87a4818b13e43bd40898dc61a043c7839b00da1e6c3ea83810f161e4c044876309be000c239878d087e042c25f876a811313e4036879b0faa1e2c23f845b019a1e0c12a87b914be0b9c245810b0f19006e3c7839b00da1e6c3e3801b0ec60314265849f0ed602940df813d0f3a1f7c1e9878b01121184232879308b602d406688910f0504f63c7801b0ec60ed42a7855f027906fe2b581b10a320fca062c01b0ec61bbc062878b037e067413182850ed5098e036879b04c613a427c89730f25098e28e851b084611841a683ad049106fe3ef879d05f2153c09ec7270f25031600d8763008a01b43cd85bb04ae03143ef879d05f21cc2062c25700da1e6c16d801b0ec60314093826d0e3e02943b5822f1451031600d876300da1e6c2dd82db0d361f1c1cd82610c2a1d2c09e8897006a1db43c181970362093c0624197897a15a42e6413d8d0e1eec13140c58c2a1d2c34486eb033a095c2dd82db0dca0e4c11783290ed60af438084bf014a20c407e843d0ac6031200dc69b0f8e0e6c248804500da1e6c26f8003013e180c239878d006a1e0c12a843b0ed6065c085857b099608bc3c5832905b616ec3ea89a1057a096434380fb020a04f432886070076034400d861680db1d7426487bf0d8a205c0df806d0ec61de43c881b10a4a138c3c582d7132a1a1c3dd82c108bb098c3c742c185821e740368763037e1e443ae84c90f7e205c3bc85250d8a138c3c582d7132a1a0420e821d084a11743c946358ab2166a22ec4f90c6901b63ae84c90f7e21cc03643e58f261e3c1d8845c80db0f9423f875d09921efc1ba8817037e1b143b587790f261e3c3c881b1014a0e0437684e30d1601b2271c7bf05fa0c821f2c75d09921efc3628817037e06741ba87610a36138c45283e50a06108c25186670ed61de43c9878f0f2206c405283810dda0e5434582fd00d9199e18a8051027906fe3df875d099206fc1ba848515a106fe3df875d0a460bf443a876b0cce158426488170d8a1d8c3bc878b0362025c1a186870f7606fc3c7848305ca0faa0dfc09703620d0c34387bb037d149615885248f7f0b043ef879c8f63078c3d64767890a1d9a297c4190a5e16023aec8a30eb91bf620c83e68dcb06741ca45bd8d021a6c22c4573849e149a294c71f0729149601a8a7689f7159429c44d5857629040f086fc8987078c34843b3859a0c543df87b885831d742b985bd0a4a0b041d985290be10b0626184d50581130e2b982c185820f9c26d84c90ebd0b0616084db11460b0426185d085830b0427d85ed0b16174222ec54f08b90b062f8878d0dca0b0400187b10ec50b0637282c10f63066c292851c85830b041e4c17f0f210b06372857307ce0f243c88523058223e21e4c7b10f22) (ReplayFast.packedGroup 6 0x147c24f88bb0945154e203806d0eee04ac0b284e68193154c203876d01921e3457e8505805a0f9c0b2c06d021103263b6806d0f36154c25380c905461de43d1802d0f1606fc2ec412b833a0c3429883950482141445240c9833a01b43cd8561094e1e0c1fd82cd01920d5c49c83530b6a108c09583e30a3e1e3c24287910b9a1d2c38589ba825701b43cd80c906ae16d41fd82cd094e127c0f2882c81930fec166819d00da1e6c20384a70d6a1f6c38f8591019204ac21785b503c904ae28f8165090a04ac25084e68aa701b449f876314fe1db415982ab0f1a1e0c0e18109035114be1ab848a8a4b29fc3b682b305561e343c1850d861a070a284c557064e1e04489837a8a0b058c1f180a910ed119e3c984670ec507be3cd878b03de1db2280c05900ae0dc42e444fb8f361e4c3b185b505a5003e3c7876d001e1d8a0dfc1bf0f350b5e3c582d70ef105660b0815889e315b425c8041073218e2275c3410b821a04343869b0f76290427d80ff02021cba272c255049e01b43c8839b060e138c18a84e509c2167a272c3070362158428c827184aa23ac13882d70609138e0d880a5119a0bbc43144e1831e0e52182c78b05fa0c14157876289b7129c25a83150bad136623b824508b508fe1b1885706c208fa26bc1ad113228ca1e1c3b108da0f0a26ac4d3088d133e1ae844c899b02ac2698444863f0dac22641a3808a068a08ac115063d0c5e08a83168997045427241a1822a0682188c1150621014e08a8052809f0454027410d822a0432113c2270ed5061e0c3876a832b06543b544c9899e1daa261c4d70ed512b6265876a830b06143b54137826e1daa0c9c1930ed5063e0c7876a895313843b5430986121daa17dc2fb0ed50c6e18d876a862b0c543b5430d861a1daa054c0a90ed50126024876a825704ac3b54107820e1daa1b8c5dd06e1128e2ee850c893717b43ce448b8be21e72226c5ef0f3910f62f9879c885f13ac3ce436186c21e721b1c3630f390d6e1ad879c86b30d643ce436586ca1e721b3c3670f391066282879c878314243ce435186a21e721abc3570f390dae2c2879c86bf17ac3ce435d86be1e72046c47301190cce16e84d4854b0b7c1ae420b835a082a144c289078104c62dc8130823b15ac08e420d8b860cca000c1b10001060e2d7818282f3000c1b540b984fe05e2039c2a500e5021605c808483e308340f8441385b618220d3c2f1034d0b4e2338a1e84fb0b4c13e43cb854a0f2a136c4b504d9099e12d82668403170c10044038b5e154a061c5b301850f8e24484a8879b0bcc35043bd83522372081c025020508d6158823484a30a8c201412984a204a21d6c5b30d71054617b8150874f12242f143a389121b5a198c84503fd091e24b8246813b11cc04e400784a2001a149c66d05250abe130852484cb09943c64213890a1132026c66d094e131c30480a50f2100ce109873c80330e8c0018791006622143c580250f3a00cc19882af003201321d1c76b055e00943ce80330662013411a86870f76000c3c88977070315840bf403380661e6a197c4c1077909f6197827c806717ec15780d706e600ca1a7c4db0f39033e06784f108b50cc600183258f220c941838a96864b0f9c192849a85f3028404787ac85930484164812485cf095c09982cd03821a3442d8ad2859300fc31f42c1883220ba15aca830a7214fc3c7854d072e0e9a14ec25b06821d2c34f82cd03520c3435284590ed61304261428b83620bc447887d70d490a162b0856b10d509b604c8177024909ae244841d033a1d0a133c32b0519098e440879c848b13643ce423b849e1b9204fc097013e191a11ac0970799086e3bc878314ee1ee2091c1a9048607f2075c90f119e08f2074c5a30b4e0b7409282bb007a078447740e78f1a008c2098af081131214044404b93761e3a016c02d02961e32016c4c50f361e143b5827b015a1e4425f8087005a1e0c01282ed0f3a03a43b6804b0b1e1e3c1da80eb0f16096c2dd85fb01ce0e6c23288d481d70a2c3be81fd0592158401d80fb11ce048c32e871081d3131413d80ad0f2200b455a8373054e00943ce879b0f061e2c12d832b0b7621e410d85e5084a0ebc073c55f0f2500b60a580e704c21a643cd8ab50f1616ec13d80a90ff61dac0568791097e1bfc0e087df0f1a1e7414d85a100b2066c07485cd0ac2108c2ba859b0ab2122401683310e3a0edc11a856e81d316843a586e7015a1e4404388bb053a1e4c1db80e901d610941c0843d0cd61e3a073c2610d321e6c13d823b069e06a4493885306ae15e4073838a8477098434c80b381661e6a09fc13f0ed508be341876c840b129c35242018aca29ba0f3c7330e420df209dc76b045e04ea0ecc47d09f2147a0e9c5cd114e1c8a0e1c9890ae214c20dfc2df0f1506462aa878e82870bdc190413d939a1eb209cc2f11265044e17b838e82170aec15e81e702020f8a068c2610f1a1e7c02340c585b616f4191407185e20914139809b0c0d011e3ef879d018a00cc023847f09b20f9c20c851f0a0e062c20385850b2e21143a440478fbe1e740238783006a070406283e708321e4c019806d0f361e34038878f0ab203442be8a650f32164a068c3b1028615842b5859b038615d4496892480e30edc06283e7083200cc3ef879d091201c42c2818b095216042758401153d)) (q (ReplayFast.packedGroup 6 0x54c3c7848b00b70d3c10f805a82a7008c23685de821f1e4c201878f0906107414f80d302a610bc28f40c98f1a03240d5822d0ad62412064c78d0112002c037876305da032455a878b008e16ec195825b0f2623944d1868f0d2608ac119869d0dba0aec13e86130e5a28142ae8582819316843bc40898a6201bc3c68089055a281c3bc40898b8e01bc3c6800b0b1202b40168089045a03240ac8782819302b414d8279062e043c0644159805a15ac0d5890480df1e4427e87910f1a002c0ac8187054e00b414d82e90aa222ec036879b097e00b4153879300ca1e3c244841d00de0d3c0d0836b07ce062c2ce83b70b0210041ec41a180da1e6c153802d099e06562ec878a830f14c40ac87910f1a002c176802d045a154401681ab097e288c33481cb03ca06ec2dd87830de21e2a032c42508ca01920acc78d15fa1622073c19112ce1e3a03ec1ad00f9032e1d78a9e81930d74165406f87c60dac0e940658ad6032202dc6cb083a055c0d0834f00de0f9c1d4830b0819011e12284d908ee14ac1f384c702b2146c03c81a08087016c2a9400b8eda011c3c682ad0b161e3402382b30ec6039c3c682eb008e0ab43bc822d0fa602a458888bb0f2612b4021800b0f22121427882128087122435f400b884a15ac0d581910f1e0e6c232853b10321c44387803b0cee1b1c375813f150210dc0658269001612f43c58043004201941e340e7808e1e341568779005a2bda023c76d0aea1e3418d879b008e1e3411685750b420bac3bc84fd0ec61e4426980af0cea1e4c11382690f16039c3658167030e06543e4805d03861e0a073c19101ce1e3a113c57509fa1e44057827883870dac0e141d386ca10f2023c57509fa1e4402384d30ef202bc113844703a6120c27b81870ab6101a18dc4c90ec60c6c00c87788b4300643b1458d80061d8a2c5c7790f36132418dc31b0ba9162602387788b0b1d5c1f344c3815612142788444895b12b426183e68aeb011c3bc80a904f50d8e110836300b915c61a886a30fd601741b0c361063d10d621a834b0fb504d624281348a5f10bc297456f8036141a1ebc54907ad154e21783e289eb0bec55444f18b020eaa0c2c7cb0309139e3e5818f072a0e3c1ad857889ab122c1c8842f0af1101623e84a287af164424542398c4615c411c41ed914a07b2079c19d091203cc1eb41d183a2140a129c30d031e0e3c1ca835b1149090628e801b0b2d041e129810683d71ef42e483910482041a0e9c0af03d6134c225848303a5041e202810700b90a661ab8298830b188c0c281930af21d92250c19300b91106205804e84730e341c782390c61106e0cf89f2849b09342c844078aea18d2101c04f04050e7620884f086df1eb431f85c5148109ae129839283f70d5c22641ef86ae0e4a0f5c0af09a9075e05784d30896074e39f813e83a3006c28f8597093e128c1af41358d6a0c441a684230269070e1b2844c82fb18c41ac81c281930e6c4f6409d83621f02035c24500d50136122849a8037101c1f380c9009a1f7c0b0809d00361de2026c4ad093e01b43cd80c90ac205f43c1852f09361e340eb848b0ef20d74026878a82fb01b43cd84c70f2212b424f80c90ac2129c0be87930936122c0eb83290ef20bcc0528abd0e4a1a2430a80b50dd61d2c22d8461073905f624f849b098e1e44212844f095a127c036879b0192162c0eb836b0ef2095422084610a3e062c233416180da1e6c0b0877901921584253893f098e0424135859f0e3e104c2fe878a82c301b43cd80c9080e075c0b281610af61db40be87830376074441684e706de1ef4186899683a31584253849f094212b4084843d0e5216d40e9401b898e006c3c841c389ea15bc318416182ca075c2bd817d15da05820bec40700da14140e1810909ce0c320b0c4a70ac2075c2bd876d02860ca403681610eee1c7c0fd859306b21e6c2da87630f061e2c20d82e102f905860a181d70af6032403684a702c10596263893e82c307bc3c1412f883a01b40ce84890256147c0b0849f114a139c4a080ad03a20e1a04ec09d02ca04bc2638552825f02740b2812b0eda129c036812e82cb1ddc20381650b090276203809d0a5a1e42097c79b0b6a1e3c41682f503d50276525855f06e603242b084a700da1e6c3b1878f0b6a239c1cd89ed0e0e1c3c38685a70f8e1bac166809d087e070c04c812f095a20b435481bf0eda193c0a8455f95821d8a0e9c78b05c2074a298c06d0f3514263d987470739075e203806d064e075a282c1a90385075e016840703ae07ec1f384c70f2213f63b180030f19075e110836b0fbe06a429840c9819216242c681d683f718c43b4419987361c4a064c55f019213f4282857b076a157c27e865f019201b42038505049e1ad42b084a70f360f9c3c78779098e12b43c880a5033216d4418874b0dce16943c9847f1275066611d806d06a21644188842303f60662282c7830f3e1e320ebc1d7019113f627e84070a0913f62af80c9080e01b4132824f0b4213f428485988b4301b419387688b271ef418683948b0b01b411d830d0b0a1214273459186b60d6402e45878f361e3c3bc86a50c9a07222c2c30d101a139a2bdc557083a2042078c0f901e211fc06a426584ca1d8a2b7c36b0879157e1f880c882c3067428f849f02c2176c2734555833a0d5c49c83550846) (q (ReplayFast.packedGroup 6 0x1ee1b5857a80a701242178245006e002c497832906a216441af878b0b76022404a879314ee164c03b879100a604a42dd800b085e24bc2c981c10c22096c2d980bf00be13a43c7854f14560ec400a842d08ae0a5430286f7037a18bc0b480fd029d014e0cf846108da1e3c20f802f0a0601ec2688052812b002c1a8878b01120b7c2b585bb0b22017c1948049006e10bc49781c1012a1844026825b0d1e1e9c34e8747024e0aec2e6877903c6164c2608332812b09143c940898016164402480370112106c0d48a768113002c2c8819f06a21e2c1948049048a13a401b81c1012a1e4c308804d017e16cc12d868f0d2a1b7c1d6845308560224078c14b0ef102263d38089034a0c8a04ac00b0b220d7c0248245006e1e4c23681290f1d0126217803700160124324819d0ec501260058037048a10bc14c8591015a0d443c585bb012a0b7c1a78763033e15ac49780f7150e121427f87910f261e3c49484250736043c25f804907cd025604a800a81ab03dc54384850f2206643c740ad833e11845438762812b10bc497834f105a1d8c35a859106be0252044c2db0b761e9c34e87470faa0af42e6808701f6046c253813a80e316e42db85be80cf10740e8406586d607ea02dc7bd0f960e42025c4d10b01010e37c81cb039e0cfc02d403780160dcc01b80430eda1e6c03281ab0ad60bd402580670f0629f43c585bb141a15440f28711095e130433b85ff0eb61d6436681e3023a07dc12f803f0c0d019e3b6800b06e60aac05785b1141a06ec2a887070e221f1c3378291035e271c3ac85fe809b0ca41a88af911c9012e032879b008600dc005804d0ec61214005819d0eda06ac13f804b0ef2176c056855101f2005c511866900ce06ec0e64067833a08941c9835b0b22035412280c880970bd42b5804b0ed90196032804d00150196032879b0eda010c01b800b0556019c3bc80710f16096c05780f10ac21c7c2d881bb01120a4420e863d0d2503c6057800b00e21e2c2dd82e104b61db415585b1037615440448291090619f434740af816a02fc26c879281131e3c1da8a8500d61e4a033c76d00ca0aac3cd8037001601140d682f307961a0434387c70c32019c2b1871f0bfa1e2c4d088bf067606ec2a8811080cf0954179876d05562572032c00b0ec606740328783011207ba032c0370f36011c3bc82f3008a1db444b800b06e60a8c3ee86810d0e1f1c3e6861903760b542a88251116e085453c814d00b7019c11b404b8fba1a1c3dd8976808700dc005876d0f361e44021806500b6012c026c2990f05012e17a856b0f22026406b84bf0556012c3c582f706a21724026879308ce02fc2d9850907061a3c3bf405b806e1db43cd87910086019406b84bf001606a414c8783055601c43c5825b0096158438f805b083a165c2be836b140a18c438d83910d2e24d202dc00b0e3e003c2078634809716ec1708791097e0b4c2e687930e960914385805b00961e42038c1a906a2098c31884d480cb12fc00580470ec60bd40ce819506a2044a021c76d00161de444b82f3014a01940218a7f0c0609cc3c78689083a1bac0098793048a11f4283817d0a3d01962b585510841010e0058763033a1c7c02181ef0f05010e00587dd0d0e1eec07383b906ea1074021801b0c6615f400240518cfe082a01bc00b0f7a019401b84d300e20c34057813f04de120c281841f082a0142038c03700ca002c1b9877903621db43cd80a90ec61a342ff875b01e201c2054c4d30f7a121405584cd0a060e1c1fc83d1075500de00580370152098414c86ae815300dc032877903621db43cd87910f060bc405487630d1a22c4078c6870f762832054c00b06ae1ef42fb81ee806f0194005827f02a61e443b6879b006e1d8c15580a900de1e4c05f842501e21e2c12d85bb028903c6186835103d502a63cd86a90f1d00de18687bd0152164c079838f10ee00dc078415380ca1de43b6879b01a30a8c12a82f10ad62572044c52f0af101be122805a80cb002c3e587bd0a51016e23e83d6808f00b43b1400b8016070430880470f1a002c0e0827f0ec609940814047808e002c0e08485006a016c3bc80ad01ba111a023c06d0f1a02243c8806f00ca11fc122800b089e2c74068878f0192011a068c24508fe0ee451340658016070401a879b00161e0c02d877901a212fc032878f076e18b2032c0650f2503463c984250ad61f4c05486bb0f1e11940688065094e147420783e480cb153c03240d18b6613a4068878b04b616ec1d88450821f26ac2e640f781aa03da068c26904e901be005806f0f1903260cd8626817b10742b7852680df01bc044c58d0f2101be1f8802d0ef2016e0688782808f011c026c245009a0d8c2454047848a0134245822102b60da40af80f680171db4298878d01122bdc005878d05da01bc044876302ea032402d822d008e1e0c50687070e221f343568385065211342be810e80b7002c3c680890ec605d40378783008e1e4c0ac857d00b615443c78153080608ac119871b0e32188436380bc80b7120c20e805b030d02f6011846d07620f0c07180bd078905660ac844c82a7011c3c9876302ea054c194836706ca0e1402e86a708461f340ac857d06be100c3c78483030f14ac296850682b30d941b3805d0b0a0d3c24d4153808e1e4c3b18175089a15f4087871b0c42) (ReplayFast.packedGroup 6 0xb3417d83290ad6072401c878b02621c1c38585bb0d3611ac3a582bb057a17340f180830966145425b860d00b7016c31d400580ea001404a800300161db43d1878b016a1e6c18780b307f61e0a05ac2dd09761762059c00300ea00143b68685102e0c3c2b088a30f9e127c2be843d015f0d6c0f68590812b094c0014005800601d4002809480bb01741fd8361062100163bc82ef0772035c3b68005015b1e0c032c06500bb0d5c425826b124a0172002c1b104aa1f74151800505aa1a04343895d0f8e18642b28251116e05340f84095800601d41dc8779031e1db404a879b141a02ae388868b02721e0c1ab85f8812b1de406b831507f61e0c002857d089a01de3bc832906a20b5c16a4075879e000a035c18f062a0e3c12684e08007000c3c6405b8f9a238c377869b07620fd412d818305060a0422a84570b4610b428982bb12ea0e7c3d84031808210441fb401983ee046415f4003801621e4001801903821d8c30882a90205006600c821700621e3c005801904ee0c0c3c5805b00d60ba40bd827b096a021c3ec86ed0dd219743dd839d11ce15941644031800600c42ab81da80331de400c876300d6002c001805b10f21de403b8791026604540d881c10c220a4c34387bb00ea1e3c1c08a8280eb00c4243855700ea0edc1ee8665072e14fc03cc561152e0f9a03bc1c10c221de405284b503620ba40bd82a105260954344861509c61ce430e86ab0f1e1e4c1f68125007e00f403a878b10b203f407f82290f8501d62ab823f06c2001c245405b80b60c743c6877900321d8c035877903621e3402d80030382002c30881df0d0e1eec03a84a9015617442b088a305ca07a203ac78d0382184415081df0d021f1c03a8701016a1be434387bb0dde06c4022879108ba0ee42ab81bd00f21e4c11e807706d6116c003c4190782228c003805c80f30a840ef86810f8e1c0430a86ab04aa19b454d84250186030443486070c0a08c40b8838480ef113424d84e902c6215c2ca8561114614e420c85430f262a6c4fe407586561e2c184806f8fea1752035c0030016016c3c68567060e13140e086110ef21e7c3cb82ff0f160f2433685b102f612d429080a50d021a2430a87c70c3a1aac13383ed024a21640de80fd00c619ea001c76d00d6035c02d800b0f1a006400181810ef21e4418e806f02660c0c3c586e10f06201c42d85d11146106424584a506ce0432037c319060101ae0378763140e1d8c037806b00b601dc3c6807505d2002c0bd822d0f222c4414d88bb00f101f6237884680f3002c25a81ab0f26118c2128079151217443c58561114612442a88afb13da1c4438783a1074a19dc37581f501221ec203cc793084a002c23184b50356142c2a8849b04f627c42be80870f1610e437186ed0dd2080432e86770f76057416440778ec601bc503805b0ec61e340358075001605ec037879100ee0a6c45d800b05d205ec0d5822d0f26118c2128079151217443c585611146124457d81f90e2101e600584b502f6142c245827b0652021c3da838480ef1e0c0d5822d0dc224143c58303050901d602d831d00df1e34035805b00de002c57e877900ea1e443b18133022a05fc15b81ab0ac2228c03b848713f60fac04383970a3205ba03bc8a30ac20114174800b02f606ac1168ad10322118423d8a470f261aac339838512861d54108899115f625741a487070b4e1bbc277407585d205ec116807d014a12d434486150c3a1aac1f68125070a00fc01e8041029201f434387bb0d021f3402282e90aa205e410a89cd0c7e0d22037c77900b61e3403785d10baa1584184879480df1fd402d406b80d60c9402d406b808e1e3402d800b15fa1de4022866d035a01ac0bd807d014a1a0434486870c2a1f3430e86eb0f761aac1f688cf121e1d8c075806f0f1e05ec21887930b520c1c066878b0ba203f42a8853d072e01d420b84cb093e116a03ac075089a122c2be836b0782032c2a2407586520d9c1c28633046615f431b406f8cda05e43c1406b8ace016e059800b80da002a029c5e70f25002e005879a8093090c02d4037813212fc239839b0c85002e00580490915002e01b81c10016012401a861106520d441ad85910f1624bc0cf85bb00a601ac3c9841b00de01e40d480770f22037428e807503a901be3e585930ef229dc2878721024d01ae02f878b038200d4308841b059a01bc03c81a900f61e4423b806b0a920ed203dc56b04b616ec04c84bf054a173437387450ea21d3c34d82d10cba0aec15e89b303c607843e283330c5e045c1d08605087e06cc06c860e80f30b343c5825b0b761de453b8311008a0f341e580af0d0218543c887c70d361d2c14682bb1062065c03c406f8b261de453b806e80f3083c2b1810a80df017c037878f00f611dc269807880f70b6c02280d704b616ec3c8859f08e60e6c4ca8979113a096434086890c2a02ec347869b0dd61d2c14682bb06fe065c107865280a7002c1a8878b0b7616440cf803706b624bc0e08049006a1d8c37283a3059a1e3c0298793015a2a1c2428791084a0e6c03d80d5097e1de4087856b035101ee3c78425038218442d9800b06a21e2c12d85bb06b624bc3e585930ad61de40d8845e80a7002c024859108fe0322024c00b0532012401b800b085e24bc02983930c62067c03d80d7156502263de82fb0721)))) (q (q (ReplayFast.packedGroup 6 0xc0028029035a0ac413986890c3a048407d804306ae016c005805105e606b413986890c3a20ec25d81210c2a1d2c34387bb0b76104c19785630aa214f4006863e808700ac0058003000a014402a80290562010a02dc2c70f1500a601a82af012e0bcc0bb84bb0f06086c34086890c2a192c30e874b02aa048407d80290f160d441634029812e05dc41d82f30976048412a80450b76173c2098101065e158c366860d0c4a11ac31d87a108e2242456e80610051015600280030f961c7c02a402b80561d8c001877900b601a4032868280d3000c032804280b70014273800280871e0c3bc800500061c7c021878b06a2125c1c640438aa2000c002805105e61f7434386190d021f1c0d6804506e622fc0dd804280571d8c00180050eda090c0ea802b0b220e4c425836b044501463cd80050f0e000a026c0a50aa223b40a086810d0e1f1c30c87bb00a101063e5824309c1009e35e86ce80430ca44a2400786ee1a1a002c041000a000c00587630f3615ac0038a0d0e0e1c443378021016a1e2c1a88a7d0f06203c22640218f8e15440d582990f0616c415581bb120a007412e81af044a00843c58607004d001e00180070eda01343c5835102a10136003800b000600143b180410f361db4308824f00d201ac3c8804d05ea12ec0bb856b0b7617343a8865d0b9e16c43a2846b0e961c2c3a6807100de1e3c2a78015073a14dc1cb860b00ea01cc2be89490f360bd425d856b0b7617343a281770ea219742e7854f002a182c2d8846b07ce124402d40738f9a1a6c12d85b10402151c140836e80df000c037876c80d70bd425d81770ad616ec2e687510cba173c3a787030e961b9c3a28471013200dc1bf83ff04da12c44d9878f074a00f403587b100f615f4331833d1011013600287630eda01c4026406b849e155c09485990b22103c465843c809b001c00580050ec601043cd861100061db412780690b620bd425d856b0b7617343a2846b0f8e2684035879102ee1d4432e85cf0e961c2c310874d00e61e3c2a78015073a14dc1cb860b00ea01e42be894907ce124424f863b009a10f2013c25b135e009a03cc54f0f9a1a6c12d85b10402151c2a2836f07760a1c07140758886112c2468087089e0484080863a80e7001c0058003049e01a40bb80410aae01cc19383e907fa1c142be808704020b22039c5570b36077400b83d507a2280c07240718006002c23a878f00df155c517406b85ea12ec2b585bb0b9a1d2c37387510cba18843a2869b02ee11c404c803707fe09b407280df074a00f4074833d0fd101a61868055871a0e540c985908083000c41c8006807f12d404c80910bc1001e002800300161de40038551007e01040e0879b0d1a12ec0d3404183821e6c346856b05e2257412b878b05f600841b08106807f001c3bc80050006002c01f82ef0aa207040d887630d1a08d40bb80970d021a2434387c70c3a18643dd801d139a1cdc2b0856d00821e0c1ab80550f160bf455c813301f60fb43c840558ec608d4344861d012e05dc17782e70592136c3c8404185aa0cec1288219029a015201fc00300230c5403740078eda0014001800b000e004400fc77905de06c4308879b006a197c3b1805d0ad600e425d8177012e1a2434386150c3a1bac3dd874b024a007c29f85cd007e010421880708023004402fc7790c221e3c3cd80350cbe00e2008c3b9002101763bc86110f3600d432f88f080231de40d8824f0ec618443cd80350cbe15ac17888f10d021a2434386150c961bac3dd874b0a7e007c21880110116026c02f85bb0b9a12dc51e401180ba004402fc0210f150046022846b12fe124c25b851700d204b400880b70d6e18ea02ec0210f1616ec28a85cc80430d4417d83610722122c0ab84a0803f167c3c884710ee1001e002800306e6002c00380210ef20bbc0d880450f1e1d8c30880350cbe19142a78015013e05dc12a848f049626340348681003e0eec3e387cd023e009a010c00b00060014003877903620c541f8877902661e3c3c184e50042167c3c884db119100863bc86110cbe167c47540078ef206c43b18611006a197c02e843102660b8c18a83b300e61a043c987c70042001c19b83db0915017612a8763036201142cf879104e211c434086890a221f1c37587930962261c01080070936122c2be832906a21644146828f0f16017c0de80bb04022022010c359063d00160058003000a008402e82530f461e3c3cd82f509761e2c2b585bb0b9a1d2c38588e7042d01760018021061e02bc1c68189071d00860028003001601ac01085510ef21e3c3cd80750ad60bc40c7805d09761a0c04e40758f3602ac0e4402180d60014001800b0ef21e3c03a82ef00ee1e4409982fd0f1602b412b82a305aa0cec4e1895d04320cfc010856500a901de0d884b509c6169c03e4075862a063c3bc81b102660fec3c887830d06230c03b866907de0e42035c779000a000c005878f0eda1844127806b05de01d43cd856b039212ec385874b0b9a16ec2b8878a80eb1de400582550006093c03584e30f2206c424c84dd0f1601d403c8a8280eb002c12a8003049e01ac271879105de153c0d880050e0e1c4434d87cd0d16123c13880a1011e01d4230847b0f260ec4471818307ea0a043d687b10e8101d656880f480d709542a78045031e01ac27083930f36) (q (ReplayFast.packedGroup 6 0x25c00d882d0d9613e40b38793076e02fc1ef8017121500463c787790ec629dc002858f076a004436c87928023153c12a80030b5a16d4002846d017e0ec45318011002a0124194850f058a1a4c34087070dba0de42a2857f038d00561798601004202e2008c00500060b343e584970f5202e2006c79b000600943c680050f0d002e005878c800f13041cc85410b990016006803105ea00ac3c880110f1e001c00c8029000616d42d5854f000a1db42ac86a9004628340f287830e0e1c3c25384af14fa1f34363878b002a1e4c23683b10786100c042857f0ee9005623b8495139e033c45282c0800b00c400680110f1e00a42a78015000616ac17a800500561e4400c85b50ad6001c0e0861104ee050c3c5825b06820a74106870b0da614dc1cb8399038e1a443c9869b092a1d141024031800a00ac3c88011000e00643de830d03ad00ae0028007001a000c2da8029003200443c7856b0a9e239c15c87070e22143401587c70c4219bc3c1808d0ed900460068007003200c43c8803905ea00443b68483083a00a406b80030b6a15ac2e381e5094e1b2c283818d0c62229401e84a30212165c069857d04421f3c14b8782807b1074241850709f205b201cc7bd09a61b2a018c007083a006401480d7000600342da856b0b8e001401882f5097e13ec2e6847d0cb21d142d581e5114a1d4c3b68611017a15ec27481430afa1cec3c54031800e006401480050a1a1ef4186878300561db429281ab000e107400c800d0ad6171c00187cf120a15f411285970722090400d810902c61014281402b849e164a014c007003200143b1819d005200ac3c884850096203409783748057001c0028029025600343b685c70f4606fc00185b5097e0792014c005000e06740148791090a2ada014c007003e1e3c002823b061a00342e387a3037e000c2b584bf16261a9200fc37502c215ca00cc7df00050046003806d000610742b981650906042436585070752063424a84a2801b001c298400b861a09da003c00d000600943c68839000b001c3bc80050016070400185b50ad60bbc012878d141a079400c8711094e12ec25f878b0d161e4411a81390ec61e0c1ba819d090a10d2005c779000a001c00185b50c2209540088791006a1db42b585c703620114012878d0016007c3b1805d00be197c04b86810d121a1c241857b0ae61f343a9864b0f7615f400d8109056a0ea436583af076e0f840b3854b0512036a005c779000616d412a80110f22093c2e3800b026a08ea008c56b014a20c43eb8a5e800f001c3cd8779000a0bbc0228003004a1e343c8802900da0bf43c585c104ae00442a882e7003a1e0c015878f076a28fc234879309da0ec41fa8451085600642b282f9034500660d88977003219c4388402b8aa2000c3c881b1103e00ac1a18087014200642b68565100a14f4383821d13962c7200cc08f0142095c00185c105de06c44bb87070e221a6c33b80190c0e1d540f081f3068a186a015c55103621a1c3dd853d072e216c221401d8f56000a008c7790f36000c012878d000e00a417e878b04ae17043c8806d000a0bbc3088035068200443b1865f012e0ecc0bb87250d021a2434d821d0c3a116419c82bd03c6049408084b901021b3a008c0030c220d04012878d0eda093c3bc82570b8201b400282ef0362011423c878f0a9e13ac1388087014200442b685650d221a7c38586d30a7a0e5c224847b13961e4a008c0030b82083454187070e161a6c15e869102360e6401840078f361de40028003004a1e3403680070aa200443c5830507e61a2434386eb0f76243c57d867f139a1e4c2b6801d0ec611c401f401d81ae20dc02687828023154405281b100060d0c16186810d0e0e841d2821d093a1eec214813c800f01b43bc8005000600943c680770f1e12d405282ef03621db4308803504aa09c434086890f8e192c30e83cf0ec629dc23882cf04da2b74125803d068d00160158779000a00440e08003004a1e343c8800b0f7a134c365878f032202a43b1868d00460074003825701c21e2c388834b0cde02241128734800f0bc400387e2803b1d8c01181c10ef21a34178856b036201143c186410272135c3408687073e1f1c30c801d0e6a0e240db402b800600943c6877900220014068878300161ef417885b50ad6171c0e08a0d03ca1c44253868b00561a344c4837505f61e3c3c58257008500ae09384f50f1500a60998790800b00143cd40118ef2000c012878d0c2200d4002879b00221ef4014879109a61b2c3c7803909a61b2c261865e8053000c012878d00221ef43bc80050f360bc42da856b0c2209543b6824f006a00a432f839507260bec194878b0056014438387110e161a6c345874b1136297c0cb85cd03c6024c05384ab0f59014600180250f1a1ef435d878f073615ac0d8853e80870e6c3bc81b1008a000c2c3854f08be10cc161402b8f7a093c1ca865f0ef2021c09b8a5f06ea1a1c3c787bb039100a600180250f1a1ef412a824f036222bc1458681094e12ac25e87c700521e2c04482fb040e0ca41a687630846137c28785030f1e11f43c940298362095445786810f8e000c1a08891018a1dbc0f1807f028e041432a86d480230014006c79b001717d4001400580060094008878c8007000c002814b0ef200ac02a809700a20bcc00584bb02ee) (ReplayFast.packedGroup 5 0x12fc0158779014a102420987630d021a2434385610ac615a430186eb0f76004c3c78003004a1e340d680050e3e10742a885970cfe08742be8427004d00ae0018001004a1e3400281a9132609d2010c77903520efc3cd40198a6212fc00c8779014a1f5420986810ac615a434d80170c21006617080030b8200943c68005008e1db40d48243001200dc3c7837b024607fc01784408013000c012878d000a1584004401784ae0b6400185c1000a0d040f38459041e042a00ac7cb0da1004620e80c68013090c0d4848106620e52003c3130d61000600187df00021b6c00a4001802a067424280050e3e004400a8001000a005c1de88970ef2035c3c180190d021a1c3e386190f76001c1dc85510376082c004853c800f00040028015002e12141de8779033a1e0c341804b000616d4179889703221e3c003852d00321a043a9869b0f8e095400185b505e60114002851b0a0613a421180210f160d0406288bf0bd2157408540078ad2001a010c34d0491006617987dc802b00c401c8005006200540a5877900321e2c01082f300021d8c15881ad012e09cc34387bb0c321a2430e86810f9a011424183730e3e107401584a7098e006c4a085970a9a15f42a285470a7a0ebc0dc839707b200f419a402b883a06b4022848303821b2c2a889770a7a15841cb8597088a15f407780a30a890056018802100020014001878300561e2c019877903521c7c00a850109a2006c101403385c20072018c00501e200c43de80050f9614a2018c001035a06440108373000a0bcc3b1878f0562025c01182730d121a1c30e86190f7602c40e78209006600643c5803d035a00c201ec9b3046e05cc0b540338002064401082f30ec61e3c01182b1012e06b413986870c3202c40e782090f761a2430e86810f8e01141b980050f0600ac3c589a1046e05cc03181250063172c29c402b800a00a624b83208043001400b4019892e0d2c44687b6802f1e6c1898522802b06a401c871f0d96067c0fe81ff0616013a008c6b51272155437d40018eda000c3ef85310022007c308878f000a01043bb83d30f16096c00f87790b1e06741c9832904760b3400180ed0ee6121402585b50a9e0ed400a879300021c1c3a2898f002e129c2e685630ad200644718715038e19e200cc25b037a042c4e589a6802f12144e740018762153c12d80030b6a001434d87cd06da226c4718545085a10ac2ae81bd006600043ba80a11319005600f8485033a012c002858f07260f4c07687af105a174c55580050006058c2798371044218ca008c0050b1e14c430880350ec6052c3bc8a7704aa004420e80390906155c2b980bd05e6))) (q (ReplayFast.packedGroup 4 0x15dc3c58185014a0d0c38f86b50d0e24e41aa87bb0846039c24483a703a1003e002800f000600943c68011033a091a008c005000600943c68013002206143c14011800a003c016878b00221de400a879b05b6007200ac005000600943c6801500270014007802d0f16004444b8779000600943c6819d08121a0434387c70f76004c3c1871f0d6a039c1a98355091214cc033401380220014007802d0ef2000c1a0894680230014007802d0ef2000c012878d033a18443b687d10f360104052837d097e1a04209869b0ac615a400b400f801e1e0c0098003004a1e3400287cb0471003e00180250f1a004c3de8005048e1d8c00180250f1a004c3de80050f160d0412d8011003620b4007841d0a3a0764029400f800a0044416801b0052009c0018001004a1e3400987bd0abe0cb4207800e80231e2c0148003004a1e34002871f0046004438d86970e45008e01481c1004e157c007840f0055003e3b1878f00460e6c0c881c1001e0f1c25e86c90d8618840e2402b800600943c680050e3e18d2014c76d000600943c680130f7a00143e582430729009e0028003004a1e3400987cb0da21e6a00cc00500322ad43bc40198ec61db400185b5004a1e341e586150e9620c42b085730abe1e3c1cd843a8027001400180250f1a00a43c580190a62) (q (ReplayFast.packedGroup 3 0x843cd868d000e1982004c011001e000c012878d000a16d400986110eda00d4121865f035200243c080870016006425f878b05c217343a8865d024607fc01d840b024a013c0b3805900ae0dc41c5400b8026004400780350cbe000c012800a8027000c0088763001e00943c6800503820aac53f85050f0500460078003004a1e34002819d005a1de4008879b0e561f441174011800a00b43bc8003004a1e342da80110c221db412a8013014a12fc179801f0f1e0e6c2a78535131a109c21481b5002a158c37a4015962620c2009c00500221db4001802500821e32008c005005a1de400180250f1a067400788970d06) (ReplayFast.packedGroup 0 0xd000617d400280010f2100160078003004a1e3400280110012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2265268 : (runProg 6 (evenMask 217) (s2265268,get4 s2265268 0) p2265268).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h58 h60 h64 h66 h73 h92 h113 h120 h124
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z811 81)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u114 := (R u121 (R u113 (R u81 Z2523 81) 113) 121)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have u50 := (R (R (R Z4155 u60 60) u114 114) u124 124)
  have u51 := (R (R (R Z4159 u60 60) u115 115) u124 124)
  have good : Claims4 f s2265268 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),(R (R Z1125 u82 82) u85 85),(R u101 Z1936 101),Z3317⟩,⟨(R u1 Z402 1),Z1346,Z2258,Z3563⟩,⟨Z609,Z1532,Z2415,Z3756⟩,⟨Z777,(R u64 Z1624 64),(R u51 Z2824 51),Z4043⟩⟩,⟨⟨Z160,(R u71 Z1175 71),(R u120 Z2056 120),Z3339⟩,⟨Z457,Z1395,(R u101 Z2311 101),Z3596⟩,⟨Z675,Z1548,Z2466,Z3809⟩,⟨Z805,(R u50 Z1729 50),(R u57 Z2922 57),Z805⟩⟩,⟨⟨Z267,(R u120 Z1217 120),Z2161,Z3427⟩,⟨Z509,Z1476,Z2349,Z3652⟩,⟨Z705,Z1566,(R (R u50 Z2567 50) u58 58),Z3866⟩,⟨Z970,Z1839,(R u57 Z3118 57),Z970⟩⟩,⟨⟨(R u7 Z335 7),Z1288,Z2223,Z3465⟩,⟨Z570,Z1510,Z2374,Z3706⟩,⟨(R u71 Z749 71),Z1594,Z2753,Z3945⟩,⟨Z1025,Z1870,(R u64 Z3214 64),Z1025⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u7 Z1135 7),(R u101 Z1940 101),Z3322⟩,⟨Z441,Z1361,Z2267,Z3569⟩,⟨Z629,Z1536,Z2427,Z3776⟩,⟨Z790,Z1635,(R u120 Z2886 120),Z4057⟩⟩,⟨⟨(R Z164 u3 3),Z1184,(R u57 Z2074 57),Z3372⟩,⟨Z478,Z1400,Z2330,Z3615⟩,⟨Z686,Z1553,Z2479,Z3823⟩,⟨Z876,Z1749,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z876⟩⟩,⟨⟨Z288,(R u120 Z1223 120),(R (R Z2167 u105 105) u122 122),Z3434⟩,⟨Z525,(R (R (R Z1498 u85 85) u89 89) u125 125),Z2358,Z3660⟩,⟨(R u7 Z719 7),Z1579,(R u51 (R Z2618 u49 49) 51),Z3875⟩,⟨Z989,Z1845,(R u64 Z3161 64),Z989⟩⟩,⟨⟨(R u7 Z341 7),Z1309,Z2228,Z3509⟩,⟨Z574,Z1514,Z2382,Z3712⟩,⟨Z759,Z1600,(R u50 Z2770 50),Z3973⟩,⟨Z1076,Z1905,Z3237,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u7 Z1143 7),Z2022,Z3327⟩,⟨Z447,Z1365,Z2276,Z3575⟩,⟨(R (R Z650 u69 69) u73 73),Z1540,Z2439,Z3783⟩,⟨Z797,(R Z1656 u128 128),(R u120 Z2901 120),(R (R Z4137 u60 60) u124 124)⟩⟩,⟨⟨Z187,Z1196,Z2117,Z3385⟩,⟨(R (R Z487 u66 66) u73 73),Z1408,Z2340,Z3632⟩,⟨Z693,Z1557,(R Z2486 u128 128),Z3833⟩,⟨(R u50 Z882 50),(R u51 Z1773 51),(R u57 (R u51 Z3014 51) 57),(R u50 Z882 50)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u120 Z1227 120),Z2191,Z3445⟩,⟨(R (R Z540 u67 67) u73 73),Z1502,Z2366,Z3666⟩,⟨(R u71 Z733 71),Z1583,(R u51 (R u50 Z2651 50) 51),Z3879⟩,⟨Z995,Z1857,(R (R (R Z3205 u122 122) u125 125) u128 128),Z995⟩⟩,⟨⟨(R u71 Z365 71),(R Z1313 u58 58),Z2236,Z3524⟩,⟨(R Z593 u92 92),Z1518,Z2394,Z3718⟩,⟨Z768,Z1605,(R Z2777 u56 56),(R (R Z4014 u60 60) u124 124)⟩,⟨Z1083,(R u37 Z1911 37),(R (R (R Z3260 u123 123) u125 125) u128 128),Z1083⟩⟩⟩,⟨⟨⟨Z155,(R u7 Z1149 7),(R u120 Z2051 120),Z3335⟩,⟨Z453,(R (R (R (R Z1389 u83 83) u89 89) u92 92) u123 123),(R u37 Z2291 37),Z3585⟩,⟨Z657,Z1544,Z2457,Z3791⟩,⟨Z801,(R u50 Z1724 50),(R (R u120 Z2910 120) u128 128),(R (R Z4150 u60 60) u124 124)⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),Z1210,(R Z2140 u58 58),Z3401⟩,⟨Z497,Z1468,Z2344,Z3642⟩,⟨Z699,Z1562,(R (R u50 (R Z2563 u49 49) 50) u58 58),Z3840⟩,⟨(R u51 Z924 51),Z1818,(R u57 Z3111 57),(R u51 Z924 51)⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1245 57),(R (R Z2217 u105 105) u123 123),Z3454⟩,⟨Z564,Z1506,Z2370,Z3675⟩,⟨(R u71 Z742 71),Z1588,(R (R (R Z2697 u114 114) u115 115) u124 124),Z3888⟩,⟨(R (R Z1019 u82 82) u83 83),Z1866,(R (R Z3209 u122 122) u125 125),(R (R Z1019 u82 82) u83 83)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z1337 u89 89) u92 92) u122 122),Z2251,Z3536⟩,⟨(R Z598 u92 92),Z1528,Z2409,Z3733⟩,⟨Z772,(R u64 Z1615 64),Z2799,(R (R Z4031 u60 60) u124 124)⟩,⟨Z1102,(R u101 Z1932 101),(R u64 Z3274 64),Z1102⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z1128 u82 82),(R u101 Z1937 101),Z3318⟩,⟨(R u1 Z405 1),Z1349,Z2260,Z3564⟩,⟨Z611,Z1533,Z2418,Z3762⟩,⟨Z778,(R u64 Z1626 64),(R (R Z2830 u39 39) u56 56),(R (R Z4047 u60 60) u124 124)⟩⟩,⟨⟨Z161,(R (R Z1177 u83 83) u85 85),(R u120 Z2057 120),Z3351⟩,⟨Z458,Z1396,(R u101 Z2317 101),Z3610⟩,⟨Z677,Z1549,Z2468,Z3816⟩,⟨Z807,Z1730,(R u57 Z2924 57),Z807⟩⟩,⟨⟨(R Z269 u5 5),Z1219,(R (R Z2164 u105 105) u122 122),Z3430⟩,⟨Z512,(R (R Z1494 u85 85) u89 89),Z2351,Z3653⟩,⟨(R u7 Z710 7),Z1568,(R u51 Z2604 51),Z3868⟩,⟨Z973,Z1842,(R u57 Z3123 57),Z973⟩⟩,⟨⟨(R u7 Z337 7),Z1290,Z2224,Z3467⟩,⟨Z571,Z1511,Z2375,Z3707⟩,⟨(R u71 Z751 71),Z1595,(R u50 Z2758 50),(R (R Z3957 u60 60) u124 124)⟩,⟨Z1032,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u64 Z3219 64),Z1032⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u7 Z1137 7),(R u101 Z1941 101),Z3323⟩,⟨Z443,Z1362,(R Z2273 u124 124),Z3570⟩,⟨Z635,Z1537,(R Z2430 u103 103),Z3778⟩,⟨Z791,(R Z1653 u92 92),(R u120 Z2888 120),(R (R Z4062 u60 60) u124 124)⟩⟩,⟨⟨Z184,Z1187,(R u57 Z2076 57),Z3375⟩,⟨Z479,Z1402,Z2335,Z3616⟩,⟨Z688,Z1554,(R Z2482 u128 128),Z3824⟩,⟨(R u50 Z877 50),(R (R (R Z1761 u66 66) u97 97) u114 114),(R u57 (R u51 Z3010 51) 57),(R u50 Z877 50)⟩⟩,⟨⟨Z289,(R u120 Z1224 120),(R (R Z2168 u105 105) u122 122),Z3437⟩,⟨Z526,(R (R (R Z1499 u85 85) u89 89) u125 125),Z2359,Z3661⟩,⟨(R u7 Z720 7),Z1580,(R u51 (R Z2620 u49 49) 51),Z3876⟩,⟨Z992,Z1849,(R u64 Z3172 64),Z992⟩⟩,⟨⟨(R u7 Z343 7),(R Z1310 u58 58),Z2230,Z3510⟩,⟨Z576,Z1515,Z2385,Z3713⟩,⟨Z761,Z1601,(R u50 Z2771 50),(R (R Z3977 u60 60) u124 124)⟩,⟨Z1077,(R u37 Z1906 37),Z3257,Z1077⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u7 Z1145 7),(R (R Z2035 u39 39) u56 56),Z3328⟩,⟨Z450,Z1366,(R u37 Z2281 37),Z3577⟩,⟨(R (R Z651 u69 69) u73 73),Z1541,(R u64 Z2443 64),Z3784⟩,⟨Z798,(R (R Z1657 u92 92) u128 128),(R (R u120 Z2906 120) u128 128),(R (R Z4144 u60 60) u124 124)⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),Z1199,Z2124,Z3386⟩,⟨(R (R Z488 u66 66) u73 73),Z1411,Z2341,Z3633⟩,⟨Z694,Z1558,(R Z2487 u128 128),Z3835⟩,⟨(R u50 Z883 50),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u57 Z3015 57),(R u50 Z883 50)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u120 Z1228 120),Z2193,Z3446⟩,⟨(R (R Z541 u67 67) u73 73),Z1503,Z2367,Z3668⟩,⟨(R u71 Z736 71),Z1584,(R u51 Z2657 51),Z3880⟩,⟨Z996,Z1860,(R (R (R Z3206 u122 122) u125 125) u128 128),Z996⟩⟩,⟨⟨(R u71 Z366 71),(R Z1314 u58 58),Z2238,Z3530⟩,⟨(R Z595 u92 92),Z1519,Z2395,Z3721⟩,⟨Z769,Z1606,(R u120 Z2793 120),Z4017⟩,⟨Z1092,(R u37 Z1912 37),(R (R Z3262 u123 123) u128 128),Z1092⟩⟩⟩,⟨⟨⟨Z156,Z1151,(R u120 Z2053 120),Z3336⟩,⟨Z454,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u37 Z2294 37),Z3589⟩,⟨Z659,Z1545,Z2462,Z3792⟩,⟨Z802,(R u50 Z1726 50),(R (R u120 Z2911 120) u128 128),(R (R Z4165 u60 60) u124 124)⟩⟩,⟨⟨Z247,(R u120 Z1212 120),(R Z2141 u58 58),Z3410⟩,⟨Z499,Z1469,Z2345,Z3644⟩,⟨Z701,Z1563,(R u50 (R Z2564 u49 49) 50),Z3841⟩,⟨(R u51 Z926 51),Z1822,(R u57 Z3112 57),(R u51 Z926 51)⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z1248 57),(R (R Z2219 u105 105) u123 123),Z3456⟩,⟨Z567,Z1507,Z2371,Z3689⟩,⟨(R u71 Z745 71),Z1589,(R u37 Z2710 37),Z3889⟩,⟨(R (R (R Z1020 u82 82) u83 83) u92 92),Z1867,(R (R Z3210 u122 122) u128 128),(R (R (R Z1020 u82 82) u83 83) u92 92)⟩⟩,⟨⟨Z386,(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),Z2253,Z3545⟩,⟨Z599,Z1529,Z2411,Z3746⟩,⟨Z774,(R u64 Z1616 64),(R (R Z2804 u114 114) u117 117),Z4034⟩,⟨Z1122,(R u101 Z1933 101),(R u64 Z3280 64),Z1122⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z1129,(R u101 Z1938 101),Z3319⟩,⟨Z410,Z1352,Z2262,Z3566⟩,⟨(R Z621 u5 5),Z1534,Z2420,Z3763⟩,⟨Z787,Z1627,(R u120 Z2841 120),Z4048⟩⟩,⟨⟨(R Z162 u3 3),Z1182,(R u57 Z2067 57),Z3352⟩,⟨Z459,Z1397,(R (R Z2325 u105 105) u125 125),Z3613⟩,⟨Z678,Z1550,Z2472,Z3818⟩,⟨Z810,(R u50 Z1732 50),(R u57 Z2925 57),Z810⟩⟩,⟨⟨(R Z270 u5 5),(R u120 Z1221 120),(R Z2165 u105 105),Z3432⟩,⟨(R Z515 u3 3),(R (R (R Z1495 u85 85) u89 89) u125 125),Z2353,Z3656⟩,⟨(R u7 Z713 7),Z1569,(R u51 (R Z2615 u49 49) 51),Z3873⟩,⟨Z976,Z1843,(R u57 Z3124 57),Z976⟩⟩,⟨⟨(R u7 Z338 7),Z1291,Z2225,Z3503⟩,⟨Z572,Z1512,Z2377,Z3708⟩,⟨Z754,Z1597,(R u50 Z2760 50),Z3961⟩,⟨Z1038,(R u101 Z1891 101),(R u64 Z3220 64),Z1038⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u7 Z1139 7),Z1957,Z3324⟩,⟨Z444,Z1363,(R Z2274 u124 124),Z3572⟩,⟨(R (R Z646 u69 69) u73 73),Z1538,(R Z2434 u103 103),Z3780⟩,⟨Z794,(R (R Z1654 u92 92) u128 128),(R u120 Z2889 120),(R (R Z4076 u60 60) u124 124)⟩⟩,⟨⟨Z185,Z1193,(R u57 Z2080 57),Z3382⟩,⟨Z482,Z1405,Z2336,Z3619⟩,⟨Z690,Z1555,(R Z2484 u128 128),Z3825⟩,⟨(R u50 Z879 50),(R (R (R Z1763 u66 66) u97 97) u114 114),(R u57 Z3012 57),(R u50 Z879 50)⟩⟩,⟨⟨Z293,Z1225,(R Z2169 u122 122),Z3439⟩,⟨Z529,Z1500,Z2361,Z3663⟩,⟨(R u7 Z722 7),Z1581,Z2647,Z3877⟩,⟨Z993,Z1852,(R Z3183 u58 58),Z993⟩⟩,⟨⟨(R u71 Z361 71),(R Z1311 u58 58),Z2232,Z3512⟩,⟨Z577,Z1516,Z2388,Z3715⟩,⟨Z764,Z1602,(R u50 Z2772 50),(R (R Z3996 u60 60) u124 124)⟩,⟨Z1079,(R u37 Z1907 37),(R (R (R Z3258 u123 123) u125 125) u128 128),Z1079⟩⟩⟩,⟨⟨⟨Z61,(R u7 Z1146 7),Z2048,Z3333⟩,⟨Z451,Z1367,(R u37 Z2285 37),Z3578⟩,⟨Z652,Z1542,(R u64 Z2447 64),Z3786⟩,⟨Z799,(R (R Z1658 u92 92) u128 128),(R (R u120 Z2907 120) u128 128),Z4145⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),(R Z1205 u56 56),Z2128,Z3388⟩,⟨Z493,(R Z1418 u60 60),Z2342,Z3635⟩,⟨Z696,Z1559,(R u50 Z2560 50),Z3837⟩,⟨(R u50 Z884 50),(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115),(R u57 Z3106 57),(R u50 Z884 50)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u57 Z1239 57),Z2194,Z3449⟩,⟨(R (R Z545 u67 67) u73 73),Z1504,Z2368,Z3670⟩,⟨(R u71 Z739 71),Z1585,(R u50 Z2663 50),Z3881⟩,⟨(R (R (R Z1017 u82 82) u83 83) u92 92),Z1862,(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R (R Z1017 u82 82) u83 83) u92 92)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z1335 u82 82) u89 89) u92 92),Z2241,Z3531⟩,⟨(R Z596 u92 92),Z1520,Z2401,Z3722⟩,⟨Z770,(R u64 Z1610 64),(R u120 Z2794 120),Z4019⟩,⟨Z1098,(R u37 Z1915 37),(R u64 Z3267 64),Z1098⟩⟩⟩,⟨⟨⟨Z158,(R u71 Z1163 71),(R u120 Z2054 120),Z3337⟩,⟨Z455,(R (R (R (R Z1391 u83 83) u89 89) u92 92) u123 123),Z2299,Z3591⟩,⟨Z661,Z1546,Z2463,Z3801⟩,⟨Z803,Z1727,(R u57 Z2919 57),(R (R Z4166 u60 60) u124 124)⟩⟩,⟨⟨Z261,Z1213,(R Z2142 u58 58),Z3424⟩,⟨Z500,Z1470,Z2346,Z3645⟩,⟨Z702,Z1564,(R (R u50 (R Z2565 u49 49) 50) u58 58),Z3854⟩,⟨(R u51 Z935 51),Z1828,(R u57 Z3116 57),(R u51 Z935 51)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u57 Z1251 57),(R (R Z2220 u105 105) u123 123),Z3458⟩,⟨Z568,Z1508,Z2372,Z3701⟩,⟨(R u71 Z746 71),Z1590,(R u37 Z2716 37),Z3942⟩,⟨(R (R Z1021 u83 83) u92 92),Z1868,Z3211,(R (R Z1021 u83 83) u92 92)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z1339 u82 82) u89 89) u122 122),Z2254,Z3547⟩,⟨Z602,Z1530,Z2412,Z3752⟩,⟨Z775,(R u64 Z1619 64),Z2806,Z4035⟩,⟨(R (R Z1123 u82 82) u85 85),(R u101 Z1934 101),(R u64 (R (R Z3285 u56 56) u60 60) 64),(R (R Z1123 u82 82) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u7 Z1132 7),(R u101 Z1939 101),Z3321⟩,⟨Z440,Z1358,Z2264,Z3568⟩,⟨Z628,Z1535,Z2424,Z3775⟩,⟨Z788,Z1634,(R (R (R Z2858 u103 103) u115 115) u117 117),Z4049⟩⟩,⟨⟨(R Z163 u3 3),Z1183,(R u57 Z2070 57),Z3353⟩,⟨Z460,Z1399,Z2329,Z3614⟩,⟨Z681,Z1551,Z2476,Z3820⟩,⟨Z875,(R Z1734 u33 33),(R u57 Z2928 57),Z875⟩⟩,⟨⟨Z287,Z1222,(R (R Z2166 u105 105) u122 122),Z3433⟩,⟨(R Z519 u3 3),(R (R Z1496 u89 89) u125 125),Z2356,Z3658⟩,⟨(R u7 Z716 7),Z1571,(R u51 (R Z2616 u49 49) 51),Z3874⟩,⟨Z978,Z1844,Z3158,Z978⟩⟩,⟨⟨(R u7 Z340 7),Z1302,Z2227,Z3508⟩,⟨Z573,Z1513,Z2380,Z3710⟩,⟨Z758,Z1598,Z2762,Z3963⟩,⟨(R (R Z1046 u5 5) u17 17),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),(R u64 Z3221 64),(R (R Z1046 u5 5) u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u7 Z1141 7),Z2011,Z3325⟩,⟨Z446,Z1364,(R Z2275 u124 124),Z3574⟩,⟨(R (R Z647 u69 69) u73 73),Z1539,Z2435,Z3782⟩,⟨Z796,(R (R Z1655 u92 92) u128 128),(R u120 Z2892 120),(R (R Z4111 u60 60) u124 124)⟩⟩,⟨⟨Z186,Z1194,(R Z2086 u33 33),Z3384⟩,⟨Z485,Z1406,Z2339,Z3620⟩,⟨Z691,Z1556,(R Z2485 u128 128),Z3830⟩,⟨(R u50 Z880 50),Z1765,(R u57 (R u51 Z3013 51) 57),(R u50 Z880 50)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R u120 Z1226 120),Z2170,Z3443⟩,⟨Z538,Z1501,Z2365,Z3665⟩,⟨Z728,Z1582,(R u51 (R u50 Z2650 50) 51),Z3878⟩,⟨Z994,Z1854,Z3204,Z994⟩⟩,⟨⟨(R u71 Z362 71),(R Z1312 u58 58),Z2234,Z3515⟩,⟨Z583,Z1517,Z2389,Z3716⟩,⟨Z765,Z1603,Z2773,Z4000⟩,⟨Z1080,(R u37 Z1910 37),(R (R (R Z3259 u123 123) u125 125) u128 128),Z1080⟩⟩⟩,⟨⟨⟨Z141,(R u7 Z1148 7),(R u120 Z2049 120),Z3334⟩,⟨Z452,(R (R (R Z1388 u83 83) u89 89) u92 92),(R u37 Z2290 37),Z3579⟩,⟨Z654,Z1543,(R u64 Z2451 64),Z3789⟩,⟨Z800,Z1712,(R (R u120 Z2909 120) u128 128),Z4146⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),(R Z1206 u56 56),(R Z2138 u58 58),Z3390⟩,⟨Z496,Z1447,Z2343,Z3637⟩,⟨Z697,Z1560,(R (R u50 (R Z2562 u49 49) 50) u58 58),Z3839⟩,⟨Z922,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),(R u57 Z3110 57),Z922⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1242 57),Z2195,Z3452⟩,⟨Z546,Z1505,Z2369,Z3674⟩,⟨(R u71 Z740 71),Z1586,(R u120 Z2692 120),Z3884⟩,⟨(R (R (R Z1018 u82 82) u83 83) u92 92),Z1865,(R (R Z3208 u125 125) u128 128),(R (R (R Z1018 u82 82) u83 83) u92 92)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),Z2250,Z3534⟩,⟨(R Z597 u92 92),Z1527,(R Z2406 u39 39),Z3724⟩,⟨Z771,(R u64 Z1613 64),(R u120 Z2795 120),Z4026⟩,⟨Z1101,Z1931,(R u64 Z3268 64),Z1101⟩⟩⟩,⟨⟨⟨Z159,(R u71 Z1165 71),Z2055,Z3338⟩,⟨Z456,(R (R (R Z1393 u83 83) u89 89) u123 123),(R u101 Z2304 101),Z3593⟩,⟨Z673,Z1547,Z2465,Z3808⟩,⟨Z804,(R u50 Z1728 50),(R u57 Z2921 57),Z804⟩⟩,⟨⟨Z264,(R u120 Z1215 120),(R Z2143 u58 58),Z3425⟩,⟨Z503,Z1472,Z2348,Z3651⟩,⟨Z704,Z1565,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3861⟩,⟨(R (R Z938 u3 3) u17 17),Z1834,(R u57 Z3117 57),(R (R Z938 u3 3) u17 17)⟩⟩,⟨⟨Z334,(R u57 Z1254 57),(R (R Z2222 u105 105) u123 123),Z3463⟩,⟨Z569,Z1509,Z2373,Z3703⟩,⟨(R u71 Z748 71),Z1592,(R Z2722 u49 49),Z3943⟩,⟨(R (R Z1022 u82 82) u92 92),Z1869,(R u64 Z3213 64),(R (R Z1022 u82 82) u92 92)⟩⟩,⟨⟨(R u1 Z398 1),Z1341,Z2256,Z3550⟩,⟨Z605,Z1531,Z2414,Z3754⟩,⟨Z776,(R u64 Z1621 64),(R u51 Z2817 51),Z4042⟩,⟨(R (R Z1124 u82 82) u85 85),(R u101 Z1935 101),(R u64 (R (R Z3289 u56 56) u60 60) 64),(R (R Z1124 u82 82) u85 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2265268 ok2265268)
