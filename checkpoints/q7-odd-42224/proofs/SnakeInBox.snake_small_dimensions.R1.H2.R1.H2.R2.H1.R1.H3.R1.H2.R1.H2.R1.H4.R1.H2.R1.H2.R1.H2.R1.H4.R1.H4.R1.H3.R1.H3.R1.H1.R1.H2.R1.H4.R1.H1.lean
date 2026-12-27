import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s2477551 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195139) (lf 155653) (lf 155653)) (node (lf 6715398561535624495238) (lf 123159664394326) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 15906513101) (lf 9076843046387410583718)) (node (node (lf 1433745) (lf 1695879) (lf 1433745) (lf 1433745)) (lf 132503030849709) (lf 134704738771141) (lf 139104127590605)) (node (node (lf 7895918115861830975622) (lf 117659019165736) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 335897) (lf 14698569883) (lf 2056437)) (node (node (lf 53328528777233) (lf 131953878499386) (lf 53328528777233) (lf 53328528777233)) (lf 1613893) (lf 4722803382616941264928) (lf 16980599021))) (node (node (node (lf 4630814725) (lf 3227927) (lf 4630814725) (lf 4630814725)) (node (lf 1044928033423917192) (lf 138553901154406) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1958095) (lf 57731139051561)) (node (node (lf 11879587985) (lf 11543969816) (lf 11879587985) (lf 11879587985)) (lf 1466419) (lf 122610110881991) (lf 140203907735787)) (node (node (lf 972865490711134344) (lf 14362706006) (lf 972865490711134344) (lf 972865490711134344)) (lf 16980123821) (lf 68725718556749) (lf 16980549845)) (node (node (lf 123708011454609) (lf 13422362691) (lf 123708011454609) (lf 123708011454609)) (lf 125908377182341) (lf 8302034753247350751392) (lf 141304358756543))) (node (node (node (lf 1122439) (lf 3260747) (lf 1122439) (lf 1122439)) (lf 11879686315) (lf 8855446076609906966728) (lf 1080992019110232232)) (node (node (lf 1220629) (lf 138548666662936) (lf 1220629) (lf 1220629)) (lf 4353710854812276670486) (lf 5973401625) (lf 4722875450107926216784)) (node (node (lf 981886983952621714) (lf 14362001460) (lf 981886983952621714) (lf 981886983952621714)) (lf 140200686117051) (lf 139103053717661) (lf 16577781975)) (node (node (lf 15235080355) (lf 13422420040) (lf 15235080355) (lf 15235080355)) (lf 3837319128084159971336) (lf 15772442787) (lf 70927023841345))) (node (node (node (lf 110512261177481) (lf 10470088732) (lf 110512261177481) (lf 110512261177481)) (lf 11879702699) (lf 1744981) (lf 68727060930661)) (node (node (lf 117108525670533) (lf 125354795368476) (lf 117108525670533) (lf 117108525670533)) (lf 3691421721) (lf 119311307448473) (lf 9445818464107210014896)) (node (node (lf 6375858207) (lf 123157516910646) (lf 6375858207) (lf 6375858207)) (lf 4362592305) (lf 123710025195735) (lf 16980599003)) (node (node (lf 1026915284316102818) (lf 15301640271) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1794253) (lf 8707908163813707907236) (lf 141304359002353)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 97318121824421) (lf 138552827412566) (lf 97318121824421) (lf 97318121824421)) (lf 13758931085) (lf 62129454243941)) (node (node (lf 927837191354318982) (lf 15033171975) (lf 927837191354318982) (lf 927837191354318982)) (lf 106114751766697) (lf 9003002018649834406084) (lf 8855504637150434525356)) (node (node (lf 84122774184073) (lf 131952670539816) (lf 84122774184073) (lf 84122774184073)) (lf 549473243359494170) (lf 53332555817045) (lf 2056439)) (node (node (lf 123705863954589) (lf 13087801408) (lf 123705863954589) (lf 123705863954589)) (lf 55530236715013) (lf 123710025212065) (lf 17249050845))) (node (node (node (lf 10000375941) (lf 3227943) (lf 10000375941) (lf 10000375941)) (node (lf 1342130966160039970) (lf 139654889193596) (lf 1342130966160039970) (lf 1342130966160039970)) (lf 53331750363153) (lf 132506789404901)) (node (node (lf 1204243) (lf 105563317338136) (lf 1204243) (lf 1204243)) (lf 3557187603) (lf 9076798002144061571222) (lf 140203907735727)) (node (node (lf 32437539397651) (lf 16107536496) (lf 32437539397651) (lf 32437539397651)) (lf 138551351525532) (lf 123709890978005) (lf 1040503)) (node (node (lf 1335331) (lf 14362894422) (lf 1335331) (lf 1335331)) (lf 8412670172895966150788) (lf 9445746396616225063072) (lf 140204310388927))) (node (node (node (lf 1122313) (lf 3211615) (lf 1122313) (lf 1122313)) (lf 11611185293) (lf 1728595) (lf 7449960547)) (node (node (lf 46732801155093) (lf 10469408796) (lf 46732801155093) (lf 46732801155093)) (lf 105015642742935) (lf 5973385241) (lf 132507192107241)) (node (node (lf 14832345243) (lf 16107044916) (lf 14832345243) (lf 14832345243)) (lf 140200686117039) (lf 9298154428528259072156) (lf 860249)) (node (node (lf 55528894308389) (lf 123158724870216) (lf 55528894308389) (lf 55528894308389)) (lf 114912455598217) (lf 486445941139456068) (lf 70927023743073))) (node (node (node (lf 86321394720901) (lf 425991) (lf 86321394720901) (lf 86321394720901)) (lf 11745452199) (lf 414379549934633028) (lf 132507057873125)) (node (node (lf 47832447000599) (lf 139648446742556) (lf 47832447000599) (lf 47832447000599)) (lf 532535) (lf 1794139) (lf 9445818463007429755056)) (node (node (lf 14966595743) (lf 138550679928886) (lf 14966595743) (lf 14966595743)) (lf 17248559295) (lf 123710025162911) (lf 17114816699)) (node (node (lf 56627600613411) (lf 16107823216) (lf 56627600613411) (lf 56627600613411)) (lf 1794243) (lf 1892455) (lf 141304358904001)))) (node (node (node (node (lf 1335443) (lf 3326217) (lf 1335443) (lf 1335443)) (node (lf 128104984289447) (lf 131956428636256) (lf 128104984289447) (lf 128104984289447)) (lf 8707854109071898083468) (lf 7584161895)) (node (node (lf 3288604689) (lf 15436144742) (lf 3288604689) (lf 3288604689)) (lf 132504104607917) (lf 9003002017000365523092) (lf 69826572574827)) (node (node (lf 119307280507017) (lf 12215222326) (lf 119307280507017) (lf 119307280507017)) (lf 9224227823600260169882) (lf 51133398294557) (lf 2056419)) (node (node (lf 88521223381137) (lf 116561118134336) (lf 88521223381137) (lf 88521223381137)) (lf 117111747322053) (lf 141302345474265) (lf 69827243663455))) (node (node (node (lf 13221666949) (lf 3211569) (lf 13221666949) (lf 13221666949)) (lf 129204227498147) (lf 114912724066449) (lf 132506789404841)) (node (node (lf 10134659219) (lf 10201194520) (lf 10134659219) (lf 10134659219)) (lf 12282388627) (lf 1777753) (lf 9372026984762366017742)) (node (node (lf 102814874558611) (lf 12482723892) (lf 102814874558611) (lf 102814874558611)) (lf 69823350956091) (lf 121510733455517) (lf 8523800679)) (node (node (lf 2886000675) (lf 15302418532) (lf 2886000675) (lf 2886000675)) (lf 127008023060679) (lf 6778806307) (lf 9445881521099733975230))) (node (node (node (lf 84122371432581) (lf 3309933) (lf 84122371432581) (lf 84122371432581)) (lf 8707655931444491223180) (lf 6107619411) (lf 16846266603)) (node (node (lf 83417800140907063963435012) (lf 10469531676) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 855784546461073558) (lf 123709622509781) (lf 132507192074449)) (node (node (lf 14832345237) (lf 105565330604086) (lf 14832345237) (lf 14832345237)) (lf 140200551866551) (lf 69825498701915) (lf 8389615707)) (node (node (lf 95119098552483) (lf 138551887888456) (lf 95119098552483) (lf 95119098552483)) (lf 7969930299079227113608) (lf 130307766132963) (lf 8658067553))) (node (node (node (lf 95118293049477) (lf 12483354682) (lf 95118293049477) (lf 95118293049477)) (lf 16040583343) (lf 414379549934518292) (lf 130307900350637)) (node (node (lf 118207768879251) (lf 102265856147496) (lf 118207768879251) (lf 118207768879251)) (lf 4362510377) (lf 4501428942933745877018) (lf 1007715)) (node (node (lf 12819095703) (lf 109963645616186) (lf 12819095703) (lf 12819095703)) (lf 565315) (lf 140202699579551) (lf 70926889492573)) (node (node (lf 100616656707747) (lf 17047347326) (lf 100616656707747) (lf 100616656707747)) (lf 1679437) (lf 4353927054535982366758) (lf 141304224555201)))) (node (node (node (node (lf 1089541) (lf 3326223) (lf 1089541) (lf 1089541)) (node (lf 128104447385737) (lf 131956697071716) (lf 128104447385737) (lf 128104447385737)) (lf 909391) (lf 7584161893)) (node (node (lf 14026940557) (lf 17046683655) (lf 14026940557) (lf 14026940557)) (lf 132503030800529) (lf 4353854988144777773078) (lf 69826438324327)) (node (node (lf 720660063086346376) (lf 13423181896) (lf 720660063086346376) (lf 720660063086346376)) (lf 12550774941) (lf 53332555767837) (lf 1859763)) (node (node (lf 123708011454621) (lf 126456722931776) (lf 123708011454621) (lf 123708011454621)) (lf 125907571875973) (lf 141302345441489) (lf 4722938507100450177086))) (node (node (node (lf 73735) (lf 3342663) (lf 73735) (lf 73735)) (lf 1053937981860438178) (lf 132506252353737) (lf 128108474212521)) (node (node (lf 10403111059) (lf 123155503644696) (lf 10403111059) (lf 10403111059)) (lf 3557187621) (lf 48934106603545) (lf 9372022478413690945710)) (node (node (lf 837756402579759250) (lf 13422362676) (lf 837756402579759250) (lf 837756402579759250)) (lf 69823216705591) (lf 139103322218701) (lf 7986798647)) (node (node (lf 12013838499) (lf 16912449603) (lf 12013838499) (lf 12013838499)) (lf 1646665) (lf 15772459235) (lf 2105473))) (node (node (node (lf 110511187370117) (lf 3219847) (lf 110511187370117) (lf 110511187370117)) (lf 4228259887) (lf 14295916691) (lf 9224444023324234498218)) (node (node (lf 117108525670547) (lf 13892812828) (lf 117108525670547) (lf 117108525670547)) (lf 1107989974220062870) (lf 123709622509721) (lf 132507057856721)) (node (node (lf 4228128799) (lf 12214460470) (lf 4228128799) (lf 4228128799)) (lf 140200551833759) (lf 69825364451415) (lf 8523833403)) (node (node (lf 125905692598437) (lf 14362001487) (lf 125905692598437) (lf 125905692598437)) (lf 8560262142083443753096) (lf 130307766132901) (lf 8657969249))) (node (node (node (lf 253969) (lf 1105987) (lf 253969) (lf 253969)) (lf 62125695639569) (lf 117112149942421) (lf 132507057823917)) (node (node (lf 100615985488019) (lf 109962437656616) (lf 100615985488019) (lf 100615985488019)) (lf 434217) (lf 14832853147) (lf 811059)) (node (node (lf 1318945) (lf 117660227125306) (lf 1318945) (lf 1318945)) (lf 1614019) (lf 1843297) (lf 68727664902236)) (node (node (lf 127005875314855) (lf 126458065109076) (lf 127005875314855) (lf 127005875314855)) (lf 7315497029) (lf 131407143297191) (lf 1157564759124213952))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3227907) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8486285992611741450374) (lf 125358687682646) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14027432077) (lf 9076870068535266164902)) (node (node (lf 1302663) (lf 14227767303) (lf 1302663) (lf 1302663)) (lf 106114751783081) (lf 119311307415701) (lf 139104127590573)) (node (node (lf 7896026205551422750854) (lf 123156577386536) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1531963) (lf 16846119067) (lf 2007267)) (node (node (lf 53330676293661) (lf 138550948364346) (lf 53330676293661) (lf 53330676293661)) (lf 46734412161093) (lf 123710025212121) (lf 16980599005))) (node (node (node (lf 10000343173) (lf 3277079) (lf 10000343173) (lf 10000343173)) (node (lf 1044931881915957384) (lf 139653412798566) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1712209) (lf 7584161865)) (node (node (lf 14027071633) (lf 10200973336) (lf 14027071633) (lf 14027071633)) (lf 3691421747) (lf 122609976533143) (lf 132507192090799)) (node (node (lf 972865490711117960) (lf 15033794656) (lf 972865490711117960) (lf 972865490711117960)) (lf 16980123805) (lf 68725718556701) (lf 16443547861)) (node (node (lf 7084274890716363292816) (lf 13423370312) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 8412670172896167502018) (lf 9445746397716005191840) (lf 140204578824415))) (node (node (node (lf 1237127) (lf 3293515) (lf 1237127) (lf 1237127)) (lf 11611234469) (lf 8265082710607389065360) (lf 7449976939)) (node (node (lf 46732801122323) (lf 139648178307096) (lf 46732801122323) (lf 46732801122323)) (lf 105015642841255) (lf 53332287332425) (lf 4169459615997977296944)) (node (node (lf 1286173) (lf 15033172020) (lf 1286173) (lf 1286173)) (lf 106115691372719) (lf 9298167940976811344076) (lf 16577781943)) (node (node (lf 8338730055520019054755) (lf 13893173320) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 3837319128084159954952) (lf 1876069) (lf 8658083953))) (node (node (node (lf 110512261243017) (lf 11274616839) (lf 110512261243017) (lf 110512261243017)) (lf 11879702695) (lf 51132995624981) (lf 68727060930637)) (node (node (lf 702645114753925252) (lf 126454307012636) (lf 702645114753925252) (lf 702645114753925252)) (lf 450613) (lf 123709622395033) (lf 8892402629997261095088)) (node (node (lf 10805829787) (lf 125356540198966) (lf 10805829787) (lf 10805829787)) (lf 4362592289) (lf 140202833862875) (lf 16980598971)) (node (node (lf 1026915284114751620) (lf 15302516836) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1925325) (lf 9003056068993060733092) (lf 141304359002337)))) (node (node (node (node (lf 1597573) (lf 3293443) (lf 1597573) (lf 1597573)) (node (lf 92919941079177) (lf 139652339056726) (lf 92919941079177) (lf 92919941079177)) (lf 15906611405) (lf 7047274597)) (node (node (lf 1187857) (lf 15033491552) (lf 1187857) (lf 1187857)) (lf 97318390276241) (lf 8117540287063797563540) (lf 9298240007368015970476)) (node (node (lf 119307280507029) (lf 138549740404776) (lf 119307280507029) (lf 119307280507029)) (lf 549473243359428634) (lf 68725987057755) (lf 2023651)) (node (node (lf 106113677910169) (lf 109964048269376) (lf 106113677910169) (lf 106113677910169)) (lf 97926090784102505085681668) (lf 123710025179345) (lf 16980549853))) (node (node (node (lf 11074117765) (lf 3326247) (lf 11074117765) (lf 11074117765)) (lf 96218878664867) (lf 62128917192721) (lf 128108608659657)) (node (node (lf 1543675923) (lf 10201096216) (lf 1543675923) (lf 1543675923)) (lf 3959873587) (lf 9076770979996205891734) (lf 140203773485287)) (node (node (lf 50031738724379) (lf 16912842876) (lf 50031738724379) (lf 50031738724379)) (lf 138550948757660) (lf 139103322218715) (lf 974951)) (node (node (lf 2885984291) (lf 15033172035) (lf 2885984291) (lf 2885984291)) (lf 1630279) (lf 1859683) (lf 140203773386943))) (node (node (node (lf 40133852274697) (lf 3277151) (lf 40133852274697) (lf 40133852274697)) (lf 15906218149) (lf 5839167571) (lf 7181459499)) (node (node (lf 29139004465157) (lf 100066027552796) (lf 29139004465157) (lf 29139004465157)) (lf 135802505322663) (lf 6510288969) (lf 141303419363565)) (node (node (lf 10805813397) (lf 16912449588) (lf 10805813397) (lf 10805813397)) (lf 140200686117023) (lf 9298167940976408625308) (lf 2056315)) (node (node (lf 55528894275589) (lf 125357748158536) (lf 55528894275589) (lf 55528894275589)) (lf 128107668906181) (lf 486445941139456036) (lf 70927023743041))) (node (node (node (lf 95117487743109) (lf 1105972) (lf 95117487743109) (lf 95117487743109)) (lf 12819226795) (lf 414379549934632980) (lf 139104396091627)) (node (node (lf 84022336846697872777953286) (lf 11544100904) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3691323417) (lf 6376104027) (lf 1007735)) (node (node (lf 10671579287) (lf 139650191573046) (lf 10671579287) (lf 10671579287)) (lf 141300197744817) (lf 140202833862815) (lf 16846250171)) (node (node (lf 56628540153895) (lf 16912449615) (lf 56628540153895) (lf 56628540153895)) (lf 1925315) (lf 4353927054535982596166) (lf 141304358772929)))) (node (node (node (node (lf 1597587) (lf 3211535) (lf 1597587) (lf 1597587)) (node (lf 128104447402121) (lf 138553498501216) (lf 128104447402121) (lf 128104447402121)) (lf 663631) (lf 62129454243913)) (node (node (lf 9731940489) (lf 16107044871) (lf 9731940489) (lf 9731940489)) (lf 132503030833297) (lf 9003002018649834291348) (lf 69826572574823)) (node (node (lf 88520954912905) (lf 12483657786) (lf 88520954912905) (lf 88520954912905)) (lf 12953542829) (lf 68725718605853) (lf 2056403)) (node (node (lf 106113677893785) (lf 117660629778496) (lf 106113677893785) (lf 106113677893785)) (lf 125907840344261) (lf 123709890961569) (lf 69826438225983))) (node (node (node (lf 13221798021) (lf 3350935) (lf 13221798021) (lf 13221798021)) (lf 129204361715875) (lf 132506252353741) (lf 128108608430249)) (node (node (lf 10403094675) (lf 13892780056) (lf 10403094675) (lf 10403094675)) (lf 12550824099) (lf 53332287348821) (lf 8855513644349823500462)) (node (node (lf 102815008776339) (lf 12885426228) (lf 102815008776339) (lf 102815008776339)) (lf 69823350956087) (lf 123709890928845) (lf 8523800663)) (node (node (lf 6644129827) (lf 15435874371) (lf 6644129827) (lf 6644129827)) (lf 7896134315035445444742) (lf 7181492323) (lf 9445881521099197104318))) (node (node (node (lf 92918464454789) (lf 3285391) (lf 92918464454789) (lf 92918464454789)) (lf 1433647) (lf 5839151123) (lf 15906726059)) (node (node (lf 83418980732527781374738436) (lf 13087506460) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1107989974220161190) (lf 119311441764553) (lf 132507192074417)) (node (node (lf 14832345229) (lf 12214362166) (lf 14832345229) (lf 14832345229)) (lf 140200551866543) (lf 69825498701911) (lf 8389615675)) (node (node (lf 125905424130211) (lf 139651399532616) (lf 125905424130211) (lf 125905424130211)) (lf 8560226109437932765320) (lf 130307497681061) (lf 8658067521))) (node (node (node (lf 918820095555379332) (lf 12885426183) (lf 918820095555379332) (lf 918820095555379332)) (lf 8781505959783715651750) (lf 119311307530437) (lf 139104127639725)) (node (node (lf 100615985504407) (lf 105564391079976) (lf 100615985504407) (lf 100615985504407)) (lf 4362510361) (lf 14967087323) (lf 1007699)) (node (node (lf 14966579351) (lf 12482895930) (lf 14966579351) (lf 14966579351)) (lf 581699) (lf 8265145767599913156766) (lf 576529479968325724)) (node (node (lf 127004935774371) (lf 117661971955796) (lf 127004935774371) (lf 127004935774371)) (lf 6241787981) (lf 131407277777095) (lf 141303419248833)))) (node (node (node (node (lf 4630585349) (lf 3195157) (lf 4630585349) (lf 4630585349)) (node (lf 792726454291169416) (lf 138553766936676) (lf 792726454291169416) (lf 792726454291169416)) (lf 1712335) (lf 62129454227529)) (node (node (lf 10805715081) (lf 17046757502) (lf 10805715081) (lf 10805715081)) (lf 132504104607889) (lf 4353827965996922093590) (lf 69826438291503)) (node (node (lf 7969714099905612644488) (lf 1409103) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16980074669) (lf 68725987057741) (lf 1728691)) (node (node (lf 106113677861009) (lf 131954281152576) (lf 106113677861009) (lf 106113677861009)) (lf 125908377247941) (lf 123709622460577) (lf 4722938507099913306174))) (node (node (node (lf 188423) (lf 3162443) (lf 188423) (lf 188423)) (lf 1053944579064430763) (lf 123709085524113) (lf 132506789159081)) (node (node (lf 12013723795) (lf 125354526933016) (lf 12013723795) (lf 12013723795)) (lf 29140413874196) (lf 53332287348809) (lf 1974385)) (node (node (lf 981871590655615122) (lf 647220) (lf 981871590655615122) (lf 981871590655615122)) (lf 69823216705583) (lf 123709890863261) (lf 17114783975)) (node (node (lf 15235063971) (lf 16913031292) (lf 15235063971) (lf 15235063971)) (lf 44535120453701) (lf 15369789603) (lf 8658083965))) (node (node (node (lf 110512261111941) (lf 10200743943) (lf 110512261111941) (lf 110512261111941)) (lf 7449485359) (lf 14698602707) (lf 1941613)) (node (node (lf 86321931657349) (lf 116558702215196) (lf 86321931657349) (lf 86321931657349)) (lf 9076653868811560468630) (lf 119311441666201) (lf 132507057660081)) (node (node (lf 6375612447) (lf 13893025846) (lf 6375612447) (lf 6375612447)) (lf 7084410014100092207262) (lf 69825364418591) (lf 8255135803)) (node (node (lf 125905424130181) (lf 14362992726) (lf 125905424130181) (lf 125905424130181)) (lf 12175328519692063703106) (lf 134705543946405) (lf 8657969217))) (node (node (node (lf 9961593105864873607174) (lf 1597575) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11215908654132681310224) (lf 121510599237829) (lf 139104396091597)) (node (node (lf 118209782145171) (lf 11274936360) (lf 118209782145171) (lf 118209782145171)) (lf 434201) (lf 14967070931) (lf 679987)) (node (node (lf 53328528793629) (lf 123157785346106) (lf 53328528793629) (lf 53328528793629)) (lf 1630403) (lf 4722803383716721393744) (lf 70377133670492)) (node (node (lf 100617059360931) (lf 131955623329876) (lf 100617059360931) (lf 100617059360931)) (lf 7315628109) (lf 9076870068535266394310) (lf 1157564758318907584))))) (node (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 8486322024707295297670) (lf 126458199326806) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14832738501) (lf 9076870067985174806694)) (node (node (lf 1433735) (lf 14228185172) (lf 1433735) (lf 1433735)) (lf 132503030849705) (lf 134705007206597) (lf 130307497500845)) (node (node (lf 1253401) (lf 125355600674856) (lf 1253401) (lf 1253401)) (lf 279255615845777434) (lf 9224371956933029675162) (lf 2007251)) (node (node (lf 53330676293649) (lf 139650460008506) (lf 53330676293649) (lf 53330676293649)) (lf 55530505183301) (lf 123710025212113) (lf 17249050869))) (node (node (node (lf 11074084997) (lf 3309861) (lf 11074084997) (lf 11074084997)) (node (lf 1044931881915941000) (lf 138554572243056) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 53331750395977) (lf 7584161833)) (node (node (lf 14027202705) (lf 100065759117336) (lf 14027202705) (lf 14027202705)) (lf 3959857203) (lf 9076798002144061571270) (lf 140203907735783)) (node (node (lf 1269787) (lf 15302230116) (lf 1269787) (lf 1269787)) (lf 16979959965) (lf 68725718491165) (lf 138554908639444)) (node (node (lf 8264866511433774596240) (lf 1597519) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 7822338331541218279556) (lf 9445746397716005126304) (lf 140204578824383))) (node (node (node (lf 1368199) (lf 3342667) (lf 1368199) (lf 1368199)) (lf 130303739125925) (lf 8855378520966094717072) (lf 7315742819)) (node (node (lf 29139004497941) (lf 92369446043676) (lf 29139004497941) (lf 29139004497941)) (lf 105015642841239) (lf 6510288981) (lf 4722875450107926020144)) (node (node (lf 51129237069845) (lf 15301640244) (lf 51129237069845) (lf 51129237069845)) (lf 106115691372703) (lf 9298167940976811344028) (lf 16577650871)) (node (node (lf 1351717) (lf 116561655005256) (lf 1351717) (lf 1351717)) (lf 114912455614661) (lf 55531981545509) (lf 8658083937))) (node (node (node (lf 7379382255801213173892) (lf 11275395112) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819243183) (lf 46734814781461) (lf 68726792429645)) (node (node (lf 954848892909928580) (lf 131951865233436) (lf 954848892909928580) (lf 954848892909928580)) (lf 4362526761) (lf 1008925627905638600) (lf 9445818464107209818288)) (node (node (lf 10805829783) (lf 126456051843126) (lf 10805829783) (lf 10805829783)) (lf 576496490592469024) (lf 123710025195679) (lf 17114816747)) (node (node (lf 1026915284316102788) (lf 15436734566) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 1794255) (lf 9003074083391570215076) (lf 141304359002305)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 128104447402149) (lf 125359358771296) (lf 128104447402149) (lf 128104447402149)) (lf 14832738445) (lf 57731273498697)) (node (node (lf 3288473609) (lf 15301640199) (lf 3288473609) (lf 3288473609)) (lf 132503030833321) (lf 9003002018649834406036) (lf 1957999)) (node (node (lf 88520954929289) (lf 139649252048936) (lf 88520954929289) (lf 88520954929289)) (lf 549471593488007194) (lf 53332555816989) (lf 2023635)) (node (node (lf 123705863954585) (lf 12885549120) (lf 123705863954585) (lf 123705863954585)) (lf 97926681079912863791333380) (lf 123710025113761) (lf 9445872513900345131228))) (node (node (node (lf 13221601413) (lf 3195179) (lf 13221601413) (lf 13221601413)) (lf 129204361732267) (lf 123709085556937) (lf 128108608659625)) (node (node (lf 3422724115) (lf 13087473688) (lf 3422724115) (lf 3422724115)) (lf 12550856883) (lf 9076798002144061472918) (lf 131407411994799)) (node (node (lf 87421711769747) (lf 17047060606) (lf 87421711769747) (lf 87421711769747)) (lf 138551351410844) (lf 123709890977949) (lf 974935)) (node (node (lf 3422855203) (lf 15033983072) (lf 3422855203) (lf 3422855203)) (lf 56630687899719) (lf 6913040483) (lf 9445881521099734106334))) (node (node (node (lf 40134926016521) (lf 3318163) (lf 40134926016521) (lf 40134926016521)) (lf 130303739076749) (lf 6107603027) (lf 16040960235)) (node (node (lf 46732801187861) (lf 102265050841116) (lf 46732801187861) (lf 46732801187861)) (lf 135802505322647) (lf 6510288921) (lf 132507192107217)) (node (node (lf 14832378013) (lf 17046683700) (lf 14832378013) (lf 14832378013)) (lf 105015911309487) (lf 1826911) (lf 8523849851)) (node (node (lf 10773132748219717271556) (lf 126457259802696) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 128107668971721) (lf 468429893160960036) (lf 70927023611969))) (node (node (node (lf 95118293082253) (lf 12214255623) (lf 95118293082253) (lf 95118293082253)) (lf 12819226791) (lf 396363501956268052) (lf 132507057873069)) (node (node (lf 87421443301523) (lf 11274715176) (lf 87421443301523) (lf 87421443301523)) (lf 450601) (lf 6241869851) (lf 974947)) (node (node (lf 12819095707) (lf 105565599039546) (lf 12819095707) (lf 12819095707)) (lf 17248559281) (lf 140202699612375) (lf 16846119099)) (node (node (lf 88858040197222780681601030) (lf 16913129596) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1925339) (lf 4353927054535982596134) (lf 141304224686305)))) (node (node (node (node (lf 1597603) (lf 3260687) (lf 1597603) (lf 1597603)) (node (lf 97318121808009) (lf 139653010145376) (lf 97318121808009) (lf 97318121808009)) (lf 647239) (lf 7047274569)) (node (node (lf 10805715085) (lf 16107233392) (lf 10805715085) (lf 10805715085)) (lf 106114751733905) (lf 1761367) (lf 62129856897071)) (node (node (lf 119307817394325) (lf 12886310976) (lf 119307817394325) (lf 119307817394325)) (lf 12953542813) (lf 53332555767885) (lf 2056371)) (node (node (lf 123705863938201) (lf 123158187999296) (lf 123705863938201) (lf 123705863938201)) (lf 125908377215173) (lf 141302345474257) (lf 4722938507100450308190))) (node (node (node (lf 7231862348606289805445) (lf 3178821) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 129205167022243) (lf 123709085556881) (lf 132506789388489)) (node (node (lf 12013707411) (lf 116558433779736) (lf 12013707411) (lf 12013707411)) (lf 12550824083) (lf 48934106603593) (lf 9372026984762365821102)) (node (node (lf 120407194820755) (lf 548916) (lf 120407194820755) (lf 120407194820755)) (lf 69823350956079) (lf 139103322218709) (lf 8523800631)) (node (node (lf 11208532131) (lf 15436636262) (lf 11208532131) (lf 11208532131)) (lf 8486430125394151096454) (lf 6913024035) (lf 9445881518900173848766))) (node (node (node (lf 110510650499205) (lf 3309935) (lf 110510650499205) (lf 110510650499205)) (lf 3288719403) (lf 14430150867) (lf 16846282987)) (node (node (lf 86321931657363) (lf 109961632350236) (lf 86321931657363) (lf 86321931657363)) (lf 1107989974220161174) (lf 119311441764505) (lf 132507191877809)) (node (node (lf 8117288054694580748428) (lf 13087719478) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 140200551866527) (lf 53332690001951) (lf 8523833451)) (node (node (lf 125905692565667) (lf 14227767375) (lf 125905692565667) (lf 125905692565667)) (lf 8560262138234951729288) (lf 125909316706469) (lf 70926889525345))) (node (node (node (lf 918828892453732493) (lf 12886007872) (lf 918828892453732493) (lf 918828892453732493)) (lf 1450033) (lf 121510330785989) (lf 139104396091621)) (node (node (lf 118208171548823) (lf 11274838056) (lf 118208171548823) (lf 118208171548823)) (lf 532533) (lf 14832853203) (lf 1007667)) (node (node (lf 14966841503) (lf 13893058618) (lf 14966841503) (lf 14966841503)) (lf 680003) (lf 9371954918371161129118) (lf 70377133785196)) (node (node (lf 100617059377319) (lf 123159530176596) (lf 100617059377319) (lf 100617059377319)) (lf 7315529805) (lf 131407277777063) (lf 1157564759124345056)))) (node (node (node (node (lf 2483200005) (lf 3227925) (lf 2483200005) (lf 2483200005)) (node (lf 1044931881915957412) (lf 139653278580836) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1695943) (lf 7047258185)) (node (node (lf 11879456905) (lf 85772107743256) (lf 11879456905) (lf 11879456905)) (lf 7084346957107568115856) (lf 4353854988144777674774) (lf 110621361578709332567638062)) (node (node (lf 972865490711134356) (lf 1695916) (lf 972865490711134356) (lf 972865490711134356)) (lf 16980074653) (lf 53332555702301) (lf 9224480056518695862450)) (node (node (lf 123705863905425) (lf 138551351017536) (lf 123705863905425) (lf 123705863905425)) (lf 117111747289221) (lf 141302345375905) (lf 4722938504900890050622))) (node (node (node (lf 319495) (lf 3195211) (lf 319495) (lf 319495)) (lf 1053944578930204834) (lf 132505178546321) (lf 1080992019110461640)) (node (node (lf 12013756563) (lf 126454038577176) (lf 12013756563) (lf 12013756563)) (lf 1499191) (lf 6510288983) (lf 62129856946257)) (node (node (lf 981886983952629915) (lf 1695796) (lf 981886983952629915) (lf 981886983952629915)) (lf 69823216705567) (lf 139103322218653) (lf 17114783959)) (node (node (lf 11476983971) (lf 17046683715) (lf 11476983971) (lf 11476983971)) (lf 3837319128084159971396) (lf 15772475619) (lf 70927023841393))) (node (node (node (lf 92919001391241) (lf 10201653272) (lf 92919001391241) (lf 92919001391241)) (lf 7449468971) (lf 14430134419) (lf 68727060930667)) (node (node (lf 117108525703317) (lf 117658213859356) (lf 117108525703317) (lf 117108525703317)) (lf 4362526773) (lf 123709622493385) (lf 141303419314385)) (node (node (lf 2080595991) (lf 116560447045686) (lf 2080595991) (lf 2080595991)) (lf 9371810785588751483038) (lf 105784551419033653416149022) (lf 17114833147)) (node (node (lf 125905692565637) (lf 15033172047) (lf 125905692565637) (lf 125905692565637)) (lf 1695949) (lf 9003074085041039229124) (lf 8657838145))) (node (node (node (lf 1187975) (lf 13422878792) (lf 1187975) (lf 1187975)) (lf 97318524526761) (lf 134705007239381) (lf 139104396091565)) (node (node (lf 118209782210711) (lf 13892911144) (lf 118209782210711) (lf 118209782210711)) (lf 532521) (lf 16846151899) (lf 549504032302579762)) (node (node (lf 53330676293663) (lf 125356808634426) (lf 53330676293663) (lf 53330676293663)) (lf 1728707) (lf 4722803383716721393696) (lf 17249050875)) (node (node (lf 127005875298467) (lf 138552693194836) (lf 127005875298467) (lf 127005875298467)) (lf 14027432133) (lf 9076870068535266394278) (lf 1157563658807279808))))) (node (node (node (node (node (lf 1204357) (lf 3260675) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 131955757547606) (lf 1384489) (lf 1384489)) (lf 15906480325) (lf 1908841)) (node (node (lf 1433759) (lf 14362402902) (lf 1433759) (lf 1433759)) (lf 132504104607919) (lf 121510330671253) (lf 139104127393965)) (node (node (lf 88520954929301) (lf 126455112319016) (lf 88520954929301) (lf 88520954929301)) (lf 549473243359494186) (lf 1810525) (lf 2007219)) (node (node (lf 88521357631641) (lf 12885450816) (lf 88521357631641) (lf 88521357631641)) (lf 55531042054213) (lf 141302345490653) (lf 17249050861))) (node (node (node (lf 13221568645) (lf 3211559) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 139654083887216) (lf 1400875) (lf 1400875)) (lf 62128917192777) (lf 7047028777)) (node (node (lf 7674638256168252833928) (lf 102264782405656) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3557187619) (lf 8191327264458147414166) (lf 132507192058031)) (node (node (lf 32437673631771) (lf 15436447846) (lf 32437673631771) (lf 32437673631771)) (lf 105565599924380) (lf 105181121531399715726917660) (lf 2023543)) (node (node (lf 8265006124671624773776) (lf 14228676692) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 8412634141899923931268) (lf 9445746397715736690848) (lf 140204578693311))) (node (node (node (lf 1630343) (lf 3277149) (lf 1630343) (lf 1630343)) (lf 11879686309) (lf 8855446076609906966672) (lf 7315742763)) (node (node (lf 46731190542357) (lf 11544002588) (lf 46731190542357) (lf 46731190542357)) (lf 100617327796375) (lf 5973385289) (lf 4722875450107657584688)) (node (node (lf 10537361557) (lf 15435874356) (lf 10537361557) (lf 10537361557)) (lf 140200686117047) (lf 9298167940976811278492) (lf 1056857)) (node (node (lf 55528894275619) (lf 117661166649416) (lf 55528894275619) (lf 55528894275619)) (lf 128107132035269) (lf 59930162274341) (lf 8658083905))) (node (node (node (lf 7379454313395251101828) (lf 1409159) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040468655) (lf 51132995510293) (lf 13429734148749317144652)) (node (node (lf 1237015) (lf 138548935098396) (lf 1237015) (lf 1237015)) (lf 4362526745) (lf 977398781112287384) (lf 9445818464106941382832)) (node (node (lf 12819112095) (lf 131953610063926) (lf 12819112095) (lf 12819112095)) (lf 12953575601) (lf 140202833862871) (lf 17114816731)) (node (node (lf 1368103) (lf 16107044943) (lf 1368103) (lf 1368103)) (lf 1925327) (lf 9003074085041038983332) (lf 141304358904033)))) (node (node (node (node (lf 1335431) (lf 3227913) (lf 1335431) (lf 1335431)) (node (lf 97318121824393) (lf 126458870415456) (lf 97318121824393) (lf 97318121824393)) (lf 15906480269) (lf 57731273498665)) (node (node (lf 5435957257) (lf 15301927012) (lf 5435957257) (lf 5435957257)) (lf 106114751766673) (lf 9002984002601856041108) (lf 62129856929895)) (node (node (lf 119307817394327) (lf 1409076) (lf 119307817394327) (lf 119307817394327)) (lf 12819325099) (lf 68725718605909) (lf 2023603)) (node (node (lf 123708011454623) (lf 13893107776) (lf 123708011454623) (lf 123708011454623)) (lf 97926681115943859833552900) (lf 123709890961617) (lf 2089087))) (node (node (node (lf 11074183301) (lf 3326251) (lf 11074183301) (lf 11074183301)) (lf 102815948431523) (lf 132505178579145) (lf 132506789404873)) (node (node (lf 3422740499) (lf 109961363914776) (lf 3422740499) (lf 3422740499)) (lf 12282388643) (lf 9076798001593970114710) (lf 140203773452463)) (node (node (lf 102815008792731) (lf 12214255668) (lf 102815008792731) (lf 102815008792731)) (lf 1564735) (lf 139103053766869) (lf 974903)) (node (node (lf 6644080675) (lf 15301640259) (lf 6644080675) (lf 6644080675)) (lf 98531217821735768159698950) (lf 7181475939) (lf 9445881521099734106302))) (node (node (node (lf 79790579942186610048679940) (lf 3342687) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906218125) (lf 5704933395) (lf 15906726115)) (node (node (lf 46732801122309) (lf 105563585773596) (lf 46732801122309) (lf 46732801122309)) (lf 135801968320663) (lf 5973286937) (lf 132507192107185)) (node (node (lf 10537312397) (lf 102266795671606) (lf 10537312397) (lf 10537312397)) (lf 105015911309471) (lf 53332690034775) (lf 8389615723)) (node (node (lf 10773348921001831055364) (lf 131954818023496) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 8560262142083443769540) (lf 486445941139210276) (lf 8658067569))) (node (node (node (lf 112711552868493) (lf 12214919222) (lf 112711552868493) (lf 112711552868493)) (lf 16040452263) (lf 414377900465750036) (lf 139104127639781)) (node (node (lf 100615582834835) (lf 100066832859176) (lf 100615582834835) (lf 100615582834835)) (lf 450585) (lf 8255168603) (lf 974931)) (node (node (lf 14966579355) (lf 13087752250) (lf 14966579355) (lf 14966579355)) (lf 1153027620231053472) (lf 140202699612319) (lf 2072701)) (node (node (lf 96218610196643) (lf 17046683727) (lf 96218610196643) (lf 96218610196643)) (lf 1053962173398220994) (lf 4353900032388126785574) (lf 141304224686273)))) (node (node (node (node (lf 873787397950718084) (lf 3293455) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128104984289445) (lf 126459138850916) (lf 128104984289445) (lf 128104984289445)) (lf 778319) (lf 7047274537)) (node (node (lf 11879456909) (lf 16912539772) (lf 11879456909) (lf 11879456909)) (lf 132504104607913) (lf 4353854988144777773126) (lf 69826572574767)) (node (node (lf 119307280490633) (lf 1597612) (lf 119307280490633) (lf 119307280490633)) (lf 16980123835) (lf 68725987057749) (lf 1859795)) (node (node (lf 123705863938193) (lf 125357211287616) (lf 123705863938193) (lf 123705863938193)) (lf 117111478853765) (lf 123709890896033) (lf 4722938507100450308158))) (node (node (node (lf 1105927) (lf 3227973) (lf 1105927) (lf 1105927)) (lf 837765199746654370) (lf 132505178579089) (lf 132506789388457)) (node (node (lf 14161191059) (lf 117657945423896) (lf 14161191059) (lf 14161191059)) (lf 837769598262853778) (lf 5973401685) (lf 9372026984762097385646)) (node (node (lf 120409073868947) (lf 1597492) (lf 120409073868947) (lf 120409073868947)) (lf 69823350956063) (lf 123709890928797) (lf 7986798679)) (node (node (lf 11476967587) (lf 16107724912) (lf 11476967587) (lf 11476967587)) (lf 8486466157489704943750) (lf 15504023779) (lf 9408965512754617893054))) (node (node (node (lf 92919001325701) (lf 3252619) (lf 92919001325701) (lf 92919001325701)) (lf 3288719399) (lf 14698586323) (lf 16040943787)) (node (node (lf 117108257235091) (lf 10469629980) (lf 117108257235091) (lf 117108257235091)) (lf 1107986125593821334) (lf 123709622509769) (lf 141303419347177)) (node (node (lf 1302559) (lf 109963377180726) (lf 1302559) (lf 1302559)) (lf 140200551833775) (lf 69825498701855) (lf 8523833435)) (node (node (lf 95119098552453) (lf 14228774996) (lf 95119098552453) (lf 95119098552453)) (lf 8560262142083443769480) (lf 134706081112293) (lf 70926889394241))) (node (node (node (lf 918828892453707908) (lf 1597447) (lf 918828892453707908) (lf 918828892453707908)) (lf 62125695688745) (lf 121510330785941) (lf 132507057823949)) (node (node (lf 118209782161559) (lf 13087604776) (lf 118209782161559) (lf 118209782161559)) (lf 3557105689) (lf 16846135515) (lf 811091)) (node (node (lf 8191210140627843104918) (lf 116560715481146) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 811075) (lf 9371950412022486253726) (lf 70377133785180)) (node (node (lf 127005338443943) (lf 125358553464916) (lf 127005338443943) (lf 127005338443943)) (lf 6241755205) (lf 128108608413863) (lf 1157564759124345024)))) (node (node (node (node (lf 4630683653) (lf 3211543) (lf 4630683653) (lf 4630683653)) (node (lf 8560081976655523119240) (lf 131956831289446) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1827023) (lf 7047258153)) (node (node (lf 14026940553) (lf 92369177608216) (lf 14026940553) (lf 14026940553)) (lf 8855234388183685070992) (lf 119311441748167) (lf 132507192090855)) (node (node (lf 972861642219094152) (lf 14228488276) (lf 972861642219094152) (lf 972861642219094152)) (lf 12953428125) (lf 68725987057693) (lf 16980549861)) (node (node (lf 123708011454617) (lf 139650862661696) (lf 123708011454617) (lf 123708011454617)) (lf 125907840311429) (lf 9445746397716005191888) (lf 141304358887615))) (node (node (node (lf 581639) (lf 3244363) (lf 581639) (lf 581639)) (lf 1053944579064422562) (lf 132506252353681) (lf 1049465172316979368)) (node (node (lf 7748434236364146507923) (lf 131951596797976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 34638307581975) (lf 5973401673) (lf 62129856716849)) (node (node (lf 981886983818403986) (lf 14227767348) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115691405495) (lf 139103053717709) (lf 17114783927)) (node (node (lf 12013854883) (lf 17047249022) (lf 12013854883) (lf 12013854883)) (lf 3837319124235667931144) (lf 15504007331) (lf 70927023841377))) (node (node (node (lf 110511187435657) (lf 10469212167) (lf 110511187435657) (lf 110511187435657)) (lf 7449468967) (lf 14698569875) (lf 68726792478821)) (node (node (lf 117108257235077) (lf 123155772080156) (lf 117108257235077) (lf 117108257235077)) (lf 3691421737) (lf 123709622493337) (lf 9445818464107210014928)) (node (node (lf 6375596055) (lf 117659958689846) (lf 6375596055) (lf 6375596055)) (lf 1581121) (lf 105785658228184424664121374) (lf 16980599019)) (node (node (lf 774711505958748292) (lf 15034081376) (lf 774711505958748292) (lf 774711505958748292)) (lf 1679555) (lf 9003074085041039229092) (lf 70926084087873))) (node (node (node (lf 1302673) (lf 1105999) (lf 1302673) (lf 1302673)) (lf 106114751783085) (lf 121510599237781) (lf 132507057627309)) (node (node (lf 6715326495144419672198) (lf 116559507521576) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 532505) (lf 14967070875) (lf 2023669)) (node (node (lf 53328528777241) (lf 126456320278586) (lf 53328528777241) (lf 53328528777241)) (lf 1859779) (lf 4722803383716452892704) (lf 139105067180253)) (node (node (lf 127005875364007) (lf 139652204838996) (lf 127005875364007) (lf 127005875364007)) (lf 14832771277) (lf 8781695141208057757862) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p2477551 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f6e53c82d497b31c342444bd78a8212325eac45509a612325e9c52f0a092ae616b82d504da2ae25e8c44b17812f3e31b8a1c979b1c6c24744938fb22e7a245c48b0e0a124a5e5c70905a52f2622584b5178f0e1c2364bc580c60f525e1c5b30b6a292a5e0c51708d52efe379846a977b079c16b4bbb870e2e525dcc3ad0bdd2ede147827f0111204e409807a976b0ff43744baf85f6230a5bfc75d175e2dfa5d9c3ad176316b42f54baf8eba2eb617a894c97571c4c38085a907fa12220b7c16f02812ea607880be974f07e41694ba5889611aa5d1c4090bc92e8631485de973f109c2c04b9d81f60b5a5cdc72f12d52e6641f83da972f089c1834b958b5a17225c9c7130e122e4607b84aa971f033428c8b8b89862e2a5c6c38715592e2e1c3847097130cbc1694b87870211c25c2c72b14452e0e38887010c72177a5c0c0f705a92dee31685de8b8b1d744a685c516f6282a5bfc99f16fb0c844964b7b8eba27c444d89bf0ec21c54389870905f20b8c17d82f5121a25ac461899f01ee2b0416b82d503f20d14044819b00ba048426c84db0aea0ed42574afb824a089c18645c58eba171406688e9064a24b22e2c75d137e27c457d85c50d0e24b22e2c44b096e17142364b79821a086a2e2c75d0ec62614152844b0e5a17125bbc63b0dd117161c0874b0e221c0437e82bb038a17142f28a1c96eb07c4169484187361792404c3db101221025b9c1e70bdd2dc638987010722134c2444b6f84d206f411f4a4d8e3e1c442dc8a4d0f192db61cc85e2967b16dc3168b3c96d72d440ed82210bbe178c20380270749299e0c68a6696d303dc16b811d02422d9e0118a7896cb03dc16b4b638c5a087223cc47907492d56399874d161107962978b5483c3078400481e496c302cc27c813a96bf066c14a836e96bb19843ba4b5b83b608825acc169014202225abc39b09112d5622b849096a716dc1ca862b0bc52d4639181db0742178a5a7c0f509512d36352873b0dce0a1c1a5856b0f692d2e3508b469693063c0d08ad6968f19ac36f4b458d3e16f42fd4b4388b612925a0c0f301112cfe3f9819f0b512cf60e985de9677141c3bb4b39850a022259bc669166b16e42ee4b3381be123a598c059072e0f5241dc6a503f217f2143c29b050e02223ffc7ff10760f6a597c0f7076212aa596c6930aa61e6a595c5ad0b952ca61db863307652c9e3a68774964b05b409c46498c8619242e44b2382de13fc2ba479d88961262047c3bf011e0ef23cdc79d0dd61e6a590c759060d2c7e0c9819513292c76137826704452c3e1448b0e96372abc4804b19914e0c4c4504b17872a177258ac2a1057504c60988a98907b20f41ed43558e7e0b521a9c35306aa0222589c9970cea266a588c5670e7a1ec253cc2af14f12c3e0e8821a961b04840a5811e901b20344224b0b854a0aea584c5530f312c1e13e8088960b051c1884b0386a20b52580c1f5069a0b4257fc71709192bf621685a895f71d7c3b083ee95f32b144a24af786920d2c0444af5844606d41124af38faa145c2c04af1867e0b52577c1f105ad2bb60fa808895d70a340ec822495a303545684ae983a60882573c8f315cb0c844754ae38d06177a570c6750bbd2b7e146867d0dd12b7639f835905a92b6e20384050f192b660fc822095af1aa40444ad58eba1e32569c76906212b460f88016959f1d4c3bb45f98bf21eda566c723072a178a565c1f1055e0b5a564c1f104352b1e1a3873f0f5d2b162d6860b0b992b0e00b837906f60f52560c1f5156f2adc1a18abf8e1e0b6255ec1f1055e0b4255dc2651573059c0444ab786860b4255ac28303ea088a559c28301112ac61128223036a078a54dc7230e2e16ec54d848e955f12dc556c44b08d92aae39e84a895531c843ae8a48954f0ec43004aa5954a0a24146899a954b245414b89289547138406b811e954314642628470905b216441649a7934e005a54fc43907ad2a7644289d701112a6e06b80169533116405f4a9792de21c400b4a958fc62652549c4e3033e0482548c2970dc12a3e479819f12052a3614b86e69517170438e4a8982de04ea543c3390f312a1603d83db1026216441e4a8388aa12aa540c51914ff060c2be4a7d8b6e18b42fe40b982d602e407f4a7b8a9a1e5253cc2b1002d29de0b685048a5b14ec29683ee94eb13044e34a7388aa1292538c65b0ee929be4c58a6d85ea24e2535c0d708b21232534c5230eed299e0ce8088939b185c4e64a45868e2912530ca6106dd299614b818b06dd298e04f821e903301ec406881894c3062c0cd808894bf147c2be4a5d92320c7c46a4a5b837a081252cc18f03420222522c34b052e022402e8a4494af0e042364a558cf2177a528c43f0b4928fe51f8a5094a718dc14c8225013e1ba2528c7b114a224e2402c003100a200a528c2f505c6262c1a38956949f0d1c1a88326949b14ac29c83ee9497000c1ed880310ae20fa524c5350f19291e1f68548948b088c11281b50409290e21f82990dcd28fe39f8a3f12ad29063a98774947f0b8c49c4a3d855e0b5251dc7650ece0fba51cc63103f2088a51bc38708d10fae1f58016946b14342a7857c946728cc25e84cb138d28ce50084bf139128c625e84cd116d28be4f984bd13e928b61ca8488945728ac50b8611143128ae30c860b143d0b9e16e82e71145) (ReplayFast.packedGroup 6 0x16245d78c6f0e7e1ecc3d8871518ae296413782d2975f2ebc39f87b10e2a315c16981f514b132b62568c6d17ba1ee41b74c6f8f7632b25eecbdd0f1e31ba5eec4ad17ba325262bc043008a226c39f82da97bb12b4636876f08c215142838c5706262f743f5873f06de1624658cc250f6207d4657c71505a5315e2568c6d0ede11842a485450a0e1fcc1b783130b122f7439f8c570f62010c654c71505a931b61a3833f18da0d1c3dd8bae895b1dbc2308545187632a41b783130f7212b2654c4610ede30ec65585490a0e0d1c6188ca9180e32b617c890c9957003402180050082039408c4ca9867e0d1c3b784611876152452385451946329e6368ca58f9e1eec5134ca380ba0d0c1a387f3087e28e43da86b9049e1b92194c329183f0bec454432999320ca42838c630a5a315460f88750ede11842a48aa505161f3c64fcaed055a31fa194c3291931306e35486e48653141c631852d18aa307c43a89890ede11842a4854505f622a41948a67033a07d457682d914f204340eb821a8653141c631852d18aa307c43a876f08c2152460d8aed055a0ca260dcc1b193d315639f8c54993f141c62a4c4b896212dc09080f7132530861a88c4a983f14b43b784610a921514631850705f622a46108c1f19330be44794c2190ea299c1ab8c54983f1dbc296887508c215246318507183e308c62a4c1f9932020403f835d18371dbc230852d0a8a318c60d805d119e03342838c2109b2307a64ccc630a0e0d4462a452d863e14b264ac2fb05f2227a629c0f7094d31466018089055a010c02282d0989f0d1c19f83451806313c6188c9513d1313e603889a980725d4601452d98c6314c4c789890a5a313c18c896d0a76141c64f8c511335313e62782650a0e328c1498c98994721d44c78c630a0e308c044899f069e1eec63f4ca180c6048a5b4c7270e5a2da426c899298a3326c5674c4f98a2266c6278c9f8f9e32762838ace992b1f3c5674c51992a314c4c789890a5a14ec631850718a2326e4c789890f721eec4cf873f14761a843d74c9598a6318c2838c951933266c3e78c50992f1d343b94c95931e262429688750a0e3154647c7e7191e308a629c31f18a5324e090805f1861324606d8057023131fe567896c98d319e42f34c6398d2318a63bc29b087e1b92634cc7708c21dbc63f87b90f9e1eec5f9831f0a920b8c437896712d6315c1488c2f18ce0dbc57b8349087e1ed402e8c690492093c10d84f509ee089452986e50bea081439287a9037f07040df871c991f10fc62c4c8d86821eca63fc50717e60b8c1898c7e9917156c2ac8a84990b0e1c2e4446588ca11a263bc50708c21dbc2a28c85122a248c3e88c7699131fa435286e0990b1dbc2308545063e3212643c4c7098a2722642c76f08c2314c2a24c838cf207642f34c818a0e31da60ac41f0836169a549c04300822a4a4b7c87112de30544bc44ad8fd631b2253c4a70e1a12b2636c507159e31b22a4c3dd07ca152240ac853102931fe567894e98fb0ffc2234b9b8e522e6a63dc4c5099222e263cc1c9124931de5678315122531d626284b7140131ce396872f12bd31c633f86e498df141c567831318db1ddc3a6898498d71d343cc4c69814e1034036854898cf0b8c17d88a498cb075c11243a986f20ea2615cc2b07520f62631c2e3122131864b7852d1199317e22584b718bb03342354c5b8286152262cc6a10cda1b9260ac4d71829315e2c481a114b22bdc35487b298ab301c4cf4c538a0e26543e88c51959e313e18c896c989b19843bd4c4b9882267a232c6f708ca1732624c0f10951311e1c08c0e8bc307642db85e0988b141c6034c438a0e31063a6877695db0b5416980f315d930fe0fa82d2987b0cfc1954c3b8326067c2a24c39805e039261bc0f700c62a4a5c2c729170930d60738498986710141ff83ce94f71a3453d4c31868a0d0c0444c158fd61cf42b385a707fe10ec51d8c14985f0b8c17c88ee985b1fac2c2856b050e1b924e6c9cd0c4e18544834c2b86f20dec1e749cd939a23e2614caf70ad61eca613c19f0fd6138c2d3856b050e010402383d6982703345d24b61868e1fac0cf836f0e7e1ec43d785850b0615ac1338c13013a048c090815101620cac5238b6101ca0ab4188800904712ace14a8ab2984b1cfc3d987b108421c5432a82d303f21aca611c35706b20222610c1230242030407b8c1f974a264a60ec43b0b4d306e43a898f0e7e12c426384b71316264c031856701ee0484254819d0e362ae260cc063182f03dc0904b6990ea2624396872b132626640fc8b68982b2bdc3d84c138b4e107c2b580890086010409047b580ba029a3d9c7b50e121eca608c769147614ec1954a4787c6291a607c7770de611a22f3c5e70e061782606c44b0935302e0fb86af0bf9152e31a85dc8a8b152c1f085449813016c5ad4c078e9a1eec3bb4beb8b6e2faa602c29706dd300e438808898031da44b78a3a97ff16dc2dc86b897fb2abc236899308921d1438e4bfb8e3e076c2ef4bf985322fde03082228a9f11442a7849697eb1d343df8798906f215c41b4bed8cc22fb25f9c2e312a12fc6031822297df039c24d480f90ae203a5f6c5170ef52fae39d86a50bf52fa638486ff0cf61e325f3c4ab095a116c2ba4be5881a01ca5f1c75317c3147c3bb4bdf908a0f6a5eecacf1309)) (q (ReplayFast.packedGroup 6 0x3fe02180fe94b709a452d4203808a080a359c4210d6508060228200840b01141024a2f98ea28ba2bac41f0ae90e8e1bc83a2874f0de41d346b188421ac235ac4210d691ade21086b68aef107c2bb4573883e15ca1dbc37b076d0ece1bd83b28d73108435c43b586f60ed20e7c41f164502e602180b8819f107c20d8aba80db01b413f8b0f17ba0bec06781cf113a30ec45341cf896e131426384b105f22abc5b38523183223f447b8901120623e407b8c93039d306625b84c7096230dc6108c41141630644e94c37896231d460c8c8697870d1c3f4836e96cf231446a88df186e2372557c2e3119630ec4a74a798d2623362d685ec819f033c29180cd035d20364bf861512e106be5df8776819f0be417d82e3119a22744658acf0ea60a9446288d911ae234442f88d30a2e143c29088df184223a4394880d11ca2d7447081d9187a073c46e844b0dfa06bc06780c31786238c0fc8b62835f1d4c1528b0b08961ca437e8b27035e19144128a79109a210a0e7c4d90e8a03dc090811d16ce0b520d7c44b155e1bf401081af039d30f639488d9065e30c402e821b03f228ec471480d98421fcc1b783451862328c21f83ed101930861a387eb06dd30463f58bfd8ace168a5eec31300d92f6e2918c40978b1d041d885fa96d303a424c4b1f87622f1240ac81500f52c3e18f806c960f1cfc3b487b694f3143c53c4afb8e161bfc2f248019002000a568c05304352aee2d089de94f314841ed4a3b8d261e5a422c05d161d18961bb86fc8c3f187c3128a18907f145c3b94403870e0ef2036c27f131e21d45f9806d08061ee43e887cf0f7626544cd899f0526164439f8c230ad61ec43d987150daa16940b28ab8880701b45f98875131e100c050882f107e233c29182fb18aa22a417c88f304fa2bb453382ad188d20fe0368403014221d44c782fb05f222a44798187160d20be0508aba880701b45f98875131e100c41788cf0a460bec62a88a905f223cc1458c9e905f100c0368bf310ea263c4c482fb05f222a4479827d051602240798c91157a29e400b82d101aa083c08c44ed8a2e1dda201c403119e148c63f806d04ca2fcc43a898f069e02241458c98880701b41328bf310ea263c4c4827f0ede0c644b6875309da265417d82f9115223cc552828d05162d746118089132e1fdc0ba816d03b2168c2d284e3088a10041fe84030bce0554108824101aa036c53c8017100716ec0e144ed86322f744b6406d80da307a231c7110bf9089e07d82d480db2fcc43a898f04fe304403687b90fa21f3c3dd89951336267c113819d14ce308c3548463086631c2113c7bb133e1cfc3e7899b0fa226543dc8875131e26241138463086619fc2d285a90dca15ac354808909da01bc05344ed80a204445ed44638f76267c39f87cf13361f444ca87b9131e262464d8a3b07de158c3d842279842308a036cc1112da01b45ee8b1f187901b65f982f911e601b42638c4b0357018c4c5406d982225b461e82f911e630444b68753054a2fcc43a898d130e2624439827f189e2da43bb87750a42196c0d5850f00da033c06184630dfa2f0c4cc874303f20b4c53c81d7100501b632d8c1112da1d4c1528bf310ea262413f8b0b038a200c53c84ed00da01741138ad10435200e03880db044d13b60e2865b10ea263c576870b0dfe1c245fe83810b8e17944cb422782aa2bec12841ab8ea61ddc2908775054a26344c38873065e0c2418384ed0c8e0f6c0d5883f019e030c23188570dfa200c0d9800283570cbc3a982a510ea263c4c68987060e1dd458582270cb6191c0e281ab04a20f6c0368845184620cc4cf882f0f2e09741144c4f9822311e4b6852d132930f64678c3b8a462b3a2fcc5f905b53086040807f087e0d7464787e714a2158c3d58c7107dd30465f98875131e262413f82ad18221ee43e887cf0f7626544cd899f0e7e0d443b487b10f5e15ac2b186a10d520fbc533808900de10d42d480a702220b52608cbf3055a21d44c78c1105f223cc18c88cf0a463154610819d14ce0d345764c21931e21d418c88cf0a460ab44c48995098a308457682d505a6025404d80ef020e07c400b81d7188e00d2608cbf3055a21d44c78319119e148c0668c5505f223cc61082d515da03dc02e899318962e925eec7d10a5920362d485a509b215da2c8c29305020222118c231038514b628b8ace895b15343cc432984520f6c406882e84ff09fc17d88a118c609fc48a84ad0ede11842a2891d122e0cac15683290f7614b2194c50718c609fc48a85910652304448a891d10ce0a54576873f17b9304617c88ea8b2312b43b784610a8a141c2c887b90fd62f76620892c975f01743da8123081a00a403b4591895a11843b78591187630f41b744ad895a1ee46404b61959e244a256c4ad0b230bec45044ad8a0e0ca448e886708c21dbc61d836f062a05240a88913193a1f443e78923125212b4143452d925a30445b044ad81e604742c1817686530d1c603892c84ff318c2968329095a0a2413f8c948a931d1407e82d484ff12b4147827f05221dbc23085490a8a141c61d8cab189e02240798313175e16442c3811d02ee13e4059813e975f11843b78545095a09fc61d850705220a3c62785491956022418980f3194e1cfc2b58add0e2a1ec2256c76f08c215242a284ad18da2f743dc87bb195a) (ReplayFast.packedGroup 6 0x17aa6a0c0df091e009c08f4d3f8a5e123269ec7570f2934ee1cb8b329a731ba436f82670d7134de01983a49a6b0eb42f54d3382d215da698c3a1005e179a697c1d503ba0faa696c5b70c0134ae38d848c9a532dfc66d4ae18c6e2b82693c4e1091d349618883150275348e136826f0f5d10be21784109a4309a40de823896730a6459c4af1855a2bc25c4c1e71711347e244848d1a3b00c41d34d1b8a6610cc2d44d198a52158c2d14b4198620b4c16a81ff1681345e2288453149534563a280f7150508d611a81c29a270abc158837898e30a4c21b8c709a231c8c1ca85e31a1f1c0c38b848e9a1b0ccc39a87989a171ccc2a98794993b130c2388c9d07062a12684c26f0401341e287877691bf248c18f88de897312e45d24d058672323a681c523180d06be29181ae889f113c2364d01863e243a67fc6f70bdd201635087650f5916c65cc85b1100933f6148806c99f7145c4c44cf98e8616fc0fe85fc99ef32544514cf58a2e301a428c90f063e2322333c3390f2d0f6e33383db10a1226644c89bd15090d561a3835499e71484331877299e3104c20b857a99df0dd41b8846899db104c20c86c099d716dc31585de99d3030452b488d93c226bc4468a8499cf0cbc61887990a9a2942672c5bb0bc9338e4f680150016004c49b4ce18642247a66fc4230b4126c64eb89b0989f1d843af88b30016313a66dc71f0cea1e32631ccdb18c5337633e868719b1336e33a868119b327a400a800b0026005a631ca1913c619ec00a800b18c5335e4a4867512893356396879c99a710e42d24cd18ebe1d846304ccf8642243a666c72f125d332e4b68cc98642244a663c8a9198b0c844504c4f91661d7c3b08c4e998706042c0451182b611ac293851099831f943f88a14952b2a544cf438d906e0e3265fc37d06fe1c72423c9ef0fca2632293c46b07ee11b2288c809108e149a278c44d025614440ad84f0997b056c1d74cbb86ea0dc42364cb99972267c3f0899a99731f943f78a26996f25343f2893282b71134275846a82b305640ad8798996b106420b87948c4b0dd4312433d8eb2155c19e4ca791fa329a659c65b0f1932b61988798994f002c00a80131099328e1988c80993f1a4c3988794993b1134284846a867b0cf43cc454b8726152a4d8c00b136131564c78c54988f002c6234c9b8eb20cc463a4c61927a3182649c64d0d6532464ad80150016004c48b4c8f8eb231d2640c759147531fe13386b298fb0e1c2e64c758e662c2251dc731147531be2d685ee9897002c6254c6d82da05d42824c5180163142631c01310ad318600a80130016234a62ac0150026002c47b4c51802600544214c4f802a004c4564c4b802a004c54b4c47802a004c42c49b1802a26c261ec84b075d30de2f185df080e0e92616c73b0d5617ea613c7010e26123260cc43f0fce16a257fc70315fd302e145827d18a108be156822f03a207c40e1870b05ae0b4c079834d01120174145821a97ff035c07789b702321a7402e808894eb2ffc53a88ae97ff12fc26788b69753133426588ae96631c8c575c5b90e392b4e156835115a5296e02f843d014d28b63918a2c8553035c5d442a7854e0aa44024a458816101c24849bf80a6029a4ddc7230bc926de15a845901da04cc05f49b58e021c4c24746038e0e1c6c24845ff8bfe1c2c3014137826e0fa24d8c013110926b62a98bf493530de424849a7805a01ca4d2c349148925be4ba896e93131eec64b44938996124a00bc895002d25564458988926f225c4aa48ad90ba22b248bc86f126d23de43a891691a721ac47b4885910a269a43bc88711a52186448887690b3218442c4857911e215a429c89b10a52136432884c9087219c421483d90fa20f24d1c761166111e601884789103107457543ef91020fba419c87f106520ae01b882a86f7011c1bd487b808a296a1dbc41d076d0ece20e83b2876b10741da403f882a0dcc01f43ef90f60fba00ac01507dd002e00583ee8027004c1f74017936e005a4c4c9ad002d25564dd8016915b22b400b493792aa005a48bc989002d23de49b801691a726a400b4877936a005a42cc8d3002d215e4d8801690a726fc00b484d91ee005a421c917002d20f64d180169067269400b482b90ee005a1f4c3e9002d0dee1bd801686fb0df400b43df87be005a1bcc379002d0dfe1bf8016905320cc4154811906620421edc84d07b501ee426807a80072134001480790a6201a410c8571051207642b88209037215c40e481790b220f2400c8591001202e42c881a87b7210c1ed407b902e01ea001c80b0005201e403800297f3107c6164bdd8872309a5b5c00b16d52d363f58b4c97a712dc5d24bab8f9e2d7254dc37f15352d9e2998baa949b0dfc5264b2d8f922cb25acc63b17f12d4e39d8c0a8bc318b42f04b4b92ea3182598c45717a511e61bc8478965713845984b298fc22d2a580c60b16552bae1bd8b288d3b0ab4580455f8c6e2baa0f6c03d03d903ae01d80ea8abb106434e438d86e20e321d7c4170ab90e3e20b855e87170dc41c7404f86e20e2a01cc039009d00fe01f83ae964710845ff4b0f883631f2583c351160d2aee3918b52955f107c5ac41e58e4207921d2c3790749019e020806680cb0104032444588361112221c41b0885111e20d84468883106c220410180860402081c0430205))) (q (q (ReplayFast.packedGroup 6 0x12cc28b85530e9a1dcc2bd86bd1a1536be34987331b3d36b615782b111ed36ae0208045044536a61a486a90f5d369e33085ad0c12172a173c2e711491afe35f85ec9b3b1cc453c4d9b856230c46cd4d999b3236744a84d9985e636626cdcd9b01113696210841f0f59368e0448af706de05a43d84da18c9a1ae26cfc5ad0c1217b26cec93305c222a26cdc0f905a93666173892e9b2f018c112446f86ea0dc42374d9580c208926c9c7cd18e936462b187670f61363e2de869f0c09363615781fd05ad362e03381208bef0474011812085e317dc1da42df85e20b7c4a84d898a4612e26c3c2af06f5361610e809d0441360e06680c511692f863a68be0973b0ac45ce4ce78b6e076c0e9837b0c01186e30d86c6988f28744e989ff171e253255fc8d9188d0b4655f82d099970eb439985530bd61bc43ca4cc98fb21f0c50a4ba38fa22f0437984ec881f103c5d142b7802a0ada22fc45f01661412626c0130016038a15bc01300160fbc15b8cbe96b32efc3b94ad78e9e197c3ba45b1884e15ea2d7c5af0b610b6614a82831862022407982d894cb03bc551487181ee1d1426a8a82834b0a5c0fc874314722d640318c3106de0b640b281a48dab030415d40b585ea25b405a8cc9130502d66c082f512da02d41448912816b02d44bd851f0fa21b5462689808dab360417a896d016a25ec17d88a70a3e1f4436a863b12e2132c3bb874b0e9a26143f482e3129e2f0c1a3873f02f21ec42a68a5e8dab1b5428f87d112ea21c43bd87770cb61d344c287e9134a1b845af8a6515ad1b5628f87d10c621dec3bb865b0e9a32244c240b59b020bd44b682e305f6253c4538ccb13061b540cf8d83016a30844c2874d0e5225d44388bab13021fcc1b78b3b19cd360e25884e309be25c44bb83870a46303a05ac97510e20a541418c31011203cc6698abd023a015c1078a97016a0b426a4c73b1a9135a62898d689b030be4478450d8a1a15442bd4b418e862d026b9c6a1158d35963308b269a931abc1a487ae99970bd46654d1581be2a5a669c0f3024129260918165023d096e3908a4884af096c12b85ec98b30b5c38d8aaa983718a460d4c29819a2f2260dc5b717d71c7c2ee4bdd8d3e16f45e24b4d80360e2a5a5c62917d52d266b28774962f0ec468a4a618ace1f9c3d6480d8e462c5a3bcc6a50e761eb40ba87ae8dab25d443887b90fa21f3c3e987bb12f626044b689850daa196c3bc880d052e23c4528c2f9126125be67f8496901b0dbc5a48a590b1a306a3bcc65b12da25d4438834b06922bdc1438a59087e1b9435087ab14a21de44bb827f12611de64ba85330a52312a36ac77912ee1eec4c287d312da1f3c4c087d112f61ee44ba8871101a25bc3548a5906de0a5c14386d511e215ac2d3830109be229a4b7c80d0f6620344ba88710ad60a1c1b7819f114e0bec498480d868e253c17189308ef31eec4c287d312da1f3c4c087d112f61ee44ba8871101a0a6c1438af7031e15ac3d986d50b4a141c4b7897916221d2c3bc496f8fa225ec3e789810fa625b43dd8985185220344ba8871050e063c3dc856b05362bdc3d986d50b4a0a5c47886a512fe185c3508b4b12de25c4283872b0d1a0eb42f586f10ef125be283897510e20a1c0c78bdd1b0625ba406cc290f7626143e9896d0f9e26043e8897b0f7229842b1880d08723164374480d8ace25e422584b70e5a158c2b5854d12ea21c44b8880d169a25fc600c3ad092d20364b8897510e210fc2198af70112300462586a90dc21ebc334873b12fa25fc4068bba94c330a43dd89850fa625b43e789810fa225ec3dc897510e2334c530843f15ee2d22530c97108c21eec4c287d312da1f3c4c087d112f61ee44ba8871169a1b9c374897f101a1a34354872b14b216942d3840b180229841a3894f1ae6269426c88f112f207ac6a44d7385de229a530ca611622139a669cc290f7626143e9896d0f9e26043e8897b0f7225d4438843919a61b9a614c7bb130a1f4c4b687cf13021f444bd87b912ea21c46148d8112e218ec4788d73068e0bb44a74d738f9e260443889750f721f444bd87d312da1eec4c28c291b0225c421c8d850ac6361c3728c59922625d462c8d729b0f21c44ba8c290d5229641b74d85887225d443887b319a71a843548a5919a6169c283896f1696138c6c1cbd3018e229a614c29b050e1b4c6144d819b02229c49887d312da1f3c4c087d112f6067c3dd898517860b8c4a74d818f9e26046c0830111e12d261b78b490f65360630386370c6225f45dd897e9aff0a343704d7d875a12726bdc849071d35e61fe83a49aef1be42f74d75875a30326b9c67f189535c606e848a9adf16dc2dd82049adb1c342474d6b8a1635a63a887769acf1ddc3ba83fb0a162e626b2c6f10b91358e283848c9ac3028c1e84337866e2a1234bc65d0e9e1dd2348c6970d222a126afc023005e08826aec027006608826adc17f14bd35663cf827106b9355e0f385f09aab184c34a86c69aa702ac0754d518c260eb41e047a181ee2e44253871b0f420b5253cc60914f12ece39986931765353e157874303fa0b6a6a6c4270afd03fe25584a502e602c407f4d4b94761bc42f54be7894e12ac5f3871b02ea15226a4c3ad0be134de69b85dc977b0a845de47578eaa1d5a6a3c45509111d5e3ab8a849a8b01241e04d438dee) (ReplayFast.packedGroup 6 0x24f21eec3dd019f1d4c4f487cf187623643bb80c913e2391c4c7841b083e141c28b89df0fd638e2064c0c9083a275a064ce47131e27a435d878f0ede03243fa8825033e15e43e784df019d23f63e78c3a904b24f417d88b2883b107429188d90843391c722898e883b07344f440cf9886033a0e6c7cf18810666144806c819324f40e689e90f9e391c4c7841b083e09fc20e89db1b62277c2d28421033222cc46c80c91b11108620d841f033e169220ec1cd13d21f3c723898f05c60bec4ad88b30e8a395407b84d915e2277c2968974839b275c49e8e41039a276c723898f1b4a277c6608e4511b107363a689e9039a27944f1874d13d21f3c47e841d084216dc31685fb104a29c4700482591fa076448e41cd839a270c4f486930e9a1f3c20d841f1a16277c26e8c430b3d07364f486930c221ca43a687cf097e0eb470185f11476039c0f382bf065e0b444ad4003800620940e648fd9b4623f24f1cbab13c53976331877a9cb70c4c48e4e598f9e1dda6d1c2f912790f9e1c085ce87cb198c292877a87bb0f9c1f283dd1896107c2108da306821eda4f6c9ed0642247272bc5530f39395620e841f18a5394e3798c9e9ca3154c54041bd837a0802727c0e70939393607782d69c971bc42f64e498e8a2e024f4c9e91c8f0bd449e4da5883a107c2688e3e9983147c60349e9931e33044f4841b0842391c3f98da49c8f33044f4841b084236944ef83e507ce0f743f487ef13e227b4603851f157e391618f891c9b4b36943724e438cb638f63dd8b269c37107c2108e429b4b0a4448e4c15833e3052580c1c5160133064f4891d07ca330470d865b1c7a24f47208da51c8a1dd26d2c74b0e9a36944f84e45883e10843e987bb131e27c4721c3470f653906171895a9c7f1d145394e3d927a1ee44f4891d07ca330470d865b1c7a2c9c4f84e3d8fd238ee17a898e9b4b1cfc6d24e3983321692646c41f0842323271bcddd1bd6022271ac8f305d223ba719c61f121138c613f899085cb1ccc4a042df85be24cc172892e9c5f099c35a4e2d85fa0be4499484183aa1a144204e2b8ce21a1400a4e29929228ec4a34e278cc2173a712c44908d5388e38a8da890ab1b9c20086e080f701ec42a46698cd2177a710c567189311746244e1f8cca146c3bd48399bba0b4c0e1826b06b9204640888389c3b159c26c85a29c3719fc3368ce28ed71dac32983109c331c8c68785dc9beb2dfc6efc7210a5e1e326dcc05d0231291e0408a468a2332ec2884bff801a2ffa117c00f045d2cbe3a28b2e846b170411a4da38ed21d943b38c4a993b1efc620446f88de3272523c047148d144620b85109b3736946d14d9386e2377a645c7331b251a4620c86908eb7105c64544f18eb613c241fc7d1107d350e39b8d429acb076c6dc47bd8f7a359268bc00d1b352f462598bd086eb0dd468b489993de2262604c7d109d92ae66e68ab896d730245b54b2f89b62cba6f9c7bd1b65339e3168ce6976718245d94d078ea2341a568c28b15a12cd63918b349b931c3c6f94bbb8c1a2eea6dfc6391b7d36f631c8dbc9b531fa46d44ca38e7e3722530c73d14c12e463a28b90974316dc5d04ae18e3e2b8211ac2b30469152e33b854a99371f3464d47cb8f96328a66ac4b719a90aa622e82a8973b1d145ce4de58e8a379266ec3011be92f763178bdc983719d460d4cc18ce6337254accc1152930b62de8c2c98a324746284c4b92ea312a4dbc0d7136d0bc602282f0934f10244d34881808e22021dbc047076d0ed602383b49c2f1c24385826b04e2196270ac1bd040531f62d6860d18f9384e37f870b186d384604d8066960b1c243878b049c1f0e542474e0d8faa1dea705c4270c260ef2704c07f00ba040c09041cb8712072c2e6484f909e0e3a703c9391bce2502523c6b3076a10ec2d3859f032e291a702c5ad0c1a172a0b5c31102d63492701c613075a350e6a1849a9c031c2c37f85de9a030bec6804db98c720e646df8db90bcd37f60fc87431a5937c614a8d949b570cfc15682d295a3075c5684aa78c661d0c0fc83b1154e180414a82831be1340617f8d0112652a9e0fc86331b562a9a604c639181136ae38c870b03f218cc6d54d019a0223246678dfc9bff18e42ee4b35872a18e459a4dfd8f9237ee5f0894a9bf3038406c88d29bef333c4a54d2d8c5a34b26fac2fb11d9295e2d586f714ae178a6f9c71b058e12ba6f8c7190a9137be55a81f5050637bc012821c8767011c1d94def8102019455a4549986215240444ded9b0a01941104deb855a07d41a682d280a70a5402982249bd30bec177892e9bcf184c34987c9199531be3068c6e9bcb117407d84ae885310a40c285809bc710a42bf4bb98c1a16b45dc4de195ae359a6efc3850712292a6c9c5531b261bcc24b4ddd85ae05c41694ddb82ea12ba173cd9905ce22a26ecc6e10dce100405184429baf1ba46d086e69bab1da41a887ae9ba7009c10d4dd191ba0c7c4904dcf891e123420283a69b9b010c02282d69b9705fc28f85809b9307d41ab82d29b8f1cdc37885ee9b8b087401282229b870a2c0298c6496eb0abc5ba4dc18e2e124267fccff093536fe02d839907a536ae6d582d30446018461843358e620cd434d87968d8b196c3624dbd80b636ee0ed82249b7310042234db7880e1ba26dac5190af936ce3a68a3a9b63)) (q (ReplayFast.packedGroup 6 0x3b1c3f283471c6e2b1c6a4868d1a2e0c84757836f04ea3ad414f809d1202240c48480f705aa353c168812102321c6438382b1109a17d426d8031005e23e42f184270c362412763cebf08da1c9c76180f71d8e3b240fc8b9d05ae0abc17a88f7000a296456889149d9b07e42368955000a296456889229d97015c10d4e6981ee13544388d4106f52dae383871903f22dac7344ec985f23b12763cebf1d8603dc17c8eb71d8b0bd44794ec38e5a3b0617a89929d7f0bec663c2f5198d204629f86ec807f0ef41e1803f102200e275dc0db10853aa650087d114113a9e45c87d11181398e37584ec999303dc26a88710bee361a310c71f0c412e6e01885e296671cb472387d914012ade45288b91c6e1f6445f46ed801600547534627919e25b418c8914878b1f841e246218cea3aa22e2c7231665013602683c088db1cb439482fb0e4e2e6c461889b141603dc23682f9121a07e475b8b9d05ae20bc157885300ae086c0eb892c893f3abc0ff8ab688db1ca417d88c30e5a282c5cd80f711361c9c75d846d121a07e475a8eb7173a0b5c53382af00ba36e4376885288db1ca417d88c30e5a282c75f84db13a613544ff86210e520bec461872d14162e6c07b87271d762bc44c28ebf09aa27fc26d89d309b228542e28a29096216dc24f846d144d17163758c08893f171424f446d8c4e1ca450a82fb11861cb45058b9b01ee1c9c664842708da0e044968e630a5a28a2731c5c50e3e1a0c2f281d503ba214c1588e629d7f2e6c39482fb11863aec3968a0b01ee226c09082f9121a3adc02e8a66893f16dc314871f1d7e0abc0fe871d093e180275ec1f91d063af275fc5b7113619d460d871f16fe2e8401988531a26398a75ecd2d1b0e0b5a75dc7291d730bd44cf46218c42287275bc1f905a12cce1d08b329d6b07e416c45718ae20222759c1f905b2088a758c3a103ba26ea236c6ef078611b402480c102313abe0cd818b011118860e4862089431eb425085fa9aff18c46bf4ead8ece15b43d64eab814a0222754c5b70c52306c5e286df0dc22b6c052844295c71c7c0ec8ae29d4f004c4564ea5823a048c07a805d01113a8e0c880889d43002c009801510ad3a7e3ae85671cf614ac29c86ab056d1e9e38a871305aa1e9c2544e9d967228e274dc1f91d2a022438c8da58d5e39e268ec5411ae1291e07b84d90ace129c1da84a908aa1c4c5238d1d087206742d34c1d93d230725a5c6df014a1b821e2cb4b0cea306c1d983c51b493a6634185e49d2f07f43004e959b9a296451b4ae983e22ba2749c1db00d200d20d3c081034d3a465988e449d1f15343d94e8d916e1cdc45e49df8986277a745ce8b0966130c4e34e8b93e612ec4e2405180a2048a744c05f1d093a1e02f80889d0b06440914e8380ae07e416882d71b8a357c417811896d718b45b54e8180ae17dc08f882f0ddb00bc10d46218dda188273fc0d511ed18861c386210b992a9e0fc8b9d154e18b44c78ce71bde361438385489cfb29343d94caf83f20d1c65787b09cf71d743f187ac88c71a9431884629cf3181444085fc9cef188c1de4a618c621a942ff446388c6298273ac321124d39ce33785e49ce31cac3968a049b8b1c640fc86011b8a361a737c765166139b631685b716a239a438e4e558a7e3952735ce6b143218744e74e6b8c4618644e54e6983f2361c6964e6783ea0222732ce450bc5398e22e871c9b0f0ac46c34e618a66137457e4e5f8016004c00a88769cb72df45144e558026002c00a89549c8f1cb46398e37140d39161d0839b1c830fbc71dc013002a0de271cc31f124d38de3f486a5158d38ae00980150016218270dc39b0d0a179a6f6c6a514c12c0e1568b029b6302c40714da58d4a18bc36f4da3872e122a68eca590f621ebc2b886a90111345e021804505a12e7e339892c8fbf1f7c5cf4cc38b6e07642f14c8d81ce31e60f38c4d865e0b42100c1b5040130c61908910948f011c2b38b110f5a291c52c4c238a7e315260acc7911d5302e38b84750bc929560ec85b714a924f622a893c8193032471b4aa781922a9a559c0c915652ffe0648e2a85b3032416c4be78192313215bc0c9056d2ede0648d168a9303242a441a5819206925c0c0c917cd2d060648b409673032459c400b8192002a009c0c900252bde0648bfe95db03245db4ab98192302a117c0c9045d0056064801494cf0324618482f819220ba52cc0c918450d4e0648352949b032457b4a3781922bb22c8c0c90b2127c60648ab8850f032414349ed819229324f4c0c914cd27960648a58934b03244d24089819202224f1c5b70cf220324efc6ef0a2e28da4edc9510e7226622e5c6610b95263e316898e93af1224018848c938712242468adb1a39263e2db8ce716d637b24bac09f014a088a4adc4fd0e3924f62698a2c923b00c41e848d98dd62d72459c047158520961ca848a87e715f41f9857e88571504297853f157d1086073841f855a0b5a064c0c9127910761d68e0a88370e041e943dd8e8a0ab45c040c9819238ea067c42b198503264f684210192277c4f487cf1c8e263c46c8be31cb625d2064c0cf13ae03244f88e47131e1fac1ee88b309be30521eec0c913e2391c4c78e1b05de256a067c0c913e2391c4c783dd019227c4723898f0e7a276c22584b7019e25d464687eb13be2f0418a88d9019a) (ReplayFast.packedGroup 6 0x73c6ed84b11556015c08c817913e2022c04a8e97084a29b274bc2f5128d10963e68615084a3a1e28c888d85ea2322212c57d0b0215342a88557084a12bc224846907020eec1c380350bde17c40ed85b30d3622326edc46109ca03dc6ed80d501b63a1c1578aaa9d0f1d1416b81f11555376e23084e501ee1d141da878b0e360ac415782ad095e15343e68ddb10562a5a6edc7cd000a015c08c8191030e02240fa82d1065e1e643ac8cef85ea24c2214c7cd19de10a4415897099df1f34656c97f10571d6465644298f9a33bc2be8cf102f2046402b882b152e0cc4214478b81ee1d146e682d505ae1e2c0e781f104da046402b805d06fa376c0444e1584d23852741c0e70f3939ee66089fc885310a42be857b0f321e6c0be84250d361d5a731c82301d5394628c8c5e9c8f348c4904e2f993624c2710c3ad11a937b617a89409bc71d5c40a85271046354a6ecc0411d0d36361388e789a47154c66a403f8962307401f8933133e26543e28d23119e36342104c138a32304a210c9930aa607e43a18c310de61d6424c842112d936360fc874301ee135426d82d71322262c5b58b8b8a3203345c589969a4700fc4ca899f0f8a30746c689931a4625b43ac8c309a4700fc4cf8c1d1b1a07e43a182ad05a60cbc4c989950f8a0c746914d8d83f203dc5ce8eb7148e23dc00280db00ae0464417821b03ae2452696c98b0766187469689969a472d544ce403f807e32be17a8942807f307401f82f5129a23240c18caf12622cf40c181f90e8612c407b84d509b62e74523893f1272234c28c80051d0618c43ef8948995f1f740fc874309620ab420f8dcd1bba03dc0888e9d128225242a98c8909c231ca644cd4d127130d656888d2807f1f7460e81f90e8612c417a894d007e30d2046c0db11a500fe3ee81f9040e1d0c2f484b1020a125407b84d509b62e7475b82d7148e24fc49c88d3065e2dac00280191d06036c02b89450c0e18c408c8387129205e421383c306ca023401f4c359282154c64d8c3112621bcc61a841e98e724fc62cc55319aa326c073841f126130c62a981f90e8631d43ca832f0d1a0b4c38c8e78983b2c445a9cc99126506060c08de2969f0c744ce4b4399ea239a59ecc9b12812cbe06e85f896230bd4577c2fd11d92ade2ba84ae95570bd44694a478e863632232c38708ca2e2a521c1f90e8618c4300871905ae37740888e9c93bf18042ff85bd1c5d16c63e485b091b31f345018e5111c11e2e08784ec8dd7035406d89368c37035406d88768bf3035406d888482630ab4077813089db06444f841cf88ba03ec05f81cf1bc9118e2df8e9685cb0a7c172894c853f1c9c17d872b0e5e0a7c7388b85117a259407b8463141e159c26c84a7008e0ed42fc8a470fd613b22fcc56701ee13642548713094e011c3f18e7b162209c460e8a5888c70a7c738872b0e5e259417d88bd01ee2e14375872709da0d1c16a8d170e0e1c5438d82b1055e39a44fc85f91582118c2b845f98e560a7c397896505f622f473880f709da1c9c5c2834705aa1c1c38d82b1055e39a44fc871505a21bac1018d2308c71ee43f2846289db0a7c39584a185ea2662236c0f709aa21c41da80631546047c06f8d8715de2182231c4ed14410a7e39782fb0e4e11b417c829f094231cc45288ef10de159c26c861b1c42118c2fc835f0fd6067c60885a707fe11140408b5f1d4a0d0446c895d04fe25a43c58e9e91b3054429a80df0656245c0f9884488c713642b386a50c621f9c6f6846314861ecc389826d169e02222fcc72f154e128614f846d0e4e12840fc85f90ace236407b84d918b12366393846d053e12842fc85671a9e1fac65745f989420a7c236872d05f61c9c45b8ec3068e1fac75b8b5f1a2e03cc74d44a1853e0be4236872d05f61c9c44f890101ee159c26c84a715561c6c38985f9068e3b1214fc2f908da1cbc17d872713be31cc45288ef10de186c55b8b2f053e259c3f486a5052e18c464488551bb21b9c7568c9106de110c04f87650b7a19b41a48225156212840178ea4853f1cbc4ef8b2f12c6258414f89690fa22362597c72f13be0a7c4b489610fa22cbc731895c965f1cbc4ef846d18e60bec45282f911de258455b886f0c5a16dc5a98eaf053e25a43e886eb09aa11542e287231d4a035c48b8a7116792ade39789df154f0bd44a849df853e0be423682fb1686277c7538ab701ee0d1c75b890b0fa2240a4efcb43053e11b417d86eb0e4e30c40fc89df068e0b4468b82d301ee2a9c38a88c1117638dc5ae88be93bf30c40fc8b43053e1c9c6a780f7173a0b5c383871b055e2dac5978e6905ea26544ce89971316277c4c84d4f85f60bd44544c3196860a7c17c846d05f61bac393889f1216240c07b82f511e60d1c16a8d4f0e0e1c6c1588e6909da23fa01cc3bf011e00e25a1c29f05f211b439686eb0e4e2824754890103f23b0c1a382d30e2a2dac7238b5d14050a7e397829f05ea2cce61889508ae32d7c2b887b08c37136c1d880630c662c7c61683d707fa32442b68b42853f11b43ae82f90e5e0bec14f861b156e2ccc1a38e3701ee3adc48487d912052ade17c872d0e4e2adc07b8ebf03f23adc16b8b9d055e3b343ee87d911ee266c00286311d053afe47987dd12052ade4c987dd1401186e45c8ab70fba22a214fc46d0eba0be439687271d7e)))) (q (q (q (ReplayFast.packedGroup 6 0x2ce45958d1c97af04c43a28dec9003018c5c44185967a04c43a283b7183a00fc0c2880100c63b345c4c3950c720f52400c7451d7d061659e81310e8a0edc60e803f145e20045c480630c720f545748399155603bc0908179030a3a925c4cded0aa628bc6454b3d82621d14743483994b60eb418e897087cf03745eb41318f9a307401f81311d9e018c1f38839076e0bd44a389411192154c25e8183167a15fc156842317120f5c768c63b12913a2631d8ea69a3b2bd45614c598f9a37b42a98a2f05ea24fc54088c8907330741f380f7007e3b3c0318121034e079c0988b8107562d3c74b41a7883e069c16843e7983a3b3c03181310b863b1c01f8ec51166316406e85411a3a0c947448a49024612346138aff072e0e44044871b08ae32fc0fa8deb146e005441c882f04d609c40e28ab10cb2181c32d83e71a3931660318ec505ea250449f855318b233540f881f501ce31744694ecf82621f3401f83b517020bd44a38939128228cc30583ad0aa6296a098cc1d1d8e00fc0988ecf1da20edc7668ed380c618e457483d707aa0e645618d1301de048405189f09da300fc6be8ecd0383018c07b81211d8e3b4c0d3882f1da236f455181c09da7018c07b812105aa0b4438d8bf503ea12a45578dbc9da318e403180f702420ab43b183dd13e220bc0518dbd044a0f6407285d5016e1c72767c03f076a2e0475fcded05ea0cde2a9894714660cda098cc1d1d8e00fc75f81311d9b0bd44a248b381ee35f45c08acb01b60dea098c0631d8a18e45748ac31166036c1db8a4902613b1e02180450106021468b841f06b93b1607780d5023d22ce6be8b8101b603544594ec38c2a0eb452d4ebf807e0ed45c08e869bcf379c41e4a5b9c9e296a756c5190af52e263498d9f17122cb2754c8e311ca379c46a4ea7887a0f5a5c0c0f71701308e2978c229c1f29b449f4d7d8e8a03dc5c08e07023e383c1da4be197c2233a0e0c7630e420ab43a280f708aa107c6e68cbf038235f2749c3950c6a0f3a73fccc111b5383e02c8d869c0f1d1407b811f023a026c4f84d7d8ec61c8438e4d658e46383a657ccf5133931e63a2871b055a12a4498854d10552fd638d8d8717212d3e2d6896f8c1617ba01fc03f129a00fc75c48d983a2086c13e828b01111f063e08bda904f381c4a441a782ce069c1ae480191b227da3c5cde7002d0d8e0fa821a807f00fc0beccaf132904c61cc8e931aca2ce46de412f9002209c0f6403f983a00fc258817d126621d4097854d0aa6264c3a280f709aa136c5658991076a12bc6f2871b08920df41b1878a825f05f401f8999096204bc07380f7132604c44c884e11afa262a098ccd5132504be0be87c5126600fc4cc84b1025e233c098899312de2644270898b0c2a0eb452dc4970de61bdc3cc8c790bdd25be4c984b1182511be0e282ba826313540988990825f05f443a87c5007e266460e84b108de264426a84e1025e264c4c5896d0c2a0eb4647832f05a2079c4b7446f82fa1f144998c1d08c204c44c984e500c60cf41978abd05a207d443a8c5d11ee035452d433d991e2fd45a7896c82631f1401f899910e6263460e84b10e8a136c565898b02620cbc1ee8d1705a20b544b681f505621d6419e833b11ee1e5434c8c5d119e1464066818108dd317602b80db14b7378c08c8187011104c601f84db076a1d1460e84b10f3210a43ac896d02621e2e467851918b904c63a282ad1b9a1a741ee834f01122b2c6f183631cfd04be06e8de30d3a04c4097834f011105f60be803f09621e2c7568a5b01ce03dc0e78cad0aa6282466088dd06322482656c2f5128e24e46be894094b71e2c0be8c1d007e12c475384e51d520c467338c8b01ba378c34e8131025e0cbc1a7808917ea225a097c2ad1bc62af468b82d11bb60b540c3812f0e120464188831900ae0fac690478b82fa1f3460e803f09621e2c073804301ee03bc079810f022232b427089f313f2154c24c8c9b0de625dc3cc8c9f055a0cbc4fd863b167208941118af5059e221451b802b14b532b625881cf063a322c2a9831b1241322e6458e96839f073c3e68cad1d7e1e6419889711afa25e275fc6f30eb212644bc478b82fa1e2c756c4e11d491e2e0be878b1d53154c7538dec8f1700fc74b817d09621e2c7538c8b85ea0cde3e68869126a24ec49c88c912820eb430a818319961a6434d8c8b0a9e06041f983369d4f1354752c2f5127d1e2e01f83b502fa1f3460e878b1d0d3a8e1d683be93530df44d44de380ba064408c478b8e8a135456585f90f160ab4415897682fb05f46f14e9b99ea28226f1c2f514db33d44a548d1830e3a8a42fccf50dd50d8e06d878a839f154c6f6417d839e136c01f84b1057a041474d8ded1d2e05f41b1818594da37b20bec44b0aa61f34536817d030a060c468885f11ae12643cc879b0d36378a536c7cd0aa629b274fc31d19593a6e0e784db1d0f0c74733c2f5167b2cf44984ddb9a2e399c1684a6d9d0e15f20e7c46109ca03dc3a2803f183a12c46ed81cf01823a6c1568a6d066233ba74dc461007e30746ed81cf0182139407b874509620b541978a6d876a1f342148e8708d510a622486f3084b12b425741cf807e30746ed846109ca03dc3a283b50962073c38d82b1055e0ab4257854d1d0e10a20e7cc1d08c2139407b874505ae07c40f3803f076a) (ReplayFast.packedGroup 6 0x18e41c08af8995b2ae44874c8b9d8618541d687931a851fde0738b1108c22e040608107021604243fb821b04422ce430389490d2633545e986c70a9a141c66f4c89865e0cc46778b1107ba37b468b8b8103ce07c40fc81f5076e247417a8947127212dc618491d93d22c44271806319a6048c0908089016210ec48e8aaa98633b0c30a83ad0f2617c2196c333065a1f0617a892e865b0cc4677832f18b22c4419687c105a203bc5828aab045e31ca582cb1103ae31ca3fbc02f01ca2aac0db8b048f830cb462c833119de0cbc58883dd1bda345c5c081f903ea082c4f487c118610cb662c833119de0cbc58883dd1bda345c5c0832d191207c40fc81f513d21fdc55580571863046409180e709c60bd46184c89957231ce17a890e95730b4407980ef162233bc1178ab91d962aaa618c947186224e23fbc2ad1a2e03bc16a81190e1a017405f813301110cb667782ad1622345c3b7878f06be1f0416982d101e6042c083810904362ae459c832d0fee054458285a904c23aaa3e0c74d0f82035417a8a6911911f0658881f11556036c17a87c11191316617a88a2986312d46ba4ba78e862e9a609c2fd113d2f8617f88c0805b00b41d24b818f1e0d7c5c04bd78cf21ba25d8c45d01f612a232fc65f0ee52e0617f8b4f007e228a5b9c68718a92d3e17a803f183d013e41b804e8eab16e42ef45118de61d542884b3d81be2a6a586c6931a952b665fd83a4954f16e4739466f8b7219bc5fd4a9d92a226e6171893291671c8422b8d3e90bf3aa446e483985ea0ba449744658c162ec2227c4c50c3a119201fc44f12660ba401f444f85c600fa061c0c3089d1fee0ed87fa90170764700403f807e24bc01f8aa68ff7074c48b43e781ae0f9a2d8c553097616c2312c9b90e9a18923e6c3990bcd069e34981a683d707ac46645f9875617ba276c52f1ca90cf601683a6866f0b7c71a43118c0217ec0da8d08846b373c019848e83833ae44a640d198fa287201fc03f03822532055c44b075a126c24b846b08d2057c055801f1aa60344405881e838300fc75c41a78bda1bc464f403f807e05f20a6c2f5132904c67298498807f307401f8131029a21d43e281c1133a1f145f089990e9a1f1443a8c1d007e069c1db89930aa612f419e8ec301ce03bc079898b046a26440c288b2846b12f472b41a78e8a0cda0a6c131183a00fc0a687431d8e13b40d382350e862b640738311097a37b2188c7cd107237b211ac7cd145e2a7411a80e7107108d60fc87431d6e291c16b8e810562221467a8936829b04c40a681a6839f330446e414d82621fec1db87cd183a00fc0a684bd145e28cc50480dd00c62e243a68ec5023e29245018043030a2d74503414d82621fec60e803f10be1bfc38685f901ba123424785070a620534020805700c6373c722831101ce03bc16781cf06f2074c11a43118622154c6038a08829b1c3437f80dd091a053409145f982621fec60e803f161a010402e80631cce2cf4073869d0112061c1a7811d157a17e2586c1310ff62a742a98b0d01ce0bd466a893e967b2a742a98cac961b00fc586485f82621fec60e803f1d8e217c56c80e701e62cf402e8063011237ac0e74b3d95b203cc06e8123032202246f58e6695b3037408f811d1bc6015c4f887070e36344c247485f85ea383a2fcc85f0bf12a7674d89f28ff7307401f8745066e069a210caa301be0dea0d3c7cd05ea37ec4644131983a00fc09888750f8a069c0e0c4ed132612f421041a792661f1443a8c1d007e26640d383b71326154c25e8ec31316070446787fb0dfe1c3472889911a762a74031887502422a8c47b8abd065e059c596818513351fee3e28553097a3b0c4c58875182626443fd8a9d81ce03bc0798499030a1bcc459cc9f13351fee0318acb023e2a8c1f3c0df11ed07063e28553097a3b0c4c581c10dfe1c341f389911d060cf63e28553097a3b0c4c58063024206440c38ddb065e0cf20e0c0630382039c66a84991322112439083e683833b14565811f01b623da0d3c999007e1d1407b8d7d17020cdc1da88cf00c604840bc81a70e0a1c8425489910a9a13146da41a78e8a03dc01f80630242069c0f38b810756070418ecb4f132d04c618e87fb026120e62a984990de630c2415c1f90e8618b46738ad88ff700fc60e87431d8e13b43e68ded0aa60bd446481830ff60ab441589308ff707e43a182d71bba0b4c07787fb00ae017446980890b7e36323fdc74303f20b4c1978ddd097a3a744a48c890c66088c13a8364863b00fc60e81310e863b1c27687fb0e863b1c27681f90e061c1c73c8ddd05a609c418e835c8ff707e43a187fb01ba15041f38aff0e3639e46ee82d304e2022402e8e848ff707e43a182f518e62502276c1f90e8603dc5c08b9d1d6e2b2c740837a826304c438f87210dfe1c1c01f84ed1d9a316474b860b0b5a03dc5c082d707562dca276c1310e421bfc60e803f066e28bc6f68553076e1c8437f87cd19361fec03184ed01ce03cc66a849912ee1bcc6f58a9d13f2327c74489fa89db1bfc38384ed02411fee64d87fb0aa61f3474f860b10711fee38f8ecc866f35f406a88b2830b018c6454131830a2cf40988745076e1c243e68c1d007e2f5c2a984bd05ea251c46483370b5a182c0c180630afe15f4211850707ae0f4431d83810ff632cc2e44c8b8c76)) (q (ReplayFast.packedGroup 6 0xa340068005001e210a6c4c4fd0aed2dae5b5894a9afb031c6c44d5387b222041e84b77887a2dda645cc8b0f19007633d801c929f0a8c152894e8173116c2b680b89a97059c1ad4d3f80c20f4a69dc54d08350e3e0af838e9a6f0d4416946878a721a1c56a4d218a9a2a02645c50717a514ee1f7853a889b1134235453b80262e0221bc8e70a76284a149c4370526322a544c4ff1511347639f8b748caf195c6904d118cca1dea2e6c5211cb916be65a874d13d510262d785cc805b10240164d0d9a6e177a684c4a3024133e64a383b1128133be31d86e699bf003400288ac99af3a94001c729000533564eb8489072239025fdc7130ebe1d845fd40b9895e02e42824cc38cee17723b6c76d0e3932ce3218cad8b6617aa644cc890919322e33f86e8991312244eb80d906f113ae2758451092d31e60f38a548cd316e4334426984d20e9c2038250967b0e5431c8acd167a344263bc63b16722bd262ec0df1b4530ae1d080df09152e862db86291742177419e8c0b80660de2403c8071cc52fee7228488977b037c00b405181be01425d8c06300ae373a5d1c6150c16272a5c9cc7d13a12e3633285c8935f282407b88c086ef0dc41bb89af0c3217325c0c00b002a32fa07cc72901f12dae38f89448a2318b42884b6583f21d0c388871516ca39e258bc7431d652c0e3918b168e731d0c58141eb8e7207aa5aac73f1d292a9e3198aa690431c8c41046ef898a2e8a0c2c4e1030915c639e857088531bbc21449c38e42270a51dc7c31475069e39881a6961b1cc458645af86ee16ba58fc0051d012c5e3a18e6c960b11547344b038c5a3af257cc7371c052b8e3e38d0c8f431d143d0460f800a31720f5c60f03d5236600788d895b31d0c75a4ab98e1e37123d3c73f0f4d2a9e26d8b1e88db1d1423640c98562032220dc73708352a7e2708d3a94b701847444a558e6e2ee2521c4d3162d27b63878b6a93d31c1460549e38c52295248ec62d1985210631489e28f7f1efc5aa4839833636e2410c5bb1081207e3f98c768f231d145d844ed8a6a13b2362c71f154d118e39f8b02867b1d0c231426988120cf20dec269037914462db8ae2883f017410d438383622c821b0c0e718190cd63a28b64865b1a143388c60835b20840f6412d8d02314207cc2ff0005032607c812d017d02ae31d8b391b2a0222001c7c70005007629c878c800720e41968b810f1e118462c8b1105ea21ac05581f9000624e4271863300c6088c00e80ef01e620ac06480f715b1032603182231672138c615401d9d6e20bc090400383f20bd4435801d000603dc5ce8eb7148e3a044694003803a131c1dc81f90e860bd44358b811bda0ecc2258dfd128a0e1c30e8b8d0182000c3ac8cef055a37ac06489e9015b01740914003926a21a4001401d898e0ee40fc874305ea24d44358869170213646f683b3089637f452189451cd60e1c5c680030eb233bc156841f0192243c0778ad1045e234a001c2070f2e1a3473c85ab0dfa173405681ad003a000a055c2f510d62c4462c832d1702251c2888745076e02ac49c84e300c61b144a486930c2228ec37887590bda079c4878cef06c208bc1a6891c815714443a28ded096e112c17a8947126a21a4588832d170211841dc8615075a3b0c586879112920cd43cb86990156252c52d8945070e2eec23483fb103d02ae17a8947065a185428887451bda12dc1d687910f2e1a6419a8b0d12923034761855b0ab21bfc385893b126a21a458882bd14d202ac290881f070e251431b83828a230bd44358b1118b20cb45c089ed1272138c031851101ee04840c6819d13d2376c4f881f51d022fd2288c0631702138c17a894710d615e42308ded076e12dc36289490d2628ec6d9875919de1e6c6f5891d153e004400480c101ca050c28849ed85ea251c4358b1118b20cb45c083b9098e18541da8ab913da37b407b8b91172631e4565870508ba32fc58282d693db0ee45c0846108960eb45868791181a25243cb80e70d1a2b2c5de89450c6e2be44648a6913d92be60ca808d02392ae630a84c707720bd45888c59065a2e0423084d91bda112c1d68b0d0f2230344a4879701ce1a345de89450c6e2ae44f6c94b0fda335c64589ed17f6322436f4ab99702316426c8ded098e3b0c2ac8615075a1e4417a893b126a2c4415e8a69119202ac0ca8ab90a422be2615cb1d0d6a2a7c04483e31abe10ec6154ad980c607e431982230e8639e467c871906fe0b4c6af8265153d296e38486ff0e161fb431b867519162b6c56c47918de21e4452d4c8b8e3e1fb431b867513da1772644c43307492ef62d68c6f177a1bf2582c1f513d217da40fc08f0eb50e0e1c083830bc6205c58281d3103d2be65888c59057a0cb452d8c0d0f2e156c07386991596046440b8057103f207c55580a901d52ae608580db01aa2b2c555408d81aa023254fc4e313d2047409180f31bb11fde38586588f231e442f546c58c762a7a2cec4d918a5165e1b983770bd5106e22584b518010cc620d85c8865b0ccc3e0832d18b20bd4198436185a203bc5888cef045e2ae40eb8aaa86630cc4677832f055a2c441ee8c8905a61d0c1db82d101e603bc07387090dfe37b468b83611702251c4a584b70fee322c49c84e300c6048c66a8793195a071457c84230b3a165c21c878d0d8a252257cc3d707a2) (ReplayFast.packedGroup 6 0x2f64507846d0f76288c45e8e971332067c3dc8e1d140a249c4a3831f11c612860668bfe845b11b43e78a1f0f76288c49387b917b2283c45e8e971332067c44884df12fe346468d8b8d183238ac04486a10cda08b43fb8da888db3a5c4cc8e75128e38ec2368a1f117a2f645078e9713321fcc3ab84a1167e10fc14b8b668eaf3a5c4cc85070ead11b65ac89f909422f6450788bd1d2e26640cf89470d762fb45be82e305f22594483846d076e304406b80df10c221141b78abd142e04242ca847b15ea2b241e8863c908b07c474b8999117a22445338845124d285e45e8b5913f2037c06b886103e228842508abd16ea042429d821b15ea2b241c081c50c0e389c50b4c1194422f645078e9713322fb45be88bd033e251c17189651842288c3a68b5913f20be448384a11122047409180ef00ba015c4308a6716ea1bfc3868d630eed2fb64a38e3900fe2d644fc84a117b2283c45e8e971332067c4a3889114ce03cc2fb811d01ae218455e8e3a96b32d645104b8d8fd615ac2d14b7d9d2e26644488c1096cf2f6450788bd1d2e26640cf894711220dbc5338e3896b3249c4a38bd9141e22f474b8999033e22440cc8e3a8943251c74b899917b2283c45e82f9120e137c4fc8891033e128472a8a2092ff2f645078b6716f91d5e5108acf171a25fa348c06301ee305c5608eae890f1cfc3ae83470fca1ec223dc47b090e048a2d8c6611c1915fe3ec8bec8a3b145c5ac450d884e14342d885530a3a15fc0c0817b0d221d5c3634e618cc2147c3bd40218716007c01082ba9caf076474c44a1928e39d42504ac983a62b22087ceaf021e2b02400c4e1100139560cc89269c770be44834e3985c62592719c3211441305e26d8c169c47138459e4da18fca2b1a45ec8bd05f6251a5bbc43d010218ec3738da116ed36ee124802b03c5363614b87e917861cfc5af8eaf1c462d526c5c7d117c5339602b8dba8a1307c42844b238fde0a5c33a86370dc21c7c0778ac11d5e2f0c1b786b91646299c1f1883916ee035c6864c2d88aa13542464bd99d2e26646168bd8861b0a941864c2d9d2e2664493832114421f445f1831312fd2d663308b58982b1f8456a450b8ea2142c3b94a878eb22a1a608caed124d2ffe2918bd297b338e44714b9f8a0e2e9220fc2af03e2107c5aa4b8d8626249a5bec7670eca38aa343c7230912339436284570d0d2dee5ff8ce495ff19e41954afd80c618cc1104a958b6e2dea210c06309aa1d1407b88711596108408f47cd8c721f320b7c4ff02dd2a4e14f82a50eb21bf2029c1db00a5268e3188ab9174d1e6e22e80f109551dae2fb8d8a8c3f1bf40e585cf88a611441ba8d931719013e010804e8a771bfc5ec445f8e3614ea0e0c397072238ea09ccb3d0c7220045a881d306f5040e5bf8e57020604e426e853515fe1c84246870d08b2122c1ca839707221c6c72a87e304b619342e7865309ba14d424583951166117c1cb83810e42123422c871b15fe07022e7c6070c3e28ac61685fd06f607cc48286191c650706487865b124a173c2e481c5182a16b44218d8d124d04e65bf85790272096c5d68a948273137439081030a6a123438d848b16fe0e445cf8e5482072dfc09c810316fa07020f0c1e1036a39e20e0cb7f0272040c0e046878d023972081c5350e4213743f1825b08be1a1c06e8a6b02060c9c3b58e5d15b62bf4216879b1a8e067408983d107b2011c1db85f306a61eba3b5c7e3134606340ce813b0ed5268e2d485a308762a243b5c76b10ce0d4a3b5c64d0f5e1c3c3b541038a6a137439087e304b6067c7308e5d0c9a13740cf853518221f8c2d1856b0e4229ac56381030b5210ec5498121149a0f243cd87ae8d0f1f8c12d84dd08be228417d890e8ce7193472e445f8fc614d439086870ce6397213cc279122904e62bc8139152a1f8c5d641398a6a137422b8a2d0e42275c1f683e11cae2dfc12d868906360c9419081c10ac634644d1845f01c6063409c4e578a6a13745bf87210fda096c00e866b1cae39761f780150016004c1bc837d0911395e26e8b7f0a6a1fb421c825b0cfa167c2b1892c9cab1c84459848d0e1a14ea098c73302612fbe38d844917de0b5a333c7590ccd394e342867118a9375e3d7826b0cb12dce3528dd484f319cc5b9409d813a020421e8dd684ef09e413b8a848cbf1d3c32f4e41887a1b9a71ac553093934de39f8d3699671dd43bb83fb19660f6a701c3d308461b1a6e0c71f0962131c5fd88b4902314bc4084cad8ef6146c5cc468f8d1e32b260fcdc113750cee499802f067623dc06b8c1e8677380c5a9425d86760c1c12e87969c1f380c47b4e0b8f762672701c1d1122937ee0ec89148f371c3437f853509111d5e3ca879b04b21d5a6e7c51f0fa21dda6e2c1f111b12f5e31b8bd685b71cfc3d787151c9e0b6a41dc73f0c6220ea6d2c1f71b4936e660988f3060222a2609c2ff182536d604180c906f136ce562897c9b471d9c28245d58baa1c726cac6351d4d359e0ce8eaf007d157639683ad0c2a17ba1fbc3f70b9101ee20c807b0ab9330e33b86e8847308e456947558ce21d525fec7150f6d089e158822694c313445fe49b38c7607641ca8c6893433914661451583f22982284c1d304390dce1b983711342382c4d9446797321d446b344098a2a142423384089b1b07cc0e14b399672))) (q (q (ReplayFast.packedGroup 6 0x225a523c0031da526a600189a8830b000c0c2487b800621ea521c0031d5d2176001885c893f000c24f4571800615c23a0c0030e811ce600187389473000c55942d980060b622a4c0030a9128de0018d9a834b000c0d24a2b8006344a511c0031a5d190600186409443000c65f4137800604da50fc00315d90de6001837886ff000c1bf43e980060fa250bc00315850fae00183ea86fb000c1be43df80060f7a036c00300d9283e0018a66905f000c4174a05800629621a9c00306a527e60018a4c93db000c51b459180061642143c003050d27960018aae93c7000c4f249df80062a6a2fec0030bf90226001808893b70bec45f49cd93020c4c49449a597ea03dc2fb457d853e25222abc3ad007105662ab81590af9207e26984a4807f000c17f88ad06be0f7c1f483eb0f1e1ca401f881f0e4215e426f84ed1cb9268e3a28b9101ee136455b443d8c7610f469f4999875a18543498af901ce1f0c6268b0c931f17ec29081f907690b6e74782da92ff1aa41a487b28bd317a45bb49658bd22c8a4a3c5e918fd02762f4809c845b2dcc11649279b4a08b20f0c1e10459247654a822c920f2bf411648e3934608b241dc83b045922f62f48c9286e717a41b945158a2a08b244dcb450459225e5d0822c912b2d941164891974e08b2447cdfd04591446288822c90bf17a442f488b93be08b2443cd2d045920ae415822c86230c44116487f948608b243eca47045921ee56c822c90f317a4738487594fa08b2437c9ed04591886310822c90d717a47464867957208b2432cd7f045921864f1822c90bb3a7411648458bd22e12420ceb70459127e24f822c8fef2c0c11643c5878a08b23edce3704591de62f489da8eaf2474116433d867a08b23a1caa704591d0658b822c8e731ce4116473b9cf208b235cc5e91c291ade420822c8d67263c11646b18bd238a2357cd8f04591ab6673822c8d57352411641a5834a08b2353c5e91a711a965e2822c8d3f2f74116464b983608b2323c779045919065a0822c8c7f33ac116463d8bd227322f0c5e1045918ce55d822c8c632d8c11641ff83fe08b20fbc1f7045907ce0f9822c83fb07f411643b1876208b2317c6a7045917d62fa822c8c5b1abc116462b8d5608b2314c69f04591816356822c8b7f16fc11641f983f208b22f9c5f30459180639d822c8bff1d0411645fd8bd226922fdc631045916f6316822c8b6f18cc116459d8bd218fa290c7430459143e315822c88ff18bc116446d8bd221ea101c5e9040511362f486b2840b17a410244258c0a08b21f7c5ff04590ede2fe822c876b180411643298bf608b2181c5e90d6106ce2f48a2a828f1a9411641038bd21ada065c5bd045902e62db822c810b17a41db40838bd21ae203ec5e90c79011e2f483b4808b28e411640438c5208b2020c5e90c8100de14b86370dd10076287844c8007000c171886a801f1cf405c400d97c62162002c7e90f61000e437808500fa0c0c001873f010600141ae8d16800b1d5c002800d001e2164435801d05f2219200ec07d10de010c02282d1065e000c39f889b0eb20a94184812b02522c843a1822d0e8a221c51d8895008221e443f8037052e088c10d86370c760714447887d05762b1452a8e0501960e140d886471495000e437800f000a003444881b300fa1d64448801d000621bc081804500860b441b48043008a0b4416b871510d61c8414f80470082003c00282fb10ba21c444382f910ca051c08c812108fe1e3419083670446086c2ec81e2828f0cbc0078005001a067c5848954820721ac00787f710de010c022801d112201f416882d70e36000c197886b064632ac0cf8759053e003c002800d12aa040c63a88868207011c0218424803b003c002800d003a255408187dd11ed040e0078005001a21bc0d9800f001a001400e87c512a90076437801d0e2a373200ec00f001a001443780030f72051c44a8103003a0c1e55588f6803b003c002800d10a62b1c1a386a118ae3644383801d07dd040e08180030f8e21d4471885d033e0c8c65541478f86003c002800d10a621bc3ed814710e9040e437800f000a003408189550fba1f1443a81b390a6051e1a38d168207000c39087b900fa0c0c0078005001a14d40d988f70f8e1f6c4298b7f0206225456a8d29003a19ac1d383ef03ca158c6c884571b46051c59241b380060c84433400390de225c42288750006011402182d1068e1eec44d400380fa225c422887510d6000c437804500860b4419783471136221c3a98041001e0014021800d08da167409087bf1116137c442844b1a0e1ddc29082a5053e1d4c43c887f15260c1c12e81b30c960ca22cec00f000a00340cf88bc88db003c3fb400380fa225c3a9886f008e003c002800d10c2221423688f705fe217400188531812222c2b3859c88db21ac14f886f008e011402182d705a21c6c197834708da12ba471c2fb10d52186435886f008e003c43887f785f6337a03ec86f010601f40428c03001e001400687f7067e218245ec7bf12a92246007800d000a218647b8845801e00140068aaa903f03e444247f79a2e21ba3abc00f000a003418f884288db226c2a687bb18d508b674b8999124e38cc493846d0f723a5c4cc8bd9141e251c44887bb0f9e288c50f822d04fe27e429485331c561a843368bf9103e39f2116c22d13f2) (ReplayFast.packedGroup 6 0x96e17a898d0b5e0bd44c683c5028a0bec458819f04b6275420182f911f61f3c0cc891a84b70bd44c684030c460f140a282f911f6125c20c841304b6196c20b87b90f861f3c4f789eb0c021d7439085350d561b0c13a861f0c970bec458461f93c6298426f8a6b146e30847044417908e100a12dc2f5131a100c31183c5028a0be447d8497053e187c12d89eb0f9e33b212dc41708321fc4554825b13de1d2c491461f8c3e278420a891a8c3f19842d7c91b064227aa20ac72303b22472201c9e705f223ec24b82fb05c60bd44588959131a21ec4aa43c5853e15e41e2878f05721f1430f85ae878b132c20a841308060e041e28e7713cd0f1620189ef0af20be447d83b9092e192c30e89e1078a27ac41989d50742218448d464b88060e04265841508260ef2201c2f911f6125c20189d50c96278439187571235211e3118cec8c9727bc20189d50996105c20c84130c3a192c4f387d91a9a15ec36085070cb619844f5891b0e422b5419288470306235a325c9ef05f223ec17d82e305ea22e44ac440389961054209864b13c2187420148b9931a2a6c458464b85f223ec24b85bd1066192c4f54833899620ca325c0b90832104c3258beb13ce196c3ec86230d8120ce28b87d119e1187e65a87591205125e45c89ef0c3e16b44f086f70b560a7c17c82fb05c60bd447d88b112b2263454d873f068e279c5ba849719622d7c5aa8707056220cc0ed8b6d1382250c0a2819f0ad628e461049438c22105c20c8415099630042f889d903ce03dc168449785f223ec17a898d05f622c445c89ef05c6256454d89e70c3e1bdc378829f0fd61f940a289eb092e276458189d50a2e396224bc417082a12f424b48b9853e16bc17a898d05c6256417d88b105f223ec30f85ad13c21bc42d5841708320a7c45c89e712471f0c3ca48b995c218dc4b2867503a629f45f5461f853e22e44f0860b0c3d22e614f88b913ce184430f4903862e25ca45cc29f117223ec31b82fb05c60bd44588959131a0a5c54d850913de339441989650b5f27ac3dd85ae91bf0a5c5f848b9853e185c30f4889897e300230fc415083217aa186cad719590ae614f8b4e83630e5427089de830b004400480e2829b1bfc6b64145828a240c17c8942828b250c0a6814511bd05f6145827d011105164b088b91246284c3b7817d0512051450681d9034a06140d8821b043a017431b8a0f0fea0dba0d8ca13030a28543dd89611172248c0be8289028a28340ec81a506260d7c5e2814303f2250c0cc89f5154e2c0c5a08a110cf2269a0c2c8b912c205f44918289028a28340ec81a506be2f14509818513ba26ac54d8a110f9e250c189897b0ea60a940cc89f5154e1c8c4e486230eee149428987750d2e196c5cc891d106e2c0c0108a0117ba0eb402483bd04361af46ab41a5948607d45bc8ac0828b284c4918145145e28420a2c1a51392258445c8bed12460a245e28a1313ba26ac4448a9b142a1d343dd8d0313ea250c3bb8b271ad22b5c2928b9912aa16b458182b9039628042e382a70aba0aec30f814503620c344ca495595da011215cc8b9178a25845f68a130f7627740d289c91a0627d44a18ad70e9a22242d68ac516060ae40e3861f14010696491828906be258445c81431426018c5198a110c762a6c0d28ba715ea2ad44a187b903ae290c4aa800314ca27d2519c923142628be3e7866114822656189897a92c325841718942917322e417d8942830b250c2588a2f13ea0bec17a82e3117226544b08c03160628cc0428063030a062c669418580c629944918dc5030a255406f839718ba02b458783d0980712c46018b7d1465300e0fc852101ee2e7456582d1163e25520d6c5ad0c261a3c63785eb1732097c0d64a2f88c20bd41718c7b132a28bc4b04bf98132027c1288b6f043d2fb6303860b0c3a2ddc4e448618cf218dc0ec8c69051a051c43086e30e4635e25eec9c90c2a28045198ea297b303bc2314bc5853e250a5d3c63b1b2d269e14687230abe18dc334805d18d208744d38ba196de09425c6c2b11c992e162908daa96db18e45b640ad833602b25c0c28717852df62db8b7780c61d0228ac51510ba018c1d94b738c260eb46e34b6783260dba526c3950e46018c526880103a6076c0428a1708aa035c2474b6581721c723b5c0f30ed52d8e1d8879a878b1d743f083c496b3051c3d64a139426250a5a5c5fb07dd13b639084ed19a92d1614b86e4968328044e48a3315852cfe02e8120967b1e241b74b25941e27b209cc4e102712c8e0f88b7505b20d0c5078af51486024c04f87b4962f290c0904b098b7e1484157871c96071084023887095fb051c2fd86218f5e1eb43708b4b02ea0d4c1328a0506b50f160a3862107892bb6471805d141d069614b8063034a2ad42f48a43156f283c1b74a2f945e1a446434a9b868e2a6a509c2f5132a2adc509436b86d628e456cc0f305a1295e37c82bb038a295a561c6930c220eb46ab899895771a4c14f8666920f07e44834ab981e6022255bc32112452ace14a87b4955f14fc2978cd88007000c67e469180061a42087c003021d2a9e0018e229537000c6c649658006259254ac0031acd070600181c091a3000c4684a7d8006302a09cc00302710666001819894cf000c5c04a5980063222526c0031679292e0018c768157000c05548978006)) (q (ReplayFast.packedGroup 6 0x77c4fd898111ca0a9406682ba873f223c0fc8b9d0765077e5bf875d0ebe1d2c384871503be0cbc1a186b5147607e443a41df9122089c16a869301ce03bc53a82fb115e2be445b412d92b601045bf87610ebe1d8c3a587090e2a1c4438f8013002a312c6538c6114fa17742de8637041a33643e18a3b15760cbc16987fa81c328ec4944067941e0b52020c0e1199e1d843af87110e3e0104009801500160de449d85e48083038406c87110e3e1a0420785e50bbe0e4c1fe8405073e04b417d804103be019c6c183231139019e060875d0ec21d7c3b186670f06066c3be806683bf0b8c1918184808304b40ef80e10e3e1c4420786810bca0ff420282f905f60b8c1c9877f0f020e7c2ef80d916fe1d2c384871500823254570891d117e28ec197883316ea0b5445b80fb07bd077e171812d122101061c0875d0ec21d7c3b187090e261c5433388ff0f06020403f823b00820b5c17889a3163501063c1819b00fe1c5438880ef06f2070c0fe81df057201023c1c7090e2a283c16982d501e603bc04481fb06f11e0606c84c71b8223fc333895c8eff255c45788f90ccf1fac215c7090e2a2c920c2c8cb019a2572033c7150e22061407980f701de36241bc85a509ca048c0ef80670386020411d41df83fa0b24020828706dd061638487130e2a0b5416b811d068a0bc44d18d8909ca16920aec03b02ba201a096c32101c303845a98b1101c304b43888ae101b22dfc3b0875f0ec61d2c384871f18aa26444cd86810bca2e0c48e839f131603842638a3b065e20cc5ba8993044e0f7a096c71115c203645bf87610ebe1d8c38f80f9136225dc4fd86810f962472070c96d1336254419c8a3a81b31d843af87110e3e391407080d9025a25fc476412d9c5a1c7c3af87611c8a1c4c096853f09222fec21580d916fe1d8c384871512fe0c8c190897b1262077c3e281b5030a1354085894105ae154c3f3892e825b1d7c3b080d9025910ae3b0875f0e2600bc005853f092104b64bf8c60807f31540098015001600fa06cc71f0ebe1d8472287111cae03640968639123104b63af87611c8a1c4409640d98ebe1d84722871101b204b63c08bea81c7050c07140d98ebe1d8472287110e3e0364070c7810bc9036631b85bd03b6074c10680e1020a04b429f80d919a103865bf875f01c214d45578d01102103863af87611c8a2dfc3b187090e261c5438f849101c224c44a488d30d261f0c05882d70cce24ba070c60705f625fc2de875f0ec2391438880e11376076c0e9820d01b325fc31b85bd01b2050c3af87611c8a2dfc3b187090e261c5438f8783092204b445f80e3114e1f0c0588abb05ae2292096c75f0ec239145bf87130e3e2fec24884df09aa035c3c5887681c32dfc3b0875f0e3e170c3408c630efe313c3498bfb0f86137c26a8ccb1cbd0366070871f0ebe1d8472287130856124406e80d91929038606c82f91189036638f875f0ec239143888e57118e1c7c3af87611c8a1c4c21584910e22395c06c812d0bc9036606c80e103a6210a4bfc75f0ec239143b187130e221c7c17c88f1194e0a94340853f137612440e286d492f71c7c29a897b09be2fea4bdc75f0ec2391438987110e3e14d42488be7030a1a044dd802f0642077a4b9c2fb115d256e3b0875f0d0224ee3418c508d9f10ec1e845038d9e24ea27dc4fb12b5140628085030e39258649587d10a2e2d824acc4d918a5250e21d81a1028924ee2b587b28d3f10e4209856107621a7c0e083ce9247067c08e491b89e613ec2444903886614cc2cf480d8a1e02e440648fb8b46028c2cf48df8e7a159c40248d788721ba245cc7290f29096e12d893a9163159c3d6488989c6067c2d448618e6230c2423c7311d8520ce3988ac280070d7c001425d8eb209720ccc35f03311ff63a98b5c825f1cdc444403d807a04ba3fcc3e113411fd62708a4c89db104c27647f38e6e3002399c7331c691fc631d88de8fdb136c5b147eb83362aca333c7350ccd1f9e39a8a86878b104c1e247e38fd225fa361c08115291aae31b8c828c97138462e42b98fde0ae22bcc5790fe9188e2bc87f889cb15e427245478af2151a2a1c5790a85169e2bc87fc888715e422144478af2111a220c579088115d62bc85748ae715e42b945458af215120a2c5a7028916862d081448b4b16940a245a38b4605122cfc59f028916a62d48144833b06740a241a1834205120c4c189028906360c68144831f063c0a245618ac20512295c52b028914a629481448b27164c0a2419f833e0512268c4d10289136626c814489af135c0a244e389c605122cac5950289162e2c581448b1f163c0a2459b8b36051221ac435028910fe21f81448b1b16340a245998b32051221dc43b028910e621c81448b1316240a245858b0a05122b4c569028915ae2b581448acb15940a245638ac605122b3c5670289161e2c38144886710cc0a245338a66051229cc539028910b621681448c3f1f9c0a245378a6e05120cac1950289065e0cb81448a7b14f40a245838b0605122d7c7f30289137e26f81448a6b14d40a244dd8fda051224bc7e3028910663f58144882f1fc40a2441389ba0512201c629168d096e12d82f911f50ae63f087ed0571096e12d82e312b1096e24b825b138216dc2018b770c95100e17a898c878b1c4c3af876109d90ed62ff83b10769) (ReplayFast.packedGroup 6 0x15340d342c58c261ee415882af11a60a7c1d684bf13c507865be852103f221ec4aa81e1043618c40d2805700ba190450787190e0e1c6c15882af1082215c1f5883d07d20f7c07380f301ee04240888e5f088a02245d884bf124e22145088577070e112c2348d2316ed078643d81e100ba0864433864083c320ac0fc8521058a224419a832f068e0ddc0e885bf03c21a3443d895514fe11021bbc1f9058a0cd444883470a420b5c077832f06ee066c04081c510f6255453f8a7d0c0a00bc01581d7137e10d4346844192521104172892d093f1e5c3ac891288831f0c49644358336048c415887b12aa07e42908b7d112a1cec2d58703019610d4344844109be16642c7878d093e24a43e18ca51451127e17287410c0e20ac53f8105093e24942e5c5cb145226bc4fe894b13061d6422582a50df910d638b870307fe10d424884e48c0b0fac1bf86b50e750b161bb819b00fe1c6c15882af058a03dc4208119068e00bc6c383e913450b1615782b10e320ddc0cd808110f625540fc85210e7618141a382c50d6a046401783ea8c0b148438c81f90e760ac41578a7d06ee066c040882b10f625545be884116be36ec3da8605024600bc1f583df0d6a110420c460582161664272844107fe180a1bbc7410c0e20ac0e2887b12aa29fc0fc852116fa190450787190e0e1c6c15882af108229f407980f701121cec493860511061ee41bb849f14fa0a840e28b6702462e640eb8bb50af20cac492891917762a1c7138a2897771ef44954bb5882e2cf430184e49733215c1f483df03c6214c3de832119c52d9e0e280c1005e0aec469449f90f625545be849e86ef03dc07387410c0e20ac43d895516fa067c0c98107021e123c1bb4883908203dc07387410c0e20ac43d895516fa0dbc5b3819f020e043c2478b8706ef127c17283771106311c47448839d162e6444188db138a14344f94b999a46250446e89c7171e280a5c3c7d90f8a289a2bec21b034a017455b449f939e15f429081f914fe21ec4c0849f140e2e1c448864105ae0cbc1a3805d01de289c10d8759191e1e5c4a4868d054a1cec2d581bb0dfa0dfc225802f13f6137c0564b8790f607e415882af002e015c10d81d71251127e0fc833501ee2e745c382af10de2b0424f89fb1292005c50c89a50c1e13645c788e4970f0cd407b849f19912e161d68a0687f31c8c0ed83a1183d0fd61fc83f5077920060ce818d01111086031842110022e0e042882a96f311641be4b778a0e16825b6c6ff06a71eb43d88a0506a609c46a54b63833a10ec0a24b61887616a25acc5bf03e60ed25a7c16701112d1e06b8bbc968316942d1843909cd2c962bb85a4963710e42d44b0f87c210cc2d281750aed2c3626f853514d52bb631b88e4955f138c65049ad85c60cce557894b135a33041994aeb8506290a199c8c9067224c4199831512652b962708a2c955f26b419c833305c62aba570c1db16d92ace05c85de955f24c418b8932955324fc45188ed127220044a24a958f8a31d24d6c2e905c624cc3e289ad12960c5c54a4aa780c613840914a959a0a24c24d6c72f13592a462d7819f06dd1e0e3c18c3c90971e0c4254a8787020e1c4ff84df0a6e35c2542c5af152129fe0fc8b84813310cc1d240938132024c1e94a618872065427185a8949b018c4e9493b8c722b32322c6450c86278235ec68d13c115263a28a0f187e1522324c5af1275098e131820480f70eb42d683870836303452a85eb1776023c1de815f04be192435e807a946f18ec21c83d89467305c07b86c313e128be3618088942b148c23849ef84be01ea237c63714520bec17188c312d6339428489ef10a603bc560846f1c920b54505870d142623a40668bd0942703bc06a8de301920222237c33f141e261441c805d054a03042378224942327bc5924a0d81b603544294a01819a11c24fac7210a6a1e324f7c2af0562214a4f5c93f13cf0b8c4ae49e38d26350c5868c8d0be120ae39c80ef1055278630a8d34832f065c04449dd8bba0ff436f49d98e9a1eec3bb8dcf0a0e10fc25685a493ab14ac29c89b09393063c2b48144938315342b387dd099629fa4d5c4bf0f8a154c42349a78c5e051c1ae49a18f761e5a4cac5910dc926360c781a1011125fe0208cda92f710e41eb495b887e051249dc43f0b362ada46bc43f0dc901361d6804c918f18ec46b481f8e7a159c3d846e38dd21e7c37148198a5614e401f476b80fe1daa40bc0f7033e04844d2805f141e392240ac4ff0ae9204e39186691cc9204622b852914591a7e22a85ff0762207c23f869e901318045ac48078eca2baa096c837072503665c38bea808304b406c8041100e37ec4794807825a38b206cc2f516fe0364186c0f9127d096e12d830c88cf096c23341ad84b606b2286c25b0a19173e12d85ce84ef096c13b47ff84b632ca204c25b08111fee12d8de08fcf096c6c9437584b60dd23e5c25b15090f6e12d83da8f17096c3ff478384b620223c0c25b102d1dfe12d8bde8ccf096c40c440f84b62052202c25b10250e4e12d8b98825b04b419082f9121d077e0da8202830b10cc2d4412d95ca04b44ad87110e3e06141c98dfe830b1df40ef8321030a243a0efc95b0e2218dc14b8bb517d506161918041038a03643b181df129e0b8c0c282ba83bf01040ed81d307be0c8c0e280d90ec6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fbc08b46dd83c218541dc872b00d2217c0fa88670182290c0f881e70f72041407780f301ee042451c808910ee186c11280df006200a446e89f3137e131c36e807d140e06bc34984410bda1e143c385ab0bc9219e52180ad1572047242fc00d06d60cd410d805700ba283c4f682d10e1603bc079808910be21dc0e1822b1241217e0f0800d066a0dac10e821b00c6015c02e8b55141e27b438582d101de069408486ff01e6022408280690092217c433870d10f620f40e1822b123121ee3a6876f0f72078425f89ab0eee16bc28381cf106612344fd486790a6070c115892c90bf0d7c42f8a0b13a628a425f84171972109c6a8485f8dfe039c3868435135e271c4a083230fde105c59e878710be01f4265848d15f627cc1c08519140110d63dc843513a21fbc20b89cf026312f42a98130886b12fc43089ab0b5e10d2430c9ab082d1d0650680d50e9a28ec00b470f940e282c64089788d172ffc71046139736384a241c4e5071f037c1b6c04710e2120a08bca07071e282a034c1e1021e1ee4006836d06d2392408b806309c2138c6cb83cd174e18e410d860703ce07c41bb8b5506aa1f943da80ef00d21a243098a07140615fc5044069863e01a44928885002e15fc49b46138c261a264fd89f711b639844fe46138c26239c472857f11c1184e28c8e51129225142d8894a86ef1ee41af857906460ddc65b8a0b13fe182672888e886ef0ddc503838f9b3a280a1bbc553034e27ec141c8e51ca2252208bc00d06d239241b681e10e5612c43dc811708c2139420c8a91082e073c4e789d313a2271c308874d1cb2278c2918e21063e24620e7ce4903c21cac21a81cf1882148c6e881e10e560eb44198c0d11ca039c56082d5157a183c3868a13002d073e6838a0b144e26f420d83ad0b9a1a5c3c08c0d10920e3a08bc00d06d239241b681e1021e12c40828283022e03bc0798111043608940f381f503e215c403e808917861fbc36e87b507f201a40358441039e246452a89ab1439073e0e78a0a822f0a0c00683691c920db40f0811706ee1394162ca91082e0b121bbc00d06aa0da455e8e4903c2137c1bb80df0907035c1fc437789be0da416881e7001a0b5438686ff06aa2af45608e4906da078408784b1023220e4024805707f20ddc59e87ef092206cc1c084830baf273c4e58d9d13a5120e1e183bf084e2e121bbc089136e284c195837709220e9c13483e3047d0dde509808906ee2f941f18ba0822f0da400682d50e1a1bfc1aa8abd15820a0c724836d03c21e1c1628a910dae1394112805700ba045c0448a45074e12441bb83f990ee20f44d5885286ef284c05f81350a8d0a0e1b4836d001a0784141821d0a12089467281f500ba044408b808913da1c2c37f870d1c2638042f1878706f236d416289b715fd0a0e00683691c92043c0f0863706ee0a0c16a82d1058a2bec10984170232120c272428386ee18dc00683691c920db408784b10f72078407780f30222042c10d8ac903ce07d416783f9138a27ec27289f308322dcc14189fe87f3137c39183f908f617942e88b3d0e2216e42bc844d0f6d1746279857287f31c8c1fc89a88883039c39589af13a20eb42ae86f709350dde31b800d06d239241b681e10f72196c3c385d70ba20b1407981110216086c0f381f5059e22f41bb84df0af21104389874b0eca1d9c522877519c5110638e87b708ae15ca1bbc9fd138a27ec4f98b730ee90b1672484b10f720d54168857903ce137c4ff89fd138a27ec4f9874d0507218451d400d83c21c64383870f0e2a0ac415682af058a0a0c10d8225034a079c0fa82c705860dbc09081190f72111400686390c6e179432d88bd0f0e0ddc30287750ea634544bb43778f0e196c25887b906ee136420c80c1086a2c9c0d78a0d11d110d65128a2913a220cc50443778f0e030425887b90af21edc2a686ef144a274437584271d5a239a006c1e10ae20ab415783770182003437784350c761fbc50d894b13a21bac5c788e6886b078403e857906420c8c4968435129236744a2443583c210d46ce8928886b1104470400d83c20ab41578377108a1ee4158800d0c0a0c843f7807d125a13844fd843513ed18164fe80df126d15c654884e300f90036597800d01be39fc4ff400d801a2a5a1bbc7b903c21fa420c87e500fa1a4427082d912ee2cbc46d8be313f90b6606086ef0dd628244a58e5111cd0a0e16282af05621c5438787070e32078451c82d903160d14079821119a604641bb84450bc60a0a222c03114550a0e1448ebb0506037c421428381ca00c41418a39051209d41af8aa5124a182448f84450ae21ec43d780850ad61a343ec8e0309c9111620c87e50afe24aa1bbca3903160b1407981190e1e0b6410882890e0e1c640f083770062178c49687310e1e0b640f3828906be2a9421a892488831a442718e51140510d653c81e086ef0a2415782b110850b1638782c5041e0b62162c2b1055e015c469805d141e0ab454b8063107a078438781a506de1ee416282b917862a4449b8a1113561d4c43b87771606145c44242c580ba283c0d2836f05620abc02b82ad152e0f7c1f483eb14561c1c38c8017058a214c20c87e5126e1d4c5d58dcf1d4221642f2831f0d150b161588063055e015c41e81e10c261ee402e8a0f008e1c6c38782c510ee03dc16884af03ce) (ReplayFast.packedGroup 6 0x49c0d2868909060464060812105b210121c7c127034a1a2424181190182048416c81e1071e10165058b0309b227fc3778e5a871f078416c803b034a15f40f886890906048408c8297174e0dbc19f82250c6e011c165832f018212c4202838f0f8a08a427289c50dde182414188d4880b078416c803b034a15f40f886890906048408c8127052e0dbc5078845065e1364324861b0f6a2374014840d13b201dc1908a088453011c06084b1071e1f14272822913ee1bbc30488e105071464214846a845316b42148bc712ee2a4c49f4127834a1a242418119024212c42be81e700760b6400681e10506110426f85d706ce0894278812713a6289c52a8bce824f08a427881e1001a00ec16c81a50afa1a242418119024212c4141844109be175c19f84051302049c4e744058452120c01d81a503c2003416c857d0d12046409084b10506110426f85d706ce283c1978737092a079c32487b5005210142068a5500ee235419089d913a11016241803b034a078400682d90afa1a2408c812109620a0c22084df0bae0d9c1128637045220e4470422989e200ec0d281e1001a0b642be86890906046409084b10506110426f85d706ce283c0f881f50c1e053c06a87eb0c92005a093c57d03ce07840d286890906046452a84f10076003416c812109620a0c22084df0bae0d9c112812715da2382093c75903c215f40f38689034a120c09084b10076003416c81190506110426f85d714aa13c4507808b065e1cdc2ae86f90b6a16cc41c8b210612049c114825d0f7624a41908a248453224c202882d045120e6241803b034a078400682d90afa1a2408c812109620a0c22084df0bae0d9c1128a0f065e1cdc24a86490c6e27643da8a1b00520c843d0c077081b10345874695929218dc4a244f1890600ec0d281e1001a0b642be86890232048425882830882137c2eb8367044a181c197873703ce13c437589fe89e3069434482830882120c01d81e1001a0b642be8119024212c426f85d706ce08943038a0f01160cfc1978737018207c40f386eb13a628344c284f111d104ae1d6873719fe1fcc2ae85f102be1bc434a83090cce04ac42744f1875a112c39b86dd0fe61a3c2f884f10a4e057c34a88988dd71a4c7258a3a8baf079c1b782d5052e084430986eb0bae272c4198a1c8baf29542eb46eb939e295450c46138dfe1c2c30944838afa069401d805d041e2ada220c06309c60482141c1e10d1215f40f8803b034a0b64220848300c6048408c84e10dd60dbc14b8a2713f633d430482828dd70cbc507833f06ce17a45138b87191e2602241c4950d12069424186eb141e017427281208dd71a242be81a500762d7c1b78ddb041e13946694483890615f2344c57d03ea00ec344457d807615f4345ca3906ce2b62241c03b034a0b640f081f503e20e3c241805702321a2607982c916be0222241c4950882120c0d282d9007607844d583f9139e03bc14b8839156d120e0d282d90076078451382970afa0dbc0f88a0f0592017441c84830241182619186ea8a3b379c4294441834a0b6401d81e10a3a15f41b781e703e2283c164805d10721104090451d834a0b640f08a3906ce03cc55e82d103ce083c66981190883069c270838e834f184435d8b87034e28344ff86091299069e2a981a6834b2bac0d2406980d20dba16cc03b001a2d541a38b5e80d3334c51c403b83c20034034885f03ea290c28e808510ce07c4220803b05b2282a28ec0f7167e152216cc0c106aa10643f287a101de282443b86ef01be27ca01dc44100d2217c0fa88670182290c0f8800d0076218407782d9107a274c06f84190fca271437789d085b301a442f81f510ce003452184410076218408480f3147208943038089059e03bc0f08495010a07c40f387b9148e2e9c34584190fca12f416c846100a203745a3860510ae398442c42d981820b6442b8017126e147444242d981b60b64344468b892a021442980df0d1521861aa8a4d024100ee22081e10e5601a442f81f510ce290c0f881e7001a0ee430a84bf0dba00ec0738355024217dc02e821310a6283c4f680d713fe384c03d8a1c8dbb12fc1d686150e5633fa220c1e10e5601a442f81f510ce079c36e886101ce03cc0848a39044a181c22083ad097e33fa220c85f03ea2184079808900d2219c16780ef0dba07c40f381e11106037c2204883892a02141bc83eb07d20f7c41e843d19b2291c6d78856888301a442f81f510ce218408480f3147208943038a4301120b3c07781e10dba1254042878f03e2079c22089c5110a291c5d3868b8062220a220c0ef01ce1cac0608105096e33fc3ce8d2317a6153420b85070b4210ec41e844101b61a2a430c6dd0f1e0784034885f03ea219c52181f103ce003409085f700c60174109820f141e27b4430883d01ae035449c89c51c2623542eb8e511521218642f81f5148601a4090805d141e018c36e878f03c2219c0f887b9001a12fc43089ab0b5e073c4198b4713f51b763c786dd00d2217c0fa8867148607c40f3800d03c221ec0908cd301de03dc1678a39011202144e388771b2e296c52380df0062181c441c3d106ee10ea43dc06300ba15244e346dd8f1e0784034885f03ea219c52181f103ce00341dc86dd024217dc02e8213141e15244f688770c361c2c37f80d711ba30dc4f98d031412)) (q (ReplayFast.packedGroup 6 0x28343dd8608852b00340f08c39016e0cac020871f12ca1c745c385d30b7206d63c685390a56004a0d3c1f514860034104832104921ed40d387d10c9232920d3ca290f8a1f0c3248a2481c3036419f81f5148604840a780c1026200340e281a701c20c84585898281c3053c006813108c207c40fa8a43024203640d3860918720cfc1a3832f005e0304104820d03ce07840e28ab106562594070811796162612070c72b01c2045c4c040e18eb203820d3c00d067e0d1c197802f03ea290c0f881e10ede06641958a0d0e82310428b82c481b3053c0d3835501b1069e006802f018207c40e282b1055a234c5858a9681b300340a781f5148608241b787b9024212c40f881e70262078472481b501b225040d384411522105c0e78938834f25342308cf5034e252c3f78948836b39240fa8a43001a08241b781f103ce11840f081b5052a237410881a70fde239214ac0c10c122f4430d4211968623a20dac00d041207d4521836f0f7200bc0f884411522105c0e7883d01aa235206cc2d50e163924006814f03ea290c104836f0f720484258802f018208340f8813101b211045488417039e27445ed89d281b314640da857906421e1c06c8ab0836b1ee43f7816b08de28a40cc81e282d714646208e51141104c60988ab5148606d40b58211110a0ac4077893f029e048406080d511b60b6414a82d085b300340e2833f161625da162c4d9024d0a56006820903ce0d540f08e4906de27cc14a844105890a564ff81a713f61fbc73d4211826205ac55a8a43001a0784019802f0056053c43380f301ee28e40448085044626fc1648b5f0b32139421e843482d706d400681e1160605ac108802f03ae053c07380f31472088c0f389210dba24620dac00d036a1a2c57a4217868a2b62108c21109be05ac16c81e1160600341f58877042e0a5c14a8209128e005c215836b158e147210bc1e102d60b6410884df156a00340e2822303ce085c03f80f3029e0304469836d162a2d5210bc2d903c22c0c43b83e907d620f42b986dd01ce053c1b68a9b068e1cfc1aa844d17f908460b582d903c22c0c55a8a43034a334c0738a3915ea088c41e887703ce1b720b5c1e11606021416c8ab5148613845958cd3142e28e457a413183c2003410b820d04221a4431d8085086a120c2708a6502d60f440d280e707220e3c5c383c707fe21dc00b813110a50ffe05680c1170e00340f081d107fe0cbc19f8547093e24b22a3c00d038a25245858980893f1cac349849e87ff2d7c5ba85790f1214ea1e3ca0f088e0f7c1ff853b16e90e460f08691010a13841e88a65033e10ec2168a0f00d2165429d8b7505a60fac1f487071cb90e3e1a3873f05a22dd416980f307d60fa41ef837d0e0e15f472e848f0fca03742a3416b94ca138431c863b0d2200341068217070229f451583c7072206dc0e8838f02d60d1c68e416b94ca1a440f0800d038a2e1c2d0819b148610ac5078ac104e61a3418183ed02d62b1450e8a0312fa1d6468545a189c2078400681c5154e030406e80770fd6283c034857908f70c5c5628db3161625121c7c1e1033e0e3c669847b01ba16a42d08077083215dc3f583ed141e022418182728907084431d863913f6120c4fb45d78aee1682241c00d038a07846d38ce113f910d60428033005e075c48f840589c2192c1c780ad07a20ffc2234211801a083410b81e10422101421a848303b600bc015807d029e2a6c07b89ff13e626ac0cf8a910246283c32487b48907003444281d1123d10d60f082b101de2e7456082d106aa27cc521832f067e27fc090897713561d640938a3b13f510160f0800d05b2101421a848310a62a6c03e85b383b2210a2bec73f068e2a6c658836f0ae6067a241c1e1001a07440e9807d153624b221ac40505b2078402388710422003421a887703a2248221ac78f05b207840238871001a083410b84bf086a067c26f838f19a6037424183e90aee13c44cc801689e3067c54885af12b6283a241c19f001a085c0f081d103a601f454885af141e10fc5d785a8886b26ac0f0440584220034017838f03c200340ed807d1536075c202892c885333fc4f78d42880b078400681d7008e21c44d58920871f067c26f8122842300344e282d9071e20f40ed8210871f00340e9821085b303bc06b814e842307840238871138e003410b807d1536274c10886ff0e1a0b640a7823501ce0b3408784df06de10d43a68dcf14b90b6601780d705b10846006820d171a084416cc83d03a22462141c4df0f8a323a108c00d03ae24620d2cac1162d053e5608a430231049e5078295001a2b04521803b023200bc2d786490f6a09240a787a080770034105805d141e0b42006c38f0afa079c00681e10e561014141803b0d2239244e7832f022f1844375403b880a0784395838f024e069434484830232030409084b10afa07c40f3803b05b2003450384290c221a4c4f986eb065e0dbc16a894104221bfc08b8a570bd90a0e20281e10e560e3c0938689034a120c08c857d03e2079c16c803b001a0ee430a8283140e10a4375832f06de0b5408b82110c2510a606b80df10ed0a0e0f08615080a0e3c0d28689090604640608121096215f40f881e7001a2c0c3a284d91c920cbc21486ef0c120a0a214c72b0dd627ea141c7c50772011c30a872b0dd60a0c472440583c2) (ReplayFast.packedGroup 6 0xcd422e81f5142502de158869d016e022405f834f0e1a0b5205bc1330d3a0222056c27d06c5024e23c8473024501a60068a6e8057015c63240258c0e184430a860b139e272c012855f1231009601281d91231009602e8057002e20f41588b5513a600344c5802b01de0ac402e80d71532009416a8ddb0e1604d4409402580ba00940b6821d007707d4044402b81f22712012c0ef0562015c59c820f1bba05b43868e1301ae02fa00bc2af03e2074c401850904c22ce414680f31bba0b4437f834f0cd208ea006c1e1001a005c031802503a62e8c0f0801700c600ec07380f70212003410a805d141e00940dc81d103a6082c10b808904322c8c38681110dfe08d448f81b704e61a340e2802b10f631f4501402b896e350c1d68918804b003400b8215007601745078109022203dc07780e70416085c044802500c607843958a7d10ee0fac41e8615075a12fc6a1868d181a09cc4428243047a05346d54017801a07840498217002e1a4407b8745066a2e74023814f034a0b44565871b095e00bc26c834707d215d200bc093042e28e4098800d0056069407380ef002e131403480ad018200bc1f488770896348c5e08853126e1f942be40ad80d204c400b802b034a03bc0068123032602b40ed88d310ee394442c40ad805601a40988017034a03bc073809303c200340e280ad0fe22a6c1fc81d701a22482056c02b015a048c0c9817910ce00340d280ef00d229f40988017098a07840428093042e28e4111807d07a2108c22383e107c60f7c0eb80b70afa1f943dc85810a32145c47340b7868613145c3830304e608f42c083170a320842034c017005607840428093042e28e4111813108c2003400481b70372074c034863b016e219c0568343194609cc18183e30752111c1e840b78126085c51c822300d218ec00681d10262005c01581a501de039c23081e1038a041c61c80b7062a0cbc1a38b87125a127c6918a0680d3024c10b8a39044600340e981e100fa2a6c09880170056069407780e7038a01a4091819301a2250450588dd1406271c3e280cd02d60e1c23d40d1820626ac06841039a46274a034c1d308c207140608c390dde0c8c5c98a1a802f00ac04982171472088c00681e1033e005c0e9806900fa2a6c2788a910b5e15dc2798a0f01b310fc2d44069801a00ac0cf8123034a03bc0988461002e30e40e8806901b22482034c19f024601a4507815116c10366098844b0126085c51c82230c7600340cf8123034a03bc2308c39062a074c0e8860703c21cac0e28105082e106449285ad125a172c4a48a931301005e006802b033e048c01781a501de07840428093042e28e41118131038a29f41f580d910ae31f441e863b07a2005c21d8a0f06de10645cc40d9801a00bc07785b28057024c10b8a390446078400680d900560ac40778b8d1582053c16883550e161bfc38480d5067e045c081810f09c601f40ec85d9046e196419584170369043e04980d9005603bc10b8ac10112001c0878a39044604c4230800d09ca18e41e681e304921ed208bc0d900560ac4077835501260b4409884610fe2139409340d9821e024c10b8a39044604c4230800d03c200240dc81d103a606ec06c87f1153613942b88649024e16bc50782cd0f6a103403b832302a61c942d284fb0aed036600681d303a2043c04982171472088c09881e1038a01f427180b7065e0d1c19f8b870e1e24b46478b2d130102de1688b7506de039c39f85791242348c08b894c8057043c04982171472088c098846103c200340e280b701b2076c01781d7029e039c0158a0f0ae20dbc272863b0276391c08b413b8af21cfc6d58960822f1f9418b832311d2033408b402b83b600ac1e684e5021710fc03e40d98126085c51c8223001a0fa408587b901b215f449b885306421f0c0f18637002d042e43b810f0962024c10b8a39044604c40f0872b001a04ec073810b181a0eb441e863b0c722abc00b81e310ae15fc1908936827721dc0f082d1065e0d1c19f8853152e323c6408127002d03663dd87cf10a62a6c00b40b791a603840064093801a07c405b80ef01b2024c46980e183ae243a06cc00d03ea02dc0f080f7010a07c40778a7d01ce08340f383d510ce00bc43b86dd1079024e006820903ea290c05b82c906de078407b808501e602240f880ef14fa0b3c163813108c20364049813b0832105c070413b88c2003410481f114fa07d404481e1010a0364521836f03ce04ec07087850efa28840ed81b306ed04ee006820903ea290c1b787b903e207841af87e5028215cc09d81550656075c036893682ab0c4c5698657160d05061f6876707d211343db81d7151208e41954093826211840068209016e03dc16481f101de29f40fa80f30112078404280d90216290c1b782cf058e083418a832301c2106427283d3012610c40a083ed0ece11343db816f0ba205520a0c1410a860552070c4b106de1ee4006857909c616640e7883d005700ac4df40d9952210f427240b781b20b2c19f8347068a283c19781f514860484006814f005e08240f8813108c207841b481a701c22534469808d126202dc46487591476252416285e9008e139449c8de51346373c27e84f30452336c4a541a7801a053c06c836905960b0c19f8347141e00bc0fa8a430242082410681f1026211840d38ab1052a))) (q (q (ReplayFast.packedGroup 6 0xcbc3ee855d00d20d9423485810702108c21e83d31292181c35f4019817e07c40618a0502620174231893103f2079c19789350052041415e80a911a6006406f811f09c224e436e80d1025205742da855c81a3157437c86f1061102a605f81f101862814098818302860174045846312620d6401481f90586079c1978869020a0af405480d71532299408f8125027a24e425884f90fba1b74068855501d6208c207836504aa0c1437a830a81a3299449c83e101ae1e3c0688a5f129607943f08d29024d03466a68948818700a405f81f90e6e0b0c0fa800d0226045401480bf03f21cdc0f881f511a6034402b80df069e28bc08c40bf805202fc1a68357018502fe05f800d0206234c1588b8d0e4e1cfc089811581ae2a640b6808906ba1b0c57b410380522b2c43e87270e7e044c4a680d1069e022402e86c3024213844d5893881a300a4061ce2f129902fe08a8b1f00ae0cbc014849505ca044c4a680df0232059c3618089069a0a0c4984029820a040c01480bf09aa335c17a894d020603dc3a280bf09b6034402381f915962e741bd802901860bd408aca0515a2243a089c93f01f22532068c115020603440894115820603dc3a2802915962aac08180f70266183c08a4133820602fc26a80c3005204141ab8cd7175904560818113817e13540148ea50052223408180bf09b600a417a893901aa146401482f5020603e407b8745022612bc4e0894c8227040c05f84d50e361c1422e874501ee2b2c3898a21066a07d4307844909b612c406a80c3065e00a4034811303062232089c7dd06ca09d417a893f119214643ef8469070e251434a8ce4817f040c3a280f71596044c05f8b910f360df205fc113020604cc19a81f9160604543a280f713e2064406a802915960dec05f8c488227040c099833503f20454703811303ce030c4178029005e0894303813518a60eac0238dbd0e5617bc2d68ecc826b04540818133066a07e4581874501ee27c40c880d5005202fe2a687dd1d4a131405f41338186040c07b82c3163e2fd208ac0c3020603dc09085f700c601745fa833503ea07e408a808881ab030c081874501ee136406a8bf5066a07d40fc80db13e20224220811582ea011c62940db80ba067409040d582061364061874501ee17dc58f819d058627c2061c1030e8a03dc724871b018613645fa84a90bee15a40ce8dda8187040c07b884105a207d40f38e490e361d1411380291596030c2d6872b0fba182c2f783ab17223724258854d01aa2a0406d88d30c1e232206dc2f50051035608180f7108200a45818ea48187035403484cb018503560818e490e0e1c6401484db17ea2b8476640c38052040c07b884116060b440fa8e490e0e1c641ee8745044e2b2c0238dc90a9a3a943ee80c30c1e2a5c1bc83eb07d20f7c42b852d19c6395c42140c38fba02fe540888c8053040c3a280f71596003449980bf0182030c47b80db0062037c467899101aa262c09984d9022a00a43778e4907ba267438c8707171e265c72b8326822b003409a4029865e003408180bf0e8a03dc56580c311ee036c46780df132204cc26c8519022a12c406a898b126600bc014805701820a7c02386ef133a04ec257854d02822efc0a787990af6267c2118427140a266c14c80a6829f00344cb87b90f8a1f644cf899b1626294c5024141801a040c09984d9017e1d1407b8acb018623dc06f8991126603544c580db171e233a09dc00d09b202fc06088cf0a3212c47124133801a040c3a280f71596030c47b80d5131602fc06f899101b6233c02b80c1024204cc58f816703ea07e40448047033a2e4426185191c4904ce07b8e4910821c6c0238b9081ab02fc018802f00ae03dc0068c1709b603544cb8dbd0c721f3441780a107b2376c36d8401088e063206ac057182e02fc018874309b60034499802f053e03dc2d680d51c920b4438d81e717220eac4b740d580ae2c7c417816703ce07d411280890c0e028c2fc83d08187040c0068933053e1d1407b82b1173a117411381e703f2030c0318c1709b628cc4f8882f0f361e9c05183ab063a18e411283d90bb61752061c00d020624cc05f80d7132203544678b9d03f207d40f38745044e117415880c1053e03dc4c58047172212bc25884d90a9a05d428c8089004a1bbc4ce8b8f132e1c7c020871d0b5617bc550846b07761bec2bd82bb0f721f640e2899b1626294a05fc74501ee2b2c00680c311ee0ac45ce82271c0e07d40fc84db008e02fa061c00d126621cc3a280f70032015c08c811f0962136426d84d5131626440998081010e07d44f88ddb0542099410d8223038a076c3038997070e113c15d80c3081104ce00680f700ae047c26a899109b6262c26c89330c1e233c09981358e722e2a099c00d01ee183c4678135055a1c6c02b811f09aa264449980cd09b6136408c8745008e12bc0b489e50112025409d813305a104ee0068933053e1b0c1618ad1149d04d600680f700ae047c26a89911266033426d84d902320a7c3a283351c9227c441786c3012a118c099c13303b600d41c08aa0826725b415282bb038a00d448a8117074502fe70384d901ee117450980bf1bca05b427f881508c604f2098c8c9011a378a093c007074e29941d4411787c6101c0378ba0821f37b44c940a59b7a02946df41039282003476040d18562) (ReplayFast.packedGroup 6 0x7d4487807511a611645c686ff176101d6043817d03ea0abc0e8822b038609a4687403b8032137c08f8a4901de049c070801909be2924091819d011202b448740318e361c344f640258032009402b81db006224fc26f80df0b8a30ac09180d108ae27a42998537033a002c3388074806300c401484b7007500c603b8029004a015c4158737003224d401886070c7224e41d684bf018624fc05b844b01f2055c0c681190182106c34780a48187137c06f811e816f01dc0188639127200a425f802500ae20ac1d686070e6e006449a893f089603e4061894d08361a3c0af80a5018204640ce8a051bb50296293815b01471e046bd4031804a001c0998125004a015c0ed822103ea01dc35d882b003201fc0c6811901be00c449f85e701f222f44a6856b022901de01281db00ae001c2e1801912921a54099810301e606342fb811909be00c408985e70c3e0d6428140258b8601dc07780f3004a252434a8102804b0094014849501f224fc21083b31272024c4474077804a170c0148495020a081c39c808500ee03e45548093897e20ca03bc02500ee170c00c89490d2a005c46982b1061a137c39180d708b22a6408e848d016e06540c685290279022e03184e312f501de00c80db09be0c32012c01910d200a44a6873f0126079c0f881f911a60ac40778bd915ba2d5416a8931011601740ce80db02620cbc22084b109be050c49c8025127e112c0528949087e2ce42af80a300ee029a052c3ad0e5a35dc09540a38b86252434a8b390cee1b8a049c019129a1cfc0148b8d11a60abc56581d30b7604d46518b551a6e200c31c805d033a02fc11d865312720f8c25f803b127e137c73781411375006601484950032039c07780f3014a028c2108723076624e444786dd03ce04ec31b8827129a1cfc09488d3055e074c2dd8ca316aa34dc20f880300ba02fc050823b0ca60f8c40380930bc9050623c8122825300a424a805701be0e840ed80d10436025c0448b5504ce04a4301413b805212541d9888f0206209c4a6813511a6015c5ad4135855e074c6c28b548267339428488d282072ce400b8ce511a5028e01484bd003203cc07380a3129a04cc044805d026a040c29081f910ba088c44583ab0e6504d601480a3129a154c25e87dd0e5a0064073849919361bcc4988d0b0f320ab41978134826700a4051894d0aa612f43ee872d003203cc07780e70266126464d86f31262342c156834d026b22444d586931da224e2099c029092a04cc0318057076624e446989ab067904ce0fa8223024b05f448740a3814a006407980ef0052125439f80a3024a02245028b5503ea2dd4383871b11a6015c06f8d5d163a1244094c5d1022904960518019020607e40924103928a00a4052801901de12540428103127229540f38125817e243a081c05d09c22cac1eb88d303e225d2051c9450052029400c80f301de1254440810300c613842db812501460144093c0a911a5049639f8a0516aa2dd4383871b153e234a051c4e100c6028405183d107020e5c56288d3038a107a081c029097a1cb4303878f128a006407980e710d2125449c81031292145459c8a55075a079c6a1849d0d1a15342aa811501160174214821b0c862c0208ac73f140a2ff45aa410380521cfc00c80f3092a1aec03e890f03f202fc0448b550e32249a05fc0f301de01745688dc511a5029600c80ef014a02fc164890f020630d205fc0a50102041400c893f005212cc01d8cd7129a251439680e7017e03bc0068b7511a604544a4879d0a9a30942d3875d0f6e1a344878ad103ce367c0fc4115814a02040828019127e00a4259803b19ae25344a2872d01e621a424a8515010a182c03d8939087a00cc0554103814a017400c80c981e602a66e2890e814b041400c802919ae253407380bf01e603bc0448a0503ea2dd405488d2807703cc07780e70052125406180630c7220ac574808511a6076c052803b0441030e3968495076624e46ba888e817f24fc39f8d23129902a6014872d00ae24fc259801901ce041466b894d0e7e328c38a879d0a9a1edc046c26701c2086a00cc019157a0b440fa80c3119202fc468808d0151030e014801910821cdc24a82d103ce2af4061893f0966040c02e81150152032408f80a10e7e0b5438a82b111a624fc27287dd1b7a251430585ad0bda1a3469087b68207040c08ac0c1018624fc28c802917a624fa081c0191bb6030c01488410e6e0b440f38abd092a02a40b481130e7e2d5438c87070e2a0ac43db88d30d1a015c08f84e515c2251430588cc815300a424a80a8818700a400c88410e6e2af406188d30562035c16a873f129a032405b8e2e8193017436181188187060c014801910821cdc16881e700ae037c08c811f0962138449c86150fba030c39f82d50e2a03246ed809501a22ee44a240d18742076c01a40c98e7e185401483ad0e6e05a43db868d0be1030e0148a3510821cdc4348935129a1b0c2a98ccb1bb60fcc0c0869b0d32055c3e540bf919204c43078df90112234c22c80c88153047408c806309c9006605f81f903e200a40618463140a24c40988019127e112c2598519015211a4068894b0b5a25142d58b6b0702395c48740a9817e07c40618a050262006449f8519030607e40f380a881a31f5c29640a9805224fc259844b140a017439b8495010a)) (q (ReplayFast.packedGroup 6 0x22dc53a86ed050e10cc05488bb0cee1b9412186bc81530eb41a383b90b8616b435e885505b616740fa80a882631cfc0a3822d114e0c9c46081970e221d943b3883b0dda0ccc09882918cfe0342098c7650ece1bb460988a905221f4421981308523034414886e508662f8c18f889c86671ecc18e8a04865719dc4ee41978e7e08b4453832711821d4c3ed88a90fa629c40cb8db8864f051c3ae8da106150c9629c86ec86470a7c451431d98e2034218dc66b0cf600fa18cc41314590c5e26e8cda86270b943c6430d8a22034208cc45508b22de41d986ad02310c2e6a788a2861319e40684111822207ae00c893282231c04404876f16d61c8449f86ff0f621eb4346870513f20a6c24383091272131c023892f0c1616b4395878f10d201ec4a085ed03d631f425284af03ce23b40e28de90436044445143098e021bfc3d88487101224bc6f482ed114623b431d85fc860b1cac232401985fe0064451430393ea0b9633e80d085b3022421f82cf932a034200cc2e91622006449742cd8e4214fc60a42cb8c6e202a0ecc63903b2365a164c3c1169a0ef2163c6b701a10b1621c88888587115c51642a1864a03420eac1d501a10a666b288250e36116422b840b14cd0a5600a800b00260dea149c2ff11750a260ec80d0813f1b9c42a844312ea020404f828395ea0812134c3ad1325099e22b8e5313d109861308539086d0986671853d157d096e3958e4a84ab21bc448424781a20c4c49842438dee04ba0bcc0f70dfe1c1c16a83551466017c507410b8632034200ec01d109632f207fc4cd02f203fc20b82ff126503fe25884cd09822504264893f099e24e40bc8535127a251412187211a8e0e041e281050f1a196c08580ff172a17fa085c721078a14d43c6865b128224f44a282431a8e0e045ca8cf881ff1c8429a8d4717aa0f1422a84a5150603fc2b080a7088a13b4545810a82f3133c49c84c9127e13044a084cd05fe24cc123894d083205e43b2876718c214cc5b842479296132449f84c112821154267893909621eec1238945188628b2123c94b0f761d3439482ff1266132449f84c1128211542678939099a12c412182470b5a1ef44a485af087227241438e3d0cb604a437288ed0d1a07ac2f58795125e0eac2a687450949091e26684c11282132449f84cf1272252c3dd874d0d3e2d744a442438c161a7c30c8948847b31a4068423b873e07e435942398522034211bc56b0f46265211aca050f6108a618980d084330c6c068409d85260342045c2650f5d01fe31a871f0082137427184390f1a1ba436f852b0a72099c62a88010cd21a842018145048e01fc14e8089011615a4042407f8c6a01fc04e85771a123652108c2fb05c6227400688ca841b0c84068420b85120342104c3130642260a096c371025a0e2a0f6c4510dfa13bc3f941e393ea1d7c3b0803f16fd07862688a7283b7240444f887111fd073e45a84d1116d06ee2a88d3c815f02bc24d41b98e7e1cf44af41b78c8e18040a386e1050e18820cbc6470c02051c2fd8afd14721b820c4c189032d026621c8098836b288c06841b38d0603420d3c11d1c22047a0d2c957001a23e20c9c1d30231060e6338de9114506064f989ad12b905fe199894082830fc462a40d181a20504488417989ae159c40f894313f105d60bf8492809f19842d68da70ef6142c2e4851b009e096a0b7c6bb154a18ec370416b8dee173a0b4c6610c322d220b2c45509a212320aec61f11bd056e209881082af0bfc66b41558cbe1dcc332877e82a71c1c695414f8e9e1d441c9414185c6243a081c0410205009622584e30102017c0128ce9024504ee0b2808881a3034448741358f9e1ff2052c1f90b6e0292094c5af118d0346068812882671fa43f1898d0b4904c63f487a30ad60a1c372412b8fd21d946b9412998e62452093c1e7119a07e2092c5b716b104662dd893a822b187c40f40d185f20bec06888ea8217150452c41038e3e2d92070c52f0ec2115c4e140d1801a2282064c0f709aa21c43a28455008e35042548d871c920cd4519826d02ea3762061c4df124502a620c80a8817f0f642698084816f16bc054c98d06dd029e4eb8db1091900ce0198dd2814b0d145078a3917ed0236280850480ef18ec045407589c20e5c6b0805080d70a345d340578ac614ac2d2403b87661092012c0891bb20674367812107560d8200cc019004a015c487803b00d6036a01dc057121e00640ce805d004a00ec014893f0896251425884e3127201ac08c80c1178d01ae02e807f1b8a05f40ce80ef017e234c0fc8dc300d60294053405780ea041401d8cd7129a1cfc00c8b55140a1c5415882af0f5e1ec4469856b00ae02240fa808c80eb0094082803b19ae253449f894500321ee430f84971292252c30c8661121e01d45aa82ad148224c203ac6610052125402e828b00ea389c2e481c50b5a07e410d407580ba0e041c3893909c610ec6a9403b8076037c06b88d300ea032403b40a58876042a03bc0750076037c06b88d30032137c090818d015101d601d80df01ae234c15781a9004a251449a8029092a0af4103804900c60174084893916aa21f4172894d0b5a18341d687c7097e211c2ac8c6f0bd60efc34d8699070a07b4414877e8077006426f803b00ba01d404480f3031a047203ac03b00ae018c00c84df004a) (ReplayFast.packedGroup 6 0x1ebc13582d885bb19ac26e856b0b0a0b3a0dcc4dd0eba07bc3d681b905ba2502210c52b0a72397a20fc94905ea2524512827f13f510764998e3113390a7e14f8735125d105e14f8ccc882b0eb467f41a781de069a207c45509a63592206c39502b6065a204c287152110162d585ad131d06560ca8210880701741218e088803141c28f848b01bb037410843ff8cc6146c706422b929a0b8c115439987321d0a09cc723072a04e406b84591a4d0fe6137821e824b136c2ff81248477223c1d98495005208ea08cc88f0b7a07e405c85210fee2d4408c402589c6018c012410b82160842051cc0d0b9a341c05143f18a6e084206ac0d5092a138c0318b83148d0f2e4008123023a017455c417d99a605f2115c94d1d720fc4486896b001a0f2c46141fb83f608ac401412f825e08421f9c4bb08390fc617c894c87db0a8410843df8342256a108c211111a233a1eec49713e9076610581d8824b16dc03181250fda285a1ecc74f0cba20fa1ebc433059d057e11988c6804b334c01280888147057c05142c58b5e0b12108c85105f2084446243d58f862aea1e6c22912e1065e0ea819687970bec4a643c78866330a1dfc2970c6e37bc05b43bb8912275c1d383e10866240c69985a8829f1fec70f814e847b0c2411e85dd1c3200bc4ef43ab8522329a166c78f1bea0b341be43038eba0c0a1d4c82f0dc90a0e1418222847f08fc12841df8d72077c12843a390b621b4439800d10c50e5e0cc890886fb00541be43918c6e19a21c7c71f0d0214e456a438b8a5631521bec01300160bfc45642938526265a18fc40708161222068c31f01a10b2e16580d083b30764068426784ce0342015c02b01a10cb619680d0815b02b4068406b80d6034208bc11701a10dde75880d082fb05f4068437197f203421b6c41501a10dae3ab80d08007000c068436590ca03421b1cdc501a1062e0c580d086c32f5c068435d8eaa03421aac6ab01a10d3e4d980d0869b386c068433d95a20342199c82101a10c9e50f80d0845f08bc068406d80da0342192c55f01a10c8656f80d0845708ac068424184820342140c28101a109f613e80d0849f093c068424d849a034218ac67101a1091612280d080e301c4068425184a20342037c06f01a10a3e34280d0851b19b4068424b849603420e8c1d101a1092612480d083bb0774068428b85160342119c28d01a108c614780d083df1cf445841d78b5a27820ccc19912ce25240bc800d13b507262f080d083330b8c4a4418b8b8208c20bcc94905ea266a099c19901a103c62e081ef0466070a064c6390fe902ae0e48ac4809f12f426584c509620a7c17182f505f202ac18580c912be25744ab8c2f00c6013c1d885ff0b6e04943f68b2b142d013e14f84b1098a132c25e82f901560b8c17a830b019230bc4ab806312ba257c22a804f153e0e5c06f85c50dfe1c043908123023e29244b18969148628e406881d7043601ac137826d12ce10143de84a30f6e25aa027c29f0962131426584bd05f202ac17182f5061603244af895d12ae30bc3a38749026603d40788917061603244ab806314722bd431c89631496259c4a980d10642013c4b4413380c604845518a430316245c0f780fb91b20342064c02911fe240447c845501ee21fc0bc8d4101922fd41aa40ab85ea0b8c26684cb115e22a451888a5192a1d1409588c10266229c18a8af1067e37ac44e80fd01f62dd428f8a39115a36f445d8323015616c445f432383ae0342099c4cd025623043a3813317c62272099c2f502650c7e3a282af16ea07c42a4834500c22362185c951005223ca16dc0ff11450a76459827884cb33144604243824202c4091423781a228241908992845b16440684209887218d437441b18e461c5c54f81b0839f09fc4678a61131506de4008184832f2dec0684189841203420aec52918a904ce454812f863e0342088c7d90aa61d6464f40a5814a095204bc29f158501ee31b8d0c800b137442d878f0eba025c00285390a6a062445a866b02ba2ca40db88b710d610e42c288af100a12d438586ff1a1a185403d88ba800b0b9426e875d19b622ec4518111087222bc0028c66822313743ae809715aa228c37f86e9192a2ce42b587b1105e169204bc75d09ba073c04b866b0d422b5438186ff0cb220143d788a304d615ac64a80891672235a04bc1cf0d76025c37f81971829025e26e875d039e025c3d686c90da22b540998d4f0221025e26e875d039e15342b385630ad622dc376867b059a22d422588a3012e051c3698c95118e04bc457409788661ebc372899506ce20bc1328b390b520a7427383cb012e10ba0e7c5070a7a227429a88b50312057445b8c5f1145065e17288be831314ac1924005800a04c609588c0800b08b40c4800501a204c44538be3113a0c7c185413186461cfc09886150b5a0ab46ea868d0bda079c16941898e7e04c411681970eca1d9c37682910e7e04c4002822d032e1d943b386ed08661d2c09588c10eee034411b85070b4a167c3d9868d0d520c140c483ad113a148c0e7422d868e0c2a0cbc7af103e1a3405488b68257083418540a9875a0c12002c8a3000a331c4604005877204c4023873f0fa61f444548347025602a400287e30e261d9c4c686ed086604cc0a2853309ce12bc07e8b80815304ac09883b9064615342b385630ad6)))) (q (q (q (ReplayFast.packedGroup 6 0x620dcc46d04a106de45a82fb127d069617d88b4834708cc2fd802a82e3187c115416d8e46056c2098395087218d47498b37052a1fe438b80a082cf159c115401f8a2e1f54607869707fe119c00f838c82c71c545e5414b892e175a09dc45709be14a42464123941e0d9c21f86e8817f02fc1e9411b837a196208ac2f9127d044e17c8df6821f28244d6896881eb330409740e1855a1db2062c531042102ae06f80510246190401387071799029e49c808b115e0b8c17c81a481431c8c2998b568117041417d82da80f7252c09a8930807f2f844ce401592ba257c6be88a4801f031c062893e8017159453b4005841a002c26e803f001e001411581571539003e002822b0142003c03d801519ae041407084e6802b001411584dd001614ac4bf807b002a003c25880a1126626444c9844b05ca0a840558211131603345e3400f89ba002c1f0800f014e0414002808a814f0a8400580a1000a13742958211014e038617280ab89ba002c1f080aa814f08ac4bf80e1002a335c4998991132630a44c540a18016158422d8745014204ac07b84d90951028600280a10e420414045cd4f01150286005852b0ec21374189408b822624ca03dc4dd001600fe1f0800f85ca078a005c20d00160b9c045807b05022002005c07b0116028441780050456083418d803f0a6a13740f18be90016003c16982d503fe04ea045c0050456083418d84dd007e27d43a5853503c62fa4219800b0b52169426f84d10a9a15dc0958b0f02e60b54115807f15c61f0203fc2ef12a101ee26e80050456083418d803f0a6a27d43b1874b0e26078c5f4843300161c8400787290dd21b9434685f50be618bc03d812b014e01fc2d28b0f0a9a0b4c3ca87c7153901fe03f82d31bd101fe0b389a680f7137c0db403f841a0014115815709ba01ec01f8433001e01fc47985fb064101fe1068e2c80f70014115820d09ba003c0ab862906ca2d4a007c0050456083426e807b12fe1c7c33a8535103201fc07c811305fa23fc31b800f072219bc10481d3042a0fac14282f30256138c400824280ff19d426e8005045625fc40c85351266353c03f800f16a501ee045866b09ba083403d83e30157078c26e815f0155022e03d8439000a08ac10684dd007e19ec353863b011602ae002822b0137055c5a9408b878a27d203dc2a109ba011c1068005045601ec01f881917d219ec04582dd0e4227d438980a708661a9c2ce82330dca020c04080870135029e2688165150606140a58107014d026e390820d000a13741dd84df03462c92045c4dd041a0014115807b007e19ec21986a70b3a081c2308157002a022c4c5407b800a08ac26e83e30cd6078c00a82dd02ae01ec4c5859d040e022e49982a104220334263838705c60bec0958aad061501ee002822b09ba19ac1f181e3002a2e8c023815713160e1c03d88f3015624ca03dc4dd064219ac26e807b04661b8203dc43f0846131c1c3875f0cd6137435183bd01120eb44c9856900f6141c29e858f0422129c07a812b018e11c203dc78d0dfe1c14252893309b2353a00ac157132d003e33583e30b721c7c03d400b8e0e1c543c64005841a1d7426e800f05ca002c29c843317d2061404588010009002e08d809b001600540098aab18a9022e354808b0dc9026e172800f0eba13742b1852b0b4623ec5b68c14801f0b940078005800a0bfc02bcd4f1265003e00784dd0b1615ac02b8147059d015e0078567021e1d741ee82dd001e138c2a6841b14dd003e08d875d09ba202402b8433087e10e42c78cdb0136003c26c8a3f10f204540b187ad0d1a1b343548c1501121c140b685051cbe075c750416389ba1bfc0b141158eba1ec43d986ff0d9a2b5204dc73f0469003e26e875d00ae163c2cd800f0d1a07bc04d400f89ba1d7402b858f19b6202421c80470866046c08a899718aa262c3bc85ad13c2003c4c941158eba137440480570872011c2c7843302360df4007805709ba163c2cd809b86062d0202bc75d0482045426e87b10f66026c39f811b02e2169402b830e82e31d7412084dd0f621bfc2c9816385ca2b5204dc6a90d1a1c3437f875d09ba20240428879023605c40dc8997132616945f48ad50b5a182c62a865b0d92368c0b189e10112262c04d83308483137408d824104c206e42d2819d000a0b3617d893284c3090426e811b0ede0b3417f812b09b206742d280570a0e14e4130842118be3182166c2410236137416684df033a27542d242cd8236137417282cd05b90906502811b05b20904295830f8a720ba464842418eba137412042d98eba137408d81b9048316941a9882f0f520b9437241b98a5614e462a417182361d7426e8317071e0e2a08dc75d09ba1a8433582d90f5a1c2c37f865915aa046c2c782410dc9046e35084dd05b21ecc08d83df13f1046e3ae84dd05b22024350866b07ba1ecc3d6870b0cb20c3c16e81b91c2e1cfc6a5814508720f5c51f83ad096a108c1ad81710dfe2b54283861517a603046a2811a87af1a8426e875d05b21eb439f8d9900090b76752899085b319ac35084dd0ad60b3c2b5866b0eba13742c2843f182a022438186ff1bad06e626e875d03de0b643d981b9132627e40d0843f05361694372866b08410b662b1856b09ba1d740f782d91cbe19ec1eb42d989ba1d742b5866b05ba305438186ff0cb2) (ReplayFast.packedGroup 6 0x542059c0b3060d0546043858507d61b9c3268082827b102c0028b11027a242c476827f11fe14a41468ca6827b0d9c60e82f9027a0cea028c5af033e00141a38a0f068a10fc0a284f308422694703815118b611dc028413d8a0e00140b98335027a0d1a19ac70d0e36102407982d482e716bc0cf8507000a05cc29483f109be014454884090db605141f5813d980e252a028c4df033e16bc1a38a0f068a0cfc21f8051027a051421082e719922e4419a82a9008e07f41bd4173833e102c00283e709e6160c62d8151023a05cc07b840908420d1a1f3c5af033e102c28380051296101c54884090db603cc1f34407980e0d1a1f3c14502ee137c0a483a989f2316a1b3ccdd19ed0d0e507834306ce10fc04186e6874f0d4c1a38418873b0da4388836506c20a54194433b985e0b7e47682d785da24ba153c2390dc107c623f8e4083870a5c47141098676081c15e830b01be0f9c4998dad03e203ec084898b05ae21f425f8353012e26ac0e1822f933600144ce41c387ce07c406f8dad067608bc4b68753054a042416882d7065e1c2c5cb81c2821303cc084836281f707c4270806301f6086c0798cd3105e0b420b4c997070e05a206ec4df01ba0fc4246426d87da2672135c0dd1859099e32d82890bbd077e22c81de845b03741f8848a83bf06d413341d3895605cc21541c181960f74115842502ce0eca0afc1d101530c8c47b409d8dfe1c1c4f6807586ae0222005c93300161d4c3a6896d1a9e24cc37f87071c5a0b8c13088f312a20d444488c7905a5002e00589330c3a2b5c6b483b90e06261c4398dcf16ba1ddc3ba899b0a0e14941c9880f1a9e0bec71682e309be0984479895100ea12541d98405131e072c2ab407587020e242e3848b054e1b52005c76f0e0a1c0437f87b90f9e1eec3e8899b00ea02741158419077e0ef40548433087e3154044841d001502a603a87bb0f9e266c3dc86ff0e02027411583bf0fa21dbc16688a9100210742d2409d8f9e266c3e887bb0f7207bc0af8c55086608b404e847f028e0a4436f409d845a1f443e7899b0f7607bc0af8c5508660fac3dc87010dfe027420a80a911e607041ab82de8383070462a409d8f721f443e7899b0f760fac0f7815f18aa08b40b38085077e02240e988f305da25441c686ff0e0e027436486d300de077c169409d8f721f443e7899b0f7607bc0af809d18a9074e59c863b03a610f2116c7d10f7601d416e81671326112c25b854d13161fcc3e887bb02ce0ecc0f7815f18aa0fac3e7899b0f721c0437f8703028e109420a826d03830c74044415f80ea0b743e887bb02ce0fac3e7899b0f721c0437f83bd082a057c4c583b303821abc1368089087e02520e0c1671a76264a0afc7bb0f721f3c4cd83bd0fa20fac21c809481532ce46774095851a0b3a03ac7cf13361f443dd87b916a602a403a83eb012a2ce4299858518aa0ef414686e480eb02a439189970e021bfc115868d077a051c62a85ad1206104c2688075131502a639189970e021bfc29481ef045a08ac20984d10d1a051c4c580a9132502563e887bb02ce264c1f5815f0e46265c3e7899b0f722ce40e088c7012a262c2c582cf0d1a02a40a341c18fa21eec3e7899b03de07041488c5483831f3c146899a812b0fac0f7826b18aa10cc0c284110dca02541df808882bf1c8c3e7899b0fa21eec3dc8481090a0e9c11681ef07d607041358c55073a057a116c7010dfe08ac47d84190b460efc5a741c18e460e9c24284810f9e266c3e887bb0f7207bc1f5826b038208b462a426b8e021bfc38183bd0cb210541358089087e0ea42d443a7890a12043e7899b0fa21eec3dc8407074e07bc21ac28d18a90e9e38086ff04561b342cf422d8866240c1f5822d059e074c2ce814682bf265c4cd815f154a262c1d381d30866240c2fd86e502ce16b4346807580ea264a0a1c7c90a1903960a180e48423050c2a24073828601ca09ec143027904fe0a1813e830f061c108407180e208420a8c151042106460c882108293052410844318f1e15e2217c78f0c4510ae3c7857481071e3c04144298f1e1ad2210c78f0aed08ae3d6822a88331ec411544158f5e08aa206c7b304550fae2b5822a87bf106411543dd8c5608aa1ebc56f04550d2e1a5822a86930d24115435786ae08aa1acc35904550f4e2b6822a878b18b41154341868208aa1a3c34704550efe354822a877b1a841154147828e08aa1ddc79f04550e3e3d4822a871b1eac115438b8f4a08aa1a8c35104550dc63f4822a86d3180411543658ece08aa1b0c76504550d6e39e822a86a71cfc11543318ed208aa00eccbb00390c8625f88468297052c2d442998e460a620f6c73703d90a2e145837086371c345f741a7800e069a091c36902450c5e39b8414847b1c8c11e4313801a0efa0b4c7cf02d10c3e396864480eb1cdc4f0405580aa01d2181c74d1341098600c826085e71c8c20641fb83aa07ea00bc637002d04a614b812885cf138c40b42d989c62d8a165c23306c10a8618482ca85031c8458642278e8a089a03fc2ff00fd09864998e2d05c60c2a120c6e50dbe2ce42ce42358f1a086429c82b6842b00144a44139836204e20ffc029111e12541d941a781ae069a0f7c563045503f63a280fd0ad212a20f1c2ff0255075e24b822a83a710cc6db41bd8e460f8c3fc401985ea)) (q (ReplayFast.packedGroup 6 0x24fa16cc13313cd04c616c894b05f604c216cc13100ea0f7c16c8387072e08e41cc83ab081a0efc05b43ab80ea0d1c17788ee873301d41c3839704720f7c1cc836f03de0fac1ef898d0b1a0efc167809507550e660f783eb07be049c1c6843f063a0254653438780ea0c5c33087cf0452290447842d9860204c210bc43f03de0e3418e8095192104c61c3807507f60b64098839912d1080e0798217147a080a1fdc3df11de227c0e0c353068e067c0e042d999ee01d418b83fb05b20be421ac94904722a4220ec64107d61c541d343fb868e0cea1c3c2bd06750616299818485b31f3c3308a4105a708a4528429d87d605da0e0c307064e0fac0798ca9074d067619883fa82fb04bc03a416b855a07a44484075803201d20a5c4390882231a012c801004a00a204ec35302d501d660e817d133a2dfc0eb893301b6353c03a82dd13ea042426f829c80eb05f44ce81d71266036c1a98d4f015e2dfc18b81c11316027420c82d906b201d204ec17d133a075c4998d4f062e307406d80af0382262c27183ed019a12dc24a8b7f07d607bc13c8b9f0f1a02740ce843b029507064998c2907d905f64998d4f126605f460e84df01b60d4c08483cb0102021c13e81f506ae02741698031086a36b20b5c1f502d505f616e81c102f909465b78250839f1cb4397830a8383148c4998c5f015d05f618b8c1d02fa05c4227819882d324cc06d8d4f032a05a20bec2dd0ede0c5c60e8933083a036c0578d4f092a112c25b819502d2266c55281cf038201b430e838707661014642877108d105a60b487cf131601b4271806302f9113e3e78661089b290431344458a4a344221ecb1111e507062718b1a831f0da41b081c082c70404105830682030d1c1ef800d06a6063c4c681f515820b4c0b182b1074e059c0804317888a10f400c8997001a0c5a222c96305c62512220c03f0b3d10f64a282f912090c5e45d82fb128907a61a982ad06a207a416980e703ce0c5a21bc71506c2251c44842d5852e17ec1ef82d4886b00cc24744218c9e193435243fb868210621e0c7611bbd093e12785a887130e342d242fd8b4a00fc37242d5828e1b9c42a843f06f907a61a9835105a905ae1ab82d2815f09846a74079927200144a587290c2a0eb46a185f10606039c07481e7065e0b44497404d88ae3182025c6150b5e0b6c451807900960ebc1e0804d08462d14476404d809a0c04451404d82d602bc2e1872b126a07a44a58a3b0f7625243df83030f321a6434d804d12660bf449c816d02ad0bf639586170f761e642ac8a3b075a1ffa026c54d0c2e1eec4348935033e16bc6038b270a0e0fec16285a50eb624e4211804c83d32a540028420815f02bc0b5c43505b502be4a285ad152a185c3958869126a28ec4a4800512961eec18187990d321a6c2ac815505fa24e41d68a55011e07a41c487e702d602bc37e42fd8e5600144a583030d1a081c21c82fd126616bc11c86e5007e0b141fbccdd114505562ad85590eb6199c33283f702a910d654a872b096212fc49c8421087200144a587bb0f32153421982fd126510ce0cf85af0289108651d894888230d8420c4409868e0d4c20a440788ea0e845158e9086fb0da40a38127073a0df215ac16708310ace15a82b311a50f9e1b483dd06c2046c2124245865209141d943a985360dc41b74399867e252a1bec14706e210521bdce5113f90cfe006833585f2242a183c34707be0dba149c94b00ee0a4c17fc01913390a4e006826385f62302004c0091abe098c672412587320492141c39506d509fe177896884e70014138c00d00ed093e01f81450dca13cc210838c849b0bfc62c424582ce0d6c115415d82ce0d6c0f0415192160bb44b4413d84e2020c141806980ba049a01fc03f030604f4002840b051a01a414b8a910a0e01dc6038149824e10fc12787ea824f0d2c1a4808881b700645f940b38c7610e42d78a8c80ef25a4171894a80d301dc00c815c807f04f4125803f0466084a01fc309027a1cac0a4800500d2054401f824b0816196c28382930c16091405984f70466036c34686c9024e0872122c005007e196c328864d01b709144c480da848b1ee464b8170829301a40a8840b09e60522109c5fb03f208720a8c13d00d2001414b81510a0e301c107c8c102e70bec4a541518b5e0d1c1b780b70b120efc2064149851a02ce1be8c5480d301a409e800d081614a400c843480d302cc034813d001a141c16e8029096e003432d800502920d5c0a840b3827a003400280b28293063407c8c971339036e1a9822a80d304f4006800500d202ce26f807780321072034c149027a02cc59c80691002022421f805d0f6a051436b824d044901a609e80b301b6039c59c88e300521254042807700d20eb425f872d001a05cc2948c0d05b9063607c8e0a82e704f40fa814901662ce40b9820f0d961b5c0c6420f828a1b64366818d843a09141394173827a07d405980db16720034205810d04461b2400c82730ca631520a4c13d01662ce44718029092a021403b8069075a12fc396854d0b06393c06dc0db1bb502ce09e8029001a141c043818d01e6110403484bf01660fc416e814902ee160c0a8cba501820f2a059c0f3031a102c00280b30b06137c1d48176816704f40798abd10820b440c68087001a0f2c66985f70426083c05981770b0e) (ReplayFast.packedGroup 6 0x24cc06d8261019a12dc5e4898b00c6009404380ad06c607141918b0b11ee25b4077869c805300cc005815700ad002e0058e2d00d600a403c84df033e002c17c8949086a16bc0c2805080d7002c103833a80530c5c014806b1bed01e603c88a30602002a047c30105da229203cc00b040e3252014c2f9001700a4005843c8077035c07780c2801700a40058033041a023c4854029801600cc18b802900f21ef404a80191266267429a82810c9623dc0e880fb01b500a6005807901660c5c03580191266036c0198019133a14d426f80d904321c844c58317005204245d983cb091a309c29081f90102021c01889f51ab200ea06cc72104f2115c09440b3801601e404ac31700d608341384079803201e404a893300f2040204ac1011bed023e3a68bab062d01e6005831700d71ef4019400b80162c4403584df00160e5c4798a8f047216bc0c288ed185e2a44028ca0f00a20362035c00b007b337444f400b8032002c01e8a9c801701e426f83970466002c31d806300d6299404a8a36801701e401e83970262006418b8029092a0ecc20284df131604241e5825303ea002c2fd862f07dd002e01987bb062e12fc30e8873130e137c394874d075a0c842f5831b0d3205540478381091e002c1164079807a012e6a781ea807b0e5c098803d0b5e003401987bb0466067c1b7832f053e137c3a687770a0e12b42d1403d872e16bc119803302621d3439487bb007a104c0598a7b029500f60988397007a228c49c893510d200cc3dd82330e9a0c5c0458de9026a04bc22287751ad22b5c32d8781109203f44a083ad14aa01e4190868d04be1e4c025875a81fb011c01987290b5e134422a8745094a03f42a688b90f321a341978144807b04c401987bb0e520e5c18b82fb115622bc30e82e3030608a445382a5026a16b40a488b7075a0c84549825d14aa0c1422981cb0f260e0c01e4149826a011c11488a70466134422a8745094a03f42a680330f761ca42d7874d0f2a1e64520868d065e196c0a2c2410b1a0dba09ac2330bf6070c109824b024504c61cb8005003208bc4858273000a2304002817282433274019410d83a61292083c12f00ad04066a782fb04c90116022800d01cf08344b4404580661f1418b899d1316254418582e50572018c31d855302de0114111868d0c16079c12d88b881bf1a9421083b504de10a205bc35b06ca0f4c20c407d825e01d66c5824680df035c06f88d280ab015403a8087081201f4206403381ce00cc0378317016e08a46c580b4806b0dbc197812700ba086c01a812081cf039c08082f912950406073894b0066242c17d8077001a2302065c36901960f741db40e7841a00ca05bc12f006502a647f800d12b901f638a83651c9215ca03ac3bf00ab0d1c1a98a430752080c044403581ce079c1604033803200d460e806f006624cc6a7819912660b9465c8b7f040e26e44a8830b06a612541f68e5105ba1c8403a4033859a040416e8035183a01bc18b88a91266041c24a8033010a26e44a88353021208644b682a500fa262c27080631492299405b808906c6015447b407d92a20c5c2d684bd040e073c35d89870772109c0f683f3075a15746a8838500fa079c02481ad04422e340d480a880671f6424a88a912660b74390861916fe0da41718951021207e40388b8d1316109c086873b0d1a0f7436386c1184609d432d878d077622446d680330c0504360fc83690e3216fc1bf809d1bba0cf4044410784c222a2080c2cd00de00d460e8207115224cc171830b01a739441f640b7813a02b41918dac80e307e45c6815f120d00d600c8c1d00de0c5c16688a9006a0b744ce893300e2066455280b70a3e036c057804f01a612541a987d10eee1d4c4b68351055a238c0b589ed010a262c2708a5a816f01c45528199126622a401a899d021625b4152875301b602bc05b80d38c1618740d58044816f125416e82071152073c3e8898710e61ddc28d814f15ae206c05b898b0766101437e81cb06ea114c0e380d3057502de27080630c762e9c5328401012b2bd453e4071933a1f4473086610fa2113201ac99d126600d406686ee806b26742bf8aa50fa224cc0368191030e022406d81f506ae02741688dad020e04340388323006600d203ac78d18460ef420a822b06b2174201dc71708aa00ea037c06f041a01d2037c07507be04c4037834702020c1c14b8a3907d6103421b83a680df01bc03b407b86b60ad2037c13100ea058c037813100ea0f7c03d8199052e02dc548836f010e0efc206858d012904a618f8d1e812b0f7c14b86e5081a07bc04a82910dda0bbc648407b80ea0c5c0978229026a02d2037c17d029201d409381a102620d2c51c8349068e0d041ef807b05aa10fc17e81450b4a0e2c1c783bd007e04a4102806f09b2060a05ac0b5126101be51c806f049d0816294847d0a660ada037c1a100ba085c3da872500de092415b821b09ea06fc102407b82fa01d41a08131033201ec18b421783420e620a4c17d00ea049c1ef8131071a07bc0b3834b068e0d0418b814900f6066421f8217063a02541708c6080f70e1c03d424f834228e416c84e7087e093a0a4c075024e06841a38341062e05240cc82d9070e228c1ccc4df08050e1e09a80b482930d2c51c812707be10fc372831d012a052437642d983321f3c16c893111fa))) (q (q (ReplayFast.packedGroup 6 0x60c081806e82330bd4106804102323262037c0451a9e060c02b806e820704ac02682f50082046417b8ae6809b010402b810302fe0abc0fe81d5031601345844103817206cc11d852116f2234c158810280df01bc64a40e18a4202e4089837903f607f40704273966608344dc40fb81f60662125c0570296123c4da814308bd05b603b80450172015c3dd8c2f03e205b4593413580ae04d40de818c83a7390c0a5400b8436092c0e940098012002a138cd6f0015099e203800a83bf077c005416d84ce002a092c12500150286050800a806705b4005401f8066007a0ffc1ff001500de01b800a84db0e4400541198232002a09cc139001508f611e800a84cb0f1c00540d581aa002a12fc40f00150976179800a84b70c4c00541fb83f6002a0eec1dd00150956144800a84a70b0c00540a5814a002a0ecc1d9001506c60d8800a836b06d400541b38366002a127c30d0015092601982c88393072400542418542002a104c209001508ee1bb800a845f0d3400541d583aa002a115c3190015088e6b2800a844309540054017802e002a0c9c1930015040e081800a84372034005412d806604b2020c04100150856195800a82b7056c005421395ca002a102c82b0015080e570800a819303240054201873e002a0f8c5bd001507be43a800a83db247400540b98172002a0f5c63f00150086019802083cf143c00541d38c66002a0e5c8250015010e021800a832f065c00541c78d0e002a0e2c0330ffd070e165800a80a7014c00541bd86ba002a0d6c355001506ae1a7800a835330ac00541a79712002a0d1cc3700150686362800a83231714005418d9c8a002a0c3c93d0015061659a800a82ff0ccc005417d9c02002a0bacacd001505ce356800a82df36f4005416b9a62002a0b4c97f0015057e2a5800a82ab00cc1ed414f9662002a0a5c9bb001505265a8800a828b0c940054143862a002a09ac5e3001504c631a800a82530a3c00541218736002a08ec3a1001504562ef800a8227179400541118b76002a080c5b9001503fe184800a81f718dc00540ed8e3e002a055c3950015023e31c800a80ff294c00540578e46002a022c1eb008a01fc005872301fa01bc4a582291262030c4a48057011e02ac26f819f060e039e3b5832681571f3c5f1812e80af002c39180fd018608a4498894b0a4202e406b84df033e015c01d80ab0766234c0ea82af03fa07ec070c18b0852109206bc7531b9e04ba061c00b0a4202e43918043037a0b1c18485dd07660ddc44b8a2b1136035c0778a990a02004a05ac00b0e46115c070408d884e372c097407f80161c8c1fb806f80161484052823a808b252c02288a3125e01bc038c2e9126501be005808d011e01f426f819f07be01a403889490f9e01fc38d85c5056624c45208acf0cb6141c0a985a300de07bc0ea80b480ff002c1b480b90e4601fc1968377016a07545bc88d30e3a02841b08012816b002c05c87230bca2acc72283e705e2063a034c00b0b7a0a24105822500d20dba047c00b06d2203431984e1062a0cb40ea836500de0a62046c92f0676002c05c87230b7a2d44144836d04160dac1968631044a07dc0f9805d14860224037837901da047409d84d502fd0116022827e80ff002c391836503de14a422b808c808b01fc0228105011d01c600580b9008606f41b4814706e20df41ce83b7065208ac040829b03e208041d983d310250116022812f00e202d400583df06d21f3c05c8723125e23b407f84170b7a2d441338a4112620cc41a082b300f6106438e89410a9a11245b440b58016147c39188ed02ea0a0c49c407180161f3c05c872311da16f41338b2680af002c0ad832d101901161cb800b06120db447640338b86002e00c800b130e00cc49a80451156003417c88f4808b006400582fb126900ce00c80e680170404005803301ce0af402b893300e2030c3b7821905f225b4479830b135604444cd8aa5008901c602b810101ce24cc43982bd001600cc3e28729016a1484061821905f225b4479830b0eb207e40388495097a154c4c583b3110e22e43468b4b0286266a061c033016a002c66082fe80af040407380fb001a0be4061805681fb003426a887f01ee069c43e8b0481cf03f406d80fd05c6030c073410181fa353c10680b50066002c660826281fb24cc07dc20d1296030e05a800b0a3e048205ac3ed016a030c17a812f05fe0c5c33080c302f2196c019874d001610bc06c87c516a603ec6a782610aa626ac45c898b0d1a05ba07dc12f16a608cc29081f90bf6353c0d1821d171a383a06cc12f01b6030e00c812f126502d609782ff0066002c3e28b268167066c4f8402985c60e8a005c00b005202cc09782dc816702d40598e2c816b00a4019800b02ae02cc4798933016a1eec0b48d4f154a065403640b58066002c0ab80b3005209b2059c029025d01e61068076805300a403c800b022900a603c8029001624fc17d82e3015222d2056c8af05f624e203cc0791a0600ca03cc029041a083c0198d0300f1025634682ce810f08544a5407980f2044c0144079805200cc03c87bb010d01e603c8029062e08a461d80b480f300a46fb80790051021e6fb807980d60b8c073406b801a015e106890a805338b40144051933a148c3a6818d0eed00a6005803302ae23cc019802900160b74394831702ae) (ReplayFast.packedGroup 6 0x10e40988c33086613cc62d402380a2138c173805f058a10e42d7802280bf2524171896680b73114034401d8016148c3dd874d1476327c4c481610cba198c06384c91afa0072011c9c9007e008a029c26f0105004e02880130067060c0b18366805f01441ef84d702ce0d6c4a18127016e01ec3898361094a0a54216806f083e167a009cc07002604bc29181b680470a1c10440138016017c04280510066004c103809b0046141c64a802e807b053408080a4805f25243e78acf048d008e02883df0826056c0558057025e08ac29d81cb0e2e1c4c22c80e3004600bc36783d10296049c21686730829004e005805f010a01440ad812f013600f42998053192a014429983df0826056c055812f011e064c0d383cf00c2016c2c2812716f2103411180e3002619340c2403d8826015c11581cb0e2e116407182030079026e028812f0e9a1eec59d87bb0e9a104c055822b03961c5c22c80e3005e29c40a5405f80a2104c019815b08aa028402f809b040e3254005874d030e141c055894918c21f3c1768989193e0404497865b0a9a1e440da814a8137061c28381cd072d017e20984550142056c1ef815d02ce0d6c4a18295024e1042029cc6111da050c0c2405180be014c504812f12960dec02f80510016252c064833480d3138405580570426192c129819716f1016627080ab00b1017e097805f1b9e1d4c169405f80a2017c006812f00a623b403488ff019a026a034c00b025e014402f800d036233041a983471b9e1d2c3a988f1055a2bc46d580b501de03cc35c8d2480bf0cec0ec805080a70144029894b067e01da02cc1310479014e02880530fa2136c09781d906760af402f874501ee066c4f88bf500b2047c0608067098a06ba033c069127d014e26d84550322014c02f874501ee2fd405940538016032419d4051841e0d9c097805300a206dc03380bb1145019e28f82fb001e12e44a0405180a2060a029c20f06ce014c0c1812f036e019c05dcd830ddd019e047820b04aa03440b78df111a60ac42a44053830604bc1b3800b09a6097c0c380ab011e019c071816b00b605bc029840b017e0a5c223406780ae089c3c88345068e246c215405f8e8a03dc60b84db00be2694033400391da23c400187531cb20e5a05cc33b027227aa052c1b5049501be388870102bd01460c9808f041609540b7821d02ea37c41bf81f50e162eda021c327027e03cc14e400b80a2010c005806f1d9201bc57789328017002c0f1812b059a0146106800b80860144037800b183901be0ff80630409002e0288043001a04bc052806f066a01bc15e800b00d2033437783df033e0c1c118841d064d026e17c8bd1120101be4a5800b127e08a4037809a814b04bc0288043001a02e419a80b90f761d3415e800b14d201a204dc93111fa2522034c2f901510146025804300a20d1c021822106cd0146005824d013601a402882dc80d3026c02180a5041e01a40058d03127e0be447f40a5808602941b3409b849a041a034c52100d1022638382b1036a044a034c221040207e40f88a0f02e63612022c12f1982083a021c045008601a412781d706d2010407681b301121e34295823480d301a4021407184860392034c00b049e083404d4043867601c402180450306036c0cf83df00d101c619d80770016010c0ab8bf30f76010c005804503060b8c0cf813312b9010e19d80bb01b2002c49f894b125e011405e8043033223f4498822900e102f605d894b125e0364038804505aa06643e7800b127e076416d88a3001e06ba05dc0d90173252c0058d03127d022605c83dd06c2050c05d40438086022205dc11b0195022604487010172051c0b88215073902261b480b9028e05c41224045808a01f600c8a9c808b0834022833a80df051c021837101fe0a9a022c00b008a01bc03e895d12d224bc3e88183148604ca03ec07705c601f2037c369078a03f2026c9fd025e08a46c58976808b013402280191266093c64c404d841a0116005804505ba013407c899c809b002c67a82dc808b01bc005804d01ae060c0378229008a0cec00581f104aa082c0e480bb043a00b41f18250808b17fc26d83b1008a1c14086404d8cb604a40a180bd1312145c4d84045808a0132037c0c30cb6060c00580ff086201bc0c08cfb021d01be005845b067607c412a820b025e08740158225042207dc037805d14861c040448c6d06dd030e00580c301af060467a810e8177076405d40c383060f8406140bb801602ea061c00b0676049405dc1f10416072401583a480df03fc00580b903e2095406f81a2809b17fc05c81e707620c440f5404584aa07b2005c00b008a04640264045808a002c1278336808b0834005c00b017603847648044801702ec061806f068e035c26f83df033e0dbc03780e10016039a06bc0450176038419a80bb008a038411482f901ae23c207ec1f703dd032e0c781e7019502f6094814319c502ee02280c301b630bc1b4806f00ae02e40f8814904aa082c09a8225043a115c1b2805d03ee07cc38e81270112290c1f480bd01760f5c0bb40e180de04e40ff40c3818601bc0b6804501c207fc76440e1808a01bc09c8ec8818705b4022806f001a0cd4721816d00de015c07e80c30452011400680b9043608ec1d982f911e2035c01d884d055e0754070410392a61894151893480df)) (q (ReplayFast.packedGroup 6 0x67c1ef80351876137c49f401592920cec0cf80fb052e0024548400d8002004c0194009852e0f7c093843f006e1b9c01f83888003004c000800d0012002c00a87c30d26081c3958003008e0d7c10689d102a208a44c1875901261e5411b854d12b1005617c808680130034000801305f200241038003126a24e416f812f001f002c049802c80130be400587bb0e9a1cac4a4823905ae0024548400d8002081c1b3400981fe16bc1978345141e1e5c21f80948003004c004800f0016067c1068015003a011400586110d261cac001874d000223e425f83ad14762be42f882bf012e23ba000c003000212fc053400180161f0c099800d0e9a184434981050e56000c64f85590ab6165c09782290d2e0f944a78393106e203c40e802105c6255c1d68af900720004075401d801623b44a580291be500561068397002a242c0058003072e005447c83ad097e23d431e872b0e9a1eec11488f1159e13ac0e24015801608e407f85af01f6070c097800d04aa00ac132843f043a01cc0dc400f8012003c00a81830016000c24a8a75012e25ca00ac00b0d26000c24a8a751272228c57c80e9012624ba007c00b0026000c004849514ea0e5c007812f0076005447c88f5180e38f418785130a4a055200ac23901fe004c2d7800301f606b40e18255005e1b8421f801d05c6005200ec00b00ae0474136806507f2020a007c00b072e000c49c801d11d90026009800f004e0024005820d00860116035896907aa0622021c12f008623d40164043801a04bc1068042805b002c3a687c30d261cac1818c9f1ad21a5c1f2802c8087002c3a687c30d261cac45c8a3b180e0584289852502060ebc34b884a8013003c004812f041a009c007804304c61d3472c85230349010e097820d004e003c131800b0026000c023800b0e9a115426880570f861a4c45c8e590a9a141c253816513ae02c4071402f8b5e000c12d800b06860a34091402d82c21e0a013c00b00260e5c2d78005001e0d7c07f8239005e067c0168a0912021eec03680fb04aa00344f986e1004e0dba016c00b033e04141cb82390b5e0014001804706be1364016890b0f7601b40ed8c2e805b002c11c80ff0006011c07d81ad0482095400686e100561e6c016836f043a04f41bc805708aa19540df402f80160e5c11c80130b5e000c023802f011629d4457889f098e03ec1208255116a099402b81e104da1584376403b80160e5c002800313a2242c00ec615003900be0058013072e010c30a8367003b16bc0d681c30702108c1e180490289003e0058013025e250400787c30d7623b4106894b0e9a00743588029801a24bc19c8246803b002c009820d12961d343e18003008e228c64f801d0a9a24fc2688e3f0305003e00588ed072e0a5c00280fb0006011c07f81ad0482095454283810d1a04bc007800d152200b4013c13d00ae09b2007c94b0f761d3416d88a3117215340f0893f001e2852009c20d002600a4013812f04520cd43ec8be31b0100a601480130fb20034017812f052608a45f182fb114d00be00987d9000600a40068ba9007500a61068013009a060c19d810500060d7c103802f005204bc00584cb0e560dcc21386110fb20a4c28f83ff0d2e35ac6e780cf0b021bc40bd87cb04ae3552017c00313a2000c0978d8b0799009e4a587d9008a04ba009c20d0026009c017812f00a228946c589cc80a3002c1a3800d06e20152017c05f0026009c017833a809b04bc03a894a808b2f8c123402f80160dc400180fb052e00bc04f83bf148500be0058371000603ec14b836f013e0ef409e4027805e11840138366805f000c5d48013005e0d4c097804513b6000c0978013175200bc1a98045036e0dc402680ff000603ec12a81c300fe08bc22140459296252445187d106e22f8c6ad89310a9a0672017c0031752004c09781b7005e276c1b88239008a013602682f71182362c58c404d85f6227a022c0ff00ae03ec12a81c3045e1b8408a8443077e09c4531402f92962524451892f0fa2372c1b882eb01fe00ba021c003015900be211803711d9004e106800b0e62010c3498611005e165c02280f500260cd2022c00b0e621f1434981bb0c221314001835f10d2252c49c874d0a2e33cc18183d9084e05643c086c715e620c412c8277012209ea021c02f008a29b4021800d01ea0cd2021c461067600b60058003033203ec14b8255035a03fc10e802d0371009e001819901f60a5c12a81ad028a0874013822900ca045c1d2402f841a013401780450016000c0238871025e33044e889ab141100f608881d5022900ee4a58939011a228a017c20d025e330403b4023875a0922009c12f19820a4a001c20d0005002617d88b68007004c001894b00460cd400680088047002c001801300a203240a8803b00d214cc0ad8ce301561184271825d0c0a00f2009c20f0007004c0118051033e04bc021802f0f9e000a004c00b00a2067c2718009025d00be005812f005e021403089fb12921284503404380a204bc230815b0172067c1a3803b060e08a40214023802601440cf812f0f76008c02d800380c60af40338523001a08a400182f911fa24c2031c00b09c60cec004c08f00c62abc004807080b706c4055805104ba074c60381dd0a0e2de411540238016016c011808500c2252417c839680c30144271812f058a) (q (ReplayFast.packedGroup 5 0xd4c06a898b075a106c34b80a2800f002c000800d001e0014001899d0f9e24cc395874d015e01f453484b7012e06544c5806d04fa0092002c001133a0014000800b001e24cc00187cf0a2e1314567896d130e1844057807d17a607a400f4005801e00046574003800200240bc801912660ae400a8011000e08645a9804101da0fb4172800501f606b412a8233038609b456d86e10516000c1df8073047d002600c800116a60004006899d1266005400381790036004c07782b1001206b400b80990f72070a00dc001001a2674499801502f21f4400980ef0562005e007800d046609040a2806d00ba27c200ac019000205e40098b53001a03ec11981ad002e00ac1bc4013800201f2007c00900020b72004c019000238b4006800111e6003c00481091539002600680010012137c29a8281035223dc0e881c700ae04ec0a9818d01e20f2c54e400f801a0004479893300420004006800909be267400e88f3130e004c03e83cb010200540078357013a00c40c88dac802b000400688f30012137c03e83cb00ae26740bc80fb002e0a1401588f71b5a29ac622809c80270034000800900ae04ec26f893311e603741f8822d0e3611640d4818d06f2074407883cb17e500260008e2d00320024005800111e6007426586110e5609544dc800d0016000400e8427002a2674479846112a20c2c08483ad1aa20fcc2a7868f0702006c09681e503420502004c00102f200640008015126623cc4ce82b90012004a010c2e30212254200ac0011c5a00040068015097a098200ac01500320004005801d084e24cc4c387d50c22118434b83ff1ad61e2c057883500450056006800102f2005402c8020802b000471680148043132c0278938803b0004006800b11e603244c5401580320034000839711e6073c0068001001603244c586150fa203ec4c3805701fe06b412a822f037a00f408e811518aa23dc38c84e9002a147c5f18dcf0ef625b43a7813702aa0aa413483f4802b0034000800b04aa03ec02b81bd045e315427480c91316261c08580c512da09ac3a982690389004e00080ff008209cc0b483c106a6308c133810103be02240a7400380161aec07d80ff035a08cc0e186e107fa020c0018081043e0f24221400d8002012a004c00b0d7603ec02b80ff038606b412a82330356048413686e108860204041400380a6002a000c0130002003400183df0381000e03c8013001a000400a800906761f3c0058207033e0f7c00180470266082c1b7812705c6008405440098676067c1ef80fb033200246024015802a0cec3e7800b125e1cac097820b04aa08a400e89308043057410b401d8556) (ReplayFast.packedGroup 2 0x640008b53001600040078005008203b449980030366095400383ed019a02bc03e84b70012262c04b81d719150026006808f02fa0352003c001001e001449980d3015d001600680010016003c001899d0f9e24cc4c3872b000a001c057807d096e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477551 : (runProg 6 (evenMask 217) (s2477551,get4 s2477551 0) p2477551).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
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
  intro h22 h28 h58 h60 h90 h94 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2477551 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3319,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z964,Z4140,Z964,Z964⟩,(R u101 Z1934 101),Z2644⟩,⟨⟨(R u71 Z321 71),Z3920,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1212,Z2157,Z2796⟩,⟨⟨Z541,Z3991,Z541,Z541⟩,(R u60 (R u28 Z1414 28) 60),(R u101 Z2320 101),(R u121 Z2931 121)⟩,⟨⟨Z773,Z4061,Z773,Z773⟩,Z1712,(R Z2461 u176 176),(R u94 Z3193 94)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3425,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1020 u92 92),Z4160,(R Z1020 u92 92),(R Z1020 u92 92)⟩,(R u101 (R u71 Z2000 71) 101),Z2663⟩,⟨⟨(R u71 Z368 71),(R Z3941 u22 22),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1235,Z2201,Z2834⟩,⟨⟨(R Z597 u92 92),(R Z4009 u22 22),(R Z597 u92 92),(R Z597 u92 92)⟩,(R u94 Z1541 94),Z2346,(R u121 Z2978 121)⟩,⟨⟨Z804,Z4079,Z804,Z804⟩,Z1758,Z2483,Z3247⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3666,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u94 Z1104 94),Z2058,(R Z2698 u124 124)⟩,⟨⟨Z440,Z3958,Z440,Z440⟩,(R Z1367 u155 155),(R u60 Z2233 60),(R Z2880 u184 184)⟩,⟨⟨(R Z651 u69 69),(R Z4026 u90 90),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1583,Z2374,(R u121 Z3039 121)⟩,⟨⟨(R u65 Z853 65),Z4103,(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z1843 u164 164),(R u121 Z2532 121),Z3268⟩⟩,⟨⟨⟨Z186,Z3898,Z186,Z186⟩,(R u71 Z1158 71),Z2117,Z2764⟩,⟨⟨Z484,Z3974,Z484,Z484⟩,(R u28 Z1397 28),Z2264,Z2907⟩,⟨⟨(R u7 Z725 7),Z4043,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u28 Z1611 28),Z2409,(R u121 Z3137 121)⟩,⟨⟨(R Z912 u90 90),Z4120,(R Z912 u90 90),(R Z912 u90 90)⟩,(R u101 Z1891 101),Z2590,Z3292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3324,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z997,Z4145,Z997,Z997⟩,(R u101 Z1938 101),Z2648⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3925,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1219,Z2164,Z2802⟩,⟨⟨Z574,Z3995,Z574,Z574⟩,(R (R Z1470 u30 30) u157 157),Z2330,(R u121 Z2935 121)⟩,⟨⟨Z788,Z4066,Z788,Z788⟩,Z1728,Z2465,(R u94 Z3200 94)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3501,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1046 u5 5) u22 22),Z4167,(R (R Z1046 u5 5) u22 22),(R (R Z1046 u5 5) u22 22)⟩,Z2029,Z2674⟩,⟨⟨Z387,Z3945,Z387,Z387⟩,(R u57 Z1245 57),Z2219,Z2841⟩,⟨⟨Z605,(R Z4013 u22 22),Z605,Z605⟩,(R u94 (R Z1549 u90 90) 94),Z2356,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z811,Z4088,Z811,Z811⟩,Z1763,Z2487,Z3255⟩⟩,⟨⟨⟨Z141,Z3752,Z141,Z141⟩,(R u94 Z1119 94),Z2064,(R u37 Z2712 37)⟩,⟨⟨Z456,(R Z3962 u90 90),Z456,Z456⟩,Z1384,(R u60 Z2239 60),Z2886⟩,⟨⟨(R u94 Z688 94),(R Z4030 u90 90),(R u94 Z688 94),(R u94 Z688 94)⟩,Z1588,Z2380,(R u60 (R u28 Z3072 28) 60)⟩,⟨⟨Z879,Z4107,Z879,Z879⟩,Z1857,(R (R Z2562 u58 58) u178 178),Z3272⟩⟩,⟨⟨⟨Z284,(R Z3903 u90 90),Z284,Z284⟩,(R u71 Z1167 71),(R (R Z2138 u58 58) u170 170),Z2780⟩,⟨⟨Z503,Z3979,Z503,Z503⟩,(R u60 (R u28 Z1401 28) 60),Z2276,Z2911⟩,⟨⟨(R u71 Z740 71),Z4048,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u94 Z1636 94),Z2415,(R u121 Z3144 121)⟩,⟨⟨Z921,Z4125,Z921,Z921⟩,(R u101 Z1898 101),Z2594,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3359,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1003,Z4149,Z1003,Z1003⟩,Z1957,(R u60 Z2652 60)⟩,⟨⟨(R u7 Z342 7),Z3930,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1223,Z2168,Z2808⟩,⟨⟨Z581,(R Z4000 u22 22),Z581,Z581⟩,Z1499,Z2336,(R u121 Z2939 121)⟩,⟨⟨Z795,Z4070,Z795,Z795⟩,Z1749,Z2473,Z3225⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3546,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1056,Z2050,Z2680⟩,⟨⟨(R u65 Z415 65),Z3949,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u121 Z1277 121),Z2223,Z2853⟩,⟨⟨Z631,(R Z4018 u90 90),Z631,Z631⟩,Z1557,Z2362,(R u57 Z3010 57)⟩,⟨⟨(R u1 Z823 1),Z4092,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1799,(R u57 Z2497 57),Z3260⟩⟩,⟨⟨⟨Z178,Z3816,Z178,Z178⟩,Z1125,(R u57 Z2076 57),(R u101 Z2734 101)⟩,⟨⟨Z461,Z3966,Z461,Z461⟩,(R Z1388 u92 92),Z2250,Z2891⟩,⟨⟨(R u94 Z697 94),Z4035,(R u94 Z697 94),(R u94 Z697 94)⟩,Z1592,Z2385,(R u57 Z3111 57)⟩,⟨⟨Z891,Z4112,Z891,Z891⟩,Z1866,Z2568,(R u60 Z3276 60)⟩⟩,⟨⟨⟨Z290,Z3908,Z290,Z290⟩,(R u71 Z1175 71),(R (R Z2143 u58 58) u170 170),Z2786⟩,⟨⟨Z523,Z3983,Z523,Z523⟩,(R u28 Z1405 28),(R Z2299 u173 173),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z748 71),Z4053,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u37 (R u1 Z1666 1) 37),Z2427,Z3172⟩,⟨⟨Z945,Z4131,Z945,Z945⟩,Z1905,(R Z2619 u179 179),Z3306⟩⟩⟩,⟨⟨⟨⟨Z35,Z3390,Z35,Z35⟩,⟨Z1012,Z4154,Z1012,Z1012⟩,(R u37 (R u7 Z1974 7) 37),(R u60 Z2658 60)⟩,⟨⟨(R u71 Z364 71),Z3937,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1227,(R Z2193 u171 171),Z2817⟩,⟨⟨(R Z593 u92 92),(R Z4005 u22 22),(R Z593 u92 92),(R Z593 u92 92)⟩,(R u94 Z1534 94),Z2342,(R u121 Z2943 121)⟩,⟨⟨Z800,Z4074,Z800,Z800⟩,Z1754,Z2478,(R Z3234 u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3651,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1072 u69 69),Z2054,Z2689⟩,⟨⟨(R u65 Z424 65),Z3953,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u28 Z1290 28),Z2227,Z2858⟩,⟨⟨(R Z646 u69 69),(R Z4022 u90 90),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1566,Z2369,(R u57 Z3014 57)⟩,⟨⟨(R u65 Z845 65),Z4099,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1818,(R u121 Z2519 121),Z3264⟩⟩,⟨⟨⟨Z182,Z3868,Z182,Z182⟩,(R u7 Z1137 7),(R u121 Z2100 121),Z2748⟩,⟨⟨Z473,Z3970,Z473,Z473⟩,(R Z1392 u92 92),Z2256,Z2897⟩,⟨⟨(R u7 Z713 7),Z4039,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1598,Z2394,(R u57 Z3118 57)⟩,⟨⟨Z903,Z4116,Z903,Z903⟩,Z1870,Z2580,(R u60 Z3281 60)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3913,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1201,Z2152,Z2792⟩,⟨⟨Z531,Z3987,Z531,Z531⟩,(R u60 (R u28 Z1409 28) 60),(R u101 Z2311 101),(R u57 Z2927 57)⟩,⟨⟨Z758,Z4057,Z758,Z758⟩,(R u101 (R u65 Z1692 65) 101),Z2435,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨⟨Z952,Z4135,Z952,Z952⟩,(R u37 Z1911 37),Z2639,(R Z3313 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3321,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z966,Z4141,Z966,Z966⟩,(R u101 Z1935 101),Z2645⟩,⟨⟨(R u71 Z327 71),Z3921,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1213,Z2158,Z2797⟩,⟨⟨Z545,Z3992,Z545,Z545⟩,Z1447,(R u101 Z2322 101),(R u121 Z2932 121)⟩,⟨⟨Z774,Z4063,Z774,Z774⟩,Z1723,Z2462,(R u94 Z3194 94)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3427,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1021 u92 92),Z4161,(R Z1021 u92 92),(R Z1021 u92 92)⟩,Z2011,(R u60 Z2664 60)⟩,⟨⟨(R u71 Z369 71),(R Z3942 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 Z1239 57),Z2214,Z2836⟩,⟨⟨(R Z598 u92 92),(R Z4010 u22 22),(R Z598 u92 92),(R Z598 u92 92)⟩,(R u94 Z1542 94),Z2348,(R u121 Z2980 121)⟩,⟨⟨Z805,Z4080,Z805,Z805⟩,Z1759,Z2484,Z3251⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3668,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u94 Z1107 94),Z2059,(R u37 Z2703 37)⟩,⟨⟨Z450,Z3959,Z450,Z450⟩,Z1378,Z2234,(R Z2882 u184 184)⟩,⟨⟨Z652,(R Z4027 u90 90),Z652,Z652⟩,Z1584,Z2376,(R u121 Z3040 121)⟩,⟨⟨Z859,Z4104,Z859,Z859⟩,(R Z1844 u164 164),Z2541,(R u60 Z3269 60)⟩⟩,⟨⟨⟨Z187,Z3899,Z187,Z187⟩,(R u71 Z1161 71),Z2124,Z2767⟩,⟨⟨(R Z487 u90 90),Z3975,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u60 (R u28 Z1398 28) 60),Z2267,Z2908⟩,⟨⟨(R u71 Z733 71),Z4044,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u28 Z1612 28),Z2411,(R u121 Z3138 121)⟩,⟨⟨(R Z915 u90 90),Z4121,(R Z915 u90 90),(R Z915 u90 90)⟩,(R u101 Z1892 101),Z2591,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3325,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z999,Z4146,Z999,Z999⟩,(R u101 Z1939 101),(R u60 Z2649 60)⟩,⟨⟨Z334,Z3926,Z334,Z334⟩,Z1220,Z2165,Z2803⟩,⟨⟨Z576,Z3997,Z576,Z576⟩,(R (R Z1471 u30 30) u157 157),Z2332,(R u121 Z2936 121)⟩,⟨⟨Z790,Z4067,Z790,Z790⟩,Z1734,Z2466,(R u94 Z3203 94)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3506,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1050,Z2031,Z2676⟩,⟨⟨(R u1 Z389 1),Z3946,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1248 57),Z2220,Z2843⟩,⟨⟨Z609,(R Z4015 u22 22),Z609,Z609⟩,(R u94 (R Z1551 u90 90) 94),Z2358,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u1 Z817 1),Z4089,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1765,Z2488,Z3257⟩⟩,⟨⟨⟨Z159,Z3754,Z159,Z159⟩,(R u94 Z1120 94),(R u57 Z2067 57),(R u37 Z2719 37)⟩,⟨⟨Z457,Z3963,Z457,Z457⟩,Z1385,(R u60 Z2240 60),Z2887⟩,⟨⟨(R u94 Z690 94),(R Z4032 u90 90),(R u94 Z690 94),(R u94 Z690 94)⟩,Z1589,Z2381,Z3105⟩,⟨⟨Z884,Z4108,Z884,Z884⟩,Z1858,(R (R Z2563 u58 58) u178 178),Z3273⟩⟩,⟨⟨⟨Z285,(R Z3904 u90 90),Z285,Z285⟩,(R u71 Z1169 71),(R (R Z2140 u58 58) u170 170),Z2781⟩,⟨⟨Z514,(R Z3980 u22 22),Z514,Z514⟩,(R u28 Z1402 28),(R u37 Z2278 37),(R u57 Z2919 57)⟩,⟨⟨(R u71 Z742 71),Z4049,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1641,Z2418,(R u121 Z3149 121)⟩,⟨⟨Z926,Z4128,Z926,Z926⟩,(R u101 Z1899 101),(R Z2615 u179 179),Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3384,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1006,Z4151,Z1006,Z1006⟩,(R u37 (R u7 Z1962 7) 37),Z2653⟩,⟨⟨(R u71 Z361 71),Z3931,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1224,Z2169,Z2811⟩,⟨⟨Z583,(R Z4001 u22 22),Z583,Z583⟩,(R u94 Z1528 94),Z2339,(R u121 Z2940 121)⟩,⟨⟨Z796,Z4071,Z796,Z796⟩,Z1750,Z2474,Z3231⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1062,Z2051,Z2683⟩,⟨⟨(R u65 Z418 65),Z3950,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u121 Z1279 121),Z2224,Z2855⟩,⟨⟨Z637,(R Z4019 u90 90),Z637,Z637⟩,Z1560,Z2366,(R u57 Z3011 57)⟩,⟨⟨(R u1 Z830 1),Z4093,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1813,(R u57 Z2499 57),Z3261⟩⟩,⟨⟨⟨Z179,Z3823,Z179,Z179⟩,Z1129,(R u57 Z2080 57),(R u101 Z2736 101)⟩,⟨⟨Z462,Z3967,Z462,Z462⟩,(R Z1389 u92 92),Z2251,Z2892⟩,⟨⟨(R u94 Z698 94),Z4036,(R u94 Z698 94),(R u94 Z698 94)⟩,Z1594,Z2388,(R u57 Z3112 57)⟩,⟨⟨Z894,Z4113,Z894,Z894⟩,Z1867,Z2574,(R u60 Z3277 60)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3909,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1177,Z2145,Z2788⟩,⟨⟨Z525,Z3984,Z525,Z525⟩,(R u28 Z1406 28),(R u101 Z2304 101),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z749 71),Z4054,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u37 (R u1 Z1672 1) 37),Z2430,(R (R Z3179 u58 58) u190 190)⟩,⟨⟨Z947,Z4132,Z947,Z947⟩,(R u37 Z1907 37),Z2626,Z3310⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3413,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1017 u92 92),Z4156,(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R u101 (R u71 Z1988 71) 101),Z2659⟩,⟨⟨(R u71 Z365 71),Z3938,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1228,(R Z2194 u171 171),Z2824⟩,⟨⟨Z594,(R Z4006 u22 22),Z594,Z594⟩,(R u94 Z1535 94),Z2343,(R u121 Z2944 121)⟩,⟨⟨Z801,Z4075,Z801,Z801⟩,Z1755,Z2479,(R Z3235 u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3661,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1073 u69 69),Z2055,Z2692⟩,⟨⟨(R u65 Z427 65),Z3954,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2228,Z2859⟩,⟨⟨(R Z647 u69 69),(R Z4023 u90 90),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1568,Z2370,(R u121 Z3036 121)⟩,⟨⟨(R u65 Z847 65),Z4100,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1819,(R u121 Z2523 121),(R u60 Z3265 60)⟩⟩,⟨⟨⟨Z183,Z3895,Z183,Z183⟩,(R u7 Z1139 7),(R u121 Z2102 121),Z2753⟩,⟨⟨Z477,Z3971,Z477,Z477⟩,Z1393,Z2258,Z2901⟩,⟨⟨(R u7 Z714 7),Z4040,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1600,Z2401,(R u57 Z3124 57)⟩,⟨⟨Z906,Z4117,Z906,Z906⟩,(R u37 (R Z1888 u5 5) 37),Z2587,(R u60 Z3282 60)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3914,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1203 u22 22),Z2154,Z2793⟩,⟨⟨Z535,Z3988,Z535,Z535⟩,(R u60 (R u28 Z1410 28) 60),(R u101 Z2313 101),(R u57 Z2928 57)⟩,⟨⟨Z762,Z4058,Z762,Z762⟩,(R u101 (R u65 Z1698 65) 101),(R Z2456 u176 176),(R (R (R Z3184 u30 30) u58 58) u190 190)⟩,⟨⟨Z954,Z4136,Z954,Z954⟩,(R u37 Z1913 37),Z2641,(R Z3315 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3322,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z969,Z4142,Z969,Z969⟩,(R u101 Z1936 101),Z2646⟩,⟨⟨(R u71 Z328 71),Z3922,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1215,Z2160,Z2798⟩,⟨⟨Z546,Z3993,Z546,Z546⟩,(R (R Z1468 u30 30) u157 157),Z2325,(R u121 Z2933 121)⟩,⟨⟨Z778,Z4064,Z778,Z778⟩,Z1724,Z2463,(R u94 Z3197 94)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3495,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1022 u92 92),Z4163,(R Z1022 u92 92),(R Z1022 u92 92)⟩,Z2022,(R u60 Z2665 60)⟩,⟨⟨(R u71 Z370 71),Z3943,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1242 57),Z2217,Z2837⟩,⟨⟨Z599,(R Z4011 u22 22),Z599,Z599⟩,(R u94 Z1546 94),Z2349,(R (R Z2998 u90 90) u124 124)⟩,⟨⟨Z806,Z4083,Z806,Z806⟩,Z1760,Z2485,Z3252⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3670,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1109,Z2060,(R u37 Z2706 37)⟩,⟨⟨Z452,Z3960,Z452,Z452⟩,Z1379,(R u60 Z2235 60),(R Z2883 u184 184)⟩,⟨⟨Z659,(R Z4028 u90 90),Z659,Z659⟩,Z1585,Z2378,(R u121 Z3041 121)⟩,⟨⟨Z864,Z4105,Z864,Z864⟩,Z1845,Z2551,(R u60 Z3270 60)⟩⟩,⟨⟨⟨Z189,Z3900,Z189,Z189⟩,(R u71 Z1163 71),Z2126,Z2770⟩,⟨⟨(R Z491 u90 90),Z3976,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u28 Z1399 28),(R Z2270 u124 124),Z2909⟩,⟨⟨(R u71 Z736 71),Z4045,(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R Z1630 u30 30) u160 160),Z2412,(R u121 Z3142 121)⟩,⟨⟨(R Z916 u90 90),Z4123,(R Z916 u90 90),(R Z916 u90 90)⟩,(R u101 Z1895 101),Z2592,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1000,Z4147,Z1000,Z1000⟩,(R u101 Z1940 101),Z2650⟩,⟨⟨(R u7 Z340 7),Z3927,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1221,Z2166,Z2806⟩,⟨⟨Z577,Z3998,Z577,Z577⟩,(R (R Z1472 u30 30) u157 157),Z2333,(R u121 Z2937 121)⟩,⟨⟨Z791,Z4068,Z791,Z791⟩,Z1735,Z2470,Z3205⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3519,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1053,Z2048,Z2677⟩,⟨⟨(R u1 Z395 1),Z3947,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u121 Z1274 121),Z2221,Z2845⟩,⟨⟨Z626,(R Z4016 u22 22),Z626,Z626⟩,(R u94 (R Z1552 u90 90) 94),Z2359,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u1 Z819 1),Z4090,(R u1 Z819 1),(R u1 Z819 1)⟩,Z1773,(R u57 Z2490 57),Z3258⟩⟩,⟨⟨⟨Z160,Z3756,Z160,Z160⟩,Z1121,(R u57 Z2070 57),(R u101 Z2729 101)⟩,⟨⟨Z459,Z3964,Z459,Z459⟩,Z1386,(R u60 Z2242 60),Z2888⟩,⟨⟨(R u94 Z694 94),(R Z4033 u90 90),(R u94 Z694 94),(R u94 Z694 94)⟩,Z1590,Z2382,(R u57 Z3106 57)⟩,⟨⟨(R Z885 u22 22),Z4109,(R Z885 u22 22),(R Z885 u22 22)⟩,Z1861,(R (R Z2565 u58 58) u178 178),Z3274⟩⟩,⟨⟨⟨Z287,Z3905,Z287,Z287⟩,(R u71 Z1172 71),(R (R Z2141 u58 58) u170 170),Z2783⟩,⟨⟨Z520,(R Z3981 u90 90),Z520,Z520⟩,(R u60 (R u28 Z1403 28) 60),(R u37 Z2285 37),(R u57 Z2920 57)⟩,⟨⟨(R u71 Z745 71),Z4050,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u94 Z1647 94),Z2420,(R u121 Z3150 121)⟩,⟨⟨Z938,Z4129,Z938,Z938⟩,(R u101 Z1901 101),(R Z2616 u179 179),Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3386,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1008,Z4152,Z1008,Z1008⟩,(R u37 (R u7 Z1971 7) 37),(R u60 Z2655 60)⟩,⟨⟨(R u71 Z362 71),Z3932,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1225,Z2170,Z2813⟩,⟨⟨Z585,(R Z4002 u22 22),Z585,Z585⟩,(R u94 Z1529 94),Z2340,(R u121 Z2941 121)⟩,⟨⟨Z797,Z4072,Z797,Z797⟩,Z1752,Z2475,(R Z3232 u191 191)⟩⟩,⟨⟨⟨Z87,Z3632,Z87,Z87⟩,Z1067,Z2052,Z2685⟩,⟨⟨(R u65 Z421 65),Z3951,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u121 Z1280 121),Z2225,Z2856⟩,⟨⟨Z638,(R Z4020 u90 90),Z638,Z638⟩,Z1562,Z2367,(R u57 Z3012 57)⟩,⟨⟨(R u65 Z840 65),Z4094,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1814,(R u57 Z2503 57),Z3262⟩⟩,⟨⟨⟨Z180,Z3824,Z180,Z180⟩,(R u7 Z1132 7),(R u121 Z2093 121),(R u101 Z2740 101)⟩,⟨⟨Z467,Z3968,Z467,Z467⟩,(R Z1390 u92 92),Z2253,Z2895⟩,⟨⟨Z700,Z4037,Z700,Z700⟩,Z1595,Z2389,(R u57 Z3116 57)⟩,⟨⟨Z897,Z4114,Z897,Z897⟩,Z1868,Z2577,Z3278⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3910,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1182,Z2148,Z2790⟩,⟨⟨Z526,Z3985,Z526,Z526⟩,(R u60 (R u28 Z1407 28) 60),(R u101 Z2307 101),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z751 71),Z4055,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u37 (R u1 Z1677 1) 37),Z2432,(R (R (R Z3180 u30 30) u58 58) u190 190)⟩,⟨⟨Z948,Z4133,Z948,Z948⟩,(R u37 Z1908 37),Z2627,(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3415,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1018 u92 92),Z4157,(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R u101 (R u71 Z1997 71) 101),(R u60 Z2661 60)⟩,⟨⟨(R u71 Z366 71),Z3939,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1229,(R Z2195 u171 171),Z2830⟩,⟨⟨(R Z595 u92 92),(R Z4007 u22 22),(R Z595 u92 92),(R Z595 u92 92)⟩,(R u94 Z1536 94),Z2344,(R u121 Z2945 121)⟩,⟨⟨Z802,Z4077,Z802,Z802⟩,Z1756,Z2481,(R Z3236 u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3663,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1074 u69 69),Z2056,(R Z2694 u124 124)⟩,⟨⟨(R u65 Z430 65),Z3955,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1341,(R u60 Z2229 60),Z2862⟩,⟨⟨(R Z649 u69 69),(R Z4024 u90 90),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1569,Z2371,(R u121 Z3037 121)⟩,⟨⟨(R u65 Z849 65),Z4101,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1839 u164 164),(R u121 Z2525 121),Z3266⟩⟩,⟨⟨⟨Z184,Z3896,Z184,Z184⟩,(R u7 Z1145 7),(R u121 Z2106 121),Z2755⟩,⟨⟨Z479,Z3972,Z479,Z479⟩,(R u28 Z1395 28),Z2260,Z2902⟩,⟨⟨(R u7 Z716 7),Z4041,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1603,Z2404,(R u121 Z3132 121)⟩,⟨⟨Z909,Z4118,Z909,Z909⟩,(R u101 Z1889 101),Z2588,(R u60 Z3283 60)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3916,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1209,Z2155,Z2794⟩,⟨⟨Z538,Z3989,Z538,Z538⟩,(R u60 (R u28 Z1412 28) 60),(R u101 Z2316 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z768,Z4059,Z768,Z768⟩,(R u101 (R u65 Z1703 65) 101),(R Z2458 u176 176),(R u94 Z3188 94)⟩,⟨⟨Z958,Z4138,Z958,Z958⟩,(R u101 Z1932 101),Z2642,(R Z3316 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3323,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,Z4143,Z970,Z970⟩,(R u101 Z1937 101),Z2647⟩,⟨⟨(R u71 Z330 71),Z3924,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1217,Z2161,Z2799⟩,⟨⟨Z573,Z3994,Z573,Z573⟩,(R (R Z1469 u30 30) u157 157),Z2329,(R u121 Z2934 121)⟩,⟨⟨Z785,Z4065,Z785,Z785⟩,Z1726,Z2464,(R u94 Z3199 94)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,Z4164,Z1023,Z1023⟩,Z2028,(R u60 Z2667 60)⟩,⟨⟨Z386,Z3944,Z386,Z386⟩,(R u57 Z1244 57),Z2218,Z2839⟩,⟨⟨Z602,(R Z4012 u22 22),Z602,Z602⟩,(R u94 (R Z1547 u90 90) 94),Z2353,Z2999⟩,⟨⟨Z808,Z4086,Z808,Z808⟩,Z1761,Z2486,Z3253⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3746,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u94 Z1113 94),Z2061,(R u37 Z2710 37)⟩,⟨⟨Z453,(R Z3961 u22 22),Z453,Z453⟩,Z1381,(R u60 Z2237 60),(R Z2884 u184 184)⟩,⟨⟨(R u94 Z684 94),(R Z4029 u90 90),(R u94 Z684 94),(R u94 Z684 94)⟩,Z1586,Z2379,(R u60 (R u28 Z3071 28) 60)⟩,⟨⟨Z873,Z4106,Z873,Z873⟩,Z1856,Z2560,(R u60 Z3271 60)⟩⟩,⟨⟨⟨Z190,(R Z3902 u22 22),Z190,Z190⟩,(R u71 Z1165 71),Z2135,(R Z2776 u22 22)⟩,⟨⟨Z493,Z3978,Z493,Z493⟩,(R u28 Z1400 28),(R Z2273 u124 124),Z2910⟩,⟨⟨(R u71 Z739 71),Z4046,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u94 Z1634 94),Z2414,(R u121 Z3143 121)⟩,⟨⟨Z917,Z4124,Z917,Z917⟩,(R u101 Z1896 101),Z2593,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3353,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1002,Z4148,Z1002,Z1002⟩,(R u101 Z1941 101),Z2651⟩,⟨⟨(R u7 Z341 7),Z3928,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1222,Z2167,Z2807⟩,⟨⟨Z579,(R (R Z3999 u22 22) u90 90),Z579,Z579⟩,(R u94 Z1475 94),Z2335,(R u121 Z2938 121)⟩,⟨⟨Z794,Z4069,Z794,Z794⟩,Z1737,Z2472,Z3211⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3525,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1054,Z2049,Z2679⟩,⟨⟨(R u1 Z401 1),Z3948,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u121 Z1276 121),Z2222,Z2850⟩,⟨⟨Z628,(R Z4017 u90 90),Z628,Z628⟩,Z1553,Z2361,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u1 Z821 1),Z4091,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1791,(R u57 Z2493 57),Z3259⟩⟩,⟨⟨⟨Z162,Z3757,Z162,Z162⟩,(R u94 Z1122 94),(R u57 Z2074 57),(R u101 Z2732 101)⟩,⟨⟨Z460,Z3965,Z460,Z460⟩,Z1387,(R u60 Z2243 60),Z2889⟩,⟨⟨(R u94 Z695 94),Z4034,(R u94 Z695 94),(R u94 Z695 94)⟩,Z1591,Z2383,(R u57 Z3110 57)⟩,⟨⟨(R Z887 u22 22),Z4110,(R Z887 u22 22),(R Z887 u22 22)⟩,Z1865,(R (R Z2567 u58 58) u178 178),(R u60 Z3275 60)⟩⟩,⟨⟨⟨Z289,Z3906,Z289,Z289⟩,(R u71 Z1174 71),(R (R Z2142 u58 58) u170 170),Z2784⟩,⟨⟨Z522,Z3982,Z522,Z522⟩,(R u60 (R u28 Z1404 28) 60),(R u37 Z2290 37),(R u57 Z2921 57)⟩,⟨⟨(R u71 Z746 71),Z4052,(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1657 u92 92),Z2424,Z3158⟩,⟨⟨Z944,Z4130,Z944,Z944⟩,(R u101 (R Z1904 u69 69) 101),(R Z2618 u179 179),Z3305⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3388,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1009,Z4153,Z1009,Z1009⟩,(R u37 (R u7 Z1973 7) 37),(R u60 Z2656 60)⟩,⟨⟨(R u71 Z363 71),Z3936,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1226,(R Z2191 u171 171),Z2815⟩,⟨⟨Z587,(R Z4004 u22 22),Z587,Z587⟩,(R u94 Z1530 94),Z2341,(R u121 Z2942 121)⟩,⟨⟨Z799,Z4073,Z799,Z799⟩,Z1753,Z2476,(R Z3233 u191 191)⟩⟩,⟨⟨⟨Z88,Z3635,Z88,Z88⟩,(R Z1070 u69 69),Z2053,Z2686⟩,⟨⟨(R u65 Z422 65),Z3952,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1282 u90 90),(R u60 Z2226 60),Z2857⟩,⟨⟨Z644,(R Z4021 u90 90),Z644,Z644⟩,Z1563,Z2368,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z843 65),Z4096,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1817,(R u121 Z2516 121),Z3263⟩⟩,⟨⟨⟨Z181,Z3854,Z181,Z181⟩,(R u7 Z1135 7),(R u121 Z2096 121),(R u101 Z2742 101)⟩,⟨⟨Z470,Z3969,Z470,Z470⟩,(R Z1391 u92 92),Z2254,Z2896⟩,⟨⟨Z705,Z4038,Z705,Z705⟩,Z1597,Z2392,(R u57 Z3117 57)⟩,⟨⟨Z902,Z4115,Z902,Z902⟩,Z1869,Z2578,Z3280⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3912,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1189,Z2150,Z2791⟩,⟨⟨Z529,Z3986,Z529,Z529⟩,(R u28 Z1408 28),(R u101 Z2310 101),(R u57 Z2926 57)⟩,⟨⟨Z754,Z4056,Z754,Z754⟩,(R u37 (R u1 Z1678 1) 37),Z2434,(R (R (R Z3181 u30 30) u58 58) u190 190)⟩,⟨⟨Z950,Z4134,Z950,Z950⟩,(R u37 Z1910 37),Z2630,(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3424,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1019,Z4158,Z1019,Z1019⟩,(R u101 (R u71 Z1999 71) 101),(R u60 Z2662 60)⟩,⟨⟨(R u71 Z367 71),Z3940,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1231,Z2198,Z2833⟩,⟨⟨(R Z596 u92 92),(R Z4008 u22 22),(R Z596 u92 92),(R Z596 u92 92)⟩,(R u94 Z1540 94),Z2345,(R u121 Z2977 121)⟩,⟨⟨Z803,Z4078,Z803,Z803⟩,Z1757,Z2482,Z3246⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3665,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1075 u69 69),Z2057,(R Z2697 u124 124)⟩,⟨⟨Z436,Z3956,Z436,Z436⟩,Z1358,(R u60 Z2231 60),Z2869⟩,⟨⟨(R Z650 u69 69),(R Z4025 u90 90),(R Z650 u69 69),(R Z650 u69 69)⟩,Z1580,Z2372,(R u121 Z3038 121)⟩,⟨⟨(R u65 Z851 65),Z4102,(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z1842 u164 164),(R u121 Z2529 121),Z3267⟩⟩,⟨⟨⟨Z185,Z3897,Z185,Z185⟩,(R u7 Z1148 7),(R u121 Z2109 121),Z2758⟩,⟨⟨Z481,Z3973,Z481,Z481⟩,(R u28 Z1396 28),Z2262,Z2906⟩,⟨⟨(R u7 Z723 7),Z4042,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1606,Z2406,(R u121 Z3136 121)⟩,⟨⟨(R Z911 u90 90),Z4119,(R Z911 u90 90),(R Z911 u90 90)⟩,(R u101 Z1890 101),Z2589,Z3284⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3919,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1210,Z2156,Z2795⟩,⟨⟨Z540,Z3990,Z540,Z540⟩,(R u60 (R u28 Z1413 28) 60),(R u101 Z2317 101),(R u121 Z2930 121)⟩,⟨⟨Z771,Z4060,Z771,Z771⟩,(R u101 (R u65 Z1704 65) 101),(R Z2460 u176 176),Z3192⟩,⟨⟨Z961,Z4139,Z961,Z961⟩,(R u101 Z1933 101),Z2643,Z3318⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477551 ok2477551)
