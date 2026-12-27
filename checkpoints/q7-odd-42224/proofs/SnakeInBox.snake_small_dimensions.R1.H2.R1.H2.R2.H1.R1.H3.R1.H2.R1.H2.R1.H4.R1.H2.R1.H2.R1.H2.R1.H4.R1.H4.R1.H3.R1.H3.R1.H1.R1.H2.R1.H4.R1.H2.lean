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
private def s2480403 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 92369446043676) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044931881915957384) (lf 1744981) (lf 110621361578709332567638062)) (node (node (lf 1695889) (lf 139650191573046) (lf 1695889) (lf 1695889)) (lf 1499191) (lf 16846151899) (lf 16443547861)) (node (node (lf 119307817394327) (lf 16107044943) (lf 119307817394327) (lf 119307817394327)) (lf 12953575601) (lf 141302345474265) (lf 9445881521099734106334)) (node (lf 123708011454609) (lf 647245) (lf 7047274569) (lf 3195211))) (node (node (node (lf 10000343173) (lf 138548935098396) (lf 10000343173) (lf 10000343173)) (lf 7449485359) (lf 9003002018649834291348) (lf 4722875450107926216784)) (node (node (lf 14027071633) (lf 13087801408) (lf 14027071633) (lf 14027071633)) (lf 532505) (lf 68725718556701) (lf 16577781975)) (node (node (lf 981886983952629915) (lf 131955757547606) (lf 981886983952629915) (lf 981886983952629915)) (lf 55530505183301) (lf 7181492323) (lf 70927023611969)) (node (lf 1351717) (lf 7315529805) (lf 132506789388457) (lf 10469212167))) (node (node (node (lf 1630343) (lf 131952670539816) (lf 1630343) (lf 1630343)) (lf 62126769446953) (lf 5973401685) (lf 8892402629997261095088)) (node (node (lf 117108257235091) (lf 14228676692) (lf 117108257235091) (lf 117108257235091)) (lf 1581213) (lf 9298154428528259072156) (lf 17114816747)) (node (node (lf 6375596055) (lf 139654083887216) (lf 6375596055) (lf 6375596055)) (lf 7822338331541218279556) (lf 130307766132963) (lf 141304358772929)) (node (lf 15369281669) (lf 1695943) (lf 15772442795) (lf 14228185172))) (node (node (node (lf 7379454313395251101828) (lf 16107536496) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8855234388183685070992) (lf 123709622509769) (lf 2007251)) (node (node (lf 118207768879251) (lf 117661166649416) (lf 118207768879251) (lf 118207768879251)) (lf 69823216705567) (lf 140202699612375) (lf 2089087)) (node (lf 53328528777233) (lf 119310502125765) (lf 4353900032388126785574) (lf 3244303)) (node (lf 127005875298467) (lf 132505178546321) (lf 139104396091621) (lf 11543969816)))) (node (node (node (node (lf 1597573) (lf 105563585773596) (lf 1597573) (lf 1597573)) (lf 102815948431523) (lf 396363501956268052) (lf 132507192090799)) (node (node (lf 1695903) (lf 109963645616186) (lf 1695903) (lf 1695903)) (lf 135802505322663) (lf 53332555817045) (lf 1040503)) (node (node (lf 720660063086346376) (lf 17046683727) (lf 720660063086346376) (lf 720660063086346376)) (lf 17248559281) (lf 123709622460577) (lf 9445881518900173848766)) (node (lf 1335331) (lf 1695949) (lf 7047258185) (lf 3342667))) (node (node (node (lf 11074117765) (lf 102265856147496) (lf 11074117765) (lf 11074117765)) (lf 7449600047) (lf 4353827965996922093590) (lf 132507192107241)) (node (node (lf 1543675923) (lf 116561118134336) (lf 1543675923) (lf 1543675923)) (lf 549473243359494186) (lf 123709890978005) (lf 8523849851)) (node (node (lf 51129237069845) (lf 126458870415456) (lf 51129237069845) (lf 51129237069845)) (lf 55531042021381) (lf 15369789603) (lf 70926889525345)) (node (lf 125905424130211) (lf 14027432133) (lf 1080992019110461608) (lf 1409031))) (node (node (node (lf 84122371432581) (lf 12483657786) (lf 84122371432581) (lf 84122371432581)) (lf 132503030849705) (lf 5973401673) (lf 1007735)) (node (node (lf 117108525703317) (lf 15301640259) (lf 117108525703317) (lf 117108525703317)) (lf 16980123805) (lf 69825498701911) (lf 9372081034554964132026)) (node (lf 14966595743) (lf 56630687899719) (lf 128108474179749) (lf 141303419248833)) (node (lf 56627600613411) (lf 53331750395977) (lf 62129722712165) (lf 15301640199))) (node (node (node (lf 95118293082253) (lf 105565330604086) (lf 95118293082253) (lf 95118293082253)) (lf 3959840787) (lf 123709622493337) (lf 2023635)) (node (node (lf 100615985488019) (lf 131954818023496) (lf 100615985488019) (lf 100615985488019)) (lf 106115691372703) (lf 9371954918370892693662) (lf 4722938507100450308158)) (node (lf 88521357631641) (lf 128106595147913) (lf 9076870068535266394310) (lf 3195157)) (node (lf 8486322024707295297670) (lf 5839167571) (lf 132507057627309) (lf 13087473688)))) (node (node (node (node (lf 1597587) (lf 10469629980) (lf 1597587) (lf 1597587)) (lf 1053944579064422562) (lf 121510599237829) (lf 140203773485287)) (node (node (lf 5435957257) (lf 117660227125306) (lf 5435957257) (lf 5435957257)) (lf 1107989974220161174) (lf 51133398294557) (lf 8523800679)) (node (node (lf 972865490711134344) (lf 125358553464916) (lf 972865490711134344) (lf 972865490711134344)) (lf 680003) (lf 9445746397716005191840) (lf 70927023841393)) (node (lf 11208532131) (lf 1794255) (lf 7047028777) (lf 3309933))) (node (node (node (lf 13221798021) (lf 109962437656616) (lf 13221798021) (lf 13221798021)) (lf 16040468655) (lf 8191327264458147414166) (lf 132507192074417)) (node (node (lf 1220629) (lf 126456722931776) (lf 1220629) (lf 1220629)) (lf 16845889723) (lf 123709890928845) (lf 8523833451)) (node (node (lf 14832345243) (lf 126459138850916) (lf 14832345243) (lf 14832345243)) (lf 125907840344261) (lf 8634112179769926238370) (lf 8657969217)) (node (lf 11611218085) (lf 13758931085) (lf 7449976939) (lf 12483354682))) (node (node (node (lf 110511187370117) (lf 13423181896) (lf 110511187370117) (lf 110511187370117)) (lf 132503030833321) (lf 5973385289) (lf 1007699)) (node (node (lf 14295474325) (lf 16107724912) (lf 14295474325) (lf 14295474325)) (lf 1135012671697289372) (lf 69825364418591) (lf 70377133785180)) (node (lf 12819095703) (lf 7896134315035445444742) (lf 8707908163813707907236) (lf 1157563658807279808)) (node (lf 56628540203047) (lf 62128917192721) (lf 68727060930637) (lf 16107044871))) (node (node (node (lf 918828892453707908) (lf 13893025846) (lf 918828892453707908) (lf 918828892453707908)) (lf 1466515) (lf 1008925627905540248) (lf 2056371)) (node (node (lf 7895918115861830975622) (lf 14228774996) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015911309487) (lf 4722803383716721393696) (lf 141304358985919)) (node (lf 123708011454623) (lf 128107668971721) (lf 9076870068535266164902) (lf 3326247)) (node (lf 128104447402149) (lf 5839151123) (lf 9298240007368015970476) (lf 116558433779736)))) (node (node (node (node (lf 2483200005) (lf 123155772080156) (lf 2483200005) (lf 2483200005)) (lf 15906250925) (lf 8117540287063797563540) (lf 9372026984762365821102)) (node (node (lf 10805715081) (lf 131953878499386) (lf 10805715081) (lf 10805715081)) (lf 532535) (lf 68725987057741) (lf 7986667575)) (node (node (lf 87421711769747) (lf 139652204838996) (lf 87421711769747) (lf 87421711769747)) (lf 1728707) (lf 1859683) (lf 8658083937)) (node (lf 11476983971) (lf 1925339) (lf 132506789404873) (lf 3252619))) (node (node (node (lf 581639) (lf 117659019165736) (lf 581639) (lf 581639)) (lf 16040452263) (lf 9076798001593970114710) (lf 132507057856689)) (node (node (lf 46731190509573) (lf 13423370312) (lf 46731190509573) (lf 46731190509573)) (lf 1532061) (lf 123709890863261) (lf 17114833147)) (node (node (lf 14832345237) (lf 131956831289446) (lf 14832345237) (lf 14832345237)) (lf 125907571875973) (lf 486445941139456068) (lf 141304359002337)) (node (lf 15369314469) (lf 647239) (lf 16040960235) (lf 13422878792))) (node (node (node (lf 110512261177481) (lf 14362706006) (lf 110512261177481) (lf 110512261177481)) (lf 132504104607913) (lf 5973286937) (lf 549504032302579762)) (node (node (lf 47832447000599) (lf 17047249022) (lf 47832447000599) (lf 47832447000599)) (lf 69823350956079) (lf 123710025195679) (lf 17249050861)) (node (lf 1318945) (lf 3837319128084159971396) (lf 1892455) (lf 3285391)) (node (lf 100617059377319) (lf 132506252353741) (lf 132507057873069) (lf 17046683655))) (node (node (node (lf 9961593105864873607174) (lf 125356540198966) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12550824099) (lf 14832853203) (lf 9224480056518695862450)) (node (node (lf 88520954929301) (lf 15301640271) (lf 88520954929301) (lf 88520954929301)) (lf 140200551833759) (lf 123710025212113) (lf 140204578824383)) (node (lf 123708011454621) (lf 8560226109437932765320) (lf 7047274597) (lf 3227973)) (node (lf 128104447385737) (lf 14698602707) (lf 62129856897071) (lf 126454038577176))))) (node (node (node (node (node (lf 1106053) (lf 11544002588) (lf 1106053) (lf 1106053)) (lf 1044931881915941000) (lf 46734814781461) (lf 110621361574202983892762670)) (node (node (lf 1302663) (lf 105565599039546) (lf 1302663) (lf 1302663)) (lf 34638307581975) (lf 14967070875) (lf 2007269)) (node (node (lf 119307280507017) (lf 16107823216) (lf 119307280507017) (lf 119307280507017)) (lf 12953575585) (lf 123709890961569) (lf 9445881521099734106302)) (node (lf 7084274890716363292816) (lf 745551) (lf 7047274537) (lf 3244363))) (node (node (node (lf 11074084997) (lf 139648446742556) (lf 11074084997) (lf 11074084997)) (lf 7449468971) (lf 1761367) (lf 4722875450107926216752)) (node (node (lf 14027202705) (lf 109964048269376) (lf 14027202705) (lf 14027202705)) (lf 335897) (lf 68725718491165) (lf 16577781943)) (node (node (lf 981886983952621714) (lf 138552827412566) (lf 981886983952621714) (lf 981886983952621714)) (lf 55531042054213) (lf 6913024035) (lf 8658067569)) (node (lf 55528088969221) (lf 6241755205) (lf 128108474212521) (lf 10470088732))) (node (node (node (lf 1122313) (lf 138549740404776) (lf 1122313) (lf 1122313)) (lf 97318524526761) (lf 48934106603545) (lf 9445818464107209818288)) (node (node (lf 14295408787) (lf 14362001475) (lf 14295408787) (lf 14295408787)) (lf 2072769) (lf 1826911) (lf 17114816731)) (node (node (lf 10805829787) (lf 139654889193596) (lf 10805829787) (lf 10805829787)) (lf 8412634141899923931268) (lf 125909316706469) (lf 141304224686305)) (node (lf 8412490009117514285188) (lf 1827023) (lf 16846250155) (lf 14362001415))) (node (node (node (lf 7379454317793767399558) (lf 16912842876) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 8855301943827497320592) (lf 123709622509721) (lf 2007219)) (node (node (lf 100615985504407) (lf 123158724870216) (lf 100615985504407) (lf 100615985504407)) (lf 106115691405495) (lf 140202699579551) (lf 69827243663455)) (node (lf 53330676293661) (lf 110514274869385) (lf 4353927054535982366758) (lf 3260687)) (node (lf 127005875364007) (lf 132506252353681) (lf 132507057823949) (lf 100065759117336)))) (node (node (node (node (lf 1204359) (lf 10469531676) (lf 1204359) (lf 1204359)) (lf 102816082649251) (lf 414379549934518292) (lf 140203907735783)) (node (node (lf 927837191354318982) (lf 12482895930) (lf 927837191354318982) (lf 927837191354318982)) (lf 135801968320663) (lf 68725987057755) (lf 974951)) (node (node (lf 7969714099905612644488) (lf 17047347326) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1153027620231053472) (lf 141302345375905) (lf 9408965512754617893054)) (node (lf 2617548835) (lf 1679555) (lf 7047258153) (lf 3277149))) (node (node (node (lf 13221601413) (lf 105564391079976) (lf 13221601413) (lf 13221601413)) (lf 11879702699) (lf 4353854988144777674774) (lf 141303419363565)) (node (node (lf 10134659219) (lf 117660629778496) (lf 10134659219) (lf 10134659219)) (lf 549473243359494170) (lf 139103322218715) (lf 8389615723)) (node (node (lf 414348759850500116) (lf 131956428636256) (lf 414348759850500116) (lf 414348759850500116)) (lf 97926090784102505085681668) (lf 15772475619) (lf 70926889525313)) (node (lf 11611185315) (lf 15906513101) (lf 1049465172316979368) (lf 1409159))) (node (node (node (lf 92918464454789) (lf 12886310976) (lf 92918464454789) (lf 92918464454789)) (lf 132504104607919) (lf 5973401625) (lf 974947)) (node (node (lf 10268876933) (lf 15302418532) (lf 10268876933) (lf 10268876933)) (lf 1417373) (lf 53332690001951) (lf 2072701)) (node (lf 10671579287) (lf 98530627489893313900199942) (lf 134706081079493) (lf 1157564759124345056)) (node (lf 56628003282983) (lf 62128917192781) (lf 68727060930667) (lf 15301927012))) (node (node (node (lf 112710479126669) (lf 13087719478) (lf 112710479126669) (lf 112710479126669)) (lf 1499315) (lf 119311307448473) (lf 2023603)) (node (node (lf 118209782145171) (lf 138551887888456) (lf 118209782145171) (lf 118209782145171)) (lf 140200686117047) (lf 9371950412022486253726) (lf 4722938507100450177086)) (node (lf 123705863954589) (lf 119311039013061) (lf 9076870068535266394278) (lf 3211543)) (node (lf 1384489) (lf 6107603027) (lf 139104127590605) (lf 109961363914776)))) (node (node (node (node (lf 1597603) (lf 13892812828) (lf 1597603) (lf 1597603)) (lf 11879686315) (lf 119311307415701) (lf 140203773485231)) (node (node (lf 5436219409) (lf 123157785346106) (lf 5436219409) (lf 5436219409)) (lf 1107986125593821334) (lf 68725718605853) (lf 8523800663)) (node (node (lf 972865490711117960) (lf 126458065109076) (lf 972865490711117960) (lf 972865490711117960)) (lf 811075) (lf 9445746397716005126304) (lf 70927023841377)) (node (lf 11476967587) (lf 1925327) (lf 132506789404901) (lf 3211631))) (node (node (node (lf 7231862348606289805445) (lf 11274936360) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11745452199) (lf 9076798002144061571222) (lf 141303419363505)) (node (node (lf 46731190509587) (lf 131954281152576) (lf 46731190509587) (lf 46731190509587)) (lf 9224227823600260169882) (lf 139103322218709) (lf 8523833435)) (node (node (lf 14832378013) (lf 131956697071716) (lf 14832378013) (lf 14832378013)) (lf 112713432342661) (lf 1876069) (lf 8657838145)) (node (lf 95119098552453) (lf 15906611405) (lf 7315742819) (lf 12885426183))) (node (node (node (lf 110512261111941) (lf 1409103) (lf 110512261111941) (lf 110512261111941)) (lf 132504104607917) (lf 5973385241) (lf 1007667)) (node (node (lf 14295408773) (lf 16912449603) (lf 14295408773) (lf 14295408773)) (lf 1564735) (lf 105785658228184424664121374) (lf 68727664902236)) (node (lf 14966579351) (lf 8486430125394151096454) (lf 9003056068993060733092) (lf 3187075)) (node (lf 88858040197222780681601030) (lf 123709085556937) (lf 68726792429645) (lf 16107233392))) (node (node (node (lf 647185) (lf 116560447045686) (lf 647185) (lf 647185)) (lf 12550856883) (lf 6376104027) (lf 1859795)) (node (node (lf 7896026205551422750854) (lf 14362001487) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105015911309471) (lf 4722803383716452892704) (lf 141304358887647)) (node (lf 88521223381137) (lf 128107668906121) (lf 9076870067985174806694) (lf 3195179)) (node (lf 97318121824393) (lf 14430150867) (lf 1957999) (lf 117657945423896)))) (node (node (node (node (lf 4630683653) (lf 125354795368476) (lf 4630683653) (lf 4630683653)) (lf 15906218149) (lf 9003002018649834406036) (lf 9372022478413690945710)) (node (node (lf 11879456905) (lf 138550948364346) (lf 11879456905) (lf 11879456905)) (lf 450601) (lf 68725987057693) (lf 17114783975)) (node (node (lf 102815008776339) (lf 123159664394326) (lf 102815008776339) (lf 102815008776339)) (lf 1859779) (lf 6913040483) (lf 8658083905)) (node (lf 15235080355) (lf 1053962173398220994) (lf 132506789404841) (lf 3219847))) (node (node (node (lf 1122439) (lf 123156577386536) (lf 1122439) (lf 1122439)) (lf 16040583343) (lf 1777753) (lf 141303419314385)) (node (node (lf 10182728842672787832836) (lf 1597519) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 2072763) (lf 139103053717709) (lf 16980599019)) (node (node (lf 14832345229) (lf 138553901154406) (lf 14832345229) (lf 14832345229)) (lf 125908377247941) (lf 486445941139456036) (lf 141304359002305)) (node (lf 125905424130181) (lf 778319) (lf 16846266603) (lf 1105999))) (node (node (node (lf 110512261243017) (lf 15033794656) (lf 110512261243017) (lf 110512261243017)) (lf 132503030800529) (lf 123709622509781) (lf 2023669)) (node (node (lf 84022336846697872777953286) (lf 13422420040) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 69823350956063) (lf 140202833862871) (lf 17249050845)) (node (lf 18144022470681) (lf 3837319124235667931144) (lf 61029808365639) (lf 3326211)) (node (lf 127005338443943) (lf 132505178579089) (lf 139104127639781) (lf 17046757502))) (node (node (node (lf 1187975) (lf 126456051843126) (lf 1187975) (lf 1187975)) (lf 12550824083) (lf 16846135515) (lf 16980549861)) (node (node (lf 84122774184073) (lf 15302516836) (lf 84122774184073) (lf 84122774184073)) (lf 9371810785588751483038) (lf 141302345490653) (lf 140204578693311)) (node (lf 106113677861009) (lf 8560262138234951729288) (lf 57731273498697) (lf 3227975)) (node (lf 792726454291169416) (lf 14430134419) (lf 69826572574767) (lf 131951596797976))))) (node (node (node (node (node (lf 1204357) (lf 100066027552796) (lf 1204357) (lf 1204357)) (lf 1342130966160039970) (lf 414379549934633028) (lf 132507192090855)) (node (node (lf 1433735) (lf 12482797626) (lf 1433735) (lf 1433735)) (lf 105015642841255) (lf 9224371956933029675162) (lf 2007253)) (node (node (lf 88520954912905) (lf 16912449615) (lf 88520954912905) (lf 88520954912905)) (lf 17248559295) (lf 123709890896033) (lf 9445881521099733975230)) (node (lf 8265006124671624773776) (lf 876623) (lf 7584161893) (lf 3260747))) (node (node (node (lf 13221568645) (lf 11544100904) (lf 13221568645) (lf 13221568645)) (lf 4228243495) (lf 4353854988144777773126) (lf 4722875450107657584688)) (node (node (lf 7674638256168252833928) (lf 12885549120) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1531963) (lf 105180088500219139439820828) (lf 16577650871)) (node (node (lf 1286173) (lf 139652339056726) (lf 1286173) (lf 1286173)) (lf 55530236715013) (lf 15504023779) (lf 8658067553)) (node (lf 95119098552483) (lf 7315497029) (lf 132506789159081) (lf 11274616839))) (node (node (node (lf 40134926016521) (lf 139649252048936) (lf 40134926016521) (lf 40134926016521)) (lf 132503030849709) (lf 53332287348809) (lf 9445818464106941382832)) (node (node (lf 86321931657349) (lf 14362894422) (lf 86321931657349) (lf 86321931657349)) (lf 12953428125) (lf 53332690034775) (lf 17114816699)) (node (lf 10805829783) (lf 8412670172895966150788) (lf 134706081112293) (lf 141304224686273)) (node (lf 1368103) (lf 1958095) (lf 9224444023324234498218) (lf 14362402902))) (node (node (node (lf 86321394720901) (lf 17047060606) (lf 86321394720901) (lf 86321394720901)) (lf 1466419) (lf 119311441666201) (lf 2056439)) (node (node (lf 118208171548823) (lf 125357748158536) (lf 118208171548823) (lf 118208171548823)) (lf 140200686117051) (lf 8265145767599913156766) (lf 69826438225983)) (node (lf 53330676293657) (lf 114912455614601) (lf 4353927053985891008550) (lf 3293455)) (node (lf 6715398561535624495238) (lf 8855378520966094717072) (lf 132507057823917) (lf 102264782405656)))) (node (node (node (node (lf 1335431) (lf 13087506460) (lf 1335431) (lf 1335431)) (lf 837765199746654370) (lf 121510599237843) (lf 132507192058031)) (node (node (lf 1187857) (lf 13893058618) (lf 1187857) (lf 1187857)) (lf 855784546461073558) (lf 53332555816989) (lf 974935)) (node (node (lf 972865490711134356) (lf 117661971955796) (lf 972865490711134356) (lf 972865490711134356)) (lf 565315) (lf 9445746397716005191888) (lf 2105473)) (node (lf 2885984291) (lf 1794253) (lf 7584161865) (lf 3211615))) (node (node (node (lf 11074183301) (lf 11274838056) (lf 11074183301) (lf 11074183301)) (lf 11879702695) (lf 122610110881991) (lf 132507192107217)) (node (node (lf 10403111059) (lf 123158187999296) (lf 10403111059) (lf 10403111059)) (lf 549473243359428634) (lf 123709890977949) (lf 8389615707)) (node (node (lf 10805813403) (lf 138553498501216) (lf 10805813403) (lf 10805813403)) (lf 97926681079912863791333380) (lf 15504007331) (lf 70926889394241)) (node (lf 125905692565667) (lf 14832738501) (lf 1080992019110232232) (lf 12214919222))) (node (node (node (lf 110510650499205) (lf 1409091) (lf 110510650499205) (lf 110510650499205)) (lf 106114751766697) (lf 53332287332425) (lf 974931)) (node (node (lf 117108257235077) (lf 15435874371) (lf 117108257235077) (lf 117108257235077)) (lf 2072749) (lf 69825498701855) (lf 576529479968325724)) (node (lf 12819095707) (lf 98531217785703672605851654) (lf 9003074085041039229124) (lf 1157564759124345024)) (node (lf 56628540153895) (lf 62128917192777) (lf 68726792478821) (lf 15435874311))) (node (node (node (lf 112711552868493) (lf 109963377180726) (lf 112711552868493) (lf 112711552868493)) (lf 1532083) (lf 123709622395033) (lf 2056419)) (node (node (lf 118209782210711) (lf 139651399532616) (lf 118209782210711) (lf 118209782210711)) (lf 140200686117039) (lf 1843297) (lf 4722938507099913306174)) (node (lf 106113677910169) (lf 128107668906181) (lf 8781695141208057757862) (lf 3277079)) (node (lf 97318121824421) (lf 5704933395) (lf 130307497500845) (lf 10201194520)))) (node (node (node (node (lf 873787397950718084) (lf 116558702215196) (lf 873787397950718084) (lf 873787397950718084)) (lf 130303739125925) (lf 121510330671253) (lf 140203773452463)) (node (node (lf 10805715085) (lf 125356808634426) (lf 10805715085) (lf 10805715085)) (lf 1107989974220062870) (lf 68725987057749) (lf 7986798679)) (node (node (lf 32437673631771) (lf 131955623329876) (lf 32437673631771) (lf 32437673631771)) (lf 1614019) (lf 9445746397715736690848) (lf 70927023841345)) (node (lf 12013838499) (lf 1794243) (lf 128108608659657) (lf 3285391))) (node (node (node (lf 188423) (lf 13892911144) (lf 188423) (lf 188423)) (lf 12819226795) (lf 9076770979996205891734) (lf 141303419347177)) (node (node (lf 46731190542357) (lf 138551351017536) (lf 46731190542357) (lf 46731190542357)) (lf 1581243) (lf 123709890928797) (lf 8523833403)) (node (node (lf 10537312397) (lf 138553766936676) (lf 10537312397) (lf 10537312397)) (lf 125908377215173) (lf 59930162520133) (lf 70926084087873)) (node (lf 125905692598437) (lf 14832738445) (lf 7449960547) (lf 12886007872))) (node (node (node (lf 92919001391241) (lf 1695916) (lf 92919001391241) (lf 92919001391241)) (lf 132503030833297) (lf 6510288969) (lf 811091)) (node (node (lf 7822122132367603810436) (lf 16913031292) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 69823350956091) (lf 123710025195735) (lf 70377133670492)) (node (lf 14966841503) (lf 8486466157489704943750) (lf 9003074083391570215076) (lf 3227907)) (node (lf 100616656707747) (lf 132505178579145) (lf 13429734148749317144652) (lf 16912449543))) (node (node (node (lf 647199) (lf 117659958689846) (lf 647199) (lf 647199)) (lf 12282388643) (lf 4501428942933745877018) (lf 1859763)) (node (node (lf 1253401) (lf 14362992726) (lf 1253401) (lf 1253401)) (lf 140200551866551) (lf 4722803382616941264928) (lf 141304358887615)) (node (lf 123705863938201) (lf 8560262142083443769540) (lf 1908841) (lf 3350935)) (node (lf 128104984289447) (lf 14698586323) (lf 62129856929895) (lf 123155503644696)))) (node (node (node (node (lf 4630814725) (lf 126454307012636) (lf 4630814725) (lf 4630814725)) (lf 130303739076749) (lf 9002984002601856041108) (lf 1974385)) (node (node (lf 14026940553) (lf 139650460008506) (lf 14026940553) (lf 14026940553)) (lf 450585) (lf 68725718556749) (lf 17114783959)) (node (node (lf 120407194820755) (lf 125358687682646) (lf 120407194820755) (lf 120407194820755)) (lf 1613893) (lf 7181475939) (lf 70927023743073)) (node (lf 15235113123) (lf 5436448837) (lf 128108608430249) (lf 10200743943))) (node (node (node (lf 1237127) (lf 125355600674856) (lf 1237127) (lf 1237127)) (lf 8781505959783715651750) (lf 53332287348821) (lf 9445818464107210014928)) (node (node (lf 86321931657363) (lf 1695939) (lf 86321931657363) (lf 86321931657363)) (lf 12550774941) (lf 139103053717661) (lf 16980599003)) (node (node (lf 8117288054694580748428) (lf 139653412798566) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 125908377182341) (lf 468429893160960036) (lf 141304358904033)) (node (lf 11611185285) (lf 909391) (lf 16040943843) (lf 1695879))) (node (node (node (lf 6198790635083801870468) (lf 15302230116) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 132504104607889) (lf 119311441764553) (lf 2056437)) (node (node (lf 87421443301523) (lf 13893173320) (lf 87421443301523) (lf 87421443301523)) (lf 69823216705591) (lf 123710025162911) (lf 16980484317)) (node (lf 53330676293663) (lf 3837319128084159971336) (lf 4353927054535982596166) (lf 3350935)) (node (lf 127005875314855) (lf 132506252353737) (lf 130307900350637) (lf 85772107743256))) (node (node (node (lf 1302673) (lf 131953610063926) (lf 1302673) (lf 1302673)) (lf 1351829) (lf 14832853147) (lf 16980549845)) (node (node (lf 119307280507029) (lf 15435874383) (lf 119307280507029) (lf 119307280507029)) (lf 1581121) (lf 123710025212065) (lf 140204310388927)) (node (lf 123705863905425) (lf 8560262142083443769480) (lf 7584161895) (lf 3342663)) (node (lf 1044931881915957412) (lf 14698569875) (lf 69826438324327) (lf 138548666662936))))) (node (node (node (node (node (lf 1335429) (lf 102265050841116) (lf 1335429) (lf 1335429)) (lf 96218878664867) (lf 414379549934632980) (lf 140203907735787)) (node (node (lf 1433759) (lf 13087752250) (lf 1433759) (lf 1433759)) (lf 105015642742935) (lf 1810525) (lf 2023543)) (node (node (lf 119307280490633) (lf 16913129596) (lf 119307280490633) (lf 119307280490633)) (lf 141300197744817) (lf 141302345474209) (lf 9445881521099197104318)) (node (lf 8265006124671624741008) (lf 12175328519692063703106) (lf 62129454227529) (lf 3293515))) (node (node (node (lf 10000375941) (lf 100066832859176) (lf 10000375941) (lf 10000375941)) (lf 7449468967) (lf 4353854988144777773078) (lf 4722875449008145956912)) (node (node (lf 1204243) (lf 13893107776) (lf 1204243) (lf 1204243)) (lf 279255615845777434) (lf 105181121531399715726917660) (lf 2056315)) (node (node (lf 18143888236565) (lf 125359358771296) (lf 18143888236565) (lf 18143888236565)) (lf 55531042086981) (lf 15772459235) (lf 8658067521)) (node (lf 11342749859) (lf 7315628109) (lf 1080992019110461640) (lf 11275395112))) (node (node (node (lf 40134926082057) (lf 12215222326) (lf 40134926082057) (lf 40134926082057)) (lf 106114751783081) (lf 6510288983) (lf 9445818463007429755056)) (node (node (lf 10537345173) (lf 15033983072) (lf 10537345173) (lf 10537345173)) (lf 16980123821) (lf 69825498701915) (lf 16846250171)) (node (lf 12819112095) (lf 1630279) (lf 130307766132933) (lf 141304224555201)) (node (lf 30239321546787) (lf 1712209) (lf 1941613) (lf 15033491552))) (node (node (node (lf 95117487743109) (lf 102266795671606) (lf 95117487743109) (lf 95117487743109)) (lf 3959840803) (lf 123709622493385) (lf 2023651)) (node (node (lf 118209782161559) (lf 126457259802696) (lf 118209782161559) (lf 118209782161559)) (lf 106115691372719) (lf 9371954918371161129118) (lf 4722938507100450308190)) (node (lf 53330676293649) (lf 119310502125705) (lf 128108608413863) (lf 3326223)) (node (lf 8486285992611741450374) (lf 1728595) (lf 139104396091565) (lf 105563317338136)))) (node (node (node (node (lf 1335443) (lf 109961632350236) (lf 1335443) (lf 1335443)) (lf 1053944579064430763) (lf 119311307530437) (lf 140203907735727)) (node (node (lf 3288473609) (lf 116560715481146) (lf 3288473609) (lf 3288473609)) (lf 1107989974220161190) (lf 68725718605909) (lf 974903)) (node (node (lf 972861642219094152) (lf 123159530176596) (lf 972861642219094152) (lf 972861642219094152)) (lf 581699) (lf 8302034753247350751392) (lf 8658083965)) (node (lf 2886000675) (lf 1925325) (lf 7584161833) (lf 3318163))) (node (node (node (lf 13221666949) (lf 13087604776) (lf 13221666949) (lf 13221666949)) (lf 12819243183) (lf 9076798002144061571270) (lf 132507192107185)) (node (node (lf 7748434236364146507923) (lf 125357211287616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819325099) (lf 139103053766869) (lf 8389615675)) (node (node (lf 10537361549) (lf 139653010145376) (lf 10537361549) (lf 10537361549)) (lf 117111747322053) (lf 15772442787) (lf 8657969249)) (node (lf 15369281699) (lf 15906480325) (lf 1080992018976014504) (lf 12482723847))) (node (node (node (lf 92919001325701) (lf 1597612) (lf 92919001325701) (lf 92919001325701)) (lf 97318390276241) (lf 6510288981) (lf 1007715)) (node (node (lf 14295441557) (lf 15436636262) (lf 14295441557) (lf 14295441557)) (lf 2072733) (lf 69825364451415) (lf 70377133785196)) (node (lf 14966579355) (lf 127008023060679) (lf 9003074085041039229092) (lf 1157564759124213952)) (node (lf 56628540137507) (lf 53331750363153) (lf 68727060930661) (lf 15436144742))) (node (node (node (lf 918820095555379332) (lf 12214460470) (lf 918820095555379332) (lf 918820095555379332)) (lf 1466531) (lf 1008925627905638600) (lf 2056403)) (node (node (lf 6715326495144419672198) (lf 14227767375) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 140200686117023) (lf 4722803383716721393744) (lf 4722938504900890050622)) (node (lf 123705863954585) (lf 119310502109321) (lf 9076843046387410583718) (lf 3227943)) (node (lf 92919941079177) (lf 6107619411) (lf 139104127393965) (lf 13892780056)))) (node (node (node (node (lf 2483101701) (lf 117658213859356) (lf 2483101701) (lf 2483101701)) (lf 15906218155) (lf 9003002018649834406084) (lf 8855513644349823500462)) (node (node (lf 11879456909) (lf 126456320278586) (lf 11879456909) (lf 11879456909)) (lf 9076653868811560468630) (lf 53332555767837) (lf 7986798647)) (node (node (lf 50031738724379) (lf 138552693194836) (lf 50031738724379) (lf 50031738724379)) (lf 1630403) (lf 9445746396616225063072) (lf 8658083953)) (node (lf 15235063971) (lf 1925315) (lf 128108608659625) (lf 3309935))) (node (node (node (lf 319495) (lf 116559507521576) (lf 319495) (lf 319495)) (lf 12819226791) (lf 9076798002144061472918) (lf 132507057856721)) (node (node (lf 46730922074117) (lf 139650862661696) (lf 46730922074117) (lf 46730922074117)) (lf 1532077) (lf 139103322218701) (lf 8255135803)) (node (node (lf 121506572181645) (lf 139653278580836) (lf 121506572181645) (lf 121506572181645)) (lf 117111478853765) (lf 59930430971973) (lf 141304359002353)) (node (lf 11342749829) (lf 663631) (lf 4501501009324950700074) (lf 1597575))) (node (node (node (lf 110511187435657) (lf 14228488276) (lf 110511187435657) (lf 110511187435657)) (lf 106114751733905) (lf 6510288921) (lf 811059)) (node (node (lf 1237015) (lf 17046683715) (lf 1237015) (lf 1237015)) (lf 69823350956087) (lf 140202833862875) (lf 17249050869)) (node (lf 8191210140627843104918) (lf 1646665) (lf 9003074085041038983332) (lf 3252619)) (node (lf 127004935774371) (lf 114912724066449) (lf 132507057873125) (lf 16912539772))) (node (node (node (lf 647215) (lf 123157516910646) (lf 647215) (lf 647215)) (lf 12282388627) (lf 14967087323) (lf 1728691)) (node (node (lf 3246771085906328846344) (lf 15034081376) (lf 3246771085906328846344) (lf 3246771085906328846344)) (lf 140200551833775) (lf 123710025212121) (lf 141304358756543)) (node (lf 123705863938193) (lf 7969930299079227113608) (lf 62129454243941) (lf 3178821)) (node (lf 128104447402121) (lf 14295916691) (lf 69826572574823) (lf 125354526933016)))) (node (node (node (node (lf 9463472261) (lf 131951865233436) (lf 9463472261) (lf 9463472261)) (lf 8707655931444491223180) (lf 9003002017000365523092) (lf 62129856946257)) (node (node (lf 11879587985) (lf 12885450816) (lf 11879587985) (lf 11879587985)) (lf 532521) (lf 51132995575837) (lf 17114783927)) (node (node (lf 837756402579759250) (lf 126458199326806) (lf 837756402579759250) (lf 837756402579759250)) (lf 46734412161093) (lf 6778806307) (lf 70927023743041)) (node (lf 8338730055520019054755) (lf 6241787981) (lf 132506789388489) (lf 10201653272))) (node (node (node (lf 1368199) (lf 126455112319016) (lf 1368199) (lf 1368199)) (lf 1450033) (lf 48934106603593) (lf 9445818464107210014896)) (node (node (lf 10268876947) (lf 14227767363) (lf 10268876947) (lf 10268876947)) (lf 1581229) (lf 9298167940976811278492) (lf 16980598971)) (node (node (lf 2214846487) (lf 138554572243056) (lf 2214846487) (lf 2214846487)) (lf 8412670172896167502018) (lf 486445941139210276) (lf 141304358904001)) (node (lf 15369347237) (lf 1712335) (lf 16846282987) (lf 14227767303))) (node (node (node (lf 7379382255801213173892) (lf 15436447846) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7084346957107568115856) (lf 119311441764505) (lf 2007267)) (node (node (lf 100615582834835) (lf 116561655005256) (lf 100615582834835) (lf 100615582834835)) (lf 69823216705583) (lf 140202833862815) (lf 9445872513900345131228)) (node (lf 35736342732817) (lf 114912455614661) (lf 4353927054535982596134) (lf 3211535)) (node (lf 100617059360931) (lf 123709085524113) (lf 139104127639725) (lf 92369177608216))) (node (node (node (lf 1433745) (lf 138550679928886) (lf 1433745) (lf 1433745)) (lf 134152365310100) (lf 14967070931) (lf 2072821)) (node (node (lf 88520954929289) (lf 15436734566) (lf 88520954929289) (lf 88520954929289)) (lf 576496490592469024) (lf 123709890961617) (lf 140203773386943)) (node (lf 123708011454617) (lf 8560262142083443753096) (lf 62129454243913) (lf 3162443)) (node (lf 1044928033423917192) (lf 8043744303020015894674) (lf 69826438291503) (lf 139648178307096))))))
set_option maxRecDepth 524288 in
private def p2480403 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10dc1fc84e692ab0264010810500bd018e4de8143028e051404c87db153222dc0318105147a01843ed88d9053222044c08955052128f60278845853e2112031c9bd010e23b451e80629533021c4de88ed147a05b40314a978d5e29be24d86d0947b1f6c485845908aa1ffc4b9892e8f131e241c349bd828e05144de8a3d11021a944928a970ffe112c0314a3d937a28f453749558cd2196c33580af12aa09fa54bc05b02da2a46422829f116d28f64de826b110126f614e829b0ffe016c422496d895e12120c1c3cf06b903de1498291046e26f2031c06302b2010c3ff87db11b2242c4b68a91004628f413f868512322a3441180b501ee0a7415180d71102060c4224a3d8ffe09ac14e888093fb0afc432418381322a6454b808713fa07640c18a3d052619a409680ae95231f6c46c8981013201744b687ff12160a741508881116e2a640a2808b03b2298c5484a99813226ec54bc08b028e2a56146829103de2a4e32d827e92db02640ac80430ffe1f6c46c890b0162008407b805d13020a7415080d7110222dc4dd896d011624bc0a3829113821a9400a892501860b0c48c894307d22a02031c09902b2010c3ff87db11b2242c03180b1004203dc02e829d0542035c0fb8881116e26044dd828d05d2022a031c7ff00c62a4c1518844952707e40fb805315231f6c46c829d0542220445b89811521018e3ed80990ffe017c031802303ee0a741508881116e09ac548c30304fe196c1474a8f90462a3616588649517168449b4a898d0a09fc33b841c88431cbc5324419883219842104a8787d210fc542c32308112a0e02d837a950312542034a7f8ca2101a53ec1c5052529ee1918a5c94f30c7453bc5c70aa929d60ea898a94e70d242b0475f8ebe01e2538c51b0ab929be148888094db07741474a6b892e101a534c3e9080d299e058840694cb0f3427a4a6383622192530c0eb05251e0e3c1838694bf0b344324a5d8a3614e252dc0e70869048e056812294b3125c52a4a578a7a19542044a55889a2942529c32313592946191840a949f0b4c1474a4d863a102a525c68b127929260738290948f165c2a74a45858e219207fc0ff03f5290e2d286469483075414747858f161d661c387590f09084611981990421048e0a58122895719ec336852709561b7a51fc3390aa528f64aa81ff03fa08bc04d808a9477288c0dd81ff0a9e154c1d78025068125ce0b789729473039c1494a378a4a1a841a785950add28d62cb81fc94671a4c35489fe9463193c3674a2f82f6095c1854a2d8b9e1b3a515c1bb03fd28a60a4809f0115289e19d8416944b149419a85950aa5288e34081bb067a154a510c0e30115287e124808a943b175c293854c9437033420e4a198cda1c0a12ec25d0496022a3bfc09f0462022a3a9c7530efe0e1a50bc0e7069e10d250ac5f709921bb2509c3550b3a0d42508c6a90d9d16d62d885b50a71053e0a7848309cd283e1f484268ddf0d6c04883588ddb1bbc32486ec941b1ad4154450b828a142a505c3e7086528263528290940f14a42a747818f020e1a502c1b904fd280e34f829093fb09ac4fe4a01892a102a4ffc4c90dd527f60ec828c93f70bd414849f983b20bc414649f78ce6106a4fac2cb0fc10bbe17682ef011527ce1008191040527c60ec808a93df09440da820293db11b40ba811093d706a40ff49e99086279e166882493cb17842a749e38362094410149e18d3e0be414849df83ba07fa4eec7fd13b70b343f049d98d721b7a159c6c50565275e1a786a1086927561fb841c93a71abc368450b8a1606124e8c681066a154a4e7c1d504ea0a4a4e6c1d503f5272e175869f0e05272628d85790a79271e00a89c5862a0c5c1bd49bb83b226ec17389c38cd60a524e0c1d504ea0a324dfc22f137b051c04549bb85ce0a324dcc24703b208024dbc247011526d61fa841a93670df41bd83a9068926c619a855493371a043398529133610724d7c441135b0fa420449ab869e15ba4d4c0c31331093612681b103f5269e4d3824d04a222ca4d3c84b04b221824d2c9931151268e23580c1021d1dce3cd8772934306c442e48c1918200524cfc3dd06f9267633984169337030400a499987ee02ba4cbc8b90f722552443c8870f6200524cac83111ca16844744993819e11ac08749918cfe1a1448b498f8b4606e40ff498d80f20e1c3af879b0f01262e147829302a203c24c4c3f30869261e24b898582c613c24c1c5250b2e15aa4c0c27104de00524bfc26b03ba0a3c2b785710a5608ec30c497d87e610ba4bdc5c70d9d25e606083f7083525d634187b91172033c06580bf002a14a42a989750a9d25de25086d092eb0ebc1a0497382fa022a4b8c8a3057e21423b3c77d0ebb01e43ae876680d301a4052496f84a221424b6c1710302022a4b5c31d081125a62f281bf0a9d259e12d8055040125860dc896092cb203c165885092c70a843f549618b42096c101809d0c8d257e002800f03851d5e0cb85308eab00043ab8754895712ac25b839a92bb00041c387550f321e0a4adc6af0d9d256639386ce8b5706c40df85aa92af05dc0b5808a92ab069c0db801492a7166c0ee820092a30c8c2024397872e00524a7c1d10bf2157a4a6c48d098a13c24a5c90d088e243a4a4c335082d251e4a389310afa24ca4a3c5850af224e24a2c2990f69) (q (ReplayFast.packedGroup 6 0x11cc2034b5d87d612242638474899b0ef41dd86e685c31ad426682e08bf71ad416f85fb0dd12d6e41a8009002600443c74b5985aa2d025abc2bf10c52d562fb86910dcd0b8617086ea954f0cc45534b53866216542a64b5181ae0a5a598c8a716612cae0048b2a969f1ad416a89fe969b16e430b4b4b851e0a4c0a88b49815603c25a3c87100260024008880c968b08dc0f34b438d6a27fa5a0c6b516192cfe166885a967b27fc43a4b3b864614f24ffc69313fd2ce624b816309e92c363488b0c966f146c2b04b35832e19e2443c009110d2cb60048b2c9663004c00880090f9d1bce21884350de62cc2599c26f0fd12cc6339856887970f2c4c64b2f886210cc02083f907f6004c18c4b2d8022004c3c34887802600444434b2b802600443d14ab7898613c2509c5530a9e0ebc1a049f78d3618442b4497f8cba19bc20d496d8c2214ac2e249498cbe27da46cc273041206940ea819f0cce0a4c14780e305e2022c02a824f03f5235606080df01ba04244fc80550115234621884330d420d4a467c6810a4e19e2159c27305ea0aca465c6811291231e1d983af083d231602580a49183147c32c48bd8d02155208dc83d0b9e210206ec27b07ee037408d80ae91771b54367849309461aac3c148b98cba19bc20e48a18cc619dc20f456d8ada199c2b842798cc619dc13c886b862a107a427c6a312fd1f4e3878ae88843115421040158fa60052417c7c711751fa63eb88b88f3f1e7c3f4480d8f5a21aa3e7c7b511411f063e088c08f971f1442747b98f9e20ba3d1c7a310191e6e3e5879a8f331f6c3cc478f8f4e1e3a3c3c7ab0f0d1e063dc87808d7b1af44b647bb8782284a1cdc7bd07351dd63dd8774862f010418b47b784762ada1aac3c106a90d461e0835086a70f041a9477b8f7a1dea1a6c3b906990d2e1dc834a869b0c3c1a6434b861e0d2a1cdc7b70735004e009839a801300241cd401180220e6a00ac8d1002922ee46380149173235400a47e98fd20052435c86b002922864508014909f231400a482f919e0052406c80d00291e6e46580148f33236400a478f905e00523c3c84f00291e0645c80148ef722f400a4775917600521cac39500290c5e18b801486330c6400a438b8716005218ac31500290c6e18d801480031dd400047718eea1dc21c3c78f070d01e63c780788edf1e643b747698f321dea3b2c79b0f011d863cd8768870f1e1c1c340798eca01e23adc76100f100063ad8000956f1bd42dc862b0c312abe5578ab69477002451d4b19888229a24e2c7231459266e18d899a936727144d944ab863612aa50ac71d1429253e34b894e92db0fd44b64a13862e284a4fcc27313f1142e050850a93df16844f7498f80b6263a0e9c03703a5036e01a80da8c030ef4300432d861a0cb2301c3bd0c05134e1dd84d286570c34195434d80720d321a5c039069525a6341896895af0bd458c477f878a1dfa512c681144928a61e18a2886830c541a040618076018202ec03b00b9017e01d805e87cb0efc1f240f1807a03c2079c03d01e503be01e80ee83cf00fc0f34617878a185a0f2c03f03c907a601f81e892972b5c4a544e78786139a1ffc31907fd0cfe18a833e86870c541a14619878a18623abc31b0ead14c618d853089d70f0c27544e587861392274c3c309d10d5618b835486a30c5c1a8461b878a186a1a9c31706a5255601d8954829f0f0c0a74b1187860efc5884b2985d61cfc1854b278bee2c9628d855e964729fc3684b2189422afa58fc6a1069e15a258ec0d9084d2a0e1a78a828ec71d8c03c4b1b8be61c2a58cc69f0d8a1c2a58bc3ed0cb12c56333865b0aa92c4e02581fa9623143c47b4b0f86460d6a586c5f70dd12c2e261870a961312543664b0786460d624dfc09f137d2c1624a86d0960714a40cf4b018942274a57fc72515f9091612a8245011501a602b806895fb12544e94afb89861baa57cc0550e12044c1da802700e12bde4e9884895eb2a944324af38d4a03b41484af18e461c3c4a04aef81ce10c23d8c88d0f612bb602d811295d71c8c4e94ae98d521b32573c5e50aa12b9626884cf1319100e201840495c71cfc305863e95c317940da855095bf18443814add87860efc28a443793a6201a218c4310cd210da56dc655080d2b66350834f086d1e5606b810c8ec71e543b14a198c1628644de4ad7889e110448d4ad591262274264889080d30f840344ad38bd2190a55dc6a90dd52ade55b8aba95a306cc1014345862a0d12567c5990c161912566c12509812b2e1f4844108092b263918ac78b9e1b52201c655080614f2562c0e108652b0e18e8aac9583121c55fc6a90da127c6148828f01c627c255ec0df02112aee3228647076616e41cd4ab98be61ba2525c47908ee10ba174c68914950b9e17482e701152ade18a831706e926de12b89b68b7f1a7c3838705078a19c42df828f03ba185a55ac2f705f2022a559c3df0a292ac607381108e13015405247078e1219943834aaf878a0efc3224aad8da2155e32884048aa3155c32f855095570fa42144aa9879a189a553c59f0a9928ae0298a2a954b1aa438786d0954714944de47b18f62022a550c6a50cf12a7e32d865f0c1616642b54a9d87de13142124a9b8d521c4c37547798f321de251ec5cf14792a6606b8428947b125436a49bd8d36182c2b44981886a) (ReplayFast.packedGroup 6 0xd460208350994701fc02f89b899430b9c579808a993f30fc02f81fe85e309cc0ec82f1051d327633b842e993715fc2fb871d187517c610c85b90be1326629681d70ad52cde2bd8b3694eb003c53a463383ba15b431981fc879f0fec075843882cf0f3c0b384f494e715ec192c51b14e50c86190832512b9313e2648c4f0ca2109264bc29302a20a3a64ac1550871324e35487130dcd32461ff8678991f205c1628858991b0fdc645867704fd322e0d381b70631322620e841b075a0d0a643c03d007e0a4a642c1d905ee0a3a641c6950c9e1582640c1fd0046080263fc5bd0cf131f6127804b15a1290613a8a4098f719cc20f4c7987ee02ac20f4ba1974210a262ec6af0da51dbe0ee8292829702b40a545b798ba0a3c100805905cd159628d86910d5226343ad85cd0bfa16dc3b78565031f063c0e94c778d220b642ff86e898eb03a44f04c738376080a638c3af0c8d31be24b84f098db1aa45864c6b887a125426486a90d9a13bc30f8bb898d3069c0db879898cf0ebc1a24c658992318c2fb81c517e1318e2fb869318a931861a7837a98bf106c20b80c30629317601d803f040115de2e7851b0aee14ea62dc691164d3166074879e98af16e430d4c558a3615dc2af4c5380b6080a628c0590405313e39089fe8297052c0784c4d819211ac20c4c4b8a5618142b94c4984ea07841494c47821a00840884c45804a0d12621c837107610f441c415b8942056a620c275062d30fe0fe809b03fd30f63548a6e94c309dc5304b2b8a4a06ec0d483170add270e4098b2a851b270c1464c3b86921a4c264855d0c9e1b9a61cc1e50d46079a2b8c6a10b3a0d3c2b84b058e4a2a043288b04986f08d411b819e97031b0c34e8b80986b29fc36646ab8d56173436744c78812195429c448d891a131c2784b9b8abe07140fd451d8a3a2e6a14ac257048e0b9c04580e3052930ce06f89a29863039c352845f131130be2288c2b864612845564c078d3630aa249c493180d28863518a20985b173c5084c2b8c2a0bb43814c2981c60442613c113028a043a5d4c59317513096302852b163d308e12c81fc984302c420546278a4a28dc5db8b1e8123023c04886269547164c5514c05980a1b3a60fc60b0d361c040aa8702983b07342b14c1b83b22f3a60cc34908492d9e5b38882982f255413f4c1584a218fa609c07f00bd30463c684d28de70d3c3794c0f8c1628644de85710a5a08dc0f24c0d8a4a14a40f44c0b8bee2262604c6690839301e35686d0898b132c262898c980b193c29c45cb8b961aac3674c03804200b40ff4c01838a158a5ffc0a901b52ff62bf834906b92fee0738a5b086219dc37b8290964f15dc5934bf9819e2a225fbc0ab01dd2fd61d6834497e72c34327855c930310c421a89810cee05545794bf1851e0b4c3764a7d871a0d0a132c26514f92fae3588bea97df0fa42124bed87e6105a5f5c6b313192fa632a855c97cf14ac33c43d1866e286a1e5c3d107952f96323863d0462186a5f1c3490ab92f8624b8a6894eb09bc53a4bdf875a15425eec1b7072d2f5613f8a8904e209bc5ea4bdb8a4a15ba5ecc67708352d965b2889a93cb16844f24bd788d610725eac33d06292f4e43386af10fd2f4611b82390e05287e12d8a1e979f09ac1474a4f838a293a3b3c55f0aba072c3b3834a979b05140774bcb882e2f2620d802f06852f1e45c83ad12fd2886173828f0522078c5104bc584d60a4a5e1c3ef07e225725e0c27504ee0c52569c25507b62b4a5dfc681066a154c32f867308392ef616088069777184c3814bb98d2613243734bb7847207925dac52912d12ece24786d093af07043c3444381d60fec4eb415b888629a2095c11502b604aa5d8c2dd16852ebe28983710a212eb6330854c975712845524ba98a4a25a25d3c0b516c712845914b1796c61b4209fc13f028213c2134c269162d2e960df85549747147429c4ba18caa15825cfc6070d821c023c9c3bd07721464292879311f92e761ac88da97371e0c28f87548f431e84405898c96cf0afc424447588ea2d9a5b1c4a1100e0b2c4244a578d4614b40f0856a88eb11d415187f10f222d8a0d1c3290346295a4fac49515491e4635786d109422e3a2eac6d1094227d43ee43878baa0e1c3c84b998596212a3ecc7d911ae26325cbc81f059621825cac81917270b2c42d4b91857e215a3c2c45911bd12963c284a494070bac5014b8f85822e3615f88029717212c16588089713011c1ae4b87876e0eec2774b8584e220325c1c3b7077a18825bfc5250b2a153a4b5c0b112d51f2647c88c90f92263223ac47516fd2e061fc867896ff1f7c42182a1058620aa5bec5f50ab911d623a82a30ff92dee294855496af2d5c45a47938d161572301c7930c052de634f826b05d60a3a5bbc69f04d60bac1484b75920e004c00480110fd12dce166885696e319ec2f086de8bdf179c2f78b6f9206004c004801100292db63468a0e96d7109c06b829096d30b0c4414b6785461f925b2c2cd109111d6151829f0fce0b1c3f0447388e6101c253847496c70a7c3f348c1876e0ef43124777859a0b3c401475386320c6c33c432d8f121d4c000877704ce23041964b61876e0eec279478b874a102a3acc2cd1095129e20383a3081111d63ac878b094d045e1f58117092211cc23a4b5f86220c34204447387d6))) (q (ReplayFast.packedGroup 6 0x13c41cf84f28727035c1c8c273052501be42a806f120d0e2618e837881131a941398a488103035c146406f8726020447b806f0e460e244538813152e0e42040c08911e202044858389114e1d041df87ef08d22b721dfc08112160e244538cd3053a21c2044c389114e02241c8c2b5111905e6079810c81131abc03787231602204c368808112160e2445383bf0786121c24a88f70e8205e2040c081078223c2040c389114e01bc30e86e10d960e443a5808102fe13b4391846901110a0e3918b0081030e24453808111e20a0c25082c110250f0614184a110260e4e1c48cd9114d0a0e3dd806e81132b045884081872601bc30e86e10d960e443a583c101120f0c34086c90ef623743de8507078a23fc14188f507e602042188bf708351dee3bd83c1077e168c66547bd80de187437086cb07221d2c36484ed1622121c3ddc723157d1b261c9806f0c3a1b8436583910e96116c23388f511ba0a0c6664393906a23ea1c8c389114e0b041c88bab10250e4647887bb11ea20d447d868107e61b841c488a70d961dec3de83c107220e4c1e181b9056a1b2466d88710d4a0f3c135867904fe14a4069831a99b70e2445382b5111a1aa4037872305ba2c34666c3c511fd2b5e22f8ccc906b2f0c03747bb8d5201bc3dd88ff15ae0f16354806f0e461dec1e083c50a4a165c2b4883512f6328a41ac77b036a21523ddc28311ba01bc2fb86a90e460efc1e18bb911ee119c560850c850701bc2fb857d0d121aa43918449069232a42b18b0d01ae071414182d3051a21c23bdccdb10690e26672839107260e243bd87ba95af271447d477b80de1dec351869f19f223fa3bdc6cb054a2b5c47d82fd0ef60a843f7477b84d6336c41a8683037209fc06580c7017e0b443bd81d50a52067c149821301f607ea56bcad700de1cac5164cf98e3e242a2e8c5d10da933de39186d099b70a7c66d88a68947174425186d499eb0fcc067841c99e719445aa4cf1835e0704677c3f7063133b6264898699d306640f2490381ae10aa2efc26b04fd01be42a890300de177c1df83c50c82094c67488a699d7037c1494ce984a233a266fc64f0abd33563528a4899a3199c0cf406f80de2154483c2cd120d02061e083c308b63342037ccd519ca335413589030e4e177c1c8808107260e2414f88350b42169447d88dd19be21540d88ceb0596270c61788f1019e034c061805f00de1dec0fd8199043d33ae1c88393071209fc1658685138630bc4784ce9853e20d23ddc7bb056e2152673c41f08361524018836d0685339614c887099c71254670c3231559337e128885499bb126c5524cd599aa229a66dc2bf10a933562ef8903077e0f1466d874919a9336e2ef8903077e0f1466a88f707220e4c1c4873f0e8a242c4838aa50936270c66cc2c510a9335666a864299af1c3c5084cd387860f146694cd584a62152667c5c714212b760bf8adc95af0e441c983c307120f1435786a90f762b5c48545df920621541c885df184a171c6674cd385d61c1a667c2b7111a1abc66786ce99a31a944be4ccf8e4e0afc4534ccd819e28ea611c5a10372308a665c33506e905e60bc8512995724c4655892685e3325c178808a999320ac413c299104d2cf635181e1051d1b1e36386c50c31068e2ee85ed0025060e59e8876808b01140c140b7816e068a663c3e7080d331619e88a0875719141d5863e9987125455f44c7864611442634b858e7e181c383479784de2e12114c6eb04521b9a03cc0790f2d3216336870498cb175c2a74ac587f62b1262fcc97051e067c11a82fa980f1d4c1cb83950d91272e34d856d0ad219b429689cb180e0792627c6c10e0530962f485d916e92eb63398bac981f0154084447396be11ca46ac00b11a9236600688d8942f1a9450b432d8e262afa186c30d06591c7638e8c6488e70eec2394321861a0c82572c693189d0f2e1db83ca898b0eec26246b787762b9208bc6b7022d2fa634986e696131c945844bd58d2a2fa25e1c71118592ece3428c5e96db1a6c60746f38d361bca5aec311178528ee3408bd48fb324243ec47a190221e8207bcc8701ed28ae5158a3a80c702640314a1788ca285a595c597165529d60068a7494331a6c50c46278b2a189a13dc6ad176509e613d82789357093c4d545f18c5e17c253dc57b14f52d6634f8c8494b71a9452d49e58cf62792359c6b316b92d4e2928b52954f178c5534b4f8e422d3a38fc71f16b12cb62208b6c94c31a9453043cf8d4a0f3a2f7c5991849177e2ef85ee92db1b044b649f78a5627da443c85516591eee446888681bb030406e404180821eea1aac04106a90d4e02083528b8b19943338235047617123bec3eb07da00043be4b7d8332079a3bec77d0f120d2c5be4c5d89423172660c47709d52cee28d857b167532fe058810e997b196c3338a129977032c65cc1b704fd32de61380f2996b0264030405d813a0172659c3350839018e031818499631ca436a4caf879a15fc1ac4cad8b8e1b52655c8e519362472654c57f06922fa65f484289947199c32d854e962707743518bda935706cc58945b78b3a1a8c0ee834f0b6e15bc12b8247194516de0ee859d0b6e26aa515c5a3145516de33a866703ba16742db4ca78b4615325edc59717b5329618e8358994719d465049b9937207641238ca3004607f24c5cc871315) (q (ReplayFast.packedGroup 6 0x13c02a8319192a022a093ca91003e279c45888ad105610ec38c81271152117c23588ab11460114441813f85720aec2748808808b160c38c8c3b0bfe13241a487b3114a0a0407a82e1084a10ac02283f11a19049e00f89e7115a1c640938cc31169049e21d87190f66227c452828101ea0b3c40484971a8222ac26483e9165a13c42778407080a04fc5ff8161024e0e743b5876d0d661d943b186b10451350633f826b08761a94073846505762f141488353046e0bec54681550162331c21c4b45968a2f124f3c9e71a730a7c41d49e7853e1c844f3883708be20e45a788290576346e15c8d3893cf0a7c20089e71a36210a4f3c29f13cd34de40b8d27859621625bec2cd10b10f261398391168a0a42188c23316f90c3e40a8cdd122d059e187831111861324212415d82ce13c427786eb0dda05741e485ff17d534363b1876d01b5320640e8bdd8692203a4ffc035007210aa35ec03b1901007e351826b190e007c0ee8bc5051e325c07380df01fa040c67286bd008208ec30c89ff034e2f724ffc6a303ba2f1408180fd01ce09ac69346bd8cbe14b465c831a823f0c6c11d8040803f343445688b70e32007c404811f09d330f445a411f9a1a22b445b8719003e1a8c1358c87087619fc69b88ab099234ec06b80df01c603f4596842709d209fc45483e70ca20aec35d89ff023e0b4c35e828f1662078425d838b0062107a69dc26b0d460a4416982bb1686220a69bc6a301ce11945e28a5503c634ec68fc0bf01961f3a686c01f1a6e2064497871b1a3e09ac59f892d0d521b44250890f0d0a09fc68680df10b606ac0de882e9a1b09ac342827f0d46321c5e2829114aa078c686885a9a6f211469b801f1a82350c6958cdd1a5135162648b2c9a870adc4318aa50936200a6a0c2cd0576312269fc8391a7b2d3c4144d37908a1a8c0738bc503c62954232845f003e1c6c69b8d1f1032243c69d8b21125934ee13582910cfe0aec54682fa9a6f039c69b871b053e34e64218c3d100134de13582910cfe0aec17d8a8d017e032c14f878e951b349413f401f97322e4c5468d351a6e078c1678d070d4609ac68c80c701ce1194148810905720bec165807d029a018400f813d090e2afc4314d37824a2e5454686a3178a039c69ac2b9059631221c9c8ab099207743518d310ca21ad42138393110534ce40981fa9a6313240ee86a313fe1b9c16985f3051e19d4020448989e20efc24487649a5f13245f74d2d806a00e455587c29a57205c5a78806881b19f425784bb081a1aec33c839b0012004c008831a9a53248c5a7889a989321645a7884894ab1a8c62444038646100c52a4d2793be09fc2ce868508dd349603e81470212008c0304d23899234864fa89871041347e35180bf019603f4624882e9a3b0774351859b0ade19d41498c970206339268dc9f5106d34660808d129a2f02f406287e89a2b02f406287ca9a2705cc07b414f87f603ac057814f079d3446342827f036e3222687c1dd04d614b40d38c5e8d771aec5f34d0d856e06f417d8c07029a2662685c0c301a61d4a026c46500993426017855299ff00240098cfe9a0f1c9c399892c942f1b04361801289c71c9c398893e88870274320404d81ce0d3c50b84430b2a28dc56c89f707f200fc0f181e109c60c64045804d0011286e3408a1a9883177445e4bdb83ba31045ed8a21052534160ee828c94370cf450d49e181c6278214ac1dd05292b7e3608ade9a07077414a820082db05ec0b6808a812f025c09e4d01883a30560128c888de7166c60a44e18d86138438043c38b2e11941a7805b146e1bcc1bd81d701c20f0a67fc0110f3d33f6086811301ca01540454cfb82e6022a67cc0090022004c3cd4ce590e2254a66dc615008101a612a817300d1336636189f099a7321c3f787bc93d707544f54ccd80fe0612222c445087a11344704445921a111446f4ccb8092044a650cc870fde0a3c14881e301c6022a630c05718c1320602b808a98c305cc0894c41809e077414682931622300c40981088f0b013c623810f102600b40fd456b88a61e12020c573008215aa5fbc59b0c1615b25b8c6110a5615ca597c68b0d1a247a588c67503ba15bc6408a2095bb1b04467429785ea09cc14b4ac18b8e14e255ac6c10c0e1c2a532c1d9011529264f88552948b0fec33c4a2184ee310250fc0090022004c3e549fb948a250a4f8c33d06760e6c4e5c01100260c524dfc5290cf126de39f834f0c1616644e5498184e627ea4b9c60b0b3218f24abc5991379242e36282730cf1241e39b8b7091ff00f401f828c8e6b1cd453248fb8a4a06d42a948f781ae23d60e288f185a60a3246ec60b0ad51a5e25d8b308b871a5c34a8874878b170c0cf42f187e60f12037c06f05e116de03785b691b301bc4db41a380de068a14ac06f052923560378ca0914f01bc4c0488d80de2882438c06f143d00260378008802301bc008485580de2352427c06f11b120d60378b2e802701bc00942e780de0b9a409c06f137d1fbe0378ab485df01bc17747bd80de27c2122c06f048903de03780f684bb01bc12e44ab80de12aa3ddc06f12e51dee037884e811701bc04543d780de255a199c05306663182026c04d06660f5c1bf44f38b2e13ca364c417005e106a279c525165628ac64f43c588ba232a1e1c33906290f0619a8418877f) (ReplayFast.packedGroup 6 0x1c6407a844f05c234bc5968bb90ab6035c2fe8269021a036c0ac84890ed5279e35280e7114e282c0878a2106a504fe0858719027d0c3e61e880882170c3c06789e7061e156400f810b053e34fa085c10b0cc6282a535c3350b3e0dd24f3c72105760a7c68d448d924630f440b430f891a0c3c62480c713cd0c3e187848d1536312400f80e70d4a229c058844f04d60b3c05f80cb178a0a4418b81df05f6055421983e7053e29ac400430f8576123400f830f129631240638c0b09920b6a187c2730ab21a9407388a7190e0e4414883c906a6077c179808b0d7a04440b9830f13cf1c8414f884313ce2002246c01f15aa2fac00f826b1416319c246890c98cf27d46944beb84e6282c4a58beb18930a7c41b4beb84e6282c60584c905720b6a56ac2bb003e09ac5058a9b859a3122510c0511441282e35280e71313043c086809901ed042e07386a513120fcc1a984330836107423b836309ce052408549ff8d0232ca0b0ca0b080d049e4fa88b481bb19dc5108a5a803f037400f8127116e0584492892f087609ac54d846b12320fa44ff80b1018e29ac41149ff824e037400f88b702c224bc399826b153611ac48c805b0fb627fc06f80e318d209fc33f8683128624dc24a8ae5040621c4563894093ff049c06e801f116e05841358a9b00b6042456a865b13fd2b5606e892f024e007c45b81610e6609ac54d846b1232016c56a8823092e0d5421d80f70522028442a82bb12862b94561837895cb16942d18941158e24da56ac8b70e660b3c15c894315fa227254dc46f0d0a033c4ffca6304fd27e60d281fb0486093c0454161925e10ec35280e708be11944e7891906a61ccc13581611046261c26183cf08721e6463486610f5d264638a8b2090ab051c66682fa8f8f326c00a44e9995624ca0a7c1d903f5037609380dd0f8e09ac0a780e701be038c07e81030f7e09fc33f86830d0a24b4493846f0d52271449585a510e2080a0a7c26b01ba22b438d801f1252049c0a7805b09d202fc06587bf105e07544e089cf03fe0b4c33385a5033e24ac15785f711261ad437444e981ba007c09388ad029e016c08484e904d61f1c13f865b0cfe1a0c148892d124e204c35489c50406169449547bf834e06dc417414f84d61c6c1a988e3029e11bc34280cf04fe13a60d8885a829f1a9422f8161139e243c40c814f017e0efe065882e829f09ac0a7882f036e09fc33f8683125a30bc493415d93f21f1c0278055105e022c17989c081bb049c13580dd02ba035c07380df01fa22ac2648d0d11521a1413f8169834e06dc3e7415d81ba1c6400f88b1024e10ec0ae88ab09921efc23588a907d205a405880c714d620220b4c46b1152016c2648719087604240ac816918de20220b4c05b021230ec15c81690d620efc16984e88f7f22ac135843b114611bc1a48685019e09fc0dc88af084a2cdc32881c511e21baa0aec719003e09ac093843b0d4a117c232829111520d4c45182d302c2202424b8229080e10140588323115e06e4341827e81bb049c06e80d7007a039c06f80fd0e4209ac0ae846b1a6a1acc6a283c7102a09fc61e89908d6724340b3881704fe125c33f8854891b2d3c44743c7834e06dc3e04167834e06dc3e5415d8e4209ac21d846f0d0a09fc0d381b1036e1f2c3df84c919f50376093801f02ba0374235805b078e247c2648166878f049c02d846b003e05741aa843b091a132448689ff15aa0b5435983bf102e058c24b82d50d6a1c8438f86e905fe13d449085f3047e0f1c101864106f206dc0dc8c6693ff11ac48687210572205c24b82bb10ab2afc49145ff817e032c3e5448d80b611ac0b343bf84d6031c61d810902d2344c35882890bfd059e390843b077e12340b38d2b169e261c447448d818e0b3c61d81091a5205a454d82d30d610efe390843b05720aec16d8917187a205216dc7211a41059e4868987102d03760ae826b024e007c2378685019e09fc0d8885f01ba132442c40dd824e0574237868504d6033c13f81b9087603740b382d305aa0a344488889112a0b660e28a7282cf1c8464a40dd887605740b3812708de1a1413580cf04fe06c40dc801f0f7e06dc0d381a10e420aec3a78ae505a60b6c16c88ff051a0a4467d81f10cd2215406e8159030a02845b083bf09e20234243848d083e27fc18e834317d627241c788c716aa2f944994ae5953623ac57289228f7f0ae4624415d84d6049c00f86a508be11944e78c8705220d4c0b0815d098610e41e7866119160c643d7c0cb04fd057616987af1226237c40a88bf0f7e23bc390843b02ba126c37589170d6a221615d888e8f5f1c843d786eb0d521ad449d82bb112d1ebe390843b0dd61bb435a83bd1a860aec40388890f5e22146a04d438e421bb41de8a9b11a61f5447588211a83125c0ae416184d6031c0b04d0d965a22aa47ac4250ca2195437588f50ac11d7602780c5187604240b4808a891b0efc5b087c3102e2fac3ae848d0dce17f43c44cfb90d61e8c2438984992b1bac35a888911222b961a48ae490d70c644354c3b80aa05cc0844c0b93ea248a532c16919f5279e24b8abe829f09dc0a746b38e42169427484c915aa1c7c49046b191fe299414645ff85f608bc10044e98b4a1bac37686b5181508a61f3865115f610e20b0c0e70d4a321c14882931a32053c0ea82370212)))) (q (q (ReplayFast.packedGroup 6 0x7743de8bc5192e01bc06f808b1a1e047a0b3c05b009e00ec067868504fe069c0dc8cef19110576022808100aa09ac00f83250cd2057405f80df015e04340a1812d03090576352865b00b6013c021815d0ef61c8435d844504d6059c27489130f72069c13f885f018e0b346914167921a23840b382db04fd0576352865b0cce016c027826b037232f41e4827f03ee031c07d828d05a61acc494892b02ba1c6c5a088928d671c8422286b3099213a4489898710391ace222890d11c2248440b8163092e1cd2192c04501020154135801f064a02fc06f80f702190c9600f80450102016c1a9855b00860c94359877b9252243c471891b124e252c2bc8349161d1ace02d8055009e00ec35984c9088a1c843bd8913149e237a3bdc72104d61ef4169877b0f7207540378b43112d1dee26484450e42293c47a8d35101d1aee60589308d671c84027826b0f96273c07d8d350d650c9602d804f007609ac0dc868304fe03ec6378bc5063607dc509408184d6011400f8c430312020435181dd15aa325c67283250b3a1dec4ef81a7036e0c5a192c26b0d4607741478c4316562a6c0c48325121e238c48d87bf124e252c0fd8813022602c4529432584d61a8c0ee8a9b178a035c1478c4316560624390844517c224344708167123a07ec409811305b702c40638a59102d06260678685021e09fc65d803d034e322c18a841c8103007c0228c4304d60c9435d86670cb61a9465d8081105e1efc0ea81fb033e084c42d408186aa09ac65d87c70b4616940c4844701020b6c489408189921c8462182db122a1f0450a842703aa0b4c04042db969e13243908b2d11ea035c08780c705b60aec40347c798860dec4d9898f13d60ce401f83148d770c9400f8045188609ac56a83bf06aa271c1ce86bb124e24ac49487bf0bee315438f81c5112607ec037824f10b51aee390818909921f1c264872104d61df440c86bb12292066135871d169e27d444c82bb127d1df61358933128e17dc5f881c5078f157c3278b54873b271c13585a5187a26cc0db820283131c841aa8357188609ac47987c31186247c486891d1296146c2bc8d350d66205c05880cb02c6125c4d987cb081616940c4840709ea0e74194877d12410efe07389e70ab6273c4ea4325803e0114621826b064a196c35283bf1252243c471891b0f7e252c1f4834904fe031c0658819105e26440ea8429125a035c15d885502210efe3528721088a0efc1e384c909d21f1e489893918d623d464043c7888a1c8448688e112420f3469a8b39102d0efe352865b0cce09ac1df84c907921f1c4988913078e239a3e3c44509d31c8456d84c90e42237c5a788f511120ae445343c98372168413f80cb14250efe352865b188609ac0b383c904fe247406585a119790c961a9801f008a310c2ad83251252243c471891b12960d2455580d7021e273c1df4325803e01141a9855b15aa310c1358721088a0c943e384e9079213245b5891311ce24e41e684ef092e1254640c81d059e24ea5b5cb6b0e3a23a21e4c91f0af2146c1e447c784d606e4341827f01961f1c637c1d5148214a462f8c67855e067a192c4450e42310c1358325187a080c4f981b70372059c3dc879b16d61e02621c0bf01be043a61ec87104b6038c07b8c28864b16841928931123e244c47384c9078f0c8c59689af01ae32fa192c5a10aea1c84605851b0792132469a8325101e23d446f4325987a02fc19280e314e621c41e34325978a07141924c3d984e043c43880df14e60f1e0e281fb03422cec1e343c984d6243447083230a7a068469a881714b20f24058867f04fd302e222891d15b623923e3c7cb0f021f1c3dc442799e6109a5f5ccdd102d268e4d180cd062d2f8626484270ca234c2595c1dd0d46165c59589de9783016c19a85a306f5229e4078c810b02229a5dcc0b116312e4e01d810e95b7160456d46978b4a1a5a42ac85505192dae2bc8adb8692132445349c780b6168c4f5837d06f60ce44e38bc101be044405080f695ab00f401f8083010a23fc1c882fa949f16041a488a691eb10f44c348a7920623d235dc5f718aa293c50a469787c20df22adc0e7114d042e59f892d17262eac40c40458216011400f855b11621c6454d88ab0d2e22d461e8b8a8d2f2b6c454868504d6033c22387190d461a5c1f38ad48d2f1aec20d84af0d2d2b6e09383e9089e1c6456ac4c9084e035c69d4a9b84d61a8c0738a0b114e2954510c0bf13ab032c18b455b8e42011400f855b053e20fc05f80c70196033c4ea8801106e20e46218cec93ab1a8c07388a714aa0c5a2adc721003e0a7c2ad88430d5229bc4d2c801059620922adc26b141620e415d8d3c891b0ae44004489856e218a1e4c1250e42123209fc2b9056e200a022c045021734e445640458216011409f88ab05c3111c05880c7019e20245f088a8827f0114058810b0ab2007c35280e7114e0d1c1a9813f04d6031c0678bc5052220244548237089e125c17d815502c104fe07386a5016220ac2c187b50ab209cc1c883c9052207140ef82f301161af4088817310122694227849715b61582022c10b0e3220ac44f88a50ab2007c140813f1106279c45584c905c2111c454826b0d0a09fc02281a1114612244578b4313920b4c18e841d07ce19a45b544898d0a07040d7833513aa1f3a170c4c90d6a) (q (ReplayFast.packedGroup 6 0x36e13584630d4a039c50580db139e2882053c55902160d5405382cd10a211b402d8565161a21820afc49f064e1012053c55906aa23ac236805b0aca2c3449f401b82160a7c37082fd1062210c536846d059e2004049883900361ad415d8828812711b413586a501ce2b541488bc5057608dc3dd82fb0222137453383650415006e41987a510620fa422086e90dd62c342fe84c3099e21043a183dd0a1a121c58c8405003602cc19382bb061a20a2047c3c90ab209ac2ea89d702161b8417e835706a61dac2c0845101b634b405381b90d0609fc65d80b1017e0c7c1f48a4f0692133c26882d9094e2d7c3da810b09da1ba463b85fd131a11cc0af82ff0126023c1ae431f8372248c15d87cb112214a45a089e51241036e13584630d4a039c5058a5b15aa273c06580bf0631029e2c0845104d60a04696876d07d2293c1a4842901ae036c05382d98c9e1b8c2ae40a789a2133c1a483e908a210a43da86e918ee17f405340db8cb619fc5e282d91269029e1a484511976029c4cf827e814f11442c081a1034e2cec464879b014e0c7c06d499f8162294c4b2c935059a21723b6cb7d12451dae1e48763853e27a218fc76b0eda1d943b1831f0ddd0f262ea89d718da26941e4896492eb14cc4ca897492cb1aa42ac826b021625dc4b2846d00b6310c5cb856506aa1a940738a0b139e27b406587a28acb16944cf43c9934a275c2ea8c6d0d5209ac20083570aca06e43418cbb04fe031c05f8977103e1e8c29483c88acb15641ab8353134a07ac35485d50502275c085858108a21ed455d8c7712ee130c5338d2d0aca05d40638d2707d20d2421480d70212010c1ad832314b1159640d880b102e0c8c53d8349099e13442e986ef0ac926963548977134929b614f883c94cf118c5774a5990360b2c42e49a5853e269250ac3e9087e30622eac9dd0d521752131ca4f0b020d2437285628417143c36d85148147022447f826b019602fc3f481d51482270433380fd01c603e407d819f03f6082c43882630e9a028c28a8cc10a2d12362468828940f06e405449e78d4629b24ebc2d513ae12245b249df853e1f7a4ebc6a905aa2c5c35482b7057225dc40143a3874627560d881a7036e1e1a1d1c825037a06ac3c7410b8746042a4d9c1af140d122615d848892970a843fe43a38dc20bf41d149398bca191a35dc3fb01d610ca1d1c3a30542007c3fe84950d7524be3f082b70fc924ae0db81a700291de664b887103f50e8e150801f13b50cae3bc832a85b7149c2a7406387460b6a00fc063003e1df6440877b853222da3b0c335144a33c420e4721817e032c3cc4393819a266a031c063115a007c14c8876861f19d413f41898bee2fca093c271017e09fa031c393003e049c03188690e4222d40c488ab0e2628cc16e888305720c3a390c0630eb1060e2c485b480c7049c1c9801f0efa062414c872110fe1aa453788050572018c0c144bf8d0a32320c4c685019e117c1f9841d08361d841d68133097e11dc3bd892b0cd609b4137844508660b4418b80e507a206141a989ab0ace31f20b3c0cf02ce06241fb88f4877f0a641df492b82ce06223bdc00b0ef523d613f81b91a211d860678113021a00ec027816701c21d823dfcbc917d9049e00f812710aa21ca093c7bf003e23d40934927818e3184613808a91eb1c6466188e3853221fa453c1b110b1215614c88a8903315e45384403889e162420147bf8eb21df614c877c8f6b0ef41dd86ec8f2b06d4651477d803e0efa3bdc0bf07f60384087805b11a11d8613783148e6b20a415b8824878f17dc1e3471d889a1cd235dc6a90e421b42359c84b059a22d22adc0bf01961e3a278c9b300620dea274c1af13ad11163358c9c839b073453943bf859a211a1cec02b06850e4e00f832599920b8614f829b10d10b6e1d3853e82bb15bc2b48191176d04960d0853c817721741918850815307040d7878e80c70b5c16a8866808b3224018841c803f007c022811f05b501160228063123102061b4835280c7011445b892f0fb6007c39982db04d602a44118163092e02ec027805500b6018c4768081089e13c4261815d124a0fa41a48407155602c43ca40bb808a24bc00f82db0152208c24b88b702c6113c6218c690176277c2cd859d12821cd447640bb808a0b6c00f8c43125e02a44118497089e02ec49283e914ce011416d801f188631a449780a91046125c13588b70e66044c613827f030a19fc341809f128624dc1018c2f15ca23b205dc6a5077d02a6135844f0fb60a0407a8125018e0b3c5058943124a1254170804f00aa016c47680a9010324f435181dd00de2f14687808081530fa41a48429084a101c20281410152006c5ff80bb0ec21daa170c0c704d61f6c6218113184e31a40b9808b04fe076432d81fb10260a3a16dc0451521057635280e7141610cc0588cc68103037c3cc4045803e0114040811f84d6059c6218188810302044568719008a007c454844f023e2a6c1c9411f810222b4454844f008a007c458811f00b6228c1a9815d11561a942ad415d8e322b6a08fc081115a09ac022801f1886047c32d86a5197622ac3e781a705c209fa08fc01f008a310c04088b1115a22a4227871904d61ed41df83551156132452788a3073a271c3be871d116502061358045003e020401d804f00aa059c0ae86a31536) (ReplayFast.packedGroup 6 0x1742189c6ab10b9099e26686a91209042e189853c81b706844e440898036022440a82cb10ad022600d87f10112042c14f8b731222245c06d8856831f169437240db8d5220dc45f88ef0d121c6c37082fd053221cc06d8bc3122a09443748a110d56124c2f985c70ba61e240c783dd0b4a19020c7c7710e361a2437485f3121a20dc0d8887311be0d441338913031e0adc44742678c661bca0c7c71b18ee063c3da826703a5278e166891693af0b3443048858b4a191238ac00b00061e7a044c01b01120b54442401b8d12006a044c08902171a2437082fd003e042c3f846e580b6278a17fc26b19a9022616b82d505a61a2438d829f13ae1fc441b8911111e21cc48b808904e6279c48689130a361c542bc891505fe237c22483490dca293a56ac3350d02168c0dc8553177e199c33685291a152ae6339852d0d912ace5a489c09537178c2a64a8d81a6030c4174a838b6229fe290855c94e702741f24a718bd2191a364c6c9176529b60cf820911e9299e1f7842494b3149c6324393866a168c4e88393177d27ce2d2887113e5294e0ef828c94730cf40668418946700c418a42ff88da016c04489e705fd1b96372855c831f0aa43da8c77031d28860668014942b033466549f980b6013c64447158e2a30b24f6c0d301861e7a4f2c0cb038209fa4d9c3231595082e2c0857911c900e60db820a806f00e401b8560934b02bc33480f6933f174c29c476f9246039c3fe45c18d461dba0cec5c1033a14c24c8c46106a5260600480130ea50f2634483c8921706a4485497b8d46340a0b3c68502cd233635188cc80df09cc03749758d3e334a3e3c59d0f8d08be346822e92d3113c582490b84ea31ba47ec151151923d613a8c5e84bf199c12f4779990e1de2326c68511e908a632682288ec31c5c58643c78d220f1a0c4c69103111476340876086270c4c28e48fb8d46343a3c2c0030f0923362cb8bda91931a14685444d889a338a037cc8700dd21b634a8ca88c67166c319475d8d4a2fea23ac1eb08e91a66001875c839b1a640e6482d801a27e214ac6a30529209e3518ca08f9b19ac58847c788ca2a0a199c59d066503a613b80e88f771a5450a43d188d60f4234bc0590d2d1ed634a8a728f2f1a7c485476d8b2e23ea3b5c27516791c4e3898a328ec705ec60746bb8d4a1aea3a1c6831365138634e84e0852f1a7c14b46ed8d3e2602371c69b15bd179e34d8b708763179c612439d87620e72119c23319d11b1e13587968cb301540fd4609807a03b4045456588da15922fec0cb017e1fa22f0c2430115175606b8aaa8acb016c132455b856e217a268c29f108512ae3528a38891b171c31e408f86922a64047447391e60ef41dd8be887930a8400d41198b4a21c41df81d903f903a60748119015d0efe2d2887118a2022a1b2c1d503f90c7e6018c9e80371c6c00d426582ea031c089401b8036099217fc3550ac9099613283bf11c5099614c86a9108e0b2c4bb8804824b0a6443640a985321f8a051c2fd05c2209a049c0550225023e28d8b3704ca196200dc5d513ae042c370840105fa09ac00d808f0126036c05186a303ba2b541478293192e037c12f80410be608ec3dd82fb0116015467286190d8e0e641ff84eb0cf219fc3a680a911d61aa437440a988da2aca051c1250619024e4eb85d50036023c135810b0dc20bf4051829f106220fc351852515aa024c06580bf05fe1e3c0548b3d03c2319a049c6a30d0609ac049827f03c633ac50340a381461d8a117c573068e10a2051c9d70baa006c047826b02161b8417e86a9053e29b4418883f0d462b54051809303c60a3c117823b138a21041ee859912f61902049c46d0f76043408980e30d79023e135810b0dc20bf41ab829f01261a0c04780db03720d4413f80c7162620744c8830d92760b66166885e811f1a0c1ab826b0dc20bf441f86a305b2210c15d82ff04fe023c50342ff8a4a1a8c13580cb017e02a43c781e118bd0b6635486a30d060d5c13586e105fa028c13f8a0701be2f141488d2503c60bec15289770919028e06389771001024e135810b0dc20bf405180db05b2024c35181dd15aa0a3c1498c9701be097c020823b09120bea049c45104d61f3447e88cd1262247c49d83230b1219fc167809310390b6617e86e10216036c13586a9024a1a8c0ee8ad50526037c12f8ab90081097e32f866d0a5a32ec3a941258d5225dc053c81d0596217a051c451053e09ac08587a5105a20cc41f883d064616244d288430cfe0b3c40080931072118c0738a0b14aa156a049c3e9135e101405880b90166127c248827f0a3a0492047c0df178a0a4469281e305f5006e13585d513ae042c370840105fa15641e4808f053e006c341809301b606e465d835504fe02fc05182bb04be222435a80a684bf11b402d85a30f8d029e5868974814723ac3f481d5131d024e2ac86e11062210c0498355057620a405186b5161a2102051c46d0e8617841ee859f09562f944b4837d0c8e18f402b860904bd006e08586e105fa006c06d80a70d6a028c16682bb1091028e35a85590dc2036c1aa826b0fae24d449188eb11361104236805b1886159449f85f7164e1bb40e284c30146044c0be806f0cb632ec13f820b834e1fa2051c46d00b615943a68c430fae100405880cb14fe1f1c3f48487034e213c5d78d330145))) (q (q (ReplayFast.packedGroup 6 0x34001800b0e2a03d4097801b0f811c5600682a10e2904be23480cf025d1ee647f87ac882b016c07387b9137605b2208c411082a044a41fc72f147902b624a80ac8c07173c24d86d485b30b642e58a110daa12643b28602903b06a44e6410182da04044dd47f988d62f023dcc46515611e5e1f0807f0b4a191462b8a428d9b1c9454b4565809e31ca2adc1d516bd122e1f9845f083502b62e78c34814f02b445880a7053221ea186c27113510b66356848b0d990ace3338c8484cb1c3c580419d89422c62053c0a7015b0afc42f40a791620acc494819d05421fe416c80a701ce2642053c8b105b22ce449880ad12260a843fc82b31252247c22083e9061a099423688e70646101425080a684cb02b4489891f088222c416c8b390e4e24c415087f9033a0acc494826b12ea01542ad826511ce30ac40e455b85421fe402a891f08820d54393856507be20741bb84a1158512f605f8abc85b30b6445882a10ff2067434f826b097a031c13f8a99156a29fa25ec55b127620744588727015a244c5808896815b0674458826b0d0a0b6414f80ad107d0c3618688b0833b1e5c49e82b3125222c43fc819d011211a408f830c833b06743fc80df017e24f41598929116209ac34182a9156a19a43dc8469196612f23dcc01b1225067649e88b1033a0f24489419d91620674342826b14fe09fa3cbc2a111610ace45884ed05661b84344801f15050ace49e88b105660c3614f883e85670c344898685116209ac16c80ad815a09fc0cec0cf150502b60358685037206c40d381b70f720fdc16886ed0f2e02b40ce82b2861b0c34458873310be0adc16588971602207255ac26b001e037c5a282909533031c54c81a7036e1ee253fca7f10bd196613a81d50cb225d254cc0df04ee30ec4ba4a8385421fe253fc1bd03561ee2523c5d70bc600222c3c5cf0b0e14e2099c69b0265268e22086e4933f016c2ce81fe8f9b1494523454380b6117c35280e71862273c4d1810e886b166c3e689e687e30fec0708434861f1a1419e81c1061e22f21f7cc89083a00142a1432187e20fbc5ae8321133d29b613880c30c9928163608c7f0e0502ae07c80ab1799272e19b832f139526f63608bba87270e4c2d18bc1144606a418b498b90961a4e15087e0884f1a4c21349398cee0f9c54c829291bb09d4536442d885a0d4204dc09b06f116be15c88088adf09bc3e74543804a04f225ec27f021a043c0e0817d00c11216107819e8903006c3f843db8d3e2c421ebc6cf0da20e9c5418386873b17d453f42df98f622f2154c26b140908d605a812a832725b43718193041b0abc11a820c84470b7c15482230dd10e6e34d88dc86d71c3c45a402d805a030c100c7cf0356212a0f7c49b03db1c9436841c383aa20b20aec5a11271052e2cd89bc82471a6c091413d996e043a097c03d1725048e2b785730c1616ba04fc1db19b5025e43b82991159023e34d815c80d70344342826b0d3e12f413f8c8705720b3c1658097083e10641f3866f07e60fdc1fa843b013e04bc0ca81910fde0a4c4c58103189a048c1a8806b0736179c597885f10c62174424885910a21abc047412f81a209ac342827f0d3e321c25e8097083e0fdc04f8419097e0fd416582b90582070c0118029030e048e68c81230211027e0e0813c812f1a7c1358c8701a21a1413f84bd012e06bc2a18a3307ee2b7204bc0d104d61a1413f803105960b3c34f8c87097a0b040f7832f073a070c5198b59013e12fc074841b19ce022c22e846b06de119c1b5809703ba07b41ed80a5025e2664242828700222ad42404097852608040a58096873b0cbc34f826b190e0344342827f001e06540c883d705f21fbc14983f3081e318407841ef81a209ac342827f00620b2c15c869f190e12f4160839d06860e341d481ef013e070c0ca82f714ca061a56ec41f15ba336433c413d835e0c62091c1230279277e1358cb8897b12f425a82c1090e0ae4165884b1a0e2bdc43143d7942e2cd21b6ca25035e070418b4187830e20ac15187e6830f0a844ef41338d822f9a04fc0d105821a7c135868516b22c3c13f82cf025a04cc53283d7097e06dc0d3841b083e21ac4cc80e901d6061c238809f01320db41978201050e07741ed8481090a2ad400844858d861212240c7510b7d0f6e272848107320f6a0f7c69f04d604f409182cb05220a4c64387ef0322070c0f681ef01492e5e0dc85a1040506560c88195051d2df60be816d003d180634683490b02158203cc3bd00f2180216dc5dd05b52dc62e7891095cf16940da833515cd178661f85e103f92dae3968a96953727c454d4b6583ba2fda5afc1a903f92d565208786920f1ae44834b418a522e040d1499189b6264259ec1b1167a322a438c87104a22cf60058003001a1e1a025c04b036600ca59cc67f127524c63418930966f19fc49149918cc2196c4c8415b816a056a521c3e11485264621c899108652c9e02c8378962f130c3dd44d38282134a588c2f5051d2c3e1358c86961b297c4a14b0b8e721392582c49716312b962f98b0a87b714c433c439b87360f6a56fc00f033619e423f83fe94e30fac20343db8022260212ac3db04aa29c256dc3bb0f85174647985d09187021c07848bf96022a3a3e1c3b917de23ca372c68d17dd18ce3418a128ba3230c3e1898c899b114c5d34493893a) (ReplayFast.packedGroup 6 0x13ee27d801e87b30f6400f44b18962007a25cc4b9003d12de25b801e87a70f4c00f473d8e7a007a25ac4b5003d05d60ba801e82ef05dc00f44f789ee007a3a4c749003d1406280801e88d311a400f44b38966007a39cc739003d1d063a0801e8e8f1d1c00f446788ce007a588c3b317bd1eae33d85eb0f552c3e2278b8695c7004c00880090ee92b660b287ec8dcb1b944794ad78e462e0a56ac681036a1f32567c2a10fd92b0e2c48b06957b125455cc725170d21b62c8886c8e230eec1de86a90e221b9a2bdc3b9076e15ec5834ab5884a2ac632a883a925b0eec1dc84470849243e48288ad8e1e099a0b2c45702ca1ccc5b0489384a2214a43bc3c911dd21b622c8b8890b7112460c46258b060ef41db82410e62189241dc3b9077a15723fac33508d621b2195c65b1811007e00f883b10b60a7c558401f803e2e5207fc24f0486022a00fcab5003d025e0b681d901fe26ea00fc7f510ee24b404b885b0d9622b400f8d07036209ac4ba807d00aa070c195890f09421b4435782b711252ad615f885a945328a40414097812e216a3fac7f510b60a845584097857e025a558c2bf1159246e06f86ec90ef1a2c346868f123621dc13580e70b812a8e2d28c52951b1a14067827e9177084410f453b84ee33aa251c26f034e09fa195c685151a09fa00ec5850e461b3c32785390a761b5425188bb003a12841954a9f83c2067a54cc5a3147d024e0bd8092952b13841a8489784d626ec3b1816d05ce2a54084459d8b3a016c44b491392ae244c02d83508aff15fc1a48c8295072e044f84a7f8a520c6a538c5ab0a561c0a532c3530cf1098625086d4846308c4130436d86da030c28e4a5781fa2f1252ac69f0295279613589e4947b117c5054a3b8a561c02496cb3f125928de02a81108db71b6c1854a3585ce1ef21c9c46b072528ce29685a704ea19e22a1c543010a30c2514c43500aa0b9a512c2e706150c1e18388d91433038c14649f78bee15f41a48c010f2d25ce0ee897293e71a6420ac0e30115095e12b87088007000c20a4101800604024f3c00316f9272e00189ca939b000c53249c7800628ca1c9c0030725178600185e0936f000c56a4981800626024a9c00312a526a600189f2877f000c1df46c980061b2208cc0030231097e001825e8a3b000c28e49278006249a25fc003097d24ee001893a933f000c4e3486b800621aa14ac00305290f0e00183c282db000c0b6499b800633f2489c0031225225e0018896911b000c44648c9800623224c8c00315ad16de00185b691b3000c46c49838006301a46ac00311a91eb600187ac92f7000c51d475380061d4a13cc00304f10c5600183148637000c18d439580060e521cbc003072d0c6600183188717000c1c548d180062342173c00305cd204e00188128fdf000c3f742ef80060bba3dec0030f79091600182448eff000c3bf425d80060972478c003145121b6001899a8117000c045480d96e22452363c003101a1b1c34f875287c316941f08b268f2f0d242c085f710da035c38b88f103110bb630782ed0e0d15662ac87968297156455a40a78296029a047c08f014d027e04f80a68f9b1f3405341338266029a091c123014d25ce4cf80a6886b10d4053436d86da029a0c9c193014d0e6e1cd80a692db15645a6495796ca029a4a9cab9014d251e64c80a6845f08bc053425f84be029a2e0c5c1014d25164f380a6927b2c4c053451d8a3a029a49dcd1d014d02062ac8080881b103405349319656029a494ca55014d23ee47d80a6852b0a540534827904e029a1e1c3c3014d013602680a6923f260c05346f38de6029a489cce5014d0ba62ac82e891ff341405346e38dc6029a473c973014d179e2f380a6919b255c05348b1936e029a3b6c76d014d1f1e3e380a6912f25ec053488d919a029a020c041014d0cce19980a68ed71dac05343118ab20c4243dcad9014d13ce27980a68b6f16dc05345718ae2029a42fcc4b014d20be5d480a68fb72c7c05347d796da029a3e2ca19014d189e31380a68bdf17bc05347b9983e029a3d8caa3014d1eb644680a68f572d4c05347a796fe029a3abcae3014d1c5652b80a68d4725b405346a193ee029a34dcacf014d186e54f80a68c2f28940534615946a029a308ca37014d078e0f180a683b7076c05345678ace029a0ebc1d7014d07860f080a6869f0d3c053460d8c1a029a305c615014d181630880a68b5b1814053452d8a5a029a0eec1dd014d16ae34d80a68b531a84053459b8b36029a2cbc597014d16762ce80a68b4f1a8c05345958b2a029a2ccc599014d079e2ac81e68b27156430b41e98ab207a22b9c573014d15b62b680a68ad315a405345318ab2251a295c60b014d14962ac87568723156429843558a56029a1a9c525014d0a962ac8354852f156430d424d8ab216a2097c5590b4d02162ac83528107254c053407b8b26029a01fc5590b5900ee2ac85aa8037123c5384003800600fc01d807b0536006a03dc945000500f624a8aac801b06fc2938c408017173c31040038f5a021400582a500061a7c041800d05f623fa00dc7a7049a1eaa006c2bf0f55000e3d680030d8e321a005c7ad010a020c03d87b1001600f401f839080171eb401e803f010601ec04287b1052e1f6c006800300161a943e287b905a60b8c3e782bb0fae006c389882e8037)) (q (ReplayFast.packedGroup 6 0x1a042c68581120203641a887b080bb09c402e413380162b8448283bb077a324a02ec26f0ee9002e570800b00ba1d0446840d987e604cc1a98a8280bb002c5ae89090e7a240434288a50e1a0e141c1838100ee01d403983bd076e011c3e4836d118218843c982410b8e20cc45681b91362236a023cae1120a0ef41db85cf0b0a1882005c04711f201742ba851d0b1616242bc89011066236c1ee800b0b5a224c322400b81b20f74233868500160cbc3228871049213640a489cb06fd0cbe06c83dd08ce1a14005860d02920dfc4e5847708fe13644d486c88293119c005805906c6022c20b814915c612c428b40d987ba119c005869706ea0df419780d90c1a16b404584d915c5036632281f30ad9017600580e113220174480800b01c2011c47c8ae107760ee4479869b087611a4233842d0fda236c46782f1106610ac48780d91212255c437469b91e6002c070804711f21a6c46d87bf15a91fe60bf810c8d370174480800b01c2011c47c83dd063e242426f87110d36091442947118a3620ea133c44b15c20eec1dc842b121e035c06c890916ee21ba02ecae1120a011c47c83bd076e173c13340478016011c480851d01c2267446d805d0e2223cc1528a73114a2ad4312844b10661fe43f6471195c2241426d8711121126764ce8a1b837e214a4cec0e10d020e141c1838100ee01d4039886d089217444c8c31f09b62422456c681070a0e0c1c0807700ea01cc0dc886d089211642e889910fd921b657089050e460ef41dc83b70f260d6453c8620808f002c436804711b521b63408467066a167c50e841715c612c44ce8aa6882f11dc23f8416808f002c02388330b220d5c070831f1212136c479835108922ad43d8431f95c2243a178c3b9076e21b2070c38507060e0403b807500e61a243468b391211011e00580e10b42011a070c3570876116c21688ad11e5011e0dc8357077a0ee44bd80d3019e030c18f8775038a075c34585810ac5002e1dc83b70016011c59382f10d022d9446d80e114362b8c1fa84a90a221b2420b841b063a25541ac81af0aea2b5c2c0883303ae07fa50dc00b16ca236c5708ab111a32d3448440e191b60e141c1838100ee01d4039844908b217443f683f311a2286c4c880e116db06bc3ba4ab1973e16ac34e8ab096cb0bc4340800b008e2c9c1ee83350b3e143450e84a915c52d765708b4d8d12243a56bc5830b22017446d42f191f20bc43dfc5790a361a2c41d42f195c224140058047164e1efc2cc83dd0a1a007c2548ae3155e17bc2d6881311e61c1c34682f08f7f002c0238b27070a0e0c1c0807700ea01cc3df86870d121a3448485d1173e14ac2708ae28f7f236c47c804700161a145708b27070a0e0c1c0807700ea01cc56b85d10b521efc2548ae3173e2cae48789088f7f0fcc3df4b2787b212c42864ad7808e162456ac4490d0a2b841dd83b9076e1094487835907ce2b5c484404780162b841dd83b9076e10ec22d846908ce23cc3f688db06a21a3445688f90b12233c215890f06ba0364484804710de255c41948cf8b122ad2456cb4d0d1a2b8448287b105e322b4484400b95c22414480800b05e2233c39188f30a3a0ef41db8a73114a1e4c31088c10b8e09044298833037e2b542a78ab50b46112446d4ad7863a2d9202ec59500b929ce15f8852919f23e457089051202173c56b851d86da161447c436d8afa15d402e858d11b50176233836d066a185c28e837b06ea06e40e080cf00b90bc65708905077a0edc34088f90b9e1614133c7230c41002e342890115c22414391800b0d0e1a74133890880172b8448289010e46116c1f9838507060e0403b807500e625f45b08a73010a002c3e482f1066a12c4254841d15c6034c06185270eea09bc0d788cf0b761552005cae1120a0ef41db800a94e724045b08b2b114a116c1f9834f11b62c9c4848b65063a2d7453987ec96cb107420b80d3018612c4254877515c609bc0994a7382fe033c288801f022612c45394b2795c2241439183bb077a1aa45934b2b88b62caa5b0c57d0b1a0d3c46d4b5f8a2202842864b5d87720edc22c835896a70fa42208424969b160455a4b2b853e0a641508b2a968b2c4c4774ab58d2a0eec1dc8ab4967f0f743234ab191e61604224869507762ac412b4b3989b61742567cacf11492cd62288b2f87720edc5614b2b90de20cc08f87ec964f1a243734b1f89b62bba589c3bb0772268a570c2cd10a52b662358ad908cd1a462438b8684c71a44131401d8b9e0072527c691149d27de34889f684471ad41114a9b8d5e28b242dc69510b5279e1c68a9a84af1a5460c417b82f6095a176c73f05d91d4603f89e68e97168457044ed89da1d2a3a7c4ed0e9d11be276846e830b13b40c2447189da11c228ac4ed0ea1139e27684e689cb13b4272401f8a2a007a287c50f003d144e289801e8a23144400f450d8a1a007a28bc517003d05f60be801e8303060400f416b82d6007a0b7c16f003d05c60b8801e89ab135400f44ad895a007a283c507003d12a6254801e8a07140c00f417f82fe007a22dc45b003d118e231801e88c3118400f446d88da007a282c505003d13fe27f801e8a13142400f43e387c6007a1efc3df003d0f761ee801e89fb13f400f44f989f2007a26ec4dd003d137e26f801e89b3136400f44d789ae007a26dc4db003d) (ReplayFast.packedGroup 6 0x23e400588ef07720edc04d8ac311b5026e04d800b11de2b8418f89048137036404d825302ca236a129c05d11f2002c59788ee8137094c06c805d11f2013400588ef0c961a2404d890911b614ac2c48323091a14e2129c05d11f2002c47783b9076e15d42cc8b0711b503661dc83b7063a036412985750b322e72129c05d009a002c199833f188a0db41b18645078611b43f682a1114a094c42943c3801623bc1dd83b906fa0d3c372436395c2241429585b906c50db60268ae1120a18f447385ad06c72424571870f0d5211cc26a83f90b520d3c1b0c461085d0cce02e88f9009a002c4778ae1120a0eb41d7863d0c8e14ac30689090e1e1aa42398b3511b6118428b88f10a190cbe3918046863f2af41ee409b8b3201341c28383070201dc03a80730d121a3434789090ba221bc295834f0bde13843e28ae30fde0f5404d83aa81c3166400588ef070a0e0c1c0807700ea01cc220844f01c217420b2c0d907ba166400588ef07761f0c1a7846106e903861a7846107ba0dd202ec35300ba236c34181651066038443785a704d60c7c480807b065e099c1998a1d0a9a178c57183fd0cf21b0c5ae89088667017446d81651066164400588ef08a20ee41db8ca4865f1a0c0058553142600bc2ef431f8b221a0c00588ef08a22b8448283b9076e1c8c1ac8b83063a214c2e38ba481c3017446d816510661644341800b11de11441a983b9076e1a3c18f82f101c224243f685ab15b60d6423184db063a2b14133855310da01ec480426783822db20b2c05d11b61a0c00588ef08a20d4c02685970372284c2a78553005e0aa4437831f02662424480852b0f622a54523405d84ce20cc02e87ed054222942ca838507060e0403b807500e605942e885a9069e18442db81d710de0384230831f12121a8426d842f07f20fec18c833315c50c7e347831e84cf2b84468838500e601dc03a8381070601743f681650ba20d3c2d481eb001623bc15088a508a616545708905077a0edc45886a112021c8c2c78abd0c42118426d85c7085e2eb41fc833115c505960058b4480bb002c47783bb077201744d188f2829306e4093405d801623bc2ca834f0c220d4c3ed823900ba023c23284dd01161af41ef837c81c3002c477808f95c2241424a8725161d0176232834f15c2241400588ef07760edc43d80e501161af41be83df092a113c39284ee809b0e141c1838100ee01d4039804d00ba1f22026c00b11de013422780e10e7a2404386804680bb002c477804d089e038439e8901011e229422888db10a601742d185950c4a20ca02ec00b11de013422780e10e7a24041c2807300ee01d41c083830882174422888db08a61fb421d870d077a0edc0df805d067201442a8837b0b8e2d84310405d8d060e14039807700ea0e041c1800b11de013422085d101c21a7421d84530fda113c26d8ac500ba1dd45a0874281c3023c452800b10ee2422047c00b11de0134227845111b60384570808e809b2b8413380d9009a023e3a08b2a809b099c4528ae10e1a059446d80d9029224043a6804d10de0e14039807700ea0e041c1800b11de2c4c2e884db05421fb423680470f920ef41dc8683011e15f414d8563106607144c7408f8d3a0d3c1e1859506a61a84217808f0c4e153c2a983f9075e004a026c00b11de0a843f683bb0f861a7c1c2807300ee0e041c18075008e1f241de83b901ce01342be8c011789099e0b288db15c2241400588ef157a0386345838500e601dc03a838107061a342e8834f0d1e21bc344890908c203843a08aef159d05961c28383070201dc03a807301b2059434386890d161a3434780e112121744437874104d6229415087ed08c6039c5628a0b12520906065877482cb036400588ef070a0e0c1c0807700ea01cc59a87c90292240450d813282932b8439e8b2a82671a0c2c6886c81b32b84482800b157a23ba005c00b15c224141c28383070201dc03a80730e4a036432486890d1e2424437806b14de1e8206cc00b07720edc06c88f9065e197c0a488db08aa1624652813282930cbc32f80d911f22b84482800b0e4a0904479844702920cdc1b6852d0eea0d843f6816504ce22921b0c00b08d61a444bc4241865e197c120832f01b223e4570890500161c94023890106da117432f836312a50cbe06c88f915c224140058725065e011c480432f870a01cc03b807507020e0c0058361088e17441f9832f08aa236c22b87ed0876036447c8685019e106c1b683638b520d3c2f78a4b13950d8619780d911f22b84482800b0e4a0d842ba858b0b1215e441988db06c62e1c342800b15c22414243849b10220344160841b15b222921b1c3370cd20fdc1fa8319139616b44a343618d0a0cbc18e80d911f22b84482800b0e4a0eec1de83b9076e0db4649835909de242446d8487093614ac2cc88cd10221f6c1b080d111e6106c1f3892c865f002c0a488db08aa105a0a4c32f0d0a0522197c4250fda0d8c19744258016115c20bc68502650db62bc871086c7002c5708905090e126c6268810865f2b844828ab90015036634080d9048304cc0a4c00b070a0e0c1c0807700ea01cc21d844708ae174467a87ec82672b84482800b0e4a0eec1dc83b709de121c24d881101a2107c1f383f3084a23ca06cc00b07720edc18e8335067a236c22a8133121201741ac833511b6))))) (q (q (q (ReplayFast.packedGroup 6 0x2c3434280cf04fe09b444e8073126e1abc09d859b138a250209dc073019e1a1413f826d113a1abc25f812704de1e641e8804f0bbe021409d81ef151d04ee234841b07de044c27e844480e71a0c0dc814900e62464067897b04fe11a4136826f113a1e64187833d009e228401986dd0276250c366882280e705240dc8683080201cc52f89430982250428489e50f3214a44f5805b142513060398401098205240dc868304921e642948a1300b62a8c4f582590ef909260dc8683000e013c2b289e503fe09240f444c1961a06e4341859709820d4c0a483bb09de284c2b281dd1102246428489410532096445b45099102142444e82b50ef5142626c886489df0d4c0eb8a990f31136639182cb1602208a039c683029206e42d080730f321ebc136889d14be250c57888be80e7168c47684510b42250434181b904de09fc0638073161913060a481b90d06033c13f867504de288c3cc44a5817e037c44b40e981be02f461d80e9011511fe23f8a3482931a0c0a4448d818a02f43cc448b8cfa12cc36f447f84ea09dc3cc41898bee2f540c488f70ac511ce44680df126111762c08be288af05dc04543a98a9a0ea431e404d88c2013221fc6a90e1e1b440f7848707c62bec289442f82ea044a1afc4d706bd10b61af87b909c901361ee84db04820bb4026801e885709ac4f044258b4a096455744178986136c39984551309102622487190992293a190c51b0642131412b43ad90ae278c15f83ad11510f561a8856887871a0c0df87a6875b0eb41e185c707aa203434181bf0f9a31221eac3ad07aa31241ebc1b103ba166c12881fc875b0eb448a82cb102a0adc44783d504d61abc1e185c7053e0a8441b87f10362063c46f83d703de1fc40c7826b07b20f8c4ba891901121a0c3a589e506810f5e2c082510fe21a2c0ae8643122202242f9851b123225d402a8b9a875b0b2c40a82b7111e0f5413586af0786171c30e880d0d0606fc14f82a104fe20dc3f880cb017e1f040ea8b0316f6263c1098341103a0eb41d4810712aa07bc28b43d590e60afc42a43d38e1e1ba21e1c9e3056e223c35782bf12b222a20c0c2450c8505c60b8818101150ef62d3853a87770d4c0dc86830b2e263c5158a1286fb0f741be43b987c6142451243b78b4a2cfa1c3c8710c890e160678685008a044c60a8a888707120c27343818d022964524436d87ea12a4465436384d6169c33c435f8b5628ea1aec4b109522d1a19fc48b12f204f200ec3e9087e101a005c00b00390b6600582d88643002c190433380160f5a198c00b12b9042e005810a865f002c3b3431f80162632178c00b070d0ace00584a484cf002c3b2422d80161e220f3c00b0ebd04e600587828267002c3ad40e18322079a06cc93d03ba29841a840d5963226bc24b831d08da026e1ef8376811f16845da40778542212a03ac0c705961a4c5cc407381621c8c00383570a521a0c0dc84011426165c042800f01aa25a459184a1171e04fc404880707921abc41186cf0b8e2dec18e89af081234dc1f3869d09b6118c2174047856a0afc023405d83722682023c725092a2bda005c00b11de023c02e868b001623bc1dd83b9008e2d4c479404d82e2022a023c05d0d162b8402384db1655011e02e804711b6021402688a500e620cc17882b30fda21bc2318aee80e70e14039807707020e0c03a800b11de017434584510af61f242c083bd077206e409989011802308a026c05d070a01cc03b8381070601d400588ef0d16011c46d84510af61f243418581010a0134570890507720edc39382a10fda118c5778431088a20ec1ae809b0c9e010c05589770a22044c09c8810808f0174345838507060e0403b807500e60ef41dc80d910de03843e4826714e6229418f890900ba002c15087ed1066016c06c804708c2013457086830372168c4c78203045a07a4493826f0a522e042a9833106be1304286431f801621da159c05d0d160ef41dc82678b0630720b2c46100b605fc088830b01ca236206cc461009a09ac35286bb01b220cc0b287ed05422294120825391aa0b9c60d424187be060400f41658d4a09ac0738a0b139e090206cc4610d761a9402e804d00160e141c1838100ee01d403980d901c21f243418165114a0a8443b86250fda242448089e501ce0f745cf859f0a1a2c4441a416595c2241400588ef0d060ad444586af070a01cc03b807507020e0c16087a1094201345808aa50da61c8c48485c712020bac2cf82b30a9d03863df805c81b3214c0d581bd0ee9011e2308047013701743458ae1121e242434e842f07f62cf4133883311f2162c388404788c201743458ae1008e10bc34e8b2a808f026c4378461088a10c40268ae1001623bc339866107ce0fe4055801f0a220f741e984871202130402384530fda031c13f404780ba15f457089050e46002c477838507060e0403b807500e6011c3e4829b080a2e0c419831d0b8e329a04dc46115c2241400588ef070a0e0c1c0807700ea01cc35286bb15de10bc3f686610542229416082b50bbe1e8444580d509421abc017802119ee0ddc1ee890080bb2b84482805d11f2026c1978900815702ac13f409b80ba013400588ef070a0e0c1c0807700ea01cc04d843b0882113c22885d111b60d3c2cc83dd01c20df462283ad075e143428b863d0c8e13743bf409b80ba) (q (ReplayFast.packedGroup 6 0x1c344cf8aa306e21d0439d8447015a100450a80c90b220a543cd86030f4502b605880cb0f3600543f480ad0f810dc621182a507ca1e62184ca0308ba044201ac0c500821a2c032830703b2109c0b681d5038a09ac1ab8581089206dc01a80d714060444623805503ee1e6417387bd0182246465e8079126d06de22483490b021a2c5d040c580821a2c032830703b2109c0e2847f036e035c07180fb11b2080c2ba80c5069211245d040c5860e07640db80e301160194213828b01be11fc0ea81c500820c2406680c48613108c1528315072e0e541c5878107c22dbc4cf8c630f350316032830703b2109c0db80fb01c62364101857502da022c06f804108fe108c15286e103aa071406288df0f822a8c1f240c581be035c34580b101ea11045d08a0f1a8a2c642618747090e143c1ef87810a8a031418441b780ca0c1c0ec816d03aa0444623805b036e12943c041b7860e07640b6806502220154173805b08fe1b84020842703aa1c34135844906e210243a481b713ee164448a447f8dc211fc032830703b2109c0b681d504d6010424981111852037c073808b054a23843e5869707cb00bc1bb83e507bd124e02d805504a6238223fc6e10082019418381d9084e05b40ea81c504d60d5c23f8111188e01540fb82e704a61ef43e58d150cce196c0608817142624345d589230e8a040223fc0410b020d5c3458065060e076421380b102da07540e2870d01ea037c07180e701f6236404587cb1a2a080c066802f004e205c48688c508a218ec097892116c617dc2a2855f0dae1b6428c8554884f05b4049841502190c1e135830703f6015417387bd051a03ec54944138992109a1b8c4090e8d0c260ce8bdc858b342465e418988de041e06680851862104a080c92103122492032c04102021c341358309060a3354083805b08d611b462983711546168c0fd81c503aa0f944ba8a030d3e1cec38480d701be03f4032847f0926248448e883f12450196162806510ba1f0400a883f0fd1124e345847f165a130c023827f126a24fc32e8b1b18a911fe48a8911102a180c48b43e5858613b20c4cc5b1239041e135830519aa0c24020868b08761c34083840108de1d0426c8747036e23a447688eb11c215f43548cf7031212845ee82c510a106de66a80410d160f940db8abf0942323c020868b069227dc555881f01ae26ec14889c10d3219a40748014836f09ec492894111ae1eec1a484930b96099c555878d09a5041e135830519aa0c240208101087603d4083847f01be038c08181fb040607140ec81d5036e04bc0458b290e8a18ec38481bb00ca019c2a2854110a21ed420489368a832fac492447f84d60c1466a83090082150423784d90e8e11fa2a0c26b14060c144e08cd5008211a444b80cd082703040dd426391d2239462d88ec83771f2c3c084090f31041e18481bb0406040c0838896837709ac1828cd5020201042d0854103760a44146847f162a07dc3a38109082611ba0ddc5410b4209ac1828cd50612040421d870d0082037c071810301fa07ec40e81c503b20a2c0dd88df122a11bc48687410afe098c48c41bb88d21a040dd84110aaa167436d866d0a4e13b42c9870a8b3b11dc27241bb8d0206ec435454581ae1a2c3b788eb0692180432a84288a831684135830519aa0c24020870d0b8e1b642a2854108fe038c08180fd03f607140ec828b12da167423484ed0b5a19bc35386c10d86231c3678b748b5b19e438583f509c9167648b88df122a24342bf86ce88ff335421d870d14060a3427681c508d2246448b88df122a2434354826384c61d821f2c93f128623ac4fb8922852b245c06687e8836f1364236812e808316742d381dd052a28a402081fb0c2a025c02780550f5a0b9c33a86630cee09dc13a88ff0f360e5c3c083950716035c07180e701f6040c50f83e5011627e4224809f0f8211fc275832307d210146a285ac80830a5451481dd0b4e16dc03f826b128a12940d381b709560bac1cb831b0c3201022dbc26b0f590e96397871912810b7e0fd809700aa28920ddc68103760cf416f43a1874a0e841ac45b582fa16ce0b7808a8b5f0fdc18c45ad890e143a2d4c17d07be007a2c8c0c11441163e1ee85168af70e341ec851302aa13aa2b6c469096625e22b2c2990a1114762d0881e8a132e3440444ef88da2bb216ec3dd0c790b5e2b28cdd0a12147416e82d709dd159628e82dd05ae159415a85ae8acb2ef44414247848e05b2284c51d05ba0b5c284453f83762a6228fc05b08d6044a28ec2990e322ec438984ef0a130aec5b444ef916a0ad444d44d98e9205fc18544c78e522aa2260c3d90681127e1388a4488bb016c476442f8b4627421f7c5b30b62117200cc3ef00320a843ff42538d4a094a1dcc74907710fbe4fe88b6844f12543928c3480f30d2428d83230f762aac3da855d14f61bbc1ac8141044e16d430f80788277031c21740738ea2022a00cc01911da04ec48c8865056e063c166889d128213644a1401980e62c32000c4510b120c8c29c84c70a7e2e8c32a851f003202cc20280010922127c1164073827624642288073126e0c8c4fe88b70e4e2ab42508a8e8277298c09d430f86ae01140f7846882771a140678073126e049c13f85df04da09bc440889d0f32013c09d8203053222dc1618259128625045788a9a8277) (ReplayFast.packedGroup 6 0x5600188a3018a23a439880970d161b842fb83c911be150c47081150f02013c066871f111204743a880ad00de199c00a865b03f607fc11f812f0c460cf453b40ad838a076405685b2823b042408980d70876104c23441178d0a277a08ac00311461c7c444884f10a1040613a865904b625d2062c997018a1684080826b0c3a07ac4ca851b0006228c07a8115019e032c04487810032075434f8778822b09ac00188a3012e1a2c07a827f0cb61974342867f0ef2237c04488eb038a00644ba810701ae039c14388e1165a2b942af410798760424376880f02fa1b34444410184d6000c45180f500aa07e44ba88ed151a0222064c1d5034e07fa062c96f10a202f43c081d5034a07f205ec04f15a1025e2ba857d0b0215e447488e5012e27bc4284097812e06d4428409780aa013c04b878104ee25d447680031146031406f827700aa03044cc80bd05221ac4333811d070102f602a80bd029a07f40ec808a818b0f2446f40bd81be09dc027887103e6325c0a68669197a0304057409784ea07540d48b030ab608ac438825101c6325c146865b05e62964107407187c6145a001c4a513aa000a014c02911890196235811e80832be428b403582fe11a4089402788d21c645a1401583662142001c0270376071413580410d1601c401a80150006335447482d30afa0b2200ac035002a025c0c48247021202c408881bb03aa2384062846d121a25a41618922806b01c4020868b004e00540c48097048e04240dd81d5038a019401a826b06ae160405e8921018a0b24169830b052204040fa82c4818b030406687ca817b01042c08071004e025c0c48247021202c4088843b037607540e2826b0a861a942318cd505a603144b480c90179031634582c9122902f638c8357010a160434582c9018a207a038c041002a025c0c48247021202c4088806500e1009e00a80970312091c08480b102220194020802700e324942a18463123225a44fd40278082019401a8097037607540c482470222042412c8aa30616080c2d0808505120b4c058843b004e041c38c80bd08de237c4b480c9018a203a013c04100ca00d404b81bb03aa062412381110212005412c830b05ce0ba41698463077234543848817004e0b7c21f8071058e248a05ec085016210ec083871908de02f448889690192206c062c4970452101a05ec229150a0eb200ac0970312091c0848111087606ec0e2803500ca09ac02080c502da11a413183010406045c00a88ed12821ed45454015802a045c020826b006a019404b81bb0312091c0848111087603140b6846904c60b8c05e8899022a23a205ec015048e00d404b804104d601940dd81890212044421d80c502da11a4131830105ce0b4c34a8423038a0ee43848027017a0b7c3da8071101e0b1c21f88ea817b091c01a8097008209ac03281bb03120424088843b018a05b423482630602080c2d08015060e206a00ac117006a025c020826b00ca06ec0c482470212044421d80c502da11a4131830105ce07540ec8699026a02f40bd83b9002904560dd81c50082025c0c4824702121ed408b803504d60194088843b018a05b423482630602080c08a851d1035045635a8041037607140c48097048e044421d803504d6019408480c502da11a413187b5022e0b9c04682d30d2a180432b85230a420c1c50682ab022a079c111870f0529079e3e881e70ee60812183c247006a025c020826b00ca06ec0c48109022210ec062816d08d2098c180820305ce0b4c34a84230772168421f8709126a009c163807105bf0ed42bd4117848e00d404b804104d601940dd81890212044421d80c502da11a41318301040615d41698695038a045c1648918822f025c0c480c502da091c01a804104d601940dd8109022210ec23482630602080c2ba82e7011a0b8c1698695016207540e282c911da123444e882306920fa434a81b704ae0e742b18117094e05042fc87d8859317dc66f876084c70714185829104b207d416282c904c623944fb893684c71ed413142c991d21ed449942c58cb6199c16242478376025c01a805503e628920b6c05b08da0442062c041031200d404b8065018a05b402d811108d6091c1858259128224544fa8295858624fa123c2d305ce0b8c180855912820e945a1889882db108c0c4809702da091c173805508de0442123c1890376025c01a8a2f06161ac40f9846f185105b60b681ba831306ec0ec8035031106ee01a82df11b20c0450c416d806a025c032804103b20754083816d009e04240c4c0e3050e28bc045416d884603140b6809700ca00d40208409037623a406f82590ec628920b6c09700ca00d4020894104b20b7c18581d505ce0a1c02a876303120442064c2c91a2d031604b8065006a010406482df061607140ea82e7050e03143b140c9812e019402088d90602038c4e0828d038a07cc08480c58afa18741d28721015b13241e34097848e025a032c03504d625d41758a2e806b01041358065060e07640b680c9054a109c0ea80c5006a02b449240c981ce28dc12940ad8162280c3a0873b0eba037c49187cb12d203344864035818a019418381d9084e02c40b681d504d600d418480df015a1e0447680cd0e821cec46f896911d502b6032830703b2109c135816d018a00d418480fb01c62364045828b01be010421182a503aa))) (q (ReplayFast.packedGroup 6 0xa4406b80c9155a2c8c18e8b2d08521b4457b80b109860d1c35382b902261c142858376827709ac341827f016225a2080c84b10c61c9c4c582ff10b209ac1e488650d3e0a4406b828f08560324236813b10060b4425086c508da1a34556831d165a026c26182390e15032622781f880eb212c0ff885113161004135884b03d600ac21183510792219403a8b5912ea1b2c33f804b00aa122411181270f0e07540648101028e04bc581820d041d088e1d1827d1886037c23785b5021101d64c588650856218c015868d08a21ea403a83230446162403c42239096218c393802b0846244c43085cf1462161a03ac84b0e4e217402e86830bbe01d4058821196c6200a106c8650d3e00ac346842308a2100413587a907321b04106858100f2217429381490d063242106c1dd0bcd081642581ff853e20920fcc26b1316212c21d844108a22164015885119aa12ac00780c483eb07d425d84af110e0d541b141f594661b220f6c67b14c9079e20c81bb863a27220dac1630e3906be23487f88327168c10141558e8205520c4c6c309c905ee3a4815582e20c2a0a6c52f078a19e2075c3f700d609ac342869f0d720aec33c8525073216f4090830d050e03ac5028b0b0e15020e2d28082828f14b42f384848287094455141378d721a7c33f82cd04d609fc14081b913ca06bc3638a5501be0d4c14880a506c6127c10683f707fa04dc0a186a30e7200443d5846e828704dc4ec819300221eac23784b6826f17ac2ed8010826b0e6c295859906a215ca08ac4690ada12cc4e3841881eb0ddc1ee824c8137022c35e817d013604441a385d4818b0a1c11b808b0d7a0312052c26b1311003e071808704d603d4052811d001e041408a827e823b1a143418088801f02940078115819e0f24624400f828e029400780e304d603d413f88fd02120434028846b079202240d787c0820b0a3414880e10b4d02962158844801f10ac071807d04d603d400280bf014a0424086806106de0d9c1b9846b001e0a440a5814d015e19cc3308569108a02242a683c90f6e0eb2007c00f010e19a461c80af029a0a32052c07d0286269204fc1dd0b4e00ac21189750fde19d4146809f082901060be8055014a044c02081370a2d03de3b8822c81bb099c6084097889227da041c05b08da0df2037c72d15f9019e1538653055900ae01580e70d4a03742328067010a07745e24067805601bc041827714c2076405f806680df020c01580e70d4a03dc21c815501ba117c04b89cf00de1f041ca810509ce1e8c3f780c7187501be01580e7022a1a6403741158056039c35281d9178901be01580e70d4a03dc21c80dd08be025c041800300de09ac02583ad0dee1d3a037c1050056039c03783c910461bb4403809704d6012c57f8820820f1abc0f641058056037423280e7020a005413585c0820b025c24b806f00560f2407386a501ee10e420b801881ef00ac33b866107f61a9407389cf0cde32ec3a940dd80561a9407389cf020e037452d83f106310376083802b01ba03dc35280e7141604144e78c43062d041e01580dd0196282a06ec0830056039c142878501b903de041802b01ce0444623805b00aa037425581d903ba041c0454097810600ac35280e708c6025c06e84ab03b2077407480f7011605b4083c155010a2bba074c055018b05f408840978056118c04186a501ce311c3c2817d050a03da041c2ff005501be01586a501ce273c001826b0b822f145048d1f0a86076450588a908c6119404288a300ce1f3c066804b115e22d4392844c80cf282c23180e707f603a405783cf029a120c1c186ed024100ae015827503aa047442c404b8cfe32ea015c04b022a041c34f8859005609dc48d853b12ea0154127806f0362019a037c005068630cc1a24067871e0ebc03688ba80572164025810700de271c18a802b03f626ac07f87ef143100ae42c810700de00ac490806703b900ae025802b005e0c7408a891d020e09440418aa303f6025c28d868b02f607142af85390be6171c0628817059a053c15b8923121a2c0444840c584a2087c0fd8203018a1a7c4e689f30d320af40528287042218ec627404b826a248442c8107031205ec13582cb059a25d440b892300aa012c3e580df123602fc0848891152e05f2025c0cb009505ee0838189000622ac399872702f506260d2810082f7041c59b826b12ea32ec02a817d097a1f2a0a7c6850bbd04d642c81070d3e019c0ee853b023a19d413a809f0f9626ac3f7808b01c623fa08ec1070d3e14ec0378975192e26ac0e187ca80cf187408e8115123a041c097805b08560b340e189230b9e17fc13582cd1246041c4ba81b104fe1a1415b890d11221abc584817d09dd012e033804a823b041c135897500aa216412781b104050456083869f022a003c13a81d500de325c4168858822b03340a487ca820f000c455892501ea09ac0838089019e1a14453827e820f000c45586830552033c1e4890c815b118c58f406f809e015403787ca802b005442880df04ee000c45180f5029202fc0d882cd024e23ac32d86610d0a14ec14880af011207640a688ed011601540834015802a23b44cb80ad0f0209d432c8975049e2142056c0ad019b032c34189de818b090c0a740ad818a265c00a88ed015a04bc1018851085603fa056c04f00aa1e04037c27512e9) (q (ReplayFast.packedGroup 6 0x2ea020c73d0036136c020884b13161c9c2318c35090e128428881751005010639e84db0272009c423825905da05c414e830b0fc20bbc23183e3008104e6013884701fb0a6c41240bb827e03f200dc01b01371c8c01388470532212c1608210803704543f085c7004e211c430801b0b9a217414d8825013616843a1824902921e1a00dc01b0e1e009c423829910960ad43c88848808f1624428401b817612544328861022a1f8401388470d1e21343d4801b008e28045408b1902720bc418e8323065214dc29a83ed10b21da44288755069604ec2b0829b0f8e209209dc027108e07140e381cf104a14ac2b840bb90ca218439e81150fc2171c013884705360a64412884b134e05fc09d830b05de0f8c4b080410176118c4d68858822b009c14e884681371a0c02e87cc808f12743c5403587d211b403f8057013625ac0894027806a009c02382e310922e3c16181ed1602218a06dc1450115011e01382c310c600d45c782b50942212435780470fc2036c38787230e4a219443084d90856097206dc02705861b444314047806a009c5c780b50586218c15a88490d5e12841358cf710c2011c12e8af316322162023c0270586218c01a82b510921abc5c784a119ee218406d8865008e0a8c412404784d6011c0fc40db804e0b0c43182b5109200d41328b8e806b215c34280db104a081401381f5006a2f3c352885901b620942d385830d0e19a45bc8865051a083442b82c110061a140ff82290186257c161853310c6335c5528487083e0cd44288797022908a60d084e910ba0b0c43186a90aee07bc43084d9118605ea0ffc1a1004e07d401a8bcf0d4a21642d3828d041a112c22387e109b20b0c06f886110c613a42bb885c806b036c41288570d0a081406d8825032207fc13e80270586218c15a88490d5e215c160880303de00d40d7802301be1e1a111c2b50d9a2122106c0db104a215c342820503ea09ac013820d10c2097412580db104a041407181fe841b083442e802705860ad44318849041f1c8c54d420d81b6209401388570582200c10684e901860b0c15a886310921abc15187e101be07bc0d7420d81b6209442b8685040b177c06781ff85461f8206dc1f510ae1a14013826b05fa000c4a287e105860ad443188490d5e07fc06d88d9134e2bcc516885910ba017422582a901a6030c3c380c914820754428869f0f2e219206dc1ff004e215c1618863056a2124357800303ea1a1406d8861145a217402e82a901a6030c3c380c91482270440e86a5169201f402f40db804e215c1618863056a212435781ff0da2121c36785c70582200c54b826b03ea2514001868502f604ec03f8087137226ec12985a101e22d2442e8c79029e0c7406d41ff804e0b0c43181f504d60bf438787230e4a219443089a703f32d640bd41f583da009c175886505c6212417388570582200c16986890d6a1bac26186e9011a21343d482c306060c144318a110da22a5c2d88487074e144c5af83e308b6218442c85fb0d6d07b601382eb10ca1c3c0aac2c310c504ee3a483b6822b2134224834907de0e8417884cf14cd03f64ad884880ef2f0c42e407584ea26fa031c8d902a9012e0e28b2503b9009e42586931096009c431807510a2012c42b868504d6033c13f806310ca01ac168891b03f1018e42b826b019e1a1413f806300ba07fa031c6a910ae09ac0678a3d10b21a34342827f03421c9c42685330b121b44031831300ee04fc42482d5169e2aec26782b280ef14cc342826b019e09fc354830f053e19bc0758824804f012c42b884b00ee1ae435f886510920b540ff82a10fc2047c013802a80ef012c42b884b00ee07fc075c3f307ee19a4342826b167a09fc0678a75119101de425804b10ae01d442880eb10ca01dc2d386a510b21a4c342826b019e07fc13f81a701f901de425804b10ae01d4075886510a21a14135867900ee1f8406781ff027609fc015819701fb102408a40eb90a21a14135869f0cf2146407e80eb146607d40f688c9081a217420f8589063a04ec23887391582122a09dc26b03fe097c09bc1dd077903ae34f868504d60a843f080cf03fe04dc215827f03d60e8c075853a81fb214407e808518621a4a07ec26b0d0a1a7c33c8519146607d40f688c9081a217420f8589063a14f40d0814e819314a421740759096012c42b869308d6047c0ff404b9096262c03a83c910ca10ac06482f70fde1af407e867f02760a1c102804b0f0e02fc0938c43026e04240d0846510ba257c05081dd03e20a940dd8378809709ac02581fe840b07540ff414788da031209dc84b0792219434f898b0a7603f43bb867f0856032417b86bd0fde081413584ab10b207ac1d1827f12e602c4080c2a501a903f64c5884b0792219421580c905ee1af417a884910c60b44393892715fa11b2064c84b0792219434f898b085609ac147829101be03f406480510d7a077c3c340fd90960f24432898b0d3e0814135829101be012c5aa40c993160bfc42c83e90d1a09ac42583c910ca1a7c14880d7051e07140648357109a218c3938101092a051c07e820d027609fc42e865d155a0c9c596842904f61aac36a84c3027214dc29a870b0ed217cc2af834c841b09ac1e488650d3e0a4406f81f9853e0e8a0a3c86302021254425872713160bfc42c83e90d1a09ac1e488650d3e) (ReplayFast.packedGroup 6 0x84445c800d0656062445e4221848a005a108c6810ce60f443fa420d81e21f9a102cb2d00962d420ffc37f08c20a920fcc349038d07d62f4801683cb178c1d441d395a6005a0e8c2cb002d07060e08595147d06f60de801681e3120437082fd13b61ff43548017030e0a643f1811d036224bc13582b704fe0b5406980c313da23ec0ea87610ff609440fe81fb0b4a017c03f807d05f60a3452086a501e1073e1668016839b179400b406980d2005a0e3c68b103104ee1ee813a8303060400b41af8b421e520d6c2b7002d06a60df801683330f0c00b4193835a005a0c4c9ff078219dc1fb83f5076626020b5c0130012004418b416585421fda0aac52d0635054e15087f2827716d400f40d981b20774279406389be018a09cc6c505ca1c0a08ac70703121c0a087c7ef051d03f612a801681cb10f420240c9857e005a053c723145a206a04dc2c7002d024628d8037079201e203bc45b12f901c641c87df186220da02ec22503a501361f584910809011e0b5845680830f742604027821a32d4087401b8352032200bc01710ae011c425805d10c6026c00d813910a210ec22984410fc221640bf802710ca1d0402684db04820bbc0b2830b04621c1a013c0471096005c42b805d10c604e400d84530fc205fc22088590876026c4288027108e0104430874907ba145c00f84d5084a03f2020c0471096005c42b805d10c604e400d84530fc205fc220885901362144013884705362094277816d017e03941d188d9014e01da00bc047109605540c988490d5e04ec023884b002e218416188630e46010408a8090802f04544288071022a005c048c09110a1005e00b83e3008e212c02e8863090e13e4552886505de2e12038c1e50121005e0138847022a01c4023884b0e9221443428027019e005c234817f035e12c4254801f110e054c12e80f3083a0e144bd85d70a92191a079c3f707e603ca08ac0471096009c42381c7022a1f840678198838f011c425805d10c6088c5c7419982fe13bc07e4193808e0ad4425413b83de04ea020c4870081060e342833701a610720bcc5cf0b0a301209cc44f003504d6233836c8177033c28f40a780b6064a049c2a1011102460138847002e01c614e87e08087198c5ec4017802e218402e88630e46033c021885d0b9e271436a864f0d5e161c424831d083211a424d813e80870174431801710c2009c42381c70b1a1c8c06781ed10b21a04038831d067a010c4f883f5136a11a416b83cd10ca0d641a483530b562b7413c884905322a5c5c7884a808701c4340801710c2017443180cf06ae07b41a88859038e009c42380910086024c20d846905ae219435086a30bce165c1194093867a1a040678027108e0d4442c83f7081e13a43c387cd01260b5c43286a30332179a049c027067e018403e817d02f1010e0e381ed10b2005c4308071063a1a04013858d019e0d24657835b08d2010c19f4091863a009c423868f0b1a1c8c2e5884d0f52171c2a38a110daa1b3c432864f0ca21ab4350894f0692095c1ac86ef085205041cf831e80e31a0402e8863002e21840e3858d0e46172c06781ed10b221343d48419083e11a433983e707ee0f3427485550b8e32c426386210932088416c825717fa02442624017802e01760138847058602ea00bc1ed10b20d5c01388470d0a033c00b81f510c9005e067868500ba21742c4886303da21640e38357004e211c347884d0f5201c4049851b0f6a0d240e681d1039e157441284bf083e0c7429e853906b61bbc0c185d3002e0c82049c0cf0d0a0d4409c8093014e19b43398675085a107c65d8a7c812716ac0678685004e1f5c0fc827f0cea19c41378093026907e62d5895f03f210b4336866f026a107c0c889c683f30e341fa8ce682731cfc09c4071819e1a140f6885906ae009c42384690e7a25fc20d89490cee19a40b38825039a1ee409a8bd10b6a01c4045405d90c618741ab81ed06a221640e38681019e07e443287b100ba212435781ff08d21cf420d8419136a0f9c334833b110e2e7c261885a83ff0d242c08533004e211c347884d0e4a2a74199405d819e1a042998027108e09b413f805d01f907e60678681004e211c0fac2d708d2106c33b816701f907b61f9845f03d9071e0fa8455090e12cc43181c715e907d6224885907e611643f0843b03db033c342841a838f026c42b844910b211643f0845508760d5c013884709b61a744be8085038e1d0405d41c789b6071c30586050b6a14440f2c4b10952221a0e3c3f30d3a136c21984e10e021b0444384b1178e03e4288409b88a2006a049cbd103c9006e013884701fa009c423801b0175011e0138299108d006e5c784a10036010615a8af68037010442e82fd003602c438687250e1e1c8c43089a7056a21243578b8f016a1f840bf809309de011a049c86510ba006c0588027108e1a3c3d4817f09b213bc5c782ef10a212841f180930da6118c2e388590c8e01e42cd404185fa006c05881b90d060ad413f84a3171e21241388787016a128435787e1009e1b443918861134e2e5a00dc01b044e010404d886082772e3c09cc027108e02ee14c884a80830104432801b19ad010601388470d1e010442c83e9017604e40b8817f05da1f842618b1c827304e405d82590e7a006c18582e5171e317442440bb8036212c3938c350942)))) (q (q (ReplayFast.packedGroup 6 0x25606b81b680a3014435e81df0f1d008e0c8802280e709ac32d828b051209fc0828a530047008c3c74049814609ac17e81870092196c34f8019079220dc06781228093028c13582fd030e0a4c14780fb0546012402880730f1e197c0cb827e809300cc41e857905fa061c051826b052603ec25588390d160a8441883490892025400c810f009220c41a4883d0f4a01e441b89390d0a322204ac449023a022449c8d0080e7028c17e8187001e09ac02886bd0f1e0e8c61b403381460bf40c3800f04d6169c0398033012a1af40f183bd051e05543c7823b0e2a0da42b94095806601cc05185a704d60bf40c38c4302aa1e3c49481e101ae039c1478839012a02c406780c7106e018c22083e907920064413822f0dea1bfc58285a8812b028c17e81870066310c3c7826b0b4e0784147815500e60a8c41e81cf0746210c2ef819f04be186c15782a7041e20a2019c0a305fa061c13582a1000a032c019801900df04740914033814609ac17e8187019601cc0288113104e05f404a80f907b620a40198031066e1ebc41b867f00de210a019c005074600ca07cc2fd030e032c03980510226028c13588270142001c00280f904fe271c1bf856706ed03e617e8187019601cc0288113014609ac413817300c6282c41c817d088e1ccc0508005054619fc3428843106e128401e831d0daa0dfc2cc811a80e7028c17e8187001e09ac150883104da0aac62180730196282c1518839107a1a3407c882702fa05cc3998063055a19fc3428843185e20da156c26b02470e8c13f40f984d6282c1a885a700321d4408e8089011609fc0f18045051e19cc11d857280e7169c13581550f1e24a40f080e701f20a3c41c835105461a342b98123047601ca155c0a30b4e09ac08984bd0222033c06581550f1e039c41b876b03c20d441e485730032048c37c8683140e2c0c09c821707fe2dec1c6834084db028c13582fd030e0a84136882700c20064011811d0f5d09b605185a705fa061c007826b00fe012413680a51416037c1a881550f1e078414782a3024606b417d42a38d06281c13f426d817e03ec494878e84b30d7c00c423382ea018a114c681066a0e4c06083f717ad036649e8351084600ac06c403588da016c01a421f896a018a0e8c5b50226043402a8414803300640648a9082f70744031413984de26fa031cb8f00c5037653a80a680c72024031881505420a7c14c87dd100207c440240a7819e0a844f6406381ba018c403826d171e20241e4829f0532208c40082331009018e09c8063039e208424a8aea80c7018c2b2880480c705ec41181390c3a09ac05387dd05420a8c40480631001029e0e788210d5e04e406e8401171e202414f880103ba0eec053417b8792142209cc13910120f2441182ab100204e440482a10fba037440f821f0b3607744b3809e8273037440f82ab1002166c0e7882104b205ec41185ab0a561cfc3ab8139075619142e3880704521abc1778b0907c505ee0e7882113ea207c0e788210e1e0aac400825901ba166c15686890d5217cc30683d305a605ea156c749199e18fa155c29f0a1108a653886e30d86270a0a0c23f076d037606e81cf104100d66148035011503765c7880905421f7406e844f0882114440b880f0282087e14c8804828309ac015800f05fe051c25540dd81ba2e3c4048727027e10da06ec48f093a12545c788090792208c15087dd0d16202c14f82991002201401581b1045210ac2da808b01fe01540fd81c5006a203c30087bb036e14840a080dc81c30c44070821e854f0424420427b802609ea14ac5a114b10a1e2bc858504f208aa142c1ad16cd09f6064882a835706f40d585ae84f7004400482a10f3d05960b288ae8347068c2a740178356271a006c00d002d06be0d78016817b02f400b41438286005a13cc3d7002d023e047801681ff03fc00b42678eda005a132c82f002d098e37980168387070c00b425f91ba005a0aec15d002d09762f0801684ab0b6c00b42538e96005a128cae7002d063e0c78016849f0ec400b41a38346005a126c9ab002d092e63e8016848f27bc00b4207840e005a109c213002d085e10b80168433086400b421d843a005a122c5dd002d085610a80168413082400b421f843e005a036c06d002d090e2f680168483176400b421b8436005a01dc03b002d06960d28016835706ac00b423f84a2005a115c915039e24fc06488b309c6005c165881f160208aa119c2f5128908c62288ce0821306b408441b9837225ea116c5f107a90426064810880c71d041758b5900c616fa084c89903a2207c459822d0e66042433f8a97127d04264598109046208cc0f8c0cf029e06c60d88016821308fc49988b303a2207c11689150542125c1e487fb12820a6443e826b0d3e00ac4ba842300aa09042ef81a11256100c06f853b11d2170408481f1054a14c428d80a1071214f2120c2a104821fea11fc8b303a2207c116823f122a0a8424b87fb053221f41548241977200aa11fc8b303720a6443e814f019e08ce15087fa845b08b448a89d71166074440f8899127e138c580422d846608b43fd4233916611a408f8231853221f2116c2a1116508ae15b8898845309ac5ac4227837209b413f422583f607f402d812e844720b400b41b38366005a0dfc31508390626434802b105500360df80cf066a) (q (ReplayFast.packedGroup 6 0x15cc0d9823703a7074c045420b8d0a03d4392870f014606ac39188b30e1a197432d81930366082c4518351041e217c11b808b07c6079a107c0a3162e22aa105c70f0e1a1c8c45981930e4a06ac1ee81e683f321c444241e7848206020f1c5f303f206420bbc1f51661018e0bb806283bf12e403141c5895a018a098c13100c5070637082fa83771b8414b41b78dc213aa00cc701003106d6382801883671c0c00c41af8e0e00620d5c4df00310696309801883470bdc00c419d85f200620cbc60b0031065630780188327181c00c41918a5600620c2c6fd003105f637f801882f30bd400c41758de200620b9c5ab00310586361801882bb1b0400c41598d3a00620a6c69f0031052e3628018806f00dc19740918d2a024203cc69500f1051e3958ac68047001401141438e4605e2038c5a700e10036235800c827711b409d41398326068a09ac497036904be2d08248825b1aa41e9412387ee29b2090c68302710476341822682370d4c0e04117847e057208ac25b14850446069811681d719bc075410f8d062792082c68305510406135894481f30a84037400f853e003a07ac0571151034638788a9164205ea04ac665005a033c06880c301a61f9c3e7806f14ea03e407a809481f3199433681d514820ac447a40f580c61a9c35c81ef11690256332865d0ce20fcc22d80cb0202193453680f501a61f3c04a8a1701f10406338865d030604040d8827e820319c4332866d005a030c3e781d5148230dc0458059044503d622d83f3019619c4332865d0cda1934536802d01a61f3c0ea8a41029a30dc15880f505f6022c25884db0de22d7a07cc0f90fce0a7443489b714da0aa4069890b0f9d03e606a816681eb19bc32e8b3108f62f2a076c8ab01cf1ecc45788a30416110403c40db8cb619ac13f40d5842208a2060c02b127a108c1a840238182008a023c04700c5033626b801881971a9407684dd0865031e3938964817f0a844ed409f8e720062044c3d918e101a62fa85f90795015e0638c4900d2022400c8057013e02fc0a487c0813f033402b406985421fc202bcc4912220a843f8809f00ae08ac044801900d2031c11f851b005602fc3e0804f036607ec0a181c50c02237a02bc91105421fc404f80690112006417e861d053221cc05f87c1075a073c13580cb0a2a25d402b812f049502fe34f81a504ea075432c8c9701fd01a606382fd00d2022400c869f005609dc29d8c7501be07141d682910f6a237c0a38b730a2901a60448019053221cc34f802b04ee14ec48d8975038a223c1d687370e7a245c35781ef0f6a018c03488de813f0a843f880890032031c2d581dd013e14ec03e8055049a070c3e04089817e1aa438d86cf0b8e02fc0d68088818f0a6443940bf96e6245a044c6cb05fa0eb4370874d053e0a64150883710e603c4044811d019a08fc2d0855b04d605240d78982815f1cf400c40ad8d0204d4233833507ba167c5358a1d02d6279c33980948147136c00c40a187ea11a4254841a80af11b402b817d022502660738928802f005c0d5841c812b1a042588a2680e7252c45a4071851e0a440f180da80df0a74434406b8b6a118c4cd4061812622ba028c2a1105501260098009002209ec5ad8317010500f60a988aa806703440314027801e09f2011c0df004d007605880c71632125c031400f82f6007441b82fd030e003c234873313d2126c030401d803a1c9c4f4401d839e01bc421400f81460bf40c3800f04d600cc011801d007a02c406780c7019620dc031878f0792006434f804900fe014441c80e7022205642da8733092e113c0b08497156d0146051826b05fa061c0078033004600f4065878f019e20dc1e480190092031c03180b1003a014441e8683140e14a40358a13007e067458c8843090e241a035c423020101460198423054a0bf40c3803d019e20dc051826b001e008c065878f0792006402480c700c602c400e8a8701aa20c2024c69f0116077c087403d85fa061c0518033004609ac01e88370d0a048a01ec2fd030e028c1358a0b107200f44188449009200cc01182a3107a15e434587a500f100f6051804900321a7c019826b05fa061c0118a0b054a20e400e8113001e0144167817500d627340b988430e66111c41b82f7021e00f411c831d022a0ddc1bd863b0a290146051806300a2177c33f8685108620dc393806f8942018636886af0e690146051804900321a7c13582fd030e00cc01182a3107a282c152801d0226003c0d080610b6a0bdc028819509e2271c07a40518092006405182fd030e00cc011801d022616d417b869f00a212a42588507137a2d6a030c2fd030a02840dd837680a30684051803304d60bf40c380230546079c41e40498066028c13582fd030e008c150806e8047003c1358a55029602fc06f80190cb619a408683c9015e20dc096841b08fa06b4090401d8066028c17e8187001e09ac150804900a220c400e80850846282c5778071018e0f240318019015a125c20b401d85fa061c051800f0092014441881c5006620e400e80cb00e60254052401d907200cc17e81870146003c02480511062008c0e2826b0f1e01840cd8099013a03e405880cf018e03ec41b806307921ed400c883d0d3e1a0c5098291007e041408d84970039046e39e801e820b1bec56f40f9906200cc17e8187004e) (ReplayFast.packedGroup 6 0x8fc016403b94fe18ca016c1cf076604ac12081b1028600b400185c7090e2a8c01d85a10262018407a86d50e4e22bc53d88a2807700b40a1812b039e0ecc12081b11546021401d80030b8e121c32281fd040613e41f184ff046e013c04581e902a2066c009810d086212a405885c301ea18cc04b80ed0532049443a8a8710f100ee0a18241005a000c09583b30b8e121c0e784fd046605fc06b85b50c72169401d8061012e2b340d7847b046e00640fd866b0cb6305a0a1c003019203a2099c4a906ba0a7467f4045819e1a1425f804517f104c647188b4812f025c07a40e981f2038e05487e681af05bc2828386805b090401640d181f20834243846901ea024c0a186d5116900b6095859b07660344057807d04b200b4004801102a903460e681cf0766000c06480610126034445a4061895201841ae402d815e01f412c81730059020e5a3806185322cc2001c12b0436000c11f80d680070734095868b0106073c00180c900e6086c1d985c7090e05942bc80e3005211ec11f80610be618a402581fc81c7073c03985c70b7616e4030c0e30fa60182071c70d15d202ba041c00301920ecc23b808281af166c0ee81fc81070904014c27b1661000e0018083023e04aa001c083005204ac001848701ea00ac22080030b8e073c04b81a30265020e014812b0056108c00183b30b8e121c0e784f70a0211a423680f506a224ec00a81b10106025e0a183c915d222d2041c5c7029a068c0ce808b10e201545cb82030c52006453d816102ba33e2030c14d003100a6095802b0846000c04b8871086a0a94041801501d2035c28184ff0a0211a407a826b00521ef404586b1029a076406f8103079205a40fd4029800603d421a85c700aa2e5c25e8029040618a40d78a7b00c100a60d08029034e2cec3cd40d781d204ac04b887101ae16d404583e300aa1c2400f8635043a080a06bc12b012e038c06b8871086a00ac21182a5010600541a484490d1a000c09884a9155603d20a1c3c906d504c609581d901d2025c438813102ae18ac31a814282af007c31b862d028707f410a823c826304ac1d981cf0466047c56640e98256025c43884350056108c1528083002a0d24224868d098613dc48180e381d21ac204bc12b0056000c243808702de038c47f816d002a112404b821f01ea04c40ab84f7026729a405881d0812f038c0b783b3039e04cc27b8469012e055a099c12b01c623fc146816f010e0ecc0e781d1185207dc0f9814302ae13ec099414388fa033c5664133810e13e40d586450b7206ea095c0c9022903f634180fc822b003c03f83b30b8e121c0e788b510560b840e68241166211dc23d84790daa09ac0e788b50e1a1c3c002814d04b206d433c8019034614941c8862d0b6a177c0cd8a57003d03f61a9836281f7007c0ab84690262025e23e8acc80ff03240c3407d82e619b40b0815d005b05ac2b4400784ea075400380cf005a228c03e88b3035a073c64f8883116a1ad44e288af1606165c04b821311561a9403f407d805a033c11f807d00ff09d40ea8007035a07ec1478c9700be01fc0e0407d847e07540168275000e033c33386a5033e082410381fb00be01f40e08ab281df038c07d81c281cb1abc14240b7915e0c8c0a1408d816a128452840898b320b72037c18107ba0f8c1ec835101162cc411b885e80db05e40d9406387d2039201bc1a5003100c632e865b033a06d2002c6610cba196c38687230e1e1c94459868501ea01b400c81b5032a06443458005010a00c41f1808b02a210e434180ec80630014451870f0e4622cc386865b0cba01b400c8191032a17cc39280370fce16d400f8463006222aa01bc70f0e4622cc386865b0cba01b400c8191000a02140c98195036a1c943308037115610e40a8808b00de018c05b851303be2cc2037c00511461a1407a8451094202d43418a51115d00de00288a30e1e1c8c459870d0cb619740368019032217cc018c3490d06071c45740058e1e1c8c459870d0cb6197403680190322064c0ca85f3036a1a1407a872506ae0f7409d87e700de022c0468089166202dc01b811500b2171c00282a507c20c742a588af0af22972002c5a507ba198432d8461086614341bf854b17ea0014018811901dd00de3f380b50942114c345882b0b060a6c43481791106056c09584070caa00da05bc063038a144a044c70d0e1e1c94036865b0cba06d439188b3003206440ca813b0fce01bc05b8089105501be0ce806e811316941ee808b10e2084402c808903fd02de34280f50e4622cc387870d0cb619740368019032a1c9409d87e708a6064434581b50b060a6c4348179033a022c341808d11061abc2f980f5113e1ecc457851b016e09a42af81cb03921d540bd8133094208d2036c72311661c94387870d019a082c59883d9041e01b42cc819103ea18f2036c20f0e4a1c8c459870f019a082c59883d903561c3432e865b00da06cc0fc882b01fa068c17040fd83a62cc2036c70d0e4a1c8c459870f035603341058b31041e028c152819501160844415829b10d205f432d866301fa18a4318806d01c3038414740fd8e1a1c9439188b30e1e033410580fd1661084643885a501120f82107c7250e1e1a1407a80a311560fa422084c31146095c392870f01460d44066820b166206ac39188b30e1a197432d865f0322))) (q (q (ReplayFast.packedGroup 6 0x5407487eb029a09ac08c85a5033a020c101829100a6316200ac18f024a005413c40358e5a1132016c013000200b402b40338066053c054402d8e5a180c0bd400b8e4a002c0bd401f8936041c4414019839e003c009c001171622d424d872501ca1b42005ca970509001645a872502650006064800080071a140a680dd0bbd000600182a10002000c030801300161f8c0a68685036209ac07580bb029e001405381d51482273c53a8c97014600ec22d8609044601644aa809d0102007c0ba8a328027000423480610d0a033c25f89f90836044c00485b50a0e13f40ae81a5035e006440982370b8a086c0fd4001839e0002005c2990005000600180f50542018402b80010146004c4ee872701d200b408480af036209ac0058005077e022c4b183e30462121c25080470a2500b6009800301ea015c052817a8027015c03080030002108c0158131000203d43938013015e00b408440138e4e108c0158463014603d40098109047e00dc01a84a10462049201ac0a308c61c9c11980350a22121c118403787ba03cc1db40358212108c01581eb00920492009c0f50b9e1c9c051846304c21c9c1198511090e2b1a000c0f50542004c38680af021200044ee85cf12b61f9405b813e800300d401583e908821a342c28d2d006e234c135817b000a057c000403780e205ea01ac131005b02dc0bd401381ea0a8400989dd0f3a054c01a814d0d1a11040168109047e06c4135828704f201e44b181190b4a0f7464b86450be6012a016c7270d1a053415085850b9e256c3f2814b02f209cc01681b50be6130c1024035854202a2009c0f5002600ac027817b006e234c3ea802b08821a341f4858502be09ac0028001806a021c191800101222a1c02684050b92122408080b3017204a4198889b05a6042c0c68066806b16d401a802a809f1c9c0bd84a104622b1c0848cad028200540624013802604c201bc109006e08fc23683dd013e0eda01bc8eb0b1200da024c23308da012201bc44103c6024413180fb049d004e393817b094208c40378109031e0492005c19d15e500160a6800480071acc03080030d0a06c401b80e90222053c075800b0186025401d845b0196004c3e780ff02aa020c04081c2806f1a1423480cf024e047c06d84bf04fe27e420d8671027a044c00480a300d6141c01b400b8222053c0a68a7501861f3a002c1d9018d000e030805702f606c400588b3015e0014074814d04d6013c45183dd0282046400181ab033a0a440a28512809f03d43f384530119001600588b3015e01844d3805701ea05ec0d884a103d62a8c451832308a203341188005035a220c35786d30b8e031407388ab184202bc035827f032a19c402740cd8d1a1a3c0c440b78b9e0982005c0f502f6227c02b80b7001503160c8826280c30184095400989620022052c2a100de2772030c29f00c1027e001824f019a1432043c1cf11d501be250814680c305ec02b82e1030e09ac0a68061013e02bc45a88b300e201bc07a407189422b22030c2e1029a09ac0c3806100df1a1423480cf04fe029406f80178d0a005a030c2e1030e01bc03086b280df09ac05184630189018602b817b01ea12844558ac908820fa40c382e100c201bc2368951114501be45988ab0d1a09ac02b806f0a1a14445af83dd0b6a03b4038406f8356033403788a307ba043408185b480df26cc45540618b1603d425088ab159222cc22082e1030e1ecc08a806108da13dc451807900dd01862c580f5094222ac56488b308821b2c13587b300c201bc04380791145021e1ee8087027606540c0406f829a064400c81af02c206740374061829a06ac06684f909fa0884566818100c20ed40ca80e10321021e04380d4818b12ac50582ff15de347c0ce81e1018a0212099cb01050904ae007882a821b11b42c74103832a079c0bb8180809302bc1ee801f0a2e06ac06681df000601240c98180805b052c01640fb82c20962079c0030a1903560d5813a80af015c06488ae80c3018428b40d181960462063c1a3051d01c60d1807080af003c0d880570d0a0bf406885df019e059205dc1b10d0a09ac2ef80a703aa020c12e821319a2325a02bc965018e015c0bd81ad0942274c44a40ab8d1a1a3c015887e80cb016c03280bb01aa264c2358685019e051449a80f3083a060c18e80f11392068405540f184e22cca068c29910f1025e2b4804f06a101de33083fb0a7e0c62036c0c900e500e60e7800f01261a1417e894b026201b403b80cf0bbe00ac23488eb0072102409b4083834e0d9203bc94b08d601b617e8131023e003a030c003003e190c23b81b702f9015615080f0809f028c0ac80188077028c0ac8076805b0534036401384d62a82008c56b08a21faa004c4a908d2033c34280090026004418c81be804b0a6c43f4003805a18a4317812b039e0ecc2dc81b103fa08e410180030c5618b401280c901d2015404585b500c204c42e3848702f62b3423b847b08f2007c0688103032203ec0f4818504de066c36a86790e4e0012012c20303fa073c341803b01d204cc0b88b8f159a11dc00f8c0d0aa60094341855306de18ca01dc68304062a8c093804f01ae00ea016c2410006073c0168749012e02ba016c0c9039e0ecc1208003005a025c0d784770105025e1d985c7090e018404b40d788d2033c4bd402d8256) (ReplayFast.packedGroup 6 0xc064882b014e02ac2b780d08007032400280bf00e61c9c150892f02f6006c0018b0101e9000e0648011030e06c40748005000e005c00180850075006e0648005017e01cc150892f16d605ea002c0c9000e1f9c002818701f2053400d80f5019205ec0e78285050622d2002c0c90fce001c459818701f2053403c801b000a02bc02c806700e2008402040058192061c3f380f9000e053400d80f502f603240e780048037032401b807901d600cc04a8074800f032401480c9030e032400d88b302f6083400380f5005e1c5c2664007819203e400b8079000e00ca00dc0c9030e032400d80550d66083407a817b094202d42298a4d00cd00be0e7807280530a84106401b80fe18740168067047e016403180491826004401a81b100ce016402180d50092017c0dd8442802f06c401b801b002e199c3368675119209fa00bc1b1015100560638043009e0174022804d062900460e7802f02f6004402d80c9004e005414f88b4802b0324014801701ea026c01b8015018e08ac2ef81270e4602c401e845108821e0404c88e0807b005c5b180f48053021c04d826b006e022c06380a5024e014c10b8a9f06290046036802f02f601dc00b80c901ea014403d822b0e4600a40088b0100fa2d8a014c01701ea1284043801701ea00dc04580c700d20294029804b063a00a45658161007a0fe406c4051802e00bc03580c900a21c940d6847480ef005c06480f5175601ca035c26b006e169c0ee80b900f202045a5405b8182016c04f405180a21f7a026c04d037a0112017c1cf005e015e43f80c9018500be017804781920c92017c08902e600dc02380170116024c0d8808d0122014c1d78057013a029c0eb8315016e00bc0354057802e011c04480c901ea023401b8093011606c402983af063a05ec2508acb007a01dc02b802880ef005c07a84a1006e024c04581b100a60c7403d822b0e4605cc0b083f9019a01dc0088aac8113005c04489170192034a044c17b0192005c5d580f480fb02d4497406b80d608b405e407b80f601f40c880af0086022203ec0970cba022c0c880af016601f204bc17301160644057809680ef05cc04580a3069e01dc1b04047839e032419280370192024c0d88047006e024c04581b100a6023400b809d014e075c06d8314808f005c07a808b00e6014c023831d0b8e113c24a8557161102460b981970121036e10c80bc81a70f2445a408d806e06c4046409183b60242061c299116900e601a80c2802f073c00b402d8072042200bc02d019200d400b80c3819e031c2ef40b98b4e02e200bc017006a030a019c0d30065030e2d380b9030d00ce0618032800329fc000407780ee000206cc0fd0001035e06b8000815b02b400040c18182000206ac295000103461518000819b048400040cb83720002006c00d0001031e0d48000818b047400040bb8272000205cc0d9000102de08d800080eb01d4000401b80360002059c1e5000102ae0978000815310bc00040a782920002052c1990001027e2398000813b0eec000408f811e000204dc10f0001024e2cb80008123247c000408d8f9a0002045c3530001021e2ca800081070f0400040818c22000203dc07b000101e6082800080e3045c000406f96f60002034c2550001019e129800080c7094400040619472000202ec74300010166123800080af091400040538aa60002027c59f0001013619c80008097090c0004049867a0002023c54f000101162a880008087073400040398b42000201bc683000100d63408000805b00b401b87fd019222d401a84d0806f000401680c901c600d40d481ad01ae00dc01c817b0d9a0a7c4414039853220aa01bc00f10d100d600081a9019e0d4c34085971446099c0a4801304fd00c60008cc501e100b606480f8802f00040d48616802b0994000c017002a00040bd8cdd007100765c880f4802f005c3ac809b002f2d5c0bd80150936007200ac17b0192005407a800101262eac3594015802a03240f5801708d2061a00bc035002e121c0168030802f1a1406789790086005c13f4035802a03240f58186802b005402b80311786000200ac015001e09f400ac035002a063c1534015806a11a4153823f006e166c34281b1002a080a01bc037006a11a4042804502461a1406780150279011601a84690d0a059c0f68045002a111427e8410806f07c401ac0c901d20004064820d05420a9c01880c9006a00dc14085a508ce0f7411f889f115609e4000870f0d121aa402b851b0af20a941ba831d139214e42e385cd0ba619042f9812d0abe1b9c0c584cf01ee017201bc46707e606c40684035819203a40648001041a0a840d886850bbe030c0888001000e1f3a019c0a70f9d00c60008039003100b65528000803b0cb4000401981921aca00ac0cf097e27e2000c0c90001004e13783148003073c00982a10026006400a87fd00020a640f8887e8003006400a87fd0026000402b80f502f6125c00e8109031e23ac19180630056238a00ec0f5000200543fe8019002606c40bd849702c6113c055873300ae234c3ea861d0b0a145409a898709ea23ac261829910fe09ac0158973003a2534265827f00d200c402580ff0449005600980190002015c0168015035a06c414c803500661b343f24035835a06c40bd80cf029e2f4c0f74015821203d40d8823f006a)) (q (ReplayFast.packedGroup 4 0x40048731002e05ec005807900420534058800d000a000a005c0090532001c000817b035a015c01188668013001c00f8000800f00dc063801b02f6010c0088015001e011c4b8801d0bbe073c005801301622d5c0378007063a0022001c003004a273a00fc1ad02f6006600c802316cd004600f808f00ce004418a400596c60012001c5fd00050096077800280030004115402385060012010c02b0005004600180ab0021007e0538002803b026c001401b824e000a00bc3c90009004e06487ce801b1104002400b88a20012004c40b0009001e2508005803a000600880030016000430e80cf000a00d400680c7000e00fc03480088017000c067800508d2032a000c001053e000c064800103d6001423488b3015a0c9406b802301360802000c003019e00d40008026800f000c0088005006a0284234800700c2106c4a4803f017616ba002c1cf0022000c064817b019e001401a88b502c6004c421800b00ca06c4475827f0842121c01840138006001401c8024801700044214007800611ac0414005800e000c0bd80050016058c01a800d035a126c36684211111002e00180c9019e20ac062801e800b0014003c29f0015001600180cf006a0a9c002800102f62dac39a40018022000c15380a7015606c4016800101a2004c02940058022) (ReplayFast.packedGroup 0 0x1ad02f6001c0008003001e0062001c1cf000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480403 : (runProg 6 (evenMask 217) (s2480403,get4 s2480403 0) p2480403).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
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
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480403 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3960,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1021 u92 92),Z2117,Z2830⟩,⟨⟨(R u71 Z322 71),Z4049,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1341,(R u101 Z2316 101),(R u121 Z2980 121)⟩,⟨⟨Z579,Z4124,Z579,Z579⟩,(R u94 Z1634 94),Z2473,Z3258⟩,⟨Z804,(R u37 Z1873 37),(R u60 Z2655 60),Z3663⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3978,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1139 7),Z2169,(R Z2880 u184 184)⟩,⟨⟨(R u71 Z369 71),Z4066,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u60 (R u28 Z1413 28) 60),Z2348,(R u121 Z3039 121)⟩,⟨⟨(R Z649 u69 69),Z4143,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1724,(R u57 Z2499 57),Z3274⟩,⟨Z864,(R u37 Z1908 37),Z2686,Z3897⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3995,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1200,(R u60 Z2226 60),Z2908⟩,⟨⟨Z470,Z4086,Z470,Z470⟩,(R u94 (R u90 Z1538 90) 94),Z2380,(R u121 Z3142 121)⟩,⟨⟨(R u7 Z723 7),Z4164,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1760,Z2568,Z3300⟩,⟨(R u90 Z910 90),(R u101 (R u71 Z1997 71) 101),(R u101 Z2745 101),Z3922⟩⟩,⟨⟨⟨Z190,(R Z4013 u22 22),Z190,Z190⟩,Z1231,Z2254,(R u121 Z2933 121)⟩,⟨⟨Z523,Z4106,Z523,Z523⟩,Z1569,Z2420,Z3211⟩,⟨Z773,Z1846,(R Z2618 u179 179),Z3385⟩,⟨Z958,Z2056,Z2790,(R Z3941 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3965,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1054,(R (R Z2141 u58 58) u170 170),Z2836⟩,⟨⟨(R u71 Z331 71),Z4053,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1385,Z2330,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R Z593 u92 92),Z4130,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u94 Z1647 94),Z2479,Z3262⟩,⟨Z811,(R u101 Z1889 101),(R u60 Z2661 60),Z3670⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3983,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1149 7),(R Z2194 u171 171),Z2886⟩,⟨⟨(R u1 Z389 1),Z4070,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1469 u30 30) u157 157),Z2356,(R u57 Z3106 57)⟩,⟨⟨Z659,Z4148,Z659,Z659⟩,Z1732,(R u121 Z2523 121),Z3278⟩,⟨Z894,(R u101 Z1932 101),(R Z2695 u124 124),(R Z3901 u22 22)⟩⟩,⟨⟨⟨Z178,(R Z4001 u22 22),Z178,Z178⟩,Z1215,(R u60 Z2231 60),(R u57 Z2919 57)⟩,⟨⟨Z479,Z4091,Z479,Z479⟩,(R u94 Z1542 94),Z2388,Z3155⟩,⟨(R u71 Z740 71),Z1773,Z2583,Z3310⟩,⟨Z921,Z2022,Z2754,Z3927⟩⟩,⟨⟨⟨Z287,Z4035,Z287,Z287⟩,(R u57 Z1254 57),Z2262,(R u121 Z2937 121)⟩,⟨⟨Z531,Z4110,Z531,Z531⟩,Z1585,Z2433,(R Z3233 u191 191)⟩,⟨Z785,Z1854,Z2641,Z3413⟩,⟨Z969,(R u57 Z2067 57),Z2795,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3969,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1075 u69 69),Z2154,Z2843⟩,⟨⟨(R u7 Z341 7),Z4057,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1390 u92 92),Z2336,(R u57 Z3010 57)⟩,⟨⟨(R Z597 u92 92),Z4134,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u37 (R u1 Z1677 1) 37),Z2484,Z3266⟩,⟨(R u65 Z840 65),(R u101 Z1895 101),(R u60 Z2667 60),Z3816⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3987,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1165 71),Z2218,Z2892⟩,⟨⟨Z440,Z4074,Z440,Z440⟩,(R u94 Z1477 94),Z2366,(R u57 Z3116 57)⟩,⟨⟨(R u94 Z688 94),Z4153,(R u94 Z688 94),(R u94 Z688 94)⟩,Z1750,Z2537,(R u60 Z3282 60)⟩,⟨(R u90 Z901 90),(R u101 Z1938 101),(R u37 Z2703 37),Z3908⟩⟩,⟨⟨⟨Z182,(R Z4005 u22 22),Z182,Z182⟩,Z1221,(R u60 Z2237 60),(R u57 Z2924 57)⟩,⟨⟨(R u90 Z485 90),Z4096,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u94 Z1550 94),Z2401,(R (R (R Z3181 u30 30) u58 58) u190 190)⟩,⟨(R u71 Z748 71),Z1813,Z2590,(R Z3316 u124 124)⟩,⟨Z935,Z2031,Z2767,Z3931⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4040,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 (R u90 Z1271 90) 121),(R Z2274 u124 124),(R u121 Z2941 121)⟩,⟨⟨Z541,Z4115,Z541,Z541⟩,Z1590,(R Z2458 u176 176),Z3241⟩,⟨Z794,Z1861,Z2645,Z3506⟩,⟨Z1000,(R u57 Z2080 57),Z2803,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3973,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u94 Z1117 94),Z2165,Z2856⟩,⟨⟨(R u71 Z365 71),Z4061,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u60 (R u28 Z1401 28) 60),Z2343,(R u57 Z3015 57)⟩,⟨⟨Z626,Z4139,Z626,Z626⟩,(R u101 (R u65 Z1703 65) 101),Z2488,(R u60 Z3270 60)⟩,⟨(R u65 Z849 65),(R u101 Z1901 101),Z2679,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3991,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1174 71),Z2222,Z2898⟩,⟨⟨Z458,Z4080,Z458,Z458⟩,(R u94 (R u90 Z1532 90) 94),Z2370,(R u121 Z3132 121)⟩,⟨⟨(R u94 Z697 94),Z4158,(R u94 Z697 94),(R u94 Z697 94)⟩,Z1754,(R (R Z2562 u58 58) u178 178),Z3293⟩,⟨(R u90 Z905 90),(R u37 (R u7 Z1971 7) 37),(R u101 Z2729 101),Z3916⟩⟩,⟨⟨⟨Z186,(R Z4009 u22 22),Z186,Z186⟩,Z1226,(R u60 Z2243 60),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z503,Z4102,Z503,Z503⟩,Z1562,Z2412,(R u94 Z3199 94)⟩,⟨Z758,(R Z1839 u164 164),Z2594,Z3324⟩,⟨Z948,Z2051,Z2783,Z3937⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4044,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u121 Z1279 121),(R u101 Z2307 101),(R u121 Z2945 121)⟩,⟨⟨Z573,Z4120,Z573,Z573⟩,Z1598,Z2463,Z3252⟩,⟨Z800,Z1867,(R u60 Z2649 60),Z3635⟩,⟨Z1012,(R u121 Z2102 121),Z2813,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3961 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1022 u92 92),Z2126,Z2832⟩,⟨⟨(R u71 Z327 71),Z4050,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1358,(R u101 Z2317 101),(R u121 (R u90 Z2981 90) 121)⟩,⟨⟨Z581,Z4125,Z581,Z581⟩,(R u94 Z1635 94),Z2474,Z3259⟩,⟨Z805,(R u37 Z1879 37),(R u60 Z2656 60),Z3665⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3979,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1145 7),Z2170,(R Z2881 u184 184)⟩,⟨⟨(R u71 Z370 71),Z4067,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u60 (R u28 Z1414 28) 60),Z2349,(R u121 Z3040 121)⟩,⟨⟨(R Z651 u69 69),Z4145,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1726,(R u57 Z2503 57),(R u60 Z3275 60)⟩,⟨Z880,(R u37 Z1910 37),Z2689,Z3898⟩⟩,⟨⟨⟨Z141,Z3997,Z141,Z141⟩,Z1209,Z2227,Z2909⟩,⟨⟨(R u90 Z476 90),Z4087,(R u90 Z476 90),(R u90 Z476 90)⟩,(R u94 (R u90 Z1539 90) 94),Z2382,(R u121 Z3143 121)⟩,⟨⟨(R u71 Z733 71),Z4167,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1761,Z2577,Z3304⟩,⟨Z913,(R u101 (R u71 Z1999 71) 101),(R u101 Z2746 101),Z3923⟩⟩,⟨⟨⟨Z192,(R Z4015 u22 22),Z192,Z192⟩,Z1232,Z2256,(R u121 Z2934 121)⟩,⟨⟨Z525,Z4107,Z525,Z525⟩,Z1580,Z2427,Z3225⟩,⟨Z774,Z1848,(R Z2619 u179 179),Z3386⟩,⟨Z961,Z2057,Z2791,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3966,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1060,(R (R Z2143 u58 58) u170 170),Z2837⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4054,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1387,Z2332,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z594,Z4131,Z594,Z594⟩,(R Z1657 u92 92),Z2481,Z3263⟩,⟨(R u1 Z814 1),(R u101 Z1890 101),(R u60 Z2662 60),Z3746⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3984,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1158 71),(R Z2195 u171 171),Z2887⟩,⟨⟨(R u65 Z415 65),Z4071,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1470 u30 30) u157 157),Z2358,(R u57 Z3110 57)⟩,⟨⟨(R (R Z675 u30 30) u142 142),Z4149,(R (R Z675 u30 30) u142 142),(R (R Z675 u30 30) u142 142)⟩,Z1734,(R u121 Z2525 121),Z3279⟩,⟨(R u90 Z895 90),(R u101 Z1934 101),(R Z2697 u124 124),(R Z3902 u22 22)⟩⟩,⟨⟨⟨Z179,(R Z4002 u22 22),Z179,Z179⟩,Z1217,(R u60 Z2233 60),(R u57 Z2920 57)⟩,⟨⟨(R u90 Z480 90),Z4092,(R u90 Z480 90),(R u90 Z480 90)⟩,(R u94 (R u90 Z1543 90) 94),Z2389,Z3158⟩,⟨(R u71 Z742 71),Z1787,Z2584,(R Z3311 u124 124)⟩,⟨Z924,Z2025,Z2755,Z3928⟩⟩,⟨⟨⟨Z288,Z4037,Z288,Z288⟩,(R u121 (R u90 Z1265 90) 121),Z2264,(R u121 Z2938 121)⟩,⟨⟨Z535,Z4112,Z535,Z535⟩,Z1586,Z2434,(R Z3234 u191 191)⟩,⟨Z788,Z1855,Z2642,Z3424⟩,⟨Z970,(R u57 Z2070 57),Z2796,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3970,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u94 Z1104 94),Z2158,Z2847⟩,⟨⟨(R u7 Z344 7),Z4058,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1391 u92 92),Z2339,(R u57 Z3011 57)⟩,⟨⟨(R Z598 u92 92),Z4135,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u37 (R u1 Z1678 1) 37),Z2485,Z3267⟩,⟨(R u65 Z843 65),(R u101 Z1896 101),Z2674,Z3820⟩⟩,⟨⟨⟨Z87,Z3988,Z87,Z87⟩,(R u71 Z1167 71),Z2219,Z2894⟩,⟨⟨Z447,Z4075,Z447,Z447⟩,Z1499,Z2367,(R u57 Z3117 57)⟩,⟨⟨(R u94 Z694 94),Z4154,(R u94 Z694 94),(R u94 Z694 94)⟩,Z1751,Z2541,(R u60 Z3283 60)⟩,⟨Z902,(R u101 Z1939 101),(R u37 Z2706 37),Z3909⟩⟩,⟨⟨⟨Z183,(R Z4006 u22 22),Z183,Z183⟩,Z1223,(R u60 Z2239 60),(R u57 Z2925 57)⟩,⟨⟨(R u90 Z486 90),Z4099,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1553,Z2406,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u71 Z749 71),Z1814,Z2591,Z3318⟩,⟨Z938,Z2048,Z2770,Z3932⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4041,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u121 Z1274 121),(R u37 Z2278 37),(R u121 Z2942 121)⟩,⟨⟨Z545,Z4116,Z545,Z545⟩,Z1591,(R Z2460 u176 176),Z3245⟩,⟨Z795,Z1864,Z2646,Z3519⟩,⟨Z1002,(R u121 Z2093 121),Z2806,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3974,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u94 Z1120 94),Z2166,Z2858⟩,⟨⟨(R u71 Z366 71),Z4063,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u60 (R u28 Z1403 28) 60),Z2345,(R u121 Z3036 121)⟩,⟨⟨Z637,Z4140,Z637,Z637⟩,(R u101 (R u65 Z1704 65) 101),(R u57 Z2490 57),(R u60 Z3271 60)⟩,⟨(R u65 Z853 65),(R u101 (R Z1904 u69 69) 101),Z2680,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3992,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1175 71),Z2223,Z2902⟩,⟨⟨(R Z461 u26 26),Z4083,(R Z461 u26 26),(R Z461 u26 26)⟩,(R u94 (R u90 Z1533 90) 94),Z2372,(R u121 Z3136 121)⟩,⟨⟨(R u94 Z698 94),Z4160,(R u94 Z698 94),(R u94 Z698 94)⟩,Z1755,(R (R Z2563 u58 58) u178 178),Z3294⟩,⟨Z906,(R u37 (R u7 Z1973 7) 37),(R u101 Z2734 101),Z3919⟩⟩,⟨⟨⟨Z187,(R Z4010 u22 22),Z187,Z187⟩,Z1227,Z2250,(R u121 Z2930 121)⟩,⟨⟨Z514,Z4103,Z514,Z514⟩,Z1563,Z2414,(R u94 Z3200 94)⟩,⟨Z759,(R Z1842 u164 164),Z2606,Z3327⟩,⟨Z950,Z2053,Z2784,Z3938⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4045,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u121 Z1280 121),(R u101 Z2310 101),(R u121 Z2977 121)⟩,⟨⟨Z574,Z4121,Z574,Z574⟩,Z1603,Z2464,Z3253⟩,⟨Z801,Z1868,Z2650,Z3645⟩,⟨(R Z1017 u92 92),(R u121 Z2106 121),Z2815,Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3963,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1046 u5 5) u22 22),(R (R Z2138 u58 58) u170 170),Z2833⟩,⟨⟨(R u71 Z328 71),Z4051,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1378,Z2325,(R u121 (R u90 Z2982 90) 121)⟩,⟨⟨Z583,Z4128,Z583,Z583⟩,(R u94 Z1636 94),Z2476,Z3260⟩,⟨Z808,(R u37 Z1880 37),(R u60 Z2658 60),Z3666⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3980 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1146 7),(R Z2191 u171 171),(R Z2884 u184 184)⟩,⟨⟨Z386,Z4068,Z386,Z386⟩,Z1447,Z2351,(R u121 Z3041 121)⟩,⟨⟨Z652,Z4146,Z652,Z652⟩,Z1728,(R u121 Z2516 121),(R u60 Z3276 60)⟩,⟨Z891,(R u37 Z1911 37),Z2692,Z3899⟩⟩,⟨⟨⟨Z160,Z3998,Z160,Z160⟩,Z1212,Z2228,Z2910⟩,⟨⟨Z477,Z4088,Z477,Z477⟩,(R u94 Z1540 94),Z2383,(R u121 Z3144 121)⟩,⟨(R u71 Z736 71),Z1763,Z2578,Z3305⟩,⟨Z917,(R u101 (R u71 Z2000 71) 101),Z2748,Z3924⟩⟩,⟨⟨⟨Z284,(R Z4016 u22 22),Z284,Z284⟩,Z1235,Z2258,(R u121 Z2935 121)⟩,⟨⟨Z526,Z4108,Z526,Z526⟩,Z1583,Z2430,Z3231⟩,⟨Z777,Z1851,(R Z2620 u179 179),Z3388⟩,⟨Z964,Z2060,Z2792,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3967,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1070 u69 69),Z2144,Z2839⟩,⟨⟨Z334,Z4055,Z334,Z334⟩,(R Z1388 u92 92),Z2333,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R Z595 u92 92),Z4132,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u37 (R u1 Z1666 1) 37),Z2482,Z3264⟩,⟨(R u1 Z817 1),(R u101 Z1891 101),(R u60 Z2664 60),Z3752⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3985,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1161 71),Z2201,Z2888⟩,⟨⟨(R u65 Z424 65),Z4072,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1471 u30 30) u157 157),Z2359,(R u57 Z3111 57)⟩,⟨⟨(R u94 Z681 94),Z4151,(R u94 Z681 94),(R u94 Z681 94)⟩,Z1735,(R u121 Z2529 121),Z3280⟩,⟨Z897,(R u101 Z1936 101),(R Z2698 u124 124),Z3906⟩⟩,⟨⟨⟨Z180,(R Z4003 u22 22),Z180,Z180⟩,Z1219,Z2234,(R u57 Z2921 57)⟩,⟨⟨Z481,Z4093,Z481,Z481⟩,(R u94 (R u90 Z1544 90) 94),Z2392,(R (R Z3179 u58 58) u190 190)⟩,⟨(R u71 Z745 71),Z1788,Z2588,(R Z3312 u124 124)⟩,⟨Z926,Z2028,Z2758,Z3929⟩⟩,⟨⟨⟨Z289,Z4038,Z289,Z289⟩,(R u121 (R u90 Z1268 90) 121),Z2267,(R u121 Z2939 121)⟩,⟨⟨Z538,Z4113,Z538,Z538⟩,Z1588,Z2435,(R Z3235 u191 191)⟩,⟨Z790,Z1858,Z2643,Z3427⟩,⟨Z997,(R u57 Z2074 57),Z2798,Z3949⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3971,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1109,Z2161,Z2850⟩,⟨⟨(R u71 Z362 71),Z4059,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1392 u92 92),Z2341,(R u57 Z3013 57)⟩,⟨⟨Z602,Z4136,Z602,Z602⟩,(R u101 (R u65 Z1692 65) 101),Z2486,Z3268⟩,⟨(R u65 Z845 65),(R u101 Z1898 101),Z2676,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3989,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1169 71),Z2220,Z2896⟩,⟨⟨Z453,Z4077,Z453,Z453⟩,(R u94 (R u90 Z1527 90) 94),Z2368,(R u57 Z3118 57)⟩,⟨⟨(R u94 Z695 94),Z4156,(R u94 Z695 94),(R u94 Z695 94)⟩,Z1752,Z2547,Z3284⟩,⟨Z903,(R u101 Z1940 101),(R u37 Z2712 37),Z3910⟩⟩,⟨⟨⟨Z184,(R Z4007 u22 22),Z184,Z184⟩,Z1224,(R u60 Z2240 60),(R u57 Z2926 57)⟩,⟨⟨Z488,Z4100,Z488,Z488⟩,Z1557,Z2409,(R (R (R Z3184 u30 30) u58 58) u190 190)⟩,⟨(R u71 Z751 71),Z1817,Z2592,Z3321⟩,⟨Z945,Z2049,(R Z2776 u22 22),Z3935⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4042,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u121 Z1276 121),(R Z2299 u173 173),(R u121 Z2943 121)⟩,⟨⟨Z546,Z4117,Z546,Z546⟩,Z1592,(R Z2461 u176 176),Z3246⟩,⟨Z797,Z1865,Z2647,Z3613⟩,⟨Z1003,(R u121 Z2096 121),Z2807,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3975,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1121,Z2167,Z2859⟩,⟨⟨(R u71 Z367 71),Z4064,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u60 (R u28 Z1404 28) 60),Z2346,(R u121 Z3037 121)⟩,⟨⟨Z638,Z4141,Z638,Z638⟩,Z1712,(R u57 Z2493 57),Z3272⟩,⟨(R u65 Z856 65),(R u37 Z1906 37),Z2683,Z3895⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3993,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1177,Z2224,Z2906⟩,⟨⟨Z467,Z4084,Z467,Z467⟩,(R u94 Z1534 94),Z2374,(R u121 Z3137 121)⟩,⟨⟨Z700,Z4161,Z700,Z700⟩,Z1758,(R (R Z2565 u58 58) u178 178),Z3298⟩,⟨(R u90 Z907 90),(R u37 (R u7 Z1974 7) 37),(R u101 Z2738 101),Z3920⟩⟩,⟨⟨⟨Z188,(R Z4011 u22 22),Z188,Z188⟩,Z1228,Z2251,(R u121 Z2931 121)⟩,⟨⟨Z520,Z4104,Z520,Z520⟩,Z1566,Z2415,(R u94 Z3204 94)⟩,⟨Z768,(R Z1843 u164 164),(R Z2615 u179 179),Z3328⟩,⟨Z952,Z2054,Z2786,Z3939⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4046,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u94 (R u90 Z1331 90) 94),(R u101 Z2311 101),(R u121 Z2978 121)⟩,⟨⟨Z576,Z4122,Z576,Z576⟩,Z1606,Z2465,Z3255⟩,⟨Z802,Z1869,(R u60 Z2652 60),Z3651⟩,⟨(R Z1018 u92 92),(R u121 Z2109 121),Z2817,Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3964,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1050,(R (R Z2140 u58 58) u170 170),Z2834⟩,⟨⟨(R u71 Z330 71),Z4052,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1384,Z2329,Z2999⟩,⟨⟨Z587,Z4129,Z587,Z587⟩,Z1641,Z2477,Z3261⟩,⟨Z809,(R u37 (R Z1888 u5 5) 37),Z2659,Z3668⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3982,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u7 Z1148 7),(R Z2193 u171 171),(R Z2885 u184 184)⟩,⟨⟨Z387,Z4069,Z387,Z387⟩,(R (R Z1468 u30 30) u157 157),Z2353,Z3105⟩,⟨⟨Z653,Z4147,Z653,Z653⟩,Z1729,(R u121 Z2519 121),(R u60 Z3277 60)⟩,⟨(R u90 Z892 90),(R u37 Z1913 37),(R Z2694 u124 124),Z3900⟩⟩,⟨⟨⟨Z161,(R Z4000 u22 22),Z161,Z161⟩,Z1213,(R u60 Z2229 60),Z2911⟩,⟨⟨(R u90 Z478 90),Z4090,(R u90 Z478 90),(R u90 Z478 90)⟩,(R u94 Z1541 94),Z2385,(R u121 Z3149 121)⟩,⟨(R u71 Z739 71),Z1765,Z2579,Z3306⟩,⟨Z919,Z2011,Z2753,Z3926⟩⟩,⟨⟨⟨Z285,Z4034,Z285,Z285⟩,(R u57 Z1253 57),Z2260,(R u121 Z2936 121)⟩,⟨⟨Z529,Z4109,Z529,Z529⟩,Z1584,Z2432,(R Z3232 u191 191)⟩,⟨Z778,Z1853,Z2630,Z3390⟩,⟨Z966,Z2064,Z2794,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3968,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1073 u69 69),Z2145,Z2841⟩,⟨⟨(R u7 Z340 7),Z4056,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1389 u92 92),Z2335,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R Z596 u92 92),Z4133,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u37 (R u1 Z1672 1) 37),Z2483,(R u60 Z3265 60)⟩,⟨(R u1 Z823 1),(R u101 Z1892 101),(R u60 Z2665 60),Z3756⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3986,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1163 71),Z2217,Z2889⟩,⟨⟨Z436,Z4073,Z436,Z436⟩,(R u94 Z1475 94),Z2361,(R u57 Z3112 57)⟩,⟨⟨(R u94 Z686 94),Z4152,(R u94 Z686 94),(R u94 Z686 94)⟩,Z1749,(R u121 Z2532 121),(R u60 Z3281 60)⟩,⟨(R u90 Z899 90),(R u101 Z1937 101),(R Z2699 u124 124),Z3907⟩⟩,⟨⟨⟨Z181,(R Z4004 u22 22),Z181,Z181⟩,Z1220,(R u60 Z2235 60),(R u57 Z2923 57)⟩,⟨⟨(R u90 Z482 90),Z4094,(R u90 Z482 90),(R u90 Z482 90)⟩,(R u94 (R u90 Z1545 90) 94),Z2394,(R (R (R Z3180 u30 30) u58 58) u190 190)⟩,⟨(R u71 Z746 71),Z1799,Z2589,(R Z3313 u124 124)⟩,⟨Z932,Z2029,Z2764,Z3930⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4039,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u121 (R u90 Z1270 90) 121),(R Z2270 u124 124),(R u121 Z2940 121)⟩,⟨⟨Z540,Z4114,Z540,Z540⟩,Z1589,(R Z2456 u176 176),(R Z3236 u191 191)⟩,⟨Z791,Z1859,Z2644,Z3501⟩,⟨Z999,(R u57 Z2076 57),Z2799,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3972,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u94 Z1111 94),Z2164,Z2855⟩,⟨⟨(R u71 Z363 71),Z4060,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1393,Z2342,(R u57 Z3014 57)⟩,⟨⟨Z609,Z4138,Z609,Z609⟩,(R u101 (R u65 Z1698 65) 101),Z2487,(R u60 Z3269 60)⟩,⟨(R u65 Z847 65),(R u101 Z1899 101),Z2677,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3990,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1172 71),Z2221,Z2897⟩,⟨⟨Z455,Z4078,Z455,Z455⟩,(R u94 (R u90 Z1531 90) 94),Z2369,(R u57 Z3124 57)⟩,⟨⟨Z696,Z4157,Z696,Z696⟩,Z1753,Z2553,Z3292⟩,⟨(R u90 Z904 90),(R u37 (R u7 Z1962 7) 37),(R Z2722 u181 181),Z3914⟩⟩,⟨⟨⟨Z185,(R Z4008 u22 22),Z185,Z185⟩,Z1225,(R u60 Z2242 60),(R u57 Z2927 57)⟩,⟨⟨Z493,Z4101,Z493,Z493⟩,Z1560,Z2411,(R u94 Z3197 94)⟩,⟨Z754,Z1818,Z2593,Z3322⟩,⟨Z947,Z2050,Z2780,Z3936⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4043,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u121 Z1277 121),(R u101 Z2304 101),(R u121 Z2944 121)⟩,⟨⟨(R Z568 u140 140),Z4119,(R Z568 u140 140),(R Z568 u140 140)⟩,Z1597,Z2462,Z3247⟩,⟨Z799,Z1866,Z2648,Z3632⟩,⟨Z1006,(R u121 Z2100 121),Z2811,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3976,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1125,Z2168,Z2862⟩,⟨⟨(R u71 Z368 71),Z4065,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u60 (R u28 Z1412 28) 60),Z2347,(R u121 Z3038 121)⟩,⟨⟨(R Z646 u69 69),Z4142,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1723,(R u57 Z2497 57),Z3273⟩,⟨Z859,(R u37 Z1907 37),Z2685,Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3994,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1182,Z2225,Z2907⟩,⟨⟨(R u90 Z469 90),Z4085,(R u90 Z469 90),(R u90 Z469 90)⟩,(R u94 (R u90 Z1537 90) 94),Z2379,(R u121 Z3138 121)⟩,⟨⟨(R u7 Z710 7),Z4163,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1759,(R (R Z2567 u58 58) u178 178),Z3299⟩,⟨(R u90 Z908 90),(R u101 (R u71 Z1988 71) 101),(R u101 Z2740 101),Z3921⟩⟩,⟨⟨⟨Z189,(R Z4012 u22 22),Z189,Z189⟩,Z1229,Z2253,(R u121 Z2932 121)⟩,⟨⟨Z522,Z4105,Z522,Z522⟩,Z1568,Z2418,Z3205⟩,⟨Z772,Z1845,(R Z2616 u179 179),Z3384⟩,⟨Z954,Z2055,Z2788,Z3940⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4048,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R u90 Z1338 90) u92 92),(R u101 Z2313 101),(R u121 (R u90 Z2979 90) 121)⟩,⟨⟨Z577,Z4123,Z577,Z577⟩,(R (R Z1630 u30 30) u160 160),Z2472,Z3257⟩,⟨Z803,Z1870,Z2653,Z3661⟩,⟨(R Z1020 u92 92),Z2112,Z2824,Z3959⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480403 ok2480403)
