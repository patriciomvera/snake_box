import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2337980 : Store4 := (node (node (node (node (node (lf 155653) (lf 10994736874783114616866) (lf 6107603027) (lf 7986798647)) (node (lf 1269907) (lf 3557187619) (lf 14832853203) (lf 3227927)) (node (lf 6241394717) (lf 483357) (lf 13060772241828668530722) (lf 3244399)) (node (lf 11476983971) (lf 46734143692805) (lf 9224444023324234498218) (lf 1490998))) (node (node (lf 1122313) (lf 97318390292621) (lf 14295916741) (lf 17114816747)) (node (lf 14295474309) (lf 1482805) (lf 123709890977949) (lf 3227943)) (node (lf 4228112407) (lf 69823350956063) (lf 486444291670442020) (lf 123155503644696)) (node (lf 95119098552483) (lf 14362935495) (lf 69826438291503) (lf 1572928))) (node (node (lf 900803498022609028) (lf 7449468971) (lf 5973401685) (lf 572022031244836926)) (node (lf 10256777044239291965458) (lf 9076653869361651925158) (lf 69825364451415) (lf 3277119)) (node (lf 53328528793625) (lf 106115691372703) (lf 9076870068535266394278) (lf 139648446742556)) (node (lf 30239724216359) (lf 8560262142083443753096) (lf 811091) (lf 125359358771296))) (node (node (lf 5435957261) (lf 35737416622121) (lf 5973286937) (lf 3252619)) (node (lf 48380659310600) (lf 864792845495894168) (lf 436899747296051232) (lf 3293515)) (node (lf 123708011454623) (lf 4362477601) (lf 128108608659657) (lf 109963242962996)) (node (lf 1035923583082487970) (lf 14832738501) (lf 1859795) (lf 1035923583082487970)))) (node (node (node (lf 1204357) (lf 129204227498147) (lf 6107586579) (lf 17114783927)) (node (lf 12147957907) (lf 3691405331) (lf 1810525) (lf 3244315)) (node (lf 10537361549) (lf 532525) (lf 15772475619) (lf 3252619)) (node (lf 29139809902627) (lf 11953940561512800755716) (lf 7315693645) (lf 116560715481146))) (node (node (lf 22541666230281) (lf 130303739125901) (lf 4353854988144777773126) (lf 16846119099)) (node (lf 954862087250788484) (lf 1098979476296319140) (lf 121510330736797) (lf 3195179)) (node (lf 10805829787) (lf 69823216705583) (lf 9003056068993060733092) (lf 92369446043676)) (node (lf 125906229436579) (lf 44535120453701) (lf 140203773452463) (lf 125357748158536))) (node (node (lf 95118293049477) (lf 11879702695) (lf 53332287348761) (lf 9445881521099733975230)) (node (lf 118208171548823) (lf 9076653868811560468630) (lf 123710025195735) (lf 3227973)) (node (lf 53328528777233) (lf 105015911309487) (lf 9076870067985174806694) (lf 116559507521576)) (node (lf 56628540203047) (lf 1925339) (lf 2023669) (lf 139653278580836))) (node (node (lf 3288604689) (lf 11215908654132681342992) (lf 123709622509769) (lf 3350935)) (node (lf 14564139161) (lf 4501284809600976371738) (lf 8302034753247350751392) (lf 3342673)) (node (lf 123708011454621) (lf 141300197744817) (lf 1925227) (lf 125356405981236)) (node (lf 22542605918217) (lf 14832738445) (lf 16443547861) (lf 22542605918217)))) (node (node (node (lf 2483101701) (lf 1053937981860438178) (lf 14698602707) (lf 1144050110474928310)) (node (lf 14295670931) (lf 12550840499) (lf 6510321749) (lf 3293473)) (node (lf 14832345229) (lf 368669) (lf 57731139264549) (lf 94568200896536)) (node (lf 24741763391493) (lf 125908377247941) (lf 130307497500845) (lf 1523770))) (node (node (lf 9740061028098951421956) (lf 1062946280693907596) (lf 9076798002144061571270) (lf 69827243663455)) (node (lf 47830433718291) (lf 30239992635415) (lf 1008927826794610844) (lf 3309873)) (node (lf 12819095707) (lf 96111964126363120197550110) (lf 61029808365639) (lf 102265050841116)) (node (lf 125906229469349) (lf 3837319128084159971396) (lf 139654017630382) (lf 123159530176596))) (node (node (lf 385041) (lf 12819226795) (lf 53332287332425) (lf 141304358772929)) (node (lf 819742003801809042) (lf 106115288719529) (lf 140202699579551) (lf 3211591)) (node (lf 53330676293657) (lf 140200551866527) (lf 57731273498665) (lf 105564659515436)) (node (lf 100616656707747) (lf 6241787981) (lf 2007219) (lf 100616656707747))) (node (node (lf 14027071633) (lf 106114751766697) (lf 119311307448473) (lf 3195149)) (node (lf 102815008792731) (lf 1126004372998078618) (lf 9445746396616225063072) (lf 3277149)) (node (lf 123708011454609) (lf 1153027620231119024) (lf 8255299691) (lf 102266795671606)) (node (lf 468400752277356552) (lf 53331750395921) (lf 1040503) (lf 468400752277356552)))) (node (node (node (lf 1155205) (lf 7315267629) (lf 414379549934633028) (lf 1007675)) (node (lf 12147957893) (lf 12282388643) (lf 6241820749) (lf 3260709)) (node (lf 4228128799) (lf 35738356211759) (lf 59930162274341) (lf 105563317338136)) (node (lf 55528088969221) (lf 179226167279687) (lf 130307430383788) (lf 117660629778496))) (node (node (lf 92919001325701) (lf 3288719399) (lf 9076798002144061472918) (lf 572024230805094494)) (node (lf 47832446984211) (lf 531458844581576726) (lf 53332690034719) (lf 3309885)) (node (lf 14966841503) (lf 106115691405487) (lf 4353900032388126785574) (lf 117658213859356)) (node (lf 1368103) (lf 114912455614601) (lf 974899) (lf 125358687682646))) (node (node (lf 1433759) (lf 16040583343) (lf 48933972287513) (lf 3162371)) (node (lf 48929945346057) (lf 106115288703129) (lf 53332690051105) (lf 3162443)) (node (lf 106113677910173) (lf 1581121) (lf 7047258185) (lf 1409068)) (node (lf 100617059360931) (lf 3984911095072614285324) (lf 2023603) (lf 100617059360931))) (node (node (lf 1812127763) (lf 797232803100295312) (lf 6376104027) (lf 3260687)) (node (lf 981871590655615122) (lf 532539) (lf 6778806307) (lf 3195235)) (node (lf 2886000675) (lf 1153027619828400288) (lf 16040960235) (lf 117659958689846)) (node (lf 8560118005452542083208) (lf 123709085556881) (lf 8523800679) (lf 8560118005452542083208))))) (node (node (node (node (lf 286725) (lf 10994736881380318609451) (lf 5704933395) (lf 7986667575)) (node (lf 1466515) (lf 3557187603) (lf 16846135515) (lf 3277079)) (node (lf 414348759850500108) (lf 4362510381) (lf 15504023779) (lf 3285391)) (node (lf 8338730055520019054755) (lf 55531042086981) (lf 1941613) (lf 139650191573046))) (node (node (lf 22541666164741) (lf 130304007577771) (lf 9003002018649834406084) (lf 17114816731)) (node (lf 14295670941) (lf 3557179428) (lf 123709890928845) (lf 3260711)) (node (lf 6375596055) (lf 34638576148527) (lf 486445941139210276) (lf 126454038577176)) (node (lf 99517145063587) (lf 15436677319) (lf 1648378493627318318) (lf 139650862661696))) (node (node (lf 9887797121270329483268) (lf 7449468967) (lf 48934106603545) (lf 140204578693311)) (node (lf 100615582834835) (lf 9076653869361651925142) (lf 69825364418591) (lf 3350935)) (node (lf 53330676293663) (lf 140200686117047) (lf 8781695141208057757862) (lf 98967321215016)) (node (lf 56628003282983) (lf 181426532859980) (lf 811059) (lf 1835104))) (node (node (lf 2214731785) (lf 26941055115281) (lf 123709622509781) (lf 3260675)) (node (lf 12416393367) (lf 864792845361676440) (lf 123710025179297) (lf 3342667)) (node (lf 88521223381137) (lf 35738289045536) (lf 128108608659625) (lf 116560312827956)) (node (lf 1035927981531660455) (lf 15906480325) (lf 1859763) (lf 1035927981531660455)))) (node (node (node (lf 1335429) (lf 129205167038635) (lf 12470404365078758055954) (lf 16577781975)) (node (lf 14295441555) (lf 3959840803) (lf 53332555817045) (lf 3277083)) (node (lf 14832345243) (lf 532509) (lf 15504007331) (lf 3187075)) (node (lf 55528088969251) (lf 117111747322053) (lf 7315693613) (lf 117660227125306))) (node (node (lf 40133852274697) (lf 130303739076749) (lf 4353854988144777773078) (lf 893021)) (node (lf 954862087519223940) (lf 1499191) (lf 1008927827197329612) (lf 3309867)) (node (lf 10805829783) (lf 69823216705567) (lf 9003074083391570215076) (lf 94568469331996)) (node (lf 99517413531813) (lf 40136939708425) (lf 139654017663206) (lf 1638472))) (node (node (lf 112711552966797) (lf 12819243183) (lf 5973401673) (lf 9445881521099197104318)) (node (lf 118209782161559) (lf 106115288719541) (lf 140202833862875) (lf 3293509)) (node (lf 53330676293661) (lf 105015911309471) (lf 1908841) (lf 1376296)) (node (lf 10847144907794660253730) (lf 15705260236) (lf 2056437) (lf 1884262))) (node (node (lf 5436088337) (lf 97318524526761) (lf 123709622509721) (lf 3178761)) (node (lf 7969822190145161576584) (lf 105015911211163) (lf 9445746397716005191840) (lf 3227987)) (node (lf 106113677861009) (lf 106115288670369) (lf 7449976939) (lf 126455917625396)) (node (lf 468400752277372964) (lf 15906480269) (lf 16443547829) (lf 468400752277372964)))) (node (node (node (lf 4630585349) (lf 1417261) (lf 14430134419) (lf 1040507)) (node (lf 10537345157) (lf 12148170915) (lf 53332555767837) (lf 3326241)) (node (lf 990879889489084556) (lf 11658630516849915559964) (lf 59930162520133) (lf 98966247473176)) (node (lf 55528357437477) (lf 1026932878649892996) (lf 130307833233612) (lf 139650460008506))) (node (node (lf 9740205143287027277828) (lf 1062944631225090188) (lf 8191327264458147414166) (lf 69827243663423)) (node (lf 30238650343447) (lf 34638307581975) (lf 1826911) (lf 3195197)) (node (lf 14966579355) (lf 96114251527134608856825886) (lf 61029808136231) (lf 105563585773596)) (node (lf 99517413499013) (lf 3837319124235667931144) (lf 1007735) (lf 1736788))) (node (node (lf 148437157003280) (lf 16040452267) (lf 6510288981) (lf 17249059040)) (node (lf 963857191877664914) (lf 106115288719513) (lf 1144037465621479582) (lf 3227975)) (node (lf 53330676293649) (lf 9371810785588751483038) (lf 7047274569) (lf 116559775957036)) (node (lf 127004935774371) (lf 7315529805) (lf 2056439) (lf 127004935774371))) (node (node (lf 14027202705) (lf 97318390276241) (lf 123709622395033) (lf 3162383)) (node (lf 102814874558611) (lf 1126004372998013082) (lf 1859683) (lf 3211615)) (node (lf 1335331) (lf 1153027620231119008) (lf 7449960491) (lf 105565330604086)) (node (lf 101716168335497) (lf 53331750363153) (lf 974951) (lf 101716168335497)))) (node (node (node (lf 13221601413) (lf 7315234853) (lf 50583441154130) (lf 8523833451)) (node (lf 14295441541) (lf 12282388627) (lf 6241820701) (lf 3309861)) (node (lf 6375612447) (lf 35738356211743) (lf 486445941139456068) (lf 109961363914776)) (node (lf 55528894275589) (lf 179227241021511) (lf 1957999) (lf 123158187999296))) (node (node (lf 110511187435657) (lf 4228259887) (lf 9076798001593970114710) (lf 572024230805094462)) (node (lf 47832447049751) (lf 531454995955236886) (lf 69825498701911) (lf 3326269)) (node (lf 1318945) (lf 106115691405471) (lf 4353927054535982366758) (lf 123155772080156)) (node (lf 25841275035683) (lf 128107668906183) (lf 1007715) (lf 126458199326806))) (node (node (lf 11678236816) (lf 8781505959783715651750) (lf 5973385241) (lf 3187075)) (node (lf 48380659310614) (lf 101716973658265) (lf 436900847076180048) (lf 3195211)) (node (lf 123705863954589) (lf 4362592305) (lf 7047258153) (lf 100067638165556)) (node (lf 127005875298467) (lf 14027432133) (lf 2056419) (lf 127005875298467))) (node (node (lf 3422740499) (lf 864788446912512144) (lf 6376087579) (lf 3293455)) (node (lf 981886983952621714) (lf 3959857181) (lf 7181492323) (lf 3178861)) (node (lf 3422904355) (lf 1613893) (lf 16846266603) (lf 123157516910646)) (node (lf 8560118009301034107016) (lf 123709085524113) (lf 8523800663) (lf 8560118009301034107016))))) (node (node (node (node (lf 286739) (lf 102816082665643) (lf 6107619411) (lf 17114783975)) (node (lf 10403111059) (lf 3959873587) (lf 14832853147) (lf 3326231)) (node (lf 10805813403) (lf 4362510365) (lf 15772459235) (lf 3309935)) (node (lf 1351717) (lf 55531042021381) (lf 7315742821) (lf 105565599039546))) (node (node (lf 40133852209157) (lf 95119232770189) (lf 47834326425623) (lf 17114816699)) (node (lf 14295670917) (lf 12416622757) (lf 123709890928797) (lf 3309863)) (node (lf 6375858207) (lf 34638576148511) (lf 9003074085041039229124) (lf 1245208)) (node (lf 99517413499043) (lf 15436792007) (lf 1648386740300070958) (lf 117661166649416))) (node (node (lf 95117487743109) (lf 7449600047) (lf 53332287348809) (lf 9445881521099734106334)) (node (lf 118207768879251) (lf 9076626847213796245654) (lf 12913153249393756520478) (lf 3178821)) (node (lf 18143888220177) (lf 140200686117039) (lf 9076843046387410583718) (lf 102265856147496)) (node (lf 56628540153895) (lf 1794253) (lf 679987) (lf 139653010145376))) (node (node (lf 3288473609) (lf 35737416572945) (lf 119311441764553) (lf 3285391)) (node (lf 14563877015) (lf 1531963) (lf 141302345490641) (lf 3178833)) (node (lf 106113677893785) (lf 106115691389105) (lf 128108608430249) (lf 117659824472116)) (node (lf 1035927981531652258) (lf 13758931085) (lf 1728691) (lf 1035927981531652258)))) (node (node (node (lf 1335443) (lf 102816082649251) (lf 14430150867) (lf 16577781943)) (node (lf 12147990675) (lf 3959840787) (lf 6510321755) (lf 3326235)) (node (lf 121506572230797) (lf 434221) (lf 15772442787) (lf 3219847)) (node (lf 55528894275619) (lf 125907840344261) (lf 13429720636300764741676) (lf 123157785346106))) (node (node (lf 40134926016521) (lf 792728653582860428) (lf 4353827965996922093590) (lf 8188166236)) (node (lf 1237015) (lf 34638307680295) (lf 1008927827197329564) (lf 3178801)) (node (lf 12819112095) (lf 69823216672815) (lf 1892455) (lf 98966515908636)) (node (lf 95119098552453) (lf 44535120453641) (lf 131407344877742) (lf 139651399532616))) (node (node (lf 918820095555379332) (lf 16040468655) (lf 48934106505241) (lf 9445881518900173848766)) (node (lf 118209782145171) (lf 101717107974313) (lf 140202833862871) (lf 3342661)) (node (lf 35736342700049) (lf 140200551866551) (lf 7047274597) (lf 98967589650476)) (node (lf 10847144912193109418018) (lf 1679437) (lf 2007267) (lf 139653412798566))) (node (node (lf 5436219409) (lf 106114751783085) (lf 119311441666201) (lf 3211529)) (node (lf 10404368998033204142098) (lf 855786745484361882) (lf 9445746397716005126304) (lf 3277139)) (node (lf 123705863905425) (lf 141300197695665) (lf 7315742819) (lf 1474612)) (node (lf 468396903785332744) (lf 1712209) (lf 16443416757) (lf 468396903785332744)))) (node (node (node (lf 4630814725) (lf 3288703013) (lf 1744981) (lf 1007723)) (node (lf 12147990681) (lf 12148170899) (lf 6510321741) (lf 3178789)) (node (lf 1302559) (lf 1564735) (lf 55531981545509) (lf 100065759117336)) (node (lf 29139809902597) (lf 1630279) (lf 130307833233580) (lf 109964048269376))) (node (node (lf 9740205152083120300036) (lf 1062946280693858444) (lf 9076798002144061571222) (lf 69827243532351)) (node (lf 47830836387863) (lf 279253416822489110) (lf 53332690034775) (lf 3244349)) (node (lf 12819095703) (lf 96114251527134608588390430) (lf 4353927054535982596166) (lf 109961632350236)) (node (lf 125906229502117) (lf 3837319128084159971336) (lf 974947) (lf 139652204838996))) (node (node (lf 1302673) (lf 12819226791) (lf 53332287332377) (lf 17249059008)) (node (lf 1253401) (lf 101717107875993) (lf 1144036915530088606) (lf 3260743)) (node (lf 87045020344130017658339344) (lf 9371810785588483047582) (lf 7047274537) (lf 117659287601196)) (node (lf 100617059377319) (lf 6241755205) (lf 2023651) (lf 100617059377319))) (node (node (lf 7674638256168252833928) (lf 106114751766673) (lf 1008925627905638600) (lf 3211535)) (node (lf 120409073885339) (lf 1126002723126591642) (lf 6913040483) (lf 3277151)) (node (lf 2617548835) (lf 1153027620231053472) (lf 7181459499) (lf 109963377180726)) (node (lf 6789194545579406164104) (lf 1513254010118275088) (lf 974935) (lf 6789194545579406164104)))) (node (node (node (lf 1351813) (lf 3984712917445207425036) (lf 48384216547396) (lf 8523833435)) (node (lf 14295670937) (lf 12550824099) (lf 105180088500219139439820828) (lf 3162407)) (node (lf 2080595991) (lf 69823350956087) (lf 486445941139456036) (lf 116558433779736)) (node (lf 88253503491431971867082756) (lf 179227241136199) (lf 69826438324327) (lf 125357211287616))) (node (node (lf 110512261177481) (lf 7449485359) (lf 1777753) (lf 572024230804963390)) (node (lf 10256632915856673923090) (lf 531458844581478422) (lf 53332690001951) (lf 3162431)) (node (lf 18144022470681) (lf 140200686117051) (lf 131407277777063) (lf 126454307012636)) (node (lf 30239321546787) (lf 128107132035209) (lf 1007699) (lf 1753174))) (node (node (lf 1187857) (lf 1450033) (lf 53332287234073) (lf 3195139)) (node (lf 48380189523976) (lf 106115288604825) (lf 436900847076180000) (lf 3244363)) (node (lf 106113677910169) (lf 4362592289) (lf 57731139051561) (lf 102266661453876)) (node (lf 127005875364007) (lf 14832771277) (lf 2056403) (lf 127005875364007))) (node (node (lf 5570224147) (lf 1466419) (lf 4501428942933745877018) (lf 3326223)) (node (lf 1286173) (lf 483381) (lf 6913024035) (lf 3309933)) (node (lf 3615787041520735256611) (lf 46734412161093) (lf 15906726059) (lf 125356540198966)) (node (lf 32438747488291) (lf 1728595) (lf 8523800631) (lf 32438747488291))))) (node (node (node (node (lf 141839281831940) (lf 102815948431523) (lf 5839151123) (lf 17114783959)) (node (lf 10537345171) (lf 3691405347) (lf 14967070875) (lf 3195163)) (node (lf 88521223397517) (lf 532533) (lf 15369789603) (lf 3342703)) (node (lf 24741763391523) (lf 11953868503918762827780) (lf 59930565189677) (lf 109963645616186))) (node (node (lf 40134925950981) (lf 130303739125925) (lf 52232641372183) (lf 16846250171)) (node (lf 954848893111255172) (lf 16443154597) (lf 123709890863261) (lf 3326247)) (node (lf 3468267126628559306774) (lf 69823216705591) (lf 9003074085041039229092) (lf 139648178307096)) (node (lf 125905692565667) (lf 1646665) (lf 140203773485287) (lf 123158724870216))) (node (node (lf 95118293082253) (lf 11879702699) (lf 6510288983) (lf 9445881521099734106302)) (node (lf 100615985504407) (lf 9076653869361651826838) (lf 12913288357382577635358) (lf 3195205)) (node (lf 53328528777241) (lf 140200686117023) (lf 9076870068535266164902) (lf 105564391079976)) (node (lf 56628540137507) (lf 1925325) (lf 549504032302579762) (lf 1867876))) (node (node (lf 5435957257) (lf 11215841098488869093392) (lf 119311441764505) (lf 3326211)) (node (lf 12416393353) (lf 3959840811) (lf 9445746397716005191888) (lf 3211601)) (node (lf 106113677893777) (lf 141300197744825) (lf 128108407095464) (lf 123157382692916)) (node (lf 1384489) (lf 15906611405) (lf 9224480056518695862450) (lf 1384489)))) (node (node (node (lf 10872832132) (lf 129205167022243) (lf 14698586323) (lf 16577650871)) (node (lf 14295474323) (lf 12282405043) (lf 6241869909) (lf 3178785)) (node (lf 14832378013) (lf 434205) (lf 1876069) (lf 85772107743256)) (node (lf 29140078370853) (lf 125908377215173) (lf 130307900350637) (lf 126456320278586))) (node (node (lf 40134926082057) (lf 1062946280693907620) (lf 4353854988144777674774) (lf 2089087)) (node (lf 30238247673875) (lf 34638307680279) (lf 995415378645057692) (lf 3211569)) (node (lf 10671579287) (lf 69823216672799) (lf 61029942616135) (lf 100066027552796)) (node (lf 99517145063557) (lf 44535120437257) (lf 139654017663150) (lf 117661971955796))) (node (node (lf 253969) (lf 11745452199) (lf 5973401625) (lf 9408965512754617893054)) (node (lf 118209782210711) (lf 101717107974297) (lf 140202833862815) (lf 3162439)) (node (lf 53328528744465) (lf 140200551866543) (lf 57731273498697) (lf 100067101294636)) (node (lf 96218610196643) (lf 5436448837) (lf 2007251) (lf 2080894))) (node (node (lf 11879587985) (lf 106114751783081) (lf 123709622493385) (lf 3326217)) (node (lf 10404369013426501148690) (lf 1126004372998078634) (lf 9445746397715736690848) (lf 3342675)) (node (lf 123708011454617) (lf 869299194036617376) (lf 7449960547) (lf 139650057355316)) (node (lf 468400752277372936) (lf 53331750395977) (lf 2023543) (lf 468400752277372936)))) (node (node (node (lf 1122437) (lf 3288702989) (lf 51132995625029) (lf 1007707)) (node (lf 14295474329) (lf 12550856883) (lf 6510321693) (lf 3227941)) (node (lf 2214846487) (lf 69823350956091) (lf 59930430971941) (lf 102264782405656)) (node (lf 55528894308389) (lf 56630687899719) (lf 130307833036972) (lf 116561118134336))) (node (node (lf 92918464454789) (lf 1433647) (lf 9076770979996205891734) (lf 69826438225983)) (node (lf 47832447000599) (lf 531458844581576742) (lf 69825498701915) (lf 3277117)) (node (lf 14966579351) (lf 106115691405495) (lf 4353927054535982596134) (lf 116558702215196)) (node (lf 125906229436549) (lf 3837319128084159954952) (lf 974931) (lf 123159664394326))) (node (node (lf 1433745) (lf 16040452263) (lf 5973385289) (lf 17248813248)) (node (lf 18143619768329) (lf 106115288703145) (lf 1843297) (lf 3342663)) (node (lf 87046201075363972919820304) (lf 9371806279240076607646) (lf 57731273269289) (lf 123156845821996)) (node (lf 127005875314855) (lf 7315497029) (lf 2023635) (lf 127005875314855))) (node (node (lf 1204243) (lf 106114751733905) (lf 1008925627771322520) (lf 3244303)) (node (lf 120409073901723) (lf 4362559541) (lf 7181475939) (lf 3318163)) (node (lf 3422855203) (lf 9445602264933327044768) (lf 4501501009324950700074) (lf 116560447045686)) (node (lf 8560118009301034123428) (lf 123709085556937) (lf 974903) (lf 8560118009301034123428)))) (node (node (node (lf 1613957) (lf 97318390292645) (lf 50583441154116) (lf 8523833403)) (node (lf 12147990661) (lf 12550824083) (lf 123709890978005) (lf 3211559)) (node (lf 6375596059) (lf 69823350956079) (lf 468429893160960036) (lf 117657945423896)) (node (lf 88255274414894044026257412) (lf 127008023060679) (lf 69826438324271) (lf 126456722931776))) (node (node (lf 756688309946753156) (lf 4228243499) (lf 53332287348821) (lf 572024230268092478)) (node (lf 10256777031044749778962) (lf 7010591510958326464662) (lf 69825498701855) (lf 3211583)) (node (lf 53328528793629) (lf 106115691372719) (lf 9076870068535266394310) (lf 1277980)) (node (lf 56627600613411) (lf 7969930299079227113608) (lf 1007667) (lf 139652339056726))) (node (node (lf 2214731789) (lf 26941189365801) (lf 6510288921) (lf 3227907)) (node (lf 396334361072549896) (lf 833265998702641304) (lf 436900846807679008) (lf 3260747)) (node (lf 123705863954585) (lf 35738356162593) (lf 7047028777) (lf 105565196386356)) (node (lf 819750800968704162) (lf 15906513101) (lf 2056371) (lf 819750800968704162))) (node (node (lf 1237139) (lf 3691421747) (lf 14967087323) (lf 3211543)) (node (lf 2214830107) (lf 483373) (lf 7181459491) (lf 3211631)) (node (lf 11208532131) (lf 55531042054213) (lf 16040943787) (lf 126456051843126)) (node (lf 58827831861283) (lf 5839167571) (lf 7986798679) (lf 58827831861283))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ec23e8c38f0845 0xae23d8c7af088e 0xc6c3e9c42b0b8a 0xada3eac0bb097a) (w 0x1f5e0e285370b86 0xf2a3ecc16906e9 0x1ab23edc6210c46 0x14c13386730e16)) (q (w 0x1c334866684cf 0x197c38486dc8ccf 0x197a356c0070786 0x1986003865f8cc2) (w 0x14c32e870d0ce9 0x64c28e47dd800e 0x1f5a3f0c4f50fbf 0xdec20e47d78c02))) (q (q (w 0x1f960e282b68fc7 0x1f9e0b0817100b5 0x13720f2c18103c9 0xbf43c347e9892e) (w 0x14c334867c8f0f 0x19f602382348cd3 0x180429b85c30575 0x19cc385866a8fd7)) (q (w 0x106a3f6c053006a 0x1fbe22083ff0936 0xaa23f8c3070ec1 0x113c3d247f38522) (w 0x129c25083ca8f4b 0x129e0e285368943 0x1fd6097808501a1 0x1fde249814b09b9)))) (q (q (q (w 0x34a3fcc40d086d 0x1fee16082c5026a 0xf0c33a870d0db5 0xc9c31e47fd80a6) (w 0x200609980f88fff 0x3aa351c7030d45 0x3a401c47302de 0x153428f408b8116)) (q (w 0x1c34354480589ea 0x201e04e87968d53 0x9c43d048098ebe 0xb5c0fa480b8eb2) (w 0x1a1a406c2710356 0xffc20e46878e1a 0xa4c154480f8882 0x204e19e82f09023))) (q (q (w 0x16a40ac1a30551 0xcfc15f481784de 0x206e096805a9033 0xa6415f481d8496) (w 0x1764163481f83a2 0x206640c833f058f 0xada410c33b00b5 0x20962fb882384fe)) (q (w 0xb12413c27f0545 0x14a2414c1d10532 0x10da415c5e9071e 0x1b52416c39f0c16) (w 0x140c29246d58e06 0x20c6128805a905f 0x20ce14f829d001d 0xb0a41ac207045d))))) (q (q (q (q (w 0xd1c02d4837866e 0xd341614839868a 0x9ae135805a9077 0xbd4096c12d1061) (w 0x18f2418c12905e2 0xce4410483d8976 0x20fe10382f49043 0x16a420c5dd0869)) (q (w 0x181c324484381e2 0xc343a84845899a 0x21263128652908f 0x212e1a7835100b5) (w 0xb0a2bac57505d1 0xd24177484d8c12 0x214636d83c2909f 0x1492429c20705d9))) (q (q (w 0x8144214525871e 0x213e102884e9087 0x16c078834b05e1 0xc9c15c4855909e) (w 0x16fc31e48578bfa 0x16cc31f48598b72 0xffc215463f8c82 0x4cc24384d28c83)) (q (w 0x194031836290b7 0xe942b283a090bb 0x217e386865c8acb 0x10da430c4f50a39) (w 0xf0a431c0cb073e 0x10c232dc65b0db2 0x14a2264c4c90822 0x2196281838f0ac2)))) (q (q (q (w 0x1b0633c87030d81 0x219e2f582d90fe5 0x21a6040848501f1 0x21ae14b833705e1) (w 0x21b60e2855703d9 0xbb4314812f01f1 0x7140f5486f85de 0x18043f248718aa2)) (q (w 0xe7c2b085448fcb 0x372439c5030c16 0x14e243ac02f08c2 0xc8c15b4877838a) (w 0x12c11a48798382 0xf0c33286de90f7 0x7c236fc6f10ccb 0x74416046f18322))) (q (q (w 0x32c16a82c290fb 0x220601780e090ff 0xdec20f488388b2 0x221e0a38880910b) (w 0x107a444c0cb0585 0x1072445c45106fe 0x222a446c51f0b82 0x6e40f5488f8926)) (q (w 0x224e26c80da9123 0xf0a44ac4f50a35 0x17dc3c146dd8dba 0x226606682c4912f) (w 0x6c60d882d70551 0x3ea44dc3ff0835 0xf6c21141338266 0x22762ee85cb09e2)))))) (q (q (q (q (q (w 0x14a44fc4f50a69 0x117444346758cea 0x9d4136805a910f 0x228e0b388209143) (w 0x229619d80f105d9 0x229e05b86030571 0x106a454c1b903dd 0x14aa455c2a30b8a)) (q (w 0x107c316837b0b06 0x22561bf8894915b 0x1f72457c197104d 0x6c2458c0b3015e) (w 0x16f420d41b18bd6 0x106a456c8ad1167 0x21c00748b58922 0x21aa45cc093116f))) (q (q (w 0x95440d48bb8c4e 0x1e8a40dc2c50586 0xfcc1da48bd860e 0x230613f82ba917f) (w 0xf0a461c2fd0f25 0x104426946e38dc6 0x372208c4370872 0x2dc06e48c5815e)) (q (w 0x1b2638486c8918f 0x19663858659000d 0x10a2464c6130c79 0x209a25ac405096a) (w 0x81c0c148cb830a 0x684103822c919b 0x12c41e284ac919f 0x12c62c587c6895b)))) (q (q (q (w 0x1062468c3ff0859 0x174c32548d38b7a 0x20e4324464b8c9a 0x235606580ea8c9b) (w 0x193240bc277102d 0x13bc1ee83fb0fb6 0xf763288607099a 0xcfe1a0833f00b5)) (q (w 0x1206240847f0861 0x235e0b2816f0959 0xbd246cc0c50869 0x236e024810d1066) (w 0x106246ec6270795 0x192246fc3ff0882 0x181c26684691082 0xf7623483dc9083))) (q (q (w 0xdd2470c4a10e61 0x11c25748e3867a 0x1e2a1f4c07507d2 0x23963c687930976) (w 0x1de62fa85f70ef1 0x120e241848505e1 0x1eda242c8430461 0x1f923dbc4530882)) (q (w 0x1d143c788e784fe 0x214a474c2fd0ee2 0x42c049800f1066 0x1c82429c4ad010e) (w 0x225a390c45308b6 0x160c31648978be2 0x106c0c285bd046a 0x44624481111156))))) (q (q (q (q (w 0xbce17985df05d9 0x105425687210221 0x23b60c288aa91d7 0x1f0a477c2df06dd) (w 0x1054256811108a6 0xbf43c848f184ea 0x23c447ac82111e7 0x23c442988f291e3)) (q (w 0x19e2429c4150f42 0x1b0402946798e06 0x22e2478c3330d83 0x3c417988f7840e) (w 0x1d6247dc05b11f3 0x442429c30d10a6 0x105425688fd84ea 0x23f247ac72111ea))) (q (q (w 0x23f620a84ad0e42 0x16f431685190f8d 0x14ac455841b083e 0x178c2e88833003e) (w 0xbcc178821f0446 0x1e44424805b01e2 0x9c413682df06e6 0x105425682a111d6)) (q (w 0x23f4244872105fa 0x1054256810f11ea 0xc343d088530eb2 0x200c03f80aa895b) (w 0x11423f84ef06ce 0xec03a83e9008e 0x208423988d707f6 0xe7c21c40458542)))) (q (q (q (w 0x11447940ab8c16 0x4341184045882a 0x82c31682f30b06 0x12243e784a10c26) (w 0xd9e2e0841a821b 0xfa621985d70871 0x1143ec86510219 0xc3c39f404591e6)) (q (w 0x150a022c045021b 0x184c31d81b90b36 0x23a43c982b70a12 0xef413f82fd11c2) (w 0x4d427788030772 0x16c41c87810272 0xc541b483651042 0x23ec239841511ae))) (q (q (w 0x9c4136827501fa 0x11608688f3008a 0x1143bc83dd112d 0x238a022c41511ae) (w 0x1143ac43b98ca2 0x44422d8724808b 0x15c02a8356877b 0xbcc10584a087bb)) (q (w 0x9b402d882101e2 0xef4479843384ea 0x12b40228759021a 0x442022c30d0f42) (w 0x1c2c34743bd88ae 0x14c0aa84398ce6 0x175e0de817c88ff 0x1a3e22b84530f4d))))))) (q (q (q (q (q (q (w 0x1e4e281860b0a91 0x23e221cc43900a5 0x9d4136805b1042 0x13043fe47a78222) (w 0x100435647d98986 0x106c0ca81890806 0x1e9c39f48039156 0xbf43d08791061e)) (q (w 0x1e9c22b87aa8f4f 0x10cc1de47a7808a 0x236c476822c877b 0x10cc250820b0c4e) (w 0x12241de871b08b6 0x1d141388110877b 0x15a420f837d1006 0x122422b82fd11c2))) (q (q (w 0x4341de878701fa 0x1e9c02284ad0f42 0x44607c82f0808b 0x11618680450eb1) (w 0x22aa1dec2fd0f09 0x43c1b782d30e42 0xf9c244887b030a 0xcdc14b84830956)) (q (w 0x65c3e3410f882a 0x87c29588ab0867 0x114c45285db0b96 0x1f0c3a5805b10aa) (w 0x43c138826d04ea 0x12ac1f383e10912 0x105419b82970906 0xec19f410f91e6)))) (q (q (q (w 0x11408787a08907 0x189c10582ee821f 0xcdc3c844ab852e 0x12ac25044ad85fa) (w 0x1e8425682fd0f22 0x1cca022c045021e 0x116c455410f861e 0x183c06782c28943)) (q (w 0x116022810c8e43 0x16a3a2c2d306e5 0x9bc1b9878782b2 0x1143ac47a784ee) (w 0xbac1164045861a 0x11c46582eb8226 0x1b6c38686fe9007 0x18f236dc3c30b46))) (q (q (w 0x197c34448538966 0x22da32fc0ed000e 0x8d41178049040e 0x22de31382ee914b) (w 0x235e31685bd1169 0x210e08988430459 0xbcc17780f511b9 0x12411488db9066)) (q (w 0x12c452884311c3 0x23dc11848e39086 0x121408948e9808e 0x12411288da890b) (w 0x229447484850096 0x229610382ee890b 0x21c049800f1066 0x3cc31482f091b7))))) (q (q (q (q (w 0x12400783cb1066 0x21ec11a82070416 0xf7c03a420b845e 0x15f405483cb002e) (w 0x44c11680f501e6 0x12c47048439086 0x235e24888d691c3 0xa8a474c27300b5)) (q (w 0x1bec2c648eb8b86 0x1b661e186d90e16 0x44c00e80f30151 0xbae02382eb0df7) (w 0x82e10588e11085 0x8941e580f505d9 0x12ac10586fb0096 0x33416142ed852e))) (q (q (w 0x210e309862c8957 0x60a470c5c30a39 0x1bc40e48ed8a0e 0x124422988aa903b) (w 0x2084401878091eb 0x135c329480391e6 0x11440187a08ca7 0x23de1bf85229007)) (q (w 0x1d247cc4910c59 0x236a47dc04701ce 0x44c1ef80f511ba 0x238a46dc04711f6) (w 0x232e46d87811196 0x1d2c46dc55b0f8d 0x1216465848491bb 0x23ca465c1c503d9)))) (q (q (q (w 0x114401836f090a 0x12b41b744858f42 0x12163d0848505a6 0x7d2175c2eb1041) (w 0x3cc1794037806e 0x6b40d08225001e 0xdbc16f820b0df6 0x11420a82a105d6)) (q (w 0x1a105c4850f42 0x82c47942258cba 0xbae05b82ba8417 0x1054150833705d9) (w 0x82c24287a1008a 0x1b04198420b91e6 0x82e105810c85db 0x1216003885f0cfd))) (q (q (w 0x10aa256c67900a5 0x13aa32ec3ff016e 0x14da33cc651099a 0x42c43446c189ea) (w 0x1ec63db87b08df7 0x21920f2c24f03c9 0xa1442b47b78bd2 0x213e14b884e9007)) (q (w 0x227242bc54d10c1 0x110c32e485f8946 0x1f862a887e08cbb 0x1f52432c4411135) (w 0xa5c42a47d58c06 0x1e331800690ab 0x14a331c67700a5 0x19ec02946738ce6)))))) (q (q (q (q (q (w 0xf0e37083c280a7 0x102a33bc6ed0815 0x1bac205467b8dde 0x140637c85008817) (w 0x1a72367c70b0d9d 0x1c2c35e469d8e16 0x19ce38586728d7b 0x1aca338c70d0ce1)) (q (w 0x1c3436346b38e1a 0x89638682248d8f 0x1402370c70d10a1 0x1c2436945018e1a) (w 0x1a0638486808da7 0x1a8234bc7090d2d 0x1c2420546a18e12 0x1a6638186988817))) (q (q (w 0x1a42003c703000d 0x1bdc36546918dee 0x14e37b80528d97 0x19ba1e1c6f70785) (w 0x1b0c342466f8d86 0x1a36361868c8d0b 0x1a9a349c6c30d25 0x1b0c35d46a78d86)) (q (w 0x1976301865c8d77 0x151a361c20500b5 0xae22a1c5430baa 0xa7417a454784fe) (w 0x16c07882f28bab 0x17a429546eb9042 0x1bbe27c85c68ddb 0x1b8c33286770cce)))) (q (q (q (w 0x1baa33bc4b70976 0x204a37bc26d04ea 0x189417746f98c4a 0x1c2614b834d0e07) (w 0x1c2e078834b05e5 0xa0614082830cc1 0xe8a386c5e90fa1 0x1f461f484350c16)) (q (w 0x112e22584610e3d 0x112e22587a50e35 0x1c6e39384610f59 0x1c7e10388b70795) (w 0x1834177820703c1 0xa5c15f82c30ba6 0x9c416e836e8f4b 0x228406387a485bb))) (q (q (w 0xb4c16e836f04da 0x14242c040c7866e 0x17f415b42dd8b4e 0x214602a82788f4b) (w 0x21a60de818703d9 0x22c244ec381083d 0x1a2407648e3837a 0x238e0e088e291f7)) (q (w 0x10c201fc03f077d 0x69415448fd8bc2 0x1c142d148ff8526 0x9042b9890180a6) (w 0x90630f863b05d2 0x7b2481c4030835 0x53c07049058046 0x12fc3fe49078052))))) (q (q (q (q (w 0x3b41744909896e 0x15741bf888c9217 0x243e27a8538921b 0x15444874911838a) (w 0xe6a487c601038a 0x20f2489c6630da6 0xfbc484483d8bf6 0x5fc293491587e6)) (q (w 0x95c2d781df0af2 0xe7c28188730a7e 0x245e12a81e08af3 0x20f248cc4930835) (w 0x1b9248dc61f062e 0x198a48ec3f50cb6 0x228248fc31f0642 0x24861bc83730682))) (q (q (w 0x248e02c805504f5 0x106a195c32b0c79 0xdba492c4010916 0xc5431d4927862a) (w 0x171c28a841c9253 0x66411284030a2b 0x12fc195492b8316 0x10e40ab492d8c3e)) (q (w 0x46408d863c8873 0x10741ea83888237 0x1b1411284030836 0xcaa497c6730cea) (w 0x302195c61f0246 0x12161ff8403090a 0x24c620084790835 0x24ce132814d06c5)))) (q (q (q (w 0x187c08d832b01b5 0x24d637984c48657 0x15e630585610af1 0x229c31e89310989) (w 0x106a49bc61f064e 0x1f9412041018202 0x24dc0e64241864e 0x107249cc69f0de6)) (q (w 0x7c249dc41b07aa 0x107a49ec023002a 0x1bbc1c4493f87ae 0x196c33386c50516) (w 0x15d42e3428b8dc6 0xf441e7841e8aeb 0x12e625c84dc8cb7 0x1372377c4fd0a71))) (q (q (w 0xbc0f649418916 0x251604f800e9287 0x440f74947811a 0xb2c154494983d6) (w 0x62c28e494b851e 0xcbc1968674929b 0x10ac05682c2929f 0x19062fa864092a3)) (q (w 0x3824a9c4690cf1 0x19820a2c029028a 0xd0c1604955851a 0xae24abc28f0596) (w 0x25544954959864a 0x51c06d492b8316 0xcae2f8832a92ab 0x256e0f8817503dd)))))))) (q (q (q (q (q (q (q (w 0x2576011819903e1 0x13b24afc5070a55 0xb2c1b94961899a 0x1a540cf49638686) (w 0xadc47182b892cb 0x61c0de81ea91c7 0x198401186f092cf 0x51c49b46f192ce)) (q (w 0x1a1c37a80e101da 0x22c433a84ad0046 0x24c440180af0482 0x7040de861f0c7a) (w 0x9061428327056e 0x302498c67d067d 0x11a42754967901e 0x140c2b0852692d3))) (q (q (w 0x18ac442852a8a4f 0x13e44a648858b06 0x25ae1428936929b 0x225c3bd89530ee9) (w 0x1caa3bac5f70ef2 0x6d40d4800f011a 0xb2c14782a9036e 0x21361a1884c8ef7)) (q (w 0x228224ec6df0939 0x37a36fc36f0e42 0x14724a9c1410166 0x259a495c4f71256) (w 0x24ac4978389000a 0x38436386810046 0x19d4331888301b6 0x18ea495c45b0872)))) (q (q (q (w 0x24aa4b3c3290b3e 0xcac2f889670482 0x16740e6424188b6 0xb9c11285770d3e) (w 0x105c2e38285051a 0xb9e27b895d0a36 0xffc40780b10515 0x38431e8023098a)) (q (w 0x55c194888301b6 0x116c19585f10ffa 0x1b8437986e30d26 0x171c27a89388163) (w 0x2574330828d0806 0x2214283800e82af 0x17ac0da808d013e 0x136c0a084c68517))) (q (q (w 0x1b9c37983f509c2 0x2194483888b0dc2 0x1062262c45b124a 0x1a407046938802) (w 0x221617c87a08d3f 0x242e2b986871215 0x2bc0e2863b1272 0x1dec3c08285064e)) (q (w 0x7bc17387c70bd6 0x38406e806912b6 0xcac12089670052 0x1f0c32887cf0be2) (w 0x1e02495c35908b6 0x1f1c2f5877b12d6 0x1a44ad81ef02ae 0x1bcc028802901c2))))) (q (q (q (q (w 0x1b742f8832b0162 0x1f0c32887cf0dc2 0x24ac0abc35908b6 0xc04248848f0932) (w 0x24ae30c862d05fe 0x14ac28184a70f95 0x17ac3bd81b50f02 0x16dc1bd87590f8e)) (q (w 0x15b42c2841b083e 0xbfc2c1845b0ad6 0x15b6495862b0602 0x3b419481fd05d1) (w 0xe1449686670ffa 0x1a3437e858d098a 0x55c48386e30786 0x16dc200840307ae))) (q (q (w 0x116c20d841f0b8a 0x14c358826882af 0x163619382e8898b 0xc04315856d02ad) (w 0x55e495861905fe 0x22122b6c3270c75 0x1d7a0abc7b302ae 0x256a346c2f905fa)) (q (w 0x14c11286b104d2 0xbf43b646b18cea 0x16320abc1570dfb 0x664446458d850a) (w 0x24c41b7477b870a 0x17ac0da82a8911b 0x55e0ab87249257 0x220c20e81170909)))) (q (q (q (w 0x24c622d837f10ea 0xaa414a82931289 0x55e0ab87909273 0x19824a2c4cd12d1) (w 0x5f24b4c6dd09f2 0x146433081bb03fa 0x1dec2e285c10806 0x7c20ddc41b083e)) (q (w 0x107c070851900d2 0x100420d41fd8052 0xc9619288e292d7 0x14e24b2c65912c9) (w 0x258c3e7496d8b82 0xa144b8c78112df 0x25ce4b787750b8e 0x38403482e703dd))) (q (q (w 0x17c412089670052 0x146c20b837f12e6 0x116c1ac894d09ee 0x14e42d2857685cf) (w 0x6f427f81ff0732 0x25c43ba892f101e 0x1b3438380230712 0x19a407088830dae)) (q (w 0x25bc22d83590872 0x13fe2fb878083ff 0x2562192c2850649 0x25c42d2c2850166) (w 0xa1419188e28eeb 0x220e14288788647 0x13fc3ba81ff12e2 0x7fe1ac824112de)))))) (q (q (q (q (q (w 0x9062f8896f09fd 0x2bc03c83350ae9 0x1af432c828d0806 0x210219ac19f0d2a) (w 0x1f043d487b91072 0x1ef443987ca8aeb 0x1f3c2ba86bd8f56 0x203c1db8971038a)) (q (w 0x116c1508335127a 0x7c44ad80ad06b2 0xcd612081ef0372 0x1a6c20e86cb0711) (w 0x14d2242c19f090a 0x1a8c1cc81cd0b3a 0x170406086830daa 0x449e841d101e))) (q (q (w 0x171a242c45b090a 0x19640e6828d09f6 0x24f40cf86950d3a 0x116c24283b7082e) (w 0x7360f781f112b6 0x2bc379890b0c75 0x73414289370566 0x1a40f78241066a)) (q (w 0xa406e80e100d6 0x7fc028804f00ba 0x73622d82a105ce 0x25ca0ffc4f70a35) (w 0x16dc2f885f71262 0xc8c3fe42e78b6a 0xd64058877512e2 0x121622d877b05ce)))) (q (q (q (w 0xa34201851503e1 0x1b74070866100d2 0x1dec17384850052 0x1ff2146c45b129a) (w 0x1dd44b8828510f2 0x2c61ac80b10482 0x171406082b305d1 0x24f4076841d101e)) (q (w 0x7bc100819f0002 0x1a2c034895b03e2 0x38433f86ab0d36 0x1b841e1866501ba) (w 0x2c4028804f0052 0x622d82a1051a 0x2058c23d0db5 0x12442478499039a))) (q (q (w 0x186431682ff0602 0x17ac0da852a8003 0x3b631580008183 0x6ec3fe832b0ee9) (w 0x10042db81fd0dba 0x1614076845b0836 0x7aa0cfc0010b12 0x171a0ddc243047a)) (q (w 0xa2c39741cd8806 0xe220fec77d0e9e 0x1ac4334802f0d9a 0xdca120c3250646) (w 0xa2e165896f1252 0x7b405982390989 0x8c49e801501ba 0xacc31d42418482))))) (q (q (q (q (w 0x1ac03481ef066a 0xa448380dd01c2 0x904028804f00ba 0x1b642b5828b03fa) (w 0x16dc200840307ae 0x3b420d841f05fe 0xc0400083590c32 0x55c442819f08b6)) (q (w 0x13e01180dc8003 0x14635486ff0b45 0x1372000c0010f65 0x1c92076c1170246) (w 0x20e2000c6fd0002 0x45e1b9837904ea 0x1f7a000c0010f21 0x9d433e412389ee))) (q (q (w 0x17ac0da852682af 0x67e3e387ab0f96 0x11a4305839f0991 0x1f0c40787bd0796) (w 0x163c2c8837b11f2 0x6d40cf85290b06 0x140c2f587ab0c32 0x1d620cfc7c70f96)) (q (w 0x156c2a5819f05fe 0x1ecc00085550abe 0x22d2000c7910dfa 0xffc45a419f88aa) (w 0x906328896083fb 0x226a145c56f0b8d 0x95c0ef428d8886 0xb9e2c587de84af)))) (q (q (q (w 0x107c492837d0ff9 0x12ec31c432388a2 0x17f431e43258bf6 0x7140f7432b863a) (w 0xdf62ee8430866b 0x1f921c4c60110ed 0xe262ab83890b86 0xf5e14382890449)) (q (w 0xa64228c29b001d 0xa3c16782c4890b 0x48e2c381228993 0x38228ac5bf0c75) (w 0x132c27545278046 0x7c1c94575893e 0x65c28f401f8846 0x19f636986dc8b0f))) (q (q (w 0x23ac2c3467f8732 0xa5c41b4587832e 0x1a561bd83be8d17 0x84234dc1ab0fe5) (w 0x3cc178469d8302 0xa7445246a3853e 0x1b2e0cd82a28d63 0xe6234ec24f0d39)) (q (w 0x1d72366c2250da2 0x2fa379c30705f2 0xadc00381210d06 0xe5c1c440078576) (w 0x1d3e052800e8713 0x9dc1bc47758122 0x5441b1477d82ce 0x1f7e1cb85348f53))))))) (q (q (q (q (q (q (w 0x112445385c50855 0x187431c4449816e 0x20de05683e8901f 0x1a5628f80210d29) (w 0x2f2420c61d0ff9 0xffc214407b80f6 0x210630d884090e7 0x10442f281390e41)) (q (w 0xdc2208c3e9086e 0x76c16448779142 0x18b243cc2990c1a 0x1a0405e48858b76) (w 0x1a061fe88b4817b 0x7e600b801d03f1 0xc7c452c3210ff9 0x242e0cb81ea91d7))) (q (q (w 0x161a494c1970a45 0x221428d458786fe 0x56419f8876925f 0x11e436d487782ce) (w 0xc742fe88229263 0xf3c3fe4937838a 0x19d41eb82ba927b 0x6640c582651162)) (q (w 0xc6c18c81ed03de 0x16140c586ac8637 0x25861eb867492b3 0x11544b3c49109b9) (w 0x10b42e282ba92df 0x180405b844d072e 0x34609b80d0889b 0x1f724b8c1e901b9)))) (q (q (q (w 0x10ba3eec1c1037a 0x25b42144973872e 0x19c03184de92db 0x14962f4852480c7) (w 0x19823c3c1670f0d 0xd143234975831a 0x1b141c346478b52 0x181432346598cb2)) (q (w 0x25a627b89688c8f 0x25de20e85c10a35 0xa0e0cb82830545 0xaea4bcc8b30c59) (w 0x6a4408497192e2 0x9540c148118bd6 0x1244456425184a2 0xbc22e80e0915b))) (q (q (w 0x14d42dd863892f7 0x14d61cb85fb0976 0x226215fc2c7057d 0x92c47442c78536) (w 0x161e2ae85869133 0xa32474c299001d 0x5c075428d8936 0xa640ed82c4802f)) (q (w 0x132c311864892fb 0x260601280e092ff 0x25ea069c12f01a5 0x11ec077498382a2) (w 0x2616048800e88f7 0x261e1b7825b0f0d 0xfd24c4c78706dd 0xa4c40a498b8dca))))) (q (q (q (q (w 0x68c0d7800e8527 0xc7c2d0863a8347 0x22ec10841af8bf2 0x9dc02d86eb025e) (w 0x7540e8898904e2 0xa5c19b82c30582 0x21604280d2825f 0x21f203fc07f0585)) (q (w 0x125c27040d38532 0x184c31c4815828e 0x22ee183871890fb 0x263616281350581) (w 0x12ec41e85bd0851 0x26461f984de931f 0x33620980cd0875 0x10c23d3c7a706e1))) (q (q (w 0xd2416049938bca 0x3a0eac29703aa 0x26560508349811e 0x19fe25d84b70cfd) (w 0xeee21d83bb0869 0xb0201bc1ad006d 0xf2a4cbc337052e 0x71422649998946)) (q (w 0xa40118960889b 0x266e0c081e092c3 0x33216ec62105b9 0x183c16340cd8c1e) (w 0x15602a8830858f 0x2252320c4410c81 0x9cc01b454f8a9e 0x20c62368862806f)))) (q (q (q (w 0x7f238fc29d0e3d 0xb440974863887e 0x11263018448825f 0x263a3e9c6030fa5) (w 0x117445f48958bf6 0x16541e38598931f 0x166630788308b2b 0x22c2418c02b131d)) (q (w 0xa1c0cc826504c2 0x1f9415e886d03de 0xc6c0e28601005e 0xc6e0e28601005e) (w 0xa7428581a11199 0x233642c87e490db 0xb0a4c7c5910a55 0x624330499d85a6))) (q (q (w 0x1544173499f832a 0x236620988d89343 0x175245bc57d116d 0xbfc3b845d58c4e) (w 0x53c01480de8ee3 0x18f412286389347 0x269e248841e934b 0x15641bf845712ed)) (q (w 0x26a618a88c892ef 0xbca4d5c3fd0835 0xcf438149ad8672 0x26be47082a28e07) (w 0x3d43148833107d 0x1e9619387a4907f 0x1db245fc02d117d 0x26ce3d089b1860e)))))) (q (q (q (q (q (w 0xd52085c10b0845 0x15443e549b58dee 0x26d24dbc74b0f8e 0x16441e549b58496) (w 0x96411585808b23 0x4c442a835504a2 0x212c28685d50c4e 0x12c02383cb1042)) (q (w 0x81c005883f053a 0x54418387128457 0x1d9c183879a84b3 0x16462c785909097) (w 0x44c2ea84a90795 0x12a6103800b107e 0x20f212cc25906c5 0x164411948558c26))) (q (q (w 0x24dc3c049b9834e 0x1f3c3b687a10f96 0x26ee18387a0926f 0x228e05188a31365) (w 0x16ec309851d0f91 0x215c3e549bd8c5a 0x1bdc4d949bf8f8e 0x26fc2c182311383)) (q (w 0x2c41f82071372 0x1db24e1c0a30456 0x270c219c74b0866 0x2c41f82071372) (w 0x233a4e1c0a30456 0x12a409889c31132 0x212254c22b1146 0x5fc08582c908c6)))) (q (q (q (w 0x8c4116884907c6 0x172c14e88a106ea 0x12c35885d30bba 0x3c4005883f0e3e) (w 0x1e72085c20705e6 0x42c4774849860e 0xbcc07880a31142 0x61428e410b840e)) (q (w 0x2266118822d0b06 0x79c082810b1365 0x12a410382f3012e 0xc1c3cf48a38146) (w 0x233c139826a91df 0x9ac451874a84d7 0x12c10382f301e2 0x2c41f84a90e3e))) (q (q (w 0x74e0e9886c8953 0x20fc025822b0e3d 0xc1c3b9404b8016 0xb8c160822b904e) (w 0x74c04b81050216 0x61435885d305e6 0x81c254850b0306 0x28c3b6829d0146)) (q (w 0x8ac0cb88488217 0x76c11686f70eda 0x81c4dc810b02fe 0x1d2c051800b107e) (w 0x42e25481d30096 0x1db43e3855b1215 0x6e40bf822d04ba 0x2c41f82071372))))) (q (q (q (q (w 0x74c025874b0146 0x28c4e0422b8952 0x209c3c14849840e 0x1db44dd8703066e) (w 0x228e1ea86da8f07 0x2264494847909ee 0x26f4464863b0376 0x1e0c31786130be2)) (q (w 0xc54296876d0f8e 0x614118858311b6 0x42c285822b0306 0x1d2c14e80a31092) (w 0x12c4dc84a903a6 0x42e005883f040e 0xada115c24d0b5d 0x10b2126c5c30b6a))) (q (q (w 0x44a254c3ff016e 0x110c25445b587ce 0x1c7c16e89b48953 0x8c4005883f0796) (w 0x1f0a16ec2070096 0x5a43d9876d11ea 0x8b40d281850216 0x1e0e10386f70096)) (q (w 0x1f1c3b688af0e95 0x74c4dc88498f02 0x69441f80a9018e 0x81c02586f7045a) (w 0x1e0c085800b001a 0x1ecc022876c8f07 0x60c0d2876c9133 0x81c14e850b03b6)))) (q (q (q (w 0x242e3c189ba91eb 0x92413d48f591ea 0x25e213dc22d0306 0xad2494c49108a6) (w 0x7ba15ac2bd0b72 0x35e1b182b501ae 0x1ed43e6854f0f59 0x12cc26a88c908d2)) (q (w 0x35a15ec4ed09e2 0x1e0404a87250ab6 0x10cc3e3874b062a 0x1c7c116825d1372) (w 0x9ac0c281830372 0xf2c28685d501e2 0x81c025800b107e 0x214c27644d5853a))) (q (q (w 0x17c437d89290f86 0x1c243e786550c26 0x1ecc2c1831509aa 0xd6413d80730216) (w 0x14342ea80f104d6 0x8b440e829d0796 0x1c7c103804b030a 0x26fa039c00b107e)) (q (w 0x12c4dc876d1216 0x1356005883f040e 0x8b40c1825d1121 0x1cc46d84d5034a) (w 0x14344dc829d0e96 0x81c2ea80f104d6 0x20fc1e585830096 0x61443040738016))))))))) (q (q (q (q (q (q (q (q (w 0x1e0c11689b70f96 0x26e43e387a10dee 0x81c2ea80f104d6 0x20fc1e585830096) (w 0x1d2a039c0730016 0x3c402584d584d6 0x2c41f83cb0baa 0x23d416e44f1840e)) (q (w 0x20fc1e585d501e2 0xb7603982070016 0x1f2c3c088710f8d 0x13c416e85b10e12) (w 0x16040c2825d0496 0x189c03982330462 0x26e41e5871f0a1a 0x2c41f82070096))) (q (q (w 0x92e12481e280e7 0x35a16ec44d0f55 0x1f2c3c08725038a 0xc540f389b70f42) (w 0x81c02589b904ba 0x21c2226c00b107e 0x1f2c3c080950866 0x26e412e844d0f8e)) (q (w 0x2c41f82070096 0x6944d9444d83ce 0x13c6103804b045a 0x18940c181a5126d) (w 0x92c22686b10bb6 0x81c14e81e709e2 0xbcc07884d48497 0x113612582070096)))) (q (q (q (w 0x1d2a26ac8cf0e95 0x3c42da44f18496 0x13c40d0826b0466 0x92c22684d5103a) (w 0x68603982070096 0x1e1c03a80e70151 0x344c3825b0dd6 0x8c41ef810b0016)) (q (w 0x8b40d2817f00e6 0x2a6103804b0dee 0x233c11681a51091 0x12c4dc81a10dee) (w 0x39e005883f040e 0xd8a054c3370151 0x23e43e182bd0276 0x1f2c3e785f90c26))) (q (q (w 0x19543d087c70f66 0x9742c183e707be 0x26cc0d2822d0466 0x20fc4dc85ab0152) (w 0x1cc1e3810b0016 0x81c073870b0e12 0x2a44d941a18096 0x1c2403983c70b56)) (q (w 0x1ff2125c20701ce 0x210c24785370b3a 0x13d418f85f90642 0x1ecc3e587cf0f42) (w 0x160c02e81b90f8e 0x694119827b0306 0xc5435885db0496 0x26dc2d581a10152))))) (q (q (q (q (w 0x39c384870b04d6 0x1cc1e683c7053a 0x81c02589b90216 0x1c92039c00b107e) (w 0xc74054c0d7012a 0x1e043a587cf0f42 0x8b40c1825d0372 0x12c14e876d034a)) (q (w 0x1e0c0e9850b040e 0x35e039890b11ea 0x2542e582e10551 0x156c3a140e78d62) (w 0xd5407341a18ed2 0x8b40c182491246 0xa7406b81a1034a 0x20fc103804b1372))) (q (q (w 0x1e0c0e9850b0016 0x35e039890b11ea 0x2c41f89b911b9 0x81c025807303a6) (w 0x9740dc80a88017 0x1db40d2822d0306 0x2c3a587810f42 0x35c31282ef062a)) (q (w 0x142c103804b053a 0x242c47a878303a6 0x75402d400b80e6 0x20843d3404b931a) (w 0xa143d240a98efa 0xa2405782ba81af 0x6860e280d681cf 0x14e2125c6810875)))) (q (q (q (w 0x71415a425b884a 0x9ee47e854884d7 0x222215ec1ab045d 0x6040ef42e18c1e) (w 0x5f627c817c83bf 0x26ba1aac0e90551 0x1f7415d43c7832e 0x13561cb8428889b)) (q (w 0x1b5a278c2710415 0xa5c43f44f98cce 0xa5c162450b8c1e 0x13741e884de8a1b) (w 0x1eac2c387b28a9f 0x16e415145818f8e 0xc1c3994587832e 0xc1c42345ab861e))) (q (q (w 0x138423c84c68b63 0x3460688430898f 0xafa2dac173001d 0x37a2eac1b9062a) (w 0x17c445e45f98242 0x1bae2af87aa8cab 0x37a346c68d0f09 0x76c3fd46fb815a)) (q (w 0x1c7e14b883a8e17 0x1f3a3b4c5870f91 0xa5c47947a58be2 0x1ef420685e70f02) (w 0x17dc2fa85ef0a06 0xe441e547ad8bd2 0x17cc3d687ca8723 0x1f262fa87bc8f5b)))))) (q (q (q (q (q (w 0x1f1a3e6c3f509b5 0x1cf23d6c7ad0b0e 0x1eb43d947fb861e 0x1eb431288f28f5b) (w 0xbf43c747ad8f4a 0x20ee17e878a8f1f 0x67a41fc2fd0f11 0x1eb63d687c30b6e)) (q (w 0x20bc067853d0591 0xfe41ef83db00b6 0xf6e231885e819f 0x10c427383f70745) (w 0x194442287c8905f 0x211e4dd87ad0f4a 0x1e9442383430f01 0xf2a423c5f71376))) (q (q (w 0x16a43f38241019e 0x1e0432884cd0c96 0x17dc2f985ef0f1e 0x188431285cb0bbe) (w 0x1e943e488470c46 0x1eca067c9bb0f5a 0x33c02282419332 0x18843d689bb06b2)) (q (w 0x33e3d288470c46 0xfe43bb804509d9 0xf2c02d87e707b6 0xd0c1a383450ef2) (w 0x188431180cf0c86 0x1e9432885f7108e 0x33e3d689bb06b2 0xfe606785f10ed1)))) (q (q (q (w 0xf6c41785a90fcd 0x1774266865108c6 0x17d42c387b887b7 0x18841ed83ca8b0f) (w 0x161c26688450c96 0xf6e32885ef12fe 0x16a42c087e71289 0xf6c2c384cd0c96)) (q (w 0x26ec1fc8651019e 0x2114312878f0f5a 0xfe42f986510b0e 0xf6e4dd87ad019e) (w 0xfe41ed834309fd 0x188412043db9376 0x17bc4bf8587108a 0x9061ac80450ca2))) (q (q (w 0x266431085a70c89 0x1ddc266849f0b03 0x9041a187790efe 0xf6c2f985f7008a) (w 0x1eb406783f90ca2 0x1d2c4dd83590bde 0x9061ea83b0819f 0x75c168899711e5)) (q (w 0x26ec3c080cf0bde 0x17d43dd43b18bee 0x4bc3c743db8be6 0x17dc3bf85ef0ff6) (w 0xec42f980cf1376 0x1e1417d8732819f 0xbee1838796825f 0x1cc21d8c3070d19))))) (q (q (q (q (w 0x4be097830505ee 0xec21fcc3070f31 0x17cc47743b18542 0x169c28485488b0f) (w 0x18860c686668a13 0x15962a485650a81 0x5c40e801d03e9 0xec02d401d8072)) (q (w 0x1cc6259864a8073 0x177416186430869 0x32c34547698bbe 0x5ac0ae805a8f4b) (w 0x1ee631286a28f5b 0x1eee16a81d7057d 0x1954169868b1185 0x1efc44b80cb0bde))) (q (q (w 0x17c406787270bea 0x1eb40ee88188cab 0x163c376472785a6 0x1bb606788ba8b1f) (w 0x179c32188790115 0x140c0658435090a 0x22e206809b0bd2 0x1ee4321c093001d)) (q (w 0xec42d8834d1216 0x17dc18387730b56 0x1c723fdc6ed0caa 0x1e1c450820b0142) (w 0x1ee442780f1001e 0x1c44312886b0f06 0xc3c18687170e1e 0x1c541a1835905fa)))) (q (q (q (w 0x1fec32a85f7019e 0x1d540b280c68f07 0x20ec187830d0e72 0x22e233808a8eab) (w 0x134440cc8a10eb1 0xdec294853d0c9e 0x7ac0c2818f083a 0x16dc045883f0d1e)) (q (w 0x6e42e885e30f4a 0x1c9c1b7825d057e 0x26742f285990dd6 0xb4c3aa85ef0196) (w 0x19543c185f50686 0x5c242408b8ff6 0x1f02268c0cb08ce 0x22c0f58197116a))) (q (q (w 0xafc0dc85b70dd6 0x20fc347836f04ba 0x16643d2872709a2 0x17bc065899d0bca) (w 0x19541a182d30eaa 0x177c3c185f50ff6 0x17bc3aa80cb133a 0x1fec1a187830bea)) (q (w 0x1da2045c4ff0caa 0x1346065884508d6 0x1143bb85750b01 0x1334235816f0cf2) (w 0x33c2f787790e2a 0x22c32883590bee 0x1ef227fc7fb0caa 0xd0c39282d309a2))))))) (q (q (q (q (q (q (w 0x1fec045865109fe 0x19542fa80cf0bde 0xd3417b87908117 0x22c3a5434d8caa) (w 0x1eec1a687a08117 0x22c3e486ed0196 0xafc0658724869b 0x75c1a6834305a2)) (q (w 0x1f2432a80cf0116 0x161c045c5f70f02 0xb4c3d2878e857f 0x33c39185ef057e) (w 0xf6c2f985f70efe 0x34385408b8116 0x269436d8638819f 0x50e0a184dc857f))) (q (q (w 0xd3618383090e99 0x18344be43db8016 0x24c27fc00f09a3 0x11d406580e9010e) (w 0x65c4864529882a 0xc1c04b87628a7b 0xc2c39645298a52 0x14a42c0c5ab0aeb)) (q (w 0x24ec30d86dc8a53 0xffc1ae883d124a 0x166625d88728b0f 0x15bc190807b0b8d) (w 0x1ee30d8325107a 0x13742a7848b0dc1 0x1b4c342807b0b0e 0x19041cd86d10dae)))) (q (q (q (w 0x1d8c25d83ff0b32 0x11c4183876f0eca 0x35429483a708da 0x1ee296843d0556) (w 0x1ec245c3070ecd 0x5244c8407b8f42 0xb042f185648a53 0x20f431c83150b36)) (q (w 0x159625d81d70c1a 0x12c0618037001d 0x1cac14b850d10da 0x18341828303025e) (w 0x226a01bc2d503ae 0x184c31d404b8926 0x232417c88e48187 0x161e0568640825f))) (q (q (w 0x2242efc099001d 0x17be18587288bc7 0x1d0232ac30b0e75 0x13442f146798616) (w 0x1ee03d82cf0d0b 0x1cdc39c84bb0c81 0x39403d468f8616 0xb3c065868480f7)) (q (w 0x137c132891c8ddb 0x1b6a385c3630a9e 0x153c3858261072e 0x4844b9470b86c6) (w 0xc9429885c68e2b 0x1c9e24988648e47 0x1cae464835d09b9 0x124439584b30495))))) (q (q (q (q (w 0x119c23687630746 0x92e21e860f0196 0x10bc20380bd123d 0x1d841cb8429117e) (w 0xc84431876308e2 0x92c3b284bb10aa 0x1dbc3b587430aaa 0x10f415580d5060e)) (q (w 0x11fa05ec48b00f6 0x137426d811b00d6 0x334321424b934a 0xe8c248824b0966) (w 0x354233846d0f2e 0x1ccc0398613087a 0xcc438a87948917 0x1b843cb86bf08e2))) (q (q (w 0x167424a8491091a 0x215419289a50496 0x16c424587990976 0xaac06a83b105fa) (w 0xc3c309879f087a 0x2f43af87a30f36 0x245c16140bd80f6 0x1caa198c2970a1a)) (q (w 0xbd41a9448b8922 0x173c21d885b0272 0x7840bf82a90b96 0xb0c1d182551336) (w 0xa3c065846d0992 0x25439c41e1859e 0x1ec0f087158616 0xc2c39c472b817a)))) (q (q (q (w 0x1cac30787148e9b 0xd744b3472b817a 0x1cac25d843d10aa 0x1ec30781e08e57) (w 0x25439b41e1817a 0x1cac3aac09d0616 0x25439d472b817a 0x1cac05e87698616)) (q (w 0x1374080824a8e57 0x1e6425d83ff0203 0x354309849103c2 0x201c395879b087a) (w 0x1efa395c72b017a 0x10f40f081fd83fa 0x1ed20f0c72b0f8a 0x1cac05e81e1013a))) (q (q (w 0xb140e8800e817b 0x21c04988e90c1e 0x16ec318853683a3 0x16f4429843a83c3) (w 0x26a4285463187fa 0xc5c183875c8e57 0x105423a872b1192 0x24c2c0472b817a)) (q (w 0x1cac25980cd001e 0x11d430780cb1052 0x2f416a807b0746 0x26a440f472b882a) (w 0x21c05e82d50c86 0x1dfe183872c8eef 0xc1c3b247838616 0x12ec2c387768f1f)))))) (q (q (q (q (q (w 0x1cac23687830f1e 0x1cae16a81d08b0f 0x119c3b183050e6d 0x14a42a788a48f4b) (w 0x16742d08895096a 0xe5c2a9814b0a6a 0x52e3b0872d0eca 0x52a29ac72b0f49)) (q (w 0xc1c3b5414b8b56 0x1e3a0a5c0970296 0x11d40a587a58976 0x2f403d843d0a6a) (w 0xbec3b1414b8b0e 0x25cc3b242fb88e2 0x1e94183876b0ec2 0xbec0a580ad0196))) (q (q (w 0x52e2c3807b087a 0x1cac17dc9190e65 0x183c05e843d0c62 0x14d603d846d0746) (w 0x1ccc24985290645 0x3c31c859d0126 0xa6c30f892d0652 0xc5428582c30f0a)) (q (w 0x11b441487950a6a 0x2f416a843d0c1e 0x119c3cb807b0f3e 0x1e6421e804a8647) (w 0x18f42ea85388653 0xe5c21485bd0b82 0x1e5c23887950aa6 0x1ccc19187990652)))) (q (q (q (w 0x2f416a843d0eee 0xc8e0a5807b0f3e 0x1e52194c6410f31 0xca43cb847112e6) (w 0xc8c05680cb0f32 0x52c03d879f087a 0x3c04982fa8647 0xe8c21d80cd07fa)) (q (w 0x119c23688290f2e 0x12ec3cc860f0196 0x10f40a583230966 0x52e05e82d500f6) (w 0x33625980cd0bbd 0x20a416183a31352 0xb5403d860f08da 0x11d2191c28f017a))) (q (q (w 0x122c3aa4329813a 0x12ec38a43fd887a 0xc8e0a5832307fa 0xc8a1fec91b0f11) (w 0x18c420d432381ca 0xc5404a87330926 0x11b416187970746 0xb5421e860f08ce)) (q (w 0x142e03d828f017a 0x1e5c1ff809505f5 0x142c3cc832908e2 0x394191814b087a) (w 0x12ec24540e58f86 0xc140e887408297 0x74606582d50ede 0x2543a080cd0fed))))) (q (q (q (q (w 0x20a43da83a303a2 0x183c065846708da 0x7f43e282d5087a 0x1f1421e807b017a) (w 0x1ed203dc0e50f46 0xc143a040bd812e 0x3943d1807b017a 0x1dbc04a867880f7)) (q (w 0x3943d1807b017b 0x33625b894080f7 0xd32072c3170f15 0x24c043800f00e6) (w 0x1e0c167852d03a3 0x1a0421a41fd859e 0x18f43b284b30c1e 0x1d7430f83171236))) (q (q (w 0x1ec22981fd060e 0x16c2071c0e3059e 0x24c043800f00e6 0xec408781fd8a5a) (w 0x38e16780e30ebe 0x15d218bc06d09bd 0xc1c3b18323812e 0x43a194c0e3059e)) (q (w 0x122e3cb810f812e 0xb3c07183290ebe 0xca6431876481c7 0x4ba285c7550ec5) (w 0x3963d8814b01ca 0x39607283fd0f5d 0x155429c85c11169 0x1cda097c5ef08a6)))) (q (q (q (w 0x3ac0b1812f0616 0x7641a5805b0072 0xcc41ca83a30372 0x32c208850d0586) (w 0xff614b852d0c1e 0xca404a814b0e99 0xff418387b10a16 0x4ba194c0e300f6)) (q (w 0x26c404a84c90372 0x32c3078411072a 0xbe43c4412f80f6 0x38c19480e5025e) (w 0x4be27a89a081cb 0x39404b809d0b01 0xca62d5875e81cb 0x114c24983670a71))) (q (q (w 0x1ccc19482a11012 0x16c01c80eb02c6 0xb0c0dc81d90696 0x14b414b850d0662) (w 0x32c30787470aaa 0x4e44d5843482c7 0x954229849306a6 0x132416187330f2e)) (q (w 0x1a341478095013a 0x10441ca83a302c6 0x14b403d860f0196 0x1cca071c0e501c6) (w 0x16aa0b1c1fd0e4e 0x58c24541d9812e 0x12c3cb41638ebe 0x111c04a809d0e66)))))))) (q (q (q (q (q (q (q (w 0x1d7c0b183bc8097 0x39407187990096 0x22e403987568097 0x14b4182873b0606) (w 0x38e3b4876680e7 0x1ce025879b00e6 0x1d9c04a83010e75 0x1e6c039878d05ee)) (q (w 0xf6c007404b8096 0xc2c3bf8093010e 0x32c27f40738de6 0x58e185873c81cb) (w 0x39434780ad0d09 0x25404c809d02c6 0x12c03982cf0112 0x10d4209864280e7))) (q (q (w 0x12ec00587990196 0x92c2d585b10966 0x354309830f0922 0x12c3cf860d00f6) (w 0x1a34039875f08a6 0x1d7c08780730f2e 0x124408040e580e6 0x35422983ff0c26)) (q (w 0x1bb43cc88070976 0x12c039879f01ca 0x1e6c3b4884b0097 0x74007404b8096) (w 0x32c16387bb1052 0x1ce0eb860d05aa 0x159201bc0370095 0x39625d842b0b7a)))) (q (q (q (w 0x43e2c081d10de5 0x1344162801d08a1 0x75c30682d50f76 0x7405680e4803b) (w 0x25c16a87b10f1e 0x7401b8574803b 0x12c03d810f00e6 0x177a00ec84b0f42)) (q (w 0xde16a80cb1052 0x1ef4223814b0f65 0x22401b80738f86 0x1ca01bc04b003a) (w 0x7404e80370c1e 0x2f445e801d8f42 0x3a00ec01d0f46 0x14da01bc1b70352))) (q (q (w 0x147a025c5c70c66 0x186c4804073870a 0x168a03dc32b0c7e 0x18fc30d82b70382) (w 0x39625d883d10b2 0x95a087c069062d 0x52e2a2853f02fe 0x11fa0b1c4f90735)) (q (w 0x1e4c2708395117e 0x3b42b5859b122a 0x124447c88c90c76 0x157c29e879d0c26) (w 0x1e5c07e84750f2a 0x6e4473879f0a8e 0x5fe21e88230382 0xe6c369870101c9))))) (q (q (q (q (w 0xe9c23687990b32 0x1d7c3cb88e702fe 0x7406a89b10ee6 0x1d6a072c095087a) (w 0xc740bfc307012a 0x22e20d4c01d01ca 0x1e140dbc5b10016 0x74600e8773064e)) (q (w 0x7440fec0950ebd 0x1d0a072c1a901ca 0x3943a38307012a 0xc1c04a876681cb) (w 0xe4a072c0e50f36 0x54c385401b8036 0x187415b81c100f6 0x225442c863f0c36))) (q (q (w 0x39203dc7d5107a 0x6d41aa40e5812e 0xc2c39f41a98522 0x267a125c0e503a3) (w 0x956455841b0806 0x1e620d4c5eb0351 0x223c3ca846d10ca 0x1d7c3c281a90f3a)) (q (w 0xc4418783010ea2 0x92c39987970926 0x39432a41a981ca 0x1ea0d4c1a90f36) (w 0x1cd418e84bb0712 0x10f439787290e72 0x6a423384710616 0x1d7a03dc01d01ca)))) (q (q (q (w 0x92e399830f013a 0x1ee0d480e500f6 0x39403d86550f35 0x3962ec899280f7) (w 0x18ec259859b04f5 0xae40dc85bf10b2 0x2ac056860b056a 0x66403941a9873e)) (q (w 0xfa41ca853880e7 0x2544d84257815a 0x20d213dc30b0e7e 0x145415b42c7834a) (w 0x190a16ac239047a 0x7f41d885b10016 0x7f613d8733010e 0x24f217bc1c50d81))) (q (q (w 0x52409f84190382 0x16f430d861d056e 0x18f442c84dd09b6 0x93412b413f8926) (w 0x95e0e2855504d6 0x140c2f581b51159 0x222c3ce430388a6 0xc443af87510606)) (q (w 0x1e7c0d48795061e 0x12cc25d879904ae 0x742298773027e 0x1b6209fc7970926) (w 0x4041e9856b0802 0x184c47c831110fa 0x114c24984db0a1e 0xe0c1fa41018f2e)))))) (q (q (q (q (q (w 0x16142d141a991be 0x244430988f910fa 0x156c44781a90732 0x1b9436b81010f3a) (w 0x14c33986690e0a 0x35426e84db0292 0xcbc3cb849308a6 0x743b9813f065a)) (q (w 0x138403081028203 0x198c201814901de 0x124c12a841b0d12 0x1fac1ca883681df) (w 0x5260e285550a76 0x6a618883030ea1 0x2ac06486c310dd 0x1d443fe879500ba))) (q (q (w 0xc442c2888f0b12 0x23640d4879d11f2 0xa440a4879f0c16 0x18d43cc80ef0ebe) (w 0x12cc25b84bb0c6e 0xcbc19687850202 0x3f409f8315064e 0x1d1c3cb845303fa)) (q (w 0x1ec00e827b0ee6 0x2ae0d2800e80f7 0x2fa064c13101f1 0x1d6a077c3ff0806) (w 0x42c0074101813a 0x26c1a686f3010e 0xc1c185809d0e5a 0xfc4334410b80f6)))) (q (q (q (w 0x4c62d186db0e0e 0x32617780c905e9 0x11f209fc09700f5 0x4fc12541a9880a) (w 0x25b203dc10b00f6 0x42e2228557072e 0x38e3cd830701c5 0x90c256407b80f6)) (q (w 0x16f4077863b0d06 0xa4c2f140ef8836 0xd8c03684e0827f 0x12fc0a1415382a6) (w 0xadc07782b88287 0x3be18e81530286 0x8d20a1c54d113d 0x6b602481ad1016))) (q (q (w 0x1dcc0bf830b0e5d 0x12442e280ee82ff 0x114c0bf80d5116a 0x1d8a00ec01d0f42) (w 0xc2c39b8307012a 0x1cb200ec01d0f2e 0xc1c19140ef812e 0x5fe00e809d003a)) (q (w 0x1d7a0fec6670cf5 0x5fe0bf801d03b2 0x5fc2f682db027d 0x76071807b003a) (w 0x2f203dc02d0fb9 0x7600e87a3117a 0x2f630e84b70c79 0x1ba2071c06301bd))))) (q (q (q (q (w 0xebc1fa80350cde 0x138407080670cb6 0x1f3201ac455083e 0x4fe33489090dd2) (w 0x1c440bfc00b128d 0x162431641d98e1e 0x9562c2862c8497 0x95e017855f03e1)) (q (w 0xb041778181001d 0xaa42e485cb0132 0x2aa13dc089051e 0x189c08840ab8366) (w 0x2ac3ac41118792 0xc0e01781ee8157 0xc2c182c0950e7d 0x92a191c725062f))) (q (q (w 0x5fc3c8424b8932 0xca618482f90eb2 0xc1c3b6830b0e7e 0x7660ec87128663) (w 0xae21a5c0ad11a1 0x93c0ef434d87ae 0x6e1f2801a83bf 0x1c7a127c6050a11)) (q (w 0x22c2a343538c12 0xd8e04588c086ab 0x1662067c299019d 0x154417b42998bf6) (w 0x7862d981e085ef 0x42a13dc2cf04f5 0x114c456410b8bfe 0xc6e2ae831a859f)))) (q (q (q (w 0x33a1b3c2911255 0x10fc14c40cf8c1a 0xbde30082f68533 0x5221c4c55911ed) (w 0x216415c41498c02 0xb2208ec11f023a 0x146a08fc60d03ae 0x76438b42c98b12)) (q (w 0x76618582f90612 0x10a203dc02700f5 0x10aa1c9c479080a 0x18a41c843af880a) (w 0xef62be82f48723 0xf6e2a7898b09bd 0xf9600781a50eb1 0xe2e211838b0795))) (q (q (w 0x22c21f4c4bb0891 0xadc15c81c9038e 0x1b8449a82be87e3 0x76618381d887fb) (w 0x146a200c48f0d25 0x10044b4851f12b2 0xef631383bc8803 0x5f20c1c1cf0305)) (q (w 0x121c400417d8406 0x10462fa8872839f 0x16b221ac3010e7d 0xb0a21fc57f04a6) (w 0xeec1d1444585c6 0x160c4bc44498876 0x1156442851c88a3 0xd3c17782530c9d))))))) (q (q (q (q (q (q (w 0x11c6184875888cf 0x25d223ac5910a55 0xf9c2cb419b8336 0x11f614d84aa88f3) (w 0x17e2245c3d50a35 0x65c0f841198232 0xa3c16582c08927 0xe5c2a985388583)) (q (w 0x1eb400e44ab8bea 0xdc3db401d82da 0x13462ae82e68993 0x10ac21480bb1225) (w 0x10a405c816289f3 0x58e22083ff0c82 0x26b2107c20f05dd 0x1c3a27fc787040a))) (q (q (w 0x12ec21745098146 0x143600587108a17 0xe4212ac61504a9 0x84c0d643918c4e) (w 0x145604082f0835b 0x1132181c5570605 0x372226c2850b4a 0x70409289130052)) (q (w 0x197415d88a7038a 0x10b605b83ff085a 0x147e015814f01bd 0x15b229ac6190b8d) (w 0x48405f453d8c3e 0x208205fc2bb056e 0x5ae1bc837102d6 0xfbc11280270769)))) (q (q (q (w 0x9e45f87fd0cea 0x31620980c5086d 0xec2099c4870265 0x18ac4d741b7836e) (w 0x2e401343b18942 0x13ec12682bb048a 0x14ec25e85c309fa 0xe5c08584ab096a)) (q (w 0x9e2af85f5038a 0x7c2085c37f0801 0x53c01484e100da 0x86410d825680db) (w 0x17a42f084748437 0x104e27f8112876b 0x18ec2b980510401 0x184c06b81bd05d2))) (q (q (w 0x14619385fd050a 0x80620784210769 0xba648182550d59 0x8441e285930469) (w 0x21ac437811101f2 0x1c8440b80d308fa 0x842069c60f0586 0x177a088c21f048e)) (q (w 0x23fc2ef42119022 0xe1401a421f8112 0x2241084035883e 0x8d648186ac8423) (w 0x21121dac2c70bc5 0x108619e86250ca2 0x4f6059813d01b5 0x11d614880f51025))))) (q (q (q (q (w 0x19a2243c2910e05 0x1b6c24a84e1029e 0x1c1c25b84bf0262 0x187c3ff44ab8b46) (w 0x185c246862c896b 0x8140838230897b 0x235a29fc78709fe 0x9d441045478b06)) (q (w 0x13fa2a7c37906e6 0x11b446a44ff820a 0x15960cd86dc8aa3 0x1d2c3de82dd0f01) (w 0x5428d42dd8e4a 0x53c071456d90ae 0x6d4282858e81c7 0x15d601788ca8a0b))) (q (q (w 0x1960f5806503d9 0x25aa2c0c5bf11f1 0x9c416f4587891e 0x1be2138c37506e6) (w 0x14b4308458f8522 0xe8e29683a28b33 0x1f2a1d2c52d0749 0x15143e545038a06)) (q (w 0x15062a087ca8a8b 0x1f2a2a1c5430f95 0x14b40f145498a92 0x79629681e483c7) (w 0x1f2a2b0c5610f95 0x158c3e545ab8c1a 0x16b630587ca8ac7 0x1f2a2d8c6050f95)))) (q (q (q (w 0x169c3e541d783ae 0x16a62d487ca8b4f 0x1f2a1cfc39f0f95 0x7743e541db83b6) (w 0x16ce41687ca83bb 0x1f2a2dfc7b70f95 0x191c3e545798af2 0x74e0e987ca8bab)) (q (w 0x1f2a127c24f0f95 0x52c3e540cf819e 0x47e08f87ca8297 0x1f2a224c52d0891) (w 0x14b421f44c98992 0x3460688436887f 0x1372296c4650861 0x8d208dc4bf0236))) (q (q (w 0x1bba11ac77b0b0e 0xb4c00b45df8732 0xe2200bc4850196 0x89c13d43898326) (w 0x22dc1a9869d010a 0x163c24382cb0582 0x1db2113c609052e 0x1a74160827b861a)) (q (w 0xa5c45b86090eb2 0x2843d943538e12 0x1ee43c3800f0416 0x1ac4427830f0e7e) (w 0x1e841a982230c4a 0x1f9c1dc44858e12 0x164c1e280f88bc7 0x24ac4c4872108fa)))))) (q (q (q (q (q (w 0x12143b682cb044e 0x21ac14b88b70c12 0xd4c1118625109e 0x1d6207cc7a10e12) (w 0x5a41dc4227861a 0xd4c49487c286a7 0x12420980f11142 0x11411386b1001e)) (q (w 0x160c187873f0f72 0x1ecc3d0833d0c4a 0x1f0c22985468093 0xc443ac43538f66) (w 0x88c10285e28773 0x12cc32e87248447 0x1f9c1b984ed05b2 0x2401f447d8ca2))) (q (q (w 0x5a40e784e305ba 0xdd432583a505b2 0x91c12985d506e2 0xf7c1f1847d00ae) (w 0x165423c85970362 0x194421087bd0446 0x1ecc3c0862506a6 0xa4445b84870b1e)) (q (w 0x3e4024876d067a 0x16c2004c7a1067a 0x284086403f887e 0x1db414e829f001e) (w 0x3e624387030093 0x294111c30f0ed9 0x81c1dc42478e7e 0x91c040800e853f)))) (q (q (q (w 0x9ea14fc73f053e 0xb7600587590146 0xa7c3dc80a1001e 0x163c024429f867a) (w 0x2407c829f05e2 0x1e843c88625067a 0x12605082468013 0x20cc00782dd0191)) (q (w 0x15f42bd83c90102 0x432040c833077a 0x21d43d540f981e6 0x1ef42cc80b70b7e) (w 0x84c2ca42478f02 0xaa4048803707ca 0xa7e209810c806f 0xdc3b6808f0219))) (q (q (w 0x2c3ac42a99066 0xb76187830d0e7e 0xdc3b682a9001e 0x32201bc0491066) (w 0x32600682070016 0x32400780f9053d 0x164c1e283e707d6 0x17b42f4876d0b2a)) (q (w 0x20441980370b96 0x1cfa01bc7a10092 0x23c04880f98446 0xaa616e829f801e) (w 0x91c19c81e30b59 0x23b431485e70d62 0x20cc28385910402 0x1f0a0f1c2070e96))))) (q (q (w 0x73c24b820189da 0xdb41b582f30c5a 0xfac1ef822d06ca 0x81c0f1859307ce) (w 0x28c152873f0772 0xb2c16c82d70e4a 0x2042c182a90eda 0xa7c00687cf0c26)) (w 0x363d08049006e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8117522257818525302825),(3,2393537275542229060697059556999172),(4,140203637866554),(5,102815948365981),(6,9372044998059954233408),(11,65289927228437015951573145),(13,125357748953229),(14,9371729704300569567350),(15,604183656060523895077528502472),(19,31133418919791601765507113),(26,250093207781369743348804616217),(28,905319193217540233),(31,140204310388907),(34,121501739647029),(36,1745029),(37,2576158204948905274243567503949862),(39,396339308874874885),(40,314467599763850286837285593114),(41,222654191878160),(42,1126002723126517919),(49,436900846807162889),(50,468396903785332753),(54,257520848017082000808675057681),(57,3837377684775725506565),(61,22064925534484117701410825),(63,9076653869361651925139),(64,1067482318598791300),(66,117658147291287),(69,974901),(84,9445602263284059545757),(85,99516876472364),(88,4095654622005155168305),(94,572022030372397118),(95,688330328327437770552456183826),(96,8707894651363544965293),(97,69826908110910),(98,9076770979995400216723),(99,7121285486199130292377),(100,9224353924389826568355),(102,4685909893919766388768),(103,7896035226495378194534),(104,609131789255712101706524459154),(105,187093038374280377298919179410318097982241410263515276),(107,69822948237350),(113,3579091737044815364113),(114,999917878962077875),(115,531454995149824019),(118,436899747295649815),(119,959365686944497692),(124,1474716),(128,959366786456141876),(133,2109620689267213691234122830331908),(134,1278005),(135,436900846807425041),(136,1053939631060721826),(139,9445881489759491432608),(140,396351403905458184),(141,38387896309796549945917471),(142,4686004453566807531547),(143,7010587004609315913830),(145,481942341511651369),(150,105014837387408),(151,56631627194409),(152,274854729019146898384798203934),(153,122608030015634),(158,396347005858979865),(159,21103644608691702721597055422102224912),(161,531485236082286662),(162,396339309143334929),(164,67103352950386161659338793),(165,609136625364764877852272533606),(169,3579082729848245305361),(171,8707732492637753811089),(177,2393576901411878204860020577026052),(181,9445602263284059603097),(190,49515893028487522547644576202355933219),(191,102816485318813),(193,68310876637340193592213667),(205,1787984580960362514),(207,53332018872345),(208,572013781484757033),(209,99517145063570),(212,4501428942933745917978),(214,8707642418445713186880),(215,572024229798092847),(216,1031430429688086697),(219,105563653611573),(221,499956736397221924),(230,4501537032622934736915),(231,122606016749714),(232,1278017),(233,842268249416818790),(234,9076640358562769789097),(235,100616656707686),(236,10201079832),(237,100616522457190),(238,100617059360870),(239,100067035119783),(240,4686026994657910317094),(242,100067035111527),(252,1044936279962468485),(254,27204004159657835187290116),(255,486447590608248900),(256,9445732885816805687392),(261,6494033124647932264501),(263,9224430487233363329187),(264,125906430894233),(269,490932494578032665),(271,1098979476296278169),(273,1474589),(274,216056316706820),(275,1409077),(277,139654017663153),(282,2150192940044019966578038426378274),(288,31435502800738821360656454),(293,67076987985997),(294,54429986775078),(295,1148547110884655206),(296,8338788606713825362083),(298,7181475932),(299,328789163828871193),(300,6641512467009475428400),(301,292185285143130405016711774231),(307,1807988108998335512592),(309,463904850170945558),(312,633883637795493608715499864216),(317,1474605),(320,218256615301124),(321,55528894308371),(325,4501537039771236974642),(326,47834460299289),(329,1098979476296245411),(332,572010484829167686),(335,14295515268),(346,34088551759894),(350,8707678451092096893097),(351,314473646569893875051563532364),(352,9076667383459068944550),(355,8707705475438841536675),(356,468429893161033796),(359,9003042556540749619285),(362,4686004453566807679023),(366,12550692917),(368,7932955736791659724953),(371,468429893160771625),(372,250091696550308248769913962500),(373,4353823444802960932889),(374,19345137664825822487494672),(377,104466155389082),(379,495452590638030889),(381,58034195162550745837486144),(385,3800358068347996520473),(386,12147957788),(395,12147957825),(397,31133566426178101195382809),(401,12147236888),(402,572024230268117079),(404,12147990593),(405,572024229194113079),(408,65),(410,3837386668332997222408),(415,106115691372688),(420,117108861280388),(421,5571448183400665096262),(422,14499672300780288917508),(426,34088551882774),(433,30240126844950),(435,1031427131354554541),(446,9261373532570816012486),(452,3984951630217771065385),(453,604185469449262325870014120137),(456,1130529414847176891),(457,4353850486194484994118),(463,118210990497894),(465,13423403111),(471,4353854989794112364566),(472,3837377677626752401433),(474,8707705475438841536665),(476,1409053),(477,74357535088955371766227094),(481,222658218901580),(483,486445941139087401),(491,216057726263300),(493,117269383594356077916061712),(494,1144019321196298385),(500,4685909891718998056985),(504,292184981398848812186400325636),(508,117660629778485),(510,21103969179243074555277377280701726750),(512,2109620689267213691231374051262468),(517,14647120165776485146642),(520,423386749323616326),(521,66498041364285305107202188),(534,2393542236975084184354286167466009),(537,125356406538277),(538,1278011),(540,29016581061176261829951504),(546,4989948188904125261088249311592598),(548,74357535088955371765809255),(549,117661167190105),(550,2393470426779775550215495604109316),(552,130298302627925),(554,486445941139406884),(563,77078245480477031337967791),(568,1409089),(570,77078245358863898480386205),(573,10404391531424638001170),(575,19344510362924130330935312),(576,9076793500193768792262),(577,7416460417374964883593),(579,1148524020402397354),(581,3984965149814424313933),(585,3837377660034230853640),(590,32040076413534074370097180),(592,414377898519330841),(595,35667370430758769427669033),(596,4353823461296977666073),(597,2576140874392781290742434960359449),(598,220455168622608),(600,15301713965),(602,572022030170808375),(604,3579082731499056005151),(606,7248552027),(610,2361403943108284235792),(611,7099155351487940967603626408411166),(612,8449568162992671047782),(616,454917443333496873),(618,35667112131297494145056841),(632,58337054131051664845045813),(636,19608181976366408559500213862661472272),(639,869297544030855325),(640,14499618279578013556770),(641,15369789542),(642,8671001156069300281517),(644,959366236633006104),(645,38387748641263419956707350),(646,6899816456628497383448),(650,1126004372998078611),(655,3579064707200713932817),(658,8707908163813708046537),(659,396339309344661509),(660,3579091737048036646929),(662,74357129229059453252870342),(666,531478637602889778),(670,572022031244550199),(671,71333744642745472147267741),(672,9076870068534930358374),(673,1071984267951915110),(674,9076843043636752203878),(676,9076870065234516426854),(679,9445602263284059578528),(680,64987179224166896868991112),(688,128108474212454),(689,128108473950310),(690,32040260867456313921413138),(694,3984965150914137309189),(698,31435871668052554829561881),(700,628947292881546842220405260390),(704,59380138156083),(707,6107627605),(710,4686022466316049661978),(711,1148524020402397338),(712,130307497607341),(714,15906668716),(722,531457195313979417),(723,140203773485158),(724,140203772993638),(725,16577388646),(726,16577650790),(728,17114783846),(729,7969961829224621981798),(730,9798975523),(747,29620711947609596695445539),(751,807172572763133256171920867363),(784,15089891544996318953476),(799,69826371108926),(800,51682885672982),(805,1153061708313116862),(806,77380661420849020725108880),(809,17249058913),(812,25390246441303525124358148),(814,423386199433338905),(815,27202085455049552476389380),(816,218255339962372),(817,217706389553168),(818,220459195646028),(820,224853215133712),(824,3219725),(825,213858098855952),(826,215507366297616),(827,1416263397510015110796392331549878651709440004),(829,15052948535398095282194),(830,179777265418316),(831,38387305919409498479984711),(832,116004987011157),(835,3219739),(837,9076667381809868628118),(840,3318049),(842,4381515518200931344485162485579785),(843,3252517),(844,3285285),(845,9002853382267797348521),(847,396343706921345032),(848,3252519),(849,1126004372997906579),(851,3350823),(852,3219755),(854,3911115109376611991556),(856,1126004372998037667),(857,3219773),(861,3350845),(862,1031415580978757704),(867,3219781),(868,3252549),(869,55528894382085),(870,3173164278886158188548),(871,3187015),(873,3252551),(874,3285319),(876,4021867644610805334060),(877,4095654622005155168302),(878,217710416576588),(879,532372554574101435022629511328),(880,216061149134924),(881,224307486343244),(885,13422633001),(888,982955825293259964260374749202),(889,12483723329),(891,7121285482900595490973),(893,680091924392255496),(894,1474619),(902,8449599696438547857609),(909,1144024266716463193),(913,2576168112700459921436119235354674),(920,1153061708312854623),(930,9445602264933259804825),(935,117110136389778),(952,102266795638829),(954,14295670946),(956,14362787959),(957,3837377679278167367685),(958,9445602261633785372817),(963,106114550341789),(979,9445602264933326987421),(980,436884902143983641),(1000,8191327264458147430550),(1001,3468384250457521315862),(1003,4058752127206357917737),(1004,38387305910397901178519568),(1005,17114816716),(1006,16624242828372074685399044),(1007,35667370430758769427931209),(1008,486445391383207977),(1009,108307801612370),(1010,463904850171019305),(1012,436900846807285789),(1013,4058752127205888016406),(1014,21762362033678585266511876),(1015,5839167517),(1016,109963242963009),(1017,1098981125765111972),(1018,100065961246871),(1020,9076770979996407218326),(1022,3911115109377417396240),(1025,69822948237334),(1026,56631627382820),(1029,97318120980524),(1030,7121258459103539544200),(1031,572022031244836955),(1032,125906430894243),(1034,436897547735506969),(1035,106114751733918),(1036,106114751643692),(1037,74355727132375418508853392),(1038,12819243169),(1040,106115691405456),(1042,34088551882790),(1043,3691421732),(1045,8560320698775009566884),(1048,3837359656632313913361),(1049,12550824068),(1052,140200686117008),(1054,572024229395619902),(1056,4686026979260921790480),(1057,8523710556),(1062,9408708773487305965718),(1064,797232803100295327),(1067,59380540940324),(1068,69825297104947),(1070,35738288791561),(1074,6174728277),(1075,8449478083303542390937),(1076,3837170490052855488520),(1077,1126006022265561242),(1082,40134926082070),(1083,77378373727311667429384349),(1085,8707786537483153735837),(1086,69826908110942),(1088,396356902134743065),(1089,531457195314110505),(1090,7248568412),(1091,436889298781052953),(1094,4787126566934298380170235278000285),(1097,3579096243397449687062),(1100,121510263423040),(1102,414379549934559237),(1104,106114751766686),(1105,33551602663467881345884206),(1107,391847256133091353),(1108,752158315597078536),(1111,55529028624425),(1112,16624427273292065200537604),(1113,67626139844693),(1114,53332220223570),(1116,10872922265),(1122,396347005456244744),(1123,396364599655604232),(1124,69826907979838),(1126,4685936917165052977193),(1128,4353827965997123420182),(1129,553993337607725124),(1133,15301681193),(1134,15302197353),(1135,50583374045252),(1136,486445941139071012),(1137,292172589650920822259486687236),(1141,38387305887873854989656080),(1144,38083524784860919274651664),(1145,1523765),(1148,67077457846357),(1149,14610226646838981910546),(1151,1098979476296278179),(1153,50583441154067),(1154,3837107435809445978117),(1155,436897545118228497),(1156,38387305919409498479771664),(1159,463926291654434857),(1161,3763460089245669244944),(1162,38387305919409498815537198),(1166,3911115112128210075664),(1168,9445602261634725028000),(1170,53332421574741),(1171,869295894964731967),(1173,1031425481885761709),(1175,486445941139406916),(1176,33551602663468981058895918),(1177,292768063391211537),(1180,1098979476296204445),(1183,490942942824538189),(1185,3837251552646923583513),(1187,12148031645),(1188,468400752277372933),(1189,1098984424232886436),(1190,486445941138989091),(1191,1765480877145907216),(1192,40877614983828106290012294208568352850),(1193,3579064697305511960584),(1194,436897544312922134),(1195,9408947469215358951590),(1197,468400752277348360),(1198,3837377657284981891077),(1199,9003074083389556687011),(1200,16624611794784794387357705),(1201,9445881489759424389280),(1202,30225064149928122012286980),(1204,3726688208735562776580),(1205,50583642505301),(1207,436900846605959193),(1208,292180447668748317349927657494),(1211,59380406591561),(1212,59379802636373),(1213,436889298781077529),(1216,396356901530705925),(1217,436889300391763993),(1218,117110136389764),(1220,7121298997547969659037),(1223,73752924623204367514050724),(1226,14295515293),(1227,9076667381809868628134),(1230,74356059205296692592320662),(1233,3579064689608527888401),(1234,572024230804963375),(1235,53332220223556),(1237,116004651466837),(1239,486445941139087396),(1245,1572917)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2337980,get4 s2337980 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2337980 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16542c983c50191 0xa7c00685cb0bd2 0x1e4402488330102 0x8540f7400d8012) (w 0x8340c1403783da 0x5744504049853a 0x1ef2040c54f02d6 0x5761ca839f0952)) (q (w 0x60e17e82dd0f21 0x924095806f00b5 0x2c1a4406f86e6 0xbc407888168257) (w 0x249c15b41e386de 0xbc20f9c1b903e6 0x11942d9420d9042 0x91e1cf80c4842b))) (q (q (w 0x104a124c0910991 0x1bdc450822101e2 0xa7e14285348443 0x76e2d881db12ad) (w 0x1bc40f780290cc5 0xaa62d58996854b 0x1f0a1a4c5650db1 0x5a43e1435388de)) (q (w 0xdae32887c282d3 0x1f0a1b6c4a50f85 0x128c3e143a587ee 0xf7e26687c2877b) (w 0x1f0a1f2c4cb0f85 0x13943e143eb899e 0xfee1fd87c287ef 0x1f0a209c4730f85)))) (q (q (q (w 0x11ac3e1442188d2 0x118e23187c2887f 0x1f0a0b7c16f0f85 0x5843e14465893e) (w 0x57e0af87c282c3 0x1f0a0adc15b0f85 0x5b43e1417182e2 0x11a627387c282db)) (q (w 0x1f0a235c4eb0f85 0x13bc3e1446f89d2 0x11e626b84d288e7 0x11da23ec4d70cad) (w 0x15c00e447789ae 0x12162fe84b4803b 0x91a24fc5fd0a79 0x117428f424788da))) (q (q (w 0x128e2fd850a88bb 0x472252c5ff09a9 0x155c2ba411d8bfa 0x12d61ac84f08953) (w 0xfc2264c60309f1 0x180c0b143f18c02 0x11ac038846882c7 0x11a61cf852c80e3)) (q (w 0x132e1fd817108e5 0x44a266c3310f41 0x22a416240fb81f6 0x37407080ad00d2) (w 0x21dc49042c58052 0xf141f380fa899f 0x11c11682090b26 0x22341b78341067e))))) (q (q (q (q (w 0x92c11a40fb8016 0x116c24888b304aa 0xfec1df42098ab6 0x170c1588538845b) (w 0xd0602c8850846b 0x1b721dfc6c7070d 0x13561c384d38d92 0x11a62d6840d08d1)) (q (w 0x1c3226bc6d50de9 0xb82271c40f08ca 0x3ac00b803b067e 0x5e06582d302de) (w 0x1e2201dc7010b45 0xf7c32442e182fe 0xb6410844e58c0e 0x97c13188b08423))) (q (q (w 0x12a418188690322 0x16a273c1c5005e 0x2322274c16102e2 0xfc32544eb8be2) (w 0xfe312864905de 0x7142aa80b70fd5 0x20616c808089db 0x12062d6839f0901)) (q (w 0x164a267c2cb099d 0x12ba1e2c3c50792 0x58440b43c987c2 0x58616b837106e6) (w 0x20e440b817106f1 0xa4c0884171868e 0x172c31382f30fe6 0xdcc40b80550252)))) (q (q (q (w 0x15616b829106e2 0x7c2088c05d07e1 0xcfc1b841298d2a 0x6e4279854883e3) (w 0x23240e08930867f 0x184c2f882b70c76 0xfc648387fc87c3 0x1f7a257c82105dd)) (q (w 0xb843a944ef8aa6 0xc2c18482f90e6e 0x32c00e881a85c3 0xa4c4a3401d8aa2) (w 0x4240c082f48613 0xf41fd807503ea 0x9dc078820c807b 0xa4c3a74075902e))) (q (q (w 0xb5c084c5ed0122 0x179414a80d08303 0x8360cc890483eb 0x14aa0f9c1f303f5) (w 0xdec2f5850308a2 0xe0c35641fb883e 0x18b42dd851b00e6 0x175a039c255129a)) (q (w 0x19844b4818b050e 0x80c11f82b68527 0x1aac149817b037a 0x16241e186dd0d5a) (w 0x8920bdc25500e6 0xd3415b80af037a 0x1b4c2ef420387ae 0x2dc05986631162)))))) (q (q (q (q (q (w 0x6560ca8826847f 0x75e16881d70551 0x43a149c2650669 0x228c1db410f8976) (w 0xe6c369803a852b 0x18fc2de861b0852 0xee25d8447107a 0x137a035c06b09b5)) (q (w 0xa5202fc05f00c2 0x150c2a5803b00c6 0x136c0dc859b072a 0x16f421485330262) (w 0x2ec42c82b70486 0x187431f861b0fa6 0x12ec2fb8447107a 0xc400181ca8077))) (q (q (w 0x1a941ea83b700f6 0x14c26488410cd6 0x152c26d803b0ce6 0xe5429985430262) (w 0xadc21481b90486 0x16f430e861b0b36 0x18fc42c80bb0172 0x111c2fb87d3107a)) (q (w 0xc92001c3e90976 0x12a018c5bb0a62 0xc4214403b84b6 0xaea025c4bb0b82) (w 0xabc215403b8076 0x158c3a540618b8a 0x168c2b5851d0f8e 0x1ac26e407b8a96)))) (q (q (q (w 0x20e041851480d7 0x111c208806b1225 0x124403082990e46 0x12ec22385f707fe) (w 0x184c001832d065e 0xfbc0d487fc8177 0x210c26d80ff0ad6 0x111c24b87e90a52)) (q (w 0x1ff207fc6130976 0x11fc1f780b7075e 0x137403584db0ad6 0x12ec22385f71086) (w 0xc196832f063a 0x124405187b28263 0x21f2098c73f0262 0x4c625d81310bee))) (q (q (w 0x6a6001831d0f41 0x1d2438e802f118d 0x3fc43e425b888e 0xea426d40ff8976) (w 0xa56223841111be 0xcbc2fb80ff0261 0xea07fc003065a 0x244c025852f0a66)) (q (w 0x12ec030832d065e 0xfd41e988428077 0x19cc37284db01fe 0x12ec3b6832d00d6) (w 0x125c001832f088e 0x38c01d842e8097 0x892098c4bb016e 0x8740ba81cb0322))))) (q (q (q (q (w 0x1a9c2b9856b0626 0x1b4436b86b30dc2 0xaec20385330736 0x19f41cd421d8856) (w 0x10942e380310ade 0x43c24a848d043a 0xc7401d806b00be 0x1db407f832d064e)) (q (w 0xc03086130096 0x17dc25d844710fa 0xee284871c8063 0x17e04a809d0e6d) (w 0xec05b80310945 0x12c3b6844700be 0x12c01884108097 0x892018c4470976))) (q (q (w 0x4c406e894f004a 0x12ec215840701c6 0x1c3c2868994804b 0x5d41b1404b8e2e) (w 0xc3402580b7004a 0x21f40018327104e 0x111c18785f70976 0xa5405d40258062)) (q (w 0x1ea02fc4bb0922 0x79c2a181cb02ea 0xe5429986a50e0a 0x14c12d81b90b82) (w 0x4c41b1842b085e 0x17c38e80b701c6 0x12ec43e859b004a 0x111c001832d065e)))) (q (q (q (w 0x1372012c0310bee 0x1e4202fc06b08fe 0x18639f87590442 0xc34317865306ea) (w 0x9406a805f0912 0xc418784bb063a 0xc54193832f065a 0x1cca02fc4470006)) (q (w 0xc18e805f036e 0xe0188025061e 0x6a402fc1650e7d 0xc4012830f0006) (w 0xc630d828a8007 0x97c131843901bd 0xad203dc257005e 0x25c44b081e9065a))) (q (q (w 0x16a03dc07b01ba 0x1cfa05dc16d02be 0x1fbc39f40ff8622 0x4c61fc8764821f) (w 0xd2a0afc9950e59 0x5b411680eb072a 0x1fe20b2c05b0072 0x13a41bb416d88c6)) (q (w 0x2dc205417586d6 0x9744c4407d80fa 0x6bc0f0863e8353 0x6de2d081c3063e) (w 0x1fa037c06f06e1 0x1fe14d894b0b92 0x104c02b87e302c9 0x157c4a1405787fe))))))) (q (q (q (q (q (q (w 0x78624c893e8387 0x7320f4c94f11c5 0x155425341cd8512 0x9740f7421d8bee) (w 0x100c164840084b7 0x181c0b642958b82 0xa66350866282db 0x171c28e86210cf5)) (q (w 0x184c421849512d2 0x18b42c486e28537 0x18ac14d42af84aa 0x50425c429b891a) (w 0xe1c00980e0856f 0x47425f81268027 0x66c0be411d8166 0x19d433186a9044a))) (q (q (w 0x9fc1b188250242 0x5f62b8828a824f 0x7a20cdc35309c5 0x19411f41e9844a) (w 0xf5c122818b0576 0xe643688203044a 0x71417b890f01ce 0x472101c55b0bee)) (q (w 0x20e208ec141065e 0x10841ef84e50996 0x15240ef82ee8283 0x10c407285e10bba) (w 0x25743ee40e58b5a 0x189c14e820e8517 0xb2625b880e841f 0x10bc20280b50ff9)))) (q (q (q (w 0x38a05ac397094a 0x1b448e42d1815a 0xcd640a849112d6 0x124448184bd00e5) (w 0xd2e265864c80e7 0xd36056831504d5 0x4fe03589a5027d 0x1062100c3ed0401)) (q (w 0x11641bf877b052a 0x1ac33a43638aba 0x130c31e4377934a 0x120c00e43a98be2) (w 0x1744169899d109a 0x243a00ec0cb0b92 0x7cc0fb40cb872a 0x157c35e88da83e7))) (q (q (w 0x188c1f2834a83ef 0xfac01c434b86d6 0x69c3ac43af88e6 0xe941d783c0834f) (w 0x2ee20980bb071a 0xe3605b844301b9 0x7de0dc81c503ed 0xc42d185010dfd)) (q (w 0xacc158863b0b8e 0x11c2018c6130bee 0xac6183876d036a 0x9243b682fd0019) (w 0x140c292882b0562 0x16bc12984ae8493 0xab42e385010ad2 0x17642e9805d0c76))))) (q (q (q (q (w 0x151436889130b36 0xe541cd84c30a86 0x200c46886410f22 0x6e43e786130062) (w 0xab622083ff0bee 0x2ec209834b0795 0x1e841b5815d0e4a 0x22d42d485a70b62)) (q (w 0xab42d885450a82 0x17dc0de81c10f42 0xffc281855b0abe 0x1bac12487b30882) (w 0x7dc0dc81c50a96 0x82a05dc8db0662 0x23e411085830a7e 0x17cc0a141f7808a))) (q (q (w 0x3dc024805a8287 0xe0c469824a8093 0x1be03782c281ef 0x1c620b0c17102c1) (w 0xdac0b0417183b2 0xc0c4a486cc82c3 0x92617b87c68443 0x2202156c0691101)) (q (w 0x139c15684c506be 0xac611d80b30aaa 0x89433480230d3d 0xac41cc86d10dae) (w 0x714110823b0166 0x116c3d942b18aaa 0x66c28283ca8587 0x18e438d419b871e)))) (q (q (q (w 0x10343e8816d0966 0x66a0b6c43d0896 0xb0c0b6838f131e 0x6443b687590bd6) (w 0x1b440c28225032a 0x118406c839903da 0x16ec27e83950562 0x14ec3eb80ad09e6)) (q (w 0x17dc07387eb043a 0x1c9412481c50aaa 0x13f415887d681b3 0x117c29d80e7043a) (w 0x1c942fb84ed01b2 0x3660e285550fd6 0x7ac032823b0989 0x66e45c873e82db))) (q (q (w 0x219c3b682dd061e 0x2543b642b18f42 0xc0417e82c38e7e 0x92406c82b10f22) (w 0xac40c2816c8563 0x1f5c0e287eb0242 0x3bc3b142b18aaa 0x170406c88b50622)) (q (w 0x3be158818f043a 0x27404a82fb0f2d 0x3bc007881105b2 0x92410e85c101b2) (w 0x26c3b140ef80ee 0x170406c8099116a 0x3bc158818f043a 0x17dc06c80d5000e)))))) (q (q (q (q (q (w 0x87427e85c3038a 0xca003c2b10322 0x109c112866d00c6 0x64400380270172) (w 0x17dc29d80d901aa 0xdc10e84fd0fd6 0x1e2aa81c50562 0x1fac09082ff11e1)) (q (w 0x7ac11d80650562 0x15543eb81c5000e 0xeac24a83d88067 0x18e41cc86e3122a) (w 0x1b5c01980030592 0x8ec10c82170cd2 0xdc00381eb00ca 0x4842fb853b0562))) (q (q (w 0x15543eb81c50fd6 0x1e10e84fb0b76 0xe62019c4c709bd 0x19c016803309ae) (w 0xd6c0f740678526 0x1b5c0198399075a 0x19c25686690dea 0x4840e2855506ba)) (q (w 0x17dc29d8319063a 0x1f5c00381c50fd6 0x18c33140338aaa 0x18e4a481ef0cc2) (w 0x9941af867307b5 0x9c05c842700c6 0x13f400383190066 0x87429d87d70242)))) (q (q (q (w 0x7142aa85f70fd6 0x1c22387bc800f 0x1fe430387ce804f 0x2b41ca84530f66) (w 0x7142aa87eb0a76 0x9c0a484b30c72 0x16ec2fb8007087a 0x25c0864007843a)) (q (w 0xbf4030402781b2 0xc343ac820b0067 0x9c3d9830f008a 0x36418387a102de) (w 0x2540874027800e 0x3643b6809d0f66 0x1e82013c7bd004e 0xb6408b4063862e))) (q (q (w 0xd1c1a0817480cf 0x18e43e7405980b2 0x5242dd84b307be 0x9c21f85f7043a) (w 0x3a003c0d9000e 0x20e423e40278306 0x1d6204dc64f0c8a 0x2440d140b9840a)) (q (w 0x202c27f836e81b3 0x24e2077c3590eb2 0x1d6206cc5ed01b2 0x1e42087c30d096a) (w 0x21c013411785fe 0x24e04a876d0126 0x1e4426682d70df9 0xd640d682268243))))) (q (q (q (q (w 0x52409582268293 0x1db41ac82e5001a 0x52609084cd05ae 0x5a40fb85bd033d) (w 0xd64186810f0eb2 0x24c39281490f66 0x48426682d70eda 0x48406c87b28243)) (q (w 0x526090830881b3 0xbfc2c182bd0eb1 0x94c30c817591f2 0x172c233809b0f22) (w 0x12cc0a485d10b92 0x59c13780d912de 0xca43d0878702d2 0x26e09d80930e4a))) (q (q (w 0x1e8409080ef11e5 0x1e1c1a2830d060e 0x26c3b683070f42 0x105406c86fc8137) (w 0x1db418680ee8307 0x60c3c880a3067a 0x78a077c4cd0242 0xbfc4054183867a)) (q (w 0x172c0c1879106de 0xcc43d081490ba2 0x55a0c7c1210136 0x160c25887590356) (w 0x18640c7883911f2 0x172c2f581830f22 0x4840a481610ba2 0x1ecc19887a10136)))) (q (q (q (w 0x43c3b6415781de 0x1ecc19887a102ae 0x43a04dc09b01de 0x1e44054865302d2) (w 0x3be04d812105fa 0x1d64050812b11e5 0x3be07787b3061a 0x6e41dd80411019)) (q (w 0x229c06b81f30f7a 0xf7409a8139050a 0x94407d83570f02 0x251c046809f062a) (w 0x1d6440581ab06de 0x24c392879105fe 0xd643e785f10242 0x173c2e485d10b9a))) (q (q (w 0x3bc3b681490bd6 0x5fc3b640418136 0xf43d5409381de 0x1f1c4a382a712ee) (w 0x174403a836f1042 0x12c406c81210b96 0x5a402080930eb2 0x3bc3b681490bd6)) (q (w 0x20740968174807b 0x1e9c3be87910082 0x184c01e86530152 0x484077876d01b2) (w 0xf6266809b0f9e 0x2082020c791086a 0x1d6203ac3150222 0xf40e84093858e)))))))) (q (q (q (q (q (q (q (w 0x26c0d887a08137 0x3e204fc0410522 0x27e04f80a9807a 0x21ac00c80d30109) (w 0x17b4053868b03aa 0x1fcc03f85c90b96 0xee200cc3370522 0x1fe01e873f0356)) (q (w 0x73c053844903f1 0xbc404181e50fea 0x17141c2807505de 0x21943de841b083e) (w 0x1e043d9845b0936 0x17242e585cf0bda 0xb5c03f87f30032 0x1f1c06a803d0e7e))) (q (q (w 0x660208291013e 0x6403ac30b0f41 0x1cfc111803d0e7e 0xf40864019807a) (w 0x1d6440583b480ff 0x160c1ac81b10962 0x122041c0410522 0x32416382f504e6)) (q (w 0x172c044800f040e 0x6ac04c869b0b9a 0x126020829105b6 0x3a042c03d01fd) (w 0x172c1e280890192 0xd9c04c869b0092 0xb6c14880850eb2 0x2a400c87250082)))) (q (q (q (w 0x2402483b88033 0xd64172803d0e7e 0x126020807f0eda 0x5ac02a82771041) (w 0x124329405585b6 0x10403f876d00aa 0x58442187ce8093 0x2743d9849b0092)) (q (w 0xb6c01e873f0106 0x1cfc03a807f0eda 0xd43d94049807a 0x79c2f585ed0f8e) (w 0x1db424b814708be 0x1cfc0248725061e 0x1a6c1dc4035807a 0x1cfc187876d05ae))) (q (q (w 0x1d401a8041007a 0x1e8201ac03d0e7e 0x1cfc111809b0302 0x9541fe4055807a) (w 0x6c40b087c70f9e 0x1fbc0f085871166 0x25e414882d7027a 0x116c24d830f0eda)) (q (w 0x1e042fb80550f66 0xd404d87a103ae 0x10400c80490e4a 0x5ea00cc03d0e7e) (w 0x1d2c3e388db070a 0x30201ac5f70032 0xdec3ac80350a06 0x107c18083110b06))))) (q (q (q (q (w 0x116c4bc85871206 0xcf401f40358936 0xd601a87b2807b 0x10841cf837d0281) (w 0x89201fc5b107be 0xe6c368838d0046 0x10b446882870512 0x6cc43d4041816e)) (q (w 0x1d6400588a1001e 0x1f1c46d83cb05ce 0x3c40ef86bd049e 0x163c24384750d46) (w 0x1e440048625067a 0x643a585c3050a 0xfa004c7a10556 0xadc3ee403f86d6))) (q (q (w 0x268c07b82550d5a 0x6f435e87c70ef6 0x1d2c15d81b90176 0x12624889030032) (w 0x1b43ee816d11c5 0x1cc20084b10a32 0x1f1c46d877b01ee 0x17dc00c874b0662)) (q (w 0x15622d84911206 0x17ac2b0814b059d 0x12405980550a06 0x1043de8009007e) (w 0x1d2c22d83a702ba 0x1e842fb82ab0032 0x1e42004c5b10662 0x189405680e3089a)))) (q (q (q (w 0x10c42f384370966 0x643a581f50d02 0x1262f582ab01aa 0x8ec45881870989) (w 0x160c2c088e30576 0x70c0f781850a56 0xecc418837b0fba 0x140c2f58049072a)) (q (w 0x240c1b1889d0f8e 0x354248847712a6 0x16c419885f708b6 0x243d5802f0dd6) (w 0x1d2c3d980350e7e 0xf43c840498032 0x96a01ec27d050a 0xc5408c83750fba))) (q (q (w 0x42c4b2407391c6 0xf3412b895b0426 0x16a43ed825d04f2 0x20e432584e506ea) (w 0x17dc22d807300ba 0xf400c874b005e 0xcc43d0836b07be 0xedc2448200807b)) (q (w 0xf7c01e8381113a 0xa84024816906d6 0x231437583310f42 0x1cfc00487ab005e) (w 0x116c00c874b006a 0xe343de403d8f66 0x243d5802f007a 0xd439f80190e96)))))) (q (q (q (q (q (w 0x6d40fd40098f66 0xd8c10d87c70eb2 0x1ecc248845b007b 0x15e2024c0190e96) (w 0x171402a80738bd6 0x184c08d82ab0836 0x17dc248801908b6 0x1f3c06a80250f7a)) (q (w 0x9402487aa804b 0x1f3c30987b311f2 0xf442140258012 0x243e787b308b6) (w 0x34201ec0190e96 0x16b4210808d1356 0x1eac020815d0f7a 0xaac22d80d5007a))) (q (q (w 0x1ecc01a873f0bee 0xf601280190e96 0x170c1f0832f07f9 0x1f1c46d82e70246) (w 0xe9c02087bd00e6 0x184c2fb82ab08b6 0x123c00c874b0f9e 0x12c41c440418932)) (q (w 0x12600c874b0f8e 0x17dc19782b300f5 0x105c018887480ab 0x166c2a483950766) (w 0x6e40e080550c76 0x184c2fb845b0662 0xda018c02f10d2 0xea403d4037805e)))) (q (q (q (w 0xc42d687bd016e 0x143c281803700aa 0x1043d586eb0092 0x1224000817f0eb2) (w 0x184c0128169007a 0xd439f80090f9e 0x643a5845b01aa 0x17dc3d983310f42)) (q (w 0x198408c86628013 0x644135826304be 0x12a4273830310d2 0xcca012c1c5005e) (w 0xe6432e8637024a 0xcc42e182850a72 0xc612286bf0da2 0x2cc45882630549))) (q (q (w 0x89412280310576 0x61c0e280e70322 0x14e405b8398806b 0x1b4401a824d056a) (w 0x39c0c88187044a 0xf5c0184035838a 0x8c11f826b0576 0xd40f680650376)) (q (w 0x39c003845b004a 0x8e2fb81c50aaa 0xa1c018804f0449 0x960e280e70576) (w 0x149c4a480690989 0x1a7c0f740318662 0x2cc018823f0052 0x1c22d8245004a))))) (q (q (q (q (w 0x8c2fb81c50aaa 0x892012c0190e96 0x884368823d0062 0x14e405b80b30732) (w 0x1f9412682b5050e 0x39c003845b004a 0x8c2fb81c50aaa 0x9aa012c0190e96)) (q (w 0xab426280b30232 0x940178303047a 0x240e280070046 0xcc400c874b08b6) (w 0xa5420e40098f66 0x5a400580008047 0x122424d873f128e 0x1e8406a80190e96))) (q (q (w 0x25e4000c7b30662 0x62c10480230a32 0xa3c49587c70ef6 0x1e8400487810596) (w 0x15543d9845b0662 0x240a005c0190e96 0x1d2c10486ad0002 0xa3c49587c70032)) (q (w 0x243c082cb0b0e 0x1ecc22d83310f42 0x7ac0dd8268804b 0x940df85370063) (w 0x161c16286e10d5e 0x1dec27a894b0b92 0x215c2c4858508b6 0x1d2c2f985550016)))) (q (q (q (w 0x1d6449587c70032 0x243c082cb051e 0x963d983310f42 0x6fc29b80650061) (w 0x155437086ad0d5e 0x3c03b85870be6 0x162401281a50366 0x1dec00588570b0a)) (q (w 0x1d6449587c709ea 0xcc43d082cb08b6 0x15540048781051e 0x2e00c874b0f66) (w 0xb2c408894701fd 0x1f1c012c3310f42 0x643a5800b025e 0x7aa005c0090f02))) (q (q (w 0x64c0dc81dd0352 0x1f1c46d83370552 0xbfc012873f0f22 0xb2c00c874b0622) (w 0x251a012c3310f42 0x5cc174403183b6 0x92c4a380010b0e 0xc43e786530c26)) (q (w 0x1f1c22d877b099e 0x943ac892b11b6 0x1e04165828f0016 0x1ecc19887a10012) (w 0x13a2000c0190e96 0xaa419a86df03ba 0x9543c88519066e 0x116c3e783011086))))))) (q (q (q (q (q (q (w 0xcc43d080190e96 0xe0c14687bd0936 0xfc05689548063 0x1ef43d58031109a) (w 0x126c146802306c6 0x116c3bd80010e7e 0x1d6449588db0f8e 0xb2c147800b004a)) (q (w 0xcc43d080090f02 0x600c874b0f66 0x1e02004c2d9043d 0x91c23680c50196) (w 0x172400c874b003a 0x16dc20186610b6a 0x249420d87bd0dba 0x1d64004809910ca))) (q (q (w 0x3dc12a89790962 0xdfc3d583850922 0x1f1c2298725134e 0x1c9419187a10422) (w 0x760b789628017 0x1cc2012c2110e49 0x5940b188390b52 0xdec1c287bd00ae)) (q (w 0x2534291803f0826 0x12c40c9812f0f56 0x1e043ac85f70092 0xdac00e806700b2) (w 0x236c3e3816f05b2 0xc1200ec0190e96 0x2fa018c8430936 0xa1c0de85c707fe)))) (q (q (q (w 0x161c33286ad0d06 0x1d2c1c28513039a 0x1d2a01ac5850032 0xd43bd80190046) (w 0x643a588db0062 0x184c3e3824b0be2 0x1c94012801d0f9e 0x8e1808304803b)) (q (w 0x5bc3ac80c70f22 0xc61888304804b 0x2c00e8781004a 0x7639280630e4a) (w 0x81c1e28369045d 0x3c04080c90d62 0x64c04480990eb2 0x219c3f987c70b96))) (q (q (w 0xa4418b87a105b2 0x61400c874b0f22 0xd601f8072804b 0x25439f83010049) (w 0x5e00b84cc804b 0xe7c24083c90459 0xdbc1a680ea806f 0x7ac0f6825d0042)) (q (w 0x643a58555038a 0x11ba010c16f05b2 0xfec2598095006e 0x208419d863d0072) (w 0xde0b783150672 0xfdc094833f03d5 0xdbc072837304ba 0x16b40b782d9006e))))) (q (q (q (q (w 0x15fc1774039873e 0xe41b7822b0c4e 0x8c3c88291006e 0x1f3c3e388db0c26) (w 0x5bc010803f006a 0x9419887a105b2 0x1ef400b87810bee 0x10f422b84410f56)) (q (w 0x4392800b003a 0x63d980190e96 0x1d62005c2750eb1 0x8c43ac4017845e) (w 0x861198758803b 0x1d62011c2070eb1 0x8a43ac402584da 0xde0238758806b))) (q (q (w 0x1d6201cc20b0eb1 0x74c3ac403d84e2 0x10647f8758807f 0x1d62023c9210eb1) (w 0x16443ac40498192 0x260048758809f 0x1561f183e70845 0x1d2a02bc14f129d)) (q (w 0x9fc3c040598032 0x80c0e2820c80c7 0x10400740658ab6 0xbb2033c0a50122) (w 0x1a605e84b7134a 0xddc1a484a10ced 0x22c22f811b0dc2 0x168a039c6dd0502)))) (q (q (q (w 0xbb43828127038e 0xddc0358053044a 0x2f425b82c9048a 0x22c22f811b00e6) (w 0x1ce206821480a7 0xe4c24e83d10481 0x12bc005801680ef 0x257c011829d0722)) (q (w 0x5a439f40178bd2 0x1fe1b6873e80f7 0x1cfa040c189104d 0x21624b8083812e) (w 0x1d6a044c0a30e7d 0x2262045c08b0bfa 0x236000876d060e 0x2562d5811f0889))) (q (q (w 0x1eaa04bc44f0f79 0x28439f409988c2 0xc92007c00f0137 0xc3c019409f8c26) (w 0xf7c3e740a18072 0x25614b80948147 0x29e18382e10ec5 0xb2c147806f0581)) (q (w 0xb6016829280df 0x10ca053c0a70f2d 0x6446e40a98032 0x12614e80488167) (w 0x8d205dc4611101 0x69c00b40bf8b72 0x3062ff84ee802f 0x18e2062c32d05a9)))))) (q (q (q (q (q (w 0x13d42b640c78be2 0x32e08d83768193 0x1f3a068c6250f9d 0x16c43e740d38c12) (w 0x38e1a187ce81b3 0x1f3a072c33d0f9d 0xd143e740eb8b52 0x3de1a387ce81df)) (q (w 0x1f3a07cc3510f9d 0x169c3e740fb869e 0x42e1b587ce81ff 0x1f3a086c3eb0f9d) (w 0x19243e7410f8c96 0x46631784788223 0x1cfa08fc62f0ca5 0x41c39f40f381e6))) (q (q (w 0x3c6078873e820f 0x1cfa07ac0f50e7d 0x21c39f408f811e 0x4860b3873e810f) (w 0x1cfa082c1050e7d 0x56439f4037806e 0x4960ad873e8247 0x132089c1130e7d)) (q (w 0x49402d404d81fa 0x46207ec46b00e2 0xc4403f4119826e 0x12407a82f4824b) (w 0x23c00741278046 0xde01b81128253 0x466039811908d1 0x442045c08b0c75)))) (q (q (q (w 0x16a095c0d301c6 0x1e12096c0f701de 0xf3c26a412f8602 0xc7404a875a826b) (w 0xbba04ac359062a 0x46c09f41378172 0x162424582ae8273 0x130c26087d90cd2)) (q (w 0x50607882f0827f 0x3ee06880fb026d 0x3e606880f90281 0xdc41b9802509d1) (w 0x48440c81f0804b 0x1ba023c0470246 0xbaa037c0e301a6 0x12dc09c41378bee))) (q (q (w 0x13120a0c613091a 0x1f740f780c5818a 0x208401a82f28293 0xd607a80370226) (w 0x2062089c29d024d 0xde41b9812781ee 0xbcc011819a8297 0x17c1b7881901e2)) (q (w 0x2e408282f281e3 0x416090812300b6 0x44a0abc083014d 0x2243af415981a2) (w 0x3e407d805a82b7 0x3ee166810881f3 0xde2023c2d3008d 0x20c16f803d024e))))) (q (q (q (q (w 0x133403d80890216 0x3a409980fc807b 0xb7c0468037010e 0x4b4077881906f2) (w 0xaac08580e501ee 0x234019403780f6 0x42c01b83750eda 0x1334155803d00f6)) (q (w 0x88c155803d0002 0x1c07f83ca806f 0x11ac2cd83bd08ca 0xb640a5403d821e) (w 0xdc392810b02de 0xc341614037899a 0xda043c0370e4a 0x1e0201bc0870622))) (q (q (w 0xb4c3c0408781c6 0x13340858087004a 0x21e03d8374804b 0x9439240e9861e) (w 0x38c3b84025806e 0x9401b84cd01ca 0x1d14182875a81df 0x5bc01b810b061a)) (q (w 0xc440778025099a 0x1db2012c725004a 0x257447140378002 0xa142d28883098a) (w 0x156c1ac85f70f22 0x4b402e80e5062a 0x1763e384cd0f02 0x198204bc0a3012d)))) (q (q (q (w 0x2614057866302e6 0x2940a280db027a 0x1db404b85270002 0x8dc09d8087115e) (w 0x43440c837509d2 0x1e02043c7810216 0x25e2cd80eb000e 0x36408880d111e5)) (q (w 0x3ae087859b000e 0x1ef42a281b9026d 0xd4c23185670742 0x3ac3b68001007a) (w 0x176c0688791050a 0x1c01ec0d90222 0x166c04b84e90f02 0x42c02e8087021e))) (q (q (w 0x3a2003c7c7099a 0x42c071810d1032 0x1db42668025000e 0x42c012800700de) (w 0x23cc3b6405d899a 0x1bc02e812b01a2 0x94266810b000e 0x229c3de400780b2)) (q (w 0x156c2c588e10f02 0x38c05183150326 0x118c092807080bb 0x229c3b687bd0002) (w 0x162c4708781061a 0x4b402e81930ab6 0x176085831501c6 0x2dc21585c105cd))))))))) (q (q (q (q (q (q (q (w 0x156c3c087bd089e 0x1f1c25980a30ef2 0x1e043f0803c80df 0x43c04b84e90b16) (w 0x1f1c085805d00de 0xb2c4a8403d899a 0xb9c3b685c1051e 0x1ef422785f5061a)) (q (w 0x17425980a30ab6 0xf406987c7099a 0x45a02ec025000e 0x174085812b01a2) (w 0x1c01284cd007a 0x7a003c01900b2 0x134c009401980aa 0x148c28e849509ee))) (q (q (w 0x7e22f84bd08aa 0x138412a8135125d 0x14243894025897a 0x2dc0398764807b) (w 0xc413d4055815a 0x7c0a380888063 0x64c1d380310e4a 0x1f1c2c580590ab6)) (q (w 0x9ec0008415000e 0x125c44284d08063 0xc43d580890b16 0x16413d80070002) (w 0x25a428e40318f8e 0xe4022803280bb 0x1be17e804a8067 0x3941b780e50209)))) (q (q (q (w 0x65c03182a280e3 0x1f1c02c84cd05a6 0x12c38e40638eda 0x3e400581210072) (w 0xc3c17e8717052e 0xd64031871305be 0x1640f38031099a 0x1e4407280f08097)) (q (w 0x1db4187872505fa 0x12e01884cd0096 0x2c3c8829701f1 0x21ac079800e80c7) (w 0x1e443d980d102b2 0x156c16f82fd0762 0x35402c81e7032e 0x1ce08382f2801f))) (q (q (w 0x1f1c018800f0999 0xa43ee400f8096 0x124c4ae81150f02 0x97440c806303d6) (w 0xbf40cb879100e2 0x3c05980590506 0x12c3e38031099a 0xefc0ff400f861e)) (q (w 0x1db2014c7fd0cea 0xc1401d400f801e 0x1c942f680088077 0xc400784cd0002) (w 0x12e04480008013 0x1e423d4063801e 0x19c434380430206 0x942c483f50dce))))) (q (q (q (q (w 0x221c48380db01da 0x1fa424b83010a4e 0x117c2ad8815028e 0x18c0008415004b) (w 0xc4007800900b2 0x1fb2003c7c7000e 0x1f436e4009865a 0x2040ca81e8801f)) (q (w 0x15da018c5f104fe 0x117414c40438b3a 0x18e07380af0396 0x220c24f80bd0db5) (w 0x12c13d4071864e 0x253c464404b8622 0x2e417940798bfa 0x18dc15c408180b6))) (q (q (w 0x1b7433f807d0286 0x9542c481410272 0x17c427a85c71086 0x9fc00386130f8e) (w 0x2bc449887c810f 0x63426a86590b3a 0x125431588570a36 0x13d42a68087091a)) (q (w 0x1f1c13f86cb0be2 0x1bcc3af4087800e 0xd7401580e0812f 0x17c40d788c9016a) (w 0x13d4060859d0c26 0x382015c0070f8e 0x18dc09f814d10ba 0x1dc42185890056)))) (q (q (q (w 0xe5c060859d0616 0x184c3af8761035e 0x1c2f884f50132 0xae09887c70a9a) (w 0x25a03bc30b025d 0xe2a03bc0770112 0x25e2e585dd0c52 0xc3c04d808f004d)) (q (w 0x6400d8020804f 0x19a00cc04b0846 0x1db200dc5ed0596 0x2bc0a44067804e) (w 0x3144ae802f10ea 0x156c00385f10096 0x4f43d5808f8f8e 0x26402c8359028a))) (q (q (w 0x1db204cc7250f02 0x9c02580990036 0x266044876c8037 0x13410783bd012d) (w 0x840058365095e 0x3402080230126 0x17b41ac87750156 0xb940488353014a)) (q (w 0xc043c8400b8522 0x6c033804b0016 0x122005c0270132 0x88a00dc5dd081e) (w 0x2a010c00b013a 0x1e84005c0210106 0x224020c30b0043 0x13631380968093)))))) (q (q (q (q (q (w 0x1fc026811302bd 0x61412b404d8112 0x8c1b085cb0032 0x57c05d81130036) (w 0x1dc02687f10096 0x84183817100fe 0x104025808900b2 0x33c0af40198016)) (q (w 0xa241b0828a8037 0x24cc1d482b501be 0x1d6c18e80b7114e 0xac3b0802f0036) (w 0xd4c02482e30eca 0xc1c00c843d08c6 0x184c005841502e2 0x156c01081e70082))) (q (q (w 0x20c02c80070f8e 0x4111400b8082 0xda00dc00b0033 0xcc4025808d0142) (w 0x133400d807b0016 0x552005c00b0f66 0x1a4425b80cd00d6 0xcc435b86b90cca)) (q (w 0x6e0058491000e 0x6c18981a100e1 0x1614198804b0f02 0x124408d88430b12) (w 0x17c43e384530c26 0x2a00dc00b000e 0x6a010c007023e 0x12c02f80470066)))) (q (q (q (w 0x8400c80d50662 0x16419887a1082a 0x6e25b80ca8033 0x405484a10e49) (w 0x2c2488415006e 0x22bc3e340198032 0x8c01d87628047 0x6c33240238032)) (q (w 0xc4c2c486b70d66 0x12c3e3884304aa 0x1c309800b0be2 0x1e0404180228037) (w 0x1c74025806e8047 0xae38e803d0032 0x8e02c80190046 0x12c0118021008d))) (q (q (w 0x72010c0190056 0x208402d80b900e6 0x7609181211032 0x146a011c0190f65) (w 0x643e389690cb2 0x3740a780088057 0x2605780db06aa 0x2c22f80070056)) (q (w 0x1254315805c8057 0x654018806d091a 0x117c0cb82830f02 0x843e3800b0ab6) (w 0x66428e402f800e 0x1442c284f70cbe 0x2f40de80af0956 0x35c40184851106))))) (q (q (q (q (w 0x117c0258327093e 0x1f1c005811d0ab6 0x1d82018c0070be2 0x44c04786290232) (w 0x57c48387650eba 0x117c02580310112 0x1c005811d0006 0xc61ac8021005e)) (q (w 0x62c24684950d59 0x39c0e1859d0036 0x71417b8065041a 0xd6400180310342) (w 0x1f1c005855b08be 0xbc00385f10042 0x634015402f8f02 0x36c02b83548057))) (q (q (w 0x14c0a080af0dc2 0x12c42182550b12 0xbf4309845f0be2 0x1c005827f0d96) (w 0xac4d740318f8e 0xc424684950c56 0x1f1c00586cb023a 0xd52015c27f000e)) (q (w 0x140578063065a 0x14a018c00b000e 0x12c42182550b12 0x1c00582fd0c26) (w 0xc414d80338f8e 0xc2f880190056 0x2c13f86cb023a 0x209a015c7c7000e)))) (q (q (q (w 0x1f1c00388430a2e 0x171c00481fc8063 0x64413818d0a22 0xc309845f0be2) (w 0x2c13f86cb023a 0x12343e38559000e 0x26005802b0062 0x102422e81c90ff9)) (q (w 0xcc2c480af01ce 0x1b2c08e884304aa 0x171c00c845f010e 0x1f1c2f8800b09ea) (w 0xae13f80070c26 0x13643fe859d018d 0x39c06d845d0392 0x215c0c681fd015e))) (q (q (w 0xac24684950c56 0x2427a80870b8e 0xc08e827f0d96 0x117c2f887c70032) (w 0x26003800b0c26 0xae01083590f02 0x35c24282430955 0x1c005845f093e)) (q (w 0x117c12a801b0063 0xe1a01bc00b0f8e 0x13dc0ff851d002a 0x1ad435b86c90cca) (w 0x23ea00ac0190f8e 0x5f4057858d00fa 0x127c40180310ae6 0x184c2f88019050a))))))) (q (q (q (q (q (q (w 0xc6003800b023a 0x12b44a7859f0185 0x1b4c332839d1062 0x1ad435b86b3002a) (w 0xc2f8804b0626 0x56003800b023a 0x5201dc01101c1 0x123401884950c56)) (q (w 0x171a00ac00b006e 0x67400281770cf6 0x6402583870a42 0x1600385f10f8e) (w 0x1c0a784d900f1 0xec290403d8016 0x13dc002803d0026 0x1aec36486970cca))) (q (q (w 0xc4c35a86b70d66 0x184c22f80190096 0xc424a80070006 0x15640058037091a) (w 0x36a002c7c7002a 0x1543b0403180fa 0xafc26c808901b6 0x542ac80050b0a)) (q (w 0x17c401b848d092a 0x2c3e3861308be 0x84017802b000e 0x4406f400586b2) (w 0xe6400980bf100a 0x2c001845f0032 0x26043e3854d000e 0x171c14382890cc2)))) (q (q (q (w 0x1b24369803d0062 0x17c400c86dd0dc2 0x13d4003861308be 0x2c24a848d0f8e) (w 0xc4c34c86b68023 0x14dc24f8179033a 0x167402188570192 0x184c2f8804b0b0a)) (q (w 0x1f1c2a684f5000e 0xa7c05e800e802b 0x6c2c483271006 0x13d400a80111086) (w 0x17c41ac8019000a 0x84017802b08be 0x1e04003800b0f8e 0x11a43b040058046))) (q (q (w 0x136405d800f8eca 0x1c00584b30976 0x156c31583c6802b 0x8e4106401b8f8e) (w 0x162403487fd12ba 0x95408d806d0066 0xa0c17e801b0c5a 0x1642ad8099032e)) (q (w 0x1f1c00282ab06b2 0x84005845f0be2 0xfc2002c0070c26 0x162422f811b04aa) (w 0x17c400586130c5a 0x8a00dc7c7000e 0x243b94005800a 0x20c0b84009860e))))) (q (q (q (q (w 0xae04288428043 0x2c2017c01902ad 0xc7412c808b017a 0x35418380890eb6) (w 0x1e843098019014e 0x161400385f10016 0x8400287c70b12 0xc60028019014e)) (q (w 0xcac2598983001d 0x29c044875b0006 0x14003800b0032 0xcc04281708067) (w 0x1e840188843060e 0x2c00c80a700b2 0xc600380050c26 0x1400c815b014d))) (q (q (w 0x9640a982668067 0x1d6c18e8011023a 0x2401981af0112 0x29c02580d508be) (w 0x1c309800b0032 0x1f1c00285850062 0x1400c80a70042 0xc18d8064806f)) (q (w 0xc1c05380890eb6 0x1f1c00c80070016 0xb433f4003800a 0xc7448788cd1212) (w 0x1c0db800b0f8e 0xc0b88101005b 0x162401b87a1060e 0x1400c80a70b0a)))) (q (q (q (w 0xde3e380310a9a 0xc74008859d0185 0x29c42180890eb6 0x1400385f10032) (w 0x4601880370066 0x44015c02b02e1 0x140058019014e 0xaa008c037000e)) (q (w 0x6405380110012 0xdc002800b000e 0xbdc2ce802c8013 0x12540b8809d0eb6) (w 0x1e844218003060e 0xc42a680370012 0x6400280a70f8e 0x1172001c00b000e))) (q (q (w 0x2743b64009815a 0xc7c13087a88023 0x18ac26e84b70036 0x1c005845f02a2) (w 0x29c01980590042 0x26ea00dc0050032 0x6e00d8021800a 0x1405380890e85)) (q (w 0x12cc007402b8032 0x184c005883d09d6 0xfc094400f800e 0x12c01580fb0eba) (w 0xcc17c8019014e 0xa2015c0050006 0xc7c04a801505a2 0x7c00781990642)))))) (q (q (q (q (w 0x210c24a848d0032 0x1d742ad815108be 0x7643e3800b05f2 0x2c0a8897b000e) (w 0x29c015808903b2 0xcc00d80050032 0xe62007c005005e 0x1b140a1809f0d9e)) (q (w 0x6426a80130b3a 0x1f1c003800b08be 0x10ec00482668027 0x12cc25f840d0c1e) (w 0x20f412c84eb0262 0x64053800b0096 0x2600381d90c26 0x183c21d83ab0df5))) (q (q (w 0x18dc0988143081a 0x6405384b30976 0x1f1c003800b08be 0x23aa00ac3a70746) (w 0x31c26f859d07e6 0x29c0448009002a 0xe8c30981af0032 0x13d428d8013074e)) (q (w 0x12543e3854d0192 0x6c22f8843091a 0xcc0ec800b02a2 0x3c00280070006) (w 0x32428d80131306 0x544421848d092a 0x6c005800703b2 0x3c2a684f50066)))) (q (q (q (w 0x6405380830f8e 0x92001c021000a 0x2c00180190096 0x1602c87250f8e) (w 0x12001c30f0005 0xe01180030022 0xc043c8800d002d 0xc4400183590eea)) (q (w 0xa002c76d0112 0x1d40444003809e 0x16013876d000a 0x48409188210101) (w 0x1eca003c0f5006a 0x140004009800a 0x7400380028003 0x1143c880610072))) (w 0xc3c17e830d06b2 0x1334000876d0012 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h30 h56 h58 h60 h62 h64 h74 h120 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u94 := (R u30 Z1500 30)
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
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2337980 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z1046 u5 5),(R u57 Z2070 57),(R u57 Z3014 57)⟩,⟨(R u74 (R u65 Z418 65) 74),(R u57 Z1244 57),(R u101 Z2307 101),Z3425⟩,⟨(R u30 Z668 30),(R u62 (R u30 Z1510 30) 62),(R Z2511 u33 33),Z3821⟩,⟨(R u65 Z849 65),Z1727,Z2748,(R (R Z4046 u56 56) u120 120)⟩⟩,⟨⟨Z141,Z1105,(R u74 Z2152 74),(R u121 Z3142 121)⟩,⟨(R u74 Z484 74),Z1288,Z2359,Z3501⟩,⟨(R u7 Z722 7),Z1563,(R (R Z2566 u58 58) u178 178),Z3953⟩,⟨Z891,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2824,(R (R Z4075 u56 56) u120 120)⟩⟩,⟨⟨(R Z189 u67 67),(R u7 Z1145 7),(R u60 Z2226 60),(R (R Z3236 u64 64) u191 191)⟩,⟨(R Z519 u3 3),Z1389,Z2394,Z3610⟩,⟨Z765,Z1585,Z2642,Z3979⟩,⟨Z922,Z1870,(R u57 Z2926 57),Z4147⟩⟩,⟨⟨(R u7 Z338 7),Z1187,(R u60 Z2243 60),Z3322⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),(R Z1445 u124 124),(R (R Z2461 u64 64) u176 176),Z3668⟩,⟨Z794,(R u30 Z1620 30),Z2676,Z4022⟩,⟨(R Z966 u67 67),(R u101 Z1936 101),(R u121 Z2942 121),(R Z966 u67 67)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1056,(R u57 Z2083 57),(R u121 Z3038 121)⟩,⟨(R u74 Z469 74),(R u57 Z1251 57),Z2329,Z3445⟩,⟨(R u74 Z683 74),(R u62 (R u30 Z1515 30) 62),(R u121 Z2525 121),Z3854⟩,⟨Z866,(R Z1735 u33 33),(R u62 Z2770 62),Z4056⟩⟩,⟨⟨Z158,Z1112,(R Z2191 u171 171),(R u121 Z3150 121)⟩,⟨(R u74 Z490 74),(R Z1336 u94 94),Z2373,Z3519⟩,⟨(R u71 Z733 71),Z1568,Z2591,Z3960⟩,⟨Z899,Z1819,Z2850,Z4108⟩⟩,⟨⟨Z290,(R u71 Z1161 71),Z2230,Z3260⟩,⟨Z526,Z1393,Z2409,Z3635⟩,⟨Z773,Z1590,Z2646,Z3990⟩,⟨Z935,(R u101 Z1901 101),(R u121 Z2930 121),Z4157⟩⟩,⟨⟨(R u7 Z342 7),(R Z1206 u56 56),Z2254,Z3328⟩,⟨(R u74 Z588 74),(R Z1473 u157 157),Z2483,Z3696⟩,⟨Z800,Z1641,Z2700,Z4028⟩,⟨Z973,(R u101 Z1940 101),(R u121 Z2980 121),Z973⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1072 u69 69),(R u121 Z2102 121),(R Z3050 u124 124)⟩,⟨(R u74 Z476 74),(R u121 Z1268 121),(R u62 Z2341 62),Z3473⟩,⟨(R u74 Z696 74),(R u62 (R u30 Z1520 30) 62),Z2545,Z3941⟩,⟨Z876,Z1755,Z2798,(R (R Z4061 u56 56) u120 120)⟩⟩,⟨⟨(R Z162 u3 3),(R Z1126 u94 94),Z2217,Z3225⟩,⟨Z497,Z1355,(R Z2381 u126 126),Z3550⟩,⟨(R u71 Z745 71),Z1574,Z2606,Z3964⟩,⟨Z905,(R Z1839 u164 164),(R (R Z2857 u103 103) u120 120),Z4133⟩⟩,⟨⟨(R u7 Z305 7),(R u71 Z1169 71),Z2234,Z3300⟩,⟨(R Z540 u67 67),Z1425,Z2427,Z3644⟩,⟨Z777,Z1595,Z2651,Z4002⟩,⟨Z945,(R u37 Z1907 37),(R u121 Z2934 121),Z945⟩⟩,⟨⟨(R u71 Z369 71),Z1219,Z2264,Z3373⟩,⟨Z628,(R Z1496 u94 94),Z2487,Z3746⟩,⟨Z804,(R Z1654 u94 94),(R u37 Z2714 37),Z4034⟩,⟨(R (R Z996 u28 28) u148 148),Z2026,(R u60 (R u57 Z3000 57) 60),(R (R Z996 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R u30 Z1091 30),(R (R Z2138 u58 58) u170 170),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u74 Z480 74),(R u121 Z1276 121),(R u62 Z2346 62),Z3493⟩,⟨(R u7 Z713 7),Z1558,Z2560,Z3945⟩,⟨Z880,(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R Z2805 u120 120) u126 126),Z4071⟩⟩,⟨⟨Z181,(R u7 Z1135 7),Z2221,(R (R Z3232 u64 64) u191 191)⟩,⟨Z509,(R (R Z1364 u28 28) u155 155),Z2386,Z3603⟩,⟨(R u71 Z751 71),Z1581,(R Z2618 u179 179),Z3972⟩,⟨Z917,Z1851,(R u57 Z2922 57),Z4141⟩⟩,⟨⟨(R u71 Z330 71),(R u71 Z1175 71),Z2238,Z3317⟩,⟨Z555,Z1432,Z2439,Z3661⟩,⟨Z787,Z1606,(R u60 Z2661 60),(R (R Z4013 u56 56) u120 120)⟩,⟨Z954,(R Z1931 u166 166),(R u121 Z2938 121),Z954⟩⟩,⟨⟨(R u1 Z398 1),(R Z1231 u120 120),(R u37 Z2278 37),Z3386⟩,⟨(R Z647 u69 69),(R u62 (R u30 Z1504 30) 62),(R u57 Z2497 57),Z3767⟩,⟨(R u1 Z823 1),(R Z1658 u94 94),(R u101 Z2729 101),Z4042⟩,⟨Z1020,Z2052,(R u57 Z3010 57),Z1020⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R Z1047 u5 5),(R u57 Z2074 57),(R u57 Z3015 57)⟩,⟨(R u74 (R u65 Z421 65) 74),(R u57 Z1245 57),(R u101 Z2310 101),Z3427⟩,⟨(R (R Z674 u10 10) u142 142),(R u30 Z1511 30),(R u121 Z2516 121),Z3823⟩,⟨Z859,Z1729,Z2753,Z4049⟩⟩,⟨⟨Z155,Z1106,Z2164,(R u121 Z3143 121)⟩,⟨(R u74 Z485 74),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2366,Z3503⟩,⟨(R u7 Z723 7),Z1564,(R (R Z2567 u58 58) u178 178),Z3955⟩,⟨Z892,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R Z2829 u39 39) u56 56),Z4078⟩⟩,⟨⟨(R Z270 u5 5),(R u7 Z1148 7),Z2227,Z3253⟩,⟨Z522,Z1390,Z2401,Z3613⟩,⟨Z768,Z1586,Z2643,Z3981⟩,⟨Z924,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z2927 57),(R (R Z4149 u56 56) u120 120)⟩⟩,⟨⟨(R u7 Z339 7),Z1194,Z2250,Z3323⟩,⟨(R u74 Z575 74),(R Z1446 u124 124),Z2468,Z3670⟩,⟨Z795,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2677,Z4025⟩,⟨(R Z968 u67 67),(R u101 Z1937 101),(R u121 Z2943 121),(R Z968 u67 67)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1058,(R Z2086 u33 33),(R u121 Z3039 121)⟩,⟨(R u74 Z470 74),(R u57 Z1253 57),Z2330,Z3446⟩,⟨(R u74 Z685 74),(R u62 (R u30 Z1516 30) 62),(R u121 Z2529 121),Z3866⟩,⟨Z868,Z1749,(R u62 Z2771 62),Z4057⟩⟩,⟨⟨Z159,Z1121,(R Z2193 u171 171),(R u62 (R u30 Z3178 30) 62)⟩,⟨(R u74 Z491 74),Z1341,(R Z2376 u126 126),Z3524⟩,⟨(R u71 Z736 71),Z1569,Z2592,Z3961⟩,⟨Z901,Z1822,(R (R Z2853 u103 103) u120 120),(R (R Z4110 u56 56) u120 120)⟩⟩,⟨⟨Z293,(R u71 Z1163 71),(R u60 Z2231 60),Z3261⟩,⟨Z529,Z1421,Z2411,Z3639⟩,⟨Z774,Z1591,Z2647,(R (R Z3995 u56 56) u120 120)⟩,⟨(R Z940 u3 3),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z2931 121),(R (R Z4158 u56 56) u120 120)⟩⟩,⟨⟨(R u7 Z343 7),Z1209,Z2256,Z3351⟩,⟨Z597,Z1487,Z2484,Z3701⟩,⟨Z801,Z1649,(R u37 Z2703 37),Z4029⟩,⟨(R (R Z992 u28 28) u148 148),(R u101 Z1941 101),(R u121 Z2981 121),(R (R Z992 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1076,(R u121 Z2106 121),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u74 Z477 74),(R u121 Z1270 121),Z2342,Z3475⟩,⟨(R Z702 u94 94),(R u30 Z1521 30),Z2547,Z3942⟩,⟨Z877,(R Z1761 u97 97),(R (R Z2800 u120 120) u126 126),Z4064⟩⟩,⟨⟨(R Z163 u3 3),(R Z1127 u94 94),Z2218,Z3226⟩,⟨Z499,Z1358,Z2382,Z3599⟩,⟨(R u71 Z746 71),Z1577,Z2613,Z3965⟩,⟨Z907,(R Z1842 u164 164),(R u57 Z2919 57),(R (R Z4136 u56 56) u120 120)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u71 Z1171 71),(R u60 Z2235 60),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩,⟨(R Z541 u67 67),Z1426,(R Z2432 u103 103),Z3645⟩,⟨Z778,Z1603,(R u60 Z2655 60),Z4008⟩,⟨Z947,(R u37 Z1908 37),(R u121 Z2935 121),Z947⟩⟩,⟨⟨(R u71 Z370 71),Z1220,Z2267,Z3382⟩,⟨Z631,(R Z1497 u94 94),Z2488,Z3752⟩,⟨Z811,(R Z1655 u94 94),(R u37 Z2716 37),Z4035⟩,⟨Z1004,Z2029,(R u60 (R u57 Z3001 57) 60),Z1004⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u30 Z1094 30),(R (R (R Z2140 u10 10) u58 58) u170 170),(R u57 Z3116 57)⟩,⟨(R u74 Z481 74),(R u121 Z1277 121),(R u62 Z2348 62),Z3495⟩,⟨(R u7 Z714 7),Z1559,(R (R Z2562 u58 58) u178 178),Z3948⟩,⟨Z884,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2806,Z4072⟩⟩,⟨⟨Z185,(R u7 Z1137 7),Z2222,(R (R Z3233 u64 64) u191 191)⟩,⟨Z512,(R (R Z1365 u28 28) u155 155),Z2388,Z3604⟩,⟨Z758,Z1582,(R Z2619 u179 179),Z3973⟩,⟨Z918,Z1852,(R u57 Z2923 57),Z4142⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1177,(R u60 Z2239 60),Z3318⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z1434,(R (R Z2456 u64 64) u176 176),Z3663⟩,⟨Z788,(R u30 Z1608 30),(R u60 Z2662 60),Z4017⟩,⟨Z958,(R u101 Z1932 101),(R u121 Z2939 121),Z958⟩⟩,⟨⟨(R u1 Z401 1),(R Z1233 u120 120),(R u37 Z2291 37),Z3388⟩,⟨(R Z651 u69 69),(R u30 Z1506 30),(R u57 Z2499 57),Z3810⟩,⟨(R u1 Z828 1),Z1712,(R u101 Z2734 101),Z4043⟩,⟨Z1022,Z2055,(R u57 Z3011 57),Z1022⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1051,(R u57 Z2076 57),(R u121 Z3036 121)⟩,⟨(R u65 Z424 65),(R u57 Z1248 57),(R u101 Z2311 101),Z3430⟩,⟨(R u74 Z679 74),(R u30 Z1512 30),(R u121 Z2519 121),Z3824⟩,⟨Z864,Z1732,(R u62 Z2758 62),Z4050⟩⟩,⟨⟨Z156,Z1108,Z2185,(R u121 Z3144 121)⟩,⟨(R u74 Z486 74),(R u74 Z1328 74),Z2368,Z3505⟩,⟨(R u7 Z725 7),Z1565,Z2588,(R (R Z3956 u56 56) u120 120)⟩,⟨Z895,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R Z2831 u39 39) u56 56),Z4106⟩⟩,⟨⟨Z285,(R u7 Z1149 7),Z2228,Z3258⟩,⟨Z523,Z1391,(R Z2404 u39 39),Z3632⟩,⟨Z769,Z1588,Z2644,Z3983⟩,⟨Z926,(R u101 Z1891 101),(R u57 Z2928 57),Z4152⟩⟩,⟨⟨(R u7 Z340 7),Z1199,Z2251,Z3324⟩,⟨(R u74 Z576 74),Z1447,Z2469,Z3689⟩,⟨Z796,Z1637,Z2683,Z4026⟩,⟨(R Z969 u67 67),(R u101 Z1938 101),(R u121 Z2944 121),(R Z969 u67 67)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1060,(R u121 Z2093 121),(R u121 Z3040 121)⟩,⟨(R u74 Z472 74),(R u57 Z1254 57),(R u62 Z2332 62),Z3449⟩,⟨Z687,(R u62 (R u30 Z1518 30) 62),(R u121 Z2532 121),Z3868⟩,⟨Z873,Z1750,(R Z2776 u56 56),Z4058⟩⟩,⟨⟨Z160,(R Z1123 u94 94),(R Z2194 u171 171),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z493,Z1352,(R Z2378 u126 126),Z3545⟩,⟨(R u71 Z739 71),Z1571,Z2594,Z3962⟩,⟨Z902,Z1825,(R (R Z2855 u103 103) u120 120),Z4113⟩⟩,⟨⟨(R Z295 u69 69),(R u71 Z1165 71),Z2232,Z3262⟩,⟨Z535,Z1422,Z2414,Z3641⟩,⟨Z775,Z1592,(R u60 Z2649 60),Z3999⟩,⟨(R Z943 u3 3),Z1905,(R u121 Z2932 121),Z4161⟩⟩,⟨⟨(R u7 Z344 7),Z1210,Z2258,Z3352⟩,⟨(R Z621 u5 5),(R Z1494 u94 94),Z2485,Z3703⟩,⟨Z802,Z1650,(R u37 Z2706 37),(R (R Z4030 u56 56) u120 120)⟩,⟨(R (R Z994 u28 28) u148 148),Z2011,(R u121 Z2982 121),(R (R Z994 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u30 Z1087 30),Z2117,(R u62 (R u57 Z3110 57) 62)⟩,⟨(R u74 Z478 74),(R u121 Z1271 121),(R u62 Z2343 62),Z3488⟩,⟨Z705,Z1553,Z2551,Z3943⟩,⟨Z878,Z1765,(R (R Z2801 u120 120) u126 126),Z4067⟩⟩,⟨⟨(R Z164 u3 3),(R Z1128 u94 94),Z2219,Z3227⟩,⟨Z500,(R (R Z1362 u28 28) u155 155),Z2383,Z3601⟩,⟨(R u71 Z748 71),Z1578,(R Z2615 u179 179),Z3968⟩,⟨Z908,(R Z1843 u164 164),(R u57 Z2920 57),Z4139⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z1172 71),Z2236,(R (R (R Z3312 u120 120) u124 124) u126 126)⟩,⟨Z546,Z1428,(R Z2434 u103 103),Z3647⟩,⟨Z779,Z1604,(R u60 Z2656 60),Z4009⟩,⟨Z948,(R u37 Z1910 37),(R u121 Z2936 121),Z948⟩⟩,⟨⟨Z386,Z1222,(R Z2270 u124 124),Z3384⟩,⟨Z635,(R Z1498 u94 94),(R u57 Z2490 57),Z3754⟩,⟨(R u1 Z814 1),(R Z1656 u94 94),(R u37 Z2719 37),Z4038⟩,⟨Z1017,(R (R Z2034 u39 39) u56 56),(R u60 (R u57 Z3002 57) 60),Z1017⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z1099 u150 150),(R (R (R Z2141 u10 10) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨(R u74 Z482 74),(R u121 Z1279 121),Z2351,Z3498⟩,⟨(R u7 Z716 7),Z1560,(R (R Z2563 u58 58) u178 178),Z3951⟩,⟨Z885,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2817,Z4073⟩⟩,⟨⟨Z186,(R u7 Z1139 7),Z2223,(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z514 u3 3),(R (R Z1366 u28 28) u155 155),Z2389,Z3606⟩,⟨Z759,Z1583,Z2627,Z3975⟩,⟨Z919,Z1863,(R u57 Z2924 57),(R (R Z4143 u56 56) u120 120)⟩⟩,⟨⟨Z334,Z1182,Z2241,Z3319⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z1437,(R (R Z2458 u64 64) u176 176),Z3665⟩,⟨Z790,(R u30 Z1609 30),Z2663,Z4018⟩,⟨Z961,(R u101 Z1933 101),(R u121 Z2940 121),Z961⟩⟩,⟨⟨(R u1 Z402 1),Z1235,(R Z2299 u173 173),Z3390⟩,⟨Z652,(R u62 (R u30 Z1507 30) 62),(R u57 Z2503 57),Z3816⟩,⟨(R Z833 u145 145),Z1723,(R u101 Z2736 101),Z4044⟩,⟨Z1034,Z2064,(R u57 Z3012 57),Z1034⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1054,(R u57 Z2080 57),(R u121 Z3037 121)⟩,⟨(R u74 Z467 74),(R u57 Z1250 57),(R u101 Z2317 101),Z3443⟩,⟨Z680,(R u62 (R u30 Z1513 30) 62),(R u121 Z2523 121),Z3825⟩,⟨Z865,(R Z1734 u33 33),Z2760,Z4053⟩⟩,⟨⟨Z157,Z1109,Z2188,(R u121 Z3149 121)⟩,⟨(R u74 Z488 74),(R u74 Z1334 74),Z2370,Z3506⟩,⟨(R Z728 u143 143),Z1566,Z2589,Z3959⟩,⟨Z897,Z1818,Z2843,Z4107⟩⟩,⟨⟨Z287,(R u71 Z1158 71),(R u60 Z2229 60),Z3259⟩,⟨Z525,Z1392,(R Z2408 u39 39),Z3633⟩,⟨Z771,Z1589,Z2645,Z3984⟩,⟨Z932,(R u101 Z1892 101),(R (R (R u57 Z2929 57) u58 58) u185 185),(R (R Z4154 u56 56) u120 120)⟩⟩,⟨⟨(R u7 Z341 7),(R Z1205 u56 56),Z2253,Z3327⟩,⟨(R u74 Z586 74),(R u30 Z1452 30),Z2482,Z3690⟩,⟨Z798,Z1639,(R (R Z2699 u120 120) u124 124),Z4027⟩,⟨Z970,(R u101 Z1939 101),(R u121 Z2945 121),Z970⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1067,(R u121 Z2096 121),(R u121 Z3041 121)⟩,⟨(R u74 Z473 74),(R u121 Z1265 121),(R u62 Z2335 62),Z3469⟩,⟨(R u74 Z691 74),(R u62 (R u30 Z1519 30) 62),Z2541,Z3939⟩,⟨Z875,Z1752,Z2786,Z4060⟩⟩,⟨⟨Z161,(R Z1124 u94 94),(R Z2195 u171 171),Z3211⟩,⟨Z496,Z1353,(R Z2380 u126 126),Z3546⟩,⟨(R u71 Z742 71),Z1572,Z2600,Z3963⟩,⟨Z904,Z1831,(R (R Z2856 u103 103) u120 120),Z4132⟩⟩,⟨⟨(R u7 Z304 7),(R u71 Z1167 71),(R u60 Z2233 60),Z3263⟩,⟨Z538,Z1423,Z2418,Z3642⟩,⟨Z776,Z1594,Z2650,Z4000⟩,⟨Z944,(R u37 Z1906 37),(R u121 Z2933 121),(R (R Z4164 u56 56) u120 120)⟩⟩,⟨⟨(R u71 Z368 71),Z1213,Z2260,Z3359⟩,⟨(R Z625 u5 5),(R Z1495 u94 94),Z2486,Z3706⟩,⟨Z803,(R Z1653 u94 94),(R u37 Z2712 37),Z4033⟩,⟨(R (R Z995 u28 28) u148 148),Z2022,Z2999,(R (R Z995 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R u30 Z1090 30),Z2122,(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u74 Z479 74),(R u121 Z1274 121),(R u62 Z2345 62),Z3491⟩,⟨(R u7 Z710 7),Z1557,Z2554,Z3944⟩,⟨Z879,Z1773,(R (R Z2803 u120 120) u126 126),Z4070⟩⟩,⟨⟨Z179,Z1129,Z2220,Z3231⟩,⟨Z503,(R (R Z1363 u28 28) u155 155),Z2385,Z3602⟩,⟨(R u71 Z749 71),Z1580,(R Z2616 u179 179),Z3971⟩,⟨Z910,(R Z1844 u164 164),(R u57 Z2921 57),Z4140⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z1174 71),(R u60 Z2237 60),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨Z551,Z1431,Z2435,Z3651⟩,⟨Z782,Z1605,Z2657,Z4010⟩,⟨Z952,(R u37 Z1911 37),(R u121 Z2937 121),Z952⟩⟩,⟨⟨Z387,Z1225,(R Z2275 u124 124),Z3385⟩,⟨Z641,(R u30 Z1501 30),(R u57 Z2493 57),Z3756⟩,⟨(R u1 Z819 1),Z1657,(R Z2722 u181 181),Z4041⟩,⟨Z1018,Z2048,(R u60 (R u57 Z3003 57) 60),Z1018⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z1103,(R (R (R Z2143 u10 10) u58 58) u170 170),(R u57 Z3118 57)⟩,⟨(R u74 Z483 74),(R u121 Z1280 121),Z2356,Z3500⟩,⟨(R u7 Z720 7),Z1562,(R (R Z2565 u58 58) u178 178),Z3952⟩,⟨Z889,Z1799,Z2821,Z4074⟩⟩,⟨⟨(R Z188 u67 67),(R u7 Z1143 7),Z2224,(R (R Z3235 u64 64) u191 191)⟩,⟨(R Z515 u3 3),Z1388,Z2392,Z3608⟩,⟨Z762,Z1584,Z2641,(R (R Z3976 u56 56) u120 120)⟩,⟨Z921,Z1866,(R u57 Z2925 57),Z4146⟩⟩,⟨⟨(R u7 Z336 7),Z1183,(R u60 Z2242 60),Z3321⟩,⟨(R (R Z571 u28 28) u140 140),(R Z1444 u124 124),(R (R Z2460 u64 64) u176 176),Z3666⟩,⟨Z791,Z1614,(R u60 Z2667 60),Z4019⟩,⟨(R Z964 u67 67),(R u101 Z1934 101),(R u121 Z2941 121),(R Z964 u67 67)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R u57 Z1239 57),(R u101 Z2304 101),Z3424⟩,⟨(R u30 Z655 30),(R u62 (R u30 Z1509 30) 62),(R u57 Z2506 57),Z3820⟩,⟨(R u65 Z840 65),Z1726,(R u101 Z2742 101),Z4045⟩,⟨Z1041,(R u57 Z2067 57),(R u57 Z3013 57),Z1041⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
