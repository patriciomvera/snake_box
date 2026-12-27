import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2475748 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3342663) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 2617548835) (lf 125358553464916) (lf 2617548835) (lf 2617548835)) (lf 140200551833775) (lf 108203214755541699262988326)) (node (node (lf 9887797121270329483268) (lf 3383707) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 26940786663433) (lf 119311039013063) (lf 16980484301)) (node (node (lf 46732801155093) (lf 123155772080156) (lf 46732801155093) (lf 46732801155093)) (lf 12819226795) (lf 14698569875) (lf 974903)) (node (node (lf 102815008792731) (lf 12482773050) (lf 102815008792731) (lf 102815008792731)) (lf 12416630936) (lf 53332690001951) (lf 3383707))) (node (node (node (lf 2483200005) (lf 3424597) (lf 2483200005) (lf 2483200005)) (node (lf 55528894275619) (lf 138553901154406) (lf 55528894275619) (lf 55528894275619)) (lf 1630403) (lf 7047274569)) (node (node (lf 1433745) (lf 13422362631) (lf 1433745) (lf 1433745)) (lf 8560118009301034107016) (lf 1925327) (lf 140203773485287)) (node (node (lf 17044108140563) (lf 123156577386536) (lf 17044108140563) (lf 17044108140563)) (lf 11879702697) (lf 1098997070630109332) (lf 8255266875)) (node (node (lf 88521223397525) (lf 14227767360) (lf 88521223397525) (lf 88521223397525)) (lf 855787295844221098) (lf 123710025179297) (lf 3211543))) (node (node (node (lf 581639) (lf 3391845) (lf 581639) (lf 581639)) (lf 125905692565667) (lf 125908377215173) (lf 15638012073)) (node (node (lf 10805715085) (lf 17046683655) (lf 10805715085) (lf 10805715085)) (lf 59926403964965) (lf 647239) (lf 130857723101360)) (node (node (lf 100615985488019) (lf 125355869110316) (lf 100615985488019) (lf 100615985488019)) (lf 12282388643) (lf 123709622509781) (lf 69826438225983)) (node (node (lf 4228112407) (lf 15033983072) (lf 4228112407) (lf 4228112407)) (lf 35738221977629) (lf 15369789603) (lf 3457321))) (node (node (node (lf 84122371432581) (lf 3359091) (lf 84122371432581) (lf 84122371432581)) (lf 56628540203047) (lf 98531217821735768159698950) (lf 68726792478765)) (node (node (lf 12013707411) (lf 125354526933016) (lf 12013707411) (lf 12013707411)) (lf 8707709974640019669132) (lf 15101206729) (lf 2007219)) (node (node (lf 119307280507029) (lf 15435874356) (lf 119307280507029) (lf 119307280507029)) (lf 11437512784544503578646) (lf 6241869851) (lf 3162371)) (node (node (lf 18143888220177) (lf 138551887888456) (lf 18143888220177) (lf 18143888220177)) (lf 138551150084252) (lf 130307497681093) (lf 3506487)))) (node (node (node (node (lf 1597573) (lf 3490121) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 123159664394326) (lf 12013838499) (lf 12013838499)) (lf 4362592317) (lf 135805726941383)) (node (node (lf 112710479126669) (lf 10470088732) (lf 112710479126669) (lf 112710479126669)) (lf 10920940892388331929608) (lf 8560262142083443769540) (lf 139104127590573)) (node (node (lf 83418980732527781374738436) (lf 139648446742556) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040583343) (lf 46734814781461) (lf 7986798647)) (node (node (lf 120409073885339) (lf 116560715481146) (lf 120409073885339) (lf 120409073885339)) (lf 94902964506261946789871642) (lf 123710025195679) (lf 3326217))) (node (node (node (lf 11074084997) (lf 3359063) (lf 11074084997) (lf 11074084997)) (lf 29139809902597) (lf 46734412161093) (lf 7047258153)) (node (node (lf 1695903) (lf 1695879) (lf 1695903) (lf 1695903)) (lf 10994736874783114616866) (lf 1053962173398220994) (lf 16040960233)) (node (node (lf 47830836387863) (lf 139649252048936) (lf 47830836387863) (lf 47830836387863)) (lf 11879653521) (lf 1761367) (lf 8389615709)) (node (node (lf 103914654638229) (lf 15435874368) (lf 103914654638229) (lf 103914654638229)) (lf 855786745484361882) (lf 123709958062240) (lf 3424537))) (node (node (node (lf 1630343) (lf 3359079) (lf 1630343) (lf 1630343)) (lf 125905692565637) (lf 117111747289221) (lf 8255283307)) (node (node (lf 11879456905) (lf 94568200896536) (lf 11879456905) (lf 11879456905)) (lf 90673421238059478307651596) (lf 1695943) (lf 974931)) (node (node (lf 7895918115861830975622) (lf 12214255668) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 837769598262853778) (lf 123709622509721) (lf 140204243271870)) (node (node (lf 10805829783) (lf 15436636262) (lf 10805829783) (lf 10805829783)) (lf 68723839311901) (lf 1876069) (lf 3457325))) (node (node (node (lf 110512261111941) (lf 3375481) (lf 110512261111941) (lf 110512261111941)) (lf 100616656707747) (lf 8486466157489704943750) (lf 68726792233005)) (node (node (lf 7748434236364146507923) (lf 92369446043676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228259887) (lf 8265082710607389065360) (lf 1859795)) (node (node (lf 119307280490633) (lf 12214337590) (lf 119307280490633) (lf 119307280490633)) (lf 105015642841255) (lf 53332555817045) (lf 3227907)) (node (node (lf 53328528744465) (lf 14362001487) (lf 53328528744465) (lf 53328528744465)) (lf 35738356211759) (lf 9003074085041039229124) (lf 3211583)))) (node (node (node (node (lf 1597587) (lf 3260747) (lf 1597587) (lf 1597587)) (node (lf 15235080355) (lf 139652339056726) (lf 15235080355) (lf 15235080355)) (lf 4362575905) (lf 8781695141208057757862)) (node (node (lf 112711552966797) (lf 425991) (lf 112711552966797) (lf 112711552966797)) (lf 128104984289447) (lf 8560262142083443769480) (lf 1957999)) (node (node (lf 86321931657349) (lf 102265856147496) (lf 86321931657349) (lf 86321931657349)) (lf 35737416605737) (lf 1531270608053633044) (lf 17114783927)) (node (node (lf 837756402579759250) (lf 126456320278586) (lf 837756402579759250) (lf 837756402579759250)) (lf 94905178115550791936065562) (lf 140202699612375) (lf 3211535))) (node (node (node (lf 13221601413) (lf 3539287) (lf 13221601413) (lf 13221601413)) (lf 55528894341157) (lf 55530236715013) (lf 128108608659657)) (node (node (lf 1140957193) (lf 14362402902) (lf 1140957193) (lf 1140957193)) (lf 102815948431523) (lf 7315628109) (lf 16040927409)) (node (node (lf 84022336846697872777953286) (lf 11543248940) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3959857203) (lf 12618104422856248573974) (lf 139104664527037)) (node (node (lf 846764701413228692) (lf 13423370312) (lf 846764701413228692) (lf 846764701413228692)) (lf 35738222026781) (lf 1859683) (lf 3277083))) (node (node (node (lf 40134925950981) (lf 3178861) (lf 40134925950981) (lf 40134925950981)) (lf 1026915284114751620) (lf 7822338331541218279556) (lf 7181459499)) (node (node (lf 14027202705) (lf 10201071640) (lf 14027202705) (lf 14027202705)) (lf 130303739125925) (lf 53331750395977) (lf 1007667)) (node (node (lf 13745439023113) (lf 1597492) (lf 13745439023113) (lf 13745439023113)) (lf 1387137825643986964) (lf 119311307448473) (lf 1040509)) (node (node (lf 12819095707) (lf 17047249022) (lf 12819095707) (lf 12819095707)) (lf 68723570745373) (lf 59930430971973) (lf 3391797))) (node (node (node (lf 110512261243017) (lf 3473785) (lf 110512261243017) (lf 110512261243017)) (lf 127005875314855) (lf 57729259970569) (lf 16980484331)) (node (node (lf 46730922074131) (lf 102265050841116) (lf 46730922074131) (lf 46730922074131)) (lf 4228243495) (lf 5704933395) (lf 16980549861)) (node (node (lf 7969822186296669536392) (lf 13893025846) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 7010591510958326464662) (lf 68725987057749) (lf 3293443)) (node (node (lf 123705863954589) (lf 15435874383) (lf 123705863954589) (lf 123705863954589)) (lf 69823216705591) (lf 9003074083391570215076) (lf 3408193)))) (node (node (node (node (lf 872488965) (lf 3244369) (lf 872488965) (lf 872488965)) (node (lf 29139809902627) (lf 139653010145376) (lf 29139809902627) (lf 29139809902627)) (lf 581699) (lf 1908841)) (node (node (lf 385055) (lf 12483354682) (lf 385055) (lf 385055)) (lf 8560118009301034123428) (lf 1679555) (lf 16040943791)) (node (node (lf 702645114753925252) (lf 11274936360) (lf 702645114753925252) (lf 702645114753925252)) (lf 11215841098488869093392) (lf 134704738771141) (lf 974953)) (node (node (lf 1286173) (lf 1597504) (lf 1286173) (lf 1286173)) (lf 103916399648923) (lf 9371954918371161129118) (lf 3326223))) (node (node (node (lf 7231862348606289805445) (lf 3277151) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88255274378863047984037892) (lf 97926681079912863791333380) (lf 128108608430249)) (node (node (lf 3288604689) (lf 15301927012) (lf 3288604689) (lf 3288604689)) (lf 1053944579064430763) (lf 13758931085) (lf 15906513073)) (node (node (lf 118207768879251) (lf 13892943916) (lf 118207768879251) (lf 118207768879251)) (lf 3691405347) (lf 9076798002144061571222) (lf 16980476092)) (node (node (lf 2214846487) (lf 14228676692) (lf 2214846487) (lf 2214846487)) (lf 68723570860085) (lf 7181492323) (lf 3178789))) (node (node (node (lf 40134926082057) (lf 3285391) (lf 40134926082057) (lf 40134926082057)) (lf 30239724216359) (lf 1630279) (lf 1071986469458690218)) (node (node (lf 1812111379) (lf 10201194520) (lf 1812111379) (lf 1812111379)) (lf 6936768500368374268044) (lf 14027432137) (lf 13651140118577370775602)) (node (node (lf 1261025489527685128) (lf 14227767348) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 30239992635415) (lf 1008925627905540248) (lf 8523620417)) (node (node (lf 14966841503) (lf 117661166649416) (lf 14966841503) (lf 14966841503)) (lf 139100905906333) (lf 13134568226422340206628) (lf 3522869))) (node (node (node (lf 24740957921293) (lf 3219847) (lf 24740957921293) (lf 24740957921293)) (lf 8486285992611741450374) (lf 12101532530700077023240) (lf 139104127639725)) (node (node (lf 29139004497941) (lf 109961632350236) (lf 29139004497941) (lf 29139004497941)) (lf 11879702695) (lf 14698586323) (lf 2023543)) (node (node (lf 32437673631771) (lf 125356540198966) (lf 32437673631771) (lf 32437673631771)) (lf 9076653869361651826838) (lf 68725718556701) (lf 3449251)) (node (node (lf 123705863938193) (lf 17046683727) (lf 123705863938193) (lf 123705863938193)) (lf 105015911309471) (lf 57731273252903) (lf 3178821))))) (node (node (node (node (node (lf 1106053) (lf 3375433) (lf 1106053) (lf 1106053)) (node (lf 87650737709102135901454371) (lf 126458065109076) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 140200551833759) (lf 108203214782563847118569510)) (node (node (lf 86321394720901) (lf 10200743943) (lf 86321394720901) (lf 86321394720901)) (lf 57727112241161) (lf 128107668906183) (lf 16980484269)) (node (node (lf 46731190509573) (lf 125354795368476) (lf 46731190509573) (lf 46731190509573)) (lf 16040452267) (lf 8043744303020015894674) (lf 8523800663)) (node (node (lf 120407194837147) (lf 13087752250) (lf 120407194837147) (lf 120407194837147)) (lf 12416516248) (lf 105785658228184424664121374) (lf 3178761))) (node (node (node (lf 4630683653) (lf 3473749) (lf 4630683653) (lf 4630683653)) (node (lf 29140078370853) (lf 139653412798566) (lf 29140078370853) (lf 29140078370853)) (lf 1728707) (lf 7047274537)) (node (node (lf 1302663) (lf 13422878792) (lf 1302663) (lf 1302663)) (lf 32438747504683) (lf 1794243) (lf 140203773485231)) (node (node (lf 30238247673875) (lf 125355600674856) (lf 30238247673875) (lf 30238247673875)) (lf 97318390276241) (lf 9002984002601856041108) (lf 8255135803)) (node (node (lf 88521223397517) (lf 14362001472) (lf 88521223397517) (lf 88521223397517)) (lf 855787295844221082) (lf 123709622460577) (lf 3277079))) (node (node (node (lf 1122439) (lf 3457381) (lf 1122439) (lf 1122439)) (lf 95119098552453) (lf 117111478853765) (lf 1049465172316979368)) (node (node (lf 11879456909) (lf 17046757502) (lf 11879456909) (lf 11879456909)) (lf 26941055082509) (lf 778319) (lf 130857454665904)) (node (node (lf 118209782145171) (lf 126455380754476) (lf 118209782145171) (lf 118209782145171)) (lf 12282388627) (lf 119311441764553) (lf 140204310388927)) (node (node (lf 6375596055) (lf 15301640259) (lf 6375596055) (lf 6375596055)) (lf 68723839311925) (lf 15772475619) (lf 3522857))) (node (node (node (lf 92918464454789) (lf 3391859) (lf 92918464454789) (lf 92918464454789)) (lf 88858040197222780681601030) (lf 127008023060679) (lf 68726792429645)) (node (node (lf 14161191059) (lf 126454038577176) (lf 14161191059) (lf 14161191059)) (lf 8707709976289488437388) (lf 123709085524113) (lf 2023651)) (node (node (lf 119307280507017) (lf 16912449588) (lf 119307280507017) (lf 119307280507017)) (lf 11437512780695877238806) (lf 14967070931) (lf 3187075)) (node (node (lf 35736342732825) (lf 139651399532616) (lf 35736342732825) (lf 35736342732825)) (lf 1564735) (lf 125909316706469) (lf 3522871)))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 125358687682646) (lf 15235063971) (lf 15235063971)) (lf 35738356162593) (lf 131407143297191)) (node (node (lf 112711552868493) (lf 11275395112) (lf 112711552868493) (lf 112711552868493)) (lf 10920940892388331913224) (lf 7969930299079227113608) (lf 130307497500845)) (node (node (lf 86321931657363) (lf 94569274638376) (lf 86321931657363) (lf 86321931657363)) (lf 1450033) (lf 51132995510293) (lf 7986667575)) (node (node (lf 120407194820755) (lf 117660227125306) (lf 120407194820755) (lf 120407194820755)) (lf 94905178124558541550665770) (lf 140202833862871) (lf 3178765))) (node (node (node (lf 13221568645) (lf 3408215) (lf 13221568645) (lf 13221568645)) (lf 55528894308389) (lf 55530505183301) (lf 57731139051561)) (node (node (lf 1695919) (lf 14227767303) (lf 1695919) (lf 1695919)) (lf 96218878664867) (lf 7315529805) (lf 16040960209)) (node (node (lf 47832447000599) (lf 11543150636) (lf 47832447000599) (lf 47832447000599)) (lf 797232803100295312) (lf 12618104422856248672326) (lf 8389500989)) (node (node (lf 103914386137229) (lf 16912449600) (lf 103914386137229) (lf 103914386137229)) (lf 1548349) (lf 123709957996704) (lf 3490073))) (node (node (node (lf 1122313) (lf 3408231) (lf 1122313) (lf 1122313)) (lf 774711505958748292) (lf 125907840311429) (lf 7315742763)) (node (node (lf 14026940553) (lf 10200973336) (lf 14026940553) (lf 14026940553)) (lf 90673421238059478307602444) (lf 1827023) (lf 974899)) (node (node (lf 7896026205551422750854) (lf 12482723892) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 33538661720085) (lf 119311441666201) (lf 140204243140798)) (node (node (lf 12819112095) (lf 16912449603) (lf 12819112095) (lf 12819112095)) (lf 33538661785629) (lf 57731139264581) (lf 3244337))) (node (node (node (lf 92919001391241) (lf 3408249) (lf 92919001391241) (lf 92919001391241)) (lf 127004935774371) (lf 1646665) (lf 13429720636300764741676)) (node (node (lf 1220629) (lf 94568469331996) (lf 1220629) (lf 1220629)) (lf 7449485359) (lf 1728595) (lf 1859763)) (node (node (lf 6789122479188201341064) (lf 13087719478) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015642841239) (lf 68725718605909) (lf 3252619)) (node (node (lf 53330676293657) (lf 15033172047) (lf 53330676293657) (lf 53330676293657)) (lf 35738356211743) (lf 9003074085041039229092) (lf 3277119)))) (node (node (node (node (lf 1597603) (lf 3293515) (lf 1597603) (lf 1597603)) (node (lf 8338730055520019054755) (lf 125359358771296) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4362477601) (lf 9076843046387410583718)) (node (node (lf 918828891648401540) (lf 1105972) (lf 918828891648401540) (lf 918828891648401540)) (lf 101716168335497) (lf 8560262142083443753096) (lf 13503584176538449985582)) (node (node (lf 117108525703317) (lf 11274813480) (lf 117108525703317) (lf 117108525703317)) (lf 26941055115281) (lf 1531274456545656852) (lf 16577781975)) (node (node (lf 981871590655615122) (lf 138550948364346) (lf 981871590655615122) (lf 981871590655615122)) (lf 105016045559987) (lf 140202699612319) (lf 3244303))) (node (node (node (lf 11074183301) (lf 3277149) (lf 11074183301) (lf 11074183301)) (lf 55528357404677) (lf 55531042086981) (lf 128108608659625)) (node (node (lf 2214731785) (lf 15033171975) (lf 2214731785) (lf 2214731785)) (lf 129205167038635) (lf 14027432133) (lf 16040730801)) (node (node (lf 84023517438318590189256710) (lf 11543273516) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3557187619) (lf 122610110881991) (lf 16980541676)) (node (node (lf 846764701413228684) (lf 647235) (lf 846764701413228684) (lf 846764701413228684)) (lf 68723839311931) (lf 6913040483) (lf 3522845))) (node (node (node (lf 22541666230281) (lf 3244397) (lf 22541666230281) (lf 22541666230281)) (lf 1026915284316102788) (lf 8412634141899923931268) (lf 16040960235)) (node (node (lf 7674638256168252833928) (lf 10201096216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103915728511141) (lf 53331750363153) (lf 811091)) (node (node (lf 18143619768329) (lf 13422362676) (lf 18143619768329) (lf 18143619768329)) (lf 11363464594523139899412) (lf 123709622395033) (lf 8523849793)) (node (node (lf 14966579355) (lf 13422420040) (lf 14966579355) (lf 14966579355)) (lf 103916399599773) (lf 57731139018789) (lf 3424565))) (node (node (node (lf 6198790635083801870468) (lf 3506553) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 100617059360931) (lf 12101532530700077023300) (lf 15906726061)) (node (node (lf 29139004465171) (lf 10469507100) (lf 29139004465171) (lf 29139004465171)) (lf 7449468967) (lf 6107619411) (lf 16980549845)) (node (node (lf 7969822190145161576584) (lf 116560447045686) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 9076653869361651925158) (lf 53332555767837) (lf 3326211)) (node (node (lf 123705863954585) (lf 15436734566) (lf 123705863954585) (lf 123705863954585)) (lf 96114251527134608856825886) (lf 9003074085041038983332) (lf 3440961)))) (node (node (node (node (lf 1409359877) (lf 3342673) (lf 1409359877) (lf 1409359877)) (node (lf 55528088969251) (lf 126459138850916) (lf 55528088969251) (lf 55528088969251)) (lf 680003) (lf 7047274597)) (node (node (lf 9961593105864873607174) (lf 524295) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8560081976655523119240) (lf 1794253) (lf 17114718439)) (node (node (lf 954846693886673028) (lf 13892911144) (lf 954846693886673028) (lf 954846693886673028)) (lf 11215908654132681342992) (lf 119311307415701) (lf 25233899624)) (node (node (lf 85835946946058649289785356) (lf 13422362688) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 105015911276699) (lf 1843297) (lf 3490067))) (node (node (node (lf 73735) (lf 3318163) (lf 73735) (lf 73735)) (lf 88255274414894044026257412) (lf 97926681115943859833552900) (lf 15638241481)) (node (node (lf 5436088337) (lf 15436144742) (lf 5436088337) (lf 5436088337)) (lf 1053944579064422562) (lf 15906480269) (lf 15638077617)) (node (node (lf 100615985504407) (lf 116559775957036) (lf 100615985504407) (lf 100615985504407)) (lf 3691405331) (lf 9076770979996205891734) (lf 139104597409980)) (node (node (lf 4228128799) (lf 14362001475) (lf 4228128799) (lf 4228128799)) (lf 68723570860077) (lf 6913024035) (lf 3211559))) (node (node (node (lf 79790579942186610048679940) (lf 3309935) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 56628003282983) (lf 56630687899719) (lf 1941613)) (node (node (lf 82814444134824463330082835) (lf 116558433779736) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8707709976289488486564) (lf 15101206733) (lf 2023669)) (node (node (lf 1261025489527668744) (lf 14362001460) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 34638307581975) (lf 1008925627771322520) (lf 1024097)) (node (node (lf 1318945) (lf 123158724870216) (lf 1318945) (lf 1318945)) (lf 103916332482716) (lf 13134550210374361710628) (lf 3359031))) (node (node (node (lf 24740957888517) (lf 3391869) (lf 24740957888517) (lf 24740957888517)) (lf 8486322024707295297670) (lf 12101532530700077006856) (lf 16980484325)) (node (node (lf 46731190542357) (lf 13892812828) (lf 46731190542357) (lf 46731190542357)) (lf 12819243183) (lf 14295916691) (lf 1040503)) (node (node (lf 32437539397651) (lf 126456051843126) (lf 32437539397651) (lf 32437539397651)) (lf 9076653868811560468630) (lf 105181121531399715726917660) (lf 3482023)) (node (node (lf 123705863905425) (lf 17047347326) (lf 123705863905425) (lf 123705863905425)) (lf 140200551866551) (lf 56631493189671) (lf 3342661))))) (node (node (node (node (node (lf 1204357) (lf 3408201) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 138552693194836) (lf 11208532131) (lf 11208532131)) (lf 860289795624386718) (lf 108203214782563297027211302)) (node (node (lf 95117487743109) (lf 10201653272) (lf 95117487743109) (lf 95117487743109)) (lf 10920940892388331929636) (lf 119311039013061) (lf 15906480301)) (node (node (lf 46732801187861) (lf 126454307012636) (lf 46732801187861) (lf 46732801187861)) (lf 12819226791) (lf 1744981) (lf 8523800631)) (node (node (lf 102814874558611) (lf 109963645616186) (lf 102814874558611) (lf 102814874558611)) (lf 1531963) (lf 123710025195735) (lf 3211529))) (node (node (node (lf 4630814725) (lf 3490133) (lf 4630814725) (lf 4630814725)) (node (lf 24741763391493) (lf 139654889193596) (lf 24741763391493) (lf 24741763391493)) (lf 1859779) (lf 57731273269289)) (node (node (lf 1433735) (lf 647175) (lf 1433735) (lf 1433735)) (lf 32438613270563) (lf 1925315) (lf 140203773452463)) (node (node (lf 47830433718291) (lf 126455112319016) (lf 47830433718291) (lf 47830433718291)) (lf 11879686313) (lf 1098995421161226388) (lf 2072701)) (node (node (lf 103914654638235) (lf 15033172032) (lf 103914654638235) (lf 103914654638235)) (lf 855787295844155546) (lf 123709958062288) (lf 3375385))) (node (node (node (lf 1237127) (lf 3506533) (lf 1237127) (lf 1237127)) (lf 125905692598437) (lf 125907571875973) (lf 1925227)) (node (node (lf 14026940557) (lf 85772107743256) (lf 14026940557) (lf 14026940557)) (lf 59926672416805) (lf 909391) (lf 129757943038128)) (node (node (lf 118209782210711) (lf 138550008840236) (lf 118209782210711) (lf 118209782210711)) (lf 12550824099) (lf 119311441764505) (lf 140203773386943)) (node (node (lf 6375858207) (lf 15302418532) (lf 6375858207) (lf 6375858207)) (lf 35738221912093) (lf 15504007331) (lf 3309867))) (node (node (node (lf 110510650499205) (lf 3539315) (lf 110510650499205) (lf 110510650499205)) (lf 88859811084653856798556166) (lf 7896134315035445444742) (lf 68726792429613)) (node (node (lf 10403111059) (lf 138548666662936) (lf 10403111059) (lf 10403111059)) (lf 1433647) (lf 14027399313) (lf 2023635)) (node (node (lf 101715631349909) (lf 17046683700) (lf 101715631349909) (lf 101715631349909)) (lf 11437512784544503480342) (lf 14967070875) (lf 3195139)) (node (node (lf 53328528777241) (lf 14227767375) (lf 53328528777241) (lf 53328528777241)) (lf 35738356244535) (lf 134706081079493) (lf 3359035)))) (node (node (node (node (lf 1335431) (lf 3195211) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 126458199326806) (lf 11476983971) (lf 11476983971)) (lf 4362592305) (lf 9076870068535266394310)) (node (node (lf 95118293049477) (lf 11543085063) (lf 95118293049477) (lf 95118293049477)) (lf 128104447402149) (lf 8560226109437932765320) (lf 139104127393965)) (node (node (lf 117108257235091) (lf 11274715176) (lf 117108257235091) (lf 117108257235091)) (lf 26941189365801) (lf 1531274456545771588) (lf 17114783975)) (node (node (lf 120409073901723) (lf 123157785346106) (lf 120409073901723) (lf 120409073901723)) (lf 94905178124558541550665754) (lf 123710025162911) (lf 3244301))) (node (node (node (lf 10000375941) (lf 3473751) (lf 10000375941) (lf 10000375941)) (lf 55528088969221) (lf 55531042054213) (lf 7047028777)) (node (node (lf 927837191354318982) (lf 14228185172) (lf 927837191354318982) (lf 927837191354318982)) (lf 102816082665643) (lf 6241755205) (lf 16040960177)) (node (node (lf 47832446984211) (lf 100067101294636) (lf 47832446984211) (lf 47832446984211)) (lf 1466419) (lf 12618104422856248672278) (lf 68726792364093)) (node (node (lf 6936696433977169445004) (lf 17046683712) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738222026805) (lf 1013431976446263456) (lf 3522841))) (node (node (node (lf 22541666164741) (lf 3457383) (lf 22541666164741) (lf 22541666164741)) (lf 1026915284316102818) (lf 125908377182341) (lf 7449960547)) (node (node (lf 11879587985) (lf 100065759117336) (lf 11879587985) (lf 11879587985)) (lf 103915728511147) (lf 1958095) (lf 1007715)) (node (node (lf 1253401) (lf 524340) (lf 1253401) (lf 1253401)) (lf 1387141674136125476) (lf 123709622493385) (lf 140203706269886)) (node (node (lf 14966595743) (lf 16913031292) (lf 14966595743) (lf 14966595743)) (lf 68723570810925) (lf 59930162520133) (lf 3309873))) (node (node (node (lf 110511187435657) (lf 3424633) (lf 110511187435657) (lf 110511187435657)) (lf 100617059377319) (lf 40136939708425) (lf 13429788191944845393964)) (node (node (lf 15944596496403) (lf 10469408796) (lf 15944596496403) (lf 15944596496403)) (lf 3154468903) (lf 5839167571) (lf 1728691)) (node (node (lf 7969714099905612644488) (lf 109963377180726) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 100617327796375) (lf 51133398294557) (lf 3260675)) (node (node (lf 87046201075363972919820304) (lf 15301640271) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 69823350956087) (lf 8707908163813707907236) (lf 3350935)))) (node (node (node (node (lf 873787397950718084) (lf 3342667) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1351717) (lf 126458870415456) (lf 1351717) (lf 1351717)) (lf 11806208975238779502624) (lf 9076870068535266164902)) (node (node (lf 918828892453707908) (lf 12214255623) (lf 918828892453707908) (lf 918828892453707908)) (lf 128105521160359) (lf 647245) (lf 16040943847)) (node (node (lf 117108257235077) (lf 13087604776) (lf 117108257235077) (lf 117108257235077)) (lf 35737416605713) (lf 119311307530437) (lf 16577781943)) (node (node (lf 981886983952629915) (lf 139650460008506) (lf 981886983952629915) (lf 981886983952629915)) (lf 105016045559979) (lf 140202699579551) (lf 3260687))) (node (node (node (lf 13221666949) (lf 3211615) (lf 13221666949) (lf 13221666949)) (lf 55528894275589) (lf 55531042021381) (lf 15638257865)) (node (node (lf 3288473609) (lf 15033491552) (lf 3288473609) (lf 3288473609)) (lf 837765199746654370) (lf 15906513101) (lf 15906709713)) (node (node (lf 87421443301523) (lf 13087637548) (lf 87421443301523) (lf 87421443301523)) (lf 3557187603) (lf 9076798002144061571270) (lf 139104597409980)) (node (node (lf 846763051944411276) (lf 1597519) (lf 846763051944411276) (lf 846763051944411276)) (lf 33539064504365) (lf 7181475939) (lf 3244321))) (node (node (node (lf 40133852274697) (lf 3309933) (lf 40133852274697) (lf 40133852274697)) (lf 1368103) (lf 8412670170696942895236) (lf 15906726059)) (node (node (lf 1204243) (lf 13087473688) (lf 1204243) (lf 1204243)) (lf 130304812884133) (lf 12396644407632502292496) (lf 811059)) (node (node (lf 1261025489527685140) (lf 647220) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1387141674136010772) (lf 1008925627905638600) (lf 1040481)) (node (node (lf 12819095703) (lf 13893173320) (lf 12819095703) (lf 12819095703)) (lf 139100906021037) (lf 59930162274341) (lf 3473717))) (node (node (node (lf 7379454313395251101828) (lf 3539321) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 127005875298467) (lf 12101424440460528091144) (lf 139104127639781)) (node (node (lf 46731190509587) (lf 10469531676) (lf 46731190509587) (lf 46731190509587)) (lf 7449600047) (lf 5839151123) (lf 16443547861)) (node (node (lf 7969822190145161560200) (lf 117659958689846) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9076653869361651925142) (lf 68725718556749) (lf 3350935)) (node (node (lf 88521223381137) (lf 16912449615) (lf 88521223381137) (lf 88521223381137)) (lf 96114251522628260181950494) (lf 1892455) (lf 3522881)))) (node (node (node (node (lf 2483101701) (lf 3375445) (lf 2483101701) (lf 2483101701)) (node (lf 29140078338083) (lf 138553766936676) (lf 29140078338083) (lf 29140078338083)) (lf 811075) (lf 57731273498697)) (node (node (lf 1187975) (lf 1105984) (lf 1187975) (lf 1187975)) (lf 8560118005452542083208) (lf 1925325) (lf 16040911023)) (node (node (lf 954848892909928580) (lf 116559507521576) (lf 954848892909928580) (lf 954848892909928580)) (lf 97318524526761) (lf 1098997070630109380) (lf 8389615675)) (node (node (lf 85837127663781805736280084) (lf 647232) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105015911211163) (lf 53332690051105) (lf 3178773))) (node (node (node (lf 188423) (lf 3514795) (lf 188423) (lf 188423)) (lf 95119098552483) (lf 117111747322053) (lf 15638241449)) (node (node (lf 5436219409) (lf 16912449543) (lf 5436219409) (lf 5436219409)) (lf 1417261) (lf 1062963875027648652) (lf 130857723298000)) (node (node (lf 118208171548823) (lf 117659287601196) (lf 118208171548823) (lf 118208171548823)) (lf 3959840803) (lf 9076798002144061472918) (lf 2089087)) (node (node (lf 6375612447) (lf 14362894422) (lf 6375612447) (lf 6375612447)) (lf 68723570860061) (lf 15504023779) (lf 3309863))) (node (node (node (lf 79791760533807327459983364) (lf 3342703) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 56628540153895) (lf 98530627489893313900199942) (lf 68726792478821)) (node (node (lf 10134659219) (lf 117657945423896) (lf 10134659219) (lf 10134659219)) (lf 8707655931444491223180) (lf 123709085556881) (lf 2007267)) (node (node (lf 88520954929301) (lf 15033172020) (lf 88520954929301) (lf 88520954929301)) (lf 11437260579116744491030) (lf 1794139) (lf 1024065)) (node (node (lf 18144022470681) (lf 125357748158536) (lf 18144022470681) (lf 18144022470681)) (lf 138551150198956) (lf 13134568224772871192612) (lf 3408183))) (node (node (node (lf 42334217805837) (lf 3416479) (lf 42334217805837) (lf 42334217805837)) (lf 1384489) (lf 114912455614661) (lf 15906676941)) (node (node (lf 29138736029701) (lf 116558702215196) (lf 29138736029701) (lf 29138736029701)) (lf 16040468655) (lf 14698602707) (lf 974951)) (node (node (lf 10404368998033204142098) (lf 138550679928886) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107875993) (lf 1826911) (lf 3514795)) (node (node (lf 725166411895472272) (lf 117661971955796) (lf 725166411895472272) (lf 725166411895472272)) (lf 140200551866543) (lf 108203214782563847118798918) (lf 3211591))))) (node (node (node (node (node (lf 1335429) (lf 3457353) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 139652204838996) (lf 11476967587) (lf 11476967587)) (lf 1144019320927797406) (lf 131407143526599)) (node (node (lf 95118293082253) (lf 10469212167) (lf 95118293082253) (lf 95118293082253)) (lf 10920940888539839889416) (lf 128107668906181) (lf 139104127590605)) (node (node (lf 46732801122309) (lf 138548935098396) (lf 46732801122309) (lf 46732801122309)) (lf 16040452263) (lf 51132995624981) (lf 7986798679)) (node (node (lf 120407060603027) (lf 13893058618) (lf 120407060603027) (lf 120407060603027)) (lf 67624059232299) (lf 140202833862875) (lf 3227913))) (node (node (node (lf 10000343173) (lf 3539285) (lf 10000343173) (lf 10000343173)) (lf 55528357437477) (lf 1613893) (lf 7047258185)) (node (node (lf 1433759) (lf 1105999) (lf 1433759) (lf 1433759)) (lf 58827831877675) (lf 1925339) (lf 9372022478413690945710)) (node (node (lf 30238650343447) (lf 138549740404776) (lf 30238650343447) (lf 30238650343447)) (lf 11879686289) (lf 1098997070629994644) (lf 8389615725)) (node (node (lf 103914386186389) (lf 15301640256) (lf 103914386186389) (lf 103914386186389)) (lf 846779546229620890) (lf 1013431976446263456) (lf 3408153))) (node (node (node (lf 1368199) (lf 3539301) (lf 1368199) (lf 1368199)) (lf 125905424130181) (lf 125908377247941) (lf 7449976939)) (node (node (lf 10805715081) (lf 92369177608216) (lf 10805715081) (lf 10805715081)) (lf 90673421238059478307651620) (lf 1712335) (lf 974947)) (node (node (lf 6715326495144419672198) (lf 139649520484396) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12550824083) (lf 123709622509769) (lf 140204243271902)) (node (node (lf 10805829787) (lf 15435874371) (lf 10805829787) (lf 10805829787)) (lf 68723839311917) (lf 15772442787) (lf 3440941))) (node (node (node (lf 92919001325701) (lf 3252619) (lf 92919001325701) (lf 92919001325701)) (lf 88859811120685952352403462) (lf 8486430125394151096454) (lf 59930162339885)) (node (node (lf 12013756563) (lf 139648178307096) (lf 12013756563) (lf 12013756563)) (lf 3288719399) (lf 15101206673) (lf 2023603)) (node (node (lf 101715094446217) (lf 102266795671606) (lf 101715094446217) (lf 101715094446217)) (lf 105015777091735) (lf 122060489244826) (lf 3219847)) (node (node (lf 35736342700049) (lf 14228774996) (lf 35736342700049) (lf 35736342700049)) (lf 35738356244527) (lf 134705543946405) (lf 3391803)))) (node (node (node (node (lf 1335443) (lf 3244363) (lf 1335443) (lf 1335443)) (node (lf 12013854883) (lf 138552827412566) (lf 12013854883) (lf 12013854883)) (lf 4362592289) (lf 9076870068535266394278)) (node (node (lf 112710479093893) (lf 11543830572) (lf 112710479093893) (lf 112710479093893)) (lf 101716705222823) (lf 8560262138234951729288) (lf 9298226494919463764140)) (node (node (lf 117108525670547) (lf 100066832859176) (lf 117108525670547) (lf 117108525670547)) (lf 35737416622125) (lf 1531274456545771540) (lf 17114783959)) (node (node (lf 120409073868947) (lf 125356808634426) (lf 120409073868947) (lf 120409073868947)) (lf 94905178124558541550600218) (lf 140202833862815) (lf 3162383))) (node (node (node (lf 11074117765) (lf 3490135) (lf 11074117765) (lf 11074117765)) (lf 29140078338053) (lf 46734143692805) (lf 15638257893)) (node (node (lf 1187857) (lf 14362001415) (lf 1187857) (lf 1187857)) (lf 129204361732267) (lf 7315497029) (lf 16040927441)) (node (node (lf 47832447049751) (lf 102266124582956) (lf 47832447049751) (lf 47832447049751)) (lf 3691421747) (lf 12618104419007622332438) (lf 14020088513050138345532)) (node (node (lf 720662262378037388) (lf 13422362691) (lf 720662262378037388) (lf 720662262378037388)) (lf 35738222026797) (lf 123709555343520) (lf 3244315))) (node (node (node (lf 40133852209157) (lf 3539303) (lf 40133852209157) (lf 40133852209157)) (lf 1026913085091496068) (lf 8412670172896167502018) (lf 7449960491)) (node (node (lf 14027071633) (lf 102264782405656) (lf 14027071633) (lf 14027071633)) (lf 103915460059301) (lf 1712209) (lf 1007699)) (node (node (lf 18143619768341) (lf 548916) (lf 18143619768341) (lf 18143619768341)) (lf 1387141674136125460) (lf 123709622493337) (lf 1148553160883421374)) (node (node (lf 10671579287) (lf 17046683715) (lf 10671579287) (lf 10671579287)) (lf 68723570810909) (lf 59930162520101) (lf 3375413))) (node (node (node (lf 110512261177481) (lf 3449251) (lf 110512261177481) (lf 110512261177481)) (lf 127005338443943) (lf 57729259986953) (lf 15906726117)) (node (node (lf 29138736029715) (lf 100066027552796) (lf 29138736029715) (lf 29138736029715)) (lf 4228243499) (lf 6107603027) (lf 1108019663920054450)) (node (node (lf 7969822190145161576596) (lf 12214460470) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015642742935) (lf 53332555767885) (lf 3285391)) (node (node (lf 88521357631641) (lf 15302516836) (lf 88521357631641) (lf 88521357631641)) (lf 34638576148527) (lf 9003056068993060733092) (lf 3375425)))) (node (node (node (node (lf 1089541) (lf 3178833) (lf 1089541) (lf 1089541)) (node (lf 24741763391523) (lf 138553498501216) (lf 24741763391523) (lf 24741763391523)) (lf 565315) (lf 9076870067985174806694)) (node (node (lf 253969) (lf 12214919222) (lf 253969) (lf 253969)) (lf 6789194545579406164104) (lf 12175328519692063703106) (lf 17114718443)) (node (node (lf 117108525670533) (lf 109962437656616) (lf 117108525670533) (lf 117108525670533)) (lf 35737416572945) (lf 117112149942421) (lf 16577650871)) (node (node (lf 981886983952621714) (lf 548928) (lf 981886983952621714) (lf 981886983952621714)) (lf 105016045559963) (lf 8265145767599913156766) (lf 3293455))) (node (node (node (lf 13221798021) (lf 3244383) (lf 13221798021) (lf 13221798021)) (lf 88253503491431971867082756) (lf 97926090784102505085681668) (lf 15638257833)) (node (node (lf 5435957257) (lf 15301640199) (lf 5435957257) (lf 5435957257)) (lf 1053937981860438178) (lf 15906480325) (lf 15906709681)) (node (node (lf 100615582834835) (lf 109962706092076) (lf 100615582834835) (lf 100615582834835)) (lf 3959873587) (lf 8191327264458147414166) (lf 16980541628)) (node (node (lf 846764701413179532) (lf 14227767363) (lf 846764701413179532) (lf 846764701413179532)) (lf 33539064504349) (lf 6778806307) (lf 3359011))) (node (node (node (lf 40134926016521) (lf 3211631) (lf 40134926016521) (lf 40134926016521)) (lf 30239321546787) (lf 8412670172895966150788) (lf 16040943787)) (node (node (lf 1543675923) (lf 109961363914776) (lf 1543675923) (lf 1543675923)) (lf 130303739076749) (lf 123709085556937) (lf 679987)) (node (node (lf 1261021641035644936) (lf 1695796) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1499191) (lf 977398781112287384) (lf 1040449)) (node (node (lf 14966579351) (lf 116561655005256) (lf 14966579351) (lf 14966579351)) (lf 139100906021021) (lf 13134568226422340206660) (lf 3506485))) (node (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (lf 127005875364007) (lf 12101532526851584983048) (lf 130307900350637)) (node (node (lf 46732801122323) (lf 13087506460) (lf 46732801122323) (lf 46732801122323)) (lf 11879702699) (lf 14430150867) (lf 138554908639444)) (node (node (lf 1269787) (lf 123157516910646) (lf 1269787) (lf 1269787)) (lf 9076626847213796245654) (lf 51132995575837) (lf 3416479)) (node (node (lf 123705863938201) (lf 16913129596) (lf 123705863938201) (lf 123705863938201)) (lf 105015911309487) (lf 57731273482311) (lf 3547567)))) (node (node (node (node (lf 4630585349) (lf 3391829) (lf 4630585349) (lf 4630585349)) (node (lf 55528357404707) (lf 139653278580836) (lf 55528357404707) (lf 55528357404707)) (lf 1614019) (lf 57731273498665)) (node (node (lf 1302673) (lf 1597575) (lf 1302673) (lf 1302673)) (lf 8560118009301034123400) (lf 1794255) (lf 17114718383)) (node (node (lf 1237015) (lf 117659019165736) (lf 1237015) (lf 1237015)) (lf 11879702701) (lf 972894631594852500) (lf 8523833403)) (node (node (lf 85837127663781805736230924) (lf 1695808) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 102816351084699) (lf 123710025179345) (lf 3195157))) (node (node (node (lf 319495) (lf 3375461) (lf 319495) (lf 319495)) (lf 125905424130211) (lf 125907840344261) (lf 128108474212521)) (node (node (lf 9731940489) (lf 16912539772) (lf 9731940489) (lf 9731940489)) (lf 59926672416811) (lf 663631) (lf 130857723297968)) (node (node (lf 118209782161559) (lf 123156845821996) (lf 118209782161559) (lf 118209782161559)) (lf 12550856883) (lf 9076798001593970114710) (lf 8523833439)) (node (node (lf 2080595991) (lf 15033172035) (lf 2080595991) (lf 2080595991)) (lf 35738221977645) (lf 15772459235) (lf 3408169))) (node (node (node (lf 79791760605864921497911300) (lf 3482023) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 56628540137507) (lf 98531217785703672605851654) (lf 59930565189677)) (node (node (lf 10403094675) (lf 123155503644696) (lf 10403094675) (lf 10403094675)) (lf 8707709976289488486540) (lf 14027432081) (lf 2007251)) (node (node (lf 84122774184073) (lf 15301640244) (lf 84122774184073) (lf 84122774184073)) (lf 11437512784544503578662) (lf 6376104027) (lf 794689)) (node (node (lf 35736342749209) (lf 126457259802696) (lf 35736342749209) (lf 35736342749209)) (lf 138551150198940) (lf 13134568226422339960868) (lf 3473719))) (node (node (node (lf 9887797112474236461060) (lf 3441021) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 22542605918217) (lf 119310502125765) (lf 15906676909)) (node (node (lf 46730922074117) (lf 117658213859356) (lf 46730922074117) (lf 46730922074117)) (lf 11745452199) (lf 14430134419) (lf 974935)) (node (node (lf 87421711769747) (lf 139650191573046) (lf 87421711769747) (lf 87421711769747)) (lf 12416630952) (lf 53332690034775) (lf 3547567)) (node (node (lf 1335331) (lf 123159530176596) (lf 1335331) (lf 1335331)) (lf 140200551866527) (lf 108203214782563847118798886) (lf 3227975))))))
set_option maxRecDepth 524288 in
private def p2475748 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29043a4874703b202b25c2c697170719c435e4b818d2a170c3064b7f8b0a13f429a4b7d8b0e1d1a5bdc25105352de627c851c96ef0c840564b758cde16fc2f44b7384e2184a5b8c69b04e2183a5b7c427152d2d7e5af871b0dfe23fc37e89050df6242437c8b6d8b162dae34d874696d324245b3c75711e52d9627085a496c7241c5b0c75d11e52d7e4808b5d8ebe23ca405c4e501591d8e3b1880b092d2d6e09f84630a752d6619883ad06992d5e2d985d896ab21e43b24b5388d218e42324b5183a20642326c6470c9a175a5a7c4ed0a5902de23b80b708e52d360808b4b869e1b5c2884b498bb62d1e52c834c968b1a7c19086c2904307dc4d2470590fe21bc41043f18e0a0fc41b04b4389d614e25a0cb39015a06041fc83a2967f1d7c4904b39855a2ce259ec4410bd12b7e37a8441048a2b7a59dc4630a7d2036406849696730fdc1d04b3787fa0ffc0564b358cf6269a599c58b0e1e1d2a598c3f113592cbe15883a6965b0f8c1d14b2b82261bcc27b852096531d7c4bb4b278ebe2632592c75712112c0e1d183a703962c0a591c5b10bb52c861eb8736963f0fec1ba4b1d84da0fdc1b84b1b8dd2148258cc4d70b5d2c5e0fb8b1589c2154c2d74b138ebe2402588c3bf075a24ba587c29f040a0a82586c26d01592c2e53a851096130c8414f4b07877e0f0c4a24b05864a09141504b03860202b2580c23f05392bfe34485ea95572aac1aa4afd8cf617aa57dc65b0e652be619286830d892bde2d285af039a07f257ac71108060dd2579c4b70e652bc6138829c95731a0c1928ab895df1a0c3994aed87aa2632575c67b15cd2ba634d874895cf1bc43994ae58ef621c2571c4630e2614ea570c75f12b92b7e33f85f295bb26a454f89a695b71bd422085ee95b309a41a0837695af1d544d64ad594f60d42569c32f06a12b4600a841f0842123a567c351159b29642ed4acb8e020cbc1af48439086217c41143798dce0de2564c2fb158f072c0564ac58ef61f523d9c77f0f651f2642f87c8947328e44204ac390fa2102560cab3154d2afe150829f040a094255ec6830e692aee27c852095331bd437485c11532148a55cc4e10d892ade3878538956b1bcc39947d3896e1b123e3c7d310de1f1a559caa30e352ac65518512955f0c944984aad8de21a2439a4aab946a1fc2554c551021a05c2553c5730a252a962888aa3948e21aa4dcc9b900292a862708490953f16cc30d85da953b22b44f380ac953713842d74a99821a005254bc4ed0a212a5627d80e89307260c44c80149527245c31e89dc94c70f945314a9183a6064a547c155151b1f6c44087a49517026c24b879110f2203228ac6e90a2a17ba544c4f70a751f8e3bf87e290db21bc4364a878b7a18cc3074a85909221a2541c1cf01ca051a540c4f70a7129fe0e8856694fb09742ff4a7b8efe1f6253cc4f70a6929de35585aa8fa31f4443e87a694eb1df43eb4a73821a13ec2904a7183f602b2537c62313bd29b643086d894d7026c02f878f10ee1e0a534c7090bfe1b541b14a5b810e0b8a3ccc8010eeb026c3ba879894a7088c1a64a3f84620d3251ec20d04f528ce3ec871b0efe21d24eac67f0bd517562ea8a3c90f708ac1a6482589da1b623bec77d10492146198834e8f1b21f443d476b89ce16aa2eaca330d36277c34f88a313aa1e3436d86f30de21d2c4eb89dd12a61bf430d85d512da0fec201899b130a02b419883ad0e3621ac3bb87d1069a0d3c10a8a53045608c40828917126e23e4194808707b20b8a2eac78d0db61d2c4a986f113ba28cc34d89df0c361bf41f186f313ae1b7c45189d51362119c34f832f0baa276429f811f0e360d843b3ca6110d11756197861b0dfa16cc1f18725135e2284276871b10d221ac3c087770fb621843e8881f10820d841af86d9025a04bc130825f0ece196c32485d5069a1da61d587388bab08c411a85d5000214343b084b10ec621443364767914627544e989af114217642eb8235086600043b287690ece1dac3c8880f013602bc05683ff130a1c8439184968f1b28cc34d89df147e1e34388896d14b6254a533c5010ddd299638485b3044e09742ec85ff107e2126440884894c71c24188825d082a0d7c3f78a6191021f6a52fc86d10de1fca52ac00101361d9443c87908f1b1d2c52a8952833f0cc4197898507f625b2040c19f033a02040bd878d14bb00043b5876894ab28fc519869b13be29544b68a5b865e1ccc39b865b0cf6294c1d589dd069a16cc2ec8a598faa295e42f884294ab28cc34d89df0dfa28fc1fd899b130a0cc41d6871b10d61ddc3e8834d0e66294e341867b126e08c44ee4a5186620d32527c4fd0a7d2936197834e8feb1dfc3fa4a3f94661a6c51f89de94970fec1ed4a498ebe266a523c87d103d28ce3a386db0e1a277c51d89e1146628fe30d89dd0cf61cca519c7471476278451f89370e1a277c37c8a330cb619ec4ee85b30e3621ac3bb88410bb208c44a94a458002125c3b48867101d290e435871a8ef31de43e94a4189ce0ca4361477380021dd43b94a3f94661a0c51ec9e114771d744cd4a3990fa21aa519c7470db628cc4cd4a3790d628d643e87d094671d7439989e0946307e40f880ac945f186c31489df04e2245a516c63704e20a7a252c4a5002928ae12e85ff0daa0d7a514c52d0dae0d82513c4410a39) (ReplayFast.packedGroup 6 0x2ff601e8bfc974300245d04b41867e2d02601c41d18052ece37d8bb29533109454c4a63875e298a532c61f14c929ae01d8a6a986719046194c458e1a311261dc4f90acd2e9633c8ba496af186c5ab4b5388422d4a59cc33f16712c7619f8b1c87e30cdc1f84b058c7a2c12517c627145d099e01f826684c700fc1314131807a04c2132c03f04c91a4e26286928873105c21c45838986160a21dc417087510de20b843680bf00ec02f405d8076017202dc03b00b51186020846088bf010422f445d8082117226ac4bf09a904ce01e8132986b18dc61a4b9387f632b25c5c6f517152e362658b9289d31bcc5c64451883e114203ac04300e901ce0218072898f131c2744149808a05220a5c0450295051e0228146947b0bfc51e4279808e09e213dc04704f5166626585988a07108c281444f883e113a229c41f08a5115620f84548b2f132c2cb4469884211a2232c42108c91a9e26686a688cf10842334303860630ea541c045150532d62d985fe99671c4c231860c996313b4095852c8f2b1e5404d4b5580022d543d04caf8c320a7a656c7110e9d32ae19a833304522972654c6e30db617c23b2c7650001329e0318296994b09741434ca390e2295c2ef4ca1871a1f3c3f2c8810fc9327e1bd828f07052b260668ac8993b17041094c9b8daa176264cc14306e91d8600082390ec221dc3dc4c978daa0d4264ac62d0e35324e2c58c9189c2151c2d24a6d910229b2647c327063e02b2646c2b1074104d609a850101d1322e213850c903f1c6c3ecc87510d61fdc43e87d9103e2b16562834e9913011402388c30e220dea643c69f0d81321609f8536987f261c61f4c83867e32061e98c7c98ff0cfc63ec2b3074131ee34b874898f3231c11588e098ef19fc2f64c758c4e1c6a639c86b177531c637383a098df14242864c6d8d361afa29ec67f048a17b229bc5370dca14f23f5c3f30fd6026a3cac8590f292f5e37d8bd698d708ac4a04c69865e2e72633c6ff0e0225d2632c6850d81115e20f845698c718d4630c69b0d85317e19787010c5208ac5cc4c5d86a21f0414245098da614242ed4c5b8ea226b262cc4ed0a1d2c361ba837302762c325e3c6fb178d315e1188223124531561978a5298a71c044bd4a6f94de18b4310892494df29bc48b4c518c32188c35e869b1351313e20084030159313609f81729897094c4344c4980d6034a2f9c75b134917b62f986dd0bd9311e276852e988b09bc352860e972b18ec2f4406980d22e52621c6cb0d92307a620c5bd185130fe44c80ac987b26044d689690e220fec3a54c3b8cae0ada61cc23d05620b6261bc2b1042530d636d86dd04de1a743074c33865201bc14f4b738db61b745b94c318db61b7434d86350c1d30be279857f0a5530b604381f5036d30ae43b876100011e1e433878698531c3434d860c984f1c342e286ee984b1b7c39b4c238db630863408732983f0d3c53a850e983b1bcc292851f09ee156260dc909078226b260cc3c31359305e07c8c12902b205424b4c158ca61b0a3dfc5b30c3e2e6c3df85d89827056c3e8834e98230cc41d6834e981f0cbc1b14c0d876e0d3a149c37505260dea605c54d0a3d30262698478958f0ddc1ba8305158d301e07c815a8a4f04040ad451f8a3e1b7c2934c0589da10b428888430bad300e2dc85bb14893006367850e97ff0cbc5cb4bfd824e048c52a4bfb84562b4a5fcc3b910a12fde12a837690c310b44304bf586a22b1636b850e8f832b143e047058e5e1c142874bf384aa0a225f8c22b143d2fbe095870b06c121be22d86008f5b17f434886c08f5321bc3d4477f8efe1eb23c8c79101352fb63e8815a97d716cc2fe4be984622e665cc871a97cf1d7c4d64be594660d3a5f1cbb713592f860e9819695cb2b943e0477b8ef61f025efc68d17611f6e3b3871a8f031f6c30d878117bb21a438d4bdb84e20dca551c6ff09da1c6c551850e908318bc2f5477790821ddc435871b0d8e1b242ed88430a212f660a1837697af1c044bf480f901e125a420c81f10822f423dfcac30f7d21862d985d6904b16cc27687070a22209440e888110c12f5609f853a8b3b16740aa4bab81ca2eaa5e9c1050ae62f3a5e8c5db0da614425e7c42d0a252f3609f8374979707945e4c05902b52f1e37e8a22978b0f6439c4bc3827e0df41ba4bc18c6617aa5dfc1010a212ef65668b5897771bf45dcc6210e352ede3af8a18976b19043624b198aa62c625d9c6fd0e02288c4bf813f15c52046112828a8edf125c3b78810976302441714baf84b20fbc1af4bad85fe083415d4bab839e065a5d4c155174f21cc3d5c83d0f552e8e1da8ba2974b0f5415982e097470cc45294ba1970e091c14e85eb0bde12dc015845094e307cc5384b9f827e0dda318c5bd0e26118c3188612973b1c2412e835e9737187c12e8284973328dc1a6482982020d52129c88110510936126800704a52e5e1e6834c87eb026c1fa87eb8f2a21643f54b95848e0a725c9c1cd17230334056479d800204243b088770f392e3e223851c971b13e42924b8b8b7a110431885ee970f1bd4123844d0bdd2d7e5af8b8711f218844828627120616f45ae89010c3223ec47b888911e61d5c484869b0e1a18342328b898b161d1a5c3cb6316d22d7c5ae89010c3223ec4448aeb120618a430d88e9120a13845a2869b0e1a)) (q (ReplayFast.packedGroup 6 0x1b4c6c6cb0b06a101ee115807a8f3317fc2fe825b0f3211726c5c4e10925362608985209b0f1e6c3ef4d858a3a360e2908d81806a114a606c0f91819356632f8d589aff13cc27a8a449afb0d041a1841e9af704a40928a549af30ce419d876498cb0c9c26f8c649aef1bd42208d710bdd35d62c58a789ae70fec3888c7a9ae31b7437485228d471a8c3a44d6f8786252a6b6c6910bf935ae3328cf69ad3175c369850c8fc3201c3f04d67828613fc571417982f207740ce4d658dbe17a26b1c6f90df61bfc5e38bd7118627ec4f18a110b7a13842a3863108c609d4306849116fe122434a802b083e10fc0084d618df61bfc6af4d4d9a9a26a26afca1913c6284427085470b5d35764ed84631411356e27885109ab316d467b4d57810e06da6aac33d0b6e1e4a6a9c7fb0871354617982eb0509353e0dc81569a9b13846314d4b8b6a175a5d7c337175d352636986009a8f1a5c3a34d45901e16dc52e4d4386b60a226a0c6351a7f1c542e282750c1d08b65618a47086a08b45e84d3d855e196269dc3b3077225323e6c33717390c6e3e6831a8cd719ac24b88549a7302e40ad4d3789de143269ac41b082e143210dc5b7043534ce27e86ee9a6301540ad4b3b8e262cea408cd3114ba01344084d31842e095c1424d2f9a0a258a696c5c10be134ae36787210e46343440a4d298516080414449e793ee004c004801110ed01f64f3807c99b719ec66d4d2786260a2a692c68119ad2fde143811f17ed336e4f786810026002466d4d238cf6257a690c6ff169d347e27085aa9a3b19ec4a04d1b8cf6240a68cc3310f89345e38089488437086c2ec476f9a1a1dba68ac285003a0a22689c059050d34462dd86009a1f108c21286ee9a1b143c25685108edf1dbc419857a9a17106c20b85109a130c2c1424d0789de157c2874d0582023042681c33d043616dc2848a6c9237144421a87649027246c00480130022204a5cac43f172924562ec82850b62036e12a860e80fb002448a407b8bb6211c4228a7b0efa0d4436b8bbe80f3088c41487d50f921f5c03c82cb058e01f403d80da8243095408f837a81b7040419882a505460a9c407881514ba1dd4278817b0242036a66bc99f19ad332e0048cca98d7088c6354d01807a00ec0ab4cff8f361f5267ec5b30c3e176267dc4770bb62016561880499f31a046664cd992ae336267bc2270bb133d608f815699e703740a44cf183d6078c4804cef92e2004c004801110c933b612987a499d703ec2b9850e99d3282c113893c99cf10b42ed4ce58ad215bc40a4ce38ee21ffc22f459d825613b43e787d704a61eac3be88810b3a143a666c009199933860e881d90acd337e341873899bb2d041a841e980a607a40ad4079862601e41654cd392721a040048cd299b7004441d4cd980260044004885e99af004c008800910c53356390838a8f8b04041a742a980021f141544cd38022004c4064cd188c61834667c6e90a6901de03b82ca999b004c00889829997004c008883c922b004c48a47bf844e1efa664c7e1100e14ba663c257042e0a1a661ccc311d60ebc4784cc58bde17ac25b845099870ec41e2892e99831c34350860c997f284c3148920997b073c072814a99770f4c04382d882cf0a6c0b38298997326fc4f588b314a932de27385ae9963139c3624a5b87a6296a63ec6a10b86196258dc6dd16352ece1a38c7d00212d4e1978951069e2d0651a87dc831f063c2c2856694c714dc29c871308cd28f637a85bf0ddd289e19f83fb075127461a383450945273637a8a2693930ccc19a8a5c938b1bec5e38275105d270619f83fb074126f603180d2937316d453649b58dea17c24d8c345074d266637086ed0a4925ae474822b1205254619783608c2318443718614926b063c2514915802221f247bc6e10dda0d1446ac41f0a4908e66158a5d0f72203c3318238915b0b7c16c86730cfe004c004824e9153267c1598009133e0ac4159801110c5229e1e98b40913f152c5d94889866e298a440c70b1961005645a801490ef22fc43b4867910a219a432c89710c9218e44e886290bf224c42f487d915a26e242cc8b110b1213645d884c907b222441e483b917220ea417c8c3105d204e4458812901b223c406480991462022264c4c916a512a645484a88fdb229c3f644218092108243cc047147911a6264846888cb132423244678992119a230c4c108c1117e260845e88bb130422e44618832118222fc41908bd117620c845c8953227c2544013802612a2004c0090951004600884a8802b270400a4877939a0052433c8d5002921964b5801490c7266400a485f92a2005242cc9bd002921364e48014907b23dc00a483b938a0052417c9d10029204e48a8014901b24d400a4809936200523f6c9b50029128e25180148843108400a44238846005224cc4990029107e20f8014884b109400a47898fda1e2224bc83b092d026e41d809a800320ec000476d90b21db23ffc8670ffd1fde43c880c8ecb21e43b2479f90f21e7a3c7c8770f1d1f0e3fb87c28f2721f43c947e790fa1f9a06dc83d01b5201e41e882e8f6f20f4404479b90be21323cbc85f100d080e44082028db3219436c479390c61b6224bc813092d080e3db820281b71e6c06d409b8f2e026a3c7c78f01351dc63c9809a80031dc4000476d8eda0002586c37d1619) (ReplayFast.packedGroup 6 0x1f041a64dd98b6613b422d842d0c0237642884ea188b613b42d9861d085a176c41f884504a61edc3be852f08ee144408f804b01d605c274fc6db0dc6331274ece1f02953a6e06380749d330acc1d34e97875a0f945a94e95861e2a2a748c25d1d213a4e21882350bb53a463128d869d1f27ec0098011105d3a3637286db1b113a2e1ec86790e713a26042803705a212f26dfc253109236fc2974e8784e21c546cf4ca78486329a241c53f090614e2034c63f00d1307608b8c1c9b3f18cc6cf4e858c26119602484649d070cfc13683f706e53a0628e8521006a03742124e7f88a614920a1c4ff028614fa73ec3d3030a06d2437c61d0b6621ba269c4d308f510ae2158431148939ee1bb81d506e539e61fd87489cef140c3774807900e2112041c083035939d6022804706ed39ce7298a269ce309b420083729cdf0a64014829e9cdb0c8c0318e6b84860a826a4cd490a5d39a610e8a5c9ca703947294e67848e0a82732c5cb14d9398e25b84569cc30d041a188629cbf10d45354dcd84aa373272ec69f0e91396e26684cb0e8d396603882a09caf01bc1504e558222023c0d741eb83d62f22729c1cf029139462a085209c9f161c3a54e4d8b861a5430b4e4b868209d41bb4e4982de009c0b94c9b99360d4a723c57918b139161a084209c87357446f89ff124239065098dd18c56374271fc29901920a7271ec10501f2236a71dc3cf078226aa5ecc34317b1332e2de8247047e108430948fb81f20d3a1bcc8fb19950dc61bc83709723071c5c846158e2618e423186149c730c0418282129c6f1c3c6994e358946216421080450e1e293a719c4a90022004c211842110b2162c387853f0a6a15240a3434980260d22718c50101be159a717c32f0e022e621a4c011001212a41a48d0e9c5b04145514a9b8a9a2a6a6f2cde506c538ae28886d30bad38a636586d518db31b438d4899913226025f4c701065e0f2c5f44d458b6a3512713c1371551389609f87170a8a2a2267cc28515cb2b9438d4c97885a1dda3fcc51d0a42109c0758c970bb510de61587f9086d31b651c85d891330f0444c8c6d1312041467c89910c361d7c4c6875d1326389471389109c4b138430d864115f224bc1188e2499f331b44c48105078233e448886291c4f08ac712c355146a21ac7054cf9913218e43af898d0eba1d5c4c984e119f12bc61be8af09c47118c6ba4e2186fa28b270fc175039205c2636c19918d93876290851d01d6109c566835498db1d7470e899307b62d2e379873691332d2c4c2862711320f043af898d1c1621d44358a7b15860d542ed80eb020a03e42138989119e153c28f4b4b930a08c44978c6d1696262470ec75d1326386e3418ab496970f045dd8105085a21d44358a7b148e2d2a175c2eb05ce17fa636c231125e08ac4888c6d132137f6138871506fa0dca636c75d0eae264c4ca86370d060c946364899878216c436a86c70b6626446fe89850c4e22643af8757131a265434d870d171211946148b990c6e08ac4884dfd8b66264431a8b2709c216cc4c88dfd13261d5c67cc987132a1a6c3868b850e8e1af42c38cf89c330d3436a85da9c171c6c37e86ff1322382c4c54e178442297270ac68307b5384e3178e0e9c2310b454b4e0f8b7a1bc42f44e0d8456177a705c7130eae1d7c4ca8b6d1319382634a85c31965381e34a85c30c1d381622c8dc49b431bc46d0480b98c6380c4054c418c5e310259ec6f51679380e34d870d0e8e07643a44e019a9214aa6ffc1830acd37f63ae89809bf7089c6fccdf316ad37de4348bba9beb2a143014df39586290a6f8c78d148e1434367872e9bdf0cbc1a64ded864a1afa6f5c201069937a622d85309bcf20d42c14a5584b2095c52a4de584fe055a6c3c7090256116c6f2852f0dae1b4c1b18d870c0137963848831105a1f8c3cd83630daa18026f1c6d70a5d3786384812b08b6311a6efc1571bbb03c407f87649a871dfc3e18d4302b1376e1298c46900b175c40284729bb31e6c4114d6d8afa35b26ebc0f903c62fb65f683549bab1e443b88765139203bc1a74dd399360d326e8c42d00f532ae1aa8cab069d373e013803305393736025829e9b97090c04682e305b2195415d4dc981ae04c26e3c6e90dc62f52574c70d15d12a3e54789509b6f14ec29a81d701ba051a3c5cdb70bd101fe3c7878b00fd3716276852a9b8711cc2fe88491005370627b851c9b1f176c0258d8e9b7f1b4c2fe4dbd8b861bba6ddc1150a4600ac0b84db9909217f2353c6c50d7a0bf43534cfd845633f26dbc03708a136c630e85b31b6136d619781010b3a1f1221cc4391b671dcc3fd487b865e21ea6d8c82b105a2b0c3cb879b0bb611dc13f86009b5f291c4154dad820216745fd4c5d865e097462e4dab82022d4a3dfc3110f7d36a62eb88430a1901ee080807a9b4f29b43e74bcb90ea1dfc5e54da58a5a33b40aa4da383ca05526d0c67b0e6935b66b687469b3f16f43094d6f8dda148257ec63d15f90ece1d98d6e9b3b29d41a74d9b860a0c1c3a44d998eca1ff422e4d9189b212f26c6c2ff1b211e9e07e8d8d02b61e9c51a8a4706a200945df4d97846a0d426c6c01d003e36326cacd9310ee32361a28c8c9b270d1c0c283a28fc32fbc3f088809b23083415b4b7786522dda5a6ca35148e2d326c7c427091501ee115807b0daa))) (q (q (ReplayFast.packedGroup 6 0x150c27b86f308c62b8c7798f331e7e1d7c79d8a129e7f1bcc4d38f3b84562b3a799c6190c5225e4574869b06de1842699c6ff17ef268c5f8c75f141101ee0a683830df626b44948be300f62fc47998aeb1e792fc637d8be300f6278c02c862d135a3cf437d86ff1422150427b8bc717ae230c37c86f31d56370478880eb1afa1bbc5fb85bd17e101ee37d89ad1e76281c79e86fb0dfe28442a38bc708c62f5c37c8f011a66109c50f862900f53cee37d89ad1e763cf63ae8a249e771bfc50884f70a8e1bcc4e68a1f045618a45674be38df62f8a699ce0911861bc468e85bd172a11147478d7d1a653ce602280490a753cde627874b0e92165479ac69f01593c5e36486cb143a281478b89e09c8339044ff4f339e66278a2b8c9ab0ae22682621c0451e6915c6080857118853cd602383709e6724a450f8dd1140d3c2636486cb13fe3c244ff8ef914253cc60e081589e5f394c1d14f2d942a1c244bb47c184460c443e04f2b8d36183a794c9730e12280a793c3d91559305e3658c169e1f0f6439b4c6b98ae31ac48549d5848a16f44ea4ef389ee3c3a054c0a91de50b5e05482d6936302a44d848ad815222b261cc0a918712e460548b909c6702a4719434981520d22405c0a910152dde0548b76801302a40044011815200425d9c0a91765004e0548012959302a45644c4f8152313a59bc0a9166d2c360548b0c991f02a46474ac781522b1a538c0a914e12c0e0548b02914f02a445340ad815202b2518c0a914613c9651083c313513ba6774897c9e4725a438489a8880f0ab42034f21868a309a78fcb0713560f344984f1d822e112428f4f1b9c76241c1e188f2983330645124f198bba109c28f4f1794ea1f1278ac63908c62dca53aca751df13c4e1eb8b4a9e23147401a85209b0314742908af31b012b3e36386cb0a3a2b3c2904eaf8b863aba567c0eb084e2b3a787c54313993c362c28f0b89fa3ab2784ca750f892fde36586f906a21f5c3ea87ab0ef62fdc0ab4f0793b227f46e88a0a9e0b286c6e889de9e07076c0aa4c1783c6305a780c63509c212223e0c6cb0f820a2a77fc521006a35f277ecccd0cfe251277cc42d177d3b2e1ea873a9cb704146084dab884e12325e1c717067e2f0a651c77310012f360958daa968f116c29549fb884e177a4fbc22b1db9080e2db820293e704dc1bb49ef84460d524cfc717179902a64cf8ef9015227da4abc3d70e7102a63ab80a913f6396c3c3c6db0e65017602e87870ee124e612e835c899b090c76544cb8ed20d52250c42d19461c6a24fc22b050d02a6054849f0d063be475940ab81ae0d8a054c99f093e128405489ef19b61d7475c40a992721d5c05580a9099613344fd8e5b0e9a2d1c386840512ae27ca5a3c7111cb525c65a385d892af196c4ab899f0b6608c430d85d9108e29ec1df8def1dfa25c2769ced30fa93bf626584cd17261d5c4fd42c78622088c1634efb8676048c1b14ef98eba267a77bc22b19fa29645ac4ef584562d1c67e4ef39cf63a0c0564b2f92be18a44864365838205521aec3650d960d7216bcc3705ae0ac40068007165e0f4c4568c8f03020e9456481b29de324743148a009ddf1f440aa47038e06256a039c0c900e53bb636a86c706bd372669a80f70ec92d5608380f716aa3722775c75d12993ba61e1896885af0f4c16b8c8c986f09ac61b4ee78eba244a772c75d13593b8e51b83549dc31d5c4d54e3994722a7a61cc34505620f4c1d083a703a20b5c0068007165e323c61c88ac936319dc77045c7865e2fba16bc2b1001a001c59783d3068a02440438013166e171c4d881d1114e101c71c830905ae196261cc2b1001a001c59783d3068a08f461c8cbb0122004c2e389b11c72074405648ad85be1a144564ee18d16004a604ca5906a9015e02b8c089dbf06c40da80c101252cbe1e9818913a22cba76ece2906a13b6e07f822c84cf1d943dd82669db31b0c25a86be9daf1d6c4be4ed590da1c6a769ca5716ad31863178c609da3189c767c42d1c552b5656a88749d9b19c439c4ecb811a0b8a42dc09b10b53b2602c896c9d8f21d44358a7b17eb291c5fa4ec58cde17aa761c2ad05b13b060c483a28cab19541d04ebf8ce233ba75ec75d15d625f275dca1f07da25e275cc67d0cde279a75bc58b0a9216a2546ca8d06c130de1a285c5047a30da75ac69f0d7d3ace342867313cd3ac60c481b49d5f0acc33986950cb13ab60c485669acb1ba46b24dd78dba375a5adc71716b53aae27b8eaa9d43011c024861080f30f2c03c4e818e0e3a82215c417085528a63858a2894ab00fc52a4a2b8e1228aa6bdc03d1af536fe3838dbe9baf1ba47404437882e10da6e5c0071b9536561e08dd69aff0f4c6ca4ba1883635fa563ce75158d01a60348ba096b7152c5ad4ccb8c66332a606c331181923de1a388f6994f0c8c65348618c3a2182755c6f31ca139c63888e709d1b1c3c5c44bd58e2e2f52420c5bd10812bf63788afc972b19f45ca418f89fe063a669c68319a527164e28bd69c27153c7464bd98e2e2f620a1c7170285382631a8e089a3b19ec7094ccd8d063472660c5c31981261e4c38ccc899301242644469809211a2233c04908cd3aa61e981b7036202340c2882e9d1f27ec0048e8e9d4f083413c4cdd865e040466e83629d4b2fbc751c7e30db1306e0fb8c1a8f83) (ReplayFast.packedGroup 6 0x151c31c8463199e184a5d2cf6300e5185637d86ff142201cc13886a101961b2436586f918a6281c3e287d70efa2efc5d284270e6618544f18ef91d432bac50f4c538df61bfc50888c3019601cc37c86f30a8213dc77f8dc11e223d942e2841f1ace360230ac5470c72118c30a848916fe194c26b8e8e974b1bc478a8a1f1df2278a350c6a1174a1bf46294ba58d422f1c7b480cb0dfa26a41d68f0913211a865d286a10e023ba2350cba517ae0eac0658073029a1be43808ea112d2162c1e083bf075a1d1c477892d12ce1a8439b89570dbe1a347568cee974b032c03986fb029a2e9460c8ea11a763c261fd8b329a773c2469d83c313013c267bb89aa9d431bfc4d183c31ea52e9606580730df6053437c8725174a2db47a94c7f9eda30de1e083ad11e12e961d588c3135a0f041df83ad1212251c4ca8c37114e07e41918087036606240c2882f048626f45d284dd1d1d032e38086ff0dfa3a845f180730df61be40658a15141225dc1388bdf0c6e1a6c30a860f13b616f47844bdf92ee26941d583c107860efc1d68901142e24fc4c683fb067e364c61b83a318fe322400a8189114e090c7b5800881971bf406585718ebe26a2065c0cb1d422f7c3af857097bf032c3658bdf0f8a1d7c3eb877d1ee23c944cd4f718d922efc2138ef91a3a269a792cf2517c61bfc3af89a300e609c434d86149e4b1c047b84bdf9d421d7c4d040cb8e021bf45f180730df60eac06589a912f63c941e083bf075a24144a1899118720fec19f8c7f1b2632241d1884d114e0624121832317be0022065c0cb1e753dde1d689929edf26841e18a0481971c047b88f6f17c60fec065800b000600344318f75875a260a065cbe300e609c40a687251ea61be431b869b15d6381c0654f7393420eb44c44f718ebe25a27b7cae917c53db64c083b711e53d4e37f8f5313453dae191868d14b53da637e86ff14193cce37582710c2639bc7224ea19d423ccc2f94f678d2239e2799c75d1d4111fe290847f0a493a8638086ff0dfa2f8c03986f91e6626a44d18969135613dc13886f31eca18dc34d8e071d42032e69f80ca9ecb18cc2de8b871eba1bba799c6fd1e661c04594807317c63d8c31b869b1d421be41388d3f1c0e183c2de80cb0ebe285a065cf370e8e0ca42c886c30d7e3b64065868300122dea7b1c6370d363a84633827115d21844701840108ca3d865bb880a9ea71bfc37e86f918ce283450782711ea53d7e1fd833f06f53d761388e451b3d3d4e1e083ad11fe262c1fd833f1ea63d5a7adc26d01593d6622385ee9eaf0f5c1d14f539ca60dea7a8c4ff0ddd39161a18e449e9f13f42b34f058d921b2c7824f478a8e16b2567c6f309ee15045674b6b8de22daa783c0090022004c42c4eff89ee15043778eff1b813c162bc83cf183d3aae008800900260052223c44d088e12a4721c0110026107a720c011002600244264b6b8d0e1cca556ca390bb501ee2e086ee80e701cc556807b0dfe247c2c586fd16d62492039caad00f601cc7204b1f867e2c7a5b5c6f916d5390637f89a30dfa37444d440738eba01ca711c4e115c501ce55680730a0a1bfc37e807b0df2388c720858b1c861d1c34d8f049c871bf437f85051c822bac6e88a209c8334247834e2380f62ab43e08aad0a8e01ec2c58b648f831bfc37e86f9141e319c50686350d36138469f8b830e8e2b8c2c386810022002442c40738eba1c0437f86fd155a01ec0a686f900e6388c3e08a21141e374634d8e8c8f831bf40a686f91ba21bfc4ec8f070c5a01643798ab50e6e1a0c1d587c11279388e37f86fd0df239045028a21141e15347114e418dfa1be47208dd18b161d1c6e880dd8de60372720c6ff0dfa27f46338a0d0a9a18d457484e10d362a6c2008c630b4a3a845c6407380e634242c58e41140a25f451084f70a8216f4317869b156e1d341b7860e9c83162c378874701ba374634d8a0281bb162c27b85411d562adc78887370b5203740d481189a1311946208a0c80e734242a380731e9e280a684c9fd0a9a01ce22084e10c76124c24480731de611a2039cb8b18c600a40394ae38d3618d435e4aad80f62b8c6e889a51e8e27fc080870112ee1bf450a89210dfe05343658aad1426390465f8e430456276c1a887d50d3618d4574877b1d421844200880b04aa3422556c6fd142a1b243658f5307560efc556893e9ba32b8c03d875f1342244c69281010dfe268c37e89a90d8e1b2c7a889a7045618a46e8835113361f5452b869b0c6a1764659865b1eab1b743994f518dfa26a436486cb1ea20eac7a9c7c50fae1df45df84271a393d4637885c9166a1cd27a7c9fd08c631027a6c75d124d3d2e2f989aa9e931d7c7a3c75d142d3d1631a8c289e87110c28f4ae395c63cec50b8f418eba269279dc75f1a4b1d6c4d54c1780262022571cb3f15c61bf479d4ae395c61bcc60b8d25142626944ed8cbf045601646ca89010e6e3c3c1d587c1127d349603d86ff0de61be43af89a30d361d1c2c88733183b19c46924c17829a1c0437f86f30df216f47a089a513b625dc504805909ee1bbc19f83410686263400a83ad089a305c60e89009e8316f438086ff0de61be43af89a312d213dc37783410686218c2268d1c95c72b8c59fcb3f12253cfe34084d90d792b8e37e8ae31e7726a4799c75f14292b8e380807b1a66)) (q (ReplayFast.packedGroup 6 0xb5c37f80730df223741be82710d3618dc2648a410dd63af2030c62b00c20b5c37f8dd1123d18ae380862b12ee1c6476b47c188ee02dc02d471980c20b5c38086f90c56319c48788970d3618dc7018b771db23dc475f86be8c5701cc315871900c21bfc37c8bf7027e2cfc1be82711ef60ddc5ec86e10dda0d043e08b5b12e227143af8863000618dc66049c584e20b5c38086fb17be27fc4ed80151426000c2168c4f1692329c118893e92e304fc2a28e251b7610823e0c6e10dd609c46298f5c81a31bc40684631806a17ba299c00900263db2030c2d70c6237444b889a51a4a25c4318806100e623442a5899b0a8a268416b86f90d363dc43a38c1d0a6631044d387690f8125c67a489710c6201844e2875f00e6237c50985450a9627fc3e089da938b2d943184971875a0b5c380875f12ee27144c6463180c20b5c37f86fd00e6268c46e8d330a9e154c4fe89d90c621f046848a0a8f8318b467346318dfe0f0c1e083bf075a2bcc507406185ae1bfc03086311ba2268a352c4db0b4918c6318806105ae37447a9463180c218c416b86f90f82162c3a386a5156e01144b84ab78b1614dc024897194e23ada3e0c63100c22adc39282d70dfe25c44fe8b29141618a41158b49085a1f044ec49718c62018455b86ff0d8e1b2c55a865b1652282c314822b12e12ca678b82d6956f0b5c38086f907820efc1d68af30b161d1c3528ab7112e29c42d44ab78b160eac09f8c25156d2bce37f86f918ce23fc49e898b1d160fec4ab8e4f0d1a3c1a030c061134a34945f18061134e08ac314870112d21bfc4d1863105ae2ca45a48427165626842168af313352cae27b8e250de6148c08a810d084239146134b2980c21bfc4d182d70df20eac39c869b1ee23072579c46317cd01865958af317c618c43808b2904fa0b5c37f80610ebe32fc509822b169210b44ed8d5d17cf371c7a24061827e0b5c37d83ab077e0eb45f3875f127e26341fd833f187232246c9806100292f9e4e28c3696573d245798be3165609f4363875f197e284c4ff822b09ee1bcc70e4b2b95e618c41e0875f13fe2cac4804be397c626946928b651a652f8e6998f4916cb0b5c378869b01a10186453811100c207d40b640d18cf60342579c6ff17e12b3e2318f00938b0fec574462b8c562342318c0730dfe237446882d71ba218c244fc75d11c918c6039862b8ebe237a16bc6ff0df601cc37c8bd711ce284416b862b12510b5e37d807311ce1bfc50889ad159e0b5c37d807311ce1bfc5088bd7027e230c37c8be314e2306c13b8631143e18a41158b49084e2714503842d13c6227c23186e90dda185c184837a938b2d9428f46318df601cc47382d717c607dc4848bd7118629c413b86ff14221be431889c5140e04147828af31449271637d86ff142213dc37a85211e2205944e24b6582ca04544e2c6fb0dfe28445eb813f0df238940868e45138a0dda16bc6fb0dfe284403988e717ae1be431582d712512b3e2a48bb68c5704fc461837d04e218dc6608f7e85af1bec4d68f3d0df62d9450f822b0c522f8c4d686ff14221b1c5678a0717ce10b43158b49177a295c438877707820efc70580eb1212251c16b8ea897cf166c6b04b658df626b437f8a1117ae1be43178be71432358c2358f3d15e716f44618b651a3a1bc47a88af3000e11427bec37d04e233047be4be78df62f9a7a8c5bd118619ec68e86f1108200dc4178d7d1ea13dfe5ec8377068220ba7becd9f1c8a0dda7bdc37d04e20dc27bcc4e518c53dde2268249136937b631b8dec9ee316443a340d18b7a18bc68e8cb30d7a1afc57980d1098d2bfe378824515fd3db600888669ed700240088013107538ce0048e329ecb2ddc5164f638d4a132279cc13f0a92162c29b84671e6e13840fd85ac9e671af406886be9e2f310433d8d1d08ca11f4571461587a6185277fc2750c253af673a8c4f16192c061348b00947b28f42234dd787c61a4469fc57d0e99339e115842d16931b1c3658b4880db01b40564cc180ce0df4138837106ee3ccc6e78ac902d5314e31980689713019c7248171159200cc14b462b8d8e18aa5b2c6f11dfd18ae3158ce68d43042c4314615985a229a065c5851d1d01ce06586c90d961a840398f69178e1bf430a8a1b16ca280c3e287d70efa3be464989de96cb01cc0658bc71ed2162c37c854114f22d94233461580e61bf44d48aeb01bb1d7451040738d42032c03986c90d961be430a8bd701ba1c0463389730f8a1f5c3be8bbf084e2e244bc8ef912da151c31c846316fe330424484d719dd2e2630a87011d7a25a206ec61517ae0534065870118ce25a406e8b6d8eba25f230ac6a1019601cc36486cb0df209c430a8b6d0dfe2e2469f89a113461f142c587d718a61df44cd8ef9134e1a6c5434d3f80e609c434d86f900e6032c7a9858b18a62a1c3ae8f1697132db434d86f900e62db41388d3f0dba375c5c480ca9baf01cc37c869b0993185c264860e9a7f1bfc5b686150d42032c0398dd71346162c2a084f7156e1a6c37f89a304e21be431b8d3e9baf3d4c065858b0a8213dc55b811f0d96375c1a787d70f5605540ed85a89baf13dc2a080eb0a4134fe2a084f71e72183c69f8dd69ea71bfc792c75d141d3c2631b8ccf8d3618425d2c0eb0a3d2db630a86fb1e7a26b230ac0cb0df218545b68ba498a7) (ReplayFast.packedGroup 6 0xc3c5354fa184560d52678c4e11ea62bda53ac4ed14ea341265dcfa11975301e6788c0712013b5e07c8bec99773b5c1a38420950714fc5418566902f02447e441ad810e06b465d478f8f1e205c26a4ff18cfa17a26f1c12b14c2094c6f14fe99fd214827f7c117036d3fb634286c49fd7043c08b80149bc7378c5f74fe98a3a3c44087841e9d8b16fc7624adb9f1a114c25b82dc9533110431f8adb153235da7f3c64116ee2c3a7f2c27306e13d0e08a8f429fc7113408a851e9fc300dc20f4ce38eda338a7efc34110bd2d0643d8b4118d13a8e2d98ea317393f76310861b13b90106020803f0c013f6e0388fd98aa62a827d6c6630bad3e4e38a827106f52a36546876e9a1f151c233448b8012004c687406d80da122a7becc7f11d92bfe08283c1149918ce3198afe9b930f5c1ea88ea8943041c6e440b18c4e128201dc6fd0161006601d801899831c546604ebd8e2a3df2054c33f01513a963848f929ceb1c4475e44b5896a1ce2700c03b1f5929563858a549bf71c2c7524aab877e2aaa03fce7500fd36063838e009a6701846994d458de63602058c61f1bf500660588018883b10746a24b8980062e2279bc7111e6d33060018cc09efb18cc7be40a99cea02a2547c061151d2d4e0308b52973301845cc4d9d866a36726d3c0031b4d3e4e30f8f929d5300347544ebd86fa3af25e6c70b17993a5e0308e969bb31c1c6ec4cdd80c233720a0c34302813f063838fc0965701045954f5380de3d4a612c6f1184921be383886e97e306645f84f9587a63e5228ac6f50a29275631789d492a301844a84f898de23e227b8c70f1ee13d7e3888f5e963f1c4458f42d78e2a0b5a77ec5c91df93ace3418eb29d7319ec75c4f8d89723e3257fc5bd15fd3f5e03582969fab03dc7e9c335069d0516022814501593f466bc83608edf078c07d81548d9f1b3c3b74b9f8e2e2e7a7e7c65b10c13efe0ef8fbe9f9b0cbc3e24c178022002460b4fcb8d1a1ce20d6c39d03593f2651881b29f8f0164144417f8c822ddc72b826d053105060a0817f01d1395e3208b771cae02b2668c71319a13f161ed8736978f042c5e34fc38dc61962550c6411541106620c841d0bf93f062768b469b5736ac2eb4dd98c3a37626c5c0df07512f6e38a8bda804f009c01a8d8a9f7f079c3c84fbd8de2257a7ddc03108a13ee633f86c49f6f0164316828a8edf1dbc600407f9cf62ddc14b4019803201fa23ac47508f618842304fb585e217fa7d9c68d19ad206e3c4881a94b7229c1938a5a95570c441118aab082915ee27784f102f9158668685610af53ec621985129f5f16fc2f54bf5946a2fd2543c271150d3eb636b8333066a3be43b2841b8f0a017a20bc41b082e26dc5df88d29533045454c4d9d81ee36746ad4fab8de62aea7d4c6270c99360e6c18dc09f4f13ac29a4beb8c362faa7d2c20104c92c2e08384351616365e0838d969ab703dc6ad4f8b87ae3e2a761c31d1d853e8e1df8a529b1304346c44e018c4a116c7004f1d98720f4c37684f909f6108c1d08f1d056600227cdc3a11f360e9a7d0c5c5068a3b5a7cfc81d0a193e761ec8cde9f3707440c94537827a14da533c34714cd3e66338807c9f2f0f644954f95868e061474c80109f27097465a4f918ea226aa7c7c10514993e3601884528d4304443504ca39946117a7c5c18903613e263448eca94ab0d7c1b0812d14a93e1e4a0842d126d38e65dd842d1c713e162168a9e9f0708c41aa4f8188ee3dfe3cb887095532aa408a84209b1304544314ccb8de63622578c2710e2a18cc6658af09eeb01c4220863f091d3d4e3208f529edb10b41188776960301c41be863f16021244247844515a235f409b8173019e2b1a699c3311a653d76275852a9eb70f544954f5389ca12426e3c7551b8d2fc61d88bf09ad716cc30f8d6a9ea3110431d84889e730efc4f74f0f8e2e04fc0b8816f018e2b1a428c98118fe2142782c4af086d3bfe1158b589daf1bcc3774be3867e2f8a75fc6ed1c8a2f5206bc4f501ae14ba754c23d052e0c7419180ac9d4f0ec41d688ec9c97256c1e088fe9c3b000c0338da7063a090c705c26d052d371e3ab89a49b6304446d84dbb8eca1eec1314db1821600526d3c067022235840b581ef0159358e625853091ab108c46a4d6180d607d40b54c4398863d6c1b84d339b4e2d62684c42d1b61339e33f8c8f05c52b1651a8a4715890bfe17f8ea699c71e8c0984c6f8ae638b260dc86904a634825f1cc1b17c5314e22d88f8858f0efc163406d808601b2613c68119b1309633d863b0bd5306e1bd820d07412fc663f894a97cf0f044754be386f60e8417f827897bf15cc0828c58979f22644c74bc78222217a5b2c6f31e1d2d265a489ad0eaa26925a4c75f167f1d5c50c4b2b8982338a457c03d0082311c4574b2985e20fd2588c4210a7d2c1e38a8e4a878f2c1c4b183c712552bce12a8cf8956f2c444a583af125527167ba885e92e310b45618a4718de2f3a1d9c3b31a76258a38cc37d04e21c5431b86130dd60ddc73d81631ec91c0e085811110ed18ae085811110b113261e0835485af171477f4029805200dc246407380c21c0c4b240618df201cc37e870100c23da45e388e312f604fc16b8a150b16152429b80491e710b5e03086fd0ae1018616b862b00c23744633406185ae18ac6e880610c56)))) (q (q (q (ReplayFast.packedGroup 6 0x251c159895703121a347474439865e040409187571f9a317c51a840f125221ac609871b0096189c30d89e31446151c55042c98eae048c5088bb702461d5c4bf83e5132a1d745128b21121225941e0832f0f8a28d44358bd71dde047c38d87330ce21a0433d8e8f143e161427e86270c36278c59d8a22854b0eb415e83db0332006459482c905960a941188438965302d41888a6a85271a041bc4123881e1024091829318360f8c811875f1652261e08084ed00c21d5c388874b0afa369408f8529029a2ba425a89870b0e263450a8aeb1a0a284c51a861b1485261e0a687570a52040427680610e221d2c2be8da5023e12d457484690e921a5c8178987131a28547558d050d021f3c1f4825309b23f044ed502f8202018419686e106820d0c3e28c130f9e1f5c02582530efa1ccc6e28a970d561a04354846d084e002424688089b5f1b8439b498795d21c44644837506f60a5479a838304d20a3c658868119a6336c0048011130e08c442683310c362e6225ac7110e921d2c19f8f5f191212d42b29031074512d658f83831ebe0a3c388833f052a1d2434b874b1b5e0fa481785971d56074c25a9031944e0f5432b502f99623cd26d7c33f0d2e1c4434186810cae140c39889c096530a4c60d83e312ee2ba44bd8b290db62bac39989790cb61a0c30d892d04622ea67148b9896530a4c1f18ae912f6225c4b78c1b02020184276860511661d5c3a48e4f1e6a1a446d780af0de225e430d85b30e3621a443a884914f617fc6828b28852b0dd41bd82950705048e207840902460a4c60d810100c20f8c0a6902f12ea1c445fb87491c9e1a5c34d8f07204a28345b5868109b61b8450583e90c36047c5d4871aa05f01847e68a3510d61c6c5748a0d0c36137e5758a0a82471d7c09183e305262ccc45a870f183604040a6874b0e922ba479b85910d2e2854755868109be3a240aa811f07d2406e37087329d1301843d588730b2b1c6c575861b14250fa61ba837b07060a5414786c482470f8c59989770812306c1f583e907c62ccc45a870f0e961d2457485950d221a7c50a80ad015e048a5d8c3a303020e8415680ad1d823acc64784df1d122ec2149c75d117e306c080806107c60a4c19686e720620cfc1d9902f0f8a14a42078f490fae28d43a48c131e6a139c3be886b0d36012c54b871b08d2109c30c8471091a2782149c75d117e306c080806107c6053481887112036241c81781e30ebe14a42768a170e961d247278f3509ce15f434d86971b4a11a44f3811f06ea0dec1c18293052a0a3c3e386c507c2195c33e84b707422874246899314ea278280dc75d20621c4445f8c1b020201841f18505029a40bc276840f1e921d2c3a48e4f0afa1a5c6d289e7023e406c81ac38306e940ce5998f48a0631d744be8c1b1dde04ac817d02f1e913bbe20481011f9a103c777502f8eba0f8c815cb33141d137626e832313793d3e2c88f4ea02f0f944be4c1b95c2405c67686ff20562524388889309da0f8c0a68e4f0e961d242be8c1b11da078c07d8da5023e3cd434b902f19b21b84340837506f60e0c14a828f196140be34b8c2119b1306e388874b0afa1d2472786ff205e1b84378903107062cbc1ba871b023e306a818c7110a0a1d2472788930d2e406c66c502f8e66194c61342118e221d2c108837aa057405c67683e50e1604ac4a5902b0db61c344b0902d964223b43b787ab10e61c6c30d8d230e6540ae80b8ced07ca252c1f18ff782561d2c2be888110621dfc3b788ed16421b847fb50298ce21cca6d7c697184233ba281c4a91b5d08466cd8279001e084437785630a05409e75c89270c52287273bc62919f1022638886ff117e14a42828f350142027c0fc84e70e961d24727857d0d2e1a6c4f38a21011232dc2ab900d124e188c38d886904a6348408f837b04f208440078e7697bb1bfc3a587490afa1a6c4408a2104a6186c5ee5017a02e256a812ce4f18423c1a80bc3e316662b827f6c4ef0a1d36be008848a9a03089c1424ced8eba258a0cec57303390fd61b283f48f8f137c1938fec858f088c16387c710510a0614085fe9973130c80b48b38a5222bc6768d008c0b0714812436583760d92237ce111b5e3f021adcec10011048e45989eb0eea20047e687d70f561f3c424832f02020184609815506b6048c23786d30b761e9c65c446f8c0a17fc237845ca04b06ec0e08da4a04704047e6902182563bba80fc4ed203b04ac6d2501b89b61d2434f874b0b1e2ccc79a8a31011232dc8068556a03328c43b55017898237144f44f358e961d242c78f34a02b02240d7500d96ee4032548c5651521404e18187488caf195c6c65011883a176a72fc8f112963e74414892f04622bac4c742c5816a0b1472f500f844620a2806c06f01a50b8604682e0a0171cb42895009836a06c40438b029cfb39f40488f94a00f196c666862913ed3eee25c8fba8f171e2c2f55005820e400e1178354939329744e4821d172d40064768f9d12550f1e15e83c69fff0f241e089629ffb175c258850c9a6f15ac69b44c9820a13227fdc6410d850b1643082c51f093fe6005800310cd2a862318aa0955b1b545564ff791da0f5c4ab8ec11d9a309a7fac92b1eb6337a6fec61b0c52189c4ef8dfd122d36e66dc88689fe70d7c1b0826104be2ff27e4cbed02aa105409480b51556) (ReplayFast.packedGroup 6 0x1ec6610808901f6078c3d8870d0d361d1c2c38b29106720cc2768f0696532ba43388735072a31f23d8c7b1065e256c4b0812b205920ce2be8587203a3c1a3d8c08900322a340958a0d15d61cdc50583d50c3624f43d3895a8df31d746338019141e25f4095876f0f4a1eac5308a3910e60d7422c871b04aa18642fc8ccf1441060e37c81828f4f08c45cc46f99666162c38787470612351c6e88c210af6246c20287a703aa119c29f86ed09fa140a2bdcc210e1e162c6a38b330a520ffc71984fd0ace0e5c39b45618f4e27820c1cb6d01121d746e88a211d1a1a440c185610daa1c045dd862110d221d4424877f0bfe0d643b74183939627d407d81e30032060c2b0cc9313c1060e3808bbb10d221d4530877f0305149e68785388307149c0ad408983062c4c0c186f90202018404487250a0a05345908b271a0a0cc43e787d7146a094c3be886b082e158465c875f0e361b3c5048aeb09da2a5c7328a128ac3053428281830df202245908b271a0a1f5c3be84170f9e1f94198873302021c9400c875f13d61b3c6108671071a3aac0bb8f4e8307060c37c808916be21d453d88291a0a1cdc39988f11b9208c468d42a386621b3c1c5838d05461e543d888330af6158460f418381122c840c186f916761f5c51a877d10d604040308bb716511b3e39087230d9d2ca639987110a0a05346108bd7152e109c5fb85870e8e1a6c35486ab165211a42d28043091a155a5fbc6710cb62a1c0098009002212a438d84390842109430d88091e8a21325ebc7330ce2308438888b11e0e4094627858703f21daa5dbc7110a52162c3a387330ca63084594800b0006003471a84a89677341472f4b2d979a282253bc56f1f61060e37c808900322a0c53b81828693186438d41838032060c3af8bf7179a25da0c1c70f16421ccc610867106923dc427e85910ace1a7c3a5818308092a0e4778fcd146e2d7a53bc505029a1cdc5908733150630843388a770dca2cb42c38567034a01e2596ccef179a3c1a53bc733164230843388a77069207c42c38b2d1c9d2a0e3878b330b162a0c0e58b2d8e8e0c242024967865e0cc44b34a778e662c8461086710692161c53b4a838e1e162c53bca770e8d1be637c8ae08f0313f42c88a828df323b404486f90e221ccc4498c210ce233642c38b290e8d1be604488ed00322524590894b066e1ccc4498d23184219c466c858716521d1c7b886f90e1a256c4b0878117dd2ca634f86ab146216aa550c6711d552a1e3388cda94731c2c6f1491b8396101241cc62715f63b3a044c75d120e3d244b188390e220404030814d01121f143e787d7146a2306129877d10d61c6c460871b0c3222fc48d89e109c22d1451887a7141e13b454b84270b5615f42c7852b015a1164517c06f0919246e3888bbb0c4e288450e869b150d0226196833113260fec044902a9073258c030801912fa3f345e68a35141e21ac387871b0c3220e4460c2c9124d20e645f8dd114422eec4f084e10f4e2d1451847a789c2162c7a346559072160a302c961179a25ea293c055009e3fca207c0af00bd10360e1858288133f3c50543f587f60dca1f3cddd12350b2e33e863b0d790b2631686230c5227845108a1d1c461a6c5be8eb8854b139c2be85870e8a14b412988690e36186452090270d79048e3208a4080f3347c2ab85a880e740cc792401988121d5c3ae8123144a0a9437086db0de2287c3d3897f0ebe0fd43ab8123054a1e9c4bf875d144a1bc450f89650dc20f8c32d8019081a1a0c3388681128e01e474740198eae1d740918a25054a1cc432d89650f4e25fc08082c909da14a403986050de2287c36d86e113f20f8c0a689090caa26541f38d050fae1f5451a87ab0efa1f24435840f081a149c5df8d0d0e3600642e98f9d0596251a32acec107460e8432a8e531d1e0dec3468d8c8f4f048c3ab8965059204ac77742c78662307a152c2c90eae1d740918a2507c62594152819903c6408c206897f145e2a8432d86830cf619c4340894707b6287c747833f00f308c42ae882900f21f5c3ea89290f56295c3b78b57058d0a960918757059213b437f8965020218144e7875d144a27e446089091542196c51783d707b226544a383e71a0a0cc43eb87d5146a1eac3be87c910d6103c2938155177e343438d87a7024a11c41524a2f8eae1d74091873714490b26091875714221d7451283e305922ca43708965145e0eac1e083bf075a24244a3899519063b047e58e8e945f048c3ab875d144a259408080610de2287c37087170ebe286451c83f582461d5c3ae8a2514321ce4091875712ca04043ae8a2507c60fd448481e3145e20a46828231132a0f544a34a2f92ca01840a687d7146a1eac43581550e36047c51743f582021d5c3ae8123144a0f8c4ab83d9132a251c682833104621f5c5cc87ab081e18a430d815512520b1e511811f1f2501e608087570246273c4fc88c1044601e416388291b2a0bbc3eb80530f560fd2594c75f02461d5c4b2810100c2284450c8a3915431d5c091875d0e662892517c3e906f613845178ea094731d5c3ae8123144a1a04065c6710196196c33d8a1f1922278c3138ab30873189c38d8a391d9d0b26091875714221d74512897f05921b843788bd712ca287c5db875702460f944ca875d144a0f8c21c83ab07820efc59683a11212)) (q (ReplayFast.packedGroup 6 0x53400f857d0e8e1a6c510861b0e3621d403c877f1e05079e7de8962803f22cc09584ed003214b46d287e1106220ac12981e706760ce43bf87e3148e21a40ab835d152e342c38d801f0eca11c4141841a82431b6c3a587490afa1a4436d86e104a6212429681210bfd0b0e5058bcd12f1096e694828904b635ea06dc75d01121b7400c82c306d601843af8a170de2284c2ca869b15d2036c4bb83fb164e341451a886b0e3618643138cb313b5036e36d86dd1f9a317c3e7892114c218dc06d8aca8b2b0dac030875f058602243ae8a170de2284c45a89bf0202285474485950c363cdc38d80af10ea21ac53d8a471f421f1441482350462380449f8f9d180d16560308a1512ee186c5198fcc8ac302b459b8e5c86d72b84161c75d01121b6c00c858b1ba23a343a582c50d221a7c0ea811f008a02b4057836b02022d4c161856107f616544c88d050fae1eac0aa81db0ed5165608080610c361c6c434887510d6212453d877f148e10647d087c51052055c11a8e008ac300640808b5300c21a7c056897b2032186c541871b174e1dba161c58b1ba20b1408f86db0e96149c1fd85610de20b0c4c7876f0fa234122b0c1011442264c68287d7146a1eac43581551776076c2b0452792fa1bc44bc436b92c6258437886fd12be186c38d88750efe1dbc80c88ec858b1b7c36d852685873a3434f858b120622e4518876b1e6d0846542871a8337066c4bb41bf8c0a28320cdcb2d12b9064607d8e46830713945da4089830606443f8875f146a02240cd8ae907f62634682895c8113060c04481910fe61ea43b7875f116a21b47a4821112ee1a6c701870102561c6c504861901a23dc465f8b770d7e3b6455041918112060c7a480fb03c6006420a830b0ebe26fc4f588b503221c440cd8ae90d3610046278747101602bc2be89db15d61ccc50986830d022a842168627127e3dc43bb830f141208cc10f84ed0dfe35ec6d241918112078c3af81831e9203ec0c889770e1a1a6c38087470afa1ccc3408aa11ee2407c504419b9e92066c3f9875f10da285437e8594833702247a480fb03c6006420a875f13d6285437e836b0cb61a0c33d893f142600ec187861b0e3621d4435877f0f66291c561876f02b62d5c71582c3058a06fc0cd436b8e663d22108c18303221fc451a875f12ee3f344ae41918112060c7a481e3003210543af8f2d142a25dc39989eb01f6078c32d86830cf624fc509803b061e186c38d887510d61dfc5238ac30ede056c71581270589060e10881830e2202240cc8c2103221a6c3a38587205217e20c8c0890332060c108819118421c440f180190a0a05347b4836b09ce297c2fc8e4f0e6e1ccc3418a4a8bf31c44281833f1b5e2bbc1ed436b83220adc05181fd00f230842c382c9a05212a20c8cc210e22162c5998d470322140c008801300121bb41b58b1083232ccc1fd840303210846044875d117e060c38880fb03c600642fc8a0f0dfe0adc04f84e7059208447bc8c6113c22874140c62715663842108c0190112078c0c187110eba17e450786ff117e0adc04f82c909ce13b407d81990a0a2884234821113261be414086451546186436187450f61191607d875d141e139c00c81e30dfe027c16482810f4a13b42b685770f621d1432286c3082a186476a87f28f63139c5078505029a1d1c03c85a50d52031c2ab848d084e2a5c4138a7b1a5d191605786ff139627d445e8587054a279c75981290c8a3a544a247a58cb619f425b8685143a25142d9861b0076301449389e10c8228ba140c4e70eba283c37f89f5117a03ec0f180190a0a053465886c10c321a443a2871b154621a443a886b0ada15dc42487f50efe291c2d284150ede056c54b8557024a007c3208c030502249a164c8bf06162ddc20a89270fe60b2476a46f981121d7445f82b709ce17e450786ff0e2203ec0f1874b12c615f468283310f9e1f5c51a8c1304a61df4435804b1f822a5c38d89e1084e186424642b78e22313c79a4211941e22fc388814d1ae60fec19f8e4f0e921d2c79a89e70d3e15f46d2811f1ebe084414a82690f8e0adc1f089c08bf302243ae88bf0e2206642c58b331ba23cdc6a3840307f617e40c889e68bf31d7451086fd01f617e432d867d192628744f085b30c3610b42eb8843087117e63ae84e71442162c07d8c930ed6278423380c1177612f443a886b084e1dfc523876f0a22047c275853e8a4f149c29f419189fa37442c58c930ace119c0a18190890714fc24184668307060c0448c670df230843d885f912ea20cc4bd8ae90e1a1a6c7018747080a161c18087a519dd20ce4b7808901f6078c00c8aeb0e6625e432d86830c3624b438d803b10ea21ac3fa877f148e2b0c20a876f02b62a5c1878129058917e604481e318ce1be461080fb0bf22ba4386869b1c061d1c2028587060220cc3d2c67118f917e6044801911120cdc4c8898b02561dbc3d287ab14c228e4439835d0bf21c6a444c08901f6078c00c8a8d024e04ac4f4898b141a2bac3998a0b0cb61a0c30d893d0e362224434887510d629843fa877f148e2b0c1af841502b638ac17382c494bf1a5c3388b850d821864185871b14be10523d8c08903c6319c37c80fb00321ec44b7897509da2bac39b873312f20f5432d892d129208c441480b10fae1de43d5877d0fe61444594c4351f91) (ReplayFast.packedGroup 6 0x7c3ab89650202018400c814d12fe0e047e6832f0f9e1de451a8c1314c21fcc435804b1596105438d8255061632ba065ca1912ca01843788a1f11863e744a3823110521f3c51a825310d61c6c30c86290c36189c4948a2313c630d42708a310b56357c2be8bcd1b8a25fc22c8b7281131d5c00f8f3c80bf007c00c87570eba28944b28101011224240f1805f12522aac577894680bf007c3ab80891212078c065897f12ca01843af8a1902021d7451288c313f200645758a1f00f2278c270864115f2251c11888290fae1de451a87ab0efa1fcc435871b0c36288c02f80db94222ca454b4089803e1d5c4b280610ebe2864080875d144a273c4fc819916423e745758089132a251c59d8a1f14220cc43eb8a7b046213b43be8b99177e1b3c2e586d881971d5c00f896500c21d7c50c875d144a040400c8bcd1422022661080cb0e6501e6313871b10d6291c561883880bf18d4270854708c6359c780849105ae00ac20f401f81fe01e4030875f003e022436d86dd0246017c0908a150d362ba43a383fb0afa2c9c6828a750f9e096c4ed405f82461d7407f84ed00f201843af8101003e036c0448505029a04840cd840308020fec0df80af03be34141988a750f9e1f5c51a8b0b04a61df44358cb9082e2a5c38d85cb0c52174c6998d2b0d9e1e2402f8d9483bf022400f807901fe048c090819b080610041fd81bf0a0a172437b810100c2036c36d814d11322644478869b03f21d1c59d8cb70b0e1f5c51a85570efa21ac711868117ed06fe15b8c3f0016000c0068047117629d461888088337048404480790a0a048c2e486f70eba018408080ff11661d7c00f80db0db61b8400c8757029a32243a58f3515d2261c2be80af138e27c40f181df120a3e744a1823110521f3c3eb87e504a61df41518b4f1322047c25a4121811201e428281230b921bdc07f84ed00c2007c30d85b30e3621a443a812114f60fec68288991cbd048e3ae875f0112048c50986f1142d048e3ae807900c2007c04486db0a0a048c0df86f1033622e450d83fb189e1a6c4c784e70e8e34142c38a35150e21ac1a486bc837f1b6c45f86f714420adc317869b09ce1d1c35e85871d71048e07f80790202018400f80db011217d423481230de222e415b84e703360fec4c78d050fae28d43be886b152e1c6c5dd84270c32188c4ee848d00de248a0cdc089003e1bc445c82b709ce027c07f80790ebe036c36d86e1029a393c3a48987150e1a5c0ed81e307d23dac4818e5319e64052091c0db0bea11a43ae80ff09da01e40808061003e022436d88bf056e048c1fd89931a0a0b1c32287cf0fae28d446089068247022400f875d117e0adc273809f00f2141437b80ff09da040403080db0db61b840a68e4f0e961d2475c857d0d2e0fa44f3811f1ca633cc6d281db03c6405448340ff80f201843af80db141222c400f8089056e1d7450786f1141603fc38d861b0c4e18a450689d9123e1a6c09140ff81b602243ae8a0f0de2282c03c875f141222c400f82b7015e26ec0808757029a21d44358a7b0efe291c3e288291a0a3e8411a898b1c020fec67a84b480f31d7c4ae81bf0b92066c37f801f01b6022436d86dd0a0a053403c89610d361d1c3a4857d080203fc07d889311da0adc5188339196e1c6c2ab886904b73d141298e0481ff1b6c34d87470afa172437f86dd11260adc19c871b10d221ac1298a471b8a384422c8f4512a501e60df819b0dfe13b400f80db011200643ab8505029a186c2d9871b10d221d44358253109204843fa8cb9115e10041fd825b01f603fc449894f129623b415b8a31015e01e42be8b4f029e0a0c175841485072b0c2d9861b0dfe13b40948d7b0eea1e446aa885d0e421c8c3fb8693086617fc1008a9e84b7007c044819b0dfe13b40df861b0b661c6c434812107f6036c12988af197221ac52388750f861dfc3fa88490a0a05346858a971c2210d4449895312960adc057828303b6104c03c857d0e8a2d3c091815304b62432141ca471a1616cc276801902aa105409482eb0eea35ec6958d54837f02243ae81e68337036c4ad401f81b6319c044819b0eba006400f8283179a225c29386dd054a1c6c30c861b0c4e18a40df896d121e380c6228f60854b0a9400c808901b6066c00f8283179a225c3ae8527029a0e04080887510d629ec52387c510523e847088967033e085448783fd07fe395a152c0db18ce02240cd875d0032007c1418bcd112e149c0a6838102021b6c3a5874915d23cd42be869112f611bc30d85b312da1c6c4348875109229ec2ff8fa104aa30cc48742838112036c0cd801f0eba319c00c8975141e3f3437887cf146a0b0c530886b15961c6c12a861b0c4e283461889d883371d7c00c819a803f036c044875d03ce17244ad84ed18ce1b6c00c814d003e224c1c0894902560a0c15289610d361d1c2be852d0fc2094c19b886912961c6c59b83398c32290459742a58256224c30d871b10d229841298bef06ba24e46f0833704aa24344a9894b18662cda141c0190e963fdc2be894b066e1f8200fc4ed18ce006445f897d02562f7400f80ff0506288434d8e030e8e15f415287e10ac20cdc4c94283825622fc4e589f5117a006430d871b10d221d453082530efe2fbc1ae89391fa2378419b82610f0a264c7df8b37081e056200fc12b0a0a))) (q (q (ReplayFast.packedGroup 6 0x25340df823f041608f410285f305a20eac01980eb042a30244d2800f138e044c1f0854f134e1ccc32d8b571352273c6a286e509ee3a124e7c89d00e22c540f981651fcd271e4a689a707560184075811903520d5451a886b18ea2a6c4cd49718e36189c4cd41bf8066218c0df897115d609424b8c1bf129a03ac16883ab042a0d5451a886b0faa295c07185f300c2091416a83d5134e26041988839133625c44d28755135a1c6c30d89a90d3637b24b8c54d0a3a109c56e8639157106fe4a680eb05a20eac10a8355146a21ac087806113560f843ad824505a626940df89a68be70b441d5894d00c200cc07582150dea1bcc4d389ab0be60944169875b06aa269451a886b037f06fc62d45f392e21bd44d386f30dba253407585f3116125c616883ab129a0184075821506aa28dc4e742d1929a018401980eb042a0b4437a86f312e2093412789cf10ea29ec4e38354939f1bd44d3896d122525c616886f31356316c16886f313561bd44d386dd129a018401980eb042a17cc4318251021e0af478d875b06aa269451a886b155e06fa2f9c9ab042a081411e89311e3e19941aa87d514ae2d5c4b842d18be60b44019824f049a244c4d38abd138325344e089c79e3630e469d49c1929a0184075821506aa28d4435896c937f03ac4ddc355136328d4435898780c225b6314871a85a325342f989a7006603ac10a8987135a0b444988251040a082c5a58f1f06aa1f5452b896c8fc3186430d88af13510b464c389ad129a17cc4d3806101d6085419282d106aa28d443581bf134a1d6c55e89aa837f06fc38d861b1a9a1f824c3c7371f2125b64b68971935225be31b88ae92db2d5c32d86650e6a26aa457c70d1e5517ce4a6803301d608544578245047e24c443180e3021e23cc1e58355146a21ac03088b3134a1cdc4d58c5b037e1c6c2f987e091671d6c6d089aa915f36844598913115e259c4d585f38be627324b3c4410dd213e46b28b950cde335a2f9c54d0be5230627c89cc915f2534030899b0c5a22bc43a871a915f2534075821514f60d546d088ae9167253403080eb042a186438d887514f60d5439b88ae91633e444d642d1929a00cc11e886301be03840878f1b18fe0e9c168873a915f25340198f1b1e3e043c1208862911315046e0485b8936129c347484d96ae196c3328ab51355210e2768d210a5604b4651483b822e043c431476b8b0e1daa41cc627173120ce1348ea8906318f47dc48178e221d223f8c7110c6e2dc23f0c99b08ca188431389a91882269a3e6c061085a189c38d877710d603dc0838ac301fe25c23d8cc290c891ea631b8c288edf1c343b747a59d3a05c23c4c9a71262089c489476f8d36185a37cc26f1ec51b3e1f287cc8c8b213430d883a829307240a446058cca00ea2f1c5e30ddd17e631e82a08ba707ec5a445958dfe116c31086008b2708ac14541bb83763cc22b7c6fd042221ba2b4c4c510b61a4a293c54d09c22e2c2348f5089bb0cdc1f28bee837f1c3c0df8c931ba2119a25ac75d140911c63889013144d106e33e86c4882f1bac1a18b870945104e1388bdb0dd6184a208c6771f5d103e1a38d8a87d30d0c64c43e7867e0fec58f83d31e5d0f263208ade876711a4678436b81f229321a4c4471fe10ce61388f0885af08fc14c42c7823e2d4a161cc411ba21192152c2311bdd0a8e1008760852b3bcc38784f70a423fa46db8f2108cd06fe2a08d74803f408452640198eae006400f8965077e251c1e089091f3a3062039c2351c2d006600f801900e62fc47be41ad8b2637fa072c3e7083501ce00c8073003e3e7455b40198eae006419f801f07560fec644814d037e0a8c59c833f07f60e8c388874b0aca074c54880ad1766039414a87c68033007c2088019003e06fc58983c115c10066039801f037e0a8c14183ab00322af415283c1035a23ba152c01f00e606fc1418ff4835b40040d68101151d0a8e1418be712550a0e1e283bf11d906fe039801f0ebe3e7412d86df037e24fc1df895c837f0eac4ab81df1d9a1a040df812284b70eac39b41bf877e3362039c01f00e63c6c4b1801f079223b20d6c11f025623fc6e881be80e7007c03983b281ff15bc2b4850b2021032e38d876717dd02264d885f080e73d240a680890706007c1d58073067e0fec58f83a32066394a039cced003e0f0c45f810100323ba40398411019603fc507407399da01cc00f40899e92007c67683c3117e3c7c1d58089067e0fec59c8c83114e3b046bf8a310012021c26e4089803e33b41e188bf1e3e040403083ab003214140a68ee90702096c1fe8b3701121c6c30c8a410e8a4062044c8bf166e0ffc1fe814d10d221d45308a7b0b8e2b2c5698a0f04aa08542c58f0b194e06b4044811a84b733b400f8ee900e7040400c841101fe01ca0efc5871d5906fe2c582c4835b02b451883230359066e0da80c10361048e3388cd281ff04ac54740cb966e0ff42c59018811306146c98f9507fa205a031c4fd0b2214e202fc063048600e200fc757003e017c04486f112ca287c08080db019624a206dc0610c5228cc7d040cb8eae007c02f808912ca01843af8a190de2287c09089e309c20064065890903c604044fc80ff0c822be44a3823110521f5c3bc8a350f561df43f9886b0e36186c5118f1501b504860308627085a1c6c5a6886a81ff) (ReplayFast.packedGroup 6 0x151c56746a18bca388c62d468b8b7a18ec0808b950a4e109c54b89a30e26118c7048cd70a8e2dfa293c5e90bde19fc10a8f1f10510b7e64a899b09c2273a161ca8f134e268437a82c3146a21ac52f86190c5a266c2a6896713990b0e4d08131151e269c4d582c312623c7c111852706aa03ac345899b0c5a297c43a87c305bd1a2e2208c0a85bf088c5cb832d17fe25a413e814d070601641438255052a316a161c9ab058603ac41d8bf918722602161ca8f134e19fc37a813104fa0b7c29382150586210421384411352266c537805914be21cc3db847708b6268c27b8e5085bf19fc44e83d3151622a40f88a31191e0ab416f808d034623dc58142c38dea149437484f90d1626d2077c0ef1fa504c64d58a8f11a22aac1118229043223442cd882105862c544d4862311a2166c41089310d42260438e833100c2066444d899713361d4454289a308b61c6c434887514c2094c4248a7b17f2035c3ce876509da3f0462387a110ae29b40e181310b722ebc12e86930c050b0e4d38b150586316a555caab0c5a2ae44cd4ab3956634ea55cc59b10422c52555ca8f134e26ac62d859b1042018458a8eb71336268c2328c410e3626a443a845b14f6149c5558ab39e3e1a8661c86a115152aae030871b10ea29ec4348849069a38bc36a89690bfa2aa63888f66951f18a41158a8f130234ec54dc33117312a3e4d5875b134a1d444d6822b0c522a6c54780eb14be21d453d83550e563b7254dc89d03ee07c40fc88d10ac20adc386870f12d226a44d18e9104112a3e4d58a8b12623c7c546c66517512a2e1e98c39036e06c4046818510c52a163a88eb713592a0e0388639053922a61e98c39107607e46ab42e198723e5445482e110c529d62de8bc094d701c42a2837d0e2e04fc7128ad9155205c252fc0610e35296627e853516fe16445a444b98aca2f8213fc0310972115a059c12b02020cbc030881d104e29841298a7b0efe171c1b18c4706a2055c0aa836505e2379400e80b314d6026c22d87bd04fd134603083310e3e29b209cc4ff027214ea02bc05715161e44268876500a211e2215c4f509e62e842158fac94a306240da9009011a2742513c36306be07040994443888610f47214a2180c21bfc4ad4a0d877e3e0a2f9c5f31261282648989a90076269a1d9c12b1d2d009e2a686f3156a308433882d1004e3eaa168c4a900260024008841f08461472013c0eb0a9a1bcc39b84e10b5e308455a867114120eac341865b0b4a073457584f90b0e14744618a1f128e109c168897f12ca08c419783530faa295c2ee85df0b661864511862912522ddc361869d14e2009a168c6f30a9a13e428e8427156a1a0c27085a50b0e251c5758a1f11863c442c280eb0e6e16bc610867114120eac32d896504620b44494862906aa296470642d18a9a13842d785a5039a1904168837d004e0eca168c64116ee2afc0bf807105a20942504c6f3035214847d586ed0dca140a13fc27f1f4927c61d5834d06aa0cc407c898107ae23ca345c68b0cee335a4f5c749060219624e3c69b1cf11f862be8de88be719e47d94527930234ec52843f18b16351a12ccc9318b508264b4899b0e02226c4cb8529025609644d089eb129a1f844d3863b0dea11044b3820906c6298443483f1134a153429380df0a45082631d844104ba17cc4d4820913591f8609587010c5208ac426871b01de03f4434886b14c2094c561836304ae09743b287fd08be14bc36985d91e0a176a1f8c75b135614a43aa871b135a188c78b89a884b3266c4b487011136265c3f089a509c2271c4d583f1134e273c12c89eb865e25324e7c71b0ea226b43118c51135219bc33e870d0d362df466b45f384aa09744d485bd115d0fc6276812b0e02226c4cb86290e3621a44358a6104a6212476d88810a5e15f41f882591af21ff43f4845f12723a940e282f50e820fca12cc12b09da21a4129852f110221d43bf8a6106c62fbc12b825d04b20714595845f00a6377c3fe43f182560cdc1f88bef135a0f8c2f9874c938f2534080884d1383269c59a8ae6909b1c043148a3317f51f864b4875b135625346da8dad075636844d3460b8c4a3f1a2f9c6910d363a944d4440f966e15843a581d307450fd63e782531b890f7e0958253147236fc6eb853085ab2b341a942d389ca1b0a168c00f02310b3e1aa834d01d61b5478c402789c2009c08c8a9b15ee33c400780cd018e29043058b7a852b1c441fa424f866208c41da834c849b0184465424b8e220dcc6198c4e84170f8c1fd8c6912d1081e1ca83010569037e01982d10be606fc06f89a7049a093c16a89130e66270206fc20701bd082668e8f90840f1d4457589aa81bf0b4401980df021a044c431824107c208162e48b351569037e4d680eb05a20eac4a6821506aa1f3c53085f30066227446880df021e069c4318241040e082457589ab07ba289c1d4896907c60cbc5f7875b134626942a0829481bf26b407582d10756253410a81bf12260d543e78a610be600cc08c800f04960b4c16782d50e66037c4a6889d13560f7c3ad8a27134a103c4b483e3166e31a42738c61135106fe16883ab129a03ac10a81bf047e08f44d38931040a0d543ea8a57109a18dc4d44205929a06fc11f89a70416081416883ab01d608544e38355146a21ac2cd894d00c22d243f0871a938f)) (q (ReplayFast.packedGroup 6 0x22d439e80450e0208c41528a3510d6009c442804318ea228a021c04900863f62013c00300160034023883d07820114197875f116a0294051809d003220e454e80271145011e00680030016011c1b246a1820208c456944a98cde1af2023c897058e1dac44780470d4212a40228701001a000c00588bb117e1ce478987370cb621f408d86f1112622e411880b1162e228a023c00d0006002c46183d7008e218a461c2c70ed7011400680030016260c35084a901d61c041ab80a50146218c20288930eae30444178a3515d62ba443586450e351a8602280a5014602740068003001607dc7fc886300321d5c3ae876b153a22fc4478b4b1e26009c57583ab1306228c45c8893066e1a82254c0a3013a000c00584a9093a129c45d88bf1d16024c0db81af07ae065a45dc75d113912a62548897913a1dae3ae8f9d117d12a60228357014a028c00680030016223c254898310c610143ab875d075e20bc45f8aeb15d222e432288930b5b08c4717457b8e1a1a6c5be45718446188c71744a9913a1d7445f8f8b12ae1a0425443038ad63fb2164ccf9016a0a1a162c05919490ade3878780808b225c02287110589011600680030016011400a875f10c50116006800b00060c0c43e8897058e0adc4318019110a20bc0228385013a224c19889c505921b843788e751172222c314840784562e62164c893001a002c001830310fa225c16382b710c60064442882f008a0e1404e8c21080e39d444582c916fa2bac399869b1172196c77b80dc880f3084203800b0dda40a4254858716fa159c3998b510d5607dc2d544079c9e1d2434b84a886070034001800b06060d9600a875f11390c0e16386f3008a0e1400680030016218c3ab882f004e1ccc39b8aeb184219c422984a909d2161c72784f90ace069c5a842c7913a011e3ae88be808b225c051809d014a30fc02280471ebe0b1646182b7801a002c001875710c5037606e89a883bf1d243a581df06060e841d283471521077e007834515220e8a06ec0dd0b5a077c4a183d519bd077e0ef82b70ae2285455a86f3080e153c39e802715d60b143728d44858b101c2b88a151176308433889cd1c810ade2b88a1512c20efc5018757144616b44c88905020a0adc4bd8365166615ec2c582c507c60b1a15bc9610ae228544c88905020a101c45d82b7067e0fec6b981fb0ed639045b58b191436277c6fe8f6c932328a44ab436592c211a42b88a15080e01847c78a3510d60d9438d45ad880e15c450a89910b5a0af44e786db0e6627ec501873707b628a632d84070ae228544b080610cf62c5c50d89df046202c24fdc6db1c263f124e7c9cf0ae228544fd89df132216b415e8407162e0f6c39c49fb92c226442d68ae7143608c41d683311071273e2038571142a22ec33886811c82077c4e6c58716fa1a7c3558a710b5516b63ab8a23128625847ce8683120a2ad45018105182228d44358571142a1a0c203896100c222ec38d8619139a29c44e785ad0d8a1384233836595d60d9450d45ad880e15c450a88bb064a323c3598a6f0b1e154c2d649cf8c321afc35e832509c229ba4e6c31f1d69259e080806118ea0484216886b148e402c21c48e3879e15e45624407935203744d489670de6238c4b089cd10ea29ec203899116421cdc48283d515d603e44a18a0d143527363ab89cc880f25844718c0d16b224147ce8aeb080d27362b88a1512c201840138aeb13be31d450d49679406238c00c89a8924b15447ba48a980e6203a453c54b18990ee619883b90699103e37086db081d215e3138e291071208619886a1846220e2345c0671ccd0b5e13482d68b0313dc2a285208a4f0cc41c8451781fa400a170c3fb067e1c441eb8f570e963b04170813f17862f8a203c9430462286a1efc63b16790d963148627124a3f6c4ef42e183a6165a0dec12710ea1dfc434825314c205541b281bd14510b7e3878748811313e428b80888587196c4fd425986fa0d041348fd71ce9082e1be81370686358473a4209811a3fba0efc757144506ce337867d0011022637a86e909f60224211418f83ca3b5a098c6fd0c42116c1ef40c98192253202bc62d0dfe097422d8d810b2a30bc30185810daa16ec2dc8eed06c60bd4096805681c71c346de40c99e962a3c4d38061135604c4161810105be21d453d877f17f22604064899b1792076c07189311e3e403a071c89d07a630e454580e310c6023412481b30302339a071c3d3068e061407181b30122021c7ca81df1c623b041d388a70b12101a064c131058604044d58061151e269c16f887514f62fe44c0886b148e21a4530889d09c218ec34589a90412063c29386e30dd216fc3a889ad1926077c105846919ae3cd4246867d019232c20c7c10113562fe44c08427087e111454b8bbf13461b5c3e2835107563c7c10a8c390cfe218c0c782e084131a2c09882c3020226ac0308a8f134e0b7c43a8a7b17f226044358a470412109c2f285e7087e2a5c5df89a30dae1f141d58f1f1e1a0b82104c2590c761384235810100c20b7c43a8a7b17f226043bf827d029a0e0c4d1846904121234025885702ad1a2e54789a708d604c416181011356018416f887514f62fe44c0886b148e09f40a683830b7a1a2c3508821134608244548f4518b522a603082df10d2094c22c8c4710af047c58f8c5a9043) (q (ReplayFast.packedGroup 6 0x1ccc33cc65b17510b8650b80d105c21a0c23f8b3e85c30b8455a447f8c2e255a170c6f30cb619ec50982e1167e24fc11883bf0ed61c4c39b8add07b62b344e2885713b50b8649f867b142608c43408aa109f2196c1df86f31e2626345ac87d514ae0b847f584e9084e1d5c5d485dd1432189c2d889db08fe1ea2170c26b0b8a25bc59f42cf94f62b0c16740d1942e034449082e10d1a19e432d89ff00c2371c50c86830cf624fc509869d046226345d480b10c36276c3b58713159a2b744e24679942e034449082e10d1a27fc4d2801911be0f041d683bf1202263449f8c391b6219e2346c73900c226946e38a190f0e255c39986f11426186c38d8875099629ec1188c1115da24fa170c0d1124227fc50b810512021a345e289ff020a240403089a51b8e286400c88df127e1ccc36d86f11426255c30d8a3304620efc5ac82a5131a0b844bb495781461844595480b8c32186c30b8b2a8d1b27fc082890101d603444908dc71432285c33d8a13101626341eb86810e6e0f5c7668eab0312066c0014679942e0f5c33c868d14a23aaa405c69d0d0624fa34ec65b13fe01846e38a190462093c05887cf0faa276c1298a5716ae183c30b80a30ed61c4c3a38add0afa202c182846708b2371434e40d1942e27fc068810512022c9c4c683d71b4209f44d28a13197e08ac4ab865b0d0624fc596c3bf17512c9e13e89a506620eb45758a13197e101a344c0a31655034650b80d10456088c509893f0de21a2439940d193fe26946e38a190032237c50b80d110ea29ec1a88c1109920d54196898d12020eac1df8b27127d03460308dc71432034438d4b2b8e921d1c35f8f3303b22b3417d8acf0809034613e8623197e028c06888c2899721d453d84ca96530f2c7c14a3186fa09c45184b27987236c46168b07159a06041d082ad01592c666d38b17827602b258ac3b706a52c4e6ad81070839201e22d8707188e201c43041c184a621246a4405d84ba0cbc030836318d207045cd849f05d202d402e440f801e0ac461c8f9a8007000c207408980060222528c00314a1110e00184428497000c1254b1180063f82586c003176115860018560882f000c20b4b0780064022245c00309152c0e0018fe89603000c8064a9980062a6257bc0031fcd2bc60018e5682ff000c0bf4a5b8006296a577c0031e391c66001871895d3000c58048d58006235230ac0030c2925ee001897a95c7000c79b48b5800622d2570c0031721202e001880a95bf000c6be4add80062dda49ac0031269274600189d091ef000c47b441f8006107a212c0030849128e00184a295a3000c56844238006108a531c00314c52b260018ac8959f000c6274acd80062cda562c00316192af60018c8e9573000c5c64aab80062c0a056c00301592a76082857909da307a444c6f311112a3e22e8d1093df0f2c4f74821876a2082545c3b506622a16111862d173120f62a18534894b03e46d1449980c2217a00ac003094612642528a8310ce20f43af8014907b1bcc41e4a838eba21dc3d8c01910fa1bcc3d8483d8a9e0b423d8c00310be0184212842110c6006443e8a83107a260c6088a3510d61d5c38d882f0c322bac3d8483d8006218c00c887d029a20f40cc811911a920f6431801910fa3c4c41e4a83800603ac46a4a2f8c8213945174a758c221824538c271058d21fe07c8779879e2932382c579020a0f3c2bd83530fae1de43be887f0beb3004397457b8da21b5c38240dd8af60372170c5f505c1271e4e380dc8f531ea406e46f98df20372537ca7501b9038e07180dc941317d4504476f8ede0372518ca8301b91fc63f880dc92df25bc06e48af915e0372241c5f50905104e20980dc86730ce406e4a2d99760372514ce2101b9288e5c080dc94373e4c06e4a1599a20372501ce8701b918ce31980dc8e331c6406e49fb95e203724efc5f517c5275658380dc939f17d47b440d181a203724e6c5f51e5127167bc80dc935337b406e499193aa03724bdcf6501b925867bd80dc92872b8c06e49159c460372482cf4501b9230e78b80dc917f374406e48bb8bea3c8a45cccc101b922d675e80dc85ff17d417f48a39d5e037244ecb5b01b9225e6cf80dc9127393406e46a78bea1a9a405c80b01b9223e65980dc9117383c06e48859c12037243cce0701b9210642080dc8ed72ba406e47159a3a0372389ce0301b91c3662080dc8d3b357406e469b9a82037234ac91501b9191661a80dc8c8717d4537463998c6037231bcc2901b909de13b80dc84df09bc06e426b84d6037213ac27501b9118e23180dc8c6b1a7406e462f8d2a0372303c60701b917162e280dc84e309c406e46178e1a0372309c71301b9184631b80dc8c1f18e406e460d8bea190a304c71501b9170e31a80dc8b7b17d443c42798bea09e213dc5f504f511a630b80dc88cf184406e43658c1e0372163c61301b9029630680dc81471a6c06e409d8c120372024c5c301b9011e2de80dc808b17d423440438bea119a013ca2d01b9003631780dc8007000c163400b865e28fc1188ed280072274006800300161d5c4178893001a002c0018863008a2bac45c8047107a0f040138c5f1115009e001800b001a011c41e88630782011457588b90e020124013880d0d061ccc55a86dd10fa1ea47c786451465009e001800b001a011c41e83c10ebe) (ReplayFast.packedGroup 6 0x18843ab8a0712b201845d986910d3e1a5c575873314021b6c36f85b3176a2edc26189fd1783168422d8db8976f1d2c48d858e976b1304273807d015a13142b381d10e952ece3ae8a050d062ec43af83250eae281c36084c10e661b7436d87470e92131426d807d1a7a10125d8c75d140a2bac4c4891d0c4625641d68331080e28025d7c13b02d52eb60fc80ac974f131449f4ba195e6224a5b9c6110ed624fc38984c5167a2b745b94b9785f60bdc7e186a2851721d443587c31586363c1454431846610c42ed4b9588ca02925c8c69f01592e3620184db0e952e2e1928bb4970f130c29a4b83814626a25c0c5470b152dfe55e86c096fb1a047cc4b7b84622ffa5bbc4e109212dce26084e7015a01f434c86710d7d2dc627380d096cb097402c82c50c16331c112830d0626284a5adc4e70d812226320888896a31c3c261874a967f01bc14d4b3d89b61d1456e86c296730f3c00f419b8312066a59bc757134116662b2859896671bd47628f58924b1d44772483d89ee184c231883d0b862492589c4ab0cd9222e5898a070de6222c4848b6516422d2c4a3899507562bac1118331143e18a45cc488b80c22c4c5038b33146a21ac64a871b13c618643118629143e110433d888a966703e45898a070de627bc6069007128e3b2c4ca4b13803226b2580c4cb0e3512a631784a8927f185c49f466b94ba1dc206ec0dd0cd5204606e881095df0374589405d81ba017202bc0dd00ad10ae06e842a8167037405940ff81ba03fa522c0dd14891e3e06e878e8d4b0374352441d81ba107252ac0dd14a92b5606e8ce4953b03746ea4a4181ba2e823f5c0dd0fd51e6606e8798892f037424b476381ba1d8a3fbc0dd0fed205606e88148eeb03743ba479581ba1e523c8c0dd0f21026e06e809a901f0374407477181ba1dc211cc0dd0471284e06e8bfc93ff040456a871a93f313042c449f58662262408288f093db1d5c66b49e981f62f2c38d49e58daa0d6430049558d5a25521bbc7c30efe014c0ab815b023e02e45f9837693a7158c37745fb84a6298438084ed025629b429785fb06c526ce46480191261269626185490a69267655c858a81bb03744fa875d1339255626d874c81c713dc07180471425249627082c70b0a118c44284430911246627b8d82922b13042c548d98b1a033c2c548bf8e1e130c6a348a58b16138433d86ab1a8a1b943a3488989c21b12421c4c319091fb6248848f0966002206ec0dd12a91f3626187468e2b18d436147098e16210a352c7091fe518963848ea280a301443e645af8e0e2cf22d5c3cf13fd0b1631282c48b5300fc6dd45a7879e2a721a4c49b069116962a889248b471c1c5a345a18e0e2ee22b7c61d0add11c61fd84708b3f027c58044d98a962692165c4d905950a961df82a48a7b18f429e459b8aa23d0a2aac59b0aa9156e2cd855a8ab3166c2ac44c78b36131a2ccc59b0b31165e2cd859681a3169c068458f8b5603422c6c5a901a1162e2d280d08b1316bc06841fb83f603420f8c1f101a107ce0f980d08b0b161406845878b4203422a0c54101a115262a480d08a8f151c06845538aa603422a7c59f01a115362d180d089cf139c06844e389c60342270c4e101a114ae2c680d089b7163c06844d78b120342262c58701a1130e2c580d08983136c06844bf89ae03420fbc1f701a107e60fc80d0892b153c06842c78a9a034206ec05113a613144ce8b3301a21d5c4fc891501ba19c434082c687e318bc5c142c78026004400487ec827b184c23182c680a32ccc0688051123211ac2628611166e27e40518a41117e1194233826f0e2602b2028c46b098a130425f80610c5a2d4c46c8b5b08f21c6c239805110d2109c129813d13ca10b465c89ed07e2034438a8b3e87e3131438a84c5167222fc4fc413d80c21c6c4348253084e26cc24a88a5098613042828b3301a2153c09e83f10a5627d436b84f50d4a08ac10c8b508d4b2bbc5cc43f18de6130c260854f111227a47ae851c827b13144f484f7166e27e42c5813d027e298a09ec9e909ee184c2c58a63027a03741f886a51c652d6e03087b710e632525a9c62d00b211e47bf871a96a336cc21d4b4d90f633fc7524b498c462e6259fc75b13e92cf65a38c4b17712bbe1e1899c898b13142d98aef13d913160308aef13da186c10884c496770f2c51f4b398ea227d259bc75713392cce3af899c95df26743ae8aeb13e9131626084c50bf922a661c8aef160519ae454866a965f003c003811896570c8c18e80ac8337066c55581b0964f04dc58f4aed8c823962552cbad05b927ce1a189f29543011c1ef45f58f1a291c1e885790be92046408828900a61dc254cc5c504d625ba535c5d70b6216cc3d44a1986fa0ce44bd807108c9285e19f8294924b110437a80711532249411f8247008a2b4427b810d0a45284e71b844693ff04142bc8c1e93b7170421245078a0e1cba4e2c3cd0cca002a4aec00d008e22ba28ac6f5088235dc28a852481a33d04068895c934b118c09c498d8dd217c24bbc67b1081255e552871a927f028c3a349218c22119a024c0490c5e1962068c0d11349240653580431c49237e19883b706990b8623282c681a3034450b82e1156a196c341867b127e284c65f8c6b16591a763888e7885c3034450b82e11c3624fc1df86f315d6284c118861b0d1b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x67c31e8b3c833f03ac0858c1115fe263a042c37d133602141a18137033e24dc4a987570ebe1d7404e89e10e2239d4341832509ce0dd436087450ba9067e04281370686266c25d837d086e27743ab89e30e220dd44a9819f176910de4cd85c9068609f43ab89e31cea2a4c3ae875f06522784273867b0d890dbe18e8e0a84b30d0473a408593362dcc0428809170e08e61a08259065239d2042cb731336254c13e8a4915262e1c4cd8437126e0c9404283ab07820f0c47c89e10d061332042c99b06fa019c21b8937064a0a5c13686fd09761c6c43a8a7b1782276412a85b310d221242ff869110d62b0c129827d093e275c08a8b9b022a27643488937002e16cc4d788a1023e04ec1b780ad010a00e42138e190bae1934110865b195a15f429684f509e608e455a89e0893f09b424f811f06de34fc5a7449f93360df424f4bc193360df4480813f13ae127e6d38b1f11f2396c4c244378e22005c4cd88a109761bf41be8bb5065a0ccc19a819f133e0dd44ec811f178208c41df8ba90e36199c43a886b086e29ec561849e97831c6c43482531a4215f42ea4bb584620efc5cc4b739336254c52484bb042a0a345da8809048624dc1df82d713c62dcc1968b98976b08544cd84bb068208f449b83bf170e2dce1be871106e6067c5cc4a4992a6266c25d86fd06fa2f0452480eb176a2dcc56e8325027624dc1df871b0eae21d44f18a7b15ea0cb41a74b7385422c3c5b94bb586fa266c5da8bc180d60ca41508b0f10121d7c4dec32903f6139c4de4a4993360df45248bc1027607cc0b58bb580ce2ed25e0c99b06fa2b74056826d1cde2ed640483411cea2e1e3ab89e28c63019c73544bb86fa1864310861b1336277415c8b8709762024123868b06522b7409d863102d61d7c0f94631822a18c401a87570bda1d7c4f181b309ae2ece567874a8977188430d89dd06fa18645c38b05133600141a181370eae278c57a8e7515ba2ec4085875f03f612ea5d8c16b0ebe07ea5cdc1710ebe12525c3c06b00ce0ae440483431cea278c16bc75713350ae61be834104d208fc64e82d705ee2b74192813b1cf60dc436d83f91d8a0ae24dec02f13792dce0198808962b0cc458a4b4182e61d542a446e38c7a257a318c6db0dc618c2596c0710aa605ca318c6311d3d2c26502811510ed2bfe44c88f0859f21d4167886a951f150427b870f170d145631f8514945b07ec0f980ac884713ec21149958e1e15245a8874711b226542c64a1f857a0f6a4fdc7330db627363a3874b132b2b3c566830912350b0e161873292ff2984634430f862a0c3c3b8426b87820daa09ec5c504d604f2494c1cb015922d654382a5024522ae2c7858d09c2155a445c4950b1921e6163882f89c21622064c0c911e51fe6118866510ad12ee273806b01a61b1425d809488a3130422847b18256049c3b88a130ffe2a3a05fc0c5017e12323bbc4331489191e0308c0e8bbb17744d6461f89c207dc2a985888bbb02744b2457781f20f3c0308579103d15a622d85b3085a21a4435887304a6212456187b71f82311c43785fd016e070c179864d0ad115b632084e109251476453813f0ba62b1a137c26f161112d6333865f096913c6313842d0bae3b3c2ef8d4b0da616dc01080f50a1a1dcc2b68577102913be308827110f1040e5238ac30a1a144c27784f10206142425ac21f1489122e5238ac31ad1050609b810b1ac205040564023804a008c1aa44078222042c417409d8eba2894750840712521d74512875f013a281c00c88e7096a278c2a9848a896b1d7c3ae8a25080e24a404e8a0700c2189c216871b10ea21ac53d8ac3093e251c3418f9d0e7224241ea81051822226224fc231077e3862245ca0709c219040388af90926251c21382310b1207cc2e981f715ba02b448486c3020a18d430d8776813b1bcc39b87330756196c34086830ce2251c747823109f22ea430c861b0c4e278c27082c70b1616247d58f110a3a135c07581a9084e2b741aa83db0d861f5431a8a57015a17747a985b1013a28b2203c75d144a101c1158ea0880f1d74512861f09163a84030871b10ea29ec5ac899510d62b0c3ae8a2516ae191c32d84c9080d122e3af875d144a187c24f897f1116239c5758609143e08ac25a8a3515863bfc4ca833f0c8e132450384950915191e3ae8a2512120f5c7ce8739128e196c596448b8de61fe43998a7309f21a04338848a896b12d430fc6291d41127e24f8a35096b21ac52f449f865e1d745128fa3128e1a0c7ce890915fe101e55a8a06816b196c4ac8973080e28143b48b4d0c8e02d2203c9590e4a19747b780b58c3e2564115897304ba0cbc50389cd11562d3443d8b410d221f3c3ea83e305ea0b7c530877b0d2627f41b18b9b093e217409780b50ee90d9e4d0898906ce101a241c8b5026e27ea203c75f096a25641d68331080e1d5c503440792b2185c0518b730e8e247426188c314023bc4203436792b226241d683310eba28141b3893b15d6280430d87a686cf2ec43ab8a070eba28143af83250d062ecc38883670d821d242738ace86cf281c3888683064a222402189d712b20184348869f0d2e2bac3998a010dbe16cc5da8af9176e27f45718b510986120c04f858f028604fc1b3836f018e236c4198ca70f612ede3108bc097671d74502868317621d7c192888913ae) (ReplayFast.packedGroup 6 0xe408a89a1022223cc019806701d6265c44d8069029a09f40b981db02d22e2456481cb04aa09b413882a1015a010c30c80af0ba607ec5ea8b1f0ae613ac4c0850f104e1d6c3d989ab033a050c0bd80e882d304fc1be899f12c21bb40218bd4819f0df403388a70072152c0198717027e033c4cf86ed0a7207340bf40cf86fa2b245764081804e00e4075894d00c2265c44d80690e2e04fc1be834317b213fc1f4810b021a095413888f3134205a403888a70a9614740ed8ac7159204e458f80af03f6033c22c89810ae606544d3861b0b661804427884b14f61ecc5238b1514ee08c411a82210101065631f82a10926179c2f14169804e253401c810d1342042c479837d17b209c413682550e2e0fa427f80d5132e226c09f814d04fa266c0218bd50a7e15240b481d9015a12ec057875b135603a40a1c9a70de20df459a8755160a1cd452589ac81d301842168bd30b66207441188490f2e295c2ff8a9f0bae3a4c3268231044201cc3b9876510a620043c28b1300b611d201cc37d0e2e04fc56c803910c60d0c5ec83e91e1e09b4138854b008603a201cc13f06fa019c0b88549007202840538c4308022b5a01cc13f0072050630888b880730df409f8da711e6050419f86ed00ce05c42a289a1129a04142a5854902d601a438b8043097614fc3ad81cd157226ac05680c1028600e41b841438ba61b841be8369194e292c39b4141827e0df403381710a8a26844a681050a9605ac0348717173e267c56382711592174c06084bb163e00e601c863d0d1500e64c083311342266c4d385b3085a0b5410a8231007224c40cf844e81d30df47878549027e13fc0a080e9028607442b28599163e0652034c0690e2e04fc1be894d041626045e18b1f1d060fe44d680ad00d6174c5a0420b80d20df438b813f15b20e141da8c7f1262127c70e886280d30df438b813f15b201a41c283ad1d4e2adc24f8e1d10bd01a61be8717027e2b64034894b156e30dc24f8e1d130501a61be813f163e01a41e081938eae2592034c71706fa04fc5e183f91d0602b40358b1f0ba605ac592837d0e2e04fc56c8757080d017e4768bc71ac1009e4d1802700be0efc4ad405f9346009c034898b00be24f4725862b0c2901a61d6895a80bf009c40489a306fa0d0413482950826262c1d7893c804f202438889a306fa01a4505805f084e009c007834104d2096414a898b032616cc30d807f042a2ef44ad4193804e0d04134880906fa1c4473d8a18804f017c404871106fa009c4f9825916220a7414b871106521ac45678748804f009c02f842700d2282c4d182710b66064c19f895b131608c430d8bbc8327017c105841f0062202412c8271004e0af473a82390fe20a444ad88091346064c3d388ff03ee139c0694239901239d404f805f04162c441be817e8417017c034880906fa00141a18137164e082c73a8af500d608e424d8195051a0c740bf8454863b043454a428d80d200140138251857a0942013c05f00d22024388837d127a009c1a18b2713e639d40358323047212dc259819f051a1b1211cc00508a6389c22b419f893a12dc0458aa4804f017c588893d101209641be8325004e2bb42fc405f90121c441be831d0c221904247893d0472017c146824313e6216202fc8090472256c404873d13460df40cf819304b2216447f836f0c56023402f836c8bf3202411c83250e7a268c1be875d141e256c341819f0326096442c88ff06de296c1ec8dca847308f411c448f863a19040348a0b0c22186440489a306fa1d7c247834104d208e414a821513162a6c4ad448f93b220244d1848f12b6064c71c88ff13fa18ac24a851e891f08c44ad441390120df438889f304b239d473d8ca710662162105c20b10110c76404873d13460df4247831d1cea027c03584130fe220cc73685f88fe3202473a80690fe2202473a809f15ba01ac1be8abe8fe301ac04f837d15ba0a844de87a78ebe268a209c8091cea027c50c431d891e1194404871106fa1bac1a1834110b20c74736893d0f4e29c218ec343068221644ad848f08ca202438889a306fa2b3c20987a7127a18c418e836d135d1e9e0348a0b091e276430e895b065a1e9a247c80906fa123c73a824b145e0114138448f80e220244d186eb0fe201144f1848e80d301a44d188090e22120e0388483008a2ba44f1c75f0aa501a6404871106fa01a4007834104d208fc12c807e80d3119450188090e7a268c03485f990b2067c4ad420b8c56082a034c5f9101239d44ad84651406268c0c988ff0c7a01a21b6c37d163101a637086eb06fa1a2c03482f906da369a2fcc24700ce0df419485f8935f064c47f484386521a2a404c9a30eae28423a2c06b015914b61be8e8309e71b6c37285208327010c0c9875f08e315244214193897611c439e819f078212ec37e84f301d604144fe871b10ea29ec1a682150ebe09640cc837d092a387c0c944718dfa0df419686d50662262c14a8255155208442ff425980ce01ac12c885883271d7c3ae8495141e3eac5a58ab50472064c341847107b513ce37e8be48403094c37e81c11b7e14bc17985a90dae08045cc44cd85e616a20cfc343033e39d404e449f86860df45cf84ff04da050221bc59510de16ec3b0419f826e0d0c042837d00d602743888b2706ea2ec43af81fb1776139c43a8a7b0b1e)) (q (ReplayFast.packedGroup 6 0x251c3aa849502e6098a1b7c6f30e66196c09184e9084e29aa1b6c57d0b5d0da61b48aeb033d0da64a0862708d6067c2a2817f125a1c0437985811b82246407584b712561c6c43a8a7b149a0eac39d433b82fe24b42a08495127a04c446441618e1e0582178ca61065e04ac5f781310c8e0bc4132431d8036008414340ab867602aa16fc5690b410a8e185828884231c04311821105431c043118a7c853b18b4689429589ce163a146c4af095611ea03dc34100f507ce030852501d62f920e7c1cf156905fe498892b02fe1d743ab875f013a2514146893b03e62ad4497865b199a048c77b8ba6851b26cc498892b0eba25143af817f04fa0184575894118d618a414689370c3e23ac148c71b146e1322146c17f128218a4495827d18d624c43ab809d0e22018471c871b138e21d44978a7b1dfd08e612a8cb504e108062a08dc082ff05fc4d9893b040224ac4988239128a07ce3ab875f013a2ad438883fb03e5098e0918ab4849717f430082f304c508f607785a9066637aa0bfc201067e242c1be817f128208f4134824b051a251c5938e7510862032146c7571261092e485817f0c7a250211ec90b04020df419f823d126105fe485837d04020cfc498824b126e0a34138817e851b24c4146821280470d3470c8dd306660cd40118f04851b242c0138529008a092c49b80710b920df4100833f1cea39c404f80288497242c013837d04020cfc498824b0ade095411e424b86fa0cfc12542598ade13345db424b84e208f614a82138eae251a100c90b126224ac030888d125e2adc100893b0eae26cc4a380270a5208f4109893708ca189c38d85690671084e4d9802712560cc42768b0b00c224cc446807104261c6c5cc886910ea21ac10a822114f6291c5618a311faa16cc3b98a6d0e461c8440a84331ff908f6100893b121626cc013852912621d5c4a387111282120c4a082011276242c4d980270a5224ac497833112622adc499888d126e119450184bb0b422e644348875109229ec6088fd5020e082a11cc75d1261084e30d8081065228a2105c2a3086d08064958931033e1d5c3af809d16962ad438883db024613143a38c3b0d5606942c741f38e96073e2628122833f24c40cec75d12890656270858a827b183c09e417f8eae092c4a3417b81663be20b9c4f91a8905a6256872e82c739cc58f41618a822a2206ec65d0cc603720a1c1cf0acd050626b858e8053190456e8af1015a00a455f413b89d2216a074c64101d100a6272802881a713142c740cf915e028c2e180a988ca11a202fc06b00ce01c4030802706fa1cf43888e75159e02044f986e10dda2b7c1b884bb010a047c0af81630b42116c29188691bb6017a040c2710c12009c294837d1cea2b3c37583710df22c5a02fc0610e3621d453d886904a6009c1be835704fa26dc50387111cea2b3c054834106e226247b9887d023e304400b80d7040100b63af80cf03f601ac04f805f01021d5c4b28711004e2564276895f0a520df450c8add09ce011438385b301a609fc51789530c3a116c09d802d02d6047c2978807105a196c3cd87ac805b009c1be80eb02c200b46ec8ad910be09544f9413b83f61622067c75712ca1c443af8acf0e921d2c26d8b9081031d7c04080cf02ba04ec27384950b1104ee0408115021a217c1a0813a819f05040408115021a217c1a081130ebe12541be80cf02e639d40f98965015a20cc58e875307b62d2c4b1414181020454086885f068201ac09dce75032502063af849506fa02040358141015a04ec0f9816e8283020403380710ebe125402f837d04da050c0a0816910be13ec4f986db0a4105a60538b2b04da0d0411e82ab04262b6c6b8414380ce01c424a837d03ee05bc28f8f8d08a606bc296849b1755050604080670286259402f875f02821d444b1414384da0df43888e7113e63f7a0a0c06700e21254379851f0a5a114c1ed84b70e7502063af849506fa05c470f8175026e07dc0fd80ad0102217c1a088331cea25943a989630de614843728e831f8902061be875f092a05c409b800701022c4428f408186fa1d7c24a8e1f02ea07ec056826d15ba0a5a034cd0d1a0e1fdc6f3405f80be091c03380050b921d7c1be86e300d2020409d81f302d600d40c985ed0806255202fc75700bd03a6038855316ed017e3af837d12ca03a4134885f068604dc57a8e7500d607ec02f819909ce2b745828141012a034a0a0c5c90dc62b7420d40e986fa259438885c913e6217c371837d068208fc71f8e7480d30df4034408186fa2b74034c2b90d16217a01cc3890da20e3a013c03900d2009c38b813f06fa15240408ebf173e09b413880cf158e02b459681d900863212067c06b03f605ca040c0270a9201a438b813f06fa39245c481fb06d22b1a034c0270e2e04fc1be899f0dda00e42a48ebf0a72392429581fb188500e63af802706fa1c5c09f8ad9129a00e40408863022200cc08a88f31342033c4cd80690a92050425d80e90eb6267c1b889ab0dd609540a18afd134d050e0308bd30b66207442485ff0d221d5416f89ac81d3009c01c837d0e2e04fc56c808110c60444034854900ce1d6c4d58143004e01a42a4803901d60df438b813f15b2020443181151342253403080cf0976266c08888f3085a2b02034c02706fa1c5c09f8ad90102218c067899b129a) (ReplayFast.packedGroup 6 0x108223ac01911c1115e46e801913f90916122800284f72c3c13d44559d92243a215c553058e10aa228ca2d01a1113e3798dc10e1e130c53c847d0b1510de676894c886331dc001441d8e0e116c12988491ada3f02078c0f10aea1072215c9590032232a209c671184d101e55e88ac87f33b2c00143b387fa0e821d8c7c700050ebe17d8748872b29940014159981a2f3a05dc8730f6e21d43bf805508f202ec0ac436b8dfa0dac11980e286d71bf4071836b109221a42d0438f89aa206c3e0436b88b6189c1b580b70f6e21cc2d0436b90de116c31386fd0b6617f4179821f0ebe1c6c22d85b30dfa189c434886b10e6094c4248ac30f6e01042fe85d708e63ea43338a4106d61e3a125c45b0dfa17f434889490496205c0578ace871316cc434884900821d5c2b443858a8229e21b7c6270861092e37e845b0bfa0bcc020824b0b521ef427a809b06d714bc0e18b4686d30bd47da41038cce197c5238627085a34d4081433b8c2e1a2218cc1f117590bae16f899b09c2018438d86231286249216fc061192909d6270845084c7037c292417182de3a6c0b840a98b8a09d4304869b0151084e43a886b14f62b0c64d41ad8006074c4d08213133606b455a82c704c63eac60e4263835a06a443c41ad929a0eac3798755135a2bac39989a70cb608c40d6883b175218a430d8a99122506b63aa89ad0de61ccc60e84f9035a253457589a70462018413184e91f56109c242896d01c6244c56e863884c70f5c4c0894d0de621d453d82630aa22aec60e426386620eac529891311a2093c4f889a7042a1452109cb4b1341083e3e18ac30d29074e0e989a083e7307455a41d380062d2c4a683d7130220844e041cf8e2e01ea0dec2310bbd06e663a886b148e040421c419f8afe1c220a5c4fb09ee052a0cec56503a6165a0cbcaaf0c821afa0bfc6d30855000e0018930828f1bd44c681f2826713dc2a0852082470b1c460409787d60d82031c5d710c216c43d440038ebe1d743ab8945128e000c49d81cf156a19c403140038eba25143af8097125e1d5c4a3817f125a24cc44689b3026623ac00183ab1eb63e3c3eb87d50efa295c5758941028e196c09184f1098a24dc2a98194828f1d744a287570ebe251c04b892f136604cc47580031eb605fc49683ab1f1e2bac4a08a3510d61c040a381970145051e3ae89450eae251c3af8097125e26cc09988eb00063d6c0bf892d07563e3c5758941146a21ac380880b0e35046634b8659072a1d22001c097125e1d7c3ae89450eae251c4d98737023207ec001413387ae051a04bc13302fe24b404b875d128a0f9419b87010fde29841af82550ebe1d5c4a38617127e130c26280cf02463d52099c17f125a025c3ae89450fe621b43808133032f186c38d4133928233345734097833a1d7c04b40e1800a065a04bc21301c22bac4a08097024619c426281331276018e03188a5058e24da099c93f0c361cf40bf892d0e0222344d98995127a011438d88690ad2298449b86cf01d2242a04bcaeb12821cf40bf892d07ca0cdc1c287011266223439c8ab5075624ec49583db003226cc30f89371f0e189c62f8d9d0e362e644858869046a0884039847f14c221243b687cb0b6615a417583610f460c6404b813281c305fc49683e5066e0e143808933111a1d744a2875f0eae251c070893b003226cc0cf83ab082a076c5758941037a048c49583db0c3e24dc7c3862718be367438d8b99121621a411a822108fe29843b6856906c21e8c0dc8132837b251c5758941136605fc4968701111a1314069893f132a138430d893d05be24da0cfc17f125a1d744a28757128e038449d89b30ebe0f941c28147198610540ed811982321cda0a3c73703ee046639c86db0246131406986ab0e8d03860bf892d07ca03841d8875f082a076c0f181cf11162322070c6f302fe24b41f288eb0ebe1cdc1d58f97082a076c575887901c224da071c61b1be62a7a031c17f125a067c464870100c6250463a887514f61bcc08c892f01c61cda08cc06312560386379817f125a067c4648701128231d443a8a7b10d229845a58733075624c4526875f09ba03ac45a893d0a823eaa031c0e100c61bd40bf892d033e2324235870115d625143ad8201127a11943868bb901cf04c44344063888e018c070c0e1128d038e1d58f5b06d63722070c75115d62512031c4f9089a109c37a817f125a067c46480e301d6146c07381bd0dde03844e8892f125604640d6814700c624f41d98930837b13e40bf892d033e23242358701008e1704021880d1b6e38c449e857d0256116c6b18bb881cf05fc49687011266223430b870f0c4224f4095845b1b0e097c130820f10d221d443981bd04a61dfc3db852f02ae02dc27a804f0cd5038e22686f51576038c0738617041e0cec434420f82fe24b43808bb881cf05fc496819f11921bd455d8541127a13e4262856708d61194380820f101a24d4073892f0dde0cdc131804714c221a45dc420f8dea05fc496819f11921c042e086ef065a083c1318a6110d232545dc88971215098e0bf892d17de0f8c3a540e389f2113437a817f033e11ac2ac85910e1e159c3c0804301c6039c406820f12b9096e3708d6e833f067c379825b1256067c235836908ca05fc496870115d625043138c5f0e36242c43a886b14f62b0c52680eb06de))) (q (q (ReplayFast.packedGroup 6 0x21a4424860308b627744af87010e3621d453d87390c3e0eac7c78902829f16cc10840bd817a1ce426f83ab169a256a05ec65b0cf61a0c1ca8a0a81730c7402e40578ebe015a055c04b0545015e02b83ab116602e202bc0b909f621a442482a10b7216ec36986d50b6209743118a6114d200f4380841910e61edc4358a4710ea29ec1298487013605344a68a4d14a60d34055831d042a1d943b987a1144e015c3ad8efd017a27841ef863b140a17b456a8c8a817b30944cd40b989f621a44248ea50ebe269a04dc6230e021c6c1838169017a121c0b0825d0c461c04434887510e62984424877f0f6e3bec53484190542180c515803d023e049c2d885bb08b2139417481e908ba11ac02c82c516ca085405c8efd0136134c2138ca9136a17c42ad86df0de214ec507409b85d2049c01e877f029e07ac04d40b990d2212412e862314c229a41838701083205a430188751df60a842dd8a2b0d9a21cc3db886b0f1a05842e480b882d309743118701025613fc3ed8a68817b188c380871b060e0c5c0b085c904ba188c380886910ea21ac4398a6110921e343db8efb14d21064150860314561b342dd80b98c4609743e1803d09ca0ba4093877f017211743fe88010eca1dd4026831d1a7102e61748127007a1f0c3bf825d0c460b145b280b9029e026c2058bc88173016405c80bd179211ec18e877318561fec3dc823b02020d2c21d84af02d1026e04d831a862f058457581610a2a0c5c507846b00862a3c51286230e021c6c4348a61109228ac1f689aa8a2b0c1c28a8a05003226aa28acaeb02c1121e311870115c90c5e57589e11de6283a0b0c16110d213ea0b0c307062e0974311870106ae29844248a2b14d23a94301811f02561164505848700323aec0b08a0089f7188c27d43178c461c0438d825d0c461c04434887514c221243bf87c31df628ac534841905423a94301803d0256049c2dd84e505d207a422e8515062e269a0f4c7fd10021d943ba831d03d11456424825d14c229a47528a2b0efe053c0f589a689ff212443484fb8e021c6a27ac4c3032913963058d151b31053e3e18151029e0c746a182e91425124e2498b4d0eba269a249c3c30e56121c41f8cfd134d121e42483ad9d4a269a183c3ad09e9083650b8e7902c60c1c1068278845b041c11643ad91a21d7c19c40638b66018a19cc02511ce1d5c468424d8de62de202dc513148e31ca012caeb11c2016c32d86810d0619c40018533098a24fc2d980250dfa186c1188c6c80c7218420e883e80b72bac470824d0e7a2ad439c833b11b60eac46586fd0c360ce427088d700b623342d68063000621d47ce8a7b1f1e231219ccaeb11c2093419d87330c361bf446586db0e722ad439e86c5090e2b7426d874b1592163a126c73d0c322bac12686710d2e3b3445f8ab50e66237436e86db0dfe19646a3874911960c0426d8487015a2b745ad424d849a1b6c38887330e6e233419c88d0849b2bac30c83ad127e1d1c3a586fd0d621a7c35486af156a1ce42c788db004a0eac18c871b049a231443a88cd14f63e3a1d6caeb0c321cf42be84c3098a136c46e85330dfe1a0455a873911b613b446583ad01461ac424388890b5e235a243c3ab11b631e45cc80630662132c467810507ae23121d6c4c10e921b045bf8ac905f62b742c4832b0aae121c0618d9080c7239c1d6806311ad0eb65dd847f192a231a031c8e709c2250c38d861b00c50ce63ab88e70ebe19c434085330cf6238434180030cb60eac262893f0016232a146c4930a8e0112126c3fb119e0934444805b11ad093646888cb075a0cc44638c791691016e46584e511ca016c031caeb11c1016e27288e50672188402d842d11b62ad45a5865b0d060eac5d482310005016e2e484e511ca23443af846b0672010c310873d049a220c46984fb00061a0c55a88db1c722eec63c8235044208ac43588730ad2291c56187b711ba356c0318ae300e61d9405788190f0a016c23d828d09a913ee235804304620dac71c88dd151e236a19cc33909eb2394272c75d11a10ce638889c7119e11ac12688d109ea230c23288e10672189c46384e50e3513d63af84b489cb21d453d8eff119513766328002896b130c49f44b38b86223a228c6710d0227b2209c30b06221b141f7c67f00050f6e1f78a610fca2b2c17680388497282c4ad897518be247a10fc6f3058e39fa012c025129903d607a84b483271bf45f5413189c21142012c75f004a04c40c9875d12c6087c30d8aeb12bd087e3ae89630ebe12b2098c7570eba1d7c4b28963095a1bf438d4025895a2bac4af861b0b66253c434886b04a6212456183db12b21bcc55a865b0d06104c5ab85d7000613140128427044e087c4528201085612544ad895311961654098824a87b712b4575895f0c361bf439e88910032232c1ed84e112a615a44ad84ab898626521edc01911962bac4af84ad0dfa1cf42558a2d03ee1a7c25986db0e661cdc341841307b613141fe874c89671d1c3a484c51592104c36044ad8c2e24fc38980a30986131451088c30826257c23f880b121a1c6c43a87c30e661b7406782551b3602b427386c116fe0c2c68080028957186c4b288910b1e1624261842b12b615a44a9449f805a2522247c12b02ad1216276812b19922fba241c6dd0db60d92120c241000511e600980090022) (ReplayFast.packedGroup 6 0x1ef404c88ef04e20df402f808081331f94530833100c20f941af826501320f6c176817d0e460e2a15fc8f100d21cdc36e86e10de223b44818061066223cc00c8757118a24245af886910ea298453d8eff049e2d644748215057e23bc1f2835f04aa25ba15fc27106fa39d402fc05f057e0a5a1c3c7211371095e36687230eee176a101c86b158621a46818257070e080a141c2550b7a2b2c1f183a080d301a41d588f316c2241c1418379858a1ce2034c8f30ebe23b41bc8b61120e01a45af887514f60cbc2388903147e12fc162851a897f12fc36f86db08e2240c30d88f316be1d5c4848019118a1bf444388f9008615a44d288fe897f01a45af887514f60cbc2388903147e2d84483873316c20b14483447196c22bac483437996c2241c479806916be21a453088e90c461b3c47888ed1c5e15c41ea896a80d323b4479875f00d1086610c8333173101a64798b5f10ea29ec43482530eae242447787110032231437e88f5110e01a4474862306f223e4021847111fe13b462985af083a311c0e186d50b762d541a7437991e61d5c484857f003223142a9859706f202b4271858886f31c4420086a30e9613141bc84bf0b11165e3888a2d080239722bfc711171901a6479875711de006446280270a52011407488f300322314477802709da24245af886b148e21a412987110dfa23d444388f918a612ec2d7841d188e070c2dd85b916aa01a22b7c4c506f1125e336849710a904962c4858f0b0a155a076c12501da055220dc4c1083515ae53d8ac30045146e14388888a2b14544934097825e025a248c6650e0902d64ac8973065e02d477a448991ca00645024065892212240328e6289630b1455a438f91ae00644eb429595921b0205bc7470e961a7c56683190529018e30e842d0b66116c28d841d00c612c440180b7071e11ca13dc27b053d05ee276817a8ab704ac66e454581f22ce229ec3311de9149e19880610fca29b432885268a47004c291453b8c7a3b12065c701019514ce0308c748a5b25a44b98019119911d623a8a008a470044004851c8a2b25f428a88e48a3b2a0c433451b89da16cc216841d1f3d14565078e9113c10bee18082fb03e511d623a89a6880f066c2694003880e000a15ec631000504ee15e813a80530af401441ad857a06b20e9c2bd03a513fe793800289f72dfc00144e59716000a26fcf770005134e73e8002895f2e0c001440f881e000a255cb2b0005124e64080028113022400144879146000a242c9a900050826104800283bf0af40ef4207857a081a22eca51000510ee15e8ede883320c40014413857a1e22208cb0d0005102e761800287e7104400143ed8a7a000a1f3c3e700050f261e4800287c32c1c00143df9d32000a1eecf9d00050f6615e865687ab3e2400143d38c66000a1ddc2bd156d0eb67ca8002872b0af478f434b9322000a195cc3900050c9e7598002864b32340014323857a33a218fcabd00050c76616800286372be40014087810e000a157c2af00050aae1558002859b0b340014317864e000a189c31f0005025615e809485670acc001430d8cee000a183c2bd0d1d0236046800285630ac400142f587b2000a049c2bd01250ba615e832a856b0af415a42dd85ba000a048c0910005022e045800285b70b6c00142e385c6000a16cc67300050b263428002858b1a0c00142c187aa000a121c243000509261248002857f0c8c0014287864a000a112c3d30005085e15e83e083770af41ee41278e1e1f32029c0531a4d0136380825d0c461c6c4348a611df621d43e1877f1092094c02b81bb024e0a1c1648d51009a1ec449c83631af20afa093c25d1df6089410b87650ffa049c776835d0c0204ac22e4127842e097477d82250eca0bd415f8363024e284c1898810857f0bd43f487fd00321b5419b860108ba22043a081c507e506ee12e8059058a2d943058cc7044a24e4189830d14ba06ec3b842ad885a2ac2151c5b3176d0a862768701090a17ec6fd88690bee1c6a144c06114663032073c0e70b4103661a6821d045e0d3c38e838b071a0a9c16080d90e5e1e744e4856b0aea203a142c2ad0005084631f85a483e70b64001416992d2009c489414f9152000a05cc1f3135502ae1dd871d066e09745ce87dd0fbe1f9c3c6877b07161cbc16082bf050902761f28b3080af027402b809b82d2259202bc09b00ae12ac055409d8136015c055814f01721d5c255809c8173026c02b80ab134e2bac4d58751095626b2055c0ab1dd602e2055c0b9008a02ac3ae89a283d3138431d86c4815702ac380862304ba07a451d80570136154c2708f51092502ae24382110b6602ac1448a0081571c04311825d03d2015c04d823b000619fc14489d70aa6138431d849101561b12144c7010c460844369832f04ba07a402b809b0b561d7405e423b879a15c205ec8f30c3e266a05cc04500ae026c0a6825d0c461c0405e88bd141e258c0f489e10aa6138405c8a1d0c76124402584871356104c14440b984ba3a94115884f14f61f8c3e180b917f502f605e87570c461c0411d88710e3508ee3cd8aeb075905a63ab894c817b02f40a78ea0817b02f40b48683000619ec32d805701360974311870103d229944ee8a870aa607ae262819482d3053c575816883d3116c6fa85a082d3015c55a809b04ba188c3808a010e36)) (q (ReplayFast.packedGroup 6 0x31c5618daa809f1c9403c80a101a6163c0ed81fb0632013c4d084b101720ad4103404f8002009449f8aeb134e186c2d986fd132e02bc1f1850501f604f41fd852d0e3621a443a8a6110921dfc0aa815b02560a2c4d186910a8e17fc4cd8359009e1a9209ec001004a24fc57589a70c362604144894c81a701e40698019027a0ce2069c07901a604f60fd858e81a701e40698ab506ce25641fd8aeb0b1e1ce44b9847515920eac160813d0b59034e03c80a1127e001c32d867b0d020b1429180d3063200041e2820707f60ad44ac8973001611d215acb4b072e30ea103c367143e2d2a03cc007159a01e41b38b4b156a1254258858f0d02072c0fe81a5035a30ec2914079927e01e400c83390a92273c2a985d5159e2b341f180070e7a2bac2c781db139a2b2448d81f70e86308c36082e500020a2c36182c5078a13b430c80a912f222dc4c783370e3616bc434887514c21fd404b8415062a3dac3ca855d0ca901e65678acd07c624fc0038997113626044b4833715d6269c2d9861b0b1e273456486db0dca1c3c3a18c230d821cdc4d18cd7058a032c2ae8567067206942a9800100f2266a003c6970ce2001c3c3874682330e3c4cd40a9885a0daa003c6970ce20ad436084db172e02b40618ab915ba13ec5c28ab5117e2bac76687330dba1b6c32c87490232081c2028a1f001e001c05484b90c1a06bc30f811a856b136c33884e70e6602b436e86db13d50a2e093828b13b20ad41cd428b824e1414270844b0ce22e144a186c10c3218ec32086fd008a0c2c505891f0b66107426d84fb0646268c22b855305161c6a20ec1270e9a2b2420e80d08897049c225841d0329112e2708127098a3c1c1cc841d8aa6102622b89a2856b131426d812708d6119415a8f0715d61a042608a0b0e661af436084fb0c4e1b744ad830b15ba08c4510891f0c1a2bcc3b742b5824e11ac26d867115d61ccc76686dd0db60eac32c874902320c0405684e71e661b0427d8add056a1834054824a8737049c49f87470db62eec4358ac315d6102439943998d021b044fc8c23075e2ae2148c061124e088c30f829100010e4e264861f0001023e08084ed0af6307a041c345068e020c37088630eba2c8443b408389c6020c04784bf02220e4c4584083811e12fc08886e70eae020c2ee43938dce020e041874a811f044425f839b01060e4c373875f18f61314004808f1caa0e640db439b889e0e4e27f8345067e25341cd84e313561d6c4d5839512d21bb43708199083a112c4d08393098a2492225c49516050e4e4cd8505033e269c0d9863d0725107623580bc87371b84590819908390e4e37086eb0bd2112c3c54083959a0e4c1cd808289ff08940468111097e06da255c003048712ac12181f289e31d7450e44bf83de07dc0fa84e3097e3492271c6e1164113661128285000512fe3738759092315842ee447180c2345a227c7570bb9107606489128817090c205436f921e245c4918913121a0efc0cf40f588b6070203cc6ff0e3621ac5618a47085a13c403c836f01ea176a081c10309e10fa62d9861b0bba1c44708841d10390f6e270863887a71bcc39b8e1515690e2e5d385dc85ff1b4c2e5851085db08c424842bf8bba0afc08282ed130e0bee51b8b2885db1d5c08282ed00c2244c0388b290fae28d43be886b0e36186c3aa80690aa615b45b789a285db08c44cd8627192d0afe2ee875700c20afc51a886b12e2177400087550c3d0afe2ee8755057d01a62a580710c822214309846300d229643f642bf80021d5c1558061029a187c4cd8627057e1c6a169c5b10b6629d215fc42d0c4e226c4cb823110d621cc5238ac30f6e356c7c281bd17a2176c32d81070b621b542db87390eca0eac3c2819f14a61f044b4891308b229d2155c7571f210a4e0828b2884f307dc00042739a7600dc78d4113822600020a7c25f153900de1958225029e2c0c2118117011a082428f8319006e0bea132c6f30d1905d61df8174833f189c2d640698c2601a20bac3cb035a00020b7ca2d02ea05bc0358b16829709cc1558c9c813f13fc000407580ea027c0a5417d8c36028a0b1c8990456237a09ec6190c36139c05186c280e71904169400191e62c94479875f08e2240c03985b30dfa23cc00088fd0eba241c379873302c604f447f84c5114a125416388c511f2039c5db88ef0d221c443a34163951e15042278042827b000447e86f30e6619c4149412f942e0bfc0b183a909ee0fa403d8a9104f21a7c5c9407380e623ca04cc3ef108101ce00088fd0eba241c3af8757156a242434086710ade24fa034c60f00e204f426c8ad080032d8c00088f280bf196c4fb400180d2017c47780010eae24241fd876a80bf2da402f88ff00d22d7425a405f80d201cc02f8b5f10ea29ec434825314c2000447a8b6712121dac49f83e3159a15f40578d21025e23b41978d9714a902060cf8a4480e7240c00083d500be2d7c43a8a7b11da0cbc7d188f280bf2d7c43a8a7b00d223a447988ed065e017c48186f107a60efc1a682151a3629ba02fc8f311d223b45af887514f601a4152875712120b1423f400191da23c4034800112061bc44798b5f10ea29ec5ac821512ed000615f88f106620eac03488f5110e23cc50f80190eae23144848b5f10d221d453d8eff1b2e2d647ea88e9042a088403980010f5e) (q (ReplayFast.packedGroup 6 0x18bc02486bf01a60b3205ccaeb027a19c405c8ab502c21ce2093c0070bba049c3ab8c7f129905861d5812d0a360b04093412d800e177405a861b025904f605c84e1000e17744f686810e721a9c1d586190c822ad409382c1025b2cdc069c5dd016a1d5c0694127800e177405a875713022534489833104562d2205cc0070bba02e44f68681024e2ad459b4127800e177405c89ed0d021304353860d04fa3f743ab80b5024e266a05cc0070bba3f743388ab5016a2cdc3ab80b91336183413e8127929a001c2ee804f07ba000439c8105085a0eac160807913021c7c1448331067220940b440b9800e177405a8fdd00861bec3ab899b085a02e4489894d0456038a05cc0070ce202e418d80d3929a013e2ee86fb009d02e600385dd0ce21bec05c86bf050e2534027c2bf0462013a05cc4e7099e001c2ee842d0b6619c437d86910d32370c056845b134614ac39c873307561b6c36f8535129a15240908338816b1d5c4d3408b84620cbc08083510fa2123a03ec2271c7101e60828a4d146e2eea027c025067100e627085c307e1009638d81010995005624a86f305a1004e11886ff175238a44ff8174800f013c00a8ab5000e2dac2608c2313f21ce401c83990172073455c83ab09861a440518a2d015a1b144e78045004a11d40098f530706018c03c8019011501e639e8367041a02d2031c91300322472009c61908ea04642d989cf0e7a004c44d89a1129a268c2b4853280272edc22b400780f2005455a804f000e335c00980090022148c03e8499083e2a0c21080390afa130c26d8f0715d61ccc7b586db024e305c313806301a5049e27080b900d9034e0038015156a01e403e80090026004424c871b10d62b0c43a8a7b19b21ce41d58aeb1ed61084212847f120a204c60b822b085a3862067c4ed06d902e634f83af0d8100e600a804f007101e600a804f098a00e62c688d913f5005602780070d0201e437e801519ae131445281950b16163446c89a11336133c01c80d2802b01e437e80b90c360b14340867b0cb6013c00380cf007608c438d886b1586049c09680130012004460b801510c221f2096c4c502e6256443085d4824f001c0f58013001200442918813084203a2067c0790dfa196c05c80a98c3602a205cc6810cf6013c0038f6b098a22940ca858b0b1a23640698a0113ba133c01cc0b9159a00e44e640a98dfa37e203cc2c50d02001c30b893f096a131460e8cdb002600240088f070dfe10942108637019e1ea430c8126809f001c02784c3098a2bac03c8681058a307466d80130012004478385230dfe10942108553092a305c5be86270152185c3d480cf024f204c12a8311044e33e203cc04f15d6153c2618ab50e720eac03c80250aae11d44a189cf01160064215836707ae0b0430d800104621c6c07c8ee2811725344d0861b02021c6c265822b0462139448940798e4a013c2618aeb0e6601e423f833b0c321b6c36e80cf04aa136c2a780a309f61b04185808b0ed6154c39c83ab095a08c40308b9919f20cc41b783fb1221022e0f389231442315c67c40798aa6013c39c8ab515d6130c2be80790582022c0938a0113ba13b42d74127809e130c5758ab50aa61ce403c82c101160eac2be812712b2275c31082310b5e1b5c5cc4127809e130c5758ab50e66154c39c80790582022c1eb8001139e05342be806312a6186c11881051601022e50589d912b627f41188e3880f3154c027873907562ad4575854f0b0e131426d84c3000e0d9c03c8a0b13b23c1c145898b12b6188434f8331173202b411582310116247c18f8c4880f32ad41b38553009e2bac2be84ed00f216bc4ee4079956a0d9c02784c3139e154c0a6873907561ccc2be8063130a266c4a9861b06622e6438d823110ea0bd453d8e5b0001018e36d846f08b63f044158d091586018c0108f84809f001c49f804f099e130427384e115d602e403c84950a9217544e780d3159a0d9c01c87470d221aac34f8733015a1b7c0e885671e0e0a8c7b5403987c62bac49f80070db61b943a187330e6e0a2c32d82c50756116c0938979116e270c4c789a7066e188422d80a90aba159c0bb85a110d221cc53087e50f6e0d841af803908e604b412f82a7085e10a452241278b6618742168804815302a47b540d38e961d3436d86ab0e6502e63888bb280f300940278aeb09c2139c260854d127e001c39280d30d22049c3a3874d11561b945668ab50962196c35c86b500f2159c29180b880f32d2c1d5850503a202b41828a1f0702069c0d6821f1cde092c1b780791d221efc4ee40d3809e2bac49f84e10086130400380d3134e335c4cd88bb0b662edc15b89a281a724fc02784e1008613040038523056e013c26080070a462bac27084e70a9a24fc4558b4b156a12c461d84f90cb61aac35c86b50e9a2b340e880ad060a287c1c081a7043e39bc1b7816100f300ec4bc404f800e013c5a8874b0e9a1b9434f807901a602b42c78a2d038e308c2b3852281a7163c0278b510e961d3403c869f0d221c4436d893f03b60c6451680cd018e2bac39987370002009416286a90756006406982c7070209ec1b781611292088c22a8ed681a725644fe852d1c7a007a03cc69f0d221b9436d893f008a273c0038aeb134e268c2c78c230e6616cc30d8cd70cb61aa42b381c70e362edc056886b1336) (ReplayFast.packedGroup 6 0x21e40a4858b157628b426b81bf07022bc2017c01315d6001c2ee86fb016a1d5c4a689a112d200bc15f82c507ba1ce40a080010756266c7c78627146500be00980070bba2bac3ab89691342253444d80b500160ce41c08101109a244c01789a3025605ec4cd81410c820b14118808b1b9a3372017c0070bba00e40098757129a25a419789a10b0a13f406685671e160f740bb89810e3e0ed468c809d1941004e00385dd0eae001c2ee8aeb017202d409086fb129a26844d184ed00260b141ee81410002266c0828124802704844d180b91342253400385dd00722bac05a80650016126c15f83390aae01dc270865b002618640a4861b0c521b0c304891304e2018c26b85650b0e02b42cf8b3f04fe02fc01786071c8a094404a89d3001e1cc408d843a80c7001c2ee803915d602e405a894d13420afc19c8121134601dc32d80130c52186c00580650aae13840a4861908d6040411884ed1136265c37d88ab03b6018c18c800107960a4c5f687cf0fae29ec02582530f561df40768a9705fe109c21a84d1091a260422c833f1b8a026c39f81cb0db202b419980af01c902e6032812115d62ad424a82c70cb60b1419c80b9134e25344d1813d133502e6003844e8137182450d903480cb048401c8aeb000e177400586fb01a6053403286f309f22ad45a5817316f22aec788865b058a138443c84270b1606a426b8b2f03fa09440638757134e25344d182310026038c05c861904e20a6a032c0d3000e177457580b500ca0b1439c814101350196069814d0242001c2ee803915d601dc32d812709c2162c2c4857d09ae057400081fd166e196c09380b50df61d5c4a689a30526004c3e7861904a6381403240778242001c2ee8aeb0e661ce40a0812d0dba119453a807682bb001c2ee8aeb016a034c090800b024e13842c483190eae268c0a480131299052630c861b0e29049e05a812712b227f44eb813d8c4e004a093c0b50df61d5c4a681b91335034e003803915d60ce409e8563024e0f7466580d2824f00e409e8563067204840038aeb0002049c2708589145a050416280d30de629cc1e98abb1e220fdc0ae81651fca128a069c0d30bb90506270800b15d62ad439c81610b861b12093c5dd0df62bac093413d8672048400385dd0df600e4575858d0b1607dc2708001024f05cc05a8757129a26844d1899b020a0a02092c627085a255a090c0390b0a13f438b8121067204fc2a48538824300e42c284fd0ace001c2ee86fb15d603341ee8189024215042a38127016a0d9c1d583bb0e7225344cd865b0371048601c858509fa159c38b858d0b1614d418c81a509c2010c31a82770e721cdc35a86dd06c903360a680390b0a13f42b380cd0b1a071c09240cd800e177457580cd0de602d40008547027a0b1439c809b966e0eac3ab8121013504f609383c507962532093c5470bba02d404d8b370eae0486090899a819b053401c858509fa159c0038aeb0e661cdc32d82c50756287c0c681250a8e0332092c58d11b207f2066c5dd016a026c118885705ad018e0a48e530a02159a027c4e10d85002e00385dd0df62bac0668127016a002c16283dd050e1ce40008063058218a41b3871b0eae03ec43a894d14f62142005c0070bba00e45758127016a03340a6800b027a1ce439b865b0d5a1ae435b86dd0db604942c48547009d04f600385dd00722bac09380b5019a002c1d5844f129a2684090899b017213840a08adc824f033401c8aeb000e17740058ab516960b1435c858f09ae2b7403b40cd801600e45758339019a13e424a88791a89033619c800b000e177401c8aeb016a1d5c4a689a1057e0b141ee8287063e1ccc39c84d70dba1b6c160858f0b1a049c27086bb0d6615245ca400b800e1774575800b0e722d2c16280b5027a033419c413d8072002c39b86df0db61b7400385dd15d62d2c05a87390d6e1ab4162865b027a16142b38ae106420be4031803b06c904f605a804f8eae05344a689a1134608c4009861b0c520d94489825504e2156c296400b9592001c2ee8aeb009e28b40fb831305ee0bf417c8a1f00161254069c0b5019b1d5c4a682bf1341002e1d5803915d6001c2ee800b075215942c584e10d721aec0b98733025a120a005caeb0dd61b9c80d833f0cb61adc05a875706ca25340058968809f00e457580070bba0ce402780cd038e07342c585670d721b7c39940cd95ba0c7c03bc7570171013e1d580cd159200e42c3804f00ee2b740fe80ad0706069417c856706e213f428081488173269c4a689130826261c51b89f080ef2b240e381c90ace1bb43728c9f06e9013e2c380070bba0ce401c8aeb03b61d5c4d3894d12d2317c489828715ba067c0e381f1133630ec00085471c7a007c4d14039800e17742288ab500710126260899d13f100e600385dd166e2bac00385dd0eae253401c8739075627b461184c1016a02e402489130c220c6c362804f04620afc1858add0c4e0ce44cd810113e21f5c3ea877d0f9201dc5df8a971346118c2a3852b1f4d01de21385d100ee12f2024caeb000e17743ab894d0e720eac05a8629130e08ac06984cb17320f7416089f48073001c2ee8aeb016a02e401c8b370eae266c31387390756012430880d3129a244c243822b15362602081ca471586040a024caeb000e177405c8039166e1d5c05a899b0c4e))))) (q (q (q (ReplayFast.packedGroup 6 0x176115805c808301043cc402580c200920b0c3570505054e383838882a31c1c2b4403d807a2d520a7c7210a4d03d638380f482970e5413941498e0e07020a3c707176d050631689e8827b2acc78d4131866e05ca04bc70b012d04a61be816e824b154c09841238d962792090c10511c5046e1a0841680e70ca403940fd8482052a073c345081d038e25d864281b718f415c40cd801a12a205bc61104dd02d6143841881330ca40c140918b7e0332045c60909dd020e09189a080c7109c2b640558dca1b6c2a78d84803f0c64000401d8032048c030801f0dea1d74090801d0ebe02544f080550402283c3ab85dd02822ee4073886910ea25f41298a7b0e22018c29286e909d613e45a38eb90afa26d405b821516b2264a031c05501060074090875d0032048c00f86f5000603ac0d483551e72170410a89270c7a17ba02ac4270032048c00f875f012a01540a0844e80ab04843ae80190246007c3af809513c2007400180611772188443a887314f61edc0318a0f08b611dc02c805480c71bd427b854100ee2c0c52681cf12f90156090875d0032048c00f875f012a278402a808300c22ee443a8a7b00c6000c07787f510d2212431089cb117a022c0a9815102520d541a78161043a1b5420a83691539022e04181210eba0064091801f0ebe02544f08061177221d453d806310d2094c5308621139622f400180f51b7e14bc17986d7047a2fbc1f5814e81071d7c0018061003e1d7409080db10ea29ec0778869109200744e588bd0032048c37a85c9012a2784041899306622d646088757011608542ee8a0f0132024407e820a81070064091814d044a020c0fc81b681230064091801f012a010c0a6827d070604843ae89e100b202d400e806101b621cc3db887514f63bf40018a8f141e145422d83e708ee264c213833116b208540a3401d8eba04844e588bd0032048c00f86f50b9205340018061000203e40f187570bba024406d887514f61dfc0778c0d04d61d7c1aa834f02b6264c4be8095003a0cb41998141023609f43b040db8032048c37a871b0ebe02544f080b517720d2c49340918eba04843ab85dd003e006409180610ebe02544f08091146a21ac5dc814081231d7409080010eae085c2ee8c0d04d6264c0c6897c81070cac11281a9041206b446a40638006145a01bc4c50bb9007e092875f000e007c000801902461d740308037146a21ac63a89870e361d5c4f089270c3217742708879168a0c6201bc1250ebe001c3ae8061006e31d44c3871b0eae278449386190c3605242ee4037800600dc0928a3f0daa2834075875f000e006409182310eba01844358ac300c6283c2a0851f084e176c0718627107a2782031c86b1586000c01b8125147e1b543af80070eba093c4c982a512fa22f4118801900c21d5c2ee83fb0ed61a7430d8691176e008a01bc1250ebe1d742278063003e000400c8123029a02444c982250656020c0d484d310ee082418c83fd027a1b8401b40918eba113c031801f00020064091800300c20cc404889e1107231d41158235044221d44938a7b01de036c5d38327095d036e45e89cb0eca1eec03089e118ea21a42d98043151e283c178825881230b1c270819510f2136c2628319063e0c9c6434063803212c4091401f824213c40f180f90032048c00180610eba1d7c3ab85dd000e069c5068a3510d631d44f082c70122007c06d871b033625f4493817d00c62b720d3c75f000e1d5c2ee875d03c603e4001806101b6249c143819b10d221d44248a7b0efe29340ac815512fa047c3888e791ebe1a440be8238833731d438d89e10c360f6a06dc00301b502463ae84f5141d020e195845d021e045c2514003877e0f0400083dd078200041e183bf075634ec19580030e06020c048819b07c20cac0c2818110ee02b404682850485066e1958703063902460d380031a760f0400083c3077e0eac041832b0e06066c18e83e113ce060404884d90159069e1df83c1000234ec19583c3093a129c1d68877011a0acc1d5800301060f7c0c084aa80070efc1e080011a760cac1e183ab091206a40d68877011a08240da81c7034e090c00141a7865606a40d68877073e0e740d34003878200041df8d3b06560f0c1d58489035206b443b8209011a06d40e38eb1000506de1958489035206b443b808d036a08240e38eb1015a0a142058002835b0d1c20341a9822e043c43b41a78822124c1ad41a589821f4a0c6c71107f6077a0bdd0051faa39a41a6403f807a00fc323889482e70f941af41658b7a0b720b0ce69061d0576112800082931dac2708b3d127d050638684b508c904f614283b282471d740908a04812b1bd409182c70882138431d8f5116ea11e41a486e9012900de1958225006e364c28e82090632161c1428c710e9504be26185dc825b03e408081d30001049e4d3812589e204863af800682370fec3888383025d03b627c84950a4103960db800081a718d41828466819b0c3426f40c78eaa02e60038f90816b18b404ec00713c1005655a86870cea005204dc8750ad621aa04ac6f5171d022e1a7807781d604ca032c2af0cb1018e26d84030e9900e62c28b80805f28cc41440139c5227fa005c4d714fd001e00385dd0eae00e40178b4b07562ad416286f300262bac00589a7129a08c413286270c52266c48984e1058e) (ReplayFast.packedGroup 6 0x138427384c108ca02b466b8305112509662bc8e2c84a308f4064424b847a3492121c65b047a26ac12189a70cfa19bc66b875b047a26ac3a8838a848718a41158ba8847b08f404186f315d6269c314822b0d1908f657589a70c5208ac5d489870cb621d4265873914f604140ea411782261602087c10f022e218a112c19b039d0626089851e81cf057415880e703120e9a0cec19d03a1077e0cd81de842f0eac47d81d583ea078c127898082171a440e340c180b2353c5e4405d929a226c4b4832f1b2e0172057c57d025e3f044d140ab8222042c431404183e202b2005c6df0db61d443ad80ab03a607440d481a7008213042738cd7001602b2020c7510db602ac0e981a90eb601044688a2d0b1d01063a886db0156074c0518041008606a40e8875b0dbe02bc4d1853f03aa02b40e587510db602ac0e980a30082266c31080c1010606462bb894c815f053402080ab01821d6c29485570b1501063a886db0156074c05181a90d22074406080830eb611ac270812511a2033c05680af039615e402080990cb605e44d1804509da28bc21385e5134e186c2d98da882f313845c0404191a203ec2bc86fd1226188c02b871b12d221a443a886b033621243d98a47130206441de81790a1e1b4c02041cb83de163a067c3e3036a06e40e589691302034419b871d0a8e0a844d140bf8c8213840568add042e01bc0d2828c81571d6c3a886db0dba00dc0e0812f13461bfc0558cd70982033c05f85c301461af4361836505960834164830b04aa269c48982271ced02fe067875b0ea200dc0558cd709820304041812f134613b40e086db017e073c165820d07c6269c4898225037e06dc4c089690e3a0cdc312422599ae130410689130596269c056860509b902fe3ad8751025e011406780370156335c4d186ff038206a405682171226188c6f9875b0ea2070406781a9015a030439280bf0c761bda05fc75b0ea2070401b80ab19ae033c0978045042e244c1d88d6b134e10fc33e80bf1b21085e56e8641034a28ba067c75b0ea20304041812f134613b42be899b0b5e1d6c3a8812f08ca030439286db0dba028c10b40ab8182020c3ad8751025e1c9436d86dd034e02ac4cd8465019e085e052800d0ded033e09780cf134502ae36d8751034e073c1f1875b025e268c0e080c10106138410682091226085c2a982250b1219bc4d38a2d04f22b2431481bf036e15e4361898112d202ac2e1421792261d6c27086db0ea2069c0e780c101061bfc4cb889b11a2085c311804d0e3625a443a819b14f626045d1894c842f244c36d86dd0b8603343618365134e104c18582551ced083656e8ffa84130b6427d40c18eb61d4406082090407083437a89a70db6074c34881a70146335c2d98915058e1504101899a841b1bd44d386db006e08f40e982c70a821a44051899b041a268a060c75b0ea21c944898217006e030412182c905b2335a121c0c10cb6244c37a89a7129a08ac31483cd175108060d481ce81831d6c3a887251226085c37a89a7129a08ac314820101820f3454642178dea269c4a6822b0db6074c0e886910146015c4b4819b130234ec1988b4881831bd40e0831f0182082e163854f0d82082c36242098eb61d4409789a30382080437a89a7129a2b7410488890182266c0fe854f09f6084e34880a3041b16cc0a342098eb61d440e08add006e080437a89a7129a083466b82c9041207f45d2420d8cb61bd44d3894d0ea21b6c32982d9039e0f34118820d015a01cc42b899a841b1bd44d3894d0ea219140db89c512d1082632d86f5134e25343a882c9079a08c41048ed90c32190410985331335082605480a28183070401b822519ae13044fc84bd0d8203040d480ac84031bd44d3894d0eb61d4428c8217047a00dc0e0820d044a335c2248209079a08c43328200847b1b6c0e988d903a216340d48928841b1bd44d3894d122608ac10b85190eb61d4401b81c1044a110c66b8449041a261c1e68665059d089636d86dd034e19640e78301015a139c10fc2950b11085e28c86f5134e25343ad87510cb612dc10f803719ae0b641e68231042e244c3148ba8842f1d443ad8519043e12dc37a89a7129a07344cd821708a5087e36d81d30d56162a10bc75b0ea200dc00482d9079a1fe20e6c4e110f219042c581cd006e2b7460a8442841b114c260891503820c7c27d81a5041718340514209934e146c557899b08a6069426089150c221b0409785b3040f1a44101c14713450806100899b09c2222443c858b06422ae2100c857134d07f61e682c70ff2266a0fcc1ef155502e6316899b0c4602e427081f781461af206cc33101b106660cc8a1e835f06640fe411d83320472000c1af000106c60d8800083eb0bd400041f183e200020f7c1f9000107ae0f78000810f021c000408d811a0002088c1110001045e08b80008343068400041ab835600020f3c1f50001078e1eb80008217042c000410f821e00020c4c189000106060c080008347068c0004187830e00020c2c1850001077e3a785dc83a71d1c2ee41d18e9617720e7c7490bb9071e3a685dc8383136c2ee41bf87fa17720dcc3ff0bb906de20085dc836b100c2ee41ad8b2217720d4c69f0bb9069e34b85dc8147028c2ee419b87f617720c6c6170bb9060e38785dc82fb1c442ee41738a862a020b7c33d0405)) (q (ReplayFast.packedGroup 6 0xa0c4d1899b025e15240ca40138056004c48988c7003a2432009c02b002607be3ae8053848600740d84013825a00ac46881270c52004c113866500a608a4270887903e207bc05681a9041628240c685c30e361b0c185820e845319943928227046e2532029c6650c52089c041803b031a028c029899b09c2170c361830b041e1c6c37f89a30a8e04bc50a420f90ea083c43540538cca00ec314822700b210b405885df0d8e1bfc1148847108a33ec2ba87c30f6e1184029847b0ffe206426a40138056004c0778083056a1d744b1801d04870ce447240ef8a0a006419c82428027049c314802b11a203bc0fa87391696253432d808300c208ac00940ef81de2532105c6ff0e02268c4b4812f034306dc0e340ef935600ac46881270c520184115807d01060ae44cd82370a66196c43a8a7b0f860ee47db89810616057410581f103de03bc0d080ac841701542a0820b04e6163c2678b5308b6063413d405593f216242c684e70382015424842b990f2138416381f103de162c05680370352082427d82c919ad08de468899b0a66215c05488691a7606340518a61039e07b411283e312d2171c139407d80c20404017871b13fe21ac714872d17e900ae01582b7046e00ac13c8127000e26ac188807d0106044c24a818910f216242c689f91f1a139c0e0805508a600040568005040212e203ec2b3000e089c31489e100fa10b40c680a30572152450784650dfe325467c886b04aa2b0c591846885730634003858d13f204bc01b8a0f08ca279c37f8ba0846f00ac11b82b7800e249a11bc02b046e06c215ac1f5169508de093802b046e000c115800701c2281414189e113620e4a141c22b0c5210b416f8aad173108de13c89ab03ea1ce45a5865b0be6020c4a6803700c208ac2c680b10aa6266a015c75d0055038624a8189022609e443c89f90b1a09447c68453038200dc0ae80e100010396510828508e1008621686271da2177c2eb8d4b004216dc57787630f7208da03bc18104ce0a0c072402b84f2244c03b808310f212540c4811304f23e3400089f90b1a162422981c1006e139c0158cd7015a0ad40d3823c80ef049c13c80770566266a03bc27900ee253215ac58d02da04bc65e42b38aa620ba03bc22b0e4a38e409e8076855f0c240dc80ac840306fc10042ad8382163a153c51b00e207360e6856c854b0c4c18f82a383820492036c4e10aa605f40cd81ed03a206a40d381c1006e110c0364285827e030201ec1c3007903d60be833f03360a341b9811f04aa03d20f9c12f1909068e23e80d083430c941428267074a0d1c0d181a113322c440f94251892a044c12840e7868a039a150c101054100be030802e854302cc62c429d8d22015c05142998a8204bc48a8918852b1c04095871b0ece0d8a085c3e30a6236fc2be810a852728b45b880ac851b05f40cd8374851706dc1b9428987b20dca0c0c1b90301099e0df8266830305740c083a28507021c05640c78eae031a140c75f129909fe2a481c10a6d064e09781f9038e11643488193014509ee05181d284ef405c4c94273934600744ad426f814a0894232426b8146073a088c08d02220392133c2850741097e4d5801d12c50946128818883c71bcc0f1873684a33e3407241038c4e040c521424d800e3b82125c0771225090e3ae8488847b05f40db81ce84531b1c364806112b210b46d44225825e060c0e941f9825e060c1c241ed82fa0892065c337019505ce1c5818d02e5075e3088271053106c600389628317148c66b418582fa074a0b9c4790149050e23e8481049904d60eb8142802300440c5813482bf1bcc16184e8825b001c4d5407f818e362413481151cc20df406f817d15b2057c03f40ef934e066c0dc81bf015a07ec46881ef12d21c0400389ab01de060c09781d311b2028c2a085471fba020c4cd871b01f615e415640ef800e26ac0cd81b9037e02b40fd88d103de076c4b489a30a8a2532064c0a31241030627b8541030604bc0b98a62813f1b142c781f1063d01de030821f11a201dc4d386290456027c060802f01050306030889b0a0a02e604d871a813f01dc4d3822b0c52087c4688997113614cc41c805910ea21ac62f82190daa0cd43e18ac30b260a7474982e704cd01de121824b04fa087c1c188d100c202e4550899b00b2325443a8a7b0efe1f0c03b80c113023034064809f1355032610f88d104fa0e0c125824301722a844cd805900c2325443a8a7b0efe1f0c03b80c113021bd41dc82151081030602384df018203ac07c815d11ee039c431818503f206c2060c6f5008e055c1aa8a4d069e047c10a8969065a27544da860910c6108c5338a3c817309f410f85c90486092c1c188d100c2265c44d8083020202e410c871b10ea21ac53d877f148e20a43e28fcd1a3232ac0648223065a25a44c087b517920304304837707aa07b409089aa8173186405c40778dea266c023824b043e23441118c5506aa0a744b4807704aa182400682e0819303bc08088290f8a08a436b87730a2234346a9402380c2226c314822b12da2e6443a886b066229ec561898106aa20a401180f901060324379812d07f1087e11e89ab0486094410f89a7001a1d6c3a8818d0146074c0e7838b038204bc12f86bc843f1d6c3a8818d0146074c0e781d90c520e2c09789a304b2020c24a821f04bf) (ReplayFast.packedGroup 6 0x226438d828910d221d410a8221046a212453d81d7182216540a380f3099901b61be8495022604a412d8098805b00841ab8013024e00b43ae80a080ab022c4f0404f8032125413c887900aa06ec128402d803212540108013024e024c4b1802d00de013c0fc82250086028a027c9e10c4e22f44e5832f00061c041ab8a0f08ca084c38d8e2f10d221d4110823514c21f9453d834f01d603cc3b9885d009e264c13b813104aa03242d98261028e1a4c13d8cd4809f013c0df81b9015a139c125404f89e6073a016c0e10033001c01080830032227c02780830042004c093802d012614a401380a0805b049c0108013012602841be8a0f005a08c405289e100e203a4036804512f502962358e390426119409240a192fa10dc1e3819f0b5a03044f040938eba0082045c4e10125018e05186110d85013e02780630041013e09380130042013c3ae8549025e01bc112808b0352028c056804304fd022e0fd8b70809f013c031407d8d2208e2031c0ef0105013e0418063004e1d7403789e10c4e1bfc027406398ce1d74507806300df0a1c2a984e104862222031c9e10c4e013e38d821302a612141c58326809305740c0826701590086003894d0042018c4d583d1024e199403e806f002608c40fe87f9175202a44cd8619009e022c27081f706420124183407d80c60084093808302fe04b2031c007024e008403e8063002625344d58665046208dc05480a080fb001c03e409982fa058a03ec9ab00c62344093807d025e02640bc899a8133020c4b3894c80fb020c03780630042004c4d186ff02a2138403e8add041a22240d381a9014602fc183407d83e20704455406f814a01f4031896911a2004c093813501620b1c27088790b1607040d7806f039a0262052c00700fa018c4b480210026049c052894c8163268c09587011336119463a821310d2298412980b1038e0f8c51c835d08b6095449040b18afa070401b853115ba116c0d240a59356199411889c5046e0286051887909c207c4106407d800e26ac093802100c623444b48701010602844cd889b014a25344d18231065e0a840808b7b0e5213b4059807d0f9e0bfc53640a5825e05e2050c89b025a31d44358ac3148e10b431386651a6e02c421c848b0bae08cc07840638026029424a806302fa01fc09480a1036e096c56240638326004c09380630183186c27080a3012701b41064063824e004c4a68021014a064c0608529012625a41978b3b0faa295c0388495025a199403181bc812701c424a8279022606242cd816d087a32f40008093018a1622060c19312d202940108127134604bc0fc80c1092a09e40d18188832725a40528021024e266c313819303df2fa44a641939336049c13c82510756067c4a640c19346030408f894d065e2cec3e78a61109225441f1819283a304bc0c18225055e07420d2c18d0c22028c5118ed919ad05fe176894c82a314a4093889b13361194313871b02a2084c092c27112410296041812d002609f406e8021132e226c0938725014a15e4081899b0aa601c432084e100da15b41068add034a069c1838888814b02f4093866504fa03740588231129900860968021024e004c4a68061024a02944688aaf026a013c4d1871b10ea29ec0ac887f12d205f40f6819b040207440d382130146070401b8cd7017e266a052c021092a004c05282a713350296093889b129a04940098aaf009e002c010849508d60a644d18465042602944b4807f047a04a2052c0610e3621ac561887514f60f3c1978e2f044208d43bc80eb014a197439385cf02fe1e4a052c2130a42147c58d86e5084e175c2d986110149013e30c861b0c4e028c027899a82c709b414541258042253403081270026049446882b91336189c63a886914c2094c0f789a308ca084c101896902fa058c0e7420380c20cbc5f7829502560f8c12a81c70fc224820f7c12f04060a62092c0e10041037637f870102d1010613880c88043253404180210af2004c09383cf020a2abc020899b09c2190428d86c305b20b240d480a319ae186c01b8577024a2342020c0610c4e207a015c0a3090900860098127155e020c13e894d004223444b3899b0c82138428d86c305b20b240d48cd7006e072c020858e804301843928997113609e405e813d0c4e10b438d8d9d10ea21ac53d8a47158634dc70c80dd085a291c69b8ac3004215d46f8401380260adc77380138056004c0f74163836e06d405684e702c600dc0c2427b8c9e1a4a107c69103d9004e0938629005609ec1078013000e258c7ff822b050625f41428a0f05120a8e00381a9042628b443c89e0851307b454d88988507049c0038c5f12c509ee3ae802a849713ec121c327006e162a107c02b024e004c3ae81b1010626c41074229800e283a107c22b0991082e0da80ac8057004c0158126841305f40f6819b05120ea20d0c125032b06a40d04135825e030427b8541122a06540c581350b1a23640d74195834e08920b1c20909ba062a053c87510d61dfc52381550a1e047c5a1406d814e0a8a015c02b0259017e1158629130e21d42658a7b00bd00ae4a6822b079e092c01588d101f226ea015c94d079e08ac4df802b010612544a683cf0b6608ac314851f084e176c0058847158604cc53d886b134601140b1887b0b4225a4036899a805725341e7862904b2))) (q (q (ReplayFast.packedGroup 6 0x4a059c11b002502c61f6801281530f2400940a59d8a004a050cfe30025026e66280128127111c009408b9d72004a043ce9f002502066b2801280fb2bac00940778862004a039c66f002501b633a801280d708fc0094069848e004a031c63b00250186222801280bf19f4009405d8d0e004a02ac5e1002501462268012809717ac00940418bda004a017c5c1002500b62df801280570fbc00940298c7a004a012c6f10025008e21f801280331bd4009c01900261d441268012804309e409e40198eaa004e01680251336049c010802b0026253446880f905f614ca009c023002600b4012899b024e189c010802b0eb626ac0148019031a184405181d303b22b740318ed9098e01ac51481ef12d100a60118013005a00944cd81270c4e0084015802901062d2c1d5894d033208c4717896902fa0df4480833f033606741044029804609f401680dd004a266c4cb889b004200ac00981270ae6040a012c127005a008401580230026009401480a3031a23444a682310796063c025801900e6074c0ec80ad036e0e0405b4029805a049c0158021113611ac01288d1129a1bf430d823107961c6c017809a804b00b40098d25004600840158025031a028c00c807303a6076405681bf0c8a066439b4025805a049c30d8021005625341e58231004609f406e846b1136004c012816918de02e2012c127005600b44a680210c362fa2010c02d129a004c014802d004200ac01181270462009404186f303c61ccc4c0865b183a208405484f913361844051801900e6338410680ad0286034a012c8d10462226c028899b008225a401280a3003201cc11e820a804b186c054865b004901064688231113601444cd81010d4201842ce818d014601544d181d3110a01b2014c02d004200a4379811713462534015850502ea044c0938231004609f406e814d03c61ccc4c08c1d0d0219c4198813b1576109c02f84531336119400b8627033e057c4b4883f108a0b4c38c82530f6e0b5422d80d70f8204243cf87848053020c093802b005a25341188021004609f4009806912d205a41be85290052266c23285551d020102014c02306fa05f4016802b00e201dc055807d008a02040e781a900ba2ebc01440818056008c0da81b7005101f600c81b512f501de13483411cf62bda034c23104fa037444d805113361904030818d01460064034807303a6268c2be81d9015a06fc069898108b20fd412740618462186c0548e2f0cb61da202fc1130aa22aec221402b80261d7c01080230026049c162894d0056018430d807711a21c6c4348875109229ec3bf807d12d205f402f8159094a0cfc0cd81ed023e1a4411c837a80fb004c0938023004201dc46882c50056186c4a680610e3621d43bf8a7b10d229845578357065e0e04037821703ca03e40ac873502b62b4c370804b042a058414b4077929a0b14557827d00ee25a40b4806f01020df4015861b00c22f7c082881d07d221244cd80710c82065c03e829e80ef0b14015894d155e01bc03b8081956a020a03bc61b00c215cc082871b15821f642658869085a0eac1db821514c2266c39a898100e219043708161053501be162805f83ea1ce202ec1e703d602b201dc0e702ba0b8c043808d00920cfc4324023804600b448940238042004c093803b00ba1d7c02f894d044e18a40ba86790045017e02f894c80db06b40c5405f8202017a02ec03b0042004c093805d003a0a0202ec629058a2534011822b004a0eac03740558146170c79f403b805a0084009812711a2015403684130c5225341e5805d01061bcc57d803b043d01b602a88d10042049c3148013129a08ac02e80830de62bec5a583ab0582087c29e898080bb04142b98ec714bd01560108013024e01542098629129a0174041817504c901764a6862911a2297c43a8a7b03aa2e8c4c0805d02fa066c19f83a300da277c09f819c80db028c0f6405d8c52253452f886b158621d453d81d5045a291c3e1886904a6298444d805112d2017442680f70a1203fc286843300da196c39c406d8c5235644cd8997113633dc10d85b100d901560108013024e07d402a806f9696020a02ac8d100aa01bc4c0833f00ed01be468806f0c52253452f886b045a2b0c523887514f621a41158061132e226c392833106a203dc28480ff0a1a0e1c21985cd14da1c8c24b407783ea039c055804e80df18a44a68a5f10d608b45618a4710ea29ec4348253113608ac028899b00c207d44cb80a90436177c2ec89f70866142c2da80f7094229143fe855d08be17cc61789a3113a1b7c39a4055929a07d4468806f0cb60154370873a80df18a44a68a5f10d6291c561822d113608ac4b4884d01ee03fc284850d0866014443a8a7b10d229843e1805d04a6266c4cb821b0bb216c42da806d8102268c14e84b280ab18a452f886b148e2b0c116889b045625a442680f701fe142428680eb065e21d453d887b10d201840fa89970b9a29b4324804f130205bc12b404f80ee079c0244021804200b63af8012804334940094019831a09aa009c0070042004c00e809312c5004e010889f00320084009812701ca00b424f806d009e1d744be8027054607b444c824f146a21ac63a805480db0084009802d093e000c00c80e5024e09f404989cb12fa0df4013828500da0a1c03782a313c211940f6862705a6) (ReplayFast.packedGroup 6 0x1c00e800d009a037c6c48115022603ac0118623129a1bf40128495003226ac0a580950086266c02589691c4a39844d1845b0b4221a443a884914f60d3c4f78bf90daa260430082b104aa0312025c00d1356009402b825d0ea21a440fc804a809b00740128495003203b4026852104b61b9402e8ab4809b003400e802513560254021899b009a25a471289a3003a0034012801901da125428f8521012613ac2d7857d0ea200da026c025012a008c13e835700730dfc01c404b81e2268a01cc01d004a125400c8a73026601b2011c0dd003a003448980c90086008c4a68025135600e4075811300fe25a43bc8751146a07e443585a1134500e64a68913007200be014802e8073007401284951356244c034803912d23984094837d0ea2026201cc00d003a00640128495042a052c01186211c5d00be00e8025003203b424a80fd01ae024c6b840258ebe1d6c06e89aa8047007400689130192266a00dc01f08ee1f04117801b06a9007e0a6801d803a1d7400f80530039007e3af801d801a1bf4468889b132e031c00e8025010600bc096801f01f615e40118119008618845dd8aa310d221d4435840910921dfc52385f5030604bc06685130606143c334866109d61b4c3fb853f023e055c0aa846d03ba17f430082f30f21008e00680830af2234407d80c70dfa226c4cb84e10046244c311804d0e362a8c4b4840902fa04bc2a380a703b60342011c3d109c2018c041857911a2253401186c501ee196c039818b011e00e42044023801a253427080c711a2020c56e81c1019e162c2c7854703b6072420485450b4e25a4196817d06ea0a3c1bd401f801a031c01780250106234400e86fd1136265c02589130c46013438d896910d205f412980230232010c0578195003e00dc2c788ab09ce13040a28a4f031500de0d381848047031c270802300be01cc0c58037030a163c0d4801e8047138403180e70d7a069c0d482e9018601440118cd680a300dc0e5404b805e009400e8029001a031c003808311a225341ca8101009604645dd886910ea094c53d80af149a346461e404b818e138402c86c501ee1b0c039818b035200dc01c801f115500be468875b00fa097a012c00d003a2344063807d1356009404a8043133607e44d1802f12d2012c1e8894d001a2eec43a8a7b01f230341a780e51301012e00680c711a2007401280951336010c0fc89a3005e25a45dd88730f6e21a4025800d12261884063894d07062a2c028404b818e05f400c80290096017c039818b09f202cc03d86ef021e0154292404b801a02544cd804303f2268c22d86210096109c23984cf0d8a01661908add003e0ab2025c0190102098c020402f801a2eec434825308b6188437e889b019602ea012c07d1a49007600686fd11a2007401289130c4600bc041871b00de00344358a4700561bf43ad814119d626ac4cd86d706f2018c4a683ab014100be00689130c461bf406380dd13561d6c04a81351336268c02c871a804b003400e802b11a202c40178427010603ec012812d0a3615e402d8118804b03ec015875b154e26ac413802507f229ec025406f832204b202cc86910ea29ec00688d112263a444b48623018e25341c18c0d00a303d44c0404b929a30344c0402f801a0a1c07780290056031c00c80a90096010c4cd85b100fa26ac3ad81f9040e1afa00ec06f13561d6c005802f1226007400686fd0c462344041871b10ea1dfc53d886904a626ac063894d0202027c5fc8119130202bc5e481db1156163c27381d0803b0034489802b0dfa23440638095008600740fc827308b601642138090805f00ac063802901de02c414380510a3602dc0178fbb0d7e01d416e81a902ba0aea04fc02b00c61384073809f03820c7a028c0190056031c01480ef016202a405b802f00960144049810f0dd2004c07f8187006e159a048c0b9021e024200ec953003a266a065c00d04a6188437e845b019604ac08540bb8256361c51c8531017609840e287ea8147028c6e24109801a097402b869101e20894114410384760032032c54904fe0a4a016c00d04ba015c34881c7006e04bc0e0802b09f6139c26080ad00ca03c40168f0680cb305c016c02d00c903c600686210dfa168422d886902922984424812306be16541f186d306da071a072c6d503da1a440a340cd83c234c2017c02f01c2012a05fcc5d001900ce019811c8143041443a886b14f6291c05083528173038405c4023804612f2048c0190a4a1b9400c852513321ba427c842301ca02441648502809f057402740a3881a311a023c06101e20102006c103000e040c15580470146003408484e1017e03340b94107885e041c54b4109831a011c051826e820701f479d40a1954e085403bc427008101d603b8fbb05c501b605080190a421e9403a817080bb0174036850280b3325431680591f0103fe21180191576128c2ac8187035a159a009c9db0025005600a8012812302440094095812a004a07ec53b002503de20d801281e703f400940f18492004a077c2450025039e0f4801281cb137c00940e18482004a03dc07b0025036e06d801281bb081400940d79666004a066c0cd0025034e3458012819308440094047808e004a044c089002500360068012818b327400940c18366004a05ac0b5002502fe1658012817334b400940b787e6)) (q (ReplayFast.packedGroup 6 0x1d44018899b024202bc13c80ab006e0654008858e8017001c48989ab129a25a408180071e760092003c00d003a26ac4a68001000a34940108007026e0d0c013837d0a52011407480e30012003400a801f1136265c37e82590e361d44434887510d605f414687e514f61e341ba898107c60362003c007001a005400e8029129a0004007800512d21d44023899b0c4201e45dd800b1c5e09e40558869042a094c043809b01fa02bc37581d30b1e06a4008c4e7098200440564009800e008c058400180fa003400e8015000203ac004875f0026005c21b8757005a1d7449386231e720a4451a8035013900b600e800d0dfa009c1be804701c6021438d886910ea03d453d875d1822264a00bc01d001a005400980090ebe000407586fd0096005c3ab80030062010c07180490eba22f44e58927013a283c16f84ed1546116c2d7886910ea157c1298a7b014632ac41b401780121d7c0264013801a00243af800101d6004c21b80170eba25f449386230622088c05f401380121d7c00080130eae00e2009c02900250026006800101d625344d58f3b001200b44898623004200cc111875106aa014c51a899b006b21ac16f403380560bac43a886b14f600ca010c01d1c760082019c01501d62fe44c08355042a1d44090803a805b001c00e80091e7626ac000802906fa036c0558863006600d46e780d30ea201041368add0d7228b415640099e7626ac4a689690012244c081802593561d440164009800e0074006894d12d23cec4d5800101d600a40098395149a002451a811d10d62eec05e4013803a0034003802b01de0a1c0588167006a16f408e82db03560b72000c07d003a005400680010dfa004c028875f078e1d5c01284370eba249c31182910086027402482df141e2a14434845b0daa0cc442485fd041e264a012c00d002a00743af87570dfa009c1be80db008e13b407180850e3616bc22d88690afa094c0ca8c47145a047c0b580670049014600a800d0026000437e894d13560e5479d80511226188c02ac75102fa014c021899b00920b7c4d18a8510d213b42d7845b0daa0cc4424857d0bfa260434881de80a7007400a846b034202f409782591345014600e802906fa036c431806701a60c8456e8a2d175d004e0068001086e0e54009875f002e00be3ae897d0ae2249a00bc015001a1d5c1ca827d0052005c0ff806b008e00fc3ae89cb12fa02741978621177601e4717886910ea21cc028822f14c2094c53d87b7141e05ec7ea84ed08b6025c2d188371856160c3c1855d0036022c03b4017801a0054014827d0eae0e5437e802f007e1d7404e89cb12fa21dc3108bbb00f20cbc00b80691c5e21a443a8873043a094c53d87b702f63f5441b8c2b0f060144507845b0036028c213855d01820102028c01d04f21524097858c807f003401f88a114c237da017c01d0aa601c40178ad08027000421b8395135625a400981031225004e003875b000200a4004801310c601ac3a880470016026a023c01d001a13842a980e90b1604bc0224009803a003400a8969065e226c4cb86fd00d2002c3a880a5005e266c5dd807910d221d413c825314f602bc0bd858f0b1a20dc26085490012268c2ae845b014500be00e80670aa601842b6400180fa003400a801f008e0d5c37e8f3b000200bc0ff875719da000c018804300921d7445e89cb013a283c5dd84ed08b621a443a886b0b5e094c53d8a47188e3f5401ec10700a100c600e802b054a039a017c01d001a005400f8001008e012c79d83570dfa00f400b802f0086038c3ab8049009a000c018875d117a272c04e8a0f177613b422d821910d221d42d7825314f6311c7ea80518386338a027c19b06f5012600e854903e500ee1ab802b067e00ec18b8048807b0094000c01d001a007c00a804700963cec1ab802b0dfa265c4a6812d12260bac434887510d6094c53d800110c639840ff80f3145a1d4415981210086266c02780af130201945fc89a31f82116c01e8c468003003400e80150056188c175886b0f1a21d453d88690fca226c4cb8017024209e4046813d0222000410c8fd502ba05dc4c083310e3a2fe41c6839105de0aa43258507029d012e00e8029050e02c41be80db057a107a023c07d0033006479d82ab005a00e60258b6d00560a74023803880973cec018802d8056244c4b4802d053a011e27080630d7900e63ae804a80631d7415b402d801a00ac4a6812d122625a4175802d10d20f8c4bf402f8056018c02340258eba21da00cc007005600a414380b11e760064011c2750169006600e800d01de019c0188165053500560418007803a003401c8015022603ac0118025012a001c021805100a600643ae89ef013a25f451a8e25005d006600e8053002a008c0128007021a045428287570eba2c244be80e1011200640be807a80a7009404a803900461d743ab804b8212027201cc025000e008c21b8f4d003a003401280950086005408980231ffe0434075850500962c2404e80db12fa29343ab8a3503f200be43585a1141d005600e8025003203b400a801d001a009404a802f04fa00640768023092a04cc28f8521012613ac01c875d013a283c2d7857d0eae00da028c025004601363ae81b0805f0074012801901da00540118f4d003a009400c8495005e01ac03484230a41012e3ae8023804a) (q (ReplayFast.packedGroup 3 0x740be802d06fa03ac082809906ea09e40da874502d5000e00e800d002a007c0058357000e1d7c00080d5000a1bf43ab80310012010c071804d0092000c3ae88bd1396249c04e8a0f05be13b422d85af043221a44358253148e00f4623400b801a001c3af800100320f1c21b802f001a00543ab80d50dfa09f4014804700861d7401f800b139625f404e8a0f065e18845dd845b173221a443a8873042a0874117825314f61edc61587650f0620d400d80a3084e15740458040801700742a481830271001e00a800d00021bf44a689ab000e3cec48980210c46002c02a800d002a00741a1800f00560bac434886b04a6) (ReplayFast.packedGroup 1 0x1f4006801d002a000437e80070ebe002c09b834300060f1c21b875702fa00143ae89270c460c441118291013a2a1467c833104aa013c4c94005802a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475748 : (runProg 6 (evenMask 217) (s2475748,get4 s2475748 0) p2475748).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  intro h28 h44 h58 h60 h64 h90 h96 h110 h120 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475748 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3651,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z814 1),Z4134,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1597,Z2618⟩,⟨⟨(R Z270 u5 5),Z3881,(R Z270 u5 5),(R Z270 u5 5)⟩,Z976,Z1849,(R u120 Z2793 120)⟩,⟨⟨Z456,Z3973,Z456,Z456⟩,(R u71 Z1169 71),(R u121 Z2109 121),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z628,(R Z4050 u96 96),Z628,Z628⟩,(R (R (R Z1443 u90 90) u96 96) u124 124),Z2389,Z3341⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z873,Z4160,Z873,Z873⟩,(R u101 (R u65 Z1698 65) 101),(R u60 Z2655 60)⟩,⟨⟨(R u71 Z321 71),Z3915,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1022,(R u101 Z1896 101),Z2843⟩,⟨⟨Z494,Z3992,Z494,Z494⟩,(R u120 Z1215 120),(R Z2166 u110 110),(R u57 Z3123 57)⟩,⟨⟨Z679,(R Z4070 u96 96),Z679,Z679⟩,(R Z1495 u125 125),Z2468,Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3776,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z897,Z1752,(R u120 Z2692 120)⟩,⟨⟨(R u71 Z362 71),Z3937,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1083,(R u37 (R u7 Z1971 7) 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z531,Z4011,Z531,Z531⟩,(R u121 Z1276 121),Z2250,Z3231⟩,⟨⟨(R u7 Z722 7),Z4090,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1512,(R u121 Z2523 121),Z3512⟩⟩,⟨⟨⟨Z178,Z3833,Z178,Z178⟩,Z935,Z1791,Z2762⟩,⟨⟨(R u65 Z421 65),Z3954,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1127,(R u120 Z2054 120),(R u121 Z2934 121)⟩,⟨⟨Z576,(R Z4029 u90 90),Z576,Z576⟩,(R Z1364 u28 28),(R u37 Z2285 37),Z3317⟩,⟨⟨Z769,Z4112,Z769,Z769⟩,(R (R Z1552 u90 90) u96 96),Z2573,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3658,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),Z4140,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u64 Z1610 64),Z2637⟩,⟨⟨Z288,Z3898,Z288,Z288⟩,(R Z995 u28 28),Z1865,Z2797⟩,⟨⟨Z462,Z3979,Z462,Z462⟩,(R u71 Z1175 71),Z2126,(R u57 Z3014 57)⟩,⟨⟨Z635,Z4056,Z635,Z635⟩,Z1468,Z2412,Z3359⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,(R u65 Z64 65),(R u65 Z64 65)⟩,Z878,Z1723,(R u60 Z2662 60)⟩,⟨⟨(R u71 Z331 71),Z3920,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1046 u5 5),(R u101 (R Z1904 u69 69) 101),(R u120 Z2886 120)⟩,⟨⟨Z500,Z3998,Z500,Z500⟩,(R u120 Z1227 120),Z2170,(R u64 Z3161 64)⟩,⟨⟨Z690,(R Z4074 u96 96),Z690,Z690⟩,(R Z1499 u125 125),(R (R Z2484 u110 110) u128 128),Z3434⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3784,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z909,Z1756,(R u37 Z2708 37)⟩,⟨⟨(R u71 Z366 71),Z3941,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1100,(R u101 (R u71 Z1997 71) 101),(R u57 Z2921 57)⟩,⟨⟨Z541,(R Z4017 u90 90),Z541,Z541⟩,(R Z1282 u90 90),Z2256,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u71 Z736 71),Z4094,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1516,Z2541,Z3531⟩⟩,⟨⟨⟨Z183,Z3858,Z183,Z183⟩,Z945,Z1817,Z2773⟩,⟨⟨Z436,Z3960,Z436,Z436⟩,(R u7 Z1137 7),Z2059,(R u121 Z2942 121)⟩,⟨⟨Z587,(R Z4035 u96 96),Z587,Z587⟩,Z1378,Z2330,Z3321⟩,⟨⟨Z776,Z4116,Z776,Z776⟩,Z1558,Z2588,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3666,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z853 65),Z4146,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u64 Z1622 64),Z2643⟩,⟨⟨Z293,(R Z3903 u90 90),Z293,Z293⟩,Z1003,Z1869,Z2806⟩,⟨⟨Z477,Z3983,Z477,Z477⟩,Z1193,(R (R Z2141 u44 44) u58 58),(R u121 Z3038 121)⟩,⟨⟨(R Z646 u69 69),Z4060,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1472,Z2420,Z3384⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3724,(R u65 Z68 65),(R u65 Z68 65)⟩,Z882,Z1728,Z2676⟩,⟨⟨(R u7 Z335 7),Z3924,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1054,(R u37 Z1913 37),(R u120 Z2892 120)⟩,⟨⟨Z514,(R Z4002 u96 96),Z514,Z514⟩,(R u57 Z1242 57),(R Z2195 u44 44),Z3202⟩,⟨⟨(R Z701 u110 110),Z4080,(R Z701 u110 110),(R Z701 u110 110)⟩,Z1503,Z2488,Z3446⟩⟩,⟨⟨⟨Z157,Z3810,Z157,Z157⟩,(R Z915 u90 90),Z1760,(R u37 Z2719 37)⟩,⟨⟨(R u71 Z370 71),(R Z3945 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1109,Z2022,(R u57 Z2925 57)⟩,⟨⟨Z548,(R Z4021 u90 90),Z548,Z548⟩,(R (R Z1312 u28 28) u58 58),Z2264,(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨(R u71 Z745 71),Z4102,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1520,Z2553,Z3564⟩⟩,⟨⟨⟨Z187,Z3862,Z187,Z187⟩,Z952,Z1834,(R u120 Z2781 120)⟩,⟨⟨Z444,Z3964,Z444,Z444⟩,(R u7 Z1146 7),(R u57 Z2074 57),(R u121 Z2977 121)⟩,⟨⟨Z596,Z4040,Z596,Z596⟩,Z1388,Z2341,Z3325⟩,⟨⟨Z788,Z4122,Z788,Z788⟩,Z1566,Z2592,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3691,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z866,Z4152,Z866,Z866⟩,(R u37 (R u1 Z1672 1) 37),Z2647⟩,⟨⟨(R u7 Z314 7),Z3908,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1018,(R u101 Z1890 101),(R u120 Z2836 120)⟩,⟨⟨(R Z487 u90 90),Z3988,(R Z487 u90 90),(R Z487 u90 90)⟩,(R Z1205 u56 56),Z2157,(R u64 (R u60 Z3057 60) 64)⟩,⟨⟨Z652,(R Z4066 u96 96),Z652,Z652⟩,Z1479,Z2432,Z3390⟩⟩,⟨⟨⟨Z87,Z3754,Z87,Z87⟩,Z887,Z1735,Z2683⟩,⟨⟨(R u7 Z342 7),Z3928,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1073 u69 69),(R u101 Z1938 101),(R u120 Z2901 120)⟩,⟨⟨Z523,Z4007,Z523,Z523⟩,(R u57 Z1250 57),Z2219,(R (R (R Z3208 u110 110) u125 125) u128 128)⟩,⟨⟨(R u7 Z710 7),Z4086,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1507,(R u57 Z2499 57),Z3488⟩⟩,⟨⟨⟨Z161,Z3823,Z161,Z161⟩,Z922,Z1765,(R Z2748 u125 125)⟩,⟨⟨(R u1 Z392 1),Z3949,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1123,(R u120 Z2049 120),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4025 u90 90),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1355,(R Z2274 u124 124),(R u64 Z3274 64)⟩,⟨⟨(R u71 Z751 71),Z4106,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1546,(R Z2563 u58 58),Z3570⟩⟩,⟨⟨⟨Z261,Z3868,Z261,Z261⟩,Z966,(R Z1843 u44 44),Z2788⟩,⟨⟨Z452,Z3968,Z452,Z452⟩,(R u71 Z1161 71),(R u121 Z2096 121),Z2999⟩,⟨⟨Z602,Z4044,Z602,Z602⟩,Z1392,Z2348,Z3333⟩,⟨⟨Z799,Z4130,Z799,Z799⟩,Z1591,Z2604,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3652,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z833,Z4135,Z833,Z833⟩,Z1598,Z2619⟩,⟨⟨Z284,Z3895,Z284,Z284⟩,Z980,Z1852,(R u120 Z2794 120)⟩,⟨⟨Z458,Z3974,Z458,Z458⟩,(R u71 Z1171 71),Z2112,(R u57 Z3011 57)⟩,⟨⟨Z629,Z4052,Z629,Z629⟩,(R (R (R Z1446 u90 90) u96 96) u124 124),Z2406,Z3351⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3712,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z875,Z4161,Z875,Z875⟩,(R u101 (R u65 Z1703 65) 101),(R u60 Z2656 60)⟩,⟨⟨(R u71 Z327 71),Z3916,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1025,(R u101 Z1898 101),Z2847⟩,⟨⟨Z496,Z3993,Z496,Z496⟩,Z1220,Z2167,(R u57 Z3124 57)⟩,⟨⟨Z680,(R Z4071 u96 96),Z680,Z680⟩,(R Z1496 u125 125),Z2479,Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3780,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z902,Z1753,(R Z2697 u124 124)⟩,⟨⟨(R u71 Z363 71),Z3938,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1088,(R u37 (R u7 Z1973 7) 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z535,Z4012,Z535,Z535⟩,(R u121 Z1277 121),Z2251,Z3255⟩,⟨⟨(R u7 Z723 7),Z4091,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1513,(R u121 Z2525 121),Z3515⟩⟩,⟨⟨⟨Z179,Z3835,Z179,Z179⟩,Z938,Z1799,Z2770⟩,⟨⟨(R u65 Z422 65),Z3955,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1128,Z2055,(R u121 Z2936 121)⟩,⟨⟨Z581,(R Z4032 u90 90),Z581,Z581⟩,(R Z1365 u28 28),(R u101 Z2313 101),Z3318⟩,⟨⟨Z770,Z4113,Z770,Z770⟩,Z1553,Z2577,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),Z4141,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1614,Z2639⟩,⟨⟨Z289,Z3900,Z289,Z289⟩,(R Z996 u28 28),Z1866,Z2798⟩,⟨⟨Z467,Z3980,Z467,Z467⟩,Z1182,Z2135,(R u57 Z3015 57)⟩,⟨⟨Z638,Z4057,Z638,Z638⟩,Z1469,Z2414,Z3372⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3718,(R u65 Z65 65),(R u65 Z65 65)⟩,Z879,Z1724,Z2663⟩,⟨⟨(R u71 Z332 71),Z3921,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1050,(R u37 Z1908 37),(R u120 Z2888 120)⟩,⟨⟨Z503,(R Z3999 u90 90),Z503,Z503⟩,(R Z1229 u96 96),(R Z2191 u44 44),(R u64 Z3173 64)⟩,⟨⟨Z695,(R Z4077 u96 96),Z695,Z695⟩,Z1500,(R (R Z2485 u110 110) u128 128),Z3437⟩⟩,⟨⟨⟨Z141,Z3786,Z141,Z141⟩,(R Z911 u90 90),Z1757,(R u37 Z2710 37)⟩,⟨⟨(R u71 Z367 71),(R Z3942 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1102,(R u101 (R u71 Z1999 71) 101),(R u57 Z2922 57)⟩,⟨⟨Z545,(R Z4018 u90 90),Z545,Z545⟩,Z1305,Z2258,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u71 Z739 71),Z4099,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1517,Z2544,Z3547⟩⟩,⟨⟨⟨Z184,Z3859,Z184,Z184⟩,Z947,Z1818,(R Z2776 u56 56)⟩,⟨⟨Z440,Z3961,Z440,Z440⟩,(R u7 Z1139 7),Z2064,(R u121 Z2943 121)⟩,⟨⟨Z593,Z4037,Z593,Z593⟩,Z1379,Z2335,Z3322⟩,⟨⟨Z777,Z4118,Z777,Z777⟩,Z1559,Z2589,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3668,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z859,Z4147,Z859,Z859⟩,(R u64 Z1626 64),Z2644⟩,⟨⟨(R Z296 u69 69),(R Z3904 u90 90),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1004,Z1870,(R Z2830 u56 56)⟩,⟨⟨Z479,(R Z3984 u96 96),Z479,Z479⟩,Z1194,(R (R Z2143 u44 44) u58 58),(R u121 Z3039 121)⟩,⟨⟨(R Z647 u69 69),Z4063,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1474,Z2424,Z3385⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3746,(R u65 Z69 65),(R u65 Z69 65)⟩,Z883,Z1729,Z2677⟩,⟨⟨(R u7 Z339 7),Z3925,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1058,(R u101 Z1932 101),(R u120 Z2895 120)⟩,⟨⟨Z515,Z4003,Z515,Z515⟩,(R u57 Z1244 57),Z2201,(R (R (R Z3205 u110 110) u125 125) u128 128)⟩,⟨⟨(R Z702 u110 110),Z4081,(R Z702 u110 110),(R Z702 u110 110)⟩,Z1504,(R u57 Z2490 57),Z3458⟩⟩,⟨⟨⟨Z158,Z3813,Z158,Z158⟩,(R Z916 u90 90),Z1761,(R u101 Z2729 101)⟩,⟨⟨Z386,Z3946,Z386,Z386⟩,Z1113,Z2029,(R u57 Z2926 57)⟩,⟨⟨Z551,(R Z4022 u90 90),Z551,Z551⟩,(R Z1313 u58 58),Z2267,(R u64 Z3268 64)⟩,⟨⟨(R u71 Z746 71),Z4103,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1534,Z2557,Z3566⟩⟩,⟨⟨⟨Z188,Z3863,Z188,Z188⟩,Z954,(R Z1839 u44 44),(R u120 Z2783 120)⟩,⟨⟨Z446,(R Z3965 u96 96),Z446,Z446⟩,(R u7 Z1148 7),(R u57 Z2076 57),(R u121 Z2978 121)⟩,⟨⟨Z597,Z4041,Z597,Z597⟩,Z1389,Z2342,Z3327⟩,⟨⟨Z791,Z4123,Z791,Z791⟩,Z1577,Z2593,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3696,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z868,Z4153,Z868,Z868⟩,(R u37 (R u1 Z1677 1) 37),(R u60 Z2649 60)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3909 u96 96),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1019,(R u101 Z1891 101),(R u120 Z2837 120)⟩,⟨⟨(R Z490 u90 90),Z3989,(R Z490 u90 90),(R Z490 u90 90)⟩,(R Z1206 u56 56),Z2158,(R u60 (R (R (R Z3076 u28 28) u44 44) u58 58) 60)⟩,⟨⟨Z673,(R Z4067 u96 96),Z673,Z673⟩,Z1485,Z2435,Z3408⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3756,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z889,Z1737,(R u120 Z2685 120)⟩,⟨⟨(R u7 Z343 7),Z3930,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1075 u69 69),(R u101 Z1941 101),(R u120 Z2904 120)⟩,⟨⟨Z525,Z4008,Z525,Z525⟩,(R u57 Z1251 57),Z2220,(R (R Z3209 u110 110) u125 125)⟩,⟨⟨(R u7 Z713 7),Z4087,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1509,(R u57 Z2503 57),Z3500⟩⟩,⟨⟨⟨Z162,Z3824,Z162,Z162⟩,Z924,Z1773,Z2753⟩,⟨⟨Z410,Z3951,Z410,Z410⟩,Z1124,(R u120 Z2051 120),(R u121 Z2930 121)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4026 u90 90),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1358,(R Z2275 u124 124),(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨Z758,Z4107,Z758,Z758⟩,(R (R Z1547 u90 90) u96 96),(R Z2565 u58 58),Z3572⟩⟩,⟨⟨⟨Z264,Z3874,Z264,Z264⟩,Z969,(R Z1844 u44 44),(R u120 Z2790 120)⟩,⟨⟨Z453,Z3970,Z453,Z453⟩,(R u71 Z1163 71),(R u121 Z2100 121),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z605,Z4045,Z605,Z605⟩,Z1393,Z2353,Z3335⟩,⟨⟨Z802,Z4131,Z802,Z802⟩,Z1592,Z2610,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3653,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),Z4138,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z1600 u96 96),Z2620⟩,⟨⟨Z285,Z3896,Z285,Z285⟩,(R Z992 u28 28),Z1855,(R u120 Z2795 120)⟩,⟨⟨Z459,Z3975,Z459,Z459⟩,(R u71 Z1172 71),Z2117,(R u57 Z3012 57)⟩,⟨⟨Z631,Z4053,Z631,Z631⟩,Z1447,Z2409,Z3352⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3713,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z876,Z4167,Z876,Z876⟩,(R u101 (R u65 Z1704 65) 101),Z2657⟩,⟨⟨(R u71 Z328 71),Z3917,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1028,(R u101 Z1899 101),Z2850⟩,⟨⟨Z497,Z3994,Z497,Z497⟩,(R u120 Z1221 120),(R Z2168 u110 110),Z3158⟩,⟨⟨Z681,(R Z4072 u96 96),Z681,Z681⟩,(R Z1497 u125 125),(R (R Z2482 u110 110) u128 128),Z3432⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3782,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z903,Z1754,Z2700⟩,⟨⟨(R u71 Z364 71),Z3939,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1089,(R u37 (R u7 Z1974 7) 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z538,Z4015,Z538,Z538⟩,(R u121 Z1279 121),Z2253,Z3257⟩,⟨⟨(R u7 Z725 7),Z4092,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1514,(R u121 Z2529 121),Z3524⟩⟩,⟨⟨⟨Z180,Z3841,Z180,Z180⟩,Z940,Z1813,Z2771⟩,⟨⟨(R u65 Z424 65),Z3958,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1129,(R u120 Z2056 120),(R u121 Z2937 121)⟩,⟨⟨Z584,(R Z4033 u90 90),Z584,Z584⟩,(R Z1366 u28 28),(R u101 Z2317 101),Z3319⟩,⟨⟨Z771,Z4114,Z771,Z771⟩,Z1554,Z2584,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3663,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),Z4142,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u64 Z1615 64),Z2641⟩,⟨⟨Z290,Z3901,Z290,Z290⟩,Z1000,Z1867,Z2799⟩,⟨⟨Z470,(R Z3981 u90 90),Z470,Z470⟩,Z1183,(R (R Z2138 u44 44) u58 58),(R u121 Z3036 121)⟩,⟨⟨Z641,Z4058,Z641,Z641⟩,Z1470,Z2415,Z3375⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3721,(R u65 Z66 65),(R u65 Z66 65)⟩,Z880,Z1726,(R u60 Z2667 60)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3922,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1051,(R u37 Z1910 37),(R u120 Z2889 120)⟩,⟨⟨Z509,Z4000,Z509,Z509⟩,Z1235,(R Z2193 u44 44),Z3178⟩,⟨⟨Z699,(R Z4078 u96 96),Z699,Z699⟩,Z1501,(R Z2486 u128 128),Z3439⟩⟩,⟨⟨⟨Z155,Z3789,Z155,Z155⟩,(R Z912 u90 90),Z1758,(R u37 Z2712 37)⟩,⟨⟨(R u71 Z368 71),Z3943,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1104,(R u101 (R u71 Z2000 71) 101),(R u57 Z2923 57)⟩,⟨⟨Z546,(R (R Z4019 u90 90) u96 96),Z546,Z546⟩,(R (R Z1310 u28 28) u58 58),Z2260,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u71 Z740 71),Z4100,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1518,Z2547,Z3550⟩⟩,⟨⟨⟨Z185,Z3860,Z185,Z185⟩,Z948,Z1822,(R Z2777 u56 56)⟩,⟨⟨Z441,(R Z3962 u90 90),Z441,Z441⟩,(R u7 Z1141 7),(R u57 Z2067 57),(R u121 Z2944 121)⟩,⟨⟨Z594,Z4038,Z594,Z594⟩,Z1381,Z2336,Z3323⟩,⟨⟨Z782,Z4120,Z782,Z782⟩,Z1560,Z2590,Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3670,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z864,Z4148,Z864,Z864⟩,(R Z1627 u28 28),Z2645⟩,⟨⟨(R Z298 u69 69),Z3905,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1005,(R u37 Z1873 37),(R u120 Z2833 120)⟩,⟨⟨Z481,Z3986,Z481,Z481⟩,Z1196,Z2145,(R u121 Z3040 121)⟩,⟨⟨(R Z649 u69 69),Z4064,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1475,Z2427,Z3386⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3752,(R u65 Z70 65),(R u65 Z70 65)⟩,Z884,Z1732,(R u120 Z2679 120)⟩,⟨⟨(R u7 Z340 7),Z3926,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1070 u69 69),(R u101 Z1934 101),(R u120 Z2897 120)⟩,⟨⟨Z520,Z4004,Z520,Z520⟩,(R u57 Z1245 57),Z2217,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R Z703 u110 110),Z4083,(R Z703 u110 110),(R Z703 u110 110)⟩,Z1505,(R u57 Z2493 57),Z3471⟩⟩,⟨⟨⟨Z159,Z3816,Z159,Z159⟩,Z917,Z1762,(R u101 Z2736 101)⟩,⟨⟨Z387,Z3947,Z387,Z387⟩,Z1120,(R Z2035 u56 56),(R u57 Z2927 57)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4023 u90 90),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R (R Z1314 u28 28) u58 58),(R Z2270 u124 124),(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨(R u71 Z748 71),Z4104,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1535,Z2560,Z3568⟩⟩,⟨⟨⟨Z190,Z3864,Z190,Z190⟩,Z958,(R Z1840 u44 44),Z2784⟩,⟨⟨Z447,Z3966,Z447,Z447⟩,(R u7 Z1149 7),(R u57 Z2080 57),(R u121 Z2980 121)⟩,⟨⟨Z598,Z4042,Z598,Z598⟩,Z1390,Z2346,Z3328⟩,⟨⟨Z795,Z4128,Z795,Z795⟩,Z1579,Z2594,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3707,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z869,Z4156,Z869,Z869⟩,(R u37 (R u1 Z1678 1) 37),Z2650⟩,⟨⟨(R u71 Z319 71),(R Z3910 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1020,(R u101 Z1892 101),(R u120 Z2839 120)⟩,⟨⟨(R Z491 u90 90),Z3990,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1209,(R Z2164 u110 110),(R u57 Z3112 57)⟩,⟨⟨Z675,(R Z4068 u96 96),Z675,Z675⟩,Z1487,Z2439,Z3412⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3763,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z891,Z1749,(R u120 Z2686 120)⟩,⟨⟨(R u7 Z344 7),Z3935,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1076,(R Z1957 u110 110),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z526,Z4009,Z526,Z526⟩,(R u57 Z1253 57),Z2221,Z3211⟩,⟨⟨(R u7 Z714 7),Z4088,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1510,(R u121 Z2516 121),Z3505⟩⟩,⟨⟨⟨Z163,Z3825,Z163,Z163⟩,Z926,Z1787,Z2758⟩,⟨⟨(R u65 Z415 65),Z3952,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1125,Z2052,(R u121 Z2932 121)⟩,⟨⟨Z573,(R Z4027 u90 90),Z573,Z573⟩,(R Z1362 u28 28),Z2276,(R u64 (R u60 Z3277 60) 64)⟩,⟨⟨Z759,Z4108,Z759,Z759⟩,(R (R Z1548 u90 90) u96 96),(R Z2566 u58 58),Z3574⟩⟩,⟨⟨⟨Z267,Z3875,Z267,Z267⟩,Z970,Z1845,(R u120 Z2791 120)⟩,⟨⟨Z454,Z3971,Z454,Z454⟩,(R u71 Z1165 71),(R u121 Z2102 121),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R Z621 u5 5),Z4048,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1428,Z2382,Z3337⟩,⟨⟨(R Z805 u96 96),Z4132,(R Z805 u96 96),(R Z805 u96 96)⟩,Z1594,Z2615,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3656,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),Z4139,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1604 u96 96),Z2632⟩,⟨⟨Z287,Z3897,Z287,Z287⟩,(R Z994 u28 28),Z1858,Z2796⟩,⟨⟨Z460,Z3978,Z460,Z460⟩,(R u71 Z1174 71),Z2124,(R u57 Z3013 57)⟩,⟨⟨Z632,Z4055,Z632,Z632⟩,Z1456,Z2411,Z3353⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3715,(R u65 Z63 65),(R u65 Z63 65)⟩,Z877,Z1712,(R u60 Z2661 60)⟩,⟨⟨(R u71 Z330 71),Z3919,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1032,(R u101 Z1901 101),Z2858⟩,⟨⟨Z499,Z3997,Z499,Z499⟩,(R u120 Z1224 120),(R Z2169 u110 110),(R u64 Z3160 64)⟩,⟨⟨Z684,(R Z4073 u96 96),Z684,Z684⟩,(R Z1498 u125 125),(R Z2483 u110 110),Z3433⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3783,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z906,Z1755,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z365 71),Z3940,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1098,(R u101 (R u71 Z1988 71) 101),(R u57 Z2920 57)⟩,⟨⟨Z540,Z4016,Z540,Z540⟩,(R u121 Z1280 121),Z2254,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u71 Z733 71),Z4093,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1515,(R u121 Z2532 121),Z3530⟩⟩,⟨⟨⟨Z181,Z3854,Z181,Z181⟩,Z943,Z1814,Z2772⟩,⟨⟨(R u65 Z430 65),Z3959,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u7 Z1135 7),(R u120 Z2057 120),(R u121 Z2938 121)⟩,⟨⟨Z586,Z4034,Z586,Z586⟩,Z1373,(R (R Z2325 u110 110) u125 125),Z3320⟩,⟨⟨Z775,Z4115,Z775,Z775⟩,Z1555,Z2587,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3665,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),Z4145,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u64 Z1616 64),Z2642⟩,⟨⟨Z291,Z3902,Z291,Z291⟩,Z1001,Z1868,Z2804⟩,⟨⟨Z473,Z3982,Z473,Z473⟩,Z1184,(R (R Z2140 u44 44) u58 58),(R u121 Z3037 121)⟩,⟨⟨Z644,Z4059,Z644,Z644⟩,Z1471,Z2418,Z3382⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3722,(R u65 Z67 65),(R u65 Z67 65)⟩,Z881,Z1727,(R u120 Z2674 120)⟩,⟨⟨Z334,Z3923,Z334,Z334⟩,Z1053,(R u37 Z1911 37),(R u120 Z2891 120)⟩,⟨⟨Z512,Z4001,Z512,Z512⟩,(R u57 Z1239 57),(R Z2194 u44 44),(R Z3183 u58 58)⟩,⟨⟨(R Z700 u110 110),Z4079,(R Z700 u110 110),(R Z700 u110 110)⟩,Z1502,(R (R Z2487 u110 110) u128 128),Z3445⟩⟩,⟨⟨⟨Z156,Z3792,Z156,Z156⟩,(R Z914 u90 90),Z1759,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z369 71),Z3944,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1107,Z2011,(R u57 Z2924 57)⟩,⟨⟨Z547,(R Z4020 u90 90),Z547,Z547⟩,(R (R Z1311 u28 28) u58 58),Z2262,(R Z3263 u125 125)⟩,⟨⟨(R u71 Z742 71),Z4101,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1519,Z2548,Z3563⟩⟩,⟨⟨⟨Z186,Z3861,Z186,Z186⟩,Z950,Z1828,(R u120 Z2780 120)⟩,⟨⟨Z443,Z3963,Z443,Z443⟩,(R u7 Z1143 7),(R u57 Z2070 57),(R (R u121 Z2945 121) u125 125)⟩,⟨⟨Z595,Z4039,Z595,Z595⟩,Z1384,Z2340,Z3324⟩,⟨⟨Z785,Z4121,Z785,Z785⟩,Z1564,Z2591,Z3614⟩⟩⟩,⟨⟨⟨⟨Z35,Z3689,Z35,Z35⟩,⟨Z865,Z4151,Z865,Z865⟩,(R u37 (R u1 Z1666 1) 37),Z2646⟩,⟨⟨(R u7 Z304 7),Z3906,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1017,(R u37 (R Z1888 u5 5) 37),(R u120 Z2834 120)⟩,⟨⟨Z484,Z3987,Z484,Z484⟩,Z1199,Z2152,(R u121 Z3041 121)⟩,⟨⟨(R Z651 u69 69),(R Z4065 u96 96),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1476,Z2430,Z3388⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3753,(R u65 Z71 65),(R u65 Z71 65)⟩,Z885,Z1734,(R u120 Z2680 120)⟩,⟨⟨(R u7 Z341 7),Z3927,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1072 u69 69),(R u101 Z1937 101),(R u120 Z2898 120)⟩,⟨⟨Z522,Z4005,Z522,Z522⟩,(R u57 Z1248 57),Z2218,(R (R (R Z3207 u110 110) u125 125) u128 128)⟩,⟨⟨(R Z704 u110 110),Z4085,(R Z704 u110 110),(R Z704 u110 110)⟩,Z1506,(R u57 Z2497 57),Z3477⟩⟩,⟨⟨⟨Z160,Z3820,Z160,Z160⟩,Z919,Z1763,(R u101 Z2742 101)⟩,⟨⟨(R u1 Z389 1),Z3948,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1121,Z2048,(R u57 Z2928 57)⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4024 u90 90),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1341,(R Z2273 u124 124),(R u64 (R u60 Z3271 60) 64)⟩,⟨⟨(R u71 Z749 71),Z4105,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1536,(R Z2562 u58 58),Z3569⟩⟩,⟨⟨⟨Z247,Z3866,Z247,Z247⟩,Z961,(R Z1842 u44 44),Z2786⟩,⟨⟨Z450,Z3967,Z450,Z450⟩,(R u71 Z1158 71),(R u121 Z2093 121),(R (R Z2998 u90 90) u124 124)⟩,⟨⟨Z599,Z4043,Z599,Z599⟩,Z1391,Z2347,Z3331⟩,⟨⟨Z797,Z4129,Z797,Z797⟩,Z1590,Z2597,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3708,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z871,Z4157,Z871,Z871⟩,(R u101 (R u65 Z1692 65) 101),Z2651⟩,⟨⟨(R u71 Z320 71),Z3914,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1021,(R u101 Z1895 101),(R u120 Z2841 120)⟩,⟨⟨Z493,Z3991,Z493,Z493⟩,(R u120 Z1212 120),(R Z2165 u110 110),(R u57 Z3118 57)⟩,⟨⟨Z678,(R Z4069 u96 96),Z678,Z678⟩,Z1490,Z2466,Z3413⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3775,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z894,Z1750,Z2689⟩,⟨⟨(R u71 Z361 71),Z3936,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1080,(R u37 (R u7 Z1962 7) 37),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z529,Z4010,Z529,Z529⟩,(R u121 Z1274 121),Z2222,(R u64 Z3214 64)⟩,⟨⟨(R u7 Z716 7),Z4089,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1511,(R u121 Z2519 121),Z3509⟩⟩,⟨⟨⟨Z164,Z3830,Z164,Z164⟩,Z932,Z1788,Z2760⟩,⟨⟨(R u65 Z418 65),Z3953,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1126,(R u120 Z2053 120),(R u121 Z2933 121)⟩,⟨⟨Z574,(R Z4028 u90 90),Z574,Z574⟩,(R Z1363 u28 28),(R u37 Z2278 37),(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨Z764,Z4109,Z764,Z764⟩,(R (R Z1549 u90 90) u96 96),(R Z2567 u58 58),Z3577⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3876,(R Z269 u5 5),(R Z269 u5 5)⟩,Z973,Z1846,(R u120 Z2792 120)⟩,⟨⟨Z455,Z3972,Z455,Z455⟩,(R u71 Z1167 71),(R u121 Z2106 121),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z626,Z4049,Z626,Z626⟩,(R (R (R Z1442 u90 90) u96 96) u124 124),Z2383,Z3339⟩,⟨⟨Z811,Z4133,Z811,Z811⟩,Z1595,Z2616,Z3645⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475748 ok2475748)
