import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2368967 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3227973) (lf 286725) (lf 286725)) (lf 123705863954585) (lf 140200551866551) (lf 53332689952801)) (node (node (lf 385055) (lf 16912449543) (lf 385055) (lf 385055)) (lf 11208532105) (lf 745551) (lf 68726792478765)) (node (node (lf 117108525670547) (lf 117659824472116) (lf 117108525670547) (lf 117108525670547)) (lf 4362477585) (lf 14698569875) (lf 16443547829)) (node (node (lf 10404369013426501148690) (lf 1695944) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12953526425) (lf 9224371956933029675162) (lf 9445881521099734106302))) (node (node (node (lf 1409359877) (lf 3277149) (lf 1409359877) (lf 1409359877)) (lf 2617548835) (lf 12953575609) (lf 9445746397715736690848)) (node (node (lf 2214731785) (lf 117657945423896) (lf 2214731785) (lf 2214731785)) (lf 102815948431523) (lf 5436448837) (lf 1957999)) (node (node (lf 30238247673875) (lf 15302311990) (lf 30238247673875) (lf 30238247673875)) (lf 12282405043) (lf 9003002017000365523092) (lf 8523849851)) (node (node (lf 10805813403) (lf 1884239) (lf 10805813403) (lf 10805813403)) (lf 12550840477) (lf 68725718491165) (lf 3227907))) (node (node (node (lf 73735) (lf 10201653272) (lf 73735) (lf 73735)) (lf 1351717) (lf 1459208065340948484) (lf 1099004218327990436)) (node (node (lf 5570207763) (lf 116558702215196) (lf 5570207763) (lf 5570207763)) (lf 486415151055323148) (lf 1695823) (lf 893009)) (node (node (lf 118209782145171) (lf 139650460008506) (lf 118209782145171) (lf 118209782145171)) (lf 12148170901) (lf 9076770979996205891734) (lf 17114816699)) (node (node (lf 6375858207) (lf 139652339056726) (lf 6375858207) (lf 6375858207)) (lf 1135012671697289372) (lf 121510330736797) (lf 3326223))) (node (node (node (lf 110511187435657) (lf 1597575) (lf 110511187435657) (lf 110511187435657)) (lf 125906229502117) (lf 8486430125394151096454) (lf 7449960547)) (node (node (lf 46732801122323) (lf 116559775957036) (lf 46732801122323) (lf 46732801122323)) (lf 7449600047) (lf 123709085556881) (lf 2007219)) (node (node (lf 119307817394327) (lf 1597519) (lf 119307817394327) (lf 119307817394327)) (lf 105015642742935) (lf 1794139) (lf 9445872513900345131228)) (node (lf 35736342732825) (lf 69823216705583) (lf 105784551419033653416149022) (lf 3277089)))) (node (node (node (node (lf 9518817198302440767492) (lf 3293511) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123705863938201) (lf 140200551833759) (lf 53332488618016)) (node (node (lf 1187975) (lf 85772107743256) (lf 1187975) (lf 1187975)) (lf 101166882275492) (lf 876635) (lf 68726792233005)) (node (node (lf 117108525703317) (lf 138550545711156) (lf 117108525703317) (lf 117108525703317)) (lf 11879686289) (lf 50583239802948) (lf 974935)) (node (node (lf 120407060603027) (lf 1867976) (lf 120407060603027) (lf 120407060603027)) (lf 549473243359494186) (lf 53332555816989) (lf 9408965512754617893054))) (node (node (node (lf 2483200005) (lf 3277151) (lf 2483200005) (lf 2483200005)) (lf 2886000675) (lf 17248559281) (lf 15504023779)) (node (node (lf 5436088337) (lf 138548666662936) (lf 5436088337) (lf 5436088337)) (lf 129205167022243) (lf 6241755205) (lf 13503584176538449985582)) (node (node (lf 47832446984211) (lf 105565599039546) (lf 47832446984211) (lf 47832446984211)) (lf 12550856883) (lf 531476438915366982) (lf 8523833451)) (node (node (lf 10805813397) (lf 17046683727) (lf 10805813397) (lf 10805813397)) (lf 16980074653) (lf 139103322218715) (lf 3293443))) (node (node (node (lf 1122439) (lf 11543830572) (lf 1122439) (lf 1122439)) (lf 11611185315) (lf 125908377215173) (lf 131407143297191)) (node (node (lf 10403094675) (lf 15436316700) (lf 10403094675) (lf 10403094675)) (lf 15906250925) (lf 909391) (lf 1007735)) (node (node (lf 7896026205551422750854) (lf 12885549120) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12148056213) (lf 119311441764553) (lf 68727732019293)) (node (node (lf 14966595743) (lf 139653010145376) (lf 14966595743) (lf 14966595743)) (lf 35738356244535) (lf 9298167940976811344028) (lf 3277077))) (node (node (node (lf 1155085) (lf 1105999) (lf 1155085) (lf 1155085)) (lf 30239724199971) (lf 110514274869385) (lf 16040960235)) (node (node (lf 46730922074117) (lf 15436447788) (lf 46730922074117) (lf 46730922074117)) (lf 11745452199) (lf 1008921229322190992) (lf 2023603)) (node (node (lf 119309428007061) (lf 14362894422) (lf 119309428007061) (lf 119309428007061)) (lf 9076626847213796245654) (lf 6241869851) (lf 572024230805094462)) (node (lf 53330676293661) (lf 96111964126363120197550110) (lf 140202833862875) (lf 3211559)))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 1597573) (lf 1597573)) (lf 106113677861009) (lf 1581121) (lf 123710025113761)) (node (node (lf 1433735) (lf 102264782405656) (lf 1433735) (lf 1433735)) (lf 101166882259080) (lf 1794253) (lf 139104127590605)) (node (node (lf 99516339626117) (lf 12214362166) (lf 99516339626117) (lf 99516339626117)) (lf 3691421747) (lf 119311307530437) (lf 7986667575)) (node (node (lf 981871590655615122) (lf 14227767375) (lf 981871590655615122) (lf 981871590655615122)) (lf 12819325107) (lf 68725987057749) (lf 141304224555201))) (node (node (node (lf 11074084997) (lf 3342691) (lf 11074084997) (lf 11074084997)) (lf 11476967587) (lf 581699) (lf 15504007331)) (node (node (lf 11879456905) (lf 100066027552796) (lf 11879456905) (lf 11879456905)) (lf 1053944579064422562) (lf 7315496973) (lf 140203773452463)) (node (node (lf 84023517546408279781031942) (lf 12482895930) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12550824083) (lf 122610110881991) (lf 8255135803)) (node (node (lf 2214846491) (lf 15302557780) (lf 2214846491) (lf 2214846491)) (lf 12953428125) (lf 139103053766813) (lf 3227913))) (node (node (node (lf 1122313) (lf 12214919222) (lf 1122313) (lf 1122313)) (lf 125906229436579) (lf 125908377182341) (lf 1071983720075411622)) (node (node (lf 12013723795) (lf 100067101294636) (lf 12013723795) (lf 12013723795)) (lf 3288719399) (lf 1958095) (lf 1007699)) (node (node (lf 17593863946260) (lf 123158187999296) (lf 17593863946260) (lf 17593863946260)) (lf 279253416822489110) (lf 119311441666201) (lf 8389492828)) (node (node (lf 12819095703) (lf 16913318012) (lf 12819095703) (lf 12819095703)) (lf 35738356211759) (lf 1826911) (lf 3277079))) (node (node (node (lf 95118293082253) (lf 14362001415) (lf 95118293082253) (lf 95118293082253)) (lf 15503515811) (lf 972891882211819716) (lf 16040943843)) (node (node (lf 46732801122309) (lf 102266661453876) (lf 46732801122309) (lf 46732801122309)) (lf 16040452263) (lf 5704933395) (lf 1859795)) (node (node (lf 7969822186296669536392) (lf 1867971) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416639157) (lf 14967087323) (lf 141304358887647)) (node (lf 53330676293649) (lf 140200686117051) (lf 140202699612375) (lf 3195179)))) (node (node (node (node (lf 1597587) (lf 3211601) (lf 1597587) (lf 1597587)) (lf 7084274890716363292816) (lf 4362584096) (lf 9445746397716005191888)) (node (node (lf 927837191354318982) (lf 13423018008) (lf 927837191354318982) (lf 927837191354318982)) (lf 58827831877675) (lf 1925315) (lf 1135037413930598572)) (node (node (lf 6641530511650192507012) (lf 13893025846) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959873587) (lf 9003002018649834406084) (lf 16577781975)) (node (node (lf 18143888236565) (lf 15033172047) (lf 18143888236565) (lf 18143888236565)) (lf 12953542829) (lf 68725987057693) (lf 141304157438144))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (lf 15235080355) (lf 1630403) (lf 130307497435301)) (node (node (lf 7674638256168252833928) (lf 13087506460) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941055082509) (lf 14832738501) (lf 7449976913)) (node (node (lf 100615985504407) (lf 123157785346106) (lf 100615985504407) (lf 100615985504407)) (lf 3557179428) (lf 122609976533143) (lf 16980599003)) (node (node (lf 2080595991) (lf 123159664394326) (lf 2080595991) (lf 2080595991)) (lf 16980025517) (lf 139103322218701) (lf 3162383))) (node (node (node (lf 10268778629) (lf 12886007872) (lf 10268778629) (lf 10268778629)) (lf 12148056197) (lf 1630279) (lf 1925227)) (node (node (lf 1220629) (lf 13087637548) (lf 1220629) (lf 1220629)) (lf 4228243499) (lf 6510223377) (lf 2023669)) (node (node (lf 88520954929301) (lf 139650862661696) (lf 88520954929301) (lf 88520954929301)) (lf 531458844581478422) (lf 123709622395033) (lf 17249050861)) (node (lf 1318945) (lf 69823350956063) (lf 53332690001951) (lf 3277083))) (node (node (node (lf 918828892453707908) (lf 1867783) (lf 918828892453707908) (lf 918828892453707908)) (lf 127005875298467) (lf 972891882211819656) (lf 9224444023324234498218)) (node (node (lf 86321931657363) (lf 13423247412) (lf 86321931657363) (lf 86321931657363)) (lf 35737416622125) (lf 14698586323) (lf 16980549861)) (node (node (lf 32437539397651) (lf 16913031292) (lf 32437539397651) (lf 32437539397651)) (lf 12416639129) (lf 16846151899) (lf 140204578824383)) (node (lf 88521357631641) (lf 140200686117039) (lf 9371954918371161129118) (lf 3277119))))) (node (node (node (node (node (lf 548869) (lf 3342661) (lf 548869) (lf 548869)) (lf 123708011454623) (lf 140200551866543) (lf 53332622934096)) (node (node (lf 647199) (lf 16912539772) (lf 647199) (lf 647199)) (lf 11879637129) (lf 876623) (lf 8389501005)) (node (node (lf 117110136283283) (lf 123157382692916) (lf 117110136283283) (lf 117110136283283)) (lf 11879702701) (lf 8043744303020015894674) (lf 16443416757)) (node (node (lf 87421711769747) (lf 14228717652) (lf 87421711769747) (lf 87421711769747)) (lf 864792845495992472) (lf 1810525) (lf 9445881521099733975230))) (node (node (node (lf 2483101701) (lf 3342685) (lf 2483101701) (lf 2483101701)) (lf 2885984291) (lf 12953575585) (lf 9445746396616225063072)) (node (node (lf 3288473609) (lf 123155503644696) (lf 3288473609) (lf 3288473609)) (lf 129205167038635) (lf 6241787981) (lf 8523735147)) (node (node (lf 30238650343447) (lf 15436529718) (lf 30238650343447) (lf 30238650343447)) (lf 12550840499) (lf 9003002018649834291348) (lf 8389615723)) (node (node (lf 10537361557) (lf 1884367) (lf 10537361557) (lf 10537361557)) (lf 16980074677) (lf 105180088500219139439820828) (lf 3252619))) (node (node (node (lf 188423) (lf 10469212167) (lf 188423) (lf 188423)) (lf 29140078338083) (lf 117111747322053) (lf 9003074083391570215076)) (node (node (lf 1812127763) (lf 117658213859356) (lf 1812127763) (lf 1812127763)) (lf 486415151055273996) (lf 663631) (lf 892977)) (node (node (lf 118209782210711) (lf 12885450816) (lf 118209782210711) (lf 118209782210711)) (lf 99517816152213) (lf 9076798002144061472918) (lf 16846250171)) (node (node (lf 10805829787) (lf 15302656096) (lf 10805829787) (lf 10805829787)) (lf 1135009372759752860) (lf 139103053717661) (lf 3178773))) (node (node (node (lf 13490069641) (lf 1638407) (lf 13490069641) (lf 13490069641)) (lf 125905692565637) (lf 8486466157489704943750) (lf 7449960491)) (node (node (lf 29139004497941) (lf 117659287601196) (lf 29139004497941) (lf 29139004497941)) (lf 11879702695) (lf 123709085524113) (lf 2056439)) (node (node (lf 119307280507017) (lf 14227767363) (lf 119307280507017) (lf 119307280507017)) (lf 7010591510958326464662) (lf 6376104027) (lf 2089087)) (node (lf 53328528777241) (lf 69823216705567) (lf 105785658228184424664121374) (lf 3178789)))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 1106053) (lf 1106053)) (lf 106113677893777) (lf 7084410014100092207262) (lf 123710025212113)) (node (node (lf 1302673) (lf 94568200896536) (lf 1302673) (lf 1302673)) (lf 96768164659336) (lf 12175328519692063703106) (lf 139104127639781)) (node (node (lf 99516071190661) (lf 139650057355316) (lf 99516071190661) (lf 99516071190661)) (lf 12953460881) (lf 50583239802900) (lf 974903)) (node (node (lf 120409073885339) (lf 1884360) (lf 120409073885339) (lf 120409073885339)) (lf 549473243359494170) (lf 68725718605909) (lf 141304359002337))) (node (node (node (lf 4630683653) (lf 3318163) (lf 4630683653) (lf 4630683653)) (lf 6644097059) (lf 9445602264933327044768) (lf 15772459235)) (node (node (lf 5436219409) (lf 139648178307096) (lf 5436219409) (lf 5436219409)) (lf 837765199746654370) (lf 7315497029) (lf 140203773485287)) (node (node (lf 47832447049751) (lf 12482797626) (lf 47832447049751) (lf 47832447049751)) (lf 12282388643) (lf 531476438915366934) (lf 8523833435)) (node (node (lf 14832378013) (lf 17047347326) (lf 14832378013) (lf 14832378013)) (lf 12953493677) (lf 123709890977949) (lf 3326211))) (node (node (node (lf 1237127) (lf 12080021511) (lf 1237127) (lf 1237127)) (lf 12148056227) (lf 117111478853765) (lf 135805189808295)) (node (node (lf 12013707411) (lf 138548935098396) (lf 12013707411) (lf 12013707411)) (lf 8707655931444491223180) (lf 1712335) (lf 974947)) (node (node (lf 1253401) (lf 13893107776) (lf 1253401) (lf 1253401)) (lf 9002839869819446395028) (lf 119311441764505) (lf 68727664902236)) (node (node (lf 10671579287) (lf 1884388) (lf 10671579287) (lf 10671579287)) (lf 35738356244527) (lf 9298167940976811278492) (lf 3326229))) (node (node (node (lf 9887797112474236461060) (lf 1695879) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1324083581831888902) (lf 119311039013061) (lf 15906726115)) (node (node (lf 46732801155093) (lf 138550008840236) (lf 46732801155093) (lf 46732801155093)) (lf 12819226795) (lf 1728595) (lf 2056419)) (node (node (lf 6789122479188201341064) (lf 15033172035) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9076653869361651826838) (lf 8255168603) (lf 572024230804963390)) (node (lf 35736342700049) (lf 96114251527134608856825886) (lf 123710025195679) (lf 3227943)))) (node (node (node (node (lf 1204359) (lf 3260747) (lf 1204359) (lf 1204359)) (lf 123705863905425) (lf 35738356162593) (lf 141302345490593)) (node (node (lf 1433759) (lf 105563317338136) (lf 1433759) (lf 1433759)) (lf 1400875) (lf 1925325) (lf 139104127590573)) (node (node (lf 117108525670533) (lf 13087719478) (lf 117108525670533) (lf 117108525670533)) (lf 3959857203) (lf 117112149942421) (lf 17114783975)) (node (node (lf 981886983952629915) (lf 14228774996) (lf 981886983952629915) (lf 981886983952629915)) (lf 12819325099) (lf 53332555767837) (lf 141304291885280))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (lf 12013838499) (lf 680003) (lf 15772442787)) (node (node (lf 14026940553) (lf 102265050841116) (lf 14026940553) (lf 14026940553)) (lf 1417261) (lf 14027432133) (lf 1076488969238724782)) (node (node (lf 87421443301523) (lf 13893058618) (lf 87421443301523) (lf 87421443301523)) (lf 6863008549520194945170) (lf 119311441649815) (lf 114248139091603012690067514)) (node (node (lf 2214846487) (lf 15436775508) (lf 2214846487) (lf 2214846487)) (lf 16980123821) (lf 123709890928845) (lf 3178765))) (node (node (node (lf 1188959098322862084) (lf 12482723847) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 12148121765) (lf 7822338331541218279556) (lf 1108012517094375590)) (node (node (lf 14161207443) (lf 102266124582956) (lf 14161207443) (lf 14161207443)) (lf 4228259887) (lf 1712209) (lf 1007667)) (node (node (lf 13745371906056) (lf 15302393920) (lf 13745371906056) (lf 13745371906056)) (lf 531458844581576742) (lf 123709622493385) (lf 139105067180253)) (node (node (lf 14966579351) (lf 17047535742) (lf 14966579351) (lf 14966579351)) (lf 35738356211743) (lf 53332690034775) (lf 3326231))) (node (node (node (lf 95118293049477) (lf 14362402902) (lf 95118293049477) (lf 95118293049477)) (lf 12282355879) (lf 7969930299079227113608) (lf 16846282987)) (node (node (lf 83417800140907063963435012) (lf 105565196386356) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040583343) (lf 6107619411) (lf 1859763)) (node (node (lf 7969822190145161576584) (lf 1884227) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107974297) (lf 14832853203) (lf 141304358887615)) (node (lf 87045020344130017658339344) (lf 106115691372719) (lf 140202699612319) (lf 3260715)))) (node (node (node (node (lf 1597603) (lf 3244369) (lf 1597603) (lf 1597603)) (lf 8265006124671624773776) (lf 35738289045536) (lf 8302034753247350751392)) (node (node (lf 1187857) (lf 10201194520) (lf 1187857) (lf 1187857)) (lf 10994736874783114616866) (lf 1925339) (lf 1067481769849749676)) (node (node (lf 7822230218758660702340) (lf 116560447045686) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3691405347) (lf 8117540287063797563540) (lf 16577781943)) (node (node (lf 51129237069845) (lf 15034081376) (lf 51129237069845) (lf 51129237069845)) (lf 12953542813) (lf 68725718556749) (lf 3162371))) (node (node (node (lf 13221798021) (lf 3219847) (lf 13221798021) (lf 13221798021)) (lf 12013887651) (lf 1728707) (lf 1099008066820260036)) (node (node (lf 1204243) (lf 13423050780) (lf 1204243) (lf 1204243)) (lf 59926672416805) (lf 15906480325) (lf 909393)) (node (node (lf 118208171548823) (lf 15302344762) (lf 118208171548823) (lf 118208171548823)) (lf 3557179412) (lf 9076798002144061571270) (lf 16980598971)) (node (node (lf 4228112411) (lf 15302574166) (lf 4228112411) (lf 4228112411)) (lf 16980025501) (lf 123709890863261) (lf 3211535))) (node (node (node (lf 110511187370117) (lf 548871) (lf 110511187370117) (lf 110511187370117)) (lf 15369412773) (lf 1468216364241534982) (lf 7449976939)) (node (node (lf 29138736029715) (lf 13423181868) (lf 29138736029715) (lf 29138736029715)) (lf 7449468971) (lf 12396644407632502292496) (lf 2056437)) (node (node (lf 101715094462613) (lf 1638467) (lf 101715094462613) (lf 101715094462613)) (lf 4353710854812276670486) (lf 1008925627905638600) (lf 17249050845)) (node (lf 35736342749213) (lf 34638576148527) (lf 69825498701855) (lf 3326235))) (node (node (node (lf 253969) (lf 1867911) (lf 253969) (lf 253969)) (lf 127005875364007) (lf 972891882211803272) (lf 1941613)) (node (node (lf 99516071190675) (lf 12080242740) (lf 99516071190675) (lf 99516071190675)) (lf 4362477615) (lf 14295916691) (lf 16980549845)) (node (node (lf 50031738724379) (lf 17046683715) (lf 50031738724379) (lf 50031738724379)) (lf 12953526453) (lf 14967070875) (lf 140204310257855)) (node (lf 106113677910173) (lf 140200686117023) (lf 9371950412022486253726) (lf 3350935))))) (node (node (node (node (node (lf 286739) (lf 3211591) (lf 286739) (lf 286739)) (lf 88521223381137) (lf 140200551866527) (lf 53332622934048)) (node (node (lf 647215) (lf 17046683655) (lf 647215) (lf 647215)) (lf 12416508041) (lf 745539) (lf 8389500973)) (node (node (lf 86321931657349) (lf 15302295604) (lf 86321931657349) (lf 86321931657349)) (lf 12953460911) (lf 1744981) (lf 2023543)) (node (node (lf 102815008792731) (lf 14362935382) (lf 102815008792731) (lf 102815008792731)) (lf 1531963) (lf 53332555817045) (lf 9445881521099197104318))) (node (node (node (lf 4630585349) (lf 3162463) (lf 4630585349) (lf 4630585349)) (lf 3422855203) (lf 12953526433) (lf 1859683)) (node (node (lf 5435957257) (lf 15302066200) (lf 5435957257) (lf 5435957257)) (lf 102816082649251) (lf 7315529805) (lf 8523735087)) (node (node (lf 47830836387863) (lf 138550679928886) (lf 47830836387863) (lf 47830836387863)) (lf 12148170915) (lf 1761367) (lf 8389615707)) (node (node (lf 10537361549) (lf 16912449615) (lf 10537361549) (lf 10537361549)) (lf 12550774941) (lf 105181121531399715726917660) (lf 3260675))) (node (node (node (lf 319495) (lf 10470088732) (lf 319495) (lf 319495)) (lf 29140078338053) (lf 125907840344261) (lf 1099008066820014244)) (node (node (lf 3422740499) (lf 123155772080156) (lf 3422740499) (lf 3422740499)) (lf 11879686315) (lf 647239) (lf 7315529777)) (node (node (lf 6715326495144419672198) (lf 13087801408) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12416622757) (lf 9076798001593970114710) (lf 16846119099)) (node (node (lf 10805829783) (lf 15436873824) (lf 10805829783) (lf 10805829783)) (lf 1135012671294636188) (lf 139103053652125) (lf 3195157))) (node (node (node (lf 13490135177) (lf 1638535) (lf 13490135177) (lf 13490135177)) (lf 125906229436549) (lf 114912455614661) (lf 7181459499)) (node (node (lf 46731190542357) (lf 123156845821996) (lf 46731190542357) (lf 46731190542357)) (lf 12819243183) (lf 1008921229322191048) (lf 2023651)) (node (node (lf 88520954912905) (lf 14228676692) (lf 88520954912905) (lf 88520954912905)) (lf 9076653869361651925158) (lf 6241869907) (lf 69827243663423)) (node (lf 35736342732817) (lf 69823216672815) (lf 105785658223678075989245982) (lf 3195173)))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 1204357) (lf 1204357)) (lf 123705863938193) (lf 9371810785588751483038) (lf 141302345490653)) (node (node (lf 1433745) (lf 98966247473176) (lf 1433745) (lf 1433745)) (lf 101166211170440) (lf 1695949) (lf 130307900350637)) (node (node (lf 117108257235077) (lf 102266795671606) (lf 117108257235077) (lf 117108257235077)) (lf 864788446912544912) (lf 46734747664404) (lf 8523800663)) (node (node (lf 120409073868947) (lf 16913072252) (lf 120409073868947) (lf 120409073868947)) (lf 549473243359428634) (lf 68725718605853) (lf 141304359002305))) (node (node (node (lf 4630814725) (lf 3342687) (lf 4630814725) (lf 4630814725)) (lf 6644129827) (lf 1597507) (lf 15369789603)) (node (node (lf 11879456909) (lf 94568469331996) (lf 11879456909) (lf 11879456909)) (lf 1053937981860438178) (lf 7315628109) (lf 131407411994799)) (node (node (lf 84022336846697872777953286) (lf 13087752250) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12282388627) (lf 531472590289027094) (lf 8523833403)) (node (node (lf 14832345237) (lf 117661971955796) (lf 14832345237) (lf 14832345237)) (lf 12953493661) (lf 139103053766869) (lf 3350935))) (node (node (node (lf 1368199) (lf 12080701492) (lf 1368199) (lf 1368199)) (lf 15369281699) (lf 125907571875973) (lf 1108016365720846534)) (node (node (lf 14161191059) (lf 139648446742556) (lf 14161191059) (lf 14161191059)) (lf 1433647) (lf 1695943) (lf 974931)) (node (node (lf 18143619768341) (lf 116561118134336) (lf 18143619768341) (lf 18143619768341)) (lf 1499191) (lf 123709622509769) (lf 8389607532)) (node (node (lf 12819095707) (lf 16913301628) (lf 12819095707) (lf 12819095707)) (lf 35738356244511) (lf 9298154428528259072156) (lf 3211543))) (node (node (node (lf 9887797121270329483268) (lf 14227767303) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11745419427) (lf 114912455598217) (lf 16846266603)) (node (node (lf 29139004465157) (lf 139649520484396) (lf 29139004465157) (lf 29139004465157)) (lf 16040452267) (lf 5839167571) (lf 2056403)) (node (node (lf 7969714099905612644488) (lf 15033983072) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9076653868811560468630) (lf 6376087579) (lf 572024230268092478)) (node (lf 53328528744465) (lf 96114251522628260181950494) (lf 140202833862871) (lf 3309863)))) (node (node (node (node (lf 1335431) (lf 3293515) (lf 1335431) (lf 1335431)) (lf 123708011454617) (lf 35738289045536) (lf 141302345474265)) (node (node (lf 1695903) (lf 10201096216) (lf 1695903) (lf 1695903)) (lf 32438747504683) (lf 1925327) (lf 130307497500845)) (node (node (lf 117110136348821) (lf 13423263798) (lf 117110136348821) (lf 117110136348821)) (lf 3557187619) (lf 121510599237829) (lf 17114783959)) (node (node (lf 981886983952621714) (lf 14362001487) (lf 981886983952621714) (lf 981886983952621714)) (lf 9224227823600260169882) (lf 68725987057741) (lf 141304291885248))) (node (node (node (lf 13221601413) (lf 3309935) (lf 13221601413) (lf 13221601413)) (lf 15235063971) (lf 811075) (lf 8634112179769926238370)) (node (node (lf 11879587985) (lf 105563585773596) (lf 11879587985) (lf 11879587985)) (lf 59926672416811) (lf 14832771277) (lf 1144045712696787118)) (node (node (lf 100615582834835) (lf 116560715481146) (lf 100615582834835) (lf 100615582834835)) (lf 1482805) (lf 122609976631495) (lf 17114833147)) (node (node (lf 4228128799) (lf 138552693194836) (lf 4228128799) (lf 4228128799)) (lf 16980123805) (lf 139103322218709) (lf 3244301))) (node (node (node (lf 9731907717) (lf 12483354682) (lf 9731907717) (lf 9731907717)) (lf 11611185285) (lf 8412634141899923931268) (lf 1108016365720617126)) (node (node (lf 12013756563) (lf 105564659515436) (lf 12013756563) (lf 12013756563)) (lf 7449485359) (lf 6510223437) (lf 679987)) (node (node (lf 17593863946248) (lf 15436611648) (lf 17593863946248) (lf 17593863946248)) (lf 531458844581576726) (lf 123709622493337) (lf 16980599021)) (node (node (lf 14966841503) (lf 139654889193596) (lf 14966841503) (lf 14966841503)) (lf 69823350956087) (lf 69825498701915) (lf 3195163))) (node (node (node (lf 918820095555379332) (lf 15033171975) (lf 918820095555379332) (lf 918820095555379332)) (lf 15503581351) (lf 936859236700815496) (lf 16040943787)) (node (node (lf 83418980732527781374738436) (lf 12080144436) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8781505959783715651750) (lf 5839151123) (lf 1728691)) (node (node (lf 7969822190145161560200) (lf 1884355) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12953526455) (lf 14832853147) (lf 141304358756543)) (node (lf 87046200935750735069642768) (lf 106115691372703) (lf 140202699579551) (lf 3309867)))) (node (node (node (node (lf 873787397950718084) (lf 3178845) (lf 873787397950718084) (lf 873787397950718084)) (lf 8265006124671624741008) (lf 35738289045536) (lf 9445746397716005191840)) (node (node (lf 2214731789) (lf 13892780056) (lf 2214731789) (lf 2214731789)) (lf 10994736881380318601250) (lf 1053962173398220994) (lf 1135037413930401964)) (node (node (lf 7822230220957683957892) (lf 117659958689846) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3691405331) (lf 9003002018649834406036) (lf 16577650871)) (node (node (lf 414348759850500116) (lf 1867855) (lf 414348759850500116) (lf 414348759850500116)) (lf 16980123835) (lf 51132995575837) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 3342715) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15235113123) (lf 1859779) (lf 1099008066820260004)) (node (node (lf 1543675923) (lf 10469629980) (lf 1543675923) (lf 1543675923)) (lf 216197523944275980) (lf 13758931085) (lf 909361)) (node (node (lf 118209782161559) (lf 15436562490) (lf 118209782161559) (lf 118209782161559)) (lf 29140413874196) (lf 8191327264458147414166) (lf 17114816747)) (node (node (lf 4228112407) (lf 15436791894) (lf 4228112407) (lf 4228112407)) (lf 16979959965) (lf 139103322218653) (lf 3244303))) (node (node (node (lf 13490004101) (lf 1597447) (lf 13490004101) (lf 13490004101)) (lf 15369281669) (lf 127008023060679) (lf 7315742819)) (node (node (lf 46730922074131) (lf 11543371820) (lf 46730922074131) (lf 46730922074131)) (lf 4228243495) (lf 123709085556937) (lf 2007267)) (node (node (lf 119307280507029) (lf 1638595) (lf 119307280507029) (lf 119307280507029)) (lf 105015777091735) (lf 1008925627905540248) (lf 16980549869)) (node (lf 35736342749209) (lf 34638576148511) (lf 69825364451415) (lf 3178785))) (node (node (node (lf 385041) (lf 1884167) (lf 385041) (lf 385041)) (lf 8486322024707295297670) (lf 647245) (lf 8389501035)) (node (node (lf 117108257235091) (lf 13893009460) (lf 117108257235091) (lf 117108257235091)) (lf 35737416605713) (lf 14698602707) (lf 16980549813)) (node (node (lf 50031738707987) (lf 17047249022) (lf 50031738707987) (lf 50031738707987)) (lf 106115288703129) (lf 14698569883) (lf 140203773386943)) (node (lf 123705863954589) (lf 105015911309487) (lf 1843297) (lf 3178821))))) (node (node (node (node (node (lf 548899) (lf 3227975) (lf 548899) (lf 548899)) (lf 106113677893785) (lf 140200551833775) (lf 53332622835744)) (node (node (lf 9961593105864873607174) (lf 17046757502) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 828759099600830600) (lf 876611) (lf 7315497005)) (node (node (lf 99516339658901) (lf 15436513332) (lf 99516339658901) (lf 99516339658901)) (lf 12953460909) (lf 51132995624981) (lf 1040503)) (node (node (lf 102814874558611) (lf 15034024032) (lf 102814874558611) (lf 102814874558611)) (lf 279255615845777434) (lf 68725987057755) (lf 9445881518900173848766))) (node (node (node (lf 2483134469) (lf 3211615) (lf 2483134469) (lf 2483134469)) (lf 6644080675) (lf 12953460897) (lf 1594332548849745954)) (node (node (lf 3288604689) (lf 15436283928) (lf 3288604689) (lf 3288604689)) (lf 129205167055019) (lf 5436448781) (lf 69826438324271)) (node (node (lf 47832447000599) (lf 139650191573046) (lf 47832447000599) (lf 47832447000599)) (lf 12148170899) (lf 52232641470487) (lf 8389615675)) (node (node (lf 14832345243) (lf 16913129596) (lf 14832345243) (lf 14832345243)) (lf 16980074669) (lf 123709890978005) (lf 3285391))) (node (node (node (lf 581639) (lf 11543085063) (lf 581639) (lf 581639)) (lf 1315075282931302404) (lf 112713432342661) (lf 131407143526599)) (node (node (lf 10134659219) (lf 15302098972) (lf 10134659219) (lf 10134659219)) (lf 130304007577771) (lf 778319) (lf 60480387940400)) (node (node (lf 7895918115861830975622) (lf 13423345728) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12416622741) (lf 123709622509781) (lf 2072701)) (node (node (lf 12819112095) (lf 138553498501216) (lf 12819112095) (lf 12819112095)) (lf 1564735) (lf 9298167940976811344076) (lf 3227925))) (node (node (node (lf 7379382255801213173892) (lf 1695751) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1368103) (lf 119310502125765) (lf 4501501009324950700074)) (node (node (lf 29138736029701) (lf 15302230060) (lf 29138736029701) (lf 29138736029701)) (lf 16040468655) (lf 941365585509941392) (lf 2023635)) (node (node (lf 101715094446217) (lf 14362001475) (lf 101715094446217) (lf 101715094446217)) (lf 9076653869361651925142) (lf 8255152219) (lf 572024230805094494)) (node (lf 53328528777233) (lf 69823216672799) (lf 123710025195735) (lf 3227941)))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 1335429) (lf 1335429)) (lf 123708011454621) (lf 9371806279240076607646) (lf 141302345490641)) (node (node (lf 1302663) (lf 100065759117336) (lf 1302663) (lf 1302663)) (lf 101166882275464) (lf 1679555) (lf 139104127639725)) (node (node (lf 117110136316053) (lf 105565330604086) (lf 117110136316053) (lf 117110136316053)) (lf 1466419) (lf 50583239688212) (lf 8523800631)) (node (node (lf 837756402579759250) (lf 17047289982) (lf 837756402579759250) (lf 837756402579759250)) (lf 549471593488007194) (lf 53332555767885) (lf 141304358772929))) (node (node (node (lf 10000343173) (lf 3309923) (lf 10000343173) (lf 10000343173)) (lf 11208532131) (lf 565315) (lf 15772475619)) (node (node (lf 10805715081) (lf 98966515908636) (lf 10805715081) (lf 10805715081)) (lf 1053944579064430763) (lf 6241755149) (lf 140203773485231)) (node (node (lf 84023517438318590189256710) (lf 13423296570) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12550824099) (lf 531476438915268630) (lf 8255266875)) (node (node (lf 8117288054694580748428) (lf 123159530176596) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 16980123829) (lf 121510733455517) (lf 3178761))) (node (node (node (lf 1630343) (lf 12214255623) (lf 1630343) (lf 1630343)) (lf 125905692565667) (lf 125908377247941) (lf 1108016365720846502)) (node (node (lf 10403111059) (lf 98967589650476) (lf 10403111059) (lf 10403111059)) (lf 3288719403) (lf 1827023) (lf 974899)) (node (node (lf 144128933447761928) (lf 117660629778496) (lf 144128933447761928) (lf 144128933447761928)) (lf 34638307680279) (lf 123709622509721) (lf 8389607516)) (node (node (lf 14966579355) (lf 17047519358) (lf 14966579355) (lf 14966579355)) (lf 69823350956091) (lf 9298167940976408625308) (lf 3227927))) (node (node (node (lf 86321394720901) (lf 14228185172) (lf 86321394720901) (lf 86321394720901)) (lf 12282290339) (lf 119310502109321) (lf 15906726059)) (node (node (lf 46732801187861) (lf 100067638165556) (lf 46732801187861) (lf 46732801187861)) (lf 12819226791) (lf 6107603027) (lf 2056371)) (node (node (lf 7969822190145161576596) (lf 1867843) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288719541) (lf 4501428942933745877018) (lf 572022031244836926)) (node (lf 53330676293657) (lf 106115691405495) (lf 140202833862815) (lf 3162411)))) (node (node (node (node (lf 1335443) (lf 3342667) (lf 1335443) (lf 1335443)) (lf 123708011454609) (lf 4362584112) (lf 141302345474257)) (node (node (lf 1695919) (lf 13087473688) (lf 1695919) (lf 1695919)) (lf 32438613270563) (lf 1794243) (lf 139104127393965)) (node (node (lf 117110136283269) (lf 12214460470) (lf 117110136283269) (lf 117110136283269)) (lf 3557187603) (lf 119311307415701) (lf 17114783927)) (node (node (lf 1286173) (lf 14362992726) (lf 1286173) (lf 1286173)) (lf 12953542837) (lf 53332555702301) (lf 141304291655872))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (lf 11476983971) (lf 1614019) (lf 125909316706469)) (node (node (lf 14027071633) (lf 10469531676) (lf 14027071633) (lf 14027071633)) (lf 59926403964965) (lf 15906513101) (lf 909421)) (node (node (lf 118207768879251) (lf 117660227125306) (lf 118207768879251) (lf 118207768879251)) (lf 29140480991253) (lf 118211661586583) (lf 16980599019)) (node (node (lf 6375612447) (lf 139652204838996) (lf 6375612447) (lf 6375612447)) (lf 12148121757) (lf 123709890928797) (lf 3326221))) (node (node (node (lf 110510650499205) (lf 12885426183) (lf 110510650499205) (lf 110510650499205)) (lf 15369347237) (lf 8412670172895966150788) (lf 9076870067985174806694)) (node (node (lf 7748434236364146507923) (lf 11543273516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3154468903) (lf 53331750395921) (lf 549504032302579762)) (node (node (lf 17593863929864) (lf 138551351017536) (lf 17593863929864) (lf 17593863929864)) (lf 531454995955236886) (lf 119311307448473) (lf 141304224653533)) (node (lf 8191210140627843104918) (lf 69823350956079) (lf 69825498701911) (lf 3244315))) (node (node (node (lf 918828891648401540) (lf 15033491552) (lf 918828891648401540) (lf 918828891648401540)) (lf 15503646887) (lf 972888033719779464) (lf 15772442795)) (node (node (lf 83418980840616371454885892) (lf 13087703092) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1450033) (lf 14430150867) (lf 9224480056518695862450)) (node (node (lf 1269787) (lf 16912449603) (lf 1269787) (lf 1269787)) (lf 106115288719513) (lf 14967070931) (lf 140204578824415)) (node (lf 87046201075363972919820304) (lf 140200686117047) (lf 8265145767599913156766) (lf 3244351)))) (node (node (node (node (lf 1089541) (lf 3244381) (lf 1089541) (lf 1089541)) (lf 1335331) (lf 4362469408) (lf 9445746397716005126304)) (node (node (lf 5435957261) (lf 116558433779736) (lf 5435957261) (lf 5435957261)) (lf 102816082665643) (lf 1679437) (lf 1135037413527748780)) (node (node (lf 1237015) (lf 123157516910646) (lf 1237015) (lf 1237015)) (lf 3959840803) (lf 9002984002601856041108) (lf 2056315)) (node (node (lf 414348759850500108) (lf 1867983) (lf 414348759850500108) (lf 414348759850500108)) (lf 12550840493) (lf 68725718556701) (lf 3195139))) (node (node (node (lf 1105927) (lf 10200743943) (lf 1105927) (lf 1105927)) (lf 8338730055520019054755) (lf 1613893) (lf 1062975421309026468)) (node (node (lf 1812111379) (lf 13892812828) (lf 1812111379) (lf 1812111379)) (lf 486415151055323172) (lf 15906611405) (lf 7449747505)) (node (node (lf 100615985488019) (lf 138550948364346) (lf 100615985488019) (lf 100615985488019)) (lf 3557064724) (lf 9076798002144061571222) (lf 17114816731)) (node (node (lf 6375596055) (lf 138552827412566) (lf 6375596055) (lf 6375596055)) (lf 864793395117523100) (lf 139103053717709) (lf 3260687))) (node (node (node (lf 10268844169) (lf 1105987) (lf 10268844169) (lf 10268844169)) (lf 99517413499013) (lf 7896134315035445444742) (lf 7315742763)) (node (node (lf 29139004465171) (lf 13892943916) (lf 29139004465171) (lf 29139004465171)) (lf 7449468967) (lf 114912724066449) (lf 2007251)) (node (node (lf 88520954929289) (lf 1695811) (lf 88520954929289) (lf 88520954929289)) (lf 105015642841255) (lf 1008925627771322520) (lf 16980484317)) (node (lf 53330676293663) (lf 69823216705591) (lf 69825364418591) (lf 3244321))) (node (node (node (lf 647185) (lf 1884295) (lf 647185) (lf 647185)) (lf 11879637157) (lf 745549) (lf 7315742765)) (node (node (lf 99516339626131) (lf 116560312827956) (lf 99516339626131) (lf 99516339626131)) (lf 4362477613) (lf 14430134419) (lf 16443547861)) (node (node (lf 10404368998033204142098) (lf 1638479) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12416622745) (lf 16846119067) (lf 9445881521099734106334)) (node (lf 106113677910169) (lf 105015911309471) (lf 53332690051105) (lf 3195205))))))
set_option maxRecDepth 524288 in
private def p2368967 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac432745cf8c5219322e4c5cf092217225bbc2770c520d941b58653142604f422f8b0980ba2c225bac6cf06752dce390874e90ab215404c4b71959e0cea5b7c11f0ba214fa5b6c67505592dae37c825d0c790a86150823e96d3018c1474aeb8db21b745754b6789e6174c2944b658e421daa572c8390f360022400c83710011f7e4a8874712a61bfc3808799129a23cc57287de96c709dc5b0c065051d1f7e2c884ed0e121b6c36c8859129625244a18857150a180c3048b47125217442eb85d901d6038407880ef12b21e0c1e38403080a100404c890f01360c441a981f30fbe1f8441b88330f421efc0048269010d2b964a986ff129a164438088f31292250c26a86c115c91ec641b87b096bf1c4c31886f694d70dd45354b5d8a82150c27e85f896b703bc59fcb3f06752d66290851b09ee15725abc72716ab16643a74b53902e122a5a8c31106ad2d3e2d68580969b16dc2a9851a94db0da41b382ef14d9148e07581568a37146c36f852296971b8c1b24b4980ca11da5a3c5910a152d1622e8afb0c9a18bc24e4b438da2142a5a0c31106710cf619e8b3f8daa142a515c26f14552cf6093871106a91eee0f18608839f1eec0434195839e065259dc27706c92ce60a08368966f1c2c49348119022122a59ac1e108312cce09e8540966317fc0a84b2f83de054258fc0cf163d2cb61e38364965704f41bc8366965303ac2864b27888a18ea592c2ff083d2a9e39a897d13562a9c5928691139d2c9639a89cf0e6a25f44d58aa7164a11144c74b258dd61b6c31d4b238d2218f2590c26f06c9204e41087a789161e9c40942b185d208dc1584b1f839606524f8c6f90dd618ac4f88760963b11343204b1b86d2047c0a84aef8c522bba58ccb0104ba0a3431e8641097600cc22947c184021f0258bc13d06d12afe3148abe962b1a144f44b13808601141ab4b118dee0e5427c81cb03212c0e2d68b02961f03ac19f45758aea0642586c08707da2c2e3df88330ff12c2612e828c960f072405a8098960b002407a879b10721f0a581c4f90a412c0637f825d15ff11443204afd8df21cd431486ab0d16193c3c086790c7a09c413a83f104ae0aaa57dc5e715f313f429d4af78272026257ac24106712bce1ea841695e313e428c4aef849a18f2576c62b0c752bae13b865295d3043428f4ae780b6112c23b45398a7211ca572c74b0da21c94391850b0a12122c078880d8882203441c87fc8f3b1e74406848a95c704f422e854095c30c4c19c4adf90761e7a56ec7210e992b6e0e7857b0bf11dbe276852a8edb1dbc364876c95b31cb41c44ad78d9e1b4c3b54ad5840e08244a84ad38e1e0f7c1aa4ad18ab22aca567c6d30e9d2b362c185209597112431d4ac98e3a0d9a563c6f911492b1622e85449587061c522480f901e122a560c31907920e2a55fc45d0e32194a55ec25b06952aee201840501312ae63c58ab78bda1c543c14a138656284a55ac1090b861bec27b851c956708240b64ab18e761d044ea4aaf8bae1daa0d1c1a307292ab6200836695571bc428e4aa989ba188a51bc4490dfe093451b4aa78e6e1ce424e4aa587f20fec04c4aa384de0da2550c27301312a7e126828c953b18a431d4a9b8d2618f254cc4490c52190254bc69311492a5630c862303920862549c71708120d9a548c4bb09721d82547c27705192a3639a8760882b0f2420a4a8b8e820e52544c45d0e321502543c26f00392a16393874e950719243c44a8184e2255253fc6ff0892190253ec26f06560da253dc311067929e61fb87170f0129de00e8a75886e10e423b4a6b84e629ac1f98a738dd20daa538c26f06560d8a537c2e514db071c04c4a6b87e60d8a534c30504e60a3a533c3050131299627c851c94c711e423b84b308ad298610a816c948f1bfc378862d148e147a52fc4ed0a19297638a853e94b71bfc31e4a5988ba194a3eac83b0fa9295e2c9850e94ab095c1454a538aae03f40b847f190761fc2528c25311cd293e1bf838111e52936224847692cb259400e4a4b91f2096c4c44a4990de264c04c4a4781fa0072522c4fb01ad24b649688550039290e3c589509483254c10a89c28fe71f6441987f2947f156410a8172947b043c2ab817094771bf438189b494730dfc12d828c946f18b43204a358c661bda519c1cf032128c61ef876a945f021c24587bb145b20ec4074a2b86ca0da40e8814694531bc42888640944f16dc28e4a258b6a1472511c4f70a8128862c981e90c09287e39d86f6943b096c31e4a1b8c52193a50cc1cb019e051250bc5d70c0928560f0841e94270cb400e4a1189ee14fa507c32104ee0d9432986550c5e0bcc35a4a0d89f21bda0e6c1cd0b01282e2dd85ab0939282627b853a940f03f427d851c940b167c3a74a0384820a423e0c21301311ebe04380530f7220e43d747ad810e1eb43e04a018b32181213ec23704f927fe1c4874d056a105a4fec313067527ee28086f693f30024043879f10761eea4fbc0090f471e8c3d049f586220cea4f9c3f708020efa4f8c5a90b7212724f7c08b011a102a4f6c00909161e8441b881093d716d43b045cd893617324f4c7270e99279e10681fd0131279613b828e8933126400e49e38e22049c29649e1825617641e989df8a561b541aa49dd89aa165c30449db8b12174c30249d9889214624ebc2ff082d) (ReplayFast.packedGroup 6 0x205424540878f72021a3d4c7bd010d00263d480088f4b1e9400447ab8f560022507c371141d2a861bc8aa095fb004458c4a758e262bf24f0c71113c1291e21e8a4694c729d453147af80821eba4f8c43d13e12db63898b78969f13e45a74ae78aae2b9a569c31915a529a61ba8a689473019451c412d808604b2135c04504d5189e21a8626888310bc22046a989921aa22f2c4c70bc9178626385e08bc7131c2f140538082014a22dc04708b5136e26184da8263010c098412f808604ba585c40116152a6637f8a98960f133c5834b038df62c0a229c43708a5019e024806689cf132c27344e9899613a2272c4cb09c9051e02581468293012c0a441458096051213ec2e904f91ace26886b28bf3133c2fc45038876140a22ac43708a91ad626886b48c6b10f431a45fb899e17ea2fbc4cf0bed118e21c846288bf10e422f44618872118256dc2ed16d928662678ada8ccb012c50c44b58cca2e4c5e084b49797138c04c4bc996861d3a5e3c065131d2f163c7842a97871e3c32ec5ed0c3912d63eb8843116e22f44598a85096a19742c888b1119a23141fb89fd0f1e10ac075837711112f061cc8664977f1c6422e864c976b13b45d9c1270a552d2622e8b488f7f1efc0434adf80122b7c3e64ba98d421e225c9c3b10cc92c2e38b87410f110fa658583e885eb09d417a4a2d891628b4413479f8f3e00225bec055050d2b5630d855913012a1e2c8874a950717f43c94a6f816a29ba509c0eb06752796316823e8cbb1c1c32e8b72902f1c843a546658cca224c07589e5102e22d24f2c0eb0b3e2dc240bc3a50fbb27f449446658fba24a4332854315aa205a418c02d0f370024123879b10721f8a332c7dd1252199440bc8b50f43167c54246658fba24a42a189510f42199440b8a851292250c42b865d8b36162c189833b01e20384283865c902f1c14383870912b2253c4aa813d0a9e17b452e853d0dea1bb4541836c8cbb1c9c18986d70e9a0ce4113865d13d919963ee8929150a0f1c3ee89290e4e1e8442c894b035a205c5c689590e0e1c9c189894310ae0cec07880e10a0e2b6436b83390446199430a4817878e24a40388313067603640d7817707151f761d288b50faf167c5d947a1921e1e8445a87a381de27d23d0c7a3121d12d639383110e160cec54285070dae27f407080f106220ce411380090f4220dc3eb87ab0ff6205c393858b0b3612d424583dd0cca05fc1c747a39286215c1d289290e4e0c443858a85067603c407085070dae1d3419c82270cfa185600486270f561fec41845438b222a1225ac72706220d541c4838b13fa0ce411180c3037203c4214c17f00121e8c3eb428389c6186a0d6cb7d096a150c46a81ad115a03bc50941ad850610a42c181ad1722222a0d6c2830b062ea446f88490a0a1d1c5c98377035a279430a817500ca1f724f2c2830e8e0ddc46f884911b21e4c54389e511d10a0e141888b01d6284e2c18b708507160c5d485050e8e2e4c1bb842b035a236442488df0e8e14145c9837706160c1404c813902d601641418a1306c52ea61f78a8511a5150e5d4854317692ef638e814306cd150e2c185429777012c02688870e2e0db25dcc6730f0609cc5dbc6ef06c91f764c5898912ba1f725dacba90b0622d45d9c0ef16e12ea61d88ba890ab24cc42a4bb180ca05d25d4cba1074a24a25d0c58315092dde2c18b72867b03ac19e47dd8e362dda25acb7d096a1f7446d4b9181d62dc23eec7dd096a160c1cc8a0b950a24ba406cb1f02d9143e28780868fbb12d44a341f3810e07cc287c7b910721f7225acb7d0b0612d45d08b911762235c46e88d911be222c0758ba91416196419e850b0a1e1b44277802d101a1d2a5d8c58307622ea65ad888901d60cf4285850f04821b4421f874b0cf619144634b918b062ea45c88b5b11592e463a3850517262e425d7c6ab0f012e462ac838100ca2e425d6c0ef0675188626784cb0c412eae0258049147d2ea62c183b10a870e642a14ba781de27f25d2c2550521150e5ad8a85116514f629e86e70a851f9641d87e497471c6422e8542901b1a0c406848a974312d45d0858316fa2a1446987470a0a0e6c2e44ba18e8e141425a83b10b910fae1f58b0b9616021a3dfc8330f7d2cde3838b36973f09041454b9d8e121c2c48e4b9b81d6222222bc43708ad1f7e27685088c7f04dc29f44b5921e160c25a889301d629ec285850f04821b4421f89530e9619ec32244b592aa01945be88d510b2252c4a285830a0a1d1c25a894f09da142c28480ef087e22d431f84bf12a6095c314868d0c8212742d587de8c7f23544a9860b84ae18a431f44b58c1612d25ccc4ed0a152a861b3836502722a825cbc13502d52e5609a80f902d52e4e10382150b91171e3508768896b154438c845d096a171c2b985710a752e1e38389d2968b047c295460b8ab21c6422e8afb096a11e45a2849d0c16138c3568b870a8512d625c84b508e12e460d68174971f0fd41f9809894cf0c2c53346738e2e1e143c184d10dde19cc1b282770d652a1e1bc871700be01645098b8d06ce0d9409a8a86971b101c20480989717138c3104b89827a05ca5c3c13b01311e1e02f80b88f0b1e1c37187848b9b124c2e64b858e9e2e0e36885088c8b191436e863e970301941464b7f89da14b25bec58316f71a143a84b7984ea)) (q (ReplayFast.packedGroup 6 0x11043d5880299b70bcc3594cd98206045c4964cd7864a0dc45154cd583c60542669c25909313346499868b0d222f7a667c6290ca5333608f85d11515332e37a851c9993155c28f4cc7921a1c9c4924cc5872a0e6c0c84cc387a633060ef8418997f0bbc178878085d30ba411b82ac997b1cb449f4cbb86220f541aa4cb9900e20425b7c15116de181265bc5b70212147265ac0d102912f2e30e86230bde2f2a659c5a70bd21872658c96109722f42657c0e306752bde369876886ef0ddc5c7836506ce09ec57b4cad86420dcc1b44cab855208fa654c32b065a10da653c31b063a1e7a651c6ff0892328c3204ca58bda2822651c6dd0de2147a650c3ad1165327e38685d70ecd32761c580c307120e2c32f817f0fb62d4a64dc8af0762233a64cc14109fe2a2264bc3df17e90f761ee83db0f51325628083270ded324e36f863a8adf05ec2b74c918b3e2dca647c5910e9d31f64cc8c7c80d301a414c82c0991b0b6416041bf89e214320d8c1b3037e1812088c3cd0362106207fc11101fe21120d8c1b10715322e18c812318a9322642188b7145d321e0918150990b1c6c31882790c9d320e1ef876899031a9c3b44c7f910a25ec5174c7d90ea25ac5174c7b83d6107a63cc2270dad31de35187689027204c2d14c75875a0eac45641b983720e2a639c59b0d061d2a638c4c3098e180a637c32710b931b6219842f0a1131ae589884e98d318a431e4c6791ba211c46b8a2e98cb26744b78879145d318e3b486bd082d318617f8a1498bf13f437b4ac58e322b1262ec1eb0f5112c63168642857b0afc15e84b100d5316e368872f0e6212a45a9407380e600f262cc1dd0831315e38089cc98ab0f741aa4c53934e006c008801910dd31462e8876a989f07bc20c48f7932623da626c7090edd312e38588ee98930f9c1f281ce988f25c44084c4583ce1822621c1e908313096612850b185f12a46174c4181fe04444354c3f98360c644884c3d8b0a1812020c0430082055261dc3af077622d261cc78d0f222722521ca4312b130de1dc83bb115930d621d843d0ded30ce26184c70c0d30c626a858f0c0512a628584a90a1930be3d388210b49207661280870f7e207441485e109da297c28584a90b491fa63cf87e8985b30942f04c2b886610bc2864c2983ba0f3420c4c2783ba06fc0a84c2589de158c2854c2381d627f2610c5d7026115be27785850baa15ba56fcadf02610f8e39681bf07c5307e0da81b70ed507de28781f6983b13242638766983710cc21a86d698331cb42ed83e2982f1cb41f086a50ed13056350864e98270f3c3b54c118c0e1afc3b64c0f89de161428543e387c61daa0bbc1770ba2160247bc01111ed30361e78b34981722b44728c0b11c52f964a58be4981713b45fc4bdd80222f72604c0430082054a0a1c1430a81301e1eb83d90f513016348868b17cd300e39683cf155d2f9e47e8be698030d941b481d117ff031c0a34bfd83de07844624bfb9232006c008801910b9050e0a185f90a752fe607285930a152fde06986f697eb1cb45574bf384ca2c725f8caaf12392fbe326865305e21ad25f6c5850b1e2d4a557c70d155d2fae3d4880708b508d611a86f697bf00445ef4be380222f8a5f4c4f10a152f9e00d8019002220ea5f2c01b0032004441e47f382fe1fcc14d47f589aa28ba004c0090fea0a6a5f1c019003620925f0c6f10a752f7e00d801912592f7600d8019106523de00d88f697b717443c14bd98c8218f425d845297af1c3c1a94bd58e261aac3264bd38396033c0a44bd18db61bb428e41678516059c1444bcf92d6266443a89f8979b0bec33e8a2e9783099c1ab811f050b05b4142816e976b1aac3178678972710b440789f895571b745554b4f89f217a458cc7450b012a2e29e853f0e321182507c6ff13b318ac37b497d8652100454545398a72186a4bcc331065e125a4bac6ff13b125c618a831713ed12fe25f84bb0a4125b63838b8704f220aa4b4c6ff0c8525961988a4492c31b6c376851e92bb1b8437a8520928b0c441aa491386220d4a328c6510dca19520c6c18d092d23de00c884491b310dc29048b98e36283a44bc7111769007643b801c90df220c45c486b9082225a42ec85110b920f642c883c9077213441d484590de259241cc873107120de43f883690672114419482f90f620ba415c887105520964248824902b219440a48618e722d3a24ec86b0939203e434880e8ff700fc3fd4439809e10e2216c85f085909f6026827c88c71334231445f899a117a230c4cd08c1116e262843108b51276430849c8037006c24e40118022127200cc019093900764b6801c917325e400e4897912e007242ec913003920f64a2801c907723dc00e483992d2007241bc975003920ce45c801c905f25c400e482b92fa0072412c8d9003920564ae801c901f258400e47fb90ba007224bc497003910e621c801c885b10b400e443b88760072247c48f003910de21b801c887b10f400e47ab8ff61eaa3edc7fb0fb51f4e3fd87d28f971fec3e547b78ff61eda245c82b091500264158008901320ac40447a590661e923f5c8370fd51f9e41b87e68f9f20dc3e747c7906e1f1a403c837100d1ffe41d880e8f3f20ec3cf47ef90761ffa3e2c83b0f89021e41c80868f7b20e43f747b990722092399c83d0e65189e41786268917) (ReplayFast.packedGroup 6 0x2a9c37d85ad0ec137e61c0805f02d533d62618cf4984b30ac6124dcf81ca37e267cc6dd19f1003e37c800e991300546444ae38e3a2b8a512c4f7144932ae3198caa9b831d0439e873f17bd35ee026804f0ca1351626684d10ca11a7e2c88b728d331a64249869e9a130c0468446678986199a40ec4c7103930962638c249a0b35f46bd4c5198663512366c6cd18a11c363868dc099c3132468247f589861fd24efc71113bd2f2e3888ce08c4318845e54da18e1a1d9a5c9c7fb172514e62a685389b0709746d0406786ea019a67cc6f11b9d335e3818d82801f003c67c4c89802e335a63fc9a918fd2c2645e8c8882871c740a14a6d9b5e29b257ecb0915f92b8e2a88ae2945700545154da78dfe369a018c375006137f61898cae8adf1cc42b74a758f1a29d25bec30916f9375637f8dd486b71c3c1ad4a258df628926d5c7171b552cce38e8b3299570cbc6554dc38c522c9a5a7c5a7169d25b64b68b36996f155465b4b398e3a2ce264dc71d1b85310663a8c9a81ff045407f4c39820e3102521cc3914852ed639e8bb497ab18bc5ea4be391be2f8a5efc93317bd34ae1918d2a88c7013c2314461809e11826fdc417083e0f2c0f887a89bc726ac0088de29bf3167c2854df78db21b945ec4df5821637ce12c834a9be3351c0a44def8892147a6f6c12719a937ae1e484189bd31b443a64de78116017c0a481729bcb169c2d9801a9bc726ac00d8019105532de37386d9196d199e36286669bc316445c84ddf8966139a6eec0a9014e1b1a6edc6e50db218f26ecc42b073a1e4a6d0c44d1b4236543224d8184ee1c6c6674d77861635da5bec25516f9019e38d827708ba3604329830b060a019a6c0c2771b0229626ebc32b065a20ea6c0c6f30dca09dc6c04dd588922bb2534c113020220ea033c6f3177900c65348273060a019c018828888bf013c22f4067811a019c5344bbd971e2ef404c4dd38162019c1464dd1865209cc1fe83649b9f146428e8039018e10f26e6c6f50a75372e1858055052137262908101115d371e16486690d39371631882710c9d28ae00b8a2a9b8713fc0a085449b83175c55786d10a5136fe1b481d106c936f60ea85449b771c843b34db98e8210043c04bff83a62ffa6dbc32d028d36d627d8db30dea0d2a6d9c24b04b210ea6d3cb0108a2369c31585c10b5e00426d8c51f0a3a12e422a4daf809601341b44dad851202c41864dab84e6101c1b24da9851200c41474a2b865628aa5d2c30900aa2e92590c32b1641369e58081131b4b1bc42904da389f6031c2904da180ba113423a4d9f84ee0da26cec24313ed366e3428adc8397033c0e54d819b020d941478063171d366602e8d9784ba0a426cac4b709d11ae62c885d70e421d2c30186b9193d364e12582591055364635086c69b1f0eec4584adb95b625f26c6c6a10ca1362e4a782ff11c536264a682ff11c1361e4aa82ff11d1361622e84769b07147428c8103086d3606024804d051d2d162e88b4498931c3c62481cf1aff176c3b54d7d89a2133c3bf4d7b81322a9421581c90f050d6e18c83df06b535e617f888a9aef018c14846678fea1afc3334d7583e2104c1c48223059e27e20e5c1cb028d35ce08485570a3528962a38a249ae317a439f87829adf0cac13c83689adb05bc01781729ad7167c5cc4d69865610e2058c28901620a326b3c0ef01c6227a6b2c72116a92ce61968b389ac718a412e824d0872194a5eec401078129ce45f8bdc86c729cc1b14d618e0e0f543b546558e32117432a4c5189d61b44628858098bf1cfc38a8c5e9ab7006c6ad4d5f8a0203242c04d5d8032004408c4d5b8032004424e8333186916262c485d50c090dae1c0830b060a2e3c04c813906d5356609a8a529aaf04f438e854b144535562cc80e316e1353e3898d4e9aa7163468e4d518da61d321bbc71b06ed353e35883f90f0135362c98b5a951f0de45474d4b81462c326a4c379027205ca6a3c175038a05c26a2c2d30c12181405581c10f51350e3f587a893d71bec4f54d418bda1c5429d4d3f84ee1c6c1bc83649a7b18a469dc6f90c7534e614084749a6f04cc0b54acb8dfe2b2a69ac0a50142181a5e6c3d3179a161c2ca8d089a671c8c340874c979b1d3c3a88725179934c60f7841e9a5f0c045e6c683179934b62c385950ffd344e19d8d130e9d05162f6853b0a7a1bb427f814503a21e0a695c325064e24b2694c1ef0b221812693c6d50a59289e08a8a269a4b0374074879e9a4712845174d218e1e194c13389129a3f1b9c28f4d1d8e4a1d3a68dc74f0e9a12b42c388109a33105c20f8cc307a207c45174d1783b205aa68ac11f06d1344e06c85830a39344619f833901ce25c2687c1cf0f521e7c4b880db067534366348d0b84820cfa683c3d707b228ba33ec67d1a0d342617d8bcd145e341e391874c9a0b1a943518a2e968f13b40758b469a0700bc01b828c9a03078c5004cff81d62dd267ec4f712e933ee05e812c99f318b4320863d0d22114a67bc5410a76074c063814499eb1afc3fa87290ed12d7629e854116ba1bd40ea8bbc99e70d941e3876c99bf337c31d4ceb8e5233aa678c4ed0a5133be1eb82fb083933b627b851899d71cac5174ce98c5e1bda673c10d0a3e00cc0b84ce58b5a1472671c44b15d11fd626c87f499c3049c59e86d50a55337e01d845299bb))) (q (q (ReplayFast.packedGroup 6 0x6421c8a089c2b38543114e6f8e7a39ba73fc5471cf633b2738c5b30aa62aa20a2c45d02892fbe37c85b91ce125b60088019003620e245fcb870c521c244e08b370e0a153455f845d19322fbc4b6868b117d39f600c80110036007273dc451089e39e624e8e778032006c21b4e758032006c00888369ce71bfc2df8e718d222a32737c6ab14f139b631686f69cd7113c34a8644955b0ca45564a258f161bec2f684f70a8e16d45128a5d1302187406381a9023133f62a685b519f9399e225851a9cc71d0419486f69cc323f428f858301b22dc272fc67b048225a272dc6c90c5239945654b6f83de152427b86fb0e0a112447e851f0b0603645b74e578096013c2a04e4f809601341b14e45935e16f44604e3b939216f44664e3599fe260a719c1bd02a938c619688449c4718a412b86409bcb0b4c6874da781aa16026c2c2ff1a6135f64da88e1077a23026b5c3c7156d357621b85189ab70cc400e4d4593c617925dec5b7174f13dc47e4095812a38c2033c09500cd299e04a8a66971f02547114b8d812a37921b5c09506d52d7604a8d5c965702546ad4aeb812a2ef256ac0951b4d2aee04a8b5c86ef02541bb4011812a004200cc0950031006e04a801a954b02545c74a6f812a29ba550c095171929b604a8aba93e3025455249e7812a2a824d5c09514d9269e04a89f08f8302543e048b9812a22e204cc0950131268e04a89e689bf01742238d8480af015c22384df08f5267e6b18288933703ac597499388ba2baa4c0c519007214724afc6291ac62bf46e9494b8026002c08c49338af21bda48cc0db0f5523f62a4897491bf16ac27e8e00917f113469e489d809e29da433c4490a35132e4dd869311c5130630284a30c0d12564da88cb0b8216bc62944718b8616b42df8a72882b0f3c20c440f823e08961948368828718c4378845d0a922a245048143009615c467c40959c76089447e840f1296025448c84951266025c26088de812f0bfc267409588e2269c04a83a3126502564a5837108e2269c1dc88df05fe0e1404a841513561cd46be878b133607a41dd88be812b025c04a8763081a268c38d84ca899f0f2420b44c188e20ee44d3449588e20e8c4d3441588e2269c20a841b099e2462112c495081e252c23889a7132608944eb88df074e0ef44998ba7117d089623889a7078e08944d58e4f12320f244fa893301de0ea445f422588e2269c4af886709820f3c1eb83d912660e9c1d488df117e0bfc077841f06760cfc0f28225062e09144fc480b8e3a0ca45954793805a337235cc1f109a30c0420f44cf878e0f3c72789aa881f11c44d3840f13561cd43c68e351345133626c8c44881f396c23889a70ec6133404b8095069a0e7420744cd899a398448c84d11266395c26745cf8f56202a266ce45099a246413384d1099e24ca268c471073a269a267c471134e0c647198352899b0dd44d184cb899a134413b83650de6195a246c0db01ce1eaa238c9a308e226ac389899f099a13442e744719cbe252c3a384cb099e1d8c35c8793113a085424688fd08e2264c0d68ad4913b397c4a5847113262dcc2cf88bf113a0eb447e489d88e2264c5b9859f117e227472f894b01d627f41cd893288e3267c6a28981099a132c2384d458ec61d1c35c87930aa626024cbc30709691ae635c88fd091b267c2468e628d73351472f894b0996133c0d68e67132e1ae44cd861f1cd6083c44e88bf01d635aa735c4cb099e085430f4e679a8a399c72f894b1cd60c3c1898311126624641f7871d06ca09dc4d14e6b9a8a397c0d68bad117e39b4735889c9cdb35143908e5f1296132c26782070c3e323c4cd4e6b94263512733ce5f12960e041ba889d1232376e07589f49a8b264c24ac9a3099a132c4cf8d451302112469c8a98891b096c72f894b0e8e12542468ddb07561a7272fc99f1cc61b643728747092a123472f825b1cce1a7431e4e698d86105a733ce5f04b6398c1cf89330e4e376c732c67b0e99398e26684d10b9e268a730c71b1345397e4cf89a311fa133426886291a8a38ec326826704ee1c4c48c89ab07aa244a72ec5871a5d396e48c89a304ee351272cc22113f1395e1338e449c131a0c7044e558d061d42729c6830b421d42728c6850e9938ce26784d1078e0f7c71989aa9c37386c19f4e4f899e134439a87170f11393612882651c9713ec21d4e498ac61d3a723c13506d138ee71d8e459a8a268a721c6e5047d39061e48c429c7f07c43d64e1f8632387a0a2c715028938ee3858e3a9c7b0bf45174e3b934609dc48c4bd786220f545eb4e398ffe0be417e81ce88e311242384d7d8e2e35f271bc1e1082938d63898d7c9c671e343c24e319b7e374404c4359837a05421a8c3590d9e0d42717c63104f21c6c3294e2d98da03843cf4e2b84e20a82714c64f08c5389e3908aae9c471a347114e2586222cf2711c69500352fc65f8891e9c431b243a64e1f87be2f5a70ec5ad0b7e2fea70dc0ed12e13866075850a81bb03745f44e1789d6142a70ac4b30a35384e228895c9c230c4c1c78339056e1d32637c32518dd383e3b582e10ecd383637587828c7f13fc31f4e0b8f7e1f440984e098b2a1d42703cdbf06ca08fc175840c8a1f143c0fa42a1865e18c412482a099771c3c65d4e0584ce3052701c7430cde0e52700c18b1631324e3788c929bff) (ReplayFast.packedGroup 6 0x6e60dc8c9c94ab0dc413b83210c62092c70348fd8206045c61a47058bda04f42a7853f0dda14f4027878b0efa2adc1798b8b1541051647e8a55028a229c382855113151c1647e870514aa0514453870b12462e1c09e8379155a24f44c5806502e22be606c89fc95470de409e854b1aae11840328a5302e204346b48aa3106d23f638588fd15f12b8e0c380d691fb09dc47e870519f204f41bc8ae291fb1c2413b8145114223f43828e81080224dc742845f199e26ea740c1450e123a044504af98e0a23f45ce8145111e2be448a4e1d9c3a1e0a57cc55108ba01945a48bd508f212cc5fd85f115f12b8e1b486f515c63a1c4c44ce7827a152c6ab8ce708713a1e37086f304ee2bf474740578aa2015a742c065151e09045704e818e1209dc1bc87051cc20d9459081350de61b8441c8afd1375264e05f899299f3051413b87091142229455f8898993300e43204ba38022006c67c4b378d7228ba2fac73d0e7e006a02bc13d08ba2b8c64c8abf17462f5427e804d04f609e42fa843b0132015c0084ae98dfe2ba247ec7090e0e05143828b371156221c4e0813d1d020de413b8e61167229bc47e4e7f86f209dc3bb8e7e9d031c1c38489c1028a22ac7408551131d3a06383814511561c244e08b37027a1c141bc82771ada2ce41b4832b105539fe6678d6906d139861bc827706c52ba62288ae8952704e4549436b84ee0daa71ac45d088a11da5d7c73d175d38762fa80989b6f09dc1b5828e9b1b114413189689aeb08440ff8098815b02b40d74073820a01ca54dc6f904ae2a6a686c4450c8133e600c886a990b05bc0ba813b00be02625f0c3d105f6105a5dbc20501312ea60088019003620ba5c5c7c11715190e349864296df1cfc73d4a9f97521b1a52ccdaf1542279a037c26f153d00f612e806f0079283e046821a9413283c73d47799b5e2a841b2836704f604e404c406180c21de24c9c1df1ae922fe03080988ef308140ba477780b20de413b836306d236a46818a6f02d51b3e02c8d6d02e229bc01b82868997099c22c8d8c828b1c143bc84cb0e1629643c7814514aa248c2f683f706ea1e0c3c286ef0e7a22fa0a2c4cb0ef229643c7870b02961c143bb85ed0d9e051448a47778f1e1c143bb8b9c91fb267c4e748bf9b561aca0a2c54d02891dde13b83f706ea1b3c1b183650bde36da367c27707ee0dd45db87828997132c4e584cb0e16248c3bc8b8714aa17b40a583350d9e1c143bb8a1313651dde2a384f70dfe282429f8461028211245de88fd0a3e16cc2d3811916ba18ac58044cb89961ddc38589928efb1cd43c5877e8eef132c59b87790e162e742f687050a8e282422e891489971df426582770ef21c145f087090d9e284c4d644cb89961bfc3be87051c3a1c244dd44cb8efa132c13b87790e0a2dbc2f685470eee13dc52e8a09190a1aac323898909ee151c2f68a5d028228245808b59117e10e2642c77904ee1c142a384f71cae193c642862f19f22e362d38e8096df1c245b789be917f1cfc5c68e7e8efb09dc383870913823a144e744cb84ee1de438288bf1cc210243be84cb17c317b471a896d8a9a11745f08652899739841e38709129e26b407589d71376132c37c8d0c8efb3984384877902960cd43828a25130a1e2c2da894f078e154c4b6877d0c3a18640ec84e3083a08641de8d8a92db1bec2da878b0e6a1dfc32785e90de218bc28c8a9112d9398638487790f161cd43828ab70f0235c4355896d17de26ea67fc6ab0c5e195a45fc7070ef2273c45f898e92c30ed446447798ef2258467f89b292c325843858779132733fc48d496199fe09dc3bc8709135a26c455f8e348ef3264c4e589930ef239844e8896114a9398636783b5195e232272dc68b0c85295638489bc93271c2c4c9877914b2052c72d89210e161c1452a89149cb7052c38282770eee0dd459c8e87131138763bb89889b531bcc13b86531b5235a252ac7770dfe13dc2a4845d089233dc28f49938ef229643828709173a09dc1fb837506ca1b8437786f516b226ea3bcca550ef2264a5bac73d141d264e38489bd139625864c586ff09ee15242248e608ef3295438587791242396c48a47799c3a296438287770ef21bfc4c4477994b238743828777131209dc27b87050c52333c5ac864f0dde1cf439f877916ea39ec1b680d90a6625823bbc27709ee15244c98c9908ba195472b853b0ca62f542f887770de618c461a84df0021387652a8709173a09dc5b7c9bb0e0a396c22f8cce94ab295438289550e16243c384894f09ee29644ab87350df6254c5acc62916023a3c37b4a5594aa2d644e889c513162dbc4e54c5f8b7e39f25acc70b14b2052c3828b59124a245437d84f70a92117467b851d17aa38725acca5916b2262413b84f70e0a152422e8e571512194c5ea863119f22dd40718e8c96b309dc52c814b0e0a18a455f86ff1602193c74786ab16ea317c06c80e31cf63a345ac4e9188020ca41b64e8f84ee35a46674e8d8a0a11c424a4a558e1226e44df89850e1226f452a80d913763a2e314844915962c0c345869112d929560f78709137a2e7413b81571b0a34c402889bb11c60bdc52a4e8984e60262743c6ff12bd29663838e87139d050e0a18a589d0f1c1c38489c1170e2cdc13b8e85957e263a741c4ff0ded35a61968d689d0316cc2a38b8d0022)) (q (ReplayFast.packedGroup 6 0x4d47588a8e9df709dc38d8379118624040f48b2d92ce21c44ca8993126e10641948b2c99e7175c0b083790e3609dc75586d30da20cec29580d9023e22740b7422582c208e41bc871b081a3be41bc82251202175c48282770e363a1c50d86a119e5089613b871b06f23bcc2eb8eab18061b44295811f1cc229f41b482250d9e0cb44964ef387523bca77cc2770e360de409e8abb1672398453e86cf087108e611c86f90df63be44d889051a9a231a77cc2390df224144ce887912de264c1d4893a9d9b0de477080f91d99339e0328a4c847308e438e846302c2339c4c58065149a272a673cce707fd3bde024817099cf08e438e846306f205844c580651dea283e4e5847700de113441b489d844a283c1b1423986f210340b0889d131608e42318b07939601941bc806f08f211dc2268a77195204d40b980b7135508e6032837902c204f47708a7d0472231c58389051a9a26c2583c13d09ee294c673423986f2019409e8173081a2c1c5078a6f1dee36645298238960f0de4032813d02e60d9c1b186f5166609cc29f8b071b313bde1bc8065027a05cc194873b101626ac53780b71b320a4423d811d0c6e033437b489d86f210340b0898b113a272a766c379027a3b8455d8a7d020a10e244ec37900ca3bd40378a77113a04142318ecc881b012c026808f0122393c112840c9deb04d407c81709de726544388967132624da44ecee11576041407c889c9de30e9c4674abb827a2aea777c10b08713bb60de852a9dd716645b84ee9878e1062764cec913650ffe1ff89b29dcf23c460189009dcb1f44062499393fa264c5704ee3873e23aa770c71d027a2aec77081711dc6118211cc73b0df60ca438e813d09ee08946d78c3504723b72771c05b1ad13b8638e813d1dbf05c40b780af13553b7639d86fb0ded3b6e05586069bdf1bfc6f74ed996ca10640f488ca987b175461e4b338dea35a459941638df219020b0c16302c2274a76bc249050e0c0c76ac3090131283e0e38a0f08193b4e139828682c305840b189c49d9b113401e8d82993708845e7416182c605844aa4a3b8496096441e416182c2058c64d811f027a04d40ae832106f2262c2ab8ed3137a3b5476688c10696359451d4ed58bae3132769c3bb137a3b241d08c0312693b3612582591089326e0b0816319363b342ab89bd1da6300c49e4ed393660e8c7644e9594423a5264dc32106f2058c38e855114fa36bc1b384611da617442a28c9b0dbe36cc21d810b06953b4e1e3876b0e421cb44e883a3127905860b1816112a93b4602c81051d9605ac0fc80989d9f09144fb4b87970e175c4de416182c2058c76685571365264e0148313079e1cb41c584151326105a766c1631315236621d88d89d97017c102816a82c305840b18ec98d3e2742763c69f137d3a3e74a8d4d1d131a7c4844bb783f22eda0b0c16302c20ffa68bc0d91a2d05860b0855102c626f42eb83a9170d36f6570893c9827393c744836285cb0b94147416182c605841ffc9071a9a23220b0c5050ab604f4230837902c2036407c810507fe0cac1948e8e87ff1c746d7836706d209bc21d84971d1e15141ff85f882c314142ad813d0e3a11840b086f5065215142e88b87927a0bbe3968c1282c304f438e83791b5e0d9c1b48161170e09bc177816b00b2017c21d8dbd01313b162ff84189d87383c3028603183e3b0605481f29d7f23046b289b49d7b10c421989670bae14a275dc043008e14ba669c901118635344d648bf85fa107a150c049117d058e38d82a106420dcc6d78277195a0d9409a815d1d76193c17986b502c6092c66941638e3609dc6568163151d3aee36e86311be610f275cc43d1d6f0bcc3274eb58bae3abe396876a9d53047c6264ea58b2603bc5cc440f929e175c13b871b1d561b44396852b081e24a2150c2a112a225641bc8809129e3a94494872d1d553a96150837904ee1c6c19482251b5e025409a80b11ac6254a404c551128d0a8613b871b1d4a240c4e4899912d621d415088c5101224e4561c3130e5a0f3c20a89fd03320e2a404c379065208941b28163078e106420b82f705f60a1c75182411c350a8675289c9120621d44cc814b032e3a9c754855b054224e4189872d079e105460b88088543042443b837904ee1c6c1948ac306ca02541e389d711ca0a845be801c9d530de413b813d167239846b783c7003a106408280591a2d3a96752890b1d5a3abc480837904ee1c6c75488fe9d67041441d4eb19ac62412757c55111f13ab62ab88f89d53175c6268c03023e08944784ea59d4a3aa2755c5d704ee1c6c5578767078e1a841b286f30c9d3aa638d82771d4e117c66789889d4f0de413b871b00ca2a3c147824105ee0ce420b830f16593a961bc82770e3604f47308369078e105c17b8da89d47076c0f287a89d430c5c06f833a9013044420b80a70a1d1fb640487ec9d3f0f6466040c599f604b4062833a9d3b175c6784beb898a2faa74dc4310e1a259a74cc043008e2dfc4384cb98bae2abc38687df0c061ca4395845b094232e274bcd4d1d2b1a7c4654e1b9c360ce2749c8c3180622ca59bc65b166d3a060848e809d1f20ec742c9fd125935be38d8d6e9717077c302416182c22e2a740c0f9020a211267cc3cf1885327627c8e0095870ca409a8ac2971708144d54b8789fe050406b8a191935) (ReplayFast.packedGroup 6 0x310c460476f837e2b8c52788f31876164c404855b129e01942eb84ed0ede142c302811f1a2d2b8e5718efb037e35745c383b91201357657183b90aa206fc47c4ae39df606fc57183d5170e24041dd8c4311852e1e1ea8b8695c73bec0df85510f8b14941ea814b15c631243e28cd387aa2b4c1d1841903d222ca571c3bb11f11f161d1841903d222cc57187c49893310c4574ae38bfe2b8a3e2c3d5173e37dc63681b10f8a132c1a986d506360c74284850b005601ea3e2c1f1083a0bf446d44cb973e132c28586d11d2e1da43e882df0f7d132e5cf80bd025e1f343e887c50f7e03cc16f802b1c0d06fe26581bf129a21b44b1899113260e9c49a41bf8996334c404894f1d4a0ef445a408181c206fa03dc7ab0f4a1e7c3e8812f010201ec0d88c490e522fb2669cd5d1df60f545c383351de6334a6aec551099635341de88ba973f1324263876c89973bec188814b09962534436896311c20f5419d8cbb18862d0405e8243048a2c12265cefb02963c045cf8809129e175c3b7812b1d4a22d442b894909960f7c1f289291ade3572265c5d7099625525cfcf050ab601945cf4f0587aa1544431897f12b638b25cfc3d517ae105c5a0826705ee2e7a780cefb11aa0f547808b8711c53c062a888da9deb097477a4efb82c2243c48d8efb11de3c041dc88d09e070dfc07d84ff026e05c40328a8a9e030e8c1318d8f1dff07a420dc2ff08353bee0b0890f122e24444278d4d1162264c77cc3a912193bd6126885c9c5b3a7c20b841905f20bf43d481cf1c5a163c2ff8ceb0ed538b659f80f11c5a3bbe4b8824306713b863e7812e9db725dc3908c1a9db30c9421b4ecd8c620cbc76e4d2d921234b44804e27924a2474477872116aa22c471383a104c53b262eb83d51ac21b4c394872b06a627843b6860705be1fd2666c355199a2d92762c72107aa2dcc7628d609d8f03644fa4ec18dfe147c22489149d730f546214eb7889a1912755cce119d61da274ec76d0ed61cac6704e9789da13c40974be981c22fa24fdc33113f53a3e1dd83bd119d132e4898e9d09961db26b7c5911add393e1ea8b65197b32f46b0407380b601ca6e6c6e91b99089607c822498bf16b462f4e3f83be38fa703cb830ed137de021804506a134b62eb8d2c9ba31bb439c8db19cf614826c9c03508a935be1d489569abb18147608602844b0cc409b82249a5b1c846b045cf8b9e116a679c7a50f9203ca65cc0a90a1d287e1918a1e9953029c76d4c158d42099c3284b878a4a3a6c74e8aaf098a116c394872b197220142c787fe95c71cb46b0426387aa0f3c486422589fe2b8a0b0c22512b20584131840d1216274c753898e965b00a41108b04957734cc3a78a559a5a073a131c22504c626da207c4ef0bc9098e1128bc7044a0584207890b06f20ffc6c98a8f04c5103e1128bc7044a058413189c91a9a23341bc8ef51dfa273a131c22513a501ce226826300e510361908379113a0ffc35f4225844a0c841bc8161081e012402c805f113a103438d827713ce32b46df8095026a026452a8eb8913b019402c8049021e1c0c1a5824b04b6392c6d8440d881e089420689cb00ca016412d8df6881b103c02f822506420de40b0840d01f604d44d5816e881b103c11289cb00ca0164024832106f2096c380840d087a2f62207c22506420de40b083ff0d7e103c45c8a8f0496096421c46bf821e1c0c0b8834b1bea012c1258db3086e147a207c16106f20894190898b081e1b6438e84631bea0de41ff847714c60de451c806f089a013421b440f931605841bc822507fe103c231837907fe283a207c379027a3b8455d8a7d1ddd10361378b210c5a381c1c9823e87ff03ec09a8170844b0de40b0822507fe1c6c13b840d113a103c09a86be913b0de477a86bf9dfa270a207c89d02e5103613b871b10ee0de402c805f081a04d409c801d01323adc590440d8e3635bc1b4832d00390ffe4e2822586f20584112885912aa3be42074225844a0de40b083ff0e36103477c86bf1df633cc72746bf8d7e1c6c1bc81091952047c75582770e3626fc4808b73165a160c2ff8aab182a36ea35fc3791d2e1afc08f8eaa8d7f09dc38d83791cc235bc1b486cf065a211434f886e87ff08940b083ff170e3ac474785d71c9e37441bc8d5d023e14ac36a86d10676327c06c817503b2107c35f86069abb0de40b8817301b2043407e81d91ab9393e4578d651211357619d8ed9061e0f1c3028e4f06ce29c42c186d90dce3572747c9bf1aca230a6e8ce8f047223fa5c3c161170e374475886e70db2042428e8379035605d2758c065131537461128ec8970f08941ff837902c210347648ca90272374402f8b869ba332a409c810906f205d41028b87813237445c34ca982120de40b8816f1d9601644d586e10dea32a428f4e979d8e26b21ffc37902c21c7409e8ee115763b3453e846100ca0ffc529ca53021a10e211cce971d7d08960b0822510b223cc4aa871b1df2253c4a380651dfe22d4752894d047204d47584eff86f23bd4758cefd12a508e6032837914fa05c4529810d107908961128eb104713aae2eb852b0da23aaa77ec2770e36358c5474eb182c20de438d840d1df23bec2eb8cf31d620ca417788f09d6309dc38d837906d236fc1b281351d62016402f883b01323ade3188eb69d630de438d827706d2)))) (q (q (q (ReplayFast.packedGroup 6 0x2ad429345dd862226a44bd88850a96149e19d89c1128a27845a081290052057a265c07b12b227240b08927062226a44bd88851a9a233419d8cc3168203c4070815f05ab0f241d48940837f090c3cf81cf03e222fa0afc4170832244c05382d11cb104be402845a80f7058403d8951025e271c265815f120606fc4dc8721123e0f545b287690bbe17741ea8b7315e6106456e80a705aa12b432d8c7c82bf132c03d812f138e25440b0891f02be2714188872107aa21dc4a28b65023e1ecc4dc85270dae189435f86d90dce344a3d9c4f715123332265c07b025e25440b084cb123d1afe1ea8bd70adf38143b444cb935e271c39083d510ea26640a58c910ed22bcc20c80a705aa307c28744b98aae261a097c4b9025e01ec4e180650aae1bec224847b138a2a6454e825d049a3654345801d016e317c07e8da302d912e603d898682bf0c441ea854b137225145eb812902560cec20b8419168200a416880a7193504be03d895102c204bc481891f07aa0e8c49c815f13860c6451c826706a5057e48f83a312721cb41ea815f1c3e1da429282670d42117c32889c487c70c9c07d834a833f18ac72d415f923e0f5443a899902961cb418c8e1f15a61da41f182df0776231420c838b1d4605e4770412f80f625444d78161123e0f5443a899902960c444a28bd7082e106419d82d1014e06cc077850e80f701ec0978859033e043c381837f06b6057c4ab84cb16ee14720afc07b033e04bc0b0890f074624a41ef84cb02be3ad44a7419f82c204bc487807b11e6067c4ab872110ae25240a58ec7099615bc2eb8d651d86160c28d84b9128d15be265856f0dfe254a2b7c94f09ee251c76387b28997155c4a3419f825e132c4a785d700f61bec2b7819f128e1afc27587b38972147a35fc0650a52116452689528b971bec27c8ce48adf0584763890e8a7f036419d44d785be33aa0cfc07b0aae067a265c07b025e135c26580fd021a20f44a380650a7e2a04146453f849a254a26bc12f00f6152c27b84cb02b6251c5448954899704bc03d854b09ee1bec28f819f097311244a9419f928e04be03d8161033e04bc0df84b91d8a25dc44089bf0bae3b240f488cb074232f225cc3351c4d0d6e3818db4837f0dfc381810f0a9613dc28f851d0f6612e40d585cb0ae22cb435f86e906460c946e6853f078210e409d8ba5043504be0cf807b02c206fc09784ca837f05840cf81bf12123b1447741bf80f605840cf81bf09ae3ae4282814b06220cec7628edb11022f5c1ad8cba89af13dc428891512421bfc760844915d203f45238ef50c8106fe2a581bf099734b447741bf8a9604be282814b0996213c4888917124a24743908b73025e16542c383d907ae327c59b8adc833f067c03d83a309ae057c0b0856f07763ae4749415f86fe043c37d84f7156a147c28e85ad0f6627e459686bf0dd20c9429f8e57086e057c12c81bf05211afe1bf889d0d7d2cb60098f0293f307242fc47b386fe043c0ba816f0092016444e81371db115be1d18263121a1cb45f8837f0df613dc48a8065147a338c09b8c6f0d7d067e0b0819f11de0f54624819f00f6135c55a83a91dcd135e03d81610aae245475c807b033e152c26b88af07463a4a26bc3bb00f63ab40cfc4d7033e01ec28281610296132c55a831107aa0cec5eb8cbb18d62e7c74f8c430832105c5a080bd116e07c41688221005227e226bc19f00f614140a5854b09970f541888b1306763a6c5eb8cbb18860d6e5a080bd1659067e03d816102960d6c0cf812f04c60ea41d388b111a2129e0f48b24833f1bec27b891519c6067c07e885d12423bd415cc62d14fd067e27b86fb0a3e1124490406d8c1231440558e1b0f7e021c3ec87b3030206740cf80ed094e0ae4036435b82c201ec2ab8914825f3a7c48e85d7122e213c5f8876d082e1b4416a8ca90a561efc772407b82c201ec097891b129a3b144da412f80f6058409782398d3e255a0dfc1751a8e02d410d412f829604bc34f892512120f5420c81e911960e8449f8e4f063217fc265412f8d3e249411c81bf074a1a7c09741bf87aa1a7c4bb8881134a38b4475412f92ee22044d28993127d01ee03d894d1df60f5468b83d51322258c43688ff132624d462183a9118101ee77d81bf00f623cc1d1892907be2fd41d189290772235461d831907be1cb42b7838b15b20a5414c81791832253c1ef872d0b26215c4a1894902962e1c1ad812f0f9a1f443ff87bf09ae31125c3c7690d42099c4a3865512a901ee0df88571286252477d814b0622353419d8339116a03c407083bd07522354494824307be2b4c5fa807a8f8b35bc45a42698c561a2c31e41bf837e3bec13483b907460eec1bf833507aa106466981d903d2047c0b98e9300ca1f12265c3d51bee2e1c6368be884d33bec1ea814b04d2212c20c8b8703be07c40f488af075223c439683191ac217fc26542699df6052c13485850b1e164c1ea841903be07c42ff8d611bee2f5c5cf876d0e5a1ca416f8ceb16120ea44954269970e0c4419d80f104d12fa61ea8d5d17160d4c26581e90b1210745f4860889970d4c26583549717176c5c54cf5883a182416a8cf497d30b4467a426987aa2e7c5eb8cbb1bee31b45f481b1025e01ec3e882690f7e35760f8841d0edf02ac30441bf9df606fc3b7894d11fe0f5468bc3bb15c7) (ReplayFast.packedGroup 6 0x2d025c5c9d111523a9c4c644d58bb613544928b91134a220420b841917c20bfc47583b71196076c75187cf0fd6227449f872d15a6387c18c8e9704d608ac36b44d591522e4420b82ff17161da439684d497170c841bf88830d42274413b871b195a193c09a8b8a972322a41e383cf07aa24fc492832906f2266e59789d08bb7176c62345e1860602622edc5db0e4214142f0814b01d60cec5c886d50b3630745878c09085e143433e802d133517861ea83cf0bb61c842f0890d140a366c45883a511a117861e783c70bc21d9e448893d12760de438d8e87165d17861ec83c716e6162c56e867d0e4231cc1ea80dd0bfa0ca460e8cd316a61ffc3e98805104e1adc062845b0ece2dfc2f04cd3912a34fc4b94c3d862a30f22edc5db0e421da435b8adc94a3096c5284ccd83d60c0420e45db879e32446cd85db11e222cc1db88d28bb7366c1ea83c70bb623bc483890511f20ca413b871b1b022afc1b68459120232f608f8b7e8bb7176c1918371073e2cbc4744c9b8e360d9263ecc51115e31761d288ce98a30e841cf88ac989320fc74c880b10a52e1e394872b170d1a963b4876b0d4a20725c3c6d1170d311e7348adc962f1c7458b49a78d26269c54d4c458b5638025f3c6950d1a2f9a353c1dd0d4d30f64b88d0f183e1342617c69117c530860db850e983f077462e4c1987123046114826a97eb136c3634bf1805a25c25f4c1b302bd115e1db88c883072a4422b413f827e060c06b4bd784de0a225d2c05f02e92e6e07c8eb297171b7437586311bea30d25bbc58b0e9d2cee0648394966f15644c54b2f8e362cea572c3b911a522761d18ee28bb70e7c46845d589c6026206ec0dd0ec6104428282bb1206176c4e3807b11460eec2ea889c8bb70374208876300f6228c28282bb120617542ed88e512d621d44cc8ae5074224e45b9859b0b16105c61489f985f22cda2eac3cf12720e8c1d085d4913b2ff420c46a783d6073a2edc3b9076e175657289c68adf15bc70f458986e2249201ac03508a503763b184110a0a0372098c0431c15037603d82bb01ba3a2409883c707aa0f3c4fc869f124a24fc2c489bf0bae0e8474a458986e20c8438e8367023e2cbc07284d78742232a26ac8eb073e24fa098c9f903de010426a87210b221dac2ea8c6d026113560f7804112ee269426a858f0b0a176a098cb8b1139037606e813116ee0eec1d188c5181a24e216fc4d70ed21dac40e82df0d4e0d4c36a8c2489af1b4c368858906a612a426b876c970f30bc5a140dd82622ddc1dd83a3170e164c0f7804101ba10625c3c1ef082a22ca26ccb2f01d21ebc0aa40dd83de30cc06e44d583de30f45cf8c6d0c1213542ed413196ee0aec48181ef0832107c1e788f1074e0bfc46740dd87b20f540f78cef0c0a182406e85d709b2301c3e7813102aa054401087ae8bb7107418085da96ef01ec15d888d11461f763ee83b911160eec77f88888fbb0f3c1d188908f8b35e420b42bb857601ec4a6889301d61f744a887c500f6224c5b2c0eb167d1f162c987c4966f34cc71e4b2d9a6a0552572cc911189266e5b8833b0b16311a278c4ef09e205fa312c2771b59176e677841d1d56176c60842d58c5618f215dc07b05aa189444f89af10da258c4c889b503de107c75f8993126a3a7c6278add13360aec1d288e08c4b0b5403d8625114626644b58875138e2ad60758a8186762e4436a8315062e162c2cd833f165200b44b88ae510221f8c69982468c4b27e46f080eb12ee2204312858f167d27e634f88a8913b33d43b442d580f60b54451899912d621d44d780eb184624e419d833f0daa2ca4016897107522ff420c841f02ae028c60345898da21ca461242d580f60b542178e9f0b12227444f899103de313c4c9841f07ae24d44cd83a91182038c19d8157062a270605180231a1d266e1ea81ef06720cfc6888315062e039c603879f014632a43e68c2102a9227603d8d4d0b1e189444e88888c4b07bc29186251425227603d889b1139162603d8e9f085e0b5463889931336270444f88c103de313c750841f0b120f5c03649c19a9a2e6c59f499b80f610bc16a8c711326266c1d48934933701ec59f80eb05aa10bc638889d93260ea444846258daa0c5418b8b29004a3372217c433085e258c594889485ab010c436899b107d05866618e391a3101ee03d89c912b20b544ea8161124e189448589c10b3216542c388cd135225ec44283a1076e2504476889d099d270603d895905aa2754312890b02c2249c4e489a912f622143a787510e4e1c8c3928941073e23b43448d19113b0be43d9462580f625640b0892713920b544ea86250b3216542c388cd062226a44bd88850676330c5a0815f07a20f243d986bf92820e94476462593920c444d4897b110a0cec6618b41150a1d3c3a8815f12821c8c39283d10c4a23b41d286be90ef1bb43a287431b611ece6618d331c7a346235fc8cd03d23a84036841e82bf00a44a280bd02bd189615d86891a310b5603d82d512160584493895913920eec1d188cd1c8225022eec4491532393428f4527821a291a097c12f16fd132e22489ce85ab01ec4ac8161124e0b5446684cb079225041e883d313920c444d4897b110a0cec75080ed168206fc1d388ec8997310c4e442d580f6132c4db8161124e256416a89c9062226a44bd88850bba)) (q (ReplayFast.packedGroup 6 0xafc013806a97eb01f41708bf49d6b1a243a846cb8d9608ac1ab4eb3883e0bfc6288dcf940a1b446e74eaf96ee39546844ead96ee1d3c3a88b8518da1c8c25587a69cab166c72a4eab91a231cc4744b778e4a2dda5f8cbf1161d307660e872113490a5e18f829715b112f66038c1f117d00d625e803499bf337c31e4ea795f62fea2d5c32f0b56006c3a182a9034e0e5274ece931d3703c474ac245067d3a4e77789f69d23241c22e89009d13004c005886a9d0f1a944d8450d8a1a1b5419d4e7f8e0e1d8c208807b01ba227a73ccc73127923f622486ff04b6190465186e50dd618b447e4e67930214642218e789cc71bc43188cd69cb70e9446b4e4f9d9a393a6d4c6ed0e6e1ce46d44e5986322cf2727cedd1c9b0cc421c4e3d895a204a71cc6890d022d4a693c1271a4d15be387856e8577051415d4e159c2a1472716c10102260072693cd271679335e4c08cd69c4f045c4194e158a3226040808436982b0bec60f4af7824e2bdc60a83509c231124293ca7f0a4e328a705c2011a91381e0868e669c0b1144086851a9bf300ec21b4dcd848627b26dbc6ed0e861d146d4ce7b0a31367e1d388909b271b5419c4cef822e040c435410b821609941a546a5818a364c67780eb166a1a92677cd9319de333406288f10e5a1c1c4838769181a1a843528d9f029a2b4c477871b04ee286c4824d9f999a33bc6c9870711e21cb46cf87689b2733bc66683d907ae0f3c6d488f099df333416f80c519de36dc35280eb1b2536de0628cef05be0f641eb8dcd1b6d37d638d827706d936a6062870701d630240a58505085e284c6d4859c9b9b03ac604814b0a0a10bc1d488bd0b3936de66682df19de364e1d488ae99df031459a80c501ca1c1c61581e1008233bc1ec8d930b3a0cec6d4c6d31839364e06281e105be3126624841e999b0b7c6668d931b5236d64eb8c369b530f3c1dd88b29b3f1af420e4d93999a031416f81e1181a0ee459288d2999b0e8c16f46a5818a302461580c50e0e33345cf80dd0bfa0b7c3a386a498e70dc45974c1986e21c6c6cf4677985a248211ec677047a18d2564c37115912bde3878af716791f16008801b18690b7e38382de818b1c1c60c87c501ba17f406282df18e6275c1de841705f636a2639c8bd108622cc3968d9298330b7c1d48c1898c71be437e890498330b7c06287c513ae22b44648c2d118d1f163e28c73018a0b7c20b841917c20bfc60c8b6396c6234a60cc7c5018a37dc5cf8ea30fd60c643968c191c3d1f1663987c5018a24343968c6298e70314639841701de031435e87690da60cea643c8a7114a30b44454b63927a30b449d47c5818a275c3e2837905be104420b82f716c6321c12b8a9b052218a47584da9973e234c4238da89b630ea41d388ac98e70b7c0628c729b5330847574d93982e1dac610c419082e029c61047c5818a1f1416f41bf848a06fa6aec71b1ab935e63938e1096b31bfc5ac47778e361dda6b7c71b1cfd0256194809494b31c5c52c406d85a601b26aec3751b6d32e62618cb88bbb1bfc2ee46cf80161b3a5acc71b16b11dde00587769a7f1c0c47e40959b5e0252696c00b1da1345e00a8ed694b30de452c436b8e360daa3bcc71b0ef11c1638b87049a271ba46d440558b66385201ec055007925b638c896c969315445a44aa38e3a2a8a5a8c14516a104fe196813e97d718a40b14047808e2faa671c55719c50ffe1b983fe99ff0dfc6fa4a1f8dfa287a514c6ff145133d63748e8699d71c5c7314ce5842237e24a2c1451289244e0a289129737041c5cd4c5f8b6a317a0cfc6f9033d2fbe3c58bee99bb1c5c7484aad8e2e2ab25d7c713175d334e3898cfe995b12f46c94c6f864231ba5b1c37913962d8c4c44c8785ee0de46c38b6311b531ce20b8c4985fe1d9a61ec8cf120a241c616c62915351f1645388a50c522a6c3e24c2780be0a1a3b3c3a31de1031616f83cf07aa03143b38b91921a0ea44584767879e0f1c3b380c5078e0b7c194899b06f22cbc5c3c3a91191266e1d488889017038426ac317067503161ea83cf05be031448683a311de1954077833b07aa0f3c486884f1222245c6038e1b12e209141d388d0818b0f3c1e3899b01de031426a837906760c3c5c344d5933603141e783c70652202c6248655078e03141bc8b2f01de0cec3698c1d180e334c4de84d514bd031632a883f113603bc1ec83d707aa301c3e788a717d6229444c8277018a0cec55f86d50a5a22824cdc3cf078e0b7c4cd889111e20de41908b87965e24f24cdc3c70652266c1bc8b2f0746241a4cdc3a31119195618085db83ca107a26ace1b17e20cea16fc0dd0bfa176c4408977134a135416f80eb0caa333459a86a5970e1dac61386a48cab26944bb888107ae0f642cec0eb06762c3c36a8c3d005a143216fc5db09aa242432a8925110225dc4d289091336167416f80e908322f84353814d1173329c1aa459d999a03742fe81e101ca2e2c677812702461efc4148c2d0ed63a742ce8b4285bf333406e85fd05be077464346558bb6266c3b1832106e2274413b871b06d2047c32a8b7f08b222e232ac9d101ba26fc5c8876d0d4219544c64b91937e27442e8896d13192e2e0f080e502a1266e1e383cf07aa24fc49285890646266a26ac5db09aa24245c889a512ee22045c5892517d332ec20c89f517d2) (ReplayFast.packedGroup 6 0x4840a682d103d61a9c3d687d518b60e2c0bf84f10ad2142a15ac2b50fe51fde20c841703ba3aba3c9c41700d62ddc4fc45238bfa1e5a0cfc11f1be9009e0cf86a50fee242c3c9834d1352221401381e10a45009e352819f01d6009c4ea88cd075227f44a047f7833e1a9401389d5077623340f083b9164a23b23c9c19f0d4a249c1e48941004e27541d488cd0746242c18880e5067516962dc869715190b362de83be845b2a443488d3c833f1a943c98aa7045a03ac0a28027078e14140a58ab909da31745fa8bf903c207bc5c8834d0e2e0cec1878313167e2c3c217850d0952090421f8bf10fee207c1f685a5059a158c626811f06da09dc49e819f0f160ea45fe419f8e2e1e04359819f13952e465fc81e1045a03ac3c9833b06220c4c5c84bf9957208b46ed814518ba148c5ddc4c5098e314255cc6a50f262a9c11680eb078e2eec0f08bf91572230c19d8313075224da5fcc793177607bc11680eb17fa0cec18983a912712eee5dd899510e208b46ed852297772fe45dd822d008230cc2914bf997f20d341e386a50f262a9c55c899910ea08b4291c0eb0d4a0cec291841e97f30f1c3528793154e2ae448f8bbb9bb608b2291c31305a60d646a585228f27009c4bb8881045a03ac19d86d5062a0c5c59484a90f262c3a5c5c9390792247a44ec24b04b220ba2a1c44d0079136631a86f689af0f24492422d913a08b426b84d91a46240a26cc89d045a135c26c88ef0e2e23ec3528aa7078e1e2c3c185d1171622bc38484ed01ca3bb40f0831f142a0b4c2a14b8b8e2e1e2c6b88b8b0df224125c5c5bd0f162a9c40e876089b3227411684d718f622741168127078e2eec5c584d897771a94553878b0f06174444b481d980a241226bc525078e135c1dd881d17fa107c17f83b91815207619086a50e2e2a9c3c587830ba215ae626811f06e20d9a2a1c15714be00943d744d789ae1e2c5dd44d98e120c7c2928e991b9e009c35283d1024e2fec44b8b7f039e1eb4218882d09b2049c38484ed103a178c074856b0a8513660f784d897772eec1e483bb09da0e8c49c8bf911652eee276891f17f2363a26bc3bb09ae1c4c49183c9024e2e2c564c3a31165162633a82ed0d65135e35283bb154e0f1c3c185d1112e22c40f083b9164a2342268c49d177508b644e84ed004e0f1c484870909ae1c5c6e7858917163134465822d03de2b22116c31f004e232c4bb89a511022b9401386a5079608b218fc1eb09a108b60e787ad103a3494416831f0bc61cc42b686d7045a0e3a572c3a1127d2b2620f82ff076e23aa2c4c321069a047c2c4836689af009c49283c9127e049c5c584d6913b1044653889d12020eec46181e1083e0ee46c5489d994e22741e48ac915c9348e6c28c3c95930f1c3528aa715720f246918321159207bc75f4ac9878e2b24691c6a5154e2ae448f81ef164a19de468867712452eee00c87c495930c843528bbb0dfa2a9c38a8ac906e22c8408f8141186a09641a580d902a1329e0138909113a0f2401383c7124a0c8473c4c498e02272a572cca711dd227644e83c7004e206448489011572240c0f78c4911e122760138819078e227449f8937157224e4013893f1b0a2b9244ec3a31a46009c4e38d851139348e0138d231a5139e663989d09a530e8c4df4d23804e20641e38ab70f1622741d082ff142a232a5fdc999156b07bc61948198e6a1d0449f40278d4a2064013890b0d4a03ac4bd89a9110a2a0240cc819156a1d045fd8de1184624e25fdc027156a1c7c40c8c8f12052ad640c8ab5004e20645fd8717078e240c3a384110f32348a55acde110ea25ac4cc8ab49a471e0c2e88d2890332064075850502960cec5b88315062e166c5878c09085e1e4c2864c5d8a4a3a625fac1c11dd90d660da83589033009c47a884b11f617f43528d2316ee19f472a87ff1032209c6e78eb91a12178c1e58a15083e313447888af029a2e645fa874918b9373e0de81c11899348e0138ca717f531763a6868518b9329e483890511f23a446c04c7b8e26241a5fdc02717f623bc48b8911109e2ad25fdc02707a20f4c6ed88fb109623d475c46cb8e4a1c8c63d45439a4a115e65386cb0dad0afe4ca82be804f1a940138d23078e2fec2a18dcf08ad150e2a186ef078e2fec0138e7897f7150c39e873f0db61bac76083c917f6248458a88d104c21a5431e4543804e1a942a18d2392820f2c1e686a512f626a44428eb88a870f1c2a18d231d4e078422bcb1508ad3a9e20f87270d861d3222bc321069a31cc22b8eaa9a47009c2a183c7064239e22a1cea71a460f242a1891e9a473a9c0138853126224ac486893907a20f4c0f785910c1234c45bb874f170a02ac3918d229d4f3a9c5ce8e991d821c9c1e583cd079230fc48b8eb89d4f0f1c38a85ed0f123b041e489210e022c54468871512461aac7118915088a153422e8ea69d83009c4298931125624341e883d31d7339545bb867d18f7342463d8a2e804f009c241848108fa0214041807f0992130c759839f18cd3ace17f86850d8d31463848cf0946715ec51947b78f321e0a013ceb303c23144759841303d607740f083850d4a3ae41d088b710861a1458682d916ee34cc0358b530f6e009a75fcc7313893ae675981eb03ba07841e88b771a6601ac1d08b08857f259c4388a2e80d7166c75a40278582))) (q (q (ReplayFast.packedGroup 6 0x128c0e284110f32151c2f68715164a0764342874d0ea21c7c2c1861b09a6275c1e38413153d07160e281d111d636144e341d1838a07444688d85123d1fae6278d3105f20bf40f78917109e24443f5890d198e2aea3f5c917109e1d8c1c28b0d038228041d088b083a307143b181d10d970bcc42388d711ba23943658c4e85e71c2c40c84f103d61fac179481987a631623f5c1ef1866010469184310866278c4b342f392d621d44dc81270d6507ae0f588be83a3071438a82f303a220641e88d85164a240c4b5899910ea1faa40cc4f1189e37dc20c890312d626643f5cb13183d0bce0e2871505e607460e888e485e7275c1e48b2505e607bc49c42f3964a0e845fe41d191ba235c4238c4f1a620f1c1e48bcd11a632a43a08bda838b07144d28977110223ac49281d112120c441798d27137d0bce4eb83c70792206455b41d1838a249447584a30822052c0e889bf024e22044d28b2503c2232c1798417167a0d4417c831b183e1fac13542f387922b920e2c4a3038a2e74179881b108e235c46e88d1119e238c18881270676039c712835716820f441e98221063e343a40dcb9d0bfa1d8c0138a5d1222213c48b88ef05fe1a1426dcb25063e275c0ee8adb161a0b6417082c11d662c4c3a884af1036136a52ecb2503ba07ac52e841110e2362c4ca89670fe22402589cc23048a344252ec1270fe613c4359884b06222c4a359c6b3098a131c29747f3886210cc29642f3894607145ce85fd0ec60a7446888e3024e0c7c52e8be111ba235c423841f08320f241e988d30f7e20a432e874d1a5e354c1d088ac853b2e7459281e1053a22c434283a1198e1d3214ec1eb03ba07842fe87630fe60a7427883a105e50a76495885312620bfc14e4a5d83c222b41d088d3144f0c644ffc3c916791fce3938319079227fa359c7bf0f5a20a432e874f0e9a38e4279c4f30ac614aa32ec6d10e4a191e2f1852a89e30f4423fc2f9082d0bce4218d3309e211fc3448de905e513c64618b09024e1c942798e490a550bce46188bd024e1efc278852a838b071446882f3078e0f2455b874111a50bce59a8419115a07642db865c838b052c20885470bda13dc38a8e570d0a1d443a685830e3e19740e28ab70efe0bcc4d141d18a8e17b427b8a5d0e2a395c5fd8703144e191c0e28b8d0e7a2adc3bf89ef03a20bcc04c41c58a8e17b427b8a5d0cba18640e28ca48c8f17b438a874106462adc3bf86f7080619c432386b28947009c20889b509461fcc3cc496d83de107c17e82f9189e34cc4b687a9161a308c622c0e713f925b60f781c106b213043028c4501ce036c2c38dcc8fe7009c3f988e112c621b44c88763082217f46c48685142a2c9418f89d703ba34cc3a687510e4a1c9c4098b0d095e32323f9c02711c2258c43689910822362414e47f197c2275c20f83d303d61fca14ecb1513ae107c1e883d305391a9e1e389d68947009c4da88e10d4e1fc447f896d004e2384699871712c6264420885fd15b624d43a084010f021a846c486850d8e28543a684a30ea12b6e69987271af22a146fe874d0ad21a2440947f1804e26d43f886a70e2e23840a5832106e2322434289d70e9a0f1c38f872706ce1e0456d8934957730a455d47f18d4e009c47087f112db36144d747f18bda26cc4c1827712d91a9e01389b511c2258c436899112361a9c69188ff135e0c443f889ad1a4f0cec0738c231c4a0f4460f8b248fe3009c4708b15126a275c3a08d6a8d4f009c4da88e1162a24d459281e10742230214ec6a70fe20a72691c1ef083e0bf45e68c4e832b06bc0ca861c85ab1a3416a4b3b86622cea32ec5470cb9329e07189f48bc302c42f0828895b7072c56d4ca5816e086263dc24d0511318e2a988fc98bb2c844124c5b8b8216bc73e4c5790221c9468d4c2392e2308a622c3391a221b4c4088c3f8b0e1d3a251c7250946204a611c33b01b63a4a605c2210f351b2e69886b917990a7669986850ea21d3436584af05820b0c111829c8fe72d0412187f297f7151c65247f396820914687459d84b6270a090c5e91889009e3528121004e242c4bd89a9110a1672013c1210d4a1fcc4668027076e275c47645fb8aee17ea5fcc401080e10244fe885497eb274437e890697e3272c38089069723318c62b8908824304843f9c1e1004e1062141c54d05051e4e4fa891e82431e4c09087f301d6009c19d841706260bfc6d888b28fe71e4c09083a9077a308c01387f2967f0c44189890c8f271e4c4578121004e275c7474b0f896e139a55cc7111a4d20c60e3840a8f2704840138db4824304843c9890912ee2694440859d804e105c17d841903ba16723fbc5f30f051e4e09080270a0a052c3c980eb1426105c18a8317161e3024286842f05fe20c23c9c8fb109623d401387f68c4b0e9447444f19052178a15ac40106c9048609082b511960edc475802713ad0ad601382b5076e009c4eb832108220dc44738dab11d2096c3124121824222044d28977119624941d084f1127d048619a8027157222c445b8843117a106409081dd11661e4c63e4ab987420edc01387f30242275c46847f393ae234a15ac8b7108622f43fb422986420dc46d741218e4e009c18c870b187e37dc1aa835319160e2c1c484f1082e2ddc3a6812105ae08a424182b489e30c64385802706aa0d4c6458419082e) (ReplayFast.packedGroup 6 0x1e2c1c841c78df616d43c580c9076a0e4c2a98425084239c41c88a00819303242a9878b13d606a42da86fb07061c5c0e389f30451032651285530f1627ac0d485b50df603220d4c78b0b6a1bec2d2868f140103262a9821901920efc0d4861d1ce217bc500868b04da0e465d789ca84db19a4335877b081632fc7148cd3139503263c589eb0b6a1bec2a983a904da1ba437381cb1302110c08c8a0100260324701877b0c3229b2136c78b0df60ea42da89eb0aa608a42028403072209b428c84fb0232002c01786210132184430cc4e30c3118462a9861108f509b62218513140219ac37b42298f1627ac2da86fb0aa61e0c3c085ef0cd228045488aa909ba18ca10cc717038e0efc4f98aad17fe1e0a0e3c71701b2154c0d486231ce2138c50086690f022a845fc884c815f28d455386fb021e045408b810314760ebc1d1834706920d0452280af19b233bc419883d05fe38dc42e8717045230d2057c5530b6a1e2c37d89eb0cde280433480af09c609b43088219038e1e12057c78b0c462a5405780b5052118ce31982188cdf2a4455484dd152a18ce057847a84db00543c585b50df6154c3108e7104da2804319866f047d29161dc884918c6239a51dc103022e20ac192888718c6273a51ac5b50aa613e44ba8a350f16273a51ac5b50aa613e44ba86fb1302126c2488aa713d61a6c1dc83a7077a273c2f48cb310c2357c08c8201031d280624e801b0022006421b843b0a31278e37d85cb0a3a1b9c26849b98052343a4d1c72d190525b639386d6917f038c6f645318a62117a40dcb47129d1fe61ef894485770aec4ac47eb874222d23eec3cf188d1c363a186f68d970abc11f45fb8e3213dc37b832519ad07263148a9912ea2c041268e4a833f18640e485fa82871b2c4468143111e0f54383889b112a20fc5f441438e1a226445187070c261d8c38d82770286194c32888a10de61a842eb8c9f0eda1b441e3819f0a551df62eb852e8e1b1b2c446889911461c1c44d8895107e116422e88a10bae264c448852f0e1a047c1e383d5111e0ca46fa46cb91461b2c3ee88a88d97226430987210e9a229433d86291595050e38d81428c271a9444f45cf8652326a15ac717056915e618082fb0a1d115622a8cdb1ae113ce69987510b2a2042252cd53082e10640ed8d0888df07a420f44558bd21df21f6cda512d10f86190837115790e4e22485b50aa627ac4ba851b0d161a4427c8b5c86d303946f64231976a2ebc11882db87260bac155423581b208d468588f285830f841c482db0ed10a3e34a868d00310a06248849b0d3509fe2a38cec846b040c51d422f89da313429481290b9d072e37386d90b6a14620d3c52b0a5204ac02341a584de345a0d0c1ef0c0a070461980410f7e20a430485e50e121efc3fc87510e9e12943918727145e0fb409387f2827f07bc2cc8b731a620b4c0208b571aa61d443a78d010c1230cc25286d10e4607040558a2f0f7e2c3421888291a8902b66f8817080c3012c77b403b822a0c8438183710e2e36bc0d3803b06b6148201dc71706420dc46d781150e060d2c0d3803b04a218dc6fc84fb0af100ee08a83210e060dc41a583bb0e2e36bc0d383ad007601846fc8dab03420d6c09f851d013215242ab846f0aa611ac056827704fe136405c81a5148a0d8427940ad86d20a3c0e580ac80c3110c38b832106e236bc08a87030696005c160822f046a1024550836909ee1444030814680770454190870306e20d2c01d83a1034e32b422a849109660a022fac7890c261e022bcc52116ea2dbc37b451584ca2bfa1a2c2650c810a060d08280834f0dc438b8321034e04546d7835a834f17042d787170642069c5ba80190022006c21c8d81106d069e381811506421c5c2d785c10af21fac36580170032069c39e834b0bea14541a246cb8af21b2c41b8a3509a11fae08a870306420dc46f946cb8e7a2ea22bcc21d175106ae3a787271275069e0d385c10b5e16dc1908115027e29140d581410bed0d1638181150a3e069c2e085af0b6e170c38b83ad06420d1411a803b1b5e15e421b8019148a1cf40a086f709b21faa2fac1a70b6e1c5c1d68321022a1c0c09f8a450d96050426c85f48fd71e64339c6710efd17d62db8672846b17d411a46cb88120c8408a870309f6148428f86cb0fd605040d38a448fd70c842db8115034e291409a855c8d97045438184fb0a4217042d780190e2e0c8439e86f70ce216dc2e1851f075a15242fb87990efd19ce3c185c30f31197654c825104ca10e22bcc08f027e10da10ec73d19d106ae38b83210e06291400c835d0e7a1bdc3388788834304541d6871706421c0c1b88dab04520d2c1dd81a103562edc4d1835b04b2092c46c8a45027e050410e80b5015e0a3c1b0827709b213ce3cc867289b317dc2bc849b09b10a0638b8321035e2c7c1a2836706d236bc550827f050202e226dc5691c790bce087855502e90b06117823306c907460da8e32838b128c0e288d1122e213c488876303a223bc34282ff12da009c26d429d895e0b020e8c8d103a20a7438a8bfb122a117449141d18fd6247a0e2c1c503a21c2c471812711ba211c3b186cb103217f418f8be10cfa1efc414865d0e9a1d3c34184f318cd07460e2870b0ec60bcc2fe829d14b9071625181c5082207443cc871517f6236c22e88e883a3)) (q (ReplayFast.packedGroup 6 0x35c4aa44a18326255405b89230d8627444e584a10aa6262a250c5b510fe262c4ba86f511f911d60c98955016e248c49e83c9188624f40c98955016e248c361866f11910ffe39285870e9509663968a30847b1a2c73a4123824605441ac81b713bd064e1d588e9075e2744342839713d224f20c1c6e51c19057639c87371ce9021e3938721127a0fc44e940258b261c2c072815702a2295c6078b430c0a05740528123004a128422087fd0f72021c3ce85e507ca32020aec5930f7502de05b815d030602dc1d789d083071c9c05b83ab1ca223a20aec397127902de19a8bf1016d033e09e854f0bda14f43828460816f255406789b3004e229c1b9815d016e2714190887f1b5629643e0805f030603ec5cb418392aa033c4d98027114e0dcc190815d19fe29644a5883704de02c20aec9d312aa033c06bc6a51365033e05b89c5064221fc4c58c63139502de4aa85fd016e1d8c383807b114e033c4e8813f0fba23241d0893c819f255405b83bb11920e8c67c893c816f25542fe832113a61c5c067823d0dfa2a9c12c83730776136452c8cff0116017c0ae80fb026a0ffc1d183e102d6060c05b847509fe154406b8461032615ec2a2447588c611d42ad415d8642296402f86fd19fe0dcc38b894b106e0d2c53e813d02ba118c507898a89b31bf42fe83730642043c1a5871710fe2964551835b07c2092c04586f709b219cc31a4259954e1bf44e98717114e009c0f78a25136508f64aa89d1047a229c01389b3027e00ec464423d847a2324083837306422704624834a847b27cc0cb89cb0642296402f808b06e61c5c3808cff07c620dc59081a517b9033e4f189b300762324381895506420dc451989d1019e0d2c08788a7027f04fc62140cf86e200ec381825b04a6092c12c883709f60f045568ceb019e08f44be4a3392aa278c4d9803b119207a438187170e6a289651283e1139528961b8832110fe03640878d3f114e09bc58d49e38e2e2554190833510fe009c453837313c62fd467f89f306960f8c41b8a7d02ba04f42318b07131527ce12d89ca93c717f43a387989383041c40f824b04b220da4a5ccff049620da43bc379065609bc6138a58903f0de409a832d1d9629623bdccc302bd1b0e4d0887d0d831c9c1e483190e16133c20c83530712044416880a71a86304233fc31902222d040af833a8cdf0eec4e844279396109c4c544438cf62b720b1cdd5131501a622485c31ae500f64e58d4d0886232437c803d0d1618ac33f863c807b255401388a71a9a232422181631396262c2fe803d106e03e435289d30e6a051436089a112e621f41de88e91b0e2c944eb86b9101607640ef866f1cea15842d88501031201a41d48581127a17441e58c31145d00f6032844d020a097401e8eb71b2a360c23d855108c51b0622286910c8a19fe1d482411b7901a62d883a9031224f403481ae8cdf1ae44e586a5131619ec36186c1082e107c0da881f0cde19fc3bd481f8d0e1dee1de88e88cdf105c4e98027114e01944d0897310fe21f433786030ba21dec27785d30a1226f421f85510e2a18fc322825d14ed1dee0138d1916a620443d387d3100e20a4096845b16fe1792337c9a112e621f42c28a2f07520f2c49e4443934225cc4e8867d191e3954221416393960934316821f12aa353446489a112e621f454d816311d2361c21f8b25010214340ef80f1075227dc6fd893c8cc711244c5428f8d2a1a343318011051e20da331cb8f096118ce43f898b1396095c7084625804e10444d0897310fa23a46c384170d0a36145898b250e9a1d4440f8c1f0e4a0b6414e85a28c33009c4d983bd11d236144e28611805e262a2edc9a112e621f407181e109aa2cd419d841f06b20c4c18882d31a96055a2d2ccfd131513560f080e3166a0cec20f83d907ae0c5419f89c102ad132e4d0897310fa132c46481e1166a0f645b9841f0b42163468444cb988e0f3c49e8d9b0c4912961ea8be888db301c20c8c15082d110e2c887250f3a2e143fe8bc90056110210ec7130439109e2248b4c884b1bfc43b442381b61352202c0650a960de438e813d1aae29f45298170880734cc0358b7710210e4e0a284fd0a762bec2f8807a87230514189872d0dad09b612e8dca845313fc09b8540843316645bd41cb858200a456c838b0ed2198c11180bf0011071e5f08e5303520f4c25241a98cfa354c7298a2f1a12176a0cfcb3f0671059622584431ced02be7088ce71602093421c402f954e00bc05785b50df6154c28e86e70f16146c22186f513c627ac334844b089213ec55589cb17aa193c1388438815f154c2da802f0996146a017c0af0aa62a9c51a802f0b6a1bec4e789750de22b2c3458691140103262da86fb0aa62a4455484dd0a3233b40cf402f8b6a1bec2a9878b13d606a40178109140e03241df81c714022a4455484dd02ca11ea0e3c78b0d16072c10082130322071a0e5c6230c3a138c51981c7838e21ec53641c78cd21e043748e02819316d42a986fb0f1627ac10a8e71140219a41c08553042a16d45e1878b0c3a17bc37d8a0714f2052431184e3175605cc4f8846d03961e02017c5b50df61e2c2a980c9076a0e4c0e3802f140208641fc842312961882017c3b5144a16d437d878b0aa62a4455484dd03961464213821709f60464005802f1a0a11cc6a784628433) (q (ReplayFast.packedGroup 6 0x9f41ca412180ba019401e89c50ab20824568817506f204840d1846317a6052423c84770116185c26e8282834700f44e2805d041217b446f8e750b7613742228538824300f44e2805d0ab208940698463024211e426e8e74830b1d0401e805d01ae262c03289c50ab221fc0c280f9030e08941988ad108c60e540998479054e17520c2c4930e8200f402e80d70326262c03289c50ab2272c10481a315a208f404581850276118c23c84770c2e0a0e2268077035d068e02e8105106e0cbc15481a2847b124c3a0803d00ba035c4c58065138a1564104887f15a205d41bc8149047a1c542f688370f1216ac3578283013108f602e803d138a21fc11e805901321abc4e5898b04ba18ac2ac844d0c8211ec36c860f0f1108f64e585431315064e1d280d78192104405b83c5119203244e880b7120e1f5c067c9b300ba00f44e285550c660172064c0d70326272c06480cf007a27142da805d0aaa1bec5038e05106e18b44c58759159505767508ea31d9e386a064c0cf01ae1cec0ae89cb131600f44e289eb0d1616d402e8555019225d427c8e7482bb033c01e89c50ec61842067c03d138a02dc48389b300ba052c35289d30f16035c39d897310fa2c940ae8311062a0c5c49189d70a1a033c38b8401036a1e944de87830fa217440968c4c82bb02dc483833b01de2e1a06bc41100ba00f44e280b7127a109c15980d702ba08f44d986a513a61c5c04b8922847b32dc1df40d780ba00f44e2878b13a6272c06b85550b4a118c673898a82bb08f44e5805d007a271437c82cd154e057406b85b90aaa36a2166c427056602dc208803d138a0b344f580d713a508f601e89c508c211544e58bef0479115624d845488c324f4213862713a50b361668a8c884f0ffc4e9803d138a1e2c474803d138a269c4e543ff80ba00f44e280d70aaa0a3e31988e880bb272c213893d09b625542d889d107fe229c26589d30b8a262c01e89c508c2118c12b86ff10fe154c2248a4d14fe1914147805d0c5a06345a7446184ae1bfc38a85ed17f611845d382d5171917164aa89d11b0e02dc48388a7142a1892213c0b7120e0c4c1ff803d138a229c2e280d901c6109c46445b189b6255405b8907114e176c4648619075224f42d88627879e275a2d8c8e9016e241c4538dfd077a232226dc4db0b6202dc48388a709b60ec46fe88c889b70ffc28280b7120e229c01e89a112e623a431380e311920e6c49e83b513a234cc3938a851af2136c3a64627816e241c19d80b7120e1b4c189893d073a39444e845c5816e0cec48345b1873224f21ffc9b307fe2744453802712aa02dc48380eb0c690ffe45380b7120e03ac4d0897310fa2a0201ec03d1395072e19c81638e5a072a01ec3ff13a200f42d885ad0b7e39d434581628b630ffc4e886f9007a160c05b890713662d6c46485b10b8a39d4345862b15da18f421f82411b2614221ffc03d0b060ffc542893c87ff0ffc01e85830b932dec47443ff8c4e0e941ff88a713161d1c01e85fd10fe172425089ca8c4f095c4e543ff8c4e23241ff8955016e176c48343ff87fe274405b89070c4e2324071863586760c4c1ce893c8c4f0ffc4e8803d0b0602dc48385c316ca26ca1ffc03d0b060ffc4aa81ef189e0c7c20f8b7305f634740d043ff816e241c01e85831aaa23243a88685076223a20acc05f12960cb452c403d939618d44e883ff007a26cc37f81590c4e198c2904627919213dc23180b7120e35543dd88a687ff18d44e8803d13661bfc05b890702b226844b9887d131611246b98521114e13ac313893d074a23a43428b1307fe13ca313c14506262a143938ae10b2a161c33e86d70916089c3134643879a0f2c52a8a848c6b00f44d986ff02b218d44aa87fd0a361484378864311d2262c6c28557114d190e12b86428ffb00f433189b28c6b18d44b047bb93161c162ab8ce68c6b0e7449e80b7120e00f44d9887f062637f419c88a704821c1201ec03d114e009c4aa80b7120e1eec464850d0ff900f605b89070c6a00f24a5c71706f221fc02c805f106e2a84590450d81e21434016833e8c6b02dc48381590f7623241c08eb10c6a248c3fe80f113e91ff605b8907134225cc43e83b50762202c4e888e90fbb3a4c2014635840e21fc0b5813914ce18d23ddc0b71a9a241a3dcc06507020a420acc1591366036405b89070f7224f401e839d13a216445b847b9816e03644fe89068e9715445c447058942262a0acc0b7120e056457c893c82b3036405b89070e0a23a40ac89d10d0a354419d415982b2229c38288e91b0a0e744aa415981b2056449180b713ea241a0acc10d01fa20dc2fe80b7120e21fc1bc832f028a09bc15a807b07de29c409c815914ce3762382c3a51192036438280b71dd6241a382c3a713a119ce38a89f11c3918d631a829104ba2e5441b466f80b2365a31ac26f18f515ee27b854b0a39149e189838e89b3039c74a44a18892155c293447586760c5419f81ef02a2055c20c841f037a028c0118de4816f11d405b83a313a1064e1d388e8816f064c4aa80b7124626844b9887d038e11d41d088c888eb272c49e8475138a128419a819312aa02dc49186c317ea274426c89d317de15ec2d48e750ebe18ac50e457b88ea27140c98955016e248c49e86c313a2128426c89d30f160cd45fa8a8d0d26025c47444d98326) (ReplayFast.packedGroup 6 0x36406b80150016004c6f68b9901fe20ca052c0d90506035a010c0f701ae1c2c00a80611d12002c009801d0122023c044804f00960084439853d0ba218140f781e310b220cc052884d02aa1c544438259073621520aac04f002a002c02580131446150442284eb1c3102960058013002a00740308e8901ee013c025853d0ba218140f782cd10b1008607b80d70e1600540308e890016004c00e885f10d200fc09381ad03de278450b815102aa181430480210ba6029416e83511172107416881ce85bb035c048808f01120f241e888550342115444141ad807a00540058013003a018474480f710b20ffc42684051056035c3858e25024e0c441ab82dd078e217c434803f0e2606b4368852b0ba217642e987830f1a220c542872307d61fd40f68608835b00540058013003a018474480f707fe2134202882b0a4a0224048808f035a292406b8e25078e1c4c027804d19a611842fb849d0f061e344418d551066170443d844f0a3511862e584278e9e220a202c0d70e163894093831106ae0b743be83e7142e07b402343ff802a002c009801d059b00540058013072e0ebc1d6892d11062d5c4194191832215d453241ad802a018474480d701ee002c009801d06d2009c5cc80eb106621641d6884c82471c4c01e40f781ae00540308e890016004c00e8583035a21cc09180d9059a118407b83ff0dce147421340f7802a002c009801d10e6035c0938091011e022442f803f167a2f2c712831b063a0c642ff884d10aa055401087a50f92101407b85990746220a202c873002a002c009801d01ae0da42c88405106511862c180d7002a002c0098bd1108a164444b88830bae2a9a1ffc0150016004c00e80611d12035c0d68873059a048c06c858307fe2994213c84506d203ac2c88833109a0eec44143ff802a002c009801d00c23a2406b81ad10e6048c093808f0bee109c1ff84558752005400580131066038c1d1884c87ff00540058013003a035c0308e890e1606b443981270246036404785f7084e0f1c166888307fe20f41ea87b71055109e1e380d7002a002c009892d07922b4c42c882b0f061e344418b570e4e20cc72883b1104910161d4888287ff160c048808f0112013c02680150016004c2c88a491556147437a84eb198a14ac2eb882b0f12194c2c442cd824602440478089059a08f611e8a48859b03ac2c8884d0dfa220a0d6c0150016004c00e81ad108a009c2c9859110b220cc1da8882830b023c044809101ae1c2c12c885509361b8c37480150da21b346b083c710b20e541cc82ac8247160c06b870b0122023c04480150016004c0938ded024606140a981511066292405085ff0a56277c27586d509ea0d5c16e823d0a3a03fc4268a7b004608845c942a7809e012c27b8a230db214720c2c897024e2cc2030c049009601840b680d90309018600a801300160184422801d009e012402581d9054e181430485d109a614f443987df087e11cc43242a783b20054009800b00c2211400e85930b2220cc4418207107a0ef4147cb251091061606b8185050727d4426418580160184027804d009206141be828d04b6298c4c44185866a0054009800b00c2211400e804f0092012c41e818502da03645cd88331442164c2e88b990a7a21ca0c2c015066a023c044821b17360612030c19301ae2134188833b0092012c06c816d00c2023c04482830702086a141c0d7109a0c4419c82410092012c06c816d03b200540058013009a081c41e827d883e0bdc145423d8dfe21ea112c0bd0a5506b6027804b00ba288a0d1ca890079064e087818586fe01820adccd3007905663508d7b10fd035e428804f10f6033e6c0803c8193152443240b78d4a2112043c71b007901be2a8886480bb1c6401ec03d01b201bc4aa8087016e18d4483403d80de255402e838100de255401e89c500ba08540648eb102e9021e0678159010e26cc037895500ba00f44e2898b13960e043dc870500ca36641268463147e04dc41b40cf81ae160c4e885c9010e033a06bc0871366032402e828f13a200f44e2806f12aa017410a80c902b5021e4e8806f12aa035c49e8087073223a2043c03d138a01bc4aa805d042a032405b8907035a021c0ac815b82b6366c4e9415b8f1e17bc30e415980de255443f8a66810f00f44e2805d00de255410a80b7120e12d44748685070200f44e2805d00de255410a874d15ba021c5e289d281af035c58a88e881af02dc483803d138a01740378955042a265a064c05d007a2cdc4e2408190161f72037c15900ba00f44e28b3700de24f406489d113961b0c491808111d2095c02e803d138a21fc06b415980de24f406489d10d86248c040805d02b20ffc4e940d786f2382c146829105c63b52040c9cb0192274405b890700de24f418980d711922eb44d986c3124601744c584050101048619d80f101c21f7206bc06f127a03244e886c3124600f44e2805d0412262c032808106f21d2a037c19311d21a9c01e89c501ae064c47489cb131602045de89b30d4a274c3a0806f156d020602e8065007a27142ac80b7120e03244e889a112e621f4231870508ee26cc21f80810a1a1f72037c0b7120e00f402e80d70326262c03289c50ab2272c104818502420364037817306f227d4491406f80ba03e40828837049a0cbc3a0806502b6068c146806f17a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29d401e40d784f600f2064c27500790246324803c811f09c401e408984f200f203ac45d007901be358803c80ab1aac01e404f8d5a00f2026c6310079012e13b803c8093192c01e403f8ca200f2010c64d00790056317803c802718a401e400b81ae1c2c42f8869007e00540058013004201344268311009e0154024833b0672129406c802910560e941d480d710920d34048808f0112217c434803f11060714040884101922922024c0550822013c06b870b009a213418880210122023c044804910be21a401f80150016012c0098833067612943d180d901c620ac52488410e8215540b681d908320f1c079806f02be01d42fa86e90dce0e5428e82a30b6a0f1203ac0890016057c249807501ae0154026884d0026005441983110676038c4208049009603640108091011e1e8c524855502da076420f82f70672090433a866905960a3a0afc021009e035c026884d062201540058013002a20cc19d80d90e1621a401f885f094a20ac0448091011e1e8c52480e310821554079806f169e12742d9851b1cf621ea079c04d01ae21340448091011e1e8c11e405581ae0134426802106220cec42c804f002a002c0098055073620ca064c5550191015606c8091011e0224024804b01de038c52488410aaa2982027c0d7009a213400a800b0026013c42280f310b201543d1883281e700540058013125a035c385804d109a217c434803f07922b844fe815f128a06cc20c405580aa008410780150026002c027884501ae013442680490096376c0f6884080ef194c01e405581ae0134763884c809f035c026884d00aa3b1c02740558042154c432404f8042002c0098015125a013c41985b701ae0224153887301923a240938a2715a62164415820f0f1e01546598195076201da064c04900962aca027c0d7009a2134188802100920054005804b002637f4420833b0aaa03640b681d9042a37ac41e404d81120244047804d1492008402788410aaa064a037c08f00260642027c0d70e1601bc02788730112024404780210bfa217c01f80150016004c0938a2710aa0e8c44183a1073e2064419884903c213c40f5841907aa1aca037c85900de013c43980d7002a012401080890122023c0268a4910b2032474481270bfa1c2c07980d710be21a400a800b00260e5c1d583ad125a21244198ad30e4e322c6998d530e9e178c2d08a2c81e7013c43980d7002a012401080890122023c0268a4901923a24093870b0a561b441d58e511091032610a837d05e5029632b803c809f0224048808f009a292401080d70e16013c02584f70a8e395c29e87150ba2221c064885904b20292064c02101120244047804d1492151c27b8e570e2a221c027804b0a7a174406b8d610e421cb444183a310a902961cb885480df0ebc441404d802a002c009804d10b20e5c1d783ad125a220c3d08832809b00840138841009a01bc441404d81ae013402480150016012c00983a3125a0f24267841905ee07641bf8287069205aa037c865004e035c42f8869007e0054005801300de071c419406f9082012400a804b18722b42010c0150026002c0d68845003a03cc052802101922134752806e81930ffc00a8013001606b4422801d01e6164c0cb80a501ae1c2c04780890092012c41e807b043635344268a210ba2032428580d906fe05aa064c04f009613ac27680c910e503ce0b480150016004c00e81ad108a0a0c441859101ae217c434803f107a03cc1e883d3059a323c5bb87510e4612ac68c8a2f08261dba166c0150016004c18e801c81e7035c38580150016004c00e8283110606b44228591014a052c16682dd06aa0d44079802b06350d4600a800b002600741418883063b06b44228591014a00843ef806e86372f2444140f3910616445e48883029621a405e80f31d5a1f2216ec0d710be00fc36a831b063a142c284802b19e50b3606b870b002a004c005883d10be21a401f831106761dec19c42838016004c00a8833014a0a0c06c8b9b13ea035a141c0d702d200540058013003a20f441981ad108a0244047808910be21a401f828303b20ef4424841907920f441e9885507462134188880b037e0ce2141c0a50092012c0b580d70e1600540058013003a20f40d6884510be21a401f837f109a0c441de88490676202c19c8cc302be0f440df41698016004c00a8833014a05a4141406f80de21ca141c20700920054025884d17360df40b5416981ae0084052804d00920a0c06c816914f6090414642838016004c00a8833014a081c024804b03db0e040b541ad814a00842ab8864830b2b1401e40c98e2a1512052c0a510e60084064855f009a21ec0accabf0079032605288730192008207bc45b0fda09aa052c0150016004c00e80d70e163a2405280f7105505560f68b2c81ef013c026887f0e26333c43d40a581ae049c2eb852b0da2056464f40618c9e00f2010c0150016004c00e80611d1203dc05280210e3e0554553842682ab013c376804b0dc61504439815501ae024404780890bae325c44b885514921d14658849c82ab035c00a800b00261cf43a18887192e24b2052c0f7002a0184744800b00260074047804f00960364052815510e614f42e8860503c606b4419871501fe221c50c85f90a1615c40c241ad81b2035c1a6804f002a002c0258013144633dc70b884482ab) (ReplayFast.packedGroup 6 0x183e0058bb68c17002c6fc40af801602ba2f0c00b0bc117ee00588fc8beb002c70a4539801614e22f2c00b19ad1276005849c86b7002c1ad436b80160daa2eec00b1ae9176e0058c848693002c1a4431d80160c722eac00b1a7d019e00580668ba7002c53345cf801636ca2e2c00b15d516ee005862084eb002c13a418d801606322d8c00b12f110de0058436892f002c24b45ab801629da21dc00b0875123e005848e8b4b002c54545a180162a922c4c00b14dd15b60058aa08933002c536447f801627c221ec00b13cd10b600587c0868f002c5234099801602621a1c5910ea10d062cc875084ff023c01f41eb8df637420c0c1eb03010676393874d150a35e42b48e3883030c4c19c8243067630a44dc83cb08fd04960218ade8237152429d411981c63352036c00b015621ac37d843b086e01b441d810f023503fe005885d18de1c5c61a406d8016125c2478499015621ac07f801d0e8e1bec08c80b7105610ec21b806d125a27f406c811b8a3e155c40a406d8016310c2378ea103d202ac435843b087a203c3fd842d086e0e14675885d06220cec66180d90a3e23642a585831072276c03641198016141424c88331d1a3a0446c40b7801602ac4358411091e125c24c87630e0e01ec05b80ff8df616ea055c0ff10de049405540ff824a20ac0ce883b004e052c0c080d901fe20cc0f0813f0832054400e83c7023e046c08c8343079221741a383668303002c0928027108a067441d870311b22e840c0419d833a009c422812516e20364542882f0dfe06020cec00b0b06009c4228125033a0d0446c419d8296203c3fd842d01b227f423a8119003906060058499091e125c5ef80ab10de20ac0138845087610f421b88d919d6160c42e818110762d043a882410b8906060058499091e125c6e08d2b02461f12055c82b0302036405541818016104401388450df6168424784970932236413f800b0932009c4228c5f08e2104437d85a10e6a060441c8715186a3904637418180161264013884518be11c42e787171c822172055c00b101e12640138845024a104437d85a10b12317c0f785830c0a20ac20c81c10ff6107c169860901561efc41481cf0faa11c40ce8151018615b42f281810b62173a2c4c00b004e211437d882b029610ec21e85a511b20e1450f8ceb01b2046407f871510ba00744198ded107104960058411024a009c42286fb0b4210ec21e848f092e12642d5858911b2317c23881ef189e285c60683d510722f7c42e871d143d16260058027091e125c24c85888b57002c2088027108a1bec2d0848f092e12642c188d90b1303fc4198c0d04ff0e8c5ef4125804e21141a0800b10de009c422880f0ff610b421b81251072162441d8b730b0609fc46c801d01b211d22c4c00b10de049441c8027108a10ec21b8589003a04fc41981150a3e152440a4125801616ac41d8027108a203c3fd842d16e6160c46c80d901fe20cc0f08a1502a210641698125035116ae0058027108a123c40787fb085a125c24c8b730b06280446c80d908ea16aa2e7c00b004e2114208843b087a126437d85a1143e24b45138c6f186a1cd44158c03181a317c419811511b10d0e2d8886a8233002c4358027108a046c06c882b087610f4247849709322f7c6e08343106604640f087031a7e33ac38a885d107217260938150868721ac01388450016045441d8499091e125c5ef80d9087610f419d831110ba33ac1a0c6ff105d046e06c882b061e046c1a08d2b06850d06435883d004e211418780d9068204541a1c33b10750d0621c86e910d6009c4228bfb10720c3c08c89ff18dd046e08d800b091e125c24c8bdf1a560e6c08c411b801610f421b811b068204641a183af10de1c9c3a685c58cf625a44174341861e045429f883a82370d0408d45bb8bfa155462f8a008b4b002c4968735091e125c24c85a5075e20f4013884511b203fc41985b10f8a31bc1e48b348b631c5c38a885d144e20e22d2c00b0e6a123c24b8499087216843c68a8d07661a6c09180cf1655168641d8747107a009c42285a11d0a002c3a3883b107a009c42285a1087610f440787fb085a169426a882b19d627d442e45ab803a154c40a45a5875220ca2d0c00b093203640718e8d11b1162600584390876151c6a0882b0bfa12643818cd70b06317c5b9886e807b173c01e41c9839200f22bacb790079050e0a1803c8adf17ec01e421d843a00f22afc65d007908c6118803c845b08b401e45439c9e00f229ec56f007914e6731803c8a172bdc01e44f59bea00f226fcdc50079136e60c803c899731cc01e44b5965e00f2252cc2d007912762ee803c88f32fac01e44739dfa00f21b5c36b0079118e3bc803c80af015c01e44619c6a00f222eca1b0079115667a803c884f344c01e441d9cc200f2209cbaf00791016737803c87ff2a7401e43eb96b200f21bece2300790dde717803c86af2d2401e43518eee00f21a4cd5d00790c766b7803c86373a2c01e42f589be00f2179c99f00790b764af803c80cf019c01e42cd9c5600f2153cccf00790a8e6b1803c851f353c01e42839a4200f213dcbbf007909e669e803c84ef2a3c01e427586ee00f2138cdc3007908f6634803c84372ed401e41ed97aa00f20d6c2f5007906565b6803c8327182c01e419196be00f20b4caef0079057e54c803c81e7)) (q (ReplayFast.packedGroup 6 0x23344bd80e308e9028e321801d028607bc0a28c331d3e313c20f842305a60f5425e88b71d7a0464071852502ae028c09844bd803a050c21981ef008230cc3218649082a13544598db103de107c62782d31d3e30cc02084bc8c93232c4bb84d48c8700740a181ef18660104219864913aa25dc3588e9f189e107c16984bd8c8612f2358c4330c92050c4ea801d03de1054328c93f074a23aa324c6490ca20ef447646518286361400e4649803a050c6c283bd003a050c0f784150752234a321c1ef083e0bf4619804108ea039c7778d0e8287051403d81428867051403d86510866050e0a188aa8867007432886490c8610cc21a897b072224ac6c28e5a8c87007432881ef008230cc20f8c4f0c920bfc33e86b90c861afc0f78c330082107c6278b7307b2397456e4651828a01ec4ac82bb003a2dcc56e8587095a19441208add0cf6053c4a946519126108c4a1885712920ce419f831501ce19f44f64649828a01ec00e8649116a233445b8add003a22245b98587117a34c44218e9f1a5d19266aa8d6511550a4e149821a868f11242ab834686131b6468f408186120c0c04c401d9386261c32488c50d8624e4040801d12a2095c328890306262eb435844b98e7e12e2361c01d12a20e6404046b380ba01d467b465187560202324c081003a0ec44a8427784ae053e37f823c803b020413b83a50c92240c0a28411029e228c03d801d04ee26644b58875118a071c48f832906f21942324c277073e020213bc01d0c9224e40a788a3133221d44c386c100ca09dc48f46578e0208f2324c657010109f61968e46829f270c0a78027135e261c37f808104ae112432082d50de218b462d8e2d0a41053e46286491206038c3c988c50102012c359893904fa195c0a7427d8652185c1e38b34829f012c5fe811f029e014413e414f918a192448180e317fa053a359c8c50c9237f448146498d66272401389af0e060204129801d15ba19ec32446b3803a02044cc8875073e24e435986c1123d1ace091808104a60c841b8804b1b7e1782357c32106e20d2a1b7c32106de0d2a2cec32504960dec1a540818d5e02042ce89028d5f1abc0408903003a261c4e187010026057c32089af087e167c5c246b182be26ba357c8c5003a020448188e50d0a1aba052c6a101491abe00e83a113d224e2355c08f170118ce18c896c837308445d2406b8e420c641ef8c9115a62b745bb806b0371020604086330d56247c0a2807b130e1ab603283488d5718cc040891f0d5a04d435589c3019e11cc032845e8d5b270c3198081063a247a355c9c300ae261a15ac32905691976120815e8c67228c00e88e5133225ac43a86851626100c3a689af0da618ca040c9c311ca2d041208245010117961c08b6084d3090425042298dfe11246518a290a41020600e899912d621d404080130cba26ba085c0130ded037e03a822881bb0dcc190810a803b0374481859d01ba240c4e3826902960dfc06f89510dfa0f8c355834b19fe043c00e8e7f1392179413780b114b1179606e8903138e037c4a883b911ca0e8c2f289388d57037448189c7077223941d1893901be254419085e5812e247a134c9c301be25444518027135e271c2f2826918be2e9c4c3426981ba240c12d89c70dfa09a22f2c0dd1206096c06f89511146009c4d785e50cbb29fc4c345e5938e037448186fd0dca1bac37886f30c5618b42ea8c5f0bca1484224855c87df15240d140df938e03741d7890281bb271c06e80df07de270a25cc47f0fee02621f7c4f90e720fac4c3891f08920c4429f8b0281bf037c06e89c709720fbc48f83110df6197462f8e7d1386113c348853f0ceb324c29046738d160ffa1f7c951076a231445180e312a20dd46fe83ef0675198e37d8c5f1ccd12e64e380dd0972270c2248986897312e462f865d930e270c3458dd489731bec32e84b90a31197627d86f1130e270c057c557015d195e12b89c28c9308f44e146358e2e36e206fc0dd138e037c46283a912720c4c319c3390482270c0af898681bf18d449c89c3094a2394189865513ae18cc19c89fd0796091412180de8c6b104431a87970c92270c00a81230df61a2c11e827902d22dac0f6860b09f6150a324c1230e761bec32b89c3002609e458086491cf5195e3ac86348c9319245064635832e0e9c47282ff083e18d45fe8c5f1146261c4e186538aae072231ac2ff032e10440a289d7083e0f1c5fe841300f6228a319c3cd03b6106206fc0df179d03760a289af0c6a254401380dd11462724319833b0f260c3c18983791272194602582b48c9f08c411e4633935e03bc462863512a2271c4e189af004e228c37c83bd11ca0bfc1d48987082e0f1c5c586330c6118d631a89af01d6271c19d8313073a24e231ac9c71146104431a464d8df21a2c54643ef861e24e41f784b48c970dd41f78329096919261978d5a8c6b26bc4c3895100ca0d2448f87a3076a2312319c065061e0ce41208479047a09dc25d844d0d162e2c2d88e7c8c630de425a462f8dc21b74091804b06f20d943b980608c530de40258b808c4f04e404c4625821e15ea310c0b501310c2e18587868a5f049c1f283e702ab14bc0aa80468c3329ec09380d90a5613ac2904617810e0db2308c4f700ba1bda005c00b0ce5128600584a08393002c0e4456f801615ba0b2c00b02c9) (ReplayFast.packedGroup 6 0x198e01787a68c9300bc3ff4643805e2d4a30cc02f0f5915fe01787be839f00bc0e7457d805e20422bbc02f0f51157e0178d2e899300bc58644c3805e1eba25ec6a51269120e19c833f0626120a1f9c4bd09861d5437586f9164e23e41da847d04820afc1f98983117624540778a7a898f033c0258b3908bd0fce39a87370dc61bbc1ba84b507e61ad4262c04b08b9130e3aa847d0e721cdc37586f90032006c305863a897b096c23e4483926a03bc45944819182284c444447d8dd61be459187390e6e1bac37c8019003600441bbc4370c810d162df852085eb2f9400c801b002202da15fc7370e7239ec37686eb0df234ec320875304b6148460280d90e721cec4fe8cd083a315dc499413b8afa15fc37b4085820e0edc041c88b004e235203fc54d00ca08540b9842b0276174a017c02f1339019e2a6853a805f25fc0e88991068a226c01389490906120423e8085010601fc26182bf00ba01d40ac8067011e245c1bb854d005e26a40f685b90a7613f427f843b05ea12f2017c70b005e30721a2c345132a130e0e88bbb1321127612d83e286ef07444c8802f134a1644638434580ba056406f808f06ae1134407421d802628720e8c377005e2694241848108fa0214041807f03a21b240a287070e1623ec4d4891700762d5458441d1933a00bc4d284c7099207446dd89a883a3087447d897f02be090422480130dfe00bc4d28377098e13141a285830b322e9c45e89951ae6226c30c852915c2245c27581d0868b31c41bb421d8dfe157c4bf84c3135208743798345093908764bf821d04ca057a261c377005e269426384c909861c843018583174e36844ca421d92fe1bfc091801307fe057c128880f020613ec25f821d0dee1cfc25e455f889225fa24ec327064a203a23bc7630f29111e12d815e86ef00bc4d28483090211f4042808300fe25fc19e8c650392057c2c1825716f62372098c0131595046e03a811a805f25fc098802f11f504c61bb86431292048c04389a90262245a1bbc6431292111c23b89910c92127422384771322190c4a48117020602dc1bb855f13390dde026837700ee245c1338e1f074624c223bc643199a2522223c6431292131c26186631322009c44d84470ab2180c2c983bb1179111e32189490cc62644013889b1352120c240847d010a020c03f86730cea0c9c192880f00b62eec15f80750a7607b423b85f1088e12f233ac9a90cc6264433987350dfa1bdc009899c8ce7120c240847d010a020c03f8bbb057e01d427e81ed097a01ec4ce46638c8625243248663021e127624e899c8cc7190c4a486490906120423e8085010601fc44d866308c2072463246638c862ad44a446498aae0cf455a889a8c8700bc1d788fa804b078c012422f8e2208ba0d3c711034d0b0639682c08c4710444cb41b9870206e206fc55101bd0c2e108830a8c3f1c3c4d142598e1e096215dc33d057518762d78c9c8c37155c70345fd88c239122adc5fd0ab515762fe855c8c1b17f43cc44e98bfa13a2272c5fd09c917e62fe85f88bef17f42fb401d8c3600722f7c61f003917b630e801c8bd7188c00e42138426007210bc217003907f60fe801c8403080400e4203840600722f3c5e7003916a62d4801c8b4f169c00e4215842a00722a3c5470039153e2a7801c8a9b153400e45598ab20072270c4e10039138e271801c8bd317bc00e45bd8bd600722ddc5e9003916e62f6801c8b6f183400e45b38b6600722dac5b90039137626e801c8aab16dc00e420984120072106c20d0039154e2de801c8a7b155400e44618b6a0072219c78b003910b63c7801c841f083c00e43e98f22007219ec5530039015e3458aca805f25fc4ce802f00f6015c19e84bd0e720fa44c8815f089213e41208b0307d6036453d891687d300bc1ce8931076a0c4c5d688bc867b1be400984c709861a2c39b8acb0ec20ed44c88791117a00742c9860280af25fc4ce807b005e1be42c18057132210cc25e80f30d1626a411e8241067a226c1f4842c8867160c2d4842d98e2007203dc6f90d2209c202bc6f90026057c2248b010b7e16b412686730032203a017c949005e007402b858318e1015e4bf8949005e007455a889b00ca01ec39a8123133a1be426384c5066a194c4c88d4d18a222f44ca807500ae1544230839303da0ea4595402f933a25fc017878b135210b42da8553039100be4ce897f086600bc4d4842d0b6a0722216c6a5132100be4ce8433002625fc3b18195005e2644013889b085a16ec2c185bd16b622f225ec01b00320044407443392fe131c26281450a9a154c4ca8cf113210fa64bf806507021ab448b8a3f073a047c3fc893085771bb439b87390cc507ae02e807500ed07466758930828727d419c8029048d04c61ea8b9e80a71ae42c3859503de30cc020841f189e11d462b8d0901ce1ec402981d081470f7c29e407b828a01ec00e80a31126256415d843312ae1bec4a188571292046445a85c3026203644a9814307d207ac34587970ec10fa65818449128d07ae37d8be51cf61a4433a41438e6e07aa098c4330146255c00e814500f62524449895910ae250c08c8125916a0cec18983a9125104662118145023237f407181e30676055c19f89f50da60c540118131024a175c5578d351c1e0fa2098c3591afd028e00e814303de010461986430146))) (q (q (ReplayFast.packedGroup 6 0x964459409f8e8e052c42188b7013a1c2c27680c5116a0e74459825915a6187c70f8391182e04a4351822b184a09ac07887e8813b1c2c2eb80470622027476d81550296078c28281e71b76359404f83d507ce0f941a68c6b015216542c3833906762b74014865b0c861f2c07a80c10449079e0f18155008e0c4404e833904822734250898c815302a40f9860483c7011c188870b013a027c1f285d703c626d411784ed0bae314476d858f0b0a079c22d8c9f100a1ca432441e78eca079c36b41e3813e0f7c1ea8d650d3e2534460839b126905560aa809f03c635941ea889307be22441cd888883c71c2c04e809f03c622a2023c0470a56027c1ef83d50c0514be44883a11111079e330845b100e15f20f1c5d70a5d011e295809d013e0f7c1ea80470b321db2023c52b0e16027404f83df07aa175c0238dbb0ed9011e04f83e70bae1c2c75d83e5015218140f185251d7a0f540f383e507ce011a301c603072e1faa301cca1125114ae47c809d12121a7c47f8905013a2424009852b1596160c33d88168a570274484815f0026112437f8b01049a20ec27d8d651b9113060098b0104fe125a1a7c55712e908be05484ed034d02760aa809f07be0f542eb85250e1602741208ebd1d760d3c3c384c1112223c419d802916c624bc49d8243094208bc49a44c1813e0f7c0aa83d5013a1e1c38585d71d76149475e852b073a23cc120894712a6129425088d509822532295c70b1d7609044468899114a12940af888b113e13061228243045d027604f83e507ce175c292870b1d7a027464f86d10e561ca429480470152116c4028649098212b46ee409d8e16175c04f8ebb0a4a3af40aa83e507ce0f5404e804703cf2d9c295409d8bae027c1ef86b70d7a02740f382c316c5079e2eb86bb0c0e079c04e86b70d7a0b0c6d8459784ba2c72054c0a90c0914ae3518ce10fea1304301859703e5055604f83e507ce175c385812702a90d3e36a834f0a551ece032855702e91ec61d788928f0f0e8c1d789288edb255c1cb893e813f175c3858aaf0eda2b5c36886a106a614a41338459007d027604e809f0c0d02a605486028cff0f54623464f8206045c24741f782a207dc0a94621864e3a0a2e3c5c7136e1c0c4e7898f0b9b096c22480130c81171e2e388ab004e25641d688cd0b9a1e1c4ea45cd804e0ebc4ac45c7939e1c0424e825b131e28e4009808f163a20aa24ec70106fe127225ec80b1d3911ce37d84610ec10c761e8841684a705ec49a8253136e05ec47f831d113e11cc1e383c912360de43188455136111ce208841715c20bdc6c4824108e6246c025837910ee0a1c02f80591c622962239c86d0d8226d425289b0863b11cc48d83c9063911ce0bd88ff10da258c5708241063a37f41e384131362033c0c08d7d0cfa27a4542867b0d06014c322823d0cea1b6c2b0879311ee111422f431d82f623fc4368963059e1c9c59a89d71af90b3e1898389082e106457089fd08460b3c111871b005227da129c93511fe21b44b183cf0e5a094c48d89b1028a171c2624253828a19fa10bc31d026a11ca106c01303d6037c1ab808f089a21120bdc25302f60eec4da8335097a24d439388e11ca226d20f6c20d013105ee4c188c113621c04129825b07c608f444f817b136e188433d8add136905ee4d8870104b608f4009864109760f8c44f88c102f6094c09181950c421a742e686690cda07b43bf846708ca17a42f580990946085c4a64621875e25346c48a1485c71a2c327417b9362004c380825311c221b44b1825b047a190425d898307c6227c17189b50d3a19a4262891b0eee05ec4a6839712690b8e1f1889f075e36144a640338e02004c12d8641006600e41bf866f0f3205d46a382e30c411ebe2ca85870e1d0f8e009870104b60dfc58e8b8107c6023c42247ad86422a4a3cbc5b50ec105ee04b8b150f2e25320bcc17902f61d4a3d4c45f00411e9e1e68cc08caf10242f4878284a7195c33d82528caf1e9c129c9b104a6195a3d3c7a7136a1a4c4d847a7873e27a449a43d987b206a23d0c203042e02623cec6f91d0d1e66009825b0e0228e457e8bd88f2f0ebc4da47938e2a16e43c1479180c60a2a262c08709891e3e2d485b505e91e2e27c85a712e91e1e2cf87a116f625041cf88ec8efb0c8404386f68ef71cf44ec40578892015c58180188237017427b811a8ef320042be456f8a7215ba3aac57b140e02b225ec3a111fd11f608c86f91ce6118432684d087e727dc2bb41f7814207da08cc11907e61d5437c87370e722a9c17a8271128d0466553847d057e046412d86a511fd0466553847d057e1cec1208ae1097900be017811880d700bc0354121805e048226ac02f09a911b6017846c838f00bc0e3415d805e0572012c02f00491b0601786c08cff00bc33f419d805e06720c0c02f030111d6017847489e700bc2794579805e15e2201c02f080506a601781a88eef00bc6914773805e1fc23b7c02f1c711d4e01789ec8e8700bc683471b805e307a38cc02f184106fe01781be8e2700bc4fc4161805e0582387c02f0f651c160178e3e83e700bc0f946e3805e264a36cc02f1d45143e017850e8d9b00bc6fd46c9805e2fb2361c02f1a111afe0178d1a8d6300bc68743dd805e0f720fbc02f03ed1ab60178a2e8ceb00bc409448b805e122a339c02f0f39) (ReplayFast.packedGroup 6 0x7222a2c00d099e234229ac3a1119d14ae2198e728a0f18b419786f689d319942d244cb8dc2332a213c5070dad0dae2ac88da86c31de422041bd86d6233c00688d1062206f419c8241170a1d4421f867b0c8a239a0dec58b0b360d84283836b119e03bc45680e101e2003446883110e16235c42383390cfa1d4c2458221044e20d44898b510dae06f439087270e92234c1cd88d50d862f8420f86ad081b1aa46ee43f58e461c942be436b801a234446b884706d623540e388d5066a0034468884718fa1b04469436b91ce0dec1b080d904b61c041a5859d0de60c9c412859711b50d8600688d106c20d2463a836b001a234446b884711aa071c4fa874d0e4e31f446943ed824e2d421b5c00d11a2239c33d834506c327d446743458e02294411e42e98232042a0c2c11f0309097619084ca801b097446d800d055b012c1fa425d801a021c02588e706ea11541b24187865639b2004c423001103fe33d8ae113fa2a1412080d90b060fb206ec6f90866154c546400d801a239a01dc54719d9003600680ff0106222c06e803b11aa235c42384d5115a0ea446a88e10dfe235c42388eb15ba0c7c33d846d1a220506120823c801b03fc04188e10dfe222c06e832900760cd446a88ed0e2e10043a082a1030e097405584fb19d61dec31b800d05d20ab41768cdd01262c2c31a81411b460dac2db418781ba03fc04188e111da1d041b083ea801b003437f8395167606340c38a0917c60d141e2436181fe020c47086f114fe236a150c6ff0c5a09346758a7f09ee109a07fc0dd11ce02561bc8087009609f404a82a30161037606e88e101fe020a06ec0dd111603fe473822511b5037606e803b11a60c4c19d80d901c622b457085c30482239c11488da81bb00ec469831311d61c9c46d833904820cec3a780d90b0608a4473403b8076236a042c4f709f61b9c381832106e2173c1a5810f1456175201dc8d5119e021447080dd00761c0c07f8a510d5d03fe1b8888b0206045c05583a311a603fc59a8c3681ff0f1c1e78b210e2e23b201dc8d5010a238406e888b119e0c84475803b18fa04fc19e85fb11cd03ee04382368077233c04288e111aa1c0c1b880dd1116234c1e0803b022a23b4357835b079e092c6278555067a17d206ec8cf0113155c2064085919e235404188db0d4a23b404280dd01120a8441280fb01fe239a150c3210a5503760418a3911cd0216041837311aa1a9447687ad01ba101c150840107820214307816b06c229446d640dd91aa020c19086a511da1c5c1b98367026a239c38080dd18b9042e37c810a846f0054386421b8d1630ba0adc76102b616a42da8be2832316b4578415b8ebe1cdc24d81230826015410d877f03aa0b6c11d8017032208dc0ad853506d6118428143f586ea0fd42d085d316d10d7e09d8580846301340ad86ca81ff1cd438b86fd07720c841b9834b069a037412880ff026a004c1b3835f0efa188416d84fb0a021074118821b0866006403d855a846310745468231003201ec2ad85b4883b1a443458018880730dc465438d88b22dfc0438d14870f116465e435f86e60c8476f43518096021c1bc8a590ada1bcc1b185750c4d0b96482822511f105c61c386d3071904f61bc8403027a1c7453e817100962ce41a8843882e3100c2c2841d080604f438e85870a8a07541af854b09d20de453e8171108a125c2b885f910662ab42b6892d1d9603644fe8b9a82e3100c09e837905ca34b40b842e580b210741bc827305c905c6201835f0a9613a420e83c702e22b8c2b8840306be154445d457188060d7c2a884e9027a35342b888f88b0f100c1bc86f50b0d0d7e20183790b0e1074201813d06f20d7c3678b3289d3100c1bc854f09d22ccc2c3c04b162d084e02f821302e513a6201854f083a1c7409e83791ada1b3c109835f13551076201813d083905c620183790e3a04f453e82750b0e20f44a38171007200dc02c813d04ea0de43a5855112a6366475b8589016a11ec60984b709d208022c3c4030b0b0de42c2417186f21c7409e8a7d04ea05c441e858580962ce20b8c275027a0de402c880902e115c619084da8a571bf467f44bd8e061aba213c45f019d0b0618983cf0e5a1c1c371876b05821c62201c9bb044a2612181c3031da50f9e032855902e50dae2b885f68693167c5e4427586d60de41a4805f084e09d2184c6b500c10ade4e6893b162a239a135c359099108be1268a7e8457084c1008098844b019410b41f389f610ea0f3c4bd0805054657087a7048627dc06086cc82530acc1df40c185fa0be42bb40a9809a023c0f5409f8df61e72016c09d013e222409380a9115e32ec4a283e710860f940fb80d9005a23045a88267118e22ec37f8449067a057c28f8309014313ec151402d824e13b459480eb14f6054c0a8802d0142130a054c0a9119619fc04f8889024e2b4c30140a9813e22240938ad31591027e04e809f115e02a409488b507aa052c42183a30181058e29e8461140d04a604f88af075e02a2062c559176102a6465809f15ba19fc45a86851881027e04f88cb015219fc45a40a98e1602a456e8685073222b2054c311108622dc45983df15c227f44f48ad9056e058a04fc14b013a027c46085fd0a7a02a445a83d513ae22b41d388b507aa210c060c8b317c21c6412c40a9842a0fa42f6839d0ba2)) (q (ReplayFast.packedGroup 6 0x22ac39a804b113222940af80a107d5061e04f83b9001a0eec2538888813f134c160855f111e027c55388ab0246154c3c987830ba2061c4478321114215ac44f455f89a60b041d78893074622441e4855e8aa70f1c2af418789a60b041908553013e2a9c37e846108e6021437b866b030e1a6c54884bf007632246774187810a0f840c38cee8abf154c00684d305820ebc4eb88928aa7134c1dc82c0813f134c160809f0f61134e21983e91156027c44942c1911a2b1c16043d78b763802156c2ad08a90b061eb82c1076a22241ce889106262b8419d88a5048203646b3822911310f5e2a98889058211846b3839d13fa2242160c2c10b06154c230888916b6227a160c2c1112606a4455864d11490b0644981a9154e22ac16087610cf60f5c5d185bb07b20f6e54b800c87b30bfc59289d703b20f1c2f7878509a636421ebc6911149064637d8190874f1c0412d8d0c858316a42da8ba284c3098400641db8e0618420d4c1a91152027c1ed88a483531c8404f883f112a07243a78e9f15ba157c2ca8707082e107c0f885ff0e86196c6dd409f813e22a4160800d0e4220fc0ed81a911120e9c1e783a511210e9e38387190ed5076e1eb8c468353225441f809f115206a41ec84188353027c454883f112a076c0d442c1813e366c454421d867a25d20aecac30581027e04f888d02ba00341d383bd0b15057641f889513ae2c941eb83cf11220ea4444815d0db2090c70d409f914a027c10e858f0c26118445284110d161a4417a85711131163e309833d1131162e4448ac3112112ae33e86ac857313dc27d81f308be0a8c15c427784ee00321edc83f112a0f6c44483bb07522234160889087b7065c1ed888d08de2b0c6cf800c87b7184c12d815f11310b5e2d886f682e30f6c48982d702e111be17f8d8508de22221b0c9591b0a22aa015cb770e9e1d445c28bc90e4612ac015836084af095c3dc412f824e3494097458781960cca2b8c4f912e9093e127800c8873006c00880190871159e01388a48a53228401389ac895f095c006445588aa12d2161c5d91dd906de47c8b7b11e614a40db859b0d1212bc47f82ff0586197448245298ace39420dbc8f31a66212c47a85710b0a192433188271042161c0db871315e6178c29441b7836e06cc0ed8c4d0b45161e20c841f07a61c4a294cd330c92201438586850e9a1b4422d85288a8b156419e85448ae323cc47a884b120213c447c8b7b0f5e2dec2c188f510961a1456e874d12161c7c38a85b90b0e15c447f458785fe1a142788417083e34cc72a8b77078e0f4c3c486ad0d4237722c2c1c909e21c3c2ca8eb48aeb0c641ef8ad889331d0424c87888ae32e9c48242dd898e012c16e454591fe14d6013888c87330e64006452f94d222ba279c3a700190ece1d9800c885337f449d438983be07c40e7436b8a5e22320fec4f30e9a3a4c3698245067107b60fe81ec846b251c09886ff0ebe1a2c3488be509f208d40af8946846b08d431c852085331d644a389530df60ffa109c3130e5a0f7c1c541e38df61bb439b873902ca14820aac155114106f64fe893a807f19a401f41bb935a078c48d404791de011c480415b8626122414c872f0a4e0e240dd842881471cb4051400d8426238400681bd11d501a606485e4801b0034468815b119e084c470806911aa1e8c1da88ac82b70dac475821302b505de18c83df0e5a0e2c0bb8258877f156410a81748427236c1df8213119e1c0c47383ff88920ffa1dfc213119e0dac34c8a5102bd0dae03483af11a9084e00688d106220ce412088db02be239a0e4c725187d01a6473806911b5020e27b85470a3901a620881c9010623841b5806911a60034468833d0892084c45685550a6a3b1c28d42138822072404188e108920dac19e888b001a234410981e1174e146c47180d90b9107260e488eb02b6236c1b5853d0dfe084c4ba8a070de202ba109c4490dfe0dac10985b317c62bb42c181c911d619ec3a8436b91b60dac2c181c911d606f44708449001a2344109806911a6235c42381c7115a17045f1862b0a6a2d0472f875086d7072447581bd11c2112400688d111ae211c5d388e3013a23b40e388ad1ae60714445434f867a1e2a109c56104260724475806911a6003446888d7108e071c33f88ad11da16ec30e815a84270724475800d11a2330c5f086b90cfa382463341c98392003446880690426234a10dc3d306a9084e3b387a31b610726470806911a6239c3b381c90426086c445801311b62b2c3ab86528437003465388d0842701a46d888d28393239c03488d30e76072437d876111b616b42df8dd517c5072646d81c90436239a0e4c06911a60ea4456800d11a2124424d85ad09f21a6c1a78767194e222a0adc1bd11c101a600688d100d223ac42386c080d3003446883c902b6390445681c9083207bc44588db00d2239a0e4c00d11a2056c72088ad07920c6438588e106a60034468831911ae211c747833904421434405879a82b707242d485b508c22f8c47086a511da239c21987370d161be40ad41c9842623b446d86a511c20cf435288e10392239a109c4110ae22384041836b082215c44708083004e15142198735001a23441e48385108e10640ec85eb0bda17442dc88e3189a047c0d98579032e0efc37e837f0ec20f9c1098b0e8ae3239c46d856d867a) (q (ReplayFast.packedGroup 6 0x9a444441038016230422481c9116e210c0ae8889020622bc0d6c42309b207f2081c00b11821bfc00b8411035a040c1b7860304ca1c9c0f98acd0e9d040e00588c10206389a0d6c2510962180c0b9c67b13d1057613a801680a3091c00280f4809b143c5898576803f10cc2394017916a002c4608051002e057402688c7115e2b84459817311961cec19c8317062a0c3c19f802d0016230445b8843021613e40f9801f12e22c140a5846f063e11b423e88cc82e70ce43698e5082bb231c02888af02ba2b84459802d002e002c46086ff002613cc4658339067e0c3c3698acf01b21d342c184250cf61bdc30381f282bb002c02688c08287057c45d402d810e00b200bc051115e002c460801711662b84026c2411176057c4634017916a014402688cd011e005c166832f028602a445d4143916a014445789d7078e048c00588c1028622c45a088c70482057c22f82a682871d0466e8631028e11bc31c843307890136047804d002e22bc00588c1116e210c3b1811711660b3419782ff13ae366c57983c7119622c430b86fb0e76021c58882a505520c2208bc15d01e71cb41e782ce805b00b445840ab821e040c08b80ab19dd026e27b83ee80a3002c4608703118e173445d400d860e0032005c09b001622cc028839f115d002e04d8051115e002c46589e90cf60d14463409b8016232c58a809b004e014406fc603115d026e00588cb116e026c03e80df116901f634282ff16ee395433e8417083e0d0c331848b036a1f8441a81f500fa103206fc00b11962c544598051072e22ba04dc00b11962c5402888af05be180a046c0650152037c2d540518016232c45b8843011a233416f88b501360144079888880a3026c00588cb011a233416f88b5116e210c07589fd1166192c458831114f604842b58241060e07643d0815701920144145409b8016232c046869f1199023600588cb011a22246f0808d111203ac4fe88b30e82009c45a83f1024610b43c187930ba2230c44b864b116102363b1800b119622dc421809b116a0234079c2150b1502363b1809b116a09d445883110016232c45b88430b2215ac542812104221774459830708fe01bc046409b8016232c45b880b10862ddc33e8e550afa231c24588350fce079c0a5814501360254458831113ea2d045f0814301e216d4354822112262d441e981730d861ab436b841f1bba1d24015409b8016232c4058843116e079c0a285051166120c39389fd06262a1401485b5084d023614f81ac8017002c04688b10136192c45a409b918e0234458800b004e0254444402d82460174466802d1185023600588b7108602341d188af0622231c37c84a50d4a0ce44058e9b119a09041218123047a27dc3cf867b0d221a2c4eb82ff14e62f841e9841f0aee0e246ee809b0b761a8424c408d80160e7445a400b801622bc61d8747080622cc04680971161023600588af18761a94466802711121d1c20186fd06420dcc231808d09b6012c09e8cff026a1c24419838d049608c2005c335118e002c09484a48017231c37c811911660c4c0a283350a0a22dc42183b30c6a22c414a833909020cec4058e9b119a090c06c81230f1a0a3c07989f7001608b408f8b2b19ca12e2005c28f10860d541e383dd0f06026c2e8800b0c6d0a561ef88b71086387c2ba82971d36202c14a87e918210f662dd83d88c731c5c32b4637989a230a31ac3130a0a09d424045b5844e1e6a07dc49b0a0603ea10dc24d011e0a2a0fec1fd1a663a4c2da86be825704ac10d462b9152009c4da46239132009c4c1401b8cbe149a00cc01b003106c618c81b118a9187e487891b004e223a2b3c5671361006600c80110c3b02ac4354613821e33ba2b3c56712a5095e37880cd193210ea006c25700190ace5f3800c85030acc1404231856608c2181c30300190ade15982b685c70acc17146079b1a0032251c2b3094517f61598d8881030204006437d86fa00320c9c19300190b36166800c85b70acc16d41a5834a00320e2c2b3038917862f0800c85ab0b5400644a5894a0032039c073001917ee68b800c8bef39ac00645e396fa0032038c07100190b16162800c858f0b1c0064079856601e22ecc2b30d390b26164800c8baf1a3c00645d58d1a00322e7c2b30d350ef61de800c860f0c1c006430d85660c32155c2b305550abe15982ae85970b2c00645c98d2a00322e0c69700190f0615983c087870acc1e145b78d2600321cfc39f0019095612a800c84930924006425f84be00321d8c3b100190e961d2800c876f0edc00643ab875600321e2c2b3078916d63448e9307e916862a785ec8b37371c3d4458f86322eb22c5c62303ce00322b8c3130ae11236188833903920cec12180db091a1dbc0fe4571867227f40ce8243048a24622b5c12103ff188c00640938702024c0ff85da8abf152c2af429f853e00322afc4f719da281c4c084368aa7019403a805d0152037c57385aa8a3f10dc28f44ef8e5231da0b9c4ef1d2e1f4c32140c782e6031c0ba43478dfe1bc4671834682f705ec47f447d886611f2052ce1f0ed2099c05244d38352224a1dcc3b90019028605088a51132224c0c3c3750559028626988911336061c446809f1a9a028444f44d3830e2234189809f107e2254050889f067603840788151190d0b0635c87a70d9a0bec2bb40a18352) (ReplayFast.packedGroup 6 0xfca085c41101f61d1c3b1879504a61c84383809512360f5457986bd0ed103ee4d8822707aa246c1e389b5038a24d43b186f906521cec04384f5019e042c29b80d301f604ec281422793ae071449a84f3136904ee00984c5010e1ad409d82ed07fa0e520e2c9b513620f3c4eb84a4800f001c001885b063e071400581e101c62cd420f8b25067e0d6416982470fca073a0e2c96f004e258c3a382270d0a366c3a6801b0e3e08440e24227844e051439383131835089e1d2892a82a71fcc4b340238e4a009c6a9800b00121d3433d86850046089c13b83a51269008e01381c90e4a0514004874f0ac6008c14d80e70aca0c7c242841708320bec0ee871b0d6234444b88c7880471c943a68e690e4a002419f84850e9a1a14604842306760c543cd802302a6047c18789f50cf6009c1e3827709ea246a14dc14510da3aec37f83c510e1089e392874d0d0a1d3c2b4848906262b844fe838f0796039c111824705361ef43f140db8b72006a004c7250012002c2c6874e8013002449d87251ca20e92004c46315c2036c1e5848906261c9c0a2887912de1d3c2b48565188a1b5c1c78227001100162318ae1032e1c9c43c896f01b6311400240db90f225bc0c04005800a1e6c06d89fc800b0f2c1e68313000a088c237838e88e327a4256867488df05fc3ec831f0afd118e393887912de0b3a084c685068626c410c800b040e0422226c5570aa504261c08108860b019413a8921120a0c445d689b1070211342ee8b41060a280a226c27512420c441c0853f0f65042608487b3131101a603485dc884f1bbc5a5441384ea2482206c4f90a7a169c28e42518c5a094453f4405937e02744924403826a20ba1ffc5af00150ae623986910d160ae2052c6e70de21cb405243ef8bce13a42c043eb8cf608f206bc0d700c10f4e19d83c581b2038c0da8082876318ac4ab438d8bce1682072c0e501c623fa0e6c5bd03990dbe1ef8e58847f023c11f427f89be09fc02e845e86c308ac2a785da862f3a1c4a94309876a0b6e01689f48573118429e86fb14010ab631189468553094c4a642a58a52253a14fc8a9112a20fc0f3429591e6250c42b81e712990a3e48d89b510da258c2c2428b897e173a0dbc8ef036e2422134c1451895099648786a51235045608a800a84771a14543423189ee15246f742098412002a112c05f018e379a0a1c109001505061d8800a8037050c2e3890b0622273c4c7801b136e2bd40af401b803622ac0a185c71bb6242a00dc9cf178e171c485801b02860c444c7814112b20e0429f83be8283263c0a089d5028622143608013128202bc11289b6845f11341ab42258b8e242c4bd88850fae079c0fac3a5001502be37f8449015e03f427d8cc88283273c00d81410d161a446f181f5069e263a0fac6f9002607d42cb898e83eb006c0fa8559131d07d600d81f5028216dc4db86910286171c4858311044a11e4229822f012e250419d80ef033908be03285c712b208bc1c083bf076a0472112c241044908be4ac8a43042a0e042f580c700be019427342258286171c5a0890a811b154402e808c82831be40a185c712160c440a0833883eb006c0a185c7121638ec23087a3136d006e4e781430b8e242c188801b136e0ce412084a1131d06761d4800a81eb0c440fa83388037171c485814300362754188897b110a03d400583bd033a256419c880b03eb330c5f081be833b006c1da89d481eb050c2e387a31215006e2e3890b02860c4419d8339005207240a5897b033a256433e81f50b321654005867307361f0c4a08b150036164407a41f58ea22a143428399128106760a181c90d722f84661867d1c1231fa0a1c98f124e050c11288aa8287171c485814312b206744ea81f512f607bc627831f083e072416981a10cfa014a0cec9cf033a22ac0fa89270b8e242c4bd8885045e002c0718dfd1282192c23a8958845f249c4c7819d03ea061c1b083bc844b08944e74211819e012c009808707d62c0415c420f81c637f459a8a1506b20b4c26441f5931e067449389cf03ea083c0c38958841f002c45589cf004e26dc0af8c61095d07d60ce88ab139e07d44ac8027136e155456a821d0de208bc0f941f5939e061c49341b58aaa002a0cec927139e08944c7417d845605d40b7805f0c4d050e4938375139e0ab44c7402d81c6002a00bc20f0017231c00588c1002e104401688cb028611c40be88b3187622bc18983390676090406c8229117505f601688cb073a005a0aec23b05b5050e45d802d11961a2c0058131118103fe1f4847281bf2b84542819d1af20914121867502fa1eaa016c017005a233456e80ff115e037c342839881ff002c46084471175037e459800b11822b841208142805b002c46086ff02ba00b438f87410e7e1cf43a688b31cf603fa016c0df002e10b4016800b11820a3c3d081b507ee101431c8783013216ec53985b309c217ac19e8531019d06d60ae80df002e1d1c00588c111620c440da8399116627a433d8276836b0ce41208335002e10b4009800b11821bfc1e183f1047a104c320844f0bb1057600b8411115e310458a860281bf037c45d401b805227a43938005017e091c00d87e70d7d037e06f800b11821bfc1ff867b002e27a41cc88b282070c9473640df91762c5400b8411020622c406f800b118222dc421848d1682))))) (q (q (q (ReplayFast.packedGroup 6 0x1360ee8685009a2c4c3a6875105b20a741fa400992de21e40c080058182002c013800901f621e44b789cd000a108c1d2893b0e4e0c4c61489fd15c22a144f480e70f3612b4111838f0ad2168c0bf87db10450016060800b0216002407d89cd03920304002800a825b006c00581ef082a0ef4328800a8013006c060800b10f225bc00486e3021500260968009139904b601380950296007c15d8988801303040058009000a042e1d2893a818325bc43c80c081f7009c04a814b0e6a007a060cca703c2038c20f831f09aa2cd419d82fb062609aa05ec5c90baa006200fc0bd003e16dc1de800b09e610a200fc3bd09e6007a05ec3db04ee229200fc00b017a007c00d8dfd1256214c26a40bd81c60cec189892b10a611d205ac095004e00ac04f40738866006a022c313028a072c4fe402b812a00ac07d814501ea02f43b180730182042c0218045090a121c6158911066e306c5928be1012e1c143994045812a010c4058e9b1a9a002c09680b51df1010e021804516a2213a096c145062631ac0a8410b81f603d40d98094818301cc04a80fb01ea35340d28d4d1d36202c5a08911109e06540604073812a03ec07a80731a9a002c1de8095004e02f438b80a1025a042c0cac1df164904b60a28ebb0279042e01380bd0e2e0284085843118a204f2085c80b1d36009c05e871701420d346a680c104861e7c3e6810a81830ce418a89710f3e1ed4060841f082e07c41c482d9057902d666180b481eb025401580fb00e60b7c00d80f512ee220401388a9028a353400583a5127e0c4c57082c10f4e202c28687cf13ee08840958925021704b4626813c81eb25dc440802711523a6c40580f502a2249449f8379027a3aa45564073812a03ec6a6800b005610442e88073021622044bb893f05be183400d8ab1074a275c40583c701ea1e0c38b8924816b2d040df80b50639042e04a802701f602f40858717014200ac039819513ae0f1c1bc804b08aa0ad449d4195812a06cc07d410b812a03ec05e8763005601cc6a6800b032a0ef44eb8b251d360bfc40586b9038218042ff8c6d038a213c26487a50f560b8441488030d8e042c3438440838b05141888c6b01e9065604a8315032a0ce20d9cd4d034b0ef400540738ba202540a2831315c21a94405850d003601cc0d28c6b058206cc0a889f7044204ac33b41b398da24442ff8dea834b0514286880b0f4e27f4013834d0e2e02840d2813d0a4a3a6416087cf13ee33ec3f941a595c206566a6800b04860ef2039c0950d4a006c0a289fd01b214344058ae1062635340058027082222a444089770c1a0b040a889f7043e08844e6812b124a1c5c40f8379027a21bc5dc852500e60164203855b0c1e05d2095c3c906a503ee07d802b187a2422085c7df081e142207dc0fb11e20254013888d012e0b9447740fb920a03ec0e2802b094a242207dc02b0752242205ec6a5003500ae04a859118da00aa05acd9d018102564d880bd0036258c05a86f90e0226d447f898301f619f40958095126a0c4c3938ae1150a042c4f4409581f6002c04a83a4825702d44d886f901f6002c04a84110c1a0e94129410b848219ec34186450cea11142b0856911ee0a4c1c740fb812a26c405a86f9136a1c0447f80bd0036258c43681c71236195407d820f113d02564c18095136202d437c89b510da24d4360891b08220aa405e801b094618bc44f4095936202d437c80bd0036048c251889f041a26c405a870111fe1be405e801b0946227c04a891b0622004c0ca8145136a048c4b1886d082226b4147822b0ab217f4069845d0d4204ac34281c7083e13c465c86c681a70c440a28ec7178102d605a88ff01a6042c1cf41738742002a085c0bd003626c44c180b511fe034c1d184a307c6227a069c0b502f623fc4d880d3136a096c3ac823c81a724d405a89b111fe1c9c3a68b150cf60d1205ac9b11306042c00980bd0036048c2cb817301a623dc05a84df108a140416b81a481a726c406984af05a9034e4c189b10026165c05e801b0246015426f88450176131448d896310da034c17180f50865034e4c189b10026165c05e801b0246015426f8845098a246c0ca886d136a128c14786c1113e08ac2ac893500ca0cc411b80d3019a05b20b9c9b1130602f400d807b04e211142e484b70946227c032847b042e0a3c2ac40b5817a006c09189b102e60a9c02a89830026165c0ca810b082212440d985b10dee074428085730546211411e8641059a119c23484650bb2086c18680b5075200740e2c4a7001506ce05e801b024626c40b982a700aa260c0098597032a24d40d282a3108a08f4320846904360bdc267891b1ad2279415782c6834b10441548935021626c400980bd0036048c4b1886d0176140437b832d034a246a0b9c0bd003601544c189b10026165c085812312c621b42088091011e012c422891b017605cc47b85010dee0cc449a82a9034b1b044da843301ea12920b9c01304e2111425b8d390c81042e05e801b0e8226c408c89b50e7a1cfc47b89350db6260c0b9827081f7048c1bc804b06a209f4045805f0bc6069442240bd936203ec6cd886d12c603ec05e810b08221d1c3b1879504a604ee1d284d50015042e07d87470ec610443ca817a817b042c0d440a787aa2bcc20c89f51682251448980a7017a00a40d982d10442) (ReplayFast.packedGroup 6 0x2b404d8117120a013c06c812c809f3a1c23084110006134c30d80c1016e0cf404786fb0b96147428d86e702ca137c655804f048205445a08920825b104400184d313ea0cfc49082410c51026e056809b0352000c482409b825a067404d89bb013a0a841948920854302744908c43078e18c204dc0ad120a3a1c2ab8411013504b6056811790f225bc48281171275026e04d807500ba0e4a06ec90d109e244408b40ad931227340568e8701ba248404e89bb0a92113415040dd86e20c8425a83c71d0e02240d480ad03de106c1dc40ad9d0e1c0c19e84610576037405680850ef902b6743833d0576118409689bb124202b40d483a3144e24ea056c33d06fe043c03280c10159092e1258bd685b306a4013809485af07840da42d381b60684114420d841e083404c42d180322f92167c70100261df2163c19503ba089a08dc1230dd606fc0d98439004104162a482a08137026c082811a858316c43084287895e057c47c413984de155c03285fb050e04e46a4858906c5060e27b85470342036c0c185a4830b17440c242bf828615ea15ec67b0d0a12bc31e42b98b4e299215ac3ff14c90aa60a181b50a350a8627b809b02361acc0e982378b9608da14ec541020b074c11b405b80b604140ba429b838a089a0cbc1c50c6102e627180b88103026404087908253065c0944293832e0f020d7c197078504760cb811c80f3065c03c418f832e063a005c1af00150a3e1db800a83f307e400541fb83f6002a038c07100150416082800a8227044c005420b8416002a102c2050015081e103800a84fb170c00542718736002a135c3bb0015098e1da800a84af0eb400540f981f2002a080c1010015041e083800a8317062c00541898312002a129c7630a45091e3b18a82846f1d8c2fc422d8ec61ad200dc789003508a63bf801a844f1e0c00d42218f02006a10fc5e900350876216801a80ab015400d421b8be6006a107c3fb003508361fc801a83ef101c00d41f18812006a0f6c5f1003501be037801a83bf0fc400d41dd87ee006a0e8c7750035072e3b8801a838b100400d41c18f1a006a091c123003506fe39f801a83671cf400d41a18e2a006a0cac717003506363a0801a83071524508412f8e2204ba0adc48702b5060660481f682ff10d42da402f800600ba0bec4350c29058e01682dc80ff0e0403f415782320ae20a8c37902f9053e3908768829b0dfc3cc413b8df208b2096c7030add04ae118831a80a31c0c028410b8e8a27ea081c701020503ee36f825681e7004c5f940dd8dba14e2018c2750061030e3818624810b1bb404240c18df6058a05ec70107c102be352809480a702544a640518c9e12fa026c149196a2fda020c347015d008e39383c906220514011835501862b02016c13d019e149422f402382562c54605401f86721d4412083ea80130c4c00182c106760ce43e387e700520142003c1ed001500160138095029602f43034003803e000c0a2831f000e009c04a80050dfe2cd44eb84170832002c00482fb03ba22044bb8619105a0e9449f831313fa03cc16783d3029a1b443988647137d007e00f81e10016008c016819d0082006c1e7804c8083000c01380950aaa00140a584330a5603743268041003101360028027012a0afc026801b0422098a026c003004e02542aa8005086614ac06e864d17be010633d83d8805b008c26c8003004e025400f81e1001607740038005110225dc0c0893f00822b540164041843e001c4bb888108460c7c0028027012a27dc358846d17c2006c1508924805b15540f9821d1319008e00f81e10016001c00280090ca200140038009095e000c0138095003e0784011401f964a00140048003000e009c04a84af003e37f4011c9fd001603642aa8022803f001c0028b25001225dc020893f003e04ec00d401f800a2c940048007127e007c20f82fb00820c7c3b183a505b6132200fc0050012001c1e68359127e038c0fa4009804e02540a582bf003d000e18f81ef1a62313c02082fb001211d40ab83590006130a004cc4f078e07bc6c28007000a009c04a841101b2038c005812d077a183425780090b06008e114898c801318142e8898d030629fa003c007001207bc62781c91a620104169831f0cfa38243a18053034100260168027012a0024003804d01c6002c011867d018203ec4978471150903ee27c83d7074a366c00d40c1805a001c0028027009a19f401180e310c6052c060874d0ea21b4c33a8339093e090400c80fb017a19a417f8773098a245207dc14f0129030600586830d0a19d41d28a0a809b009c04a800506760cfc36982410e9a19ec02680c10a2e1912060c027012a00140a2833f04820cec369874d0cf6013407d802d0a8e26144fe892f0daa0c3c00486ff084a148406084510dca18b45048437031a25945a28b1881f71bc42888968809b0cec369874d0cf60cfc1208027012a002400286ff009a2aac31e404d804e025400480050dfe00b44fe892f1b6e0cec369874d0cf60cfc120830f10c6001c02689810a320304372862d141217d421b800b1abe1354073c5bb003503060138a5b01290136378851312d100b601380950012001419e897510ce1bc406c8acb067619ec6a840098b0615540168b70800b00146c280c10016002449d896f10f2001417f8b25063e275c02683a91399)) (q (ReplayFast.packedGroup 6 0x9043dc8988822719ac334827a81f704d44d8406d810a241403688a501f62484325893b1bfa098a07dc06d114a0214184890480db0214036890504ea0e7459f875f0eba044c4d8827507020214482833b01b2262403285570ea901b60428905073a24ec189826300da02ae65788a480db03ec37d839d127602ac39b87610b06098c1d980ff0cb209d44908085120a0c4c0a2896f10f227f475080ed03622b8426682430f3e27dc0e783dd02e201b40cc89dc826b11344c440fb81f626c2055c085120a03ec4d886fb073a24ec18980ab175216fc3b0833b01b2078c4c4411384c6044c04289050b1e104a07dc085120a03ec1314113873a24ea055c73904c60214482839d12760c4c08987610b5a02aa089c085120a0e7449d83130df602ae4d880ef015503ee1ce80ef037902ae042833b12090216042895301560ebc4e640ad80aa2ea2055c08512a60e5c49d8b15075502261058098810b02ac056841101120a4c43c896f015a02244e68113082202142b38323062e065a044c089074624ea044c0ab0112025c4904089882202142b38373062e065419086fd015633fc4eb83c706ce2c842014085815a021445281e1164a02aa042c085021e1c0c1bf835b0a3a155c4c44085810a11844e6858316f602aa042c0ad03d202244528005027e273402785ad0b7e2ea40428921015a04fc4e681e9074637ac49d4085954e1c0c04281950dee19c43ad81a2811302b40558411021e0dfc044874701f6248419084bd113a0a4c09a8d65032a07141b340fb815625bc43c8584811327342d685bf1752013c553837f021e1c0c4c4808900ca155c091844d002a28f46a3804c815b09ac4e6817312762c54055c28f01f602b44b788790156044e0e3892081572944381832106e21abc055826f049617841628e431b7d03ee056839f12761c9c04a8a05051d02b61dc89cc80db1d4c0bc87310715006e06d8226800b0014191806d0b06062c00d81ab1399006e0c580fb00da044c208802700a600140a58325064e18742c183230dde1ba4379874708c216fc2d680ad002206a402a867905560bac00d85d10c0906a637786e90eae19a40d1cee90441062e0a58005064a0c9c30e8411004e014c37086f30a2903ee208802700a600140a58325064e187437086f304be2bfc002806d064210440138053064603ec230827d1276390449040fb80da00142c18321064603ec0d584d7127d044e208802700a607bc16b40fb80da10440138053189e2cd40da406d800a1044013805302960c94193861d015625742258e1313110016001806d187a0012036c0fb000623c40028411004e014c37a86ef0dd21b8404b82ff1b0a23bc20b8a1508c20cb419583c7079e01b40398113044211cc7098669051503ee00280030822009c029812d03160bfc50a811304fa03ea0c5c4f3000b000c4848005025a23c40c58dd711dd062e42586c0825b0cc4197883a800b000c0d1812d065223bc1ea81a9120a10440018329036e23bc484884b11ea009c02986f50dde1bcc00285a701ce16040e3818a8353000c48481a3065210440db802700a61bcc09f8113120a00141ff8e128347000c4848411004e014c47887270e9e160c0d18b57022603ea0d1c411004e014c37a86e10006242447887270e9e160c4c0854511f104b60018411004e014c59a8c4f022606d407dce13120903e64a78003120102de0098123047a176402a81b300420b4c22f404983ba0874215403f88b232f40b64001939a004c4c680b7007e22a40008267011e012c492804912120fb44df854d01ee068c08f8b5081ef1b7c27f85970875012601f80010096249404788a9131a27340098701088e096c1d380f3047a0ec4437837b072e0c9c49f83ab0696176407d866d0cd21bdc13d8123009226fc1ef850a807f26344e6803f1472023c0d4403f931a273402089b5013626fc0328217124a1c2c05b855912120c4401f89570d4a048c19d80d901de0824069816d070e0a9a04dc22f011900fe0328217124a15641c08215077e0f9c063811f007e099c5a8403f9702340c126886e80032734009898d03d626fc05b88a9007e24240018957030e026c4928001136a28dc580833d03e614fc6f74001824e1c2400984ed01d612a452f80f908b2116c03b880502461fbc285844107ca2d4400080f681f3049c5bf403f80261c04223825b074e190411e83b106f60a24146830708d200fc2ec40b7931a2734009812d03d626fc05b88a901f21c0412d864114fe0ec40c3837b124a0a3404e8469024601da07cc7091212000c4ab8187124a22fc04e812702460a9c22e845900aa2dfc2968495136a13ac37f815f0892148408082a2816f004c0f589bf0082019410b8a39136a2494484802b016e02744ab8123070217742f28ea51702174c15180f91a6d04b64c689cd04ce0324047804b124a04b40208065035224240158957070217745a8811f1d8e05aa0d4c701093a03cc437412d931a2734454812d12ae0ec4001815f04b62422096c8a9131a273409681a904ae24220d4c8a9035226d404d8a128353012c492808f04ce004c0af8b0104b621bc484810104620fb44df412d809624944e689771102045c4da815f04b6242404d8cae822f0da401240b7802603240f589bf013a048c037845c81370c4c188893f0c962492027c9cd1312) (ReplayFast.packedGroup 6 0x48c00986ff16020df42fb82d505a206fc27c8c95020610da041c009051e045437f80ab036a111c041845f02a3002409180130dfe096c11e86410042113c02a85d8815700240a580130dfe2c0412d823d0c8219ec0b9844f02a2243c63780ab003218420a8c9e91252214c3bb4147803604f400487210dfe096c732823c827b06dc14380088273002400986ff06460634308401b827a04e40a3821d00360eac004844700261bfc12d81498c82113c05b401b8012087409180130dfe23bc1348b01057a27a4478818d03be04b400d82270dee24042e884eb1765051e0a382190755051e00486ff11f2112410c837c8273359409c8d9b075504e600486ff028e160c09c41478012004c15e8816827b050458a825704e223c209cc8f90ada002209ac009069e04c422382b282230454297410d920201a603488f88213139c2f740fb853a14ea076cab908b2142a034ca4f06ae1544046803900d1037e13d811303d60bc411640a580ea0f7c12c8ad3014a0612059c88112ee00bc4544061834206fc0f68226802b048c00a805500c101a6032806902e902260fd808880d3351c2e98068815b0c9421b40ab815638840f78c4f13d2107c1e382f905fa0974427891d0e9a132436882c281570cd44f4836a814f223c00188ee812f047c27a4095840a07e404c401b8342006a042c1bf0b4e13e415c8d5f031e160203fc381044901b609181b3012d013e48083a3126d0126431895b03cd00f615882ca803306fc0d980188017027c4544009807a002c02789cd010a24140048d55114a0424042804f139a2414004800b1aaa22941838399127604d4570403d809e2734004800b0b32254c0f483410c121b1420f400b807a002c3258009010a241401e800b04ea10a4452400b809201b40054049931200f4042890512a6000c452837900160c5c032807e807b02144828009124201244c4800b124200f404283050011012665388a4807b0214482896f10f2029c4a9400b8012013c042800b007a254c1ba821d012a012418385d3035e087c0c682c6812b077410e837504ea065410187a104e629ac1b28427065a0b1c06d8146807b002c04a804f139a02144828003114a0de40258b151276071401e40959312002c0428905000622941bc8065009e273400487d7136201fe6ac855900fe04e4181882f021a054203fc24904aa20ba005c921010a24141888009024602ac4908989012a002c4a9821d009e02140048381148201942ac83e7035e031c0c681df00fe089c10f8148812b0214482800b12a60c1c4fa8953043a0024042890501b2038c07788a513620e04520853d085606e4106400b809e2734004896f10f2071a004c04f139a002c6cd80088017002c004804f139a0214482896f10f2025413a88a50ae209c449d4095810a241402789530016000c452800901f60ada005c00b001201b60278d9b1399002e005806d114901c64f486890d02037a036c085120a000c4a98009009e2734342827113d224ea005c921009e2734004896f10f2002c03689530b0a0024490800b00da254c0a1853d036a2f4455582a90412021448289890246275c06983c700c201dc05681cb08ca0072036c00900da013c08489cc80db081c0a1821d0a7a06d415485eb070206e40628dde801726c4042890512420c4402789cd001225bc43c8120801307d449d806d010a002c0158505120a21e4004400b809e002c036841108ee0214482806d0006229404a8143036a14f426581f51276082400580b300e206541bc8ba5087902ce04289050006229410481d1003a01c40f881f7013202cc0b6835d02e901c602789cd10f21b04490400b810a24140a2806d000622941048095036a14f40a182a90bda17ac5e885d1096607d449d800b00e2248417780e71752065404bc055044101c603681f512760f2404b400b810a24140368003114a082404a81b5028614f40fa893b0bda17442f58145078e025c49082ef03aa082407381f7013201c4059880d0015025e02789cd010a2414036800303ea24ec393831310f2133c20c81110af10256042890500da013c4e6809503ea24ec1898727012e24840428905000622940a28879027a13b436b833b01e203840bf8338815b26242ac81230bda17ac11080e709ba02b204bc095010a241402789cd12de21e4011406d8282254a011cb41004603c44fe404f82ca01b44a980ed010a2414027802b000622940a18b2503b2067449d8097124226241bc87b282cb03b40368953094e013e042890500da254c00188a5009e24ec18981651242262457a862882cb013c49d806d12a6025c076404f8e8e01b44a9804f010a241400188a502e206740368953010a03b43a3804f00e62a9c4828003114a26242ac806502f2062c4d884730502173c0b284b708f5062e04287a3120905e609180550d4e0882076c085120a01b44a98003114a25bc43c81a502f207a4279893b06263904490813d15c23a8420f833b06020bec07687a713b627743cd817f0d5a088c39785270cce066c3044179834a1d1c0368953009e2a9c04289050006229403981791362118429e80c108e613cc2eb85c1175213e407385810bda08040c74179810a069448280ef09e606f20b8c92101f70ca40cb406d810a24144b7887900da07041f48263005e229413a8921013a26ec6a680fa826b))) (q (q (ReplayFast.packedGroup 6 0x48c001813500260e040cc820b060e06cc148828909f206fc02f80c9011e1bdc10680990bba125c06a80d10436075a00fc003008200b200cc0030156001647a80188007001401b8005026a000c44a8051010623d2001c00300ae22a400f80050422063458a88908007006400f80050006015c01789570422063458a892880af00bc00f80050026012c108820b002a06fc0d0401f800a00dc00f8895000a04d402b80838006006c4a14057800a007c02888f4803f007c00280378232084200fc019003e226400c801f0006251c017c1110009007e098867b003e2b74454401f800a04c433d8003030e2b744ab4005803e00144bb8037000a007c4bb802f0076256a017c0051222007c4bb809d12ce04144ad4005800a00bc01bc037010622640098199111e0c4403d81f9067621ac06c8056810700dc0918083111900de01b8123014e000c48a8309128d029e009819902be07e412081f306720c3c0fb4037824600dc041c119026a004c0cc8151039606f40ca81a509f232540564037824623e40af815102be04c409e881d09f22c0c0fb8037046604b42c3402f803e0002002c207005e00ec48a8207005e020c01d8005013e00ec1d7845f130a251c1ea850a810700ec00280a7013d00ee2308135026207a419e807b032a2802002c09f08c2046409a80130c2200ec0418005034a06543b080ff0531029e48a88f9130a000c712894707be0e74497408389f2151c1f7402f840e020c017891504822d04525402f820a00bc048c155111d00be03d815100260244477884f0356015c0178100812302740958ec71201020e10381bd026a004c0b28195034a057c0cc89150b5a13e408c8135002602740bb8985058224ba00fc01f1222020c10c809111e9020e041801e812307644ad408382be256a00fc74700320cd400f8219014e223c4878241067e067c0718270803f007c1038019066a0454041838302be048c00981350332374c0c5808f02e207cc21b818908be02440c1811b01a21bda0c4c1230026085c0104083822a007c103821d02be020a08ac01f0032081c19a81890706057c09180130332374c0d9808f037e13e408a85a701ce369c24b4189828208740918013033206cc0df84f9022a169c07385b1044e160410780d5031d007e00c8335003e213c44780a71aaa243c0a08161839206b200fc0190432006419a822107060c4410381350086007c29f8188803f0c442468d330392224c0b08595003d062600c8223112635540c4422397c2330c35c81c91c1212aa0c4c15f002606646e981b3011e0622110c01906222bd4110418983e604d40df83ff056a125c2ae818903da1602110c0190026057c02182211682123412281c903fa066405d886b042e09fa110c135062205042cc801e8287004c09a8143081a06ca10cc2411681085e00981350396062c33481710bb106ce09a818b03660692103c0011b36081c00041fb8e8a07ea103c443040d02b608184368033006402880ac82c7021c0b141a1834a0b440bc81a080a3088409a813102be085c0798a5103e60864028866d0bb10886043813502c70dc40b14009857a002207bc0f70011026e04d800884330b3c00440b7816e00220abc157001100b60168008803f007c004421784a20022108c2110011010602080088207040c004420b895e00220c3c18700110036006800884131294004419383260022103c277001108162fb800884070df4004416382c60022079c0f30011080620e800883f7141c00441f9946e00220fbc2e9001104c6098800883df08d400440338066002208cc119001107ae262800883d30d3c00441e3898200220f0c49d0011015e02b800883bf085c004414d829a00220eec5970011076e337800883b3111c00441d5898e002203dc07b0011074622e8008819f033c0044013802600220e7c279001105a60b48008827704ec00441cb847a00220e2c2a70011057e0af800882b3056400441bd88f200220dccd3b001102f605e8008836b09b400441b385aa00220d8ccdf001106be702800883573bd400441a995d200220d2ce7b001104ae095800883470a8c004400f801e00220d0c9690011066e5b5800883332c0400441978baa00220cac68b0011062e3208008830b093400441798b9200220bac691001105c6227800882df18ec00441658c7a00220a8c25b0011051e3808008827f1be4004413d8892002209ac6ff001102b600c8909027a0b9400480ad0d0a1d3438f8210815b04d4479888d027e02b447c413d8032044600486ff003502b600486ff089204c40af82b3049e13e41ff81110a41006e0048087030e0dd40b14019803604f40a380190157002408780130dfe2c041bf825b093a1904056834a8033134c44980ab0012004c37f8b0104b600643208327015902ae26980aa828f04f400d81490012096c0af81468293002408780130dfe2c0412d849d0b3a0dda0a3c00900261bfc580825b06f6374c047861310d60c9c1a5413d803604f44464135826a23e209ec009008223e209cc00900ba152c1c08143040e024c0b785db0ba604dc06482f28037006c00040198012004c37f825b02a219040af845f089e00640ed411580121bfc0df80e70b4e13e41af40838012004c37f81488037006c09e814701060454004844702a2117c09c8292822b052c055c00904c2) (ReplayFast.packedGroup 6 0x56c4a7843f0d921f7a00ec019000600ac48788f30622215c4a1805312ae04842c887d7150a07d4494401980320ebc00e402f8316059421f867b0b222e0c543401d80320094001867b072e00044f483431269006600c801d11de000c017891a803b001400c801d0622000c01b82631a9a260a01bc00304c600dc6b3833a806f098c1c08036803b001400e8018806f00d42ee813f0246000c00981dd0136019401b816b023a032c06681f6806f070408c813f009a083c0e98226803b000c47f884b11ea048c01a82630b26045c44685dd11f20e0400188ff023204fc208801303ba026c08680650fbe2e6421f80d9037206f40b5881d030a013409984968033000c00280350032246c4278925003a23ba014c09b1229007601b801c803300a400c40378b2231b40f34035824601bc0414029805205041cc87a311e22d5c484402980021a141a1401d8fae02240ff40198006258c43689b511fe0c440e4833b067200a400c814107322d5c49a401983fa3a8405f82711af224d2002c019000a000c029802504ca0274352894f0082251a002c0030032001401588f3121e02744a7805d0006014c0098d4d014606744944019800a0ebc002801d003200bc2088069008d00760028019006a001400e80470612024200ec005003a010400c802f11f100760028019003a00d6477802f9a9a098a00ec13f02d2073c009819b086e072c120801d1682011a00ec01300ba13fc05181f70662067c4784019800623fc0dd80190082260a00cc00312360c4409f8036800b000c0028019015e255a00cc0190006007402940198006014c07a8238800b001400c80030376101400ec591102e19ec0124019800a006400e88a901362632012c14702a2072a00ec003136a24944bb88810a4a009412b40198d3e000c0028335048e05ea002c00300be001404d8056800b000c0028019136a22a44928ddb1211006600187210476258c436803b11fd001600e8003005e017c00c801d07320014001820b060e0e040c98043051200d4249803c800b01742a88075000a1b7c07d4019803a000c00c802f8cf605e40cb802f102e164447b40198032001200ec003003a017e0dd869f0809007624d801d00af000c4c6869f1305010e0068003060e0e040c981db08a5010600980de8077079c0b0889e806f2bd40e5401f91fe2424477806b11e10076009827b02b20bc4009822d04f500660a08d6501662e42002c20b0395000e00f800301560064002803b00ae117c0918119026a004c0cc81c50042023c02a81f303ee00740d281cf02ea0104595401d8032048c00280130332015c01d845f038a023c0f981f7061e00dc00e8003029614142d88497017604a447c833b0086067c121824512b62c1202bc0190246001408c8003026a004c2a584f70352015c08786210206147a02bc003000a015c009803b0a9613dc0d481350232184401b801d008204a202bc13504fa0afa020c32f0662205201dc0410005006601b8005003200ec02b845f0006118429e81af018204d4009805f00a2072c0b4860b0371017e001853d026a126c15c849703c6023c0c2805e80af000c0028461003a046409a80130c22030c15f855f065e04a200cc00301560062028c175032a0bd200cc01d000a0064023803700060104028819d03de022c06e4051894e07ba00cc0050032000c01b801d023204d405582530276014417a81950ec204a413e4051826a16b409482be806f00140018057038200dc29e821500a2055a01bc057006e00140e08123003a04640018135002605240208199073a098c22f813b00ee01e401084e505e20c2c02a820d01322cac10d8226806f001402b81c10246046400181350026152c30883af006e01fc0ba8195165616b40f68061140e0afc430820f031d01fe091801d000a046409a80130ec237fc2df8b2b00aa01b40ae867880af0014001805708c214f401d83e9042a055c2f5838d032201fc6ef4057806e00140018041014e05d40ca80930006052408c81350026152c02e861100ae2cac19985cb030a0212053c003008204d400981cb02d206e4305805701272454045c09d1309015e00180fd0a96017402b408589be023c02fc22d05ce059a02bc63f012608da01bc39d0009006600180130a96017427b80570352006200ec2090009006600180130a9601742a180fa800b007c1038005006e006400e800300822cfc48a812300062d0402f82410456085c041c0c903a1017e00981990006010429e8123026a2d0419d824101b2085c0c4818b03a2137c22f8437026e0a1201bc01d040e00da002c01d040e00140008019006e1a140414037831a048c09a8013033200dc10b8055030a07cc37b85b10662069424785d902dd00de0098021000604d4020819909be00dc22f400580020074103812300be00140018041010a2d5c497408580060104009813908be008410b82411682245202fc135002600241a08270800b000c0a48004805f05e40cb8c52803b0004103802f0039015e09a84f9021607ec0d48496803b000c29e8123026a004c020820b00ae08140d9814309f206fc07385a7010a160404581c309ce0072017c019040e00bc02f813500260024041c04313d224a4486892b0445017e0918057826a004c0cc820b04060b340d9810b086d014607385a70bd900de7268610805f)) (q (ReplayFast.packedGroup 6 0x3002003c001000e002e016806503bd001e0018005055a000c0028053003e0ec400680010022000c003814500a6021c009804b019e002c22c82a51d322dfc21781e7023e082c00b836d03e2020200bc6e103ba35a2008c0050006014c00f83b1000200ac449804b02b2206a003c087002601bc06b40058002001c002400d80060b64006801100a632444ab4011801a001c4c680031922260a006c00305b200344ab89470002000c16c88f300a6134c075870713fa24a4194804b03d6033c0ac86a108b203e40a7800f96fe0f1c04b400d800e005a002c0870009001e0c38000800b012c067801b00620dd422f86e10b8a07540d180b0800300140008007075e046409f80130412054401281bd02ea0654006812300e600d41d182af001e006421b80f3002216a4073822713de20c40844019823204fc64a8200801f05440098325047d00360008003000a001c1d780530d4a1e1c1328025032a1e3c02881190026028c3738176800f00140008007001a01cc00c8123023204fc0098035003a003c20589ef1062087c1148055165616a40e685ef0bda140427381dd08d6125c0c281bc803b06740018053003a00bc47c401d80e60674104800300a600640918119027e0074477890f01de0bfc20b833b078e0c3c113806d01ce134200ec00b00e606741c2800300a61e8c104800300a6048c08c88f3009e0bfc2768417083e0f1c1e881e5044e17440d34019823204fc0ba8796801b0014000800704c60ecc0398123023204fc0018013006a04ec3d0839d001e083c10685d3003200340d88195165616a40738421036a125c2808da703ed00660ee807900c602e2007c0730246046409f822700da039c595400b81520082003c00304d200140008209000e014c35288f30006014c352800b128d00360c2800e8017000c132831100a61a9442b813f0e8e004c0ee8009033a24a41ef8a13001602344a784ed04260cec05f80f107220a5c277817c8013000c5d68052800f00140008263027e001c10a839d0702002448a8263005224bc18c8bad11f10026001801303ba156403280c5018e0472003c0050002098c001809f01ca001c004800304c603944fa88f8800f000c131809f01ca09a4003800991de27f41ce890c800f000c13180e513ea0e74478836f00390006000800d0246001c0a380050006004c0a88025006a062c25d800906fe05340f0808f086e03cc01c80228013000c0028007001a00640298025028e004c0a8818b097610fc004859f0fbe0a9401382d102260ab2013c003024606fc27e810300420ab2004c0030032014c0a38013001227a40b98603004e224200cc025028e004c0a8818b097608741bd83ab016e35dc00c85d8801b0004006800680470d842cd81da801b110c0124007801a008c0038001000a00cc00187d7123500ce3d180350006014c3d0898313ea03646b38381018900360008003004602bc003800d00a61e8c487400d8046001c0068029005f1e8c48a40298006260a006c023000e366c0068c910006359c4fa891a804723e4484884b11ea23bc0038023038e23ca011c00311fe167c5bd88ff001a22340728348803308340364007800e006447c8023131a000c02480528047000400188f900a607d44a3891510c624bc4ad8022803f14d44794019800e000c138814111f2000459f898310c6256c0904017931a366c0a04007800609a40028017024600d4003801900a6007c0148b3f00661564032809b000200dc0178294806f2cfc0018053006e213c663891d09da0cec07880e10dae05fc0cf40378006014c01b803b01a60cec0e280d9007d00ee4388967004624da01bc8571252253c276833b01e20384319817f15c100ce59f80030c3e0ec400180531426224c44a883f00462242014c01f006a00a42ac8065013607d4000800300a609a414a8033109e24440f34033800e0c44017c14b067603640b6807d023e054a014c01f0006014c30f831103ea284c14f40218246004c06d807501ee019a00fc8f3036e23bc42589090d8207d44784019800a0084000827102821a1400c8b3f003e284c44a883f0241007e001896310da01c449a401993d223c200bc003002e0064057890f1286215c4ab801f12520f7c14a8044803f000c0578957052a07d200cc00300a60b7c47940178006001400b802104e2006459f801f1236284c4474019803223ba010c0170702156403280c700b616ac0c286aa803f007c0008d9b03fd007e0018013126a227c1ef8e25135a017403a8282803323c448488f5000610441348019003e003200cc721109623d400188ff111a006400ec0a5120100662768127112e03b45bf85df07ca116c0c0880501d2115c09740058042007400c8005005e048c00180530b2605440de843f0fbe00cc30f8029123900ce0a881bd087e000c00980530b2604640a3850909d6040c0fb8a1f064e10dc07989471c8224ba017c02104d60072010c01d028e0064002812302a200d40178147002605440c5802500060dfc0a681e1011e10dc079803300b2076c2ad802119fe0c8c14982c88043051c009818b0976041c04a816b1b8e14cc010402f8006014c009802f07610076001801900a600ac479801d1a9a000c01589470412000c015890f11e60c4442b894300a606746ed880b0a1a0ce449488930482090c04d81bd0f56) (q (ReplayFast.packedGroup 2 0x14479801100a60464000808700f608246a6804b001201cc00a8be50252039c14d4009800600140008007016a23cc008804b02b20a9400980cf002e11640f586a100a6051400486d3001e1da2008c001010e001c050800300a603ac09280078002002c0008007001b0c840a380870096058c05e837102b2) (ReplayFast.packedGroup 0 0x60004005800c800700040058003000a0ab40018007016a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2368967 : (runProg 6 (evenMask 217) (s2368967,get4 s2368967 0) p2368967).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  intro h28 h44 h52 h56 h58 h60 h64 h84 h94 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u56 (R u52 Z2652 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2658 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2664 52) 56) 60)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2368967 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3635,(R u1 Z6 1),(R u1 Z6 1)⟩,Z791,Z1592,Z2444⟩,⟨⟨(R u7 Z314 7),Z3935,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u84 Z999 84),(R u37 Z1879 37),Z2762⟩,⟨⟨Z473,Z4026,Z473,Z473⟩,(R u56 Z1202 56),(R u121 Z2109 121),(R u121 Z2981 121)⟩,⟨⟨(R Z625 u5 5),(R Z4104 u36 36),(R Z625 u5 5),(R Z625 u5 5)⟩,(R u84 Z1437 84),Z2325,Z3259⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3746,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u1 Z814 1),(R u94 Z1633 94),Z2486⟩,⟨⟨(R u7 Z339 7),Z3952,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1054,(R u37 Z1906 37),Z2806⟩,⟨⟨Z496,(R Z4044 u50 50),Z496,Z496⟩,(R u121 Z1265 121),Z2168,(R u57 Z3106 57)⟩,⟨⟨(R u94 Z681 94),(R Z4122 u51 51),(R u94 Z681 94),(R u94 Z681 94)⟩,(R u94 Z1532 94),Z2349,Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3896,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z864,(R (R Z1735 u36 36) u50 50),(R Z2591 u116 116)⟩,⟨⟨(R u1 Z396 1),Z3971,(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R Z1100 u30 30) u150 150),Z1958,(R u56 (R u52 Z2871 52) 56)⟩,⟨⟨Z535,Z4064,Z535,Z535⟩,(R u94 Z1320 94),Z2220,(R u121 Z3144 121)⟩,⟨⟨(R u7 Z725 7),Z4146,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u94 Z1550 94),Z2373,Z3390⟩⟩,⟨⟨⟨Z185,Z3914,Z185,Z185⟩,Z908,Z1814,(R u37 Z2712 37)⟩,⟨⟨Z450,Z4008,Z450,Z450⟩,(R u7 Z1149 7),Z2052,(R u121 Z2934 121)⟩,⟨⟨Z579,Z4083,Z579,Z579⟩,Z1384,Z2276,Z3205⟩,⟨Z770,Z1568,Z2404,Z3472⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3649,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z797,Z1598,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z319 71),Z3939,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R u84 Z1018 84) u116 116),(R u37 Z1885 37),Z2773⟩,⟨⟨Z479,Z4032,Z479,Z479⟩,(R u84 Z1220 84),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z632,(R (R Z4108 u36 36) u50 50),Z632,Z632⟩,(R (R Z1469 u30 30) u157 157),Z2333,Z3263⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3754,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u1 Z823 1),(R u94 Z1647 94),(R u121 Z2516 121)⟩,⟨⟨(R u7 Z343 7),Z3958,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1067,(R u37 Z1910 37),(R Z2832 u51 51)⟩,⟨⟨Z509,Z4050,Z509,Z509⟩,(R u121 Z1274 121),(R (R Z2191 u44 44) u171 171),(R u57 Z3116 57)⟩,⟨⟨(R u94 Z690 94),Z4130,(R u94 Z690 94),(R u94 Z690 94)⟩,(R u94 Z1536 94),Z2358,Z3325⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3902,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z891 84),Z1752,Z2639⟩,⟨⟨(R u65 Z418 65),(R Z3975 u51 51),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u94 Z1117 94),(R u37 (R u7 Z1974 7) 37),(R u57 Z2919 57)⟩,⟨⟨Z545,Z4068,Z545,Z545⟩,(R u94 Z1331 94),Z2251,Z3166⟩,⟨⟨(R u71 Z740 71),Z4152,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1554,Z2378,Z3417⟩⟩,⟨⟨⟨Z247,Z3919,Z247,Z247⟩,Z928,Z1848,(R u101 Z2729 101)⟩,⟨⟨Z455,(R Z4012 u51 51),Z455,Z455⟩,(R u71 Z1167 71),(R Z2061 u120 120),(R u121 Z2938 121)⟩,⟨⟨Z588,Z4088,Z588,Z588⟩,Z1391,(R u37 Z2285 37),(R (R Z3233 u64 64) u191 191)⟩,⟨Z774,Z1574,Z2411,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,(R u65 Z23 65),(R u65 Z23 65)⟩,Z801,Z1606,Z2470⟩,⟨⟨(R u71 Z328 71),Z3944,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R u84 Z1022 84) u116 116),(R u101 Z1891 101),Z2796⟩,⟨⟨Z483,Z4036,Z483,Z483⟩,(R u57 Z1239 57),Z2145,(R u57 Z3015 57)⟩,⟨⟨(R Z647 u69 69),Z4114,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u94 Z1474 94),Z2341,Z3306⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3774,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z843 65),(R u37 (R u1 Z1672 1) 37),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z366 71),Z3963,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1075 u69 69),(R u37 Z1915 37),Z2850⟩,⟨⟨Z519,Z4054,Z519,Z519⟩,(R u121 Z1280 121),Z2201,(R u57 Z3124 57)⟩,⟨⟨(R u7 Z707 7),(R Z4134 u50 50),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u94 Z1540 94),Z2365,Z3353⟩⟩,⟨⟨⟨Z141,Z3906,Z141,Z141⟩,Z899,Z1758,(R Z2643 u116 116)⟩,⟨⟨(R u65 Z427 65),Z4000,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u7 Z1135 7),(R u101 (R u71 Z2000 71) 101),(R u57 Z2924 57)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4072,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R (R Z1362 u28 28) u155 155),Z2258,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨(R u71 Z748 71),(R Z4160 u51 51),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1558,Z2382,Z3427⟩⟩,⟨⟨⟨Z287,Z3923,Z287,Z287⟩,(R u84 Z947 84),(R Z1865 u116 116),(R u101 Z2738 101)⟩,⟨⟨Z460,Z4018,Z460,Z460⟩,(R u71 Z1174 71),(R u57 Z2074 57),(R u121 Z2942 121)⟩,⟨⟨Z596,(R Z4092 u50 50),Z596,Z596⟩,(R u84 Z1422 84),(R u101 Z2304 101),Z3245⟩,⟨Z778,Z1583,Z2420,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3690,(R u65 Z32 65),(R u65 Z32 65)⟩,Z805,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2482⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3948 u36 36),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1032,(R u101 Z1899 101),(R Z2801 u120 120)⟩,⟨⟨Z487,Z4040,Z487,Z487⟩,(R u57 Z1248 57),Z2164,(R u121 Z3039 121)⟩,⟨⟨Z653,Z4118,Z653,Z653⟩,(R u94 Z1528 94),Z2345,(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u65 Z853 65),(R u101 (R u65 Z1698 65) 101),Z2586⟩,⟨⟨Z386,Z3967,Z386,Z386⟩,Z1088,(R u101 Z1936 101),(R u56 Z2862 56)⟩,⟨⟨Z525,Z4058,Z525,Z525⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2214,(R u121 Z3137 121)⟩,⟨⟨(R u7 Z716 7),Z4140,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u94 Z1544 94),Z2369,Z3382⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3910,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z904 84),Z1765,Z2700⟩,⟨⟨Z440,Z4004,Z440,Z440⟩,(R u7 Z1143 7),(R u56 Z2031 56),(R u121 Z2930 121)⟩,⟨⟨Z573,Z4078,Z573,Z573⟩,(R (R Z1366 u28 28) u155 155),Z2267,(R u94 Z3199 94)⟩,⟨Z758,Z1563,Z2389,Z3446⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z3927 u50 50),(R Z298 u69 69),(R Z298 u69 69)⟩,Z958,(R Z1869 u116 116),Z2748⟩,⟨⟨Z467,(R Z4022 u36 36),Z467,Z467⟩,Z1184,(R u121 Z2096 121),(R u121 Z2977 121)⟩,⟨⟨Z605,Z4100,Z605,Z605⟩,(R u84 Z1428 84),(R u101 Z2316 101),Z3252⟩,⟨Z785,Z1588,Z2432,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3641,(R u1 Z7 1),(R u1 Z7 1)⟩,Z794,Z1594,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z315 7),Z3936,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u84 Z1002 84),(R u37 Z1880 37),(R u56 Z2767 56)⟩,⟨⟨Z476,Z4027,Z476,Z476⟩,(R u84 Z1209 84),Z2112,(R u121 Z2982 121)⟩,⟨⟨Z626,(R Z4105 u36 36),Z626,Z626⟩,(R Z1443 u124 124),Z2329,Z3260⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3749,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u1 Z817 1),(R u94 Z1635 94),Z2487⟩,⟨⟨(R u7 Z340 7),Z3953,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1058,(R u37 Z1907 37),(R u56 Z2808 56)⟩,⟨⟨Z499,(R Z4045 u51 51),Z499,Z499⟩,(R u121 Z1268 121),Z2169,(R u57 Z3110 57)⟩,⟨⟨(R u94 Z684 94),(R Z4123 u51 51),(R u94 Z684 94),(R u94 Z684 94)⟩,(R u94 Z1533 94),Z2351,Z3322⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3897,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z869,Z1749,Z2592⟩,⟨⟨(R u1 Z398 1),Z3972,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1102 u30 30) u150 150),(R u37 (R u7 Z1962 7) 37),(R u56 (R u52 Z2872 52) 56)⟩,⟨⟨Z538,Z4065,Z538,Z538⟩,Z1322,Z2221,(R u121 Z3149 121)⟩,⟨⟨(R u71 Z733 71),(R Z4147 u50 50),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u94 Z1551 94),Z2374,Z3412⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z3915 u36 36),(R u84 Z186 84),(R u84 Z186 84)⟩,Z909,Z1817,(R u37 Z2716 37)⟩,⟨⟨Z452,Z4009,Z452,Z452⟩,(R u71 Z1161 71),Z2055,(R u121 Z2935 121)⟩,⟨⟨Z581,Z4085,Z581,Z581⟩,Z1388,(R u37 Z2278 37),Z3211⟩,⟨Z771,Z1569,Z2406,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R u65 Z19 65),(R u65 Z19 65)⟩,Z798,Z1600,Z2463⟩,⟨⟨(R u71 Z320 71),Z3941,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R u84 Z1019 84) u116 116),(R u37 (R Z1888 u5 5) 37),Z2784⟩,⟨⟨Z480,Z4033,Z480,Z480⟩,(R u84 Z1225 84),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z635,(R (R Z4109 u36 36) u51 51),Z635,Z635⟩,(R (R Z1470 u30 30) u157 157),Z2335,Z3293⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u1 Z827 1),Z1657,(R u121 Z2519 121)⟩,⟨⟨(R u7 Z344 7),Z3959,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1070 u69 69),(R u37 Z1911 37),Z2843⟩,⟨⟨Z512,Z4051,Z512,Z512⟩,(R u121 Z1276 121),(R (R Z2193 u44 44) u171 171),(R u57 Z3117 57)⟩,⟨⟨(R u94 Z694 94),Z4131,(R u94 Z694 94),(R u94 Z694 94)⟩,(R u94 Z1537 94),Z2359,Z3327⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3903,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z892 84),Z1753,Z2640⟩,⟨⟨(R u65 Z421 65),Z3978,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1125,(R u101 (R u71 Z1988 71) 101),(R u57 Z2920 57)⟩,⟨⟨Z546,Z4069,Z546,Z546⟩,Z1338,Z2253,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R u71 Z742 71),(R (R Z4153 u50 50) u51 51),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1555,Z2379,Z3420⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3920,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R Z940 u20 20) u51 51),Z1855,(R u101 Z2732 101)⟩,⟨⟨Z456,Z4015,Z456,Z456⟩,(R u71 Z1169 71),Z2064,(R u121 Z2939 121)⟩,⟨⟨Z593,Z4089,Z593,Z593⟩,Z1392,(R u37 Z2290 37),(R (R Z3234 u64 64) u191 191)⟩,⟨Z775,Z1577,Z2412,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3666,(R u65 Z25 65),(R u65 Z25 65)⟩,Z802,Z1614,Z2471⟩,⟨⟨(R u71 Z330 71),Z3945,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1023,(R u101 Z1892 101),Z2797⟩,⟨⟨Z484,Z4037,Z484,Z484⟩,(R u57 Z1242 57),Z2152,(R u121 Z3036 121)⟩,⟨⟨(R Z649 u69 69),Z4115,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u94 Z1475 94),Z2342,(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z845 65),(R u37 (R u1 Z1677 1) 37),(R u121 Z2532 121)⟩,⟨⟨(R u71 Z367 71),Z3964,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1076,(R u101 Z1932 101),(R Z2855 u120 120)⟩,⟨⟨Z520,Z4055,Z520,Z520⟩,Z1282,Z2205,Z3129⟩,⟨⟨(R u7 Z710 7),(R Z4135 u51 51),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u94 Z1541 94),Z2366,Z3372⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3907,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u84 Z901 84),Z1760,(R Z2644 u116 116)⟩,⟨⟨(R u65 Z428 65),Z4001,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u7 Z1137 7),Z2011,(R u57 Z2925 57)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z4073 u50 50),(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R (R Z1363 u28 28) u155 155),Z2260,Z3192⟩,⟨⟨(R u71 Z749 71),(R Z4161 u51 51),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1559,Z2383,Z3430⟩⟩,⟨⟨⟨Z290,Z3924,Z290,Z290⟩,(R u84 Z948 84),Z1866,(R u101 Z2740 101)⟩,⟨⟨Z461,Z4019,Z461,Z461⟩,(R u71 Z1175 71),(R u57 Z2076 57),(R u121 Z2943 121)⟩,⟨⟨Z597,(R Z4093 u51 51),Z597,Z597⟩,Z1423,(R u101 Z2307 101),Z3246⟩,⟨Z779,Z1584,Z2424,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3691,(R u65 Z33 65),(R u65 Z33 65)⟩,Z808,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2483⟩,⟨⟨Z334,Z3949,Z334,Z334⟩,(R Z1046 u5 5),(R u101 Z1901 101),(R Z2802 u120 120)⟩,⟨⟨Z490,Z4041,Z490,Z490⟩,(R u57 Z1250 57),Z2165,(R u121 Z3040 121)⟩,⟨⟨Z659,Z4119,Z659,Z659⟩,(R u94 Z1529 94),Z2346,Z3317⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u65 Z854 65),(R u101 (R u65 Z1703 65) 101),(R Z2588 u116 116)⟩,⟨⟨Z387,(R Z3968 u36 36),Z387,Z387⟩,Z1089,(R u101 Z1937 101),(R u56 (R u52 Z2865 52) 56)⟩,⟨⟨Z526,(R Z4059 u50 50),Z526,Z526⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2217,(R u121 Z3138 121)⟩,⟨⟨(R u7 Z719 7),(R Z4141 u50 50),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u94 Z1545 94),Z2370,Z3384⟩⟩,⟨⟨⟨Z182,Z3911,Z182,Z182⟩,(R u84 Z905 84),(R (R Z1788 u36 36) u51 51),(R u37 Z2703 37)⟩,⟨⟨Z443,(R Z4005 u36 36),Z443,Z443⟩,(R u7 Z1145 7),(R Z2033 u36 36),(R u121 Z2931 121)⟩,⟨⟨Z575,(R Z4079 u36 36),Z575,Z575⟩,(R Z1367 u155 155),(R Z2270 u124 124),(R u94 Z3200 94)⟩,⟨Z761,Z1564,Z2392,Z3449⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z3928 u50 50),(R u7 Z304 7),(R u7 Z304 7)⟩,Z961,(R Z1870 u116 116),Z2753⟩,⟨⟨Z469,Z4023,Z469,Z469⟩,(R u56 Z1191 56),(R u121 Z2100 121),(R u121 Z2978 121)⟩,⟨⟨Z609,Z4101,Z609,Z609⟩,(R u84 Z1431 84),(R u101 Z2317 101),Z3256⟩,⟨Z787,Z1589,Z2434,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R u1 Z15 1),(R u1 Z15 1)⟩,Z795,Z1595,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z316 7),Z3937,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u84 Z1004 84),(R u37 Z1882 37),(R u56 Z2768 56)⟩,⟨⟨Z477,(R Z4028 u50 50),Z477,Z477⟩,(R u84 Z1213 84),Z2117,Z2999⟩,⟨⟨Z628,(R Z4106 u36 36),Z628,Z628⟩,Z1447,Z2330,Z3261⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3750,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u1 Z819 1),(R u94 Z1644 94),Z2488⟩,⟨⟨(R u7 Z341 7),(R Z3954 u50 50),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1060,(R u37 Z1908 37),(R u56 Z2815 56)⟩,⟨⟨Z500,Z4048,Z500,Z500⟩,(R u121 Z1270 121),Z2170,(R u57 Z3111 57)⟩,⟨⟨(R u94 Z686 94),Z4128,(R u94 Z686 94),(R u94 Z686 94)⟩,(R u94 Z1534 94),Z2353,Z3323⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3898,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z881,Z1750,(R Z2593 u116 116)⟩,⟨⟨(R u1 Z401 1),Z3973,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u94 Z1104 94),(R u37 (R u7 Z1971 7) 37),(R u56 Z2875 56)⟩,⟨⟨Z540,Z4066,Z540,Z540⟩,(R u94 Z1325 94),Z2222,(R u121 Z3150 121)⟩,⟨⟨(R u71 Z736 71),(R Z4148 u51 51),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u94 Z1552 94),Z2375,Z3413⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z3916 u36 36),(R u84 Z187 84),(R u84 Z187 84)⟩,Z910,Z1845,(R u37 Z2719 37)⟩,⟨⟨Z453,Z4010,Z453,Z453⟩,(R u71 Z1163 71),(R Z2058 u120 120),(R u121 Z2936 121)⟩,⟨⟨Z583,Z4086,Z583,Z583⟩,Z1389,(R u37 Z2281 37),Z3226⟩,⟨Z772,Z1571,Z2408,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R u65 Z21 65),(R u65 Z21 65)⟩,Z799,Z1603,Z2464⟩,⟨⟨(R u71 Z321 71),Z3942,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R u84 Z1020 84) u116 116),(R u101 Z1889 101),Z2786⟩,⟨⟨Z481,Z4034,Z481,Z481⟩,(R Z1232 u120 120),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3011 57)⟩,⟨⟨Z644,(R Z4112 u36 36),Z644,Z644⟩,(R (R Z1471 u30 30) u157 157),Z2339,Z3294⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3757,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u1 Z830 1),Z1659,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z363 71),Z3961,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1072 u69 69),(R u37 Z1913 37),Z2845⟩,⟨⟨Z514,Z4052,Z514,Z514⟩,(R u121 Z1277 121),(R (R Z2194 u44 44) u171 171),(R u57 Z3118 57)⟩,⟨⟨(R u94 Z697 94),Z4132,(R u94 Z697 94),(R u94 Z697 94)⟩,(R u94 Z1538 94),Z2361,Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3904,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z894 84),Z1754,(R Z2641 u116 116)⟩,⟨⟨(R u65 Z422 65),Z3979,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1129,(R u101 (R u71 Z1997 71) 101),(R u57 Z2921 57)⟩,⟨⟨Z547,Z4070,Z547,Z547⟩,Z1341,Z2254,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨(R u71 Z745 71),(R Z4156 u50 50),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1556,Z2380,Z3424⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3921,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u84 Z944 84),Z1857,(R u101 Z2734 101)⟩,⟨⟨Z457,Z4016,Z457,Z457⟩,(R u71 Z1171 71),(R u57 Z2067 57),(R u121 Z2940 121)⟩,⟨⟨Z594,Z4090,Z594,Z594⟩,Z1393,(R u37 Z2291 37),(R (R Z3235 u64 64) u191 191)⟩,⟨Z776,Z1579,Z2414,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3668,(R u65 Z26 65),(R u65 Z26 65)⟩,Z803,(R (R (R Z1627 u28 28) u30 30) u160 160),Z2473⟩,⟨⟨(R u71 Z331 71),Z3946,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1025,(R u101 Z1896 101),Z2798⟩,⟨⟨Z485,(R Z4038 u36 36),Z485,Z485⟩,(R u57 Z1244 57),Z2154,(R u121 Z3037 121)⟩,⟨⟨(R Z651 u69 69),Z4116,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1499,Z2343,(R (R Z3312 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3824,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z847 65),(R u37 (R u1 Z1678 1) 37),Z2537⟩,⟨⟨(R u71 Z368 71),Z3965,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1080,(R u101 Z1933 101),(R Z2856 u120 120)⟩,⟨⟨Z522,Z4056,Z522,Z522⟩,Z1288,Z2207,(R u121 Z3132 121)⟩,⟨⟨(R u7 Z713 7),Z4138,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u94 Z1542 94),Z2367,Z3375⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3908,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z902 84),Z1761,(R Z2645 u116 116)⟩,⟨⟨(R u65 Z430 65),Z4002,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u7 Z1139 7),(R u56 Z2025 56),(R u57 Z2928 57)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z4074 u51 51),(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R (R Z1364 u28 28) u155 155),Z2262,(R u94 Z3193 94)⟩,⟨⟨(R u71 Z751 71),Z4167,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1560,Z2385,Z3443⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3925,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u84 Z950 84),(R Z1867 u116 116),(R u101 Z2742 101)⟩,⟨⟨Z462,Z4020,Z462,Z462⟩,Z1177,(R u57 Z2080 57),(R u121 Z2944 121)⟩,⟨⟨Z598,(R Z4094 u51 51),Z598,Z598⟩,(R u84 Z1425 84),(R u101 Z2311 101),Z3247⟩,⟨Z780,Z1585,Z2427,Z3524⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3742,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z809,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2484⟩,⟨⟨(R u7 Z336 7),Z3950,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1049 u5 5),(R u101 (R Z1904 u69 69) 101),(R Z2803 u120 120)⟩,⟨⟨Z491,Z4042,Z491,Z491⟩,(R u57 Z1251 57),Z2166,(R u121 Z3041 121)⟩,⟨⟨(R (R Z675 u30 30) u142 142),(R Z4120 u50 50),(R (R Z675 u30 30) u142 142),(R (R Z675 u30 30) u142 142)⟩,(R u94 Z1530 94),Z2347,Z3318⟩⟩,⟨⟨⟨Z87,Z3872,Z87,Z87⟩,(R u65 Z856 65),(R u101 (R u65 Z1704 65) 101),(R Z2589 u116 116)⟩,⟨⟨(R u1 Z389 1),Z3969,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1097 u30 30) u150 150),(R u101 Z1938 101),(R u56 (R u52 Z2866 52) 56)⟩,⟨⟨Z529,(R Z4060 u51 51),Z529,Z529⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2218,(R u121 Z3142 121)⟩,⟨⟨(R u7 Z722 7),(R Z4142 u51 51),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u94 Z1546 94),Z2371,Z3385⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3912,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z906 84),Z1799,(R u37 Z2706 37)⟩,⟨⟨Z444,Z4006,Z444,Z444⟩,(R u7 Z1146 7),Z2048,(R u121 Z2932 121)⟩,⟨⟨Z576,(R Z4080 u36 36),Z576,Z576⟩,Z1373,(R Z2274 u124 124),(R u94 Z3202 94)⟩,⟨Z764,Z1565,Z2394,Z3469⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z3929 u51 51),(R u7 Z305 7),(R u7 Z305 7)⟩,Z969,(R u37 Z1873 37),(R u56 Z2755 56)⟩,⟨⟨Z470,Z4024,Z470,Z470⟩,Z1196,(R u121 Z2102 121),(R u121 Z2979 121)⟩,⟨⟨Z618,Z4102,Z618,Z618⟩,Z1432,(R u101 Z2320 101),Z3257⟩,⟨Z788,Z1590,Z2435,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3645,(R u1 Z17 1),(R u1 Z17 1)⟩,Z796,Z1597,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3938,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u84 Z1017 84),(R u37 Z1883 37),(R u56 Z2769 56)⟩,⟨⟨Z478,(R Z4029 u51 51),Z478,Z478⟩,(R u84 Z1219 84),Z2124,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z631,(R Z4107 u36 36),Z631,Z631⟩,(R (R Z1468 u30 30) u157 157),Z2332,Z3262⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3752,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u1 Z821 1),(R u94 Z1646 94),(R (R Z2511 u50 50) u51 51)⟩,⟨⟨(R u7 Z342 7),(R Z3955 u51 51),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1064,(R u37 Z1909 37),Z2821⟩,⟨⟨Z503,Z4049,Z503,Z503⟩,(R u121 Z1271 121),Z2183,(R u57 Z3112 57)⟩,⟨⟨(R u94 Z688 94),Z4129,(R u94 Z688 94),(R u94 Z688 94)⟩,(R u94 Z1535 94),Z2356,Z3324⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3901,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z887 u20 20) u50 50),Z1751,Z2632⟩,⟨⟨(R u65 Z415 65),(R Z3974 u50 50),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1106,(R u37 (R u7 Z1973 7) 37),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨⟨Z541,(R Z4067 u36 36),Z541,Z541⟩,(R u94 Z1326 94),Z2250,Z3158⟩,⟨⟨(R u71 Z739 71),Z4151,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1553,Z2376,Z3415⟩⟩,⟨⟨⟨Z189,Z3918,Z189,Z189⟩,Z917,Z1846,(R Z2722 u181 181)⟩,⟨⟨Z454,(R Z4011 u50 50),Z454,Z454⟩,(R u71 Z1165 71),(R Z2060 u120 120),(R u121 Z2937 121)⟩,⟨⟨Z586,Z4087,Z586,Z586⟩,Z1390,(R u37 Z2284 37),(R (R Z3232 u64 64) u191 191)⟩,⟨Z773,Z1572,Z2409,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,(R u65 Z22 65),(R u65 Z22 65)⟩,Z800,Z1605,Z2469⟩,⟨⟨(R u71 Z327 71),Z3943,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R u84 Z1021 84) u116 116),(R u101 Z1890 101),Z2788⟩,⟨⟨Z482,Z4035,Z482,Z482⟩,Z1235,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3012 57)⟩,⟨⟨(R Z646 u69 69),(R Z4113 u36 36),(R Z646 u69 69),(R Z646 u69 69)⟩,(R (R Z1472 u30 30) u157 157),Z2340,Z3300⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z840 65),(R u37 (R u1 Z1666 1) 37),(R u121 Z2525 121)⟩,⟨⟨(R u71 Z365 71),Z3962,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1073 u69 69),(R u37 Z1914 37),Z2847⟩,⟨⟨Z515,(R Z4053 u36 36),Z515,Z515⟩,(R u121 Z1279 121),(R (R Z2195 u44 44) u171 171),(R u57 Z3123 57)⟩,⟨⟨Z700,Z4133,Z700,Z700⟩,(R u94 Z1539 94),Z2362,Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3905,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z897,Z1755,(R Z2642 u116 116)⟩,⟨⟨(R u65 Z424 65),Z3999,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1132 7),(R u101 (R u71 Z1999 71) 101),(R u57 Z2922 57)⟩,⟨⟨(R (R Z567 u28 28) u140 140),Z4071,(R (R Z567 u28 28) u140 140),(R (R Z567 u28 28) u140 140)⟩,Z1353,Z2256,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨(R u71 Z746 71),(R Z4157 u50 50),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1557,Z2381,Z3425⟩⟩,⟨⟨⟨Z284,Z3922,Z284,Z284⟩,(R u84 Z945 84),Z1859,(R u101 Z2736 101)⟩,⟨⟨Z459,Z4017,Z459,Z459⟩,(R u71 Z1172 71),(R u57 Z2070 57),(R u121 Z2941 121)⟩,⟨⟨Z595,(R Z4091 u50 50),Z595,Z595⟩,Z1421,(R Z2299 u173 173),(R (R Z3236 u64 64) u191 191)⟩,⟨Z777,Z1580,Z2418,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3670,(R u65 Z31 65),(R u65 Z31 65)⟩,Z804,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2475⟩,⟨⟨(R u71 Z332 71),Z3947,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1028,(R u101 Z1898 101),Z2799⟩,⟨⟨Z486,Z4039,Z486,Z486⟩,(R u57 Z1245 57),Z2158,(R u121 Z3038 121)⟩,⟨⟨Z652,Z4117,Z652,Z652⟩,(R u94 Z1527 94),Z2344,(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z849 65),(R u101 (R u65 Z1692 65) 101),Z2577⟩,⟨⟨(R u71 Z369 71),Z3966,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1083,(R u101 Z1934 101),(R u56 (R u52 Z2860 52) 56)⟩,⟨⟨Z523,Z4057,Z523,Z523⟩,Z1296,Z2211,(R u121 Z3136 121)⟩,⟨⟨(R u7 Z714 7),Z4139,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u94 Z1543 94),Z2368,Z3380⟩⟩,⟨⟨⟨Z180,Z3909,Z180,Z180⟩,(R u84 Z903 84),Z1763,Z2646⟩,⟨⟨Z436,Z4003,Z436,Z436⟩,(R u7 Z1141 7),Z2026,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4077,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R (R Z1365 u28 28) u155 155),Z2264,Z3198⟩,⟨Z754,Z1562,Z2388,Z3445⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3926,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u84 Z952 84),(R Z1868 u116 116),(R u101 Z2745 101)⟩,⟨⟨Z465,Z4021,Z465,Z465⟩,Z1182,(R u121 Z2093 121),(R u121 Z2945 121)⟩,⟨⟨Z599,Z4099,Z599,Z599⟩,Z1426,(R u101 Z2313 101),Z3251⟩,⟨Z782,Z1586,Z2430,Z3609⟩⟩⟩,⟨⟨⟨⟨Z35,Z3745,Z35,Z35⟩,Z811,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2485⟩,⟨⟨(R u7 Z338 7),Z3951,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1051,Z1905,(R Z2805 u120 120)⟩,⟨⟨Z493,Z4043,Z493,Z493⟩,(R u57 Z1253 57),Z2167,Z3105⟩,⟨⟨(R (R Z676 u30 30) u142 142),(R Z4121 u50 50),(R (R Z676 u30 30) u142 142),(R (R Z676 u30 30) u142 142)⟩,(R u94 Z1531 94),Z2348,Z3319⟩⟩,⟨⟨⟨Z88,Z3895,Z88,Z88⟩,Z859,Z1712,(R Z2590 u116 116)⟩,⟨⟨(R u1 Z392 1),Z3970,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1098 u30 30) u150 150),(R u101 Z1939 101),(R u56 Z2869 56)⟩,⟨⟨Z531,Z4063,Z531,Z531⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2219,(R u121 Z3143 121)⟩,⟨⟨(R u7 Z723 7),Z4145,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u94 Z1547 94),Z2372,Z3386⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3913,(R u84 Z184 84),(R u84 Z184 84)⟩,Z907,Z1813,(R u37 Z2710 37)⟩,⟨⟨Z446,Z4007,Z446,Z446⟩,(R u7 Z1148 7),Z2050,(R u121 Z2933 121)⟩,⟨⟨Z577,Z4082,Z577,Z577⟩,Z1378,(R Z2275 u124 124),(R u94 Z3204 94)⟩,⟨Z768,Z1566,Z2401,Z3471⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z3930 u51 51),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u84 Z997 84),(R u37 Z1875 37),(R u56 Z2757 56)⟩,⟨⟨Z472,Z4025,Z472,Z472⟩,(R u56 Z1197 56),(R u121 Z2106 121),(R u121 Z2980 121)⟩,⟨⟨(R Z621 u5 5),(R Z4103 u36 36),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u84 Z1434 84),(R u101 Z2322 101),Z3258⟩,⟨Z790,Z1591,Z2439,Z3633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2368967 ok2368967)
