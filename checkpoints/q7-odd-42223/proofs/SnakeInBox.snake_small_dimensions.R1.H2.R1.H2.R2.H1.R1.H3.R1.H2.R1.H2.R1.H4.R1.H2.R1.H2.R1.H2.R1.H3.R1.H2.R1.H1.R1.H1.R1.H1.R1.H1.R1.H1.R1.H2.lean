import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2373542 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 1417261) (lf 9224371956933029675162) (lf 3490133)) (node (lf 10403111059) (lf 105015777091735) (lf 1613989) (lf 105565599039546)) (node (lf 6789122479188201341064) (lf 105015911309487) (lf 17114783927) (lf 6789122479188201341064)) (node (lf 88521223381137) (lf 6510223377) (lf 3162383) (lf 88521223381137))) (node (node (lf 13221666949) (lf 12819226795) (lf 123709890928845) (lf 3514795)) (node (lf 99516071190675) (lf 94905178124557991190806554) (lf 8389501005) (lf 99516071190675)) (node (lf 120409073868947) (lf 106115288670369) (lf 17114816731) (lf 120409073868947)) (node (lf 11476983971) (lf 981902380739747986) (lf 3178789) (lf 11476983971))) (node (node (lf 42334217674757) (lf 1466419) (lf 53332690001951) (lf 3219847)) (node (lf 7822122132367603810436) (lf 3959791645) (lf 17114718383) (lf 7822122132367603810436)) (node (lf 2214846487) (lf 14295801989) (lf 69826975096895) (lf 2214846487)) (node (lf 12148056197) (lf 1761367) (lf 3408183) (lf 12148056197))) (node (node (lf 2214731785) (lf 1482805) (lf 1585320401457348688) (lf 1245208)) (node (lf 963870386419851410) (lf 35738356211743) (lf 1007667) (lf 963870386419851410)) (node (lf 53328528793625) (lf 15705260236) (lf 141304224555201) (lf 53328528793625)) (node (lf 1400875) (lf 123159866687700) (lf 3211591) (lf 1400875)))) (node (node (node (lf 10872832132) (lf 130303739125901) (lf 53332555767885) (lf 3424599)) (node (lf 14161240211) (lf 9076653869361651925142) (lf 1958087) (lf 1736788)) (node (lf 7969822190145161576584) (lf 140200551866527) (lf 2056315) (lf 7969822190145161576584)) (node (lf 123705863938193) (lf 15034097868) (lf 3293455) (lf 123705863938193))) (node (node (lf 1677795333) (lf 1450033) (lf 123709890863261) (lf 3375473)) (node (lf 117110136283283) (lf 855786745484361882) (lf 15906726061) (lf 117110136283283)) (node (lf 88521223397525) (lf 869299194036617376) (lf 2072701) (lf 88521223397525)) (node (lf 3020202019) (lf 1531274456545771540) (lf 3457321) (lf 3020202019))) (node (node (lf 112710479126669) (lf 3959873587) (lf 123710025195735) (lf 3441021)) (node (lf 30238650343447) (lf 4362510365) (lf 7449747505) (lf 30238650343447)) (node (lf 6375858207) (lf 1753287) (lf 14093884496544365527102) (lf 6375858207)) (node (lf 3691372583) (lf 119311441748119) (lf 3522871) (lf 3691372583))) (node (node (lf 11879456909) (lf 101716973740181) (lf 1585320401323032608) (lf 105563585773596)) (node (lf 1261025489527685140) (lf 69823216705567) (lf 2023635) (lf 1261025489527685140)) (node (lf 53328528777241) (lf 14832771277) (lf 3162371) (lf 53328528777241)) (node (lf 10994736874783114616866) (lf 1794139) (lf 3424585) (lf 10994736874783114616866)))) (node (node (node (lf 9463472261) (lf 1062946280693907596) (lf 68725718556749) (lf 3244383)) (node (lf 46732801122323) (lf 106115288719541) (lf 135255903748262) (lf 2064508)) (node (lf 87421711769747) (lf 9371810785588483047582) (lf 8523833451) (lf 87421711769747)) (node (lf 123708011454617) (lf 6107603027) (lf 3375385) (lf 123708011454617))) (node (node (lf 204809) (lf 4362477613) (lf 139103053717661) (lf 3482023)) (node (lf 99516071190661) (lf 1126002723126591642) (lf 15906480301) (lf 99516071190661)) (node (lf 121506572230797) (lf 1153027619828400288) (lf 141304224768221) (lf 121506572230797)) (node (lf 3557072901) (lf 117112149942421) (lf 3391789) (lf 3557072901))) (node (node (lf 112711552966797) (lf 12550840499) (lf 140202699612375) (lf 3359103)) (node (lf 87421443301523) (lf 8389140509) (lf 1657385143260282928) (lf 87421443301523)) (node (lf 12819095707) (lf 180324605132808) (lf 9445881521099734106302) (lf 12819095707)) (node (lf 100067236438178) (lf 8191327264458147414166) (lf 3350935) (lf 100067236438178))) (node (node (lf 11879587985) (lf 828761849185206420) (lf 141302345441441) (lf 100067101294636)) (node (lf 88520954929301) (lf 106115691405487) (lf 1728691) (lf 88520954929301)) (node (lf 53330676293649) (lf 15906480325) (lf 3326211) (lf 53330676293649)) (node (lf 102815948431523) (lf 14832853203) (lf 3195211) (lf 102815948431523)))) (node (node (node (lf 10000375941) (lf 11879702699) (lf 123709890977949) (lf 3408225)) (node (lf 46730922074117) (lf 105565532897460) (lf 1126030764565946538) (lf 46730922074117)) (node (lf 120407060603027) (lf 1441187619047604256) (lf 16980599019) (lf 120407060603027)) (node (lf 6644080675) (lf 14295916691) (lf 3490073) (lf 6644080675))) (node (node (lf 10201727113) (lf 4362477585) (lf 9298154428528259072156) (lf 3424627)) (node (lf 117108525670533) (lf 8389140539) (lf 8523735147) (lf 117108525670533)) (node (lf 990879889489084556) (lf 46734412128261) (lf 139105000063196) (lf 990879889489084556)) (node (lf 12148056227) (lf 990910679573217428) (lf 3473717) (lf 12148056227))) (node (node (lf 1433745) (lf 12282388643) (lf 1144036915530088606) (lf 3506559)) (node (lf 118208171548823) (lf 8388976669) (lf 974947) (lf 118208171548823)) (node (lf 14966841503) (lf 181426532859980) (lf 9408965512754617893054) (lf 14966841503)) (node (lf 1333091880531165192) (lf 9076798001593970114710) (lf 3473729) (lf 1333091880531165192))) (node (node (lf 10134659219) (lf 11437512784544503578662) (lf 9445746397716005126304) (lf 102266661453876)) (node (lf 119309428007063) (lf 106115691372703) (lf 8523800631) (lf 119309428007063)) (node (lf 123705863954589) (lf 15906480269) (lf 3482023) (lf 123705863954589)) (node (lf 129205167055019) (lf 16846151899) (lf 3375445) (lf 129205167055019))))) (node (node (node (node (lf 1204357) (lf 90673421184014633310388236) (lf 1810525) (lf 3539285)) (node (lf 12013723795) (lf 100617327796375) (lf 15906414757) (lf 117660227125306)) (node (lf 7969714099905612644488) (lf 105015911309471) (lf 2023639) (lf 7969714099905612644488)) (node (lf 106113677893785) (lf 663569) (lf 3211535) (lf 106113677893785))) (node (node (lf 13221798021) (lf 12819226791) (lf 139103322218709) (lf 3539297)) (node (lf 117108257235091) (lf 105015911211163) (lf 8389500973) (lf 117108257235091)) (node (lf 981871590655615122) (lf 141300197695665) (lf 17114816699) (lf 981871590655615122)) (node (lf 12013854883) (lf 1744981) (lf 3375401) (lf 12013854883))) (node (node (lf 9887797112474236461060) (lf 3691421747) (lf 69825498701855) (lf 3375485)) (node (lf 7822230218758660702340) (lf 8389091373) (lf 139654017663150) (lf 7822230218758660702340)) (node (lf 4228128799) (lf 116561924366468) (lf 14093884496544902529118) (lf 4228128799)) (node (lf 810742502000967812) (lf 65426780905495) (lf 3424567) (lf 810742502000967812))) (node (node (lf 5435957257) (lf 3557072917) (lf 1585320401457348640) (lf 94568469331996)) (node (lf 1253401) (lf 69823350956087) (lf 679987) (lf 1253401)) (node (lf 53330676293663) (lf 7315496973) (lf 141304291885280) (lf 53330676293663)) (node (lf 25841543503907) (lf 119311374647448) (lf 3227975) (lf 25841543503907)))) (node (node (node (lf 1089541) (lf 130303739076749) (lf 68725987057749) (lf 3490135)) (node (lf 7748434236364146507923) (lf 9076626847213796245654) (lf 1958055) (lf 1753174)) (node (lf 7969822190145161560200) (lf 140200551833775) (lf 8523849851) (lf 7969822190145161560200)) (node (lf 123708011454621) (lf 14027423888) (lf 3326223) (lf 123708011454621))) (node (node (lf 73733) (lf 3288719405) (lf 139103322218653) (lf 3408241)) (node (lf 86321931657349) (lf 1126004372998078634) (lf 139104127639725) (lf 86321931657349)) (node (lf 88521223397517) (lf 1153027620231119024) (lf 8389501021) (lf 88521223397517)) (node (lf 3557072931) (lf 1531270608053633044) (lf 3506473) (lf 3557072931))) (node (node (lf 112711552868493) (lf 3691405347) (lf 140202833862875) (lf 3473789)) (node (lf 47832447000599) (lf 8389140533) (lf 7315529777) (lf 47832447000599)) (node (lf 12819112095) (lf 4765294601) (lf 14093884494345342271550) (lf 12819112095)) (node (lf 11745419427) (lf 122610110881991) (lf 3359035) (lf 11745419427))) (node (node (lf 14026940557) (lf 101716973625493) (lf 141302345490653) (lf 117658213859356)) (node (lf 1261021641035644936) (lf 69823216672815) (lf 2023603) (lf 1261021641035644936)) (node (lf 53330676293661) (lf 15906513101) (lf 3195139) (lf 53330676293661)) (node (lf 96218878664867) (lf 6376104027) (lf 3457353) (lf 96218878664867)))) (node (node (node (lf 10000343173) (lf 1062944631225090188) (lf 68725718556701) (lf 3318163)) (node (lf 29139004497941) (lf 101717107974297) (lf 1925227) (lf 2080894)) (node (lf 102815008792731) (lf 1581121) (lf 8523833435) (lf 102815008792731)) (node (lf 123708011454609) (lf 5704933395) (lf 3408153) (lf 123708011454609))) (node (node (lf 84122371432581) (lf 4362477585) (lf 139103053652125) (lf 3506545)) (node (lf 117108257235077) (lf 4362559541) (lf 139104127393965) (lf 117108257235077)) (node (lf 121506572181645) (lf 1613893) (lf 1153060609606910172) (lf 121506572181645)) (node (lf 10773132750418740527108) (lf 119311307415701) (lf 3457325) (lf 10773132750418740527108))) (node (node (lf 918828891648401540) (lf 12148170915) (lf 140202699579551) (lf 3383707)) (node (lf 100615582834835) (lf 3557138461) (lf 202317522141232) (lf 100615582834835)) (node (lf 14966579355) (lf 180325276237832) (lf 9445881521099733975230) (lf 14966579355)) (node (lf 2617548809) (lf 9076798002144061571222) (lf 3375425) (lf 2617548809))) (node (node (lf 14027071633) (lf 99517749035156) (lf 9445746397716005191888) (lf 102266124582956)) (node (lf 101715094462613) (lf 106115691405471) (lf 137455463973042) (lf 101715094462613)) (node (lf 87046201075363972919820304) (lf 13758931085) (lf 3350935) (lf 87046201075363972919820304)) (node (lf 129204227498147) (lf 16846135515) (lf 3244363) (lf 129204227498147)))) (node (node (node (lf 11074117765) (lf 12819243183) (lf 139103053766869) (lf 3440993)) (node (lf 46732801155093) (lf 101717040857240) (lf 1941613) (lf 46732801155093)) (node (lf 120409073885339) (lf 141300197744825) (lf 16980599003) (lf 120409073885339)) (node (lf 6644097059) (lf 14698602707) (lf 3522841) (lf 6644097059))) (node (node (lf 1155085) (lf 106114751783085) (lf 1826911) (lf 3252619)) (node (lf 117110136348821) (lf 3959857197) (lf 8523735087) (lf 117110136348821)) (node (lf 990878240020267148) (lf 14295867589) (lf 140754468831452) (lf 990878240020267148)) (node (lf 99517413499013) (lf 972894631594852500) (lf 3506485) (lf 99517413499013))) (node (node (lf 1433759) (lf 12282388627) (lf 1843297) (lf 3539327)) (node (lf 118209782161559) (lf 1564735) (lf 974931) (lf 118209782161559)) (node (lf 8191210140627843104918) (lf 1794253) (lf 141304359002337) (lf 8191210140627843104918)) (node (lf 162730271342600) (lf 123709622509781) (lf 3506497) (lf 162730271342600))) (node (node (lf 10403094675) (lf 11437512784544503578646) (lf 9445746396616225063072) (lf 1474612)) (node (lf 119309428007061) (lf 140200686117047) (lf 7986667575) (lf 119309428007061)) (node (lf 106113677910169) (lf 6510223437) (lf 3514795) (lf 106113677910169)) (node (lf 129205167022243) (lf 14967070875) (lf 3391829) (lf 129205167022243))))) (node (node (node (node (lf 1335429) (lf 97318390292621) (lf 53332555817045) (lf 3359063)) (node (lf 14161207443) (lf 7010591510958326464662) (lf 15839297700) (lf 1523770)) (node (lf 7969822190145161576596) (lf 140200551866551) (lf 2023607) (lf 7969822190145161576596)) (node (lf 123705863938201) (lf 6510223377) (lf 3244303) (lf 123705863938201))) (node (node (lf 7231862348606289805445) (lf 16040583343) (lf 123709890928797) (lf 3342691)) (node (lf 99516339626131) (lf 102816351084699) (lf 7315497005) (lf 99516339626131)) (node (lf 981886983952621714) (lf 141300197695649) (lf 16846250171) (lf 981886983952621714)) (node (lf 801734203301724323) (lf 51132995510293) (lf 3408169) (lf 801734203301724323))) (node (node (lf 95117487743109) (lf 3959857203) (lf 12913153249393756520478) (lf 3391869)) (node (lf 1237015) (lf 8389091357) (lf 7449976913) (lf 1237015)) (node (lf 6375612447) (lf 1630279) (lf 14093884496544902529086) (lf 6375612447)) (node (lf 1368103) (lf 12618104422856248672326) (lf 3473719) (lf 1368103))) (node (node (lf 82209907429036952849055752) (lf 1387137825643986964) (lf 12986944728738600452128) (lf 100066027552796)) (node (lf 18143619768341) (lf 34638576148527) (lf 13651140118577370775602) (lf 18143619768341)) (node (lf 18143888220177) (lf 100344827939109294114897932) (lf 1157564759124213952) (lf 18143888220177)) (node (lf 32438613270563) (lf 123159866687640) (lf 3342663) (lf 32438613270563)))) (node (node (node (lf 2483134469) (lf 792728653582860428) (lf 53332555767837) (lf 3539287)) (node (lf 1220629) (lf 9076653869361651826838) (lf 2023591) (lf 138552827412566)) (node (lf 1269787) (lf 140200551833759) (lf 8389615707) (lf 1269787)) (node (lf 106113677861009) (lf 1728595) (lf 3375377) (lf 106113677861009))) (node (node (lf 1677860873) (lf 4362477613) (lf 139103053717709) (lf 3441009)) (node (lf 99516339658901) (lf 1126004372998078618) (lf 16980484301) (lf 99516339658901)) (node (lf 121506840682651) (lf 1153027620231119008) (lf 1711436586065690716) (lf 121506840682651)) (node (lf 3557138469) (lf 1531274456545656852) (lf 3522857) (lf 3557138469))) (node (node (lf 95118293049477) (lf 3691405331) (lf 140202833862871) (lf 3506557)) (node (lf 47832446984211) (lf 4362444829) (lf 202317522370640) (lf 47832446984211)) (node (lf 14966595743) (lf 5436383241) (lf 141304358887615) (lf 14966595743)) (node (lf 12282290339) (lf 122609976631447) (lf 3391803) (lf 12282290339))) (node (node (lf 10805715081) (lf 101167217918116) (lf 141302345490593) (lf 1277980)) (node (lf 1261025489527685128) (lf 69823216672799) (lf 2056403) (lf 1261025489527685128)) (node (lf 53328528744465) (lf 14027432077) (lf 3227907) (lf 53328528744465)) (node (lf 102816082665643) (lf 104576584825608357357961242) (lf 3490121) (lf 102816082665643)))) (node (node (node (lf 11074084997) (lf 1062946280693858444) (lf 123709890978005) (lf 3342687)) (node (lf 46731190542357) (lf 106115288719513) (lf 15906726059) (lf 46731190542357)) (node (lf 120407194837147) (lf 4362592305) (lf 8523833403) (lf 120407194837147)) (node (lf 1335331) (lf 14430150867) (lf 3424537) (lf 1335331))) (node (node (lf 9664798852) (lf 532529) (lf 9298167940976811344076) (lf 3539313)) (node (lf 117110136316053) (lf 4362559533) (lf 1135037413930401964) (lf 117110136316053)) (node (lf 720662262378037388) (lf 5704884293) (lf 140754468946156) (lf 720662262378037388)) (node (lf 99517413499043) (lf 121510330671253) (lf 3375413) (lf 99517413499043))) (node (node (lf 148437157003280) (lf 12148170899) (lf 1144037465621479582) (lf 3408255)) (node (lf 118207768879251) (lf 8389042221) (lf 202317387923504) (lf 118207768879251)) (node (lf 12819095703) (lf 180325276221448) (lf 9445881521099197104318) (lf 12819095703)) (node (lf 3288637449) (lf 9076770979996205891734) (lf 3408193) (lf 3288637449))) (node (node (lf 14027202705) (lf 101167217803412) (lf 8302034753247350751392) (lf 1409068)) (node (lf 119307817394327) (lf 140200686117051) (lf 2023543) (lf 119307817394327)) (node (lf 88521357631641) (lf 15906611405) (lf 3424517) (lf 88521357631641)) (node (lf 129205167038635) (lf 14832853147) (lf 3342667) (lf 129205167038635)))) (node (node (node (lf 13221601413) (lf 16040468655) (lf 121510733455517) (lf 3473761)) (node (lf 46732801187861) (lf 105565532897432) (lf 8389501035) (lf 46732801187861)) (node (lf 102815008776339) (lf 141300197744817) (lf 16980598971) (lf 102815008776339)) (node (lf 11208532131) (lf 14430134419) (lf 3277083) (lf 11208532131))) (node (node (lf 24740152582149) (lf 106114751766673) (lf 69825498701915) (lf 3449251)) (node (lf 117110136283269) (lf 3959857181) (lf 17114718443) (lf 117110136283269)) (node (lf 990879889489035404) (lf 117111747289221) (lf 2089087) (lf 990879889489035404)) (node (lf 12148121765) (lf 990909030104334484) (lf 3522869) (lf 12148121765))) (node (node (lf 11678236816) (lf 12550824099) (lf 53332690051105) (lf 85772107743256)) (node (lf 118209782145171) (lf 35738356244535) (lf 974899) (lf 118209782145171)) (node (lf 1318945) (lf 1925325) (lf 141304359002305) (lf 1318945)) (node (lf 162730942447624) (lf 119311441764505) (lf 3522881) (lf 162730942447624))) (node (node (lf 12013707411) (lf 11437512780695877238806) (lf 194620672466978) (lf 102266795671606)) (node (lf 119309428072601) (lf 140200686117039) (lf 2089207) (lf 119309428072601)) (node (lf 123705863954585) (lf 6510223437) (lf 3547567) (lf 123705863954585)) (node (lf 1053937981860438178) (lf 14698569883) (lf 3424597) (lf 1053937981860438178))))) (node (node (node (node (lf 1335443) (lf 95119232770189) (lf 68725718605909) (lf 3408215)) (node (lf 12013756563) (lf 9076653869361651925158) (lf 2023663) (lf 1572928)) (node (lf 7969822186296669536392) (lf 140200551866543) (lf 16577650871) (lf 7969822186296669536392)) (node (lf 106113677893777) (lf 123709085556881) (lf 3260687) (lf 106113677893777))) (node (node (lf 1122313) (lf 8781505959783715651750) (lf 139103322218701) (lf 3285391)) (node (lf 117108525670547) (lf 138001260044443) (lf 16980484331) (lf 117108525670547)) (node (lf 1286173) (lf 141300197630113) (lf 16846119099) (lf 1286173)) (node (lf 1351717) (lf 1531274456545771588) (lf 3424553) (lf 1351717))) (node (node (lf 95118293082253) (lf 3557187603) (lf 12913288357382577635358) (lf 3416479)) (node (lf 30238247673875) (lf 4362510381) (lf 7449976881) (lf 30238247673875)) (node (lf 6375596055) (lf 21878194247) (lf 14093884496544902398014) (lf 6375596055)) (node (lf 3691307043) (lf 12618104422856248672278) (lf 3506487) (lf 3691307043))) (node (node (lf 9731940489) (lf 101716973740197) (lf 1585320401457250336) (lf 102265050841116)) (node (lf 13745439023113) (lf 69823216705591) (lf 2056439) (lf 13745439023113)) (node (lf 35736342732825) (lf 14027432133) (lf 141304291655872) (lf 35736342732825)) (node (lf 58827831877675) (lf 123159866671256) (lf 3375433) (lf 58827831877675)))) (node (node (node (lf 78582687194285503361908741) (lf 1062946280693907620) (lf 68725987057693) (lf 3490139)) (node (lf 46730922074131) (lf 9076653868811560468630) (lf 1630375) (lf 1835104)) (node (lf 10404368998033204142098) (lf 7084410014100092207262) (lf 8389615675) (lf 10404368998033204142098)) (node (lf 123705863905425) (lf 5839167571) (lf 3457297) (lf 123705863905425))) (node (node (lf 139273) (lf 401453) (lf 121510330736797) (lf 3457393)) (node (lf 117108525703317) (lf 1126004372998013082) (lf 16980484269) (lf 117108525703317)) (node (lf 121506572230805) (lf 1153027620231053472) (lf 141304224768237) (lf 121506572230805)) (node (lf 3020201989) (lf 119311307530389) (lf 3309867) (lf 3020201989))) (node (node (lf 112710479093893) (lf 12282405043) (lf 140202833862815) (lf 3539325)) (node (lf 47832447049751) (lf 8389140525) (lf 202317522370608) (lf 47832447049751)) (node (lf 10671579287) (lf 180325276237892) (lf 9445881521099734106334) (lf 10671579287)) (node (lf 12282355879) (lf 9076798002144061571270) (lf 3473723) (lf 12282355879))) (node (node (lf 11879456905) (lf 101167217918100) (lf 141302345474265) (lf 139648446742556)) (node (lf 1261025489527668744) (lf 106115691405495) (lf 2056371) (lf 1261025489527668744)) (node (lf 53330676293657) (lf 14832738501) (lf 3252619) (lf 53330676293657)) (node (lf 129204361732267) (lf 14967087323) (lf 3539273) (lf 129204361732267)))) (node (node (node (lf 13221568645) (lf 7449485359) (lf 139103322218715) (lf 3375457)) (node (lf 29138736029701) (lf 106115288703129) (lf 16040943787) (lf 29138736029701)) (node (lf 102814874558611) (lf 4362592289) (lf 17114833147) (lf 102814874558611)) (node (lf 2617548835) (lf 14698586323) (lf 3473689) (lf 2617548835))) (node (node (lf 10201669764) (lf 401425) (lf 8265136760400524181660) (lf 3391859)) (node (lf 99516339626117) (lf 4362559517) (lf 1957999) (lf 99516339626117)) (node (lf 990879889489084564) (lf 5704818693) (lf 140754468946140) (lf 990879889489084564)) (node (lf 11611185315) (lf 990910679573217476) (lf 3391797) (lf 11611185315))) (node (node (lf 1302673) (lf 12550856883) (lf 1144037465621446814) (lf 3441023)) (node (lf 100615985504407) (lf 8389042205) (lf 1007735) (lf 100615985504407)) (node (lf 14966579351) (lf 876635) (lf 9445881518900173848766) (lf 14966579351)) (node (lf 162730942447652) (lf 9076798002144061472918) (lf 3440961) (lf 162730942447652))) (node (node (lf 7674638256168252833928) (lf 1499191) (lf 9445746397716005191840) (lf 139649520484396)) (node (lf 101715094462601) (lf 106115691372719) (lf 8523800663) (lf 101715094462601)) (node (lf 106113677910173) (lf 14832738445) (lf 3449251) (lf 106113677910173)) (node (lf 102816082649251) (lf 14967070931) (lf 3440973) (lf 102816082649251)))) (node (node (node (lf 11074183301) (lf 11745452199) (lf 139103053766813) (lf 3490145)) (node (lf 86321931657363) (lf 1531963) (lf 7315742765) (lf 86321931657363)) (node (lf 120409073901723) (lf 141300197744801) (lf 17114816747) (lf 120409073901723)) (node (lf 11476967587) (lf 14698569875) (lf 3178785) (lf 11476967587))) (node (node (lf 42334217707533) (lf 105564995960976) (lf 69825498701911) (lf 3187075)) (node (lf 6641530511650192507012) (lf 8389091381) (lf 16040943791) (lf 6641530511650192507012)) (node (lf 1302559) (lf 13758931077) (lf 69826975227999) (lf 1302559)) (node (lf 11611185285) (lf 990910679573102740) (lf 3359031) (lf 11611185285))) (node (node (lf 1187857) (lf 12550824083) (lf 53332689952801) (lf 94568200896536)) (node (lf 819742003801809042) (lf 69823350956091) (lf 1007699) (lf 819742003801809042)) (node (lf 18144022470681) (lf 1925339) (lf 141304358772929) (lf 18144022470681)) (node (lf 162730942431240) (lf 123709622493337) (lf 3547567) (lf 162730942431240))) (node (node (lf 14161191059) (lf 11437512784544503480342) (lf 1941701) (lf 1490998)) (node (lf 119309428007049) (lf 140200686117023) (lf 17114783959) (lf 119309428007049)) (node (lf 123708011454623) (lf 794705) (lf 3326221) (lf 123708011454623)) (node (lf 1053944579064422562) (lf 16846119067) (lf 3473749) (lf 1053944579064422562))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a1434ac2b50ce9 0xf1c271827a8d2f 0x33c22082e10d33 0x6240bc805c85c3) (w 0x110615182108313 0x17ca2dbc6470b6d 0x41ac856d0c76 0x15c02c830e8be7)) (q (w 0x1a6e32385fa861f 0x1a7620d842d06c1 0x15b22eec57d0bb9 0x160a2b6c0010ade) (w 0x402a856b0c82 0x1a7e31e85d68adf 0x174c350c6530b7d 0x1a9632386448d47))) (q (q (w 0x854108819f03fd 0x15ee2bd86008d4f 0x18060bf819300b9 0x15ce02a85730b15) (w 0x11c10a458b8bca 0x1aa6201852c8bcb 0x164a355c0bb04e5 0x15f42de46ad8c8e)) (q (w 0x195c31e86088b7b 0x170e31e85c28d5f 0x10c429c46b18cae 0x53c04080de8d67) (w 0x1ade28184f28d6b 0x194235cc51d09e5 0xd0424246518ca6 0x17262be85c88d77)))) (q (q (q (w 0x1af612a80a904dd 0x18aa35fc6510c51 0x191c30c46c18d4a 0x187a322c6450d87) (w 0x1b162ed861f8c42 0x14d2363c4230771 0x10c429b46c98a2e 0x160c32085f08d97)) (q (w 0x1642366c05506b2 0x151a2dfc5bf0ca6 0x1a842d146cf85ce 0x1b4e32886168da3) (w 0x14d236ac4ef0a71 0x1b6628e86d7895e 0x9ba361c6c30bf5 0x1b7612a86db8142))) (q (q (w 0xf4a2d8c6470b61 0x15dc30d46df89fe 0x1b86129826c8aef 0x16e22d9c6310b65) (w 0x52c02e46e38af2 0xa32373c21b0dcb 0xbcc02e428d89d6 0xbec28085508dd3)) (q (w 0x1bb612182648dd7 0x9ca377c1b504d9 0xbbc14446f1836a 0x1bd620584688de7) (w 0x1bde28c851b06c1 0x1ba237cc43f0a8d 0x7c415846e985e2 0x113427f85528df7))))) (q (q (q (q (w 0x17237fc55b0dfb 0x56a380c3070612 0xc0415547038226 0x17c62f883588e0b) (w 0x1c12364c55d0d91 0xc0c156470583da 0x1c1402e87078226 0x13e4173827a8e0b)) (q (w 0x17f631e85fc8e13 0x13842a3470b8c92 0x135c2a4470d89ba 0xfec22a45498a96) (w 0x87402e454b82a6 0x2cc1dd470f80e2 0x1c4e06b805c8e23 0x9b238ac3970779))) (q (q (w 0x1c6614b871784a2 0x1c6e03d83f50245 0x1c7612b82ef0559 0x1c52302c6530c09) (w 0xec41a147158836 0x1c7e1bf83528763 0x1652390c1f50425 0x18842cc469f8d3e)) (q (w 0x1c8e0a781248b33 0x1c9610f81a103fd 0xb960e482e504f1 0x1212393c0510429) (w 0xdcc24247298676 0x1cb602481388e57 0x4f21d5c09b0755 0xc4077472f8306)))) (q (q (q (w 0x1cce19983ac8e63 0x1c8a39ac1690e61 0x117407447238102 0x17ee35685fa8e6f) (w 0x11a2356c37f08d1 0x25439a46c58d8a 0x1cee0de82728e73 0x1a4a2d3c63d0b4d)) (q (w 0x354045473d8a2e 0x15e62bc85a88e7f 0x9ba0a9c1530249 0x160c02a4741816a) (w 0x15f62be859a8b07 0x1ab22cdc63d0b29 0x16562ca863d0c36 0x1d0e11e823b00b9))) (q (q (w 0x1d1606584fb04f5 0xea22d4c6e30b51 0x15ba371c26509c6 0xea23a3c0c9018e) (w 0x102c1d4474989be 0x1d3627883ba8e97 0x88c372474f84e2 0xd4a372c28b0512)) (q (w 0x106c20043538702 0x1d4e24d85388ea3 0xd623aac25104e5 0xe541f243598bea) (w 0x18222fac3bd077e 0x182623185778aee 0x3aa3abc4fd09e5 0x32c0754759818e)))))) (q (q (q (q (q (w 0x18fc2b480008eb7 0x11c0c0813c8ad3 0x1d7e08b81368ebb 0x13523b0c1f10349) (w 0xd7c21a476386fe 0x155c27385548ecb 0xc2c186805c8aab 0xbe417b805c8617)) (q (w 0xc361c783a885ef 0x75e13285a903ad 0xab221cc1270871 0xaa22abc3f307ea) (w 0x852154c2af09de 0xabe29681a70936 0x12122c3c6270b0d 0x13a41eb45a98042))) (q (q (w 0x18fc2cf43d187a2 0x140c24843d78b02 0xf5e1eb80548b03 0xaaa2cfc50307a5) (w 0x95c313c52503ea 0xdd41bb82108c7f 0x95c28282888ecf 0x1dae0f981a48ed3)) (q (w 0xaaa3b6c5250555 0x1744312476f83e2 0x11f6000847d0ae2 0x172a312c0710dcd) (w 0x7cc10745cb8ca6 0x1b9e28284f28ca7 0x1522b5c56b0001 0x32c1e345878b0e)))) (q (q (q (w 0x4bc38d4771871e 0x1bbe12986ee8e37 0x1bc2384c2490e11 0x12ac39046f184a6) (w 0x1d461cb87508e43 0x1c12170c4fb05c1 0x15c4000470584ae 0x3e2ba800e8003)) (q (w 0x1522b8c58500a9 0x163403240558b12 0x1962c780648aeb 0xfb21b2c5f706c9) (w 0x18dc27243ed8c1e 0x139631c84e48b0b 0x18ba2c4c6310bd5 0x18c4032458d8c62))) (q (q (w 0x163e31085ec80cb 0xfb22f5c6210c15 0x191c2e643ed8c42 0x161632385848b9b) (w 0x3a2f4c63d0bd1 0x18f4272400f8c7a 0x16b62ef85ac89cb 0x17c22b5c6410ad5)) (q (w 0x18ec2f145df8c82 0x15630980548bc7 0x22bfc5d10afd 0x841d840018ba2) (w 0x174628d87508763 0x222f6c4fb0ee1 0x48400445f184ba 0x182e12182788bef))))) (q (q (q (q (w 0xef2307c24304f5 0x974158461389e2 0x34408e808a8c43 0xab2068c25f0732) (w 0xef22fbc5270bee 0x1c72317c37506e2 0x17c2318c11b0a4e 0x112420045f184be)) (q (w 0x84231bc5270242 0x1002151c2a3063a 0x189c1b046398a4e 0x1db41b0462784be) (w 0x35c3b4463b83e2 0xbbc14a83290e86 0x190625e84988c7b 0x382323c4ed0771))) (q (q (w 0x9e2040c14f0102 0xb34339475189f2 0xad43334769856e 0xd1a3b4c7690cc6) (w 0x6a40ed458b8b16 0x8ac0ee4771838e 0x18b2115c7470392 0xeb23b9c4d50b4e)) (q (w 0x16fc3844775866e 0x71c3a345bf81d6 0xc438f47778392 0x146c25983608ef3) (w 0x1dee29b853b0a32 0x1df634282b70cd9 0x924384877704f1 0x1ce23bfc2e709f2)))) (q (q (q (w 0x1ce60b4840d0b2a 0x1cc41aa83a508d1 0xe960b7803106fe 0x9ba3c0c37d0d99) (w 0x223c1c255014a 0x14e23c2c0b7014a 0x9d409e84ef0416 0x1e1e377878504de)) (q (w 0x9dc189829d0efa 0x1a1434a86910cf6 0x151213bc6850566 0x72425d82790d62) (w 0xe4c1d4478989f2 0x3a401687468727 0x12bc33a478b81de 0x1e3e39383608f1b))) (q (q (w 0x9ac09e805106c1 0x14643c383230f1e 0x19b2135c5390a36 0x1e3413587878e72) (w 0x19ec2b0868f0cea 0xc40ef426b8d0e 0x13523c9c5a30f23 0x170c32b854708be)) (q (w 0x6a43c5816d0efe 0x1e2427c8793035e 0x164411782490a2a 0x5b403241a98c52) (w 0xd642b8837d005a 0x195c2a3843d0886 0x15d222fc5c50b86 0x1dfc07280e7070a))))))) (q (q (q (q (q (q (w 0x15b422f45718e12 0xa840f281e70002 0x4342b885c10b9a 0x26409e81370076) (w 0x13e40d4808d011e 0x8bc12485150f12 0xce400783648353 0xd641be84090082)) (q (w 0x3243bf85730052 0xf42f9400f8e12 0x3bc2cb8065007e 0x8bc016816d070a) (w 0x1dfc0d7800e807b 0x3e38480c7007a 0x194204861d08d1 0x401d838506b2))) (q (q (w 0x394073813d0efe 0x12e4007808d0132 0x151406381c7087a 0x194438482790a8e) (w 0x1e2427c81a90d42 0x3e11782490a2a 0xf6016816d01dd 0xfe21e84430d99)) (q (w 0x324014858b0e3d 0x17243a287090efe 0x13e401f85470cb6 0xa612485150f12) (w 0x15d4046803b0279 0xb40b68385007a 0xa62c885e70052 0x31421d83e707a5)))) (q (q (q (w 0x1d1438485470d16 0x139c01486a10ca2 0x127c252853909da 0xb04336800f0936) (w 0x13e4124826b045e 0x1a3c2ae86930a2a 0x1a2433086870ac2 0x121422e8732801f)) (q (w 0x12bc2e186570a8e 0x6ac0d8877f0f16 0x17e401e8265034e 0x13e412485910b6a) (w 0xa82014c09b0a2a 0x16bc2ce81e9021e 0x1352020c0550b0e 0xe1401e85970b1a))) (q (q (w 0xaf40204055846e 0x32406385150492 0x13e430581c70e12 0x342f94041887a) (w 0x16dc032826506c6 0xf402a85930b2e 0xb411b816d070a 0x71c21e84b90082)) (q (w 0x182c2a38545018e 0x1a842e586510e12 0x1e2427c86750052 0xaec04d82490a2a) (w 0x1584349868f001e 0x198434486870aba 0x146c2568360801b 0x14dc29d800f8a32))))) (q (q (q (q (w 0x10615d867a8053 0xa202ac73d0a6d 0x157429b400d801a 0x3417386930e7a) (w 0x3634282770d0e 0x1962f687370751 0x1c7c0b081c90b15 0xf4018873103b6)) (q (w 0x16e42cc858f0af2 0x31e04d82650b76 0x192072c5e90c59 0x16ec30285990af6) (w 0x196065838f0b6a 0x1be2006c00d0d21 0xdec01f40e789ee 0x12dc267403f8702))) (q (q (w 0x166c1d2410f8b1a 0x176c30f85d70bd2 0x6be28a80e68353 0x79604a840d0751) (w 0xc620f3c61f0c65 0x6a611a816f0352 0x7a628a82df01cd 0x9ae25684a706c1)) (q (w 0x9de0e280c5051d 0xcc419682f90e85 0x49409c80c08673 0x7fc11f800700ae) (w 0xdcc10982150432 0x146c24283610042 0x12bc13985390a32 0x156c3474363837a)))) (q (q (q (w 0x129c29c43658d26 0x254398437b8a32 0xd8c34a438182ce 0xd8e189824f0d0a) (w 0x8fa1d2c6bf099d 0x1a2a02dc05b00ae 0xd8c33f445d89ee 0x117e0de826c86c7)) (q (w 0x1e1224fc24f0522 0x1fc27944a58372 0x7c12784a50182 0x93c136826f0a0a) (w 0xbdc391872c894b 0x1e140ce82870516 0x16aa267c291049e 0xdfc0ec84690c3e))) (q (q (w 0x1e414581c50062 0x19b40608169081a 0x146428d8361099e 0x19d411784a509ce) (w 0x1a3c0d3801f093e 0xa442b0826f04da 0x198434483630d0e 0x766014867f049e)) (q (w 0x12bc1b1c2bb0ce9 0xba42a3449f8cf6 0x127e24f853885d3 0x1296145831b051d) (w 0x133e1c884050751 0x15b607480c50949 0x16e42b8c5790f21 0x1ec061457584ca)))))) (q (q (q (q (q (w 0xdcc19f813d0272 0x19b42ba81a7090a 0x1a2433d809b02d2 0x16642b645758cc2) (w 0x9940eb85bb038a 0xa240a7813883af 0xc7419187430cda 0x19d41b982150e72)) (q (w 0x53e0d381ad090a 0x53c04d857503ad 0x53e34486610cf6 0x4f409c807b0011) (w 0x1c9c02881bf036e 0x15b615e866c83af 0x8a4117867503ae 0x146c2978361029e))) (q (q (w 0x127c27784e70a32 0x1a1c2b0868f048a 0x53e33f867b0566 0x15c20ebc77b0ce9) (w 0xa224fc5b9035a 0x3434281d9029e 0x146429c400d8d22 0x76622d83e6829f)) (q (w 0xba628a844305d1 0x151a0b9c3d702e5 0x14e20a2c143028a 0x93c14e43d7895e) (w 0x9ba297c27304ea 0x118a2b8c24f0522 0x2dc0044575880a 0x161e25784848af3)))) (q (q (q (w 0x1676127829104d9 0x16be17682eb0b05 0xb6016816501dd 0x7720b2c27703b9) (w 0x6ca0cbc1df032e 0x1ddc13d41b38b42 0x1ccc242427784f2 0x89a295c49b0a56)) (q (w 0x1284296422783d6 0x12e42a244118822 0x58406480ec8943 0x58617382a081db) (w 0x5822d0c2e70a89 0x73414341618492 0x17160e082748b83 0x9d412a82530af1))) (q (q (w 0x6ca2e5c1bd04da 0x92417241b38ad2 0x15a60a080ea85cb 0x17922e6c01d0685) (w 0x95427945e5847a 0x1ac43a2439f873e 0x6be1738249035e 0x17ce1c2816d0de9)) (q (w 0x182e12a82530011 0x9ca30ec5890bfd 0x15e4332462d814a 0x94c0e080088c67) (w 0x9bc13a866584aa 0x17ee2fd80ea8d63 0xeb426783350d99 0x13dc21f85428d7f))))) (q (q (q (q (w 0x19cc2e586668deb 0xb2c16782d10cf2 0x19ce2cd861a8b97 0x15aa304c6090bd9) (w 0x22125c24b049a 0x692126c25904b6 0xa4c14546f983f6 0x73c389471f849e)) (q (w 0xbdc389c2870512 0x13842a24727852a 0x38604180e08e5b 0x7f2379c2570de5) (w 0x45c15647338342 0x9743b7473784be 0x1cce10f87328edf 0x172a2ecc58d0bb1))) (q (q (w 0xd0400445cb8572 0xef424185388eff 0x31421d859e8f17 0x954129877e8f27) (w 0x223a7c2710e9e 0x13523cac1b7037e 0xc620f3c46903ce 0x5ac0f346a38d46)) (q (w 0x1e420f3c40d06fe 0x1a6c3034797845e 0x1e6e0b783188f33 0x1e761e384df01cd) (w 0x32c3a284e3078d 0x1e061c2878089c7 0x41a3cfc41b0771 0x1e8605983bb002e)))) (q (q (q (w 0xeda3d1c5130d99 0x14443d147a5872a 0x1b0e36183a68f47 0x166c077826303bd) (w 0x195c3ce42638b4e 0x170e2e385c30bd6 0x119a131c2630c35 0x73414745c786fe)) (q (w 0xf123cec2590a0a 0x191423043c58aee 0x18741aa46458a5a 0x1b323d3c3ad0c3b) (w 0x11823d4c4bb0972 0x92c13e43c5878a 0x135407283548f57 0x23c04c856a81cb))) (q (q (w 0x774368827e8ad7 0xe961d2854484ff 0x1b462a386d308c5 0x71e0e481c70add) (w 0x1722b7c43306c1 0x107c2b747ad82ee 0x1eb60c387ac8adf 0x1ebe26082fd0aa1)) (q (w 0x1eba393c5050e4d 0xdfc23047af89fa 0x1ece3a4852c8f63 0x1b6e12a82970db5) (w 0x1caa370c1b90dc1 0x88c0d2472b86f2 0xa3414242238442 0xa363618460850b)))))))) (q (q (q (q (q (q (q (w 0x422361c4130619 0x4223dac1050026 0x7341454109806a 0x14842a947b784b2) (w 0xf6c36347b98896 0x14b426584608d8f 0x195432c86a50c3e 0x132426386448997)) (q (w 0x142c21f84cb0dea 0x132624a81fc898f 0xab2265c22103f9 0x1bd23ddc51d04a2) (w 0x195c2968461098a 0x10fc28586490c36 0x1b0429644c58816 0x1b061d084f28caf))) (q (q (w 0xa1a37ac0210685 0xf3a3dec28b02aa 0x10cc29d47bf89e2 0x1aa635286a88f83) (w 0x14d230ec61d074d 0x95c14347c3894e 0x2e4004428785de 0x1f1e25782148f8b)) (q (w 0xac23e4c0a70cd9 0xc1af85f70996 0x486090825f000e 0xbc4158819f03f9) (w 0x1a241ca868a8997 0x1f2e1b3838a8bef 0xd23e6c5d70631 0x1f3e082810700da)))) (q (q (q (w 0x14d234fc69f01d1 0x7d415847d18956 0x194e0db86528fa7 0x1902068c0a301a1) (w 0xe7431b46418a3e 0x18b612a862c8c6f 0x48237cc25d0df1 0x12a432941218a4e)) (q (w 0x18ee12e863a8ca7 0x1a62271c4fb09c5 0x90c063469989f6 0x1b1e1ca86c6818f) (w 0x1b4231cc11b0c71 0x1f56207816b087e 0x1d7e05081850ebd 0xab23b6c4950ed9))) (q (q (w 0x18823ebc5270236 0x1a6c37146218a4a 0x1a6c35287b28dc7 0x77e2d681de8f67) (w 0x149417881f90555 0x1f660dc827285e3 0x18823edc11b0271 0xd0430947dd83f6)) (q (w 0x15621580548fbf 0xea23f0c08f0725 0x17c437d47e38136 0x14e237dc11b0a4e) (w 0x9ba3f2c4af0a36 0xd743b247e784a2 0x1d4617387508ecb 0x9ca017c02f06a5))))) (q (q (q (q (w 0xdd429b43538daa 0x12c41b046d58a6a 0x1fae1b583888fd3 0x1fb625984ab06c1) (w 0x88c112820b0931 0x14940a887050622 0xd8437487010c42 0x1bec12e8051008e)) (q (w 0x1fa2111c1f1000a 0x142c07342258952 0x6dc25887288c43 0x42c14080808963) (w 0x86c02e806f0206 0x84a037c1510c4a 0x1b2a10dc1b7044a 0x88c31d42818a3a))) (q (q (w 0x86c00286fb00a2 0x86e00286fb03e2 0x130a111c09b0cc1 0x1d9c21a421d843a) (w 0x1c07980c28c4b 0x107c1b0463b800a 0x1c0612487508df7 0x1d52394c4810779)) (q (w 0xa4c1374751837a 0x176426947e9849e 0x1fbe0d081d08bb3 0x171a3f8c70b0a59) (w 0x5bc11a803104c6 0x1fce05687e884c7 0x1ac2265c4cb0559 0x176418c47f58646)))) (q (q (q (w 0x170e21f85c28bb3 0x1a4433682810d09 0xa0616582c90566 0x1a2433684310d21) (w 0x150429f85d88fef 0x8d40b7826306fe 0xee4010824c84c7 0x26c2fd87e28a7f)) (q (w 0x98c347454189b6 0x10ac164866c84c7 0xf5a131c2630d22 0x1a1433a85d98a3a) (w 0x98c2fdc2b3058e 0x1fe619d836084c7 0x98c34847fb8a36 0x1dc38242638596))) (q (q (w 0x83410a82a706d6 0x7c00987430ffb 0x4e403d81130012 0x102c347818b027a) (w 0xd84028821b0806 0x1ffe177863f0c62 0x2400f80130ff9 0x10a409e813900f6)) (q (w 0xd84028821b0316 0x4e177863f0c62 0x16f432482af04c9 0x1a3c3a586030bfa) (w 0x136c26b84dd0026 0x18c41b080510136 0x19fc3ff82ef0c7e 0x594075401389f2)))))) (q (q (q (q (q (w 0x1d2c301857d0b5a 0x59604d84db09ea 0x10a409c81130e85 0x592157c0510316) (w 0x8a4157868f0062 0x18c431f83610026 0x19b433a82ef04ae 0xafc16b82d50d0a)) (q (w 0x13e433f82630d0e 0x174034813c8027 0xa1c147863b0642 0x10cc3a1873303fa) (w 0x1c74318811306c2 0x95c28e82ab0432 0x15f439a406985de 0x1a433681e50c06))) (q (q (w 0x26c13084db09ea 0x1a1c34480130d22 0x1a627c867f04c6 0x15ec3f1840306f5) (w 0x19d40d682650b76 0x137417780690c7e 0x19fc131868709b6 0x4c348809b09f2)) (q (w 0x1eb433640698d12 0x1a24201840d001a 0xdfc30e41658476 0x12bc24283330062) (w 0x180c2de8265034e 0xaec33a81650fc6 0x136c26e80690d0a 0x26c131868701c6)))) (q (q (q (w 0x1a634480130d22 0xd840b2c5190fa1 0x7f63bd8427082e 0x127c13242878ac2) (w 0x1a3c1438675035a 0x1a1c26e822900d2 0x4c348809b04c6 0x8bc24f40698d12)) (q (w 0x1374143c1ad04ca 0x7f433a42af8136 0x1a1c2b082af0643 0xabe009869104c6) (w 0x3740c383250dc9 0x13bc28e8009001a 0x12141eb81bf036e 0x100c199877b095e))) (q (q (w 0x7943f183ab0cda 0x13d413285bb0af6 0x1a2c07184db09ba 0x26c27c867f09ee) (w 0x4c34882af0d1e 0x79613186870d12 0xabe00e872b0685 0x69c2578485042a)) (q (w 0x1a24009869103ca 0xa1c33a401380d2 0x1374344809b0026 0x1a61cd86388027) (w 0x19d20f2c4030a71 0x29c00484b105aa 0xef416b866d0172 0xb5c33642878676))))) (q (q (q (q (w 0xd84143842f0757 0x147429285270d22 0x19fc27a825709e6 0x4c1d185f709f2) (w 0x166439a428789ee 0x99405385bb0cda 0x23400f81a70012 0xcec25883bd090a)) (q (w 0xf5c1bd851b06c2 0x17dc1b184dd095e 0x1a1427b80130746 0x1bdc299449f850e) (w 0x15843d2833b08fe 0x4c24f868f07b6 0x13dc34582630d0e 0x98c15e87f684c7))) (q (q (w 0x1a1400983a30d22 0xc7c1444013850e 0xafc0094263864a 0xee2009c2870d0a) (w 0x1a2143c3b70042 0x12ac25983610892 0x19d4336842b0a72 0x1a1428e82c70592)) (q (w 0x135e15e8684893f 0x49226ec54b07a5 0x18c609a813d07ea 0x18ee291825d0ead) (w 0xfae23483eb088d 0x742223c25f0011 0x4c349419d833a 0xb243fb85fa8e3b)))) (q (q (q (w 0x1cd61d187338a52 0xd423abc25709e5 0x148c3ab47ad8b16 0xd840fa86408eaf) (w 0x1a14219841f095e 0xacc2fd866d0cea 0xb2c34882c9058e 0x1f4638e86870c83)) (q (w 0xd823f1c41706c1 0x1ff629b86d50836 0x148c3ffc2bf0d09 0x9aa401c6931003) (w 0xb4c33a48058836 0x1b243fe866d0956 0x1a4c2ae85170d96 0x12a42f247fd8026))) (q (q (w 0x10bc20e803906c2 0x6fc02685f5004a 0x1cdc00483410172 0x1a1433a82f50436) (w 0xb5c15f82d50cda 0x1a44009869301c6 0x20043e886890ffa 0x1ff434880130d26)) (q (w 0x19b201cc7d10d12 0x9ac33a841f05a6 0x157429b86c90dae 0x148c3ff86908bcb) (w 0xf4434545f58a2e 0x11841a283c30876 0x162430d837f0ef2 0x15042ff85fd018a))))))) (q (q (q (q (q (q (w 0x1794348840b0e96 0x26c2fa83e70062 0x1a4c34780390746 0x1f4400980e309b6) (w 0xf0e2ae86ca8073 0x17921f3c1a703b5 0x1a4c34885418a2e 0x14fc3d240138026)) (q (w 0x108c1ca83db09e6 0x4e00987d08a7f 0x108423d838700b9 0x174024813c8bcb) (w 0x2e412643af875e 0x17941d784f3077a 0x1fe41d584210316 0x154c25e844f06c2))) (q (q (w 0x1ee434486eb0f5e 0x13d427d867f05f6 0x13ca1d7c8010abe 0xbec17f80df0106) (w 0x113436f855f0dfa 0x10843d2408387b6 0x147c29083610ff2 0x1a2c2fb83db0106)) (q (w 0x38c27a8689075e 0xe1c1f1847a8107 0x180402e83610852 0xb5c3d784bd0cda) (w 0x1ee42a98551089e 0x157c07184f50dfa 0x1002041c0830746 0xbd43ff40df8736)))) (q (q (q (w 0x4c4008083075f 0x4e3e880390e3a 0x121201cc39d09e5 0xaf43344083894e) (w 0xacc33344018d02 0x1f12200c4010592 0x1d743824421814e 0x19d436c86848bcb)) (q (w 0x1a1c2b382c70566 0x1806057866c8beb 0x17d4333c2cb0d21 0xacc24f46698d0e) (w 0x199c34984f70d16 0x19fa24fc6870cd2 0xc2c389466989f2 0x1a06019810a8617))) (q (q (w 0xacc33a85e50d09 0x161c33a45e5858e 0x1a1c320849e8d93 0x2ac04f8008893f) (w 0x1b2e0c0805c8c83 0x1bca36cc56f0cd9 0x5ec02e46df81b6 0x73c3da86eb831a)) (q (w 0xa541448285049a 0x11541fc84f28de7 0x734004839d07a6 0xc7c3da824d0516) (w 0x1a2c06d86f305f2 0x13e433f829509ee 0x127c00986610d26 0x4408043f989ea))))) (q (q (q (q (w 0x103433680ab027a 0x4409a46fd8806 0x23404e81010cda 0x118430c869b0752) (w 0x127c14a84db0dfa 0x19fc27b868b01b6 0x1bac009866109f2 0x123c1ec843b0a96)) (q (w 0xa14278824d039e 0x127c14a84f50512 0x19fc27b868b01b6 0x4c330869309f2) (w 0x7c24240118d1e 0x9ac01981010042 0x11861cd839d0012 0x13cc1ec851b08a9))) (q (q (w 0xa2c24781cd08c2 0x1fac242428b81b6 0x8400c801f00ee 0xa2c12680330202) (w 0xbe417b831f063a 0xa5427a837f0022 0x13e433f80db093e 0xfe41ee86890d1e)) (q (w 0x198434984f70d16 0x1a42008c5630026 0x1a140088561057e 0x19fc34582950dbe) (w 0x13d434984f909ee 0x460098661093e 0xd424080670429 0xd82145c1030776)))) (q (q (q (w 0x2217cc4b10ca6 0x1212145c28b0146 0x11861a083f9837e 0x114411282f90516) (w 0x1ffa145c3dd07a6 0xbe61a080090c76 0xa2c06a80f30776 0x17dc192832309ea)) (q (w 0x13ec345868907ba 0xb5433a82950cfe 0x157434880130cc2 0x22145c49f0022) (w 0x1a9c0f882a70e6e 0x1d941fa82250c4a 0x164033875d026a 0x1a1201ac103006a))) (q (q (w 0x27c00482bf0436 0xe8c0098661006a 0xfd411240358d22 0x152e10a8135027a) (w 0xd40df804d0156 0xc8c2af82d50cea 0x4c33083250636 0x1a4414582d70cda)) (q (w 0xd624f80110aba 0x17426081cb044d 0x89e10d8631008e 0x46c312c36f0869) (w 0x4d409e8631004a 0x89c00481bf009a 0x3cc07b82d50cea 0x157c01a80d901aa)))))) (q (q (q (q (q (w 0x1a2c192831b0646 0x198414a867f09f6 0xb5c33683a30026 0x442ae86910516) (w 0x148c39b4035893e 0xb5c33687ff01e7 0x454112878e81ef 0x6dc113845302b6)) (q (w 0x1342a5415b8ca6 0x3dc0ad8009037e 0x3e407d82d50cea 0xc9418d8323006a) (w 0xa5433f84fb0d16 0xb5c33680130cc2 0x127c008855d0d22 0x19d43a18328806b))) (q (q (w 0x1bcc06b80f785aa 0x19fc27a849f05f6 0x3e6009866109f6 0x13c412683410775) (w 0x1bcc0c680f10616 0x198427a80f905f6 0xd42ae86910026 0x4424f84fb0cfe)) (q (w 0x9342e0800881e3 0x127c31e87fe81f3 0x13ec33f80130cc2 0xa120adc2d50cea) (w 0x5ec07a805d039e 0x3c40ad80f5831a 0x1a2c27d867f05f6 0x157434880130cc2)))) (q (q (q (w 0x1a2401a849f0022 0xeec06a82f881e3 0x19841ca83dd020a 0x2bc1d5415b8026) (w 0xd4009866102b6 0x127c008855d0d22 0x89e0c183aa82b7 0x4c33080f102b6)) (q (w 0x127c008855d0d22 0x130424840f18d12 0xd24185805d0506 0xeaa0adc0d70066) (w 0x3e40ad810b0156 0x198427a86f301a6 0x13ec33f82fb0026 0x19d207cc49f0d16))) (q (q (w 0xf8407c415b8e86 0xbd434240f98746 0x1c0a141c2bf01ee 0x19b417a80f708a6) (w 0x127c15f82d70d0a 0x3dc06c828281ef 0xd4009866101f2 0x157c2ae869101e2)) (q (w 0x1984113849f0022 0x442ae86910026 0xaec3424011893e 0xa5419c86750dbe) (w 0x127c00884f90cfe 0x1a4c27b868b09ea 0x1bca01ac0130cc2 0xa540c682f701ea))))) (q (q (q (q (w 0x19fc34580db006a 0x13d434984f909ee 0x15040098661093e 0x15bc29b4035893e) (w 0x1b7c3ff40f18cda 0x13dc33f868b052a 0x198424f84f509f2 0x3d601a86910026)) (q (w 0x148c3a184530aa5 0xafc16a86850cea 0x127c008832e81ef 0x3de01a869101ee) (w 0xa5433f84fb0d16 0x1a4c24f80130cc2 0x3e627a801101ea 0x3e401a83af0d21))) (q (q (w 0x3e607a8693093e 0x19fc00882fb0659 0x1a4c07c868b09f6 0x127a07cc49f01ea) (w 0x3d434980f901ee 0x127c1d784f50022 0x3d434980350d22 0x3e6162868481ef)) (q (w 0x1bac33687af0a46 0x3d434980f70306 0x198424f80350d22 0x1c42008c0110026) (w 0x1e8400440138682 0x22a01ac0db07ba 0x117434940f5822e 0x1e2c1bd87fa81ef)))) (q (q (q (w 0x37426e808a844f 0x19d2045c25b073a 0x159c36b4283858e 0xa2e2fa867a850b) (w 0x14140e78301051d 0xbe6159867a858b 0xacc34242fb8d0e 0x1a1c14586668617)) (q (w 0x45c09a428b8cf6 0x1c140048181008e 0x142c3ea43ab8436 0x117628e8534875f) (w 0xb4415b86910d0a 0x159c11a81e70936 0x220f3c68f0d0e 0x9bc24fc0a10162))) (q (q (w 0x36c38f81cd09bb 0x93c28283a307c2 0x1d0434444f78526 0xa2c149824f09ee) (w 0x58e0b184628517 0x13de25385670a69 0x1eda027c04f0279 0x159c29b45418a0a)) (q (w 0x103404e830c8a97 0x17d624f87e88b83 0x19e231dc41f026d 0x13dc2b744018802) (w 0x1241b046538a3a 0xe6c329813d06f6 0xc0402e851d09e6 0x194e28e87070a0e))))))))) (q (q (q (q (q (q (q (q (w 0x68614781a10555 0x15d233cc1750d95 0x10fc1e34575887a 0x41403686e48d97) (w 0x141c06d810700db 0x100615b84008dcb 0xcc00486530f39 0xb1402e81810206)) (q (w 0x1c1c28380db0116 0x22045c2570a3a 0x1102081c0db0a82 0x12ac02682b100de) (w 0x15bc33a863f03ea 0x147412b85e5058e 0x1bc1d5828280df 0x19ec145851d0116))) (q (q (w 0x1bc17d868480df 0x22e164867a80df 0xb1c33a821b0615 0x1bc055809f0012) (w 0x199c33d808b0cda 0xff41d0406f8cf6 0x40c27982b10303 0x9b40038005033e)) (q (w 0x93c28285f50a3a 0x150424f41038526 0xa4c12780db0dca 0xb6c3108690858b) (w 0x31434282890206 0x181432883c703d2 0x10341c784630c2e 0x1a243f9866d02d6)))) (q (q (q (w 0x10fc149824f0a0a 0xa4c3a082c50d16 0x1be145806f049e 0x2bc21886470a95) (w 0x1a3c03786868207 0x14d43b6856e80df 0x34c08342898a6e 0x1bc34941078142)) (q (w 0x3d61ce80f480df 0x88402980570621 0x4dc15682b106ee 0x1a1408b851d026a) (w 0x19d416782b50d22 0xfd431242218012 0x13409e8135004a 0x7040dc8220804b))) (q (q (w 0x3f407d873b04e6 0x92145c06f0532 0x1a1415a8675050a 0x13bc12882670c16) (w 0x3fc07e80fb0516 0x22012c06f0532 0x3fe0e080fd8372 0x4f429c837900a5)) (q (w 0xfe01f834e84cf 0x1ae2012c0250d0d 0x13bc142428b84a2 0x46c31d42998e76) (w 0x52e0a5831085f7 0xdde28584110f51 0x14642b785670ef5 0x19ec1638675050a))))) (q (q (q (q (w 0x1a1c142c67b0cce 0x3d606a80f48743 0x1a521d5c0ad0d61 0x94430586850376) (w 0x941d583a0878f 0x3d612f80f4804b 0xef21d0c51d0a95 0x13b428d83ab8ff2)) (q (w 0x10c4220c54b06f6 0x19ea2f2c025015e 0xae434242818502 0x19d4302c7510beb) (w 0xa0430bc691059e 0x942f28565015e 0x1bc33f40258d0e 0x10dc2b386d48503))) (q (q (w 0x79e0f386888acb 0x13722f2c0250cda 0x146427b462184a2 0x22c05a84410d3a) (w 0x13de2f280250cda 0x13dc34583af0d21 0xf74336867f05c6 0x1a1c03780250bca)) (q (w 0x27c07a40258d1e 0xebe27587be81eb 0x9ca27bc2830cf5 0x3d412885e581fe) (w 0xa6434b40f5815a 0x2214cc0ad01ea 0xa6414246258376 0x3d607a85f48533)))) (q (q (q (w 0x19d43aa821b0c49 0x189615c82cf0d0a 0xa1414c80f50d21 0x15c02981348533) (w 0x45c39b83110296 0x129c24c800903f2 0x10cc2b781b90382 0x9443a8854b04e6)) (q (w 0x15243428509096e 0x14e21f81e901ce 0x8b418c815d0441 0x6e40de81c10cea) (w 0x5c423141e9878e 0x152c0058403038e 0x904277860b04f2 0x1a6406681e904e6))) (q (q (w 0x17242f5861f05c2 0x14c32d86590bba 0xa04345843f05c6 0x1bc14c8285015a) (w 0x1be3a8867480a7 0xa1405680530c2d 0x8d418c40538cda 0x14e0f38052819b)) (q (w 0x1a1a0b8c72d04f1 0x1c841b0405380a6 0x107c219804d037e 0xd820f3c51d07ae) (w 0x7a612f81170fa6 0x4d409b80510df5 0xac40fa81ed0296 0x27c12f81170e6e)))))) (q (q (q (q (q (w 0x6d4004414b8a3a 0x48e0a881228443 0x13cc15582b10736 0x944310826d033e) (w 0x2441c941518a3a 0x1ea43d18544845b 0x54400386208483 0xbe1a2802e82a3)) (q (w 0x151a142c56708b9 0x40c33642998f26 0x199c02980250592 0x4c30586b685c3) (w 0xee434e85190027 0xc421c9c395016a 0xe4c33d431180b2 0xe4e029802505c2))) (q (q (w 0x19ec16880f50cd9 0x3d61c982e10d22 0x9e406781c90f01 0x1194249851304f6) (w 0x100c34e80e70e1a 0x1a8430f854b0ca2 0x147406685d30bb6 0x19b40b5843f05c6)) (q (w 0x19b415b86850206 0x14c012868b0206 0x1812012c28101ea 0x19ec1678675016a) (w 0x14c17080250d22 0x14e12e86b8804b 0x33e15581230561 0xeea07ac4ab0509)))) (q (q (q (w 0x9434341038902 0x48e21f87b0804b 0x1a3a0b5c25f09e5 0x110c0b14025804a) (w 0x9e6046827482c7 0x172a140c4030245 0xe5c3cf42858fce 0xe4e0f3800885c3)) (q (w 0xeaa1dcc0b10b89 0xeae27685270a4a 0x221ddc0250d25 0x79c219841f03d2) (w 0x1a1410d851d0bf6 0xb1c33686750566 0x1b8a0f3c6670592 0x12cc29c41e98b6e))) (q (q (w 0x110c3d443c78866 0x10241be84688887 0x11962ab843686fb 0x83a240c41f0fb5) (w 0x1192259c4ab03ea 0x151a232c5370daa 0x14da221c5450886 0x12b429c45138a3a)) (q (w 0x15260f386868a8f 0x322dbc3bb0cc1 0x152433d45318a62 0x1a620f80688b8b) (w 0x5963bd81650add 0x402181e30405 0xd6424d80990afe 0x14443f085350752))))) (q (q (q (q (w 0x904221850909be 0x8c40b18469070a 0x1a6c2d885d30ca2 0x187c1be85750baa) (w 0x1a12000c16f0bb6 0x100c2898043856a 0x49c0b783190002 0x159c0b286750462)) (q (w 0x5bc06640018b6e 0x151403187a8819b 0x15d40b1846906fa 0x166c30f874901de) (w 0x17542eb85db0d36 0x16dc04a816f019a 0x18e000866d081a 0x18c32c861f0d59))) (q (q (w 0x19b420685b702de 0x15bc2b240018002 0x14743dd854b07ea 0x19fc34286750c7e) (w 0xb7c17182db0b8a 0x159c14440638002 0x93c28e82cd0cda 0xb6c2e2867f0d0a)) (q (w 0x18c00082df05c6 0x3bc1a683ac8003 0x17542eb869b0b36 0x1b1418c406388d2) (w 0x1f320b1c239070a 0x5bc01e82330b36 0x16c1ba8214807b 0x5962ab871b086e)))) (q (q (q (w 0x176c30f816f00c5 0x78e0e0827280c7 0xc62000c0010d1d 0x10cc2a342318d3e) (w 0x10f420884428467 0x1b440b186510d4a 0x142c20585d30baa 0x5bc11a86910f36)) (q (w 0x58e1dd80010cc2 0x93c11cc7850e75 0x19d433f86850436 0x90616f82e30cda) (w 0x90612082d10d21 0x58c12082cf0d21 0x62a480010cf6 0xf4a0b1c21b0f09))) (q (q (w 0x197a06ec39d01ba 0xb3c2e5828502c6 0x1c32120c2d10cba 0xe8c000434d8d5e) (w 0x1e6a000c53d0626 0x19b20eac1d500c6 0x1a141acc67502c6 0x14f418985b686fb)) (q (w 0xc4c1be852e870b 0xeec16782d105be 0x40d383130a7a 0xf4e3c2866c86fb) (w 0x164c34d852b0f65 0x14bc04681d501de 0x5bc20581a70626 0x14f41dd838506fa))))))) (q (q (q (q (q (q (w 0x152433d80010626 0x640b241d58626 0x152c3b781630012 0x1eec03d851d0746) (w 0x152a0b1c25104e6 0x19d4166866d025e 0x1eec28e831302c6 0x1a440d3825104e6)) (q (w 0x14f400081d505b6 0x84a0b1c2df0d0a 0x107c2b787ed03e6 0x18c06641338266) (w 0x18c20183a080c7 0x754348852f011a 0xc4c29e83bb034e 0x5960008163070a))) (q (q (w 0x194434285150885 0x10240b280cd0ba6 0x23401e8063080a 0xe141dd81a70a5e) (w 0x14f4189800102c6 0x618985490cf6 0x69c13c403d8d1e 0x33637784dc80c7)) (q (w 0x4f20b1c1bb0441 0xcc03b41658852 0x59c04a82308067 0x2c4110866283ab) (w 0x1fa43f986dd04da 0x93c16882cf0482 0x1a141ac875083e7 0x8c633d82218cea)))) (q (q (q (w 0x90609e804d0011 0xae4118c2d10461 0xb2c3488279859e 0x1340b2437d8d22) (w 0x7d4004818906c2 0x1f5c155873703da 0x13c1b041658436 0x7dc0fc86410012)) (q (w 0x7e607f8716809f 0x19d433d82930199 0x198412b82c9059a 0x1c14320875c870b) (w 0x1fcc33d82830436 0x198428e866d0856 0xa0e1c2837d007a 0x37210fc21f0fdd))) (q (q (w 0x4430740dd8a0e 0xfd620f87e48743 0x1b7a202c5010ead 0x49c200440d852a) (w 0x41e14981068803 0x68201ac3950069 0xbac3c441a184b2 0xa2628e828884b3)) (q (w 0x10321e1c5170785 0x6dc2c3440d8a0e 0x10061898400887b 0x1a12221c5070a7d) (w 0xe161c28469856e 0x1004149824f0199 0xbe2066c1270ed2 0x1984342866d0fe6))))) (q (q (q (q (w 0x19ea141c283070a 0x33a1c2c66d0fe6 0x28424f841703e2 0x94428e873b07ae) (w 0xfb61c883ec8143 0x198433d80a10ce9 0xb34093803d06fa 0xe407f40a18592)) (q (w 0x7240b844018a06 0x5c632886a10976 0x99a050c0a108d1 0x6c10581130622) (w 0x14e409e8273026e 0x72628e8251015a 0x594027819f0991 0xaac29c82fb04e6))) (q (q (w 0x9443af80ad0392 0x13e21581850a3a 0x86c0b2c6410481 0x10ac02784f70296) (w 0xc4c330866d030a 0x514270827a809f 0x14f402741418282 0x284141803d06fa)) (q (w 0x82c0a78360809f 0x1440b2862d0232 0x2b409e81370de2 0x1a1434b82b30cf6) (w 0x198433681850856 0x13c050837d007a 0xa4c0f98690809f 0x13e4008867b0cfe)))) (q (q (q (w 0x332050c661009e 0x1fcc07b838502a2 0x4427a853d0526 0x19fc0508661009e) (w 0x4433d804f09f2 0xdec1b0404f809e 0x147421587d70466 0x33604481808143)) (q (w 0x141412783a309e6 0x5161be87bb0a3a 0x9ac2d4414b85b6 0x9cc1ce839b0182) (w 0xe8c05084010516 0x1474282824f01c6 0x13c1be814b0143 0xb7c34282db007a))) (q (q (w 0x9ac22480688183 0x175c2cd83808297 0x8d40a7c1670632 0xf8c23a4151809e) (w 0xa2c24083f700d6 0x10ac0c4853904d6 0xc0402e81510cda 0x38c1d181450606)) (q (w 0x1414060803d009e 0x14e20a2c37d0a3a 0x53c336842b0296 0x13c28e81450297) (w 0x30401e823506fa 0x53e1a48490828b 0x14ba0b2c14508d1 0x1cc43c8808d034e)))))) (q (q (q (q (q (w 0xc642eb859b0b4e 0x19b4215800d02ba 0xe8c189814502ca 0x8d41be852901c6) (w 0x306060803d009e 0x2842b3828908c9 0xb6c16f86850a3a 0xdf402783a30626)) (q (w 0x30429e80f7049e 0x8d428e814a8143 0x3dc050877d028b 0x30429e804f06fa) (w 0x1e140f581a48297 0x11b406e816304e6 0x73c12781fd08e2 0x10ac00686950312))) (q (q (w 0xe8c0a286850296 0x13c1be852901c6 0x284060853d01ee 0x3760d4868e8183) (w 0x28602780a10182 0xc4c14e878303f1 0x32c0ea866d01c6 0x8d4050867f05c6)) (q (w 0x57435140c1809e 0x304342800d0e12 0x32c0ea866d0856 0xdf429480e30746) (w 0x19fc171804f046a 0xb8c0a840c18142 0x14742008716828b 0x18c3c8414b84a2)))) (q (q (q (w 0x175c2cd85a70e62 0x52c006815d0632 0x1a2c0a2866d0856 0x19fc14e82e30182) (w 0x14a407183a30626 0x284027823506fa 0x13c334803c809f 0x334145404f8142)) (q (w 0x22e027808a80c7 0x19d2050c0110cf5 0x147416380c187ae 0x19b4215804f0cf6) (w 0x2841be803d0116 0x13c33d403d809e 0x22c01e830a8117 0x34c0368106807b))) (q (q (w 0x2d41ef827101fe 0x1984127803d0d12 0x3dc1ee82c480db 0xc4c03680250d12) (w 0x1414330803d0a7a 0x2f4054800880db 0xf7c07b80248117 0x42a012c53d07ba)) (q (w 0xe6408140a1802e 0xeec1ef874f01fe 0xc4c036867f09f2 0xf434480b50a7a) (w 0x58c139406d8cc2 0x41e13082788207 0x108c13586470a71 0x2d4083869105c2))))) (q (q (q (q (w 0xc4c33f84f90776 0x198414980250a7a 0xc4c01e806d0d12 0x1b60598680804b) (w 0x1a22083c7f9076d 0x8c0044145807a 0x52e165867a8047 0x19ec39a8691004a)) (q (w 0x14e2012c145004a 0xa6438441518a3a 0x59632886a10a2a 0x13ca0b3c5270ff1) (w 0x149427941818a4e 0x6261678674830b 0xae416582cf0461 0x73e12886aa8393))) (q (q (w 0x41a0eac4470d71 0x41e27685190a36 0x7520f5c4950561 0xd34271405380a6) (w 0x19b20eac5c30e8a 0x48407f81cf059a 0x176429c867504d6 0x147402786890846)) (q (w 0xf4399412186fa 0x4861be81210cf6 0x19fc31f82cd0ce9 0x12ca0e7c2db05c6) (w 0x19ec1148675037a 0x73c1648319059a 0x1fdc23186230bba 0x1a242a584030d3a)))) (q (q (q (w 0x1a3c000816f087e 0x14a4189851d0242 0x1a2c29e80f706fa 0x5be0218121804a) (w 0xd4c24283b3020d 0x19d425781bd07ae 0x13c344842302de 0x2ec220404f86fa)) (q (w 0x1a240b7c66d0fee 0x13c3478001056e 0x3dc1be85290626 0xbe409086850a7a) (w 0x167a000c1210d0a 0x110c22485d10d6a 0xedc1bd81070ff2 0x1a242fb842307b6))) (q (q (w 0xf0401280e3007a 0x9b201ec37d0002 0x141c14e86bd01fe 0x9442a5869d030a) (w 0x5ba027c3950a3a 0x1a1415b83a30a52 0x14f41898145009e 0x94000837d01c6)) (q (w 0x1a405f403d807a 0xa1c13584490c6e 0x108c1ed86c70a72 0x13da027c51d072a) (w 0x1a72034c03d0402 0x1a433a854b01ea 0x14f4189851d009e 0xf4000802501c6)))))))) (q (q (q (q (q (q (q (w 0x19ec185837d028a 0x10fc0ea4001807a 0xdcc2e640258196 0x13e29287d2807b) (w 0xfb2034c52503d5 0x1a4a05fc50d080e 0x66c13e40f58a46 0x15e439d40f789b2)) (q (w 0x62412887370ede 0xb44336410785b6 0x8e2083c1070243 0x148c33b866f0436) (w 0x416882cf020e 0xa74137410784a2 0x1a1416e867e828b 0x41e08385f482df))) (q (q (w 0x16120c2c2250ce9 0x3de2b5824b01ee 0x41e16581070cf5 0x14dc15584950fc5) (w 0x1a342ad86d50a6a 0x41c348418984a2 0x18b409985788337 0xea20e7c1bd0e76)) (q (w 0x156c02a41d58722 0x7ce00386c083d7 0x13ca031c0630f75 0x1a0a0fcc1a1079a) (w 0x1540c4866b056e 0x15639e855b0dfe 0x9bc38b819f0f09 0x9441558313053a)))) (q (q (q (w 0x38c16d80010e7a 0x67e071829c8313 0x62634281890335 0x15620d0c0c50341) (w 0x7e43a98597021e 0x2342bc812f01d2 0x140412780f30f76 0x3cc28085790342)) (q (w 0xb6c12780f30bca 0x66c39e8317062a 0xe8c03181890002 0x62428082db0336) (w 0xa7437740638d0a 0x49c07180a50c66 0xc4c0718671028a 0x4a422880de821f))) (q (q (w 0x4cc29c800d0fda 0x40a06fc785036a 0x1a2c33a80df0072 0x43c28083a301c6) (w 0x37e000873d020e 0x18cc33881bb0a5d 0x94c12a824f0c16 0xa7c15a82dd01be)) (q (w 0xc4c071812700c6 0x1ec0b140638336 0x1a3a06fc26f0e2e 0x408380550f0e) (w 0x19ec0cd806305b6 0x33427e828a80ab 0x1541e083a30f76 0x14e2031c2db0336))))) (q (q (q (q (w 0xd82081c4ab039e 0x19d41e3810307ea 0x1cf40318685056a 0xc82031c0010336) (w 0x19b434782cd0ab6 0x1014189819e8207 0x19d43dd80cd01be 0x19b415b82cd0d0a)) (q (w 0xb6c03183c10746 0x5ba02ac19b00aa 0x19ec02a824f04a2 0x3cc10d839280ab) (w 0xb6c33686750d0a 0x66c15982c70592 0x4349405580aa 0x91433e405580aa))) (q (q (w 0x25436140638486 0x1cdc182829c81bf 0x19b41ac8625050a 0x148c16782d10626) (w 0x1a4407182b90d0a 0x372079c6910296 0x4079805503d6 0x3740d4810281bb)) (q (w 0x121202ac0f300aa 0x15434940dd844a 0xdd425a40558002 0x40e0a383a081e7) (w 0x150a07ec0a901f9 0xaaa083c5450292 0x1ba43b6410f83f6 0x4ce2928166825f)))) (q (q (q (w 0x1a6c3a5809901ed 0x183430385830b92 0x17b417682eb02da 0xe3c01280cb0c12) (w 0x102c27c850b087e 0x26604c8774804b 0xeb207bc3cb0691 0x14b432680950af6)) (q (w 0x14542d041458826 0x4263da8108828f 0xcc4195818d0dd1 0x9940e980ea8297) (w 0x1a842de857d04fa 0x90c00885f90c06 0x54a0b1c0cb0136 0x1dc4115415387f6))) (q (q (w 0x2be057813c82cf 0xd040b7c71506c1 0x14a4298418986f6 0x3240af80e88337) (w 0x67e06586ca82bf 0x1da0d0c5150d9d 0xbac0b841a9802a 0xcb411e86e882e3)) (q (w 0x10243d441b58662 0xfe20e7c4b90d7e 0x54a010c5f10042 0xdb41c541d380f6) (w 0xc40b380ea83d7 0x59e2d6857d005a 0x33a0fcc3950d6d 0x1e00381f10436)))))) (q (q (q (q (q (w 0x6d40a5817b0e85 0x52e37482ac819f 0x14d2058c0b103c5 0x37a0bdc537100a) (w 0x4220f1c4130fe2 0x63439340d781ae 0x6362b0868e8213 0x1a3a0c5c18b0d1d)) (q (w 0x108c34741fd8abe 0x86e1ef868e8417 0x1a3a112c46f0d1d 0x1094347422b8856) (w 0x8d6213868e8463 0x1a3a11cc4290d1d 0x1134347424188d6 0x99e225868e8497))) (q (q (w 0x1a3a13cc44f0d1d 0x644347427b870e 0x9f620a868e8323 0x1a3a141c4170d1d) (w 0x112434742858832 0x5fe0bf868e850f 0x1a3a0bec17d0d1d 0x64c347417982f2)) (q (w 0x63e0c7868e8327 0x1a3a144c47b0d1d 0x11dc347429988e6 0xad623c868e8567) (w 0x1152162c45b08ad 0x116c1c442c988b6 0xb3e22d83e48597 0x10da168c45b0869)))) (q (q (q (w 0x116c1f042dd88b6 0xb8622d856285bf 0x51a0d0c4f90341 0x60c057414789f2) (w 0x5c627c8170815f 0x5920a0c1430281 0x8d429d414389f2 0xacc039829882cb)) (q (w 0x4160c8810480e7 0xa661fe83ff09e5 0xd8a171c51d09ad 0x14743428421087a) (w 0x1fe4276869d077a 0xbe633685190a36 0xbe217dc26b0909 0x10b41de42e385c6))) (q (q (w 0x1464276801f06c2 0xb8c33d42f98a36 0x1bdc21683bd01fa 0x146c3fc84ed05f2) (w 0x14643fc82fb0a32 0x1c8c13140fd8a36 0x1a1a09dc13b027a 0xbe639e82e38002)) (q (w 0x14ec17dc3250335 0x9ac37b848506de 0x13bc17c826d052e 0x19ec07e851b0a3a) (w 0xbe6397866c84db 0xd3c180c5890b9d 0x124408683450542 0x8740f087250272))))) (q (q (q (q (w 0x854109837f064e 0x14ec3368675031a 0x142427382bd0576 0x9b412285170a32) (w 0x4343851d0d0a 0xdbc199872b0e7a 0x1bdc28d826b090a 0xc8c39287bc843b)) (q (w 0xd8c10a82130e86 0x1a1428c84e709de 0x4343853b0a3a 0x1cac13686f706de) (w 0x1bdc28d826b090a 0x1a1410e82e70cfe 0xf4a10ec73d0a3a 0xbec3e042458582))) (q (q (w 0x91413782c10cda 0x147434286f709de 0x3f407f86750db6 0x8740de81b9001e) (w 0x5960c68164848b 0x276046809d05f1 0x12dc0e7802f0921 0x51c17484cf038a)) (q (w 0x19442c7857b0e02 0x9942da85bb0d42 0x1441b1402f8022 0xbc04d8661013a) (w 0xaf4336856f04b2 0x59434286890cfe 0x147428484e700c6 0x8740d3873d0a32)))) (q (q (q (w 0x91433d800f01fa 0xbe28d851906c2 0x10cc3e080510275 0x492031c68506c6) (w 0x61c0068139013e 0x1e4131400d80ae 0x139c277819b0186 0x12400640798a3a)) (q (w 0x18c00f80790e4e 0x13bc294856f0f82 0x146c28c851d09ce 0x87428e86850ada) (w 0x1bdc01780fd048a 0x36122867b001e 0x1cf2007c2230d11 0x34343402f8002))) (q (q (w 0x1840b9400d805e 0x12605a86f0805f 0x132c156831b0e2d 0x186128851d00d2) (w 0x1bb2031c24f0dcd 0x15c06b406580ca 0x5fc0c9805c80af 0x1e6157848480d3)) (q (w 0x14d204ec2350a65 0x1ba415540d7801a 0x1b741dc800881fb 0x276256809c824b) (w 0x97c0a5811d00b9 0x6c404b86ec823b 0xe612a8038812f 0x3aa09dc6730b8d))))))) (q (q (q (q (q (q (w 0x622017c0e9005e 0x47c15440e9817a 0x51e1cc8008823f 0x5960c7817d00b9) (w 0x5ce30c869b0b81 0x4120bec28304d5 0x5b43a341058436 0x6260c6817a82ff)) (q (w 0x14aa0c7c00d09e5 0xbb4222419b834e 0x12120e7c5430a8a 0x974279421d896a) (w 0x91624b84908447 0x43e292825d021d 0xa2136c395059d 0x1352137c431031a))) (q (q (w 0x9bc34342a18706 0x5640fc82c484df 0xd841cb86390fae 0x34119837b04ba) (w 0x19d415d84310d0a 0x2434383c304de 0x9b2053c0a70172 0xde431783bf015e)) (q (w 0x5ba057c43106e2 0x2bc23f843106f6 0x2bc00686b2815f 0x29e343826f014e) (w 0x1aaa057c7730f21 0xe5c38a860b044e 0x19ec13580bb01d2 0x3435982330862)))) (q (q (q (w 0x14643e140a7814e 0x29e053868881d3 0xd240e682450349 0x12143fc83410012) (w 0xe541cc839701fe 0x1eaa0acc24f09d2 0x13e417685af038e 0x8ce205852c844f)) (q (w 0x9d2122c00d0dad 0x1b84092426d81fe 0x6dc33a426f852e 0xa0c11a8360836f) (w 0x9d63b08008846b 0x1f1a157c2db0655 0x760df8485003a 0x133208fc2f3023d))) (q (q (w 0x19d210bc4d5042e 0x6f433a42bb8dde 0x126c2518485037b 0xa407482348583) (w 0x8d617b832a8053 0x1f62140c61f0501 0xfac23342c584a6 0x37606e867485d3)) (q (w 0x19d2179c5110941 0x524081420d841a 0x5260f686748207 0x1d620f6c2450ce9) (w 0x117c33a408f811e 0x8f611e8674848b 0x19d20dfc1bf0ce9 0x85433a41bb8376))))) (q (q (q (q (w 0x83e1078674842b 0x19d2025c04b0ce9 0x84433a405180a2 0x84e10986748423) (w 0x70a17bc6a70ce9 0x7c433a41c38402 0x136026867483e3 0x19d217cc4a90ce9)) (q (w 0x8ec33a41f583ea 0x81610286748477 0x19d2103c2070ce9 0x7bc33a42098412) (w 0x116022867483df 0x19d2023c0470ce9 0x1c8433a42fb8de2 0xc1631f86748607))) (q (q (w 0x19d2188c63d0ce9 0xa8c33a43158ece 0xc5e31386748547 0x19d218cc7950ce9) (w 0x80426543218962 0xd363b78674864b 0x19d21a7c73b0ce9 0x1dac33a404f809e)) (q (w 0x3ce10080f286a7 0x19d20dac1b50ce9 0xce433a40218042 0x1e00386748673) (w 0x19d2067c0cf0ce9 0x118433a40498092 0x186100806086c7 0x8721b6c7c70ce9)))) (q (q (q (w 0x804053421d8402 0x80613a8674814f 0x16fa00ec01d0ce9 0x6ec0a340cb8196) (w 0x1cc20ddc2fb04e6 0xef213ac6ad0ce6 0x1b220ddc6130376 0x51c0b54371837a)) (q (w 0xdce3cc85ec82d7 0xde612a80a9069d 0x42618882570211 0x3fa077c59501dd) (w 0x16742b8806300fe 0x15cc30a4311801a 0xe0612984f286fb 0x4cc07e823d041d))) (q (q (w 0xe1624281f104ba 0x1d8a0c5c18b0cd9 0x19b21c3c22f0946 0x29c33642318462) (w 0x302053c2c705a6 0x55407040c1801a 0x20604082b10552 0x4408181410b8d)) (q (w 0x40e06987ce81c3 0x19b20a0c4fd0d25 0x129c24c40bb8176 0x50e173814282ab) (w 0x42c39380170e99 0x1b6059829500da 0x602059c41d0cd9 0x146c031418184ae)))))) (q (q (q (q (q (w 0x107c33642c7872e 0xe4e16186848713 0xd8a1d4c21f0931 0x93439343b385f2) (w 0xeee0d280088773 0xefe38c86db01fd 0xeee30580ff0775 0x1372033c0670201)) (q (w 0x92427243c38dc2 0x4f4336424989f6 0x49615d8124827b 0x2b433c862d0c61) (w 0x854336805b0432 0x1a1c14f82b70426 0x6f403c8125052e 0x7c424f429f8746))) (q (q (w 0xade0de87550426 0x1e415b829f0d09 0xac214fc1bd0746 0x1d5414c849f03e2) (w 0x148415c868504a2 0xa7c3c681850d22 0xb8c349868709fa 0xa7e0de8125052e)) (q (w 0xd741af863105b9 0x86411f81ff00e2 0x19b202dc21500b6 0xde43bf40718fae) (w 0xe5c1de80490433 0x8fe14f8689016a 0x1a74348841d0241 0xa5c343835f047e)))) (q (q (q (w 0x48614f8689024a 0x1240de821901b9 0x126090829f0d12 0x126206ec24b0d25) (w 0x70c041412183ea 0x70e1338692824b 0x7aa081c0a30205 0x14640aa41eb80d6)) (q (w 0x1e12e800682ab 0x1792090c5250241 0x6dc1c2421989e2 0x68e0d181f2847f) (w 0x40a00ec78d0039 0x13e40e741038006 0x7ce27f8692839f 0x1a4a125c51f0d25))) (q (q (w 0x157434942678a42 0xade2a68692853f 0x1a4a15cc2f50d25 0x114c34942f58982) (w 0xbf617e8692870b 0x1a4a17fc2ff0d25 0xc1c34943098612 0xf1e25e8692860f)) (q (w 0x1a4a0fec1fd0d25 0x1554349427984f2 0xf362a886928797 0x1a4a1ebc5530d25) (w 0x156434943db8a9e 0xf8629e845887bf 0xb221f2c53d0985 0x14f417042c98a7a))))) (q (q (w 0x45e08b866c85c3 0x19b208cc1190cd9 0x444336412b8256 0x44e089866c8223) (w 0x19b208ac1150cd9 0x4b433641318262 0x46e08d866c825b 0x19b21f5c4330cd9)) (w 0x14433643ed885e 0xa3 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1040449),(3,1126019766160744492),(6,2072827),(7,116558433525781),(8,974901),(9,75565833687745197912793241),(14,139100033163308),(16,1062952328410341420),(17,108312969625746),(18,38388006895679902000275481),(20,17181941856),(22,1261023840260227089),(23,5679312392854520861130242727788564),(25,62870636594534725597626501),(26,64987621946024666032447634),(28,1126035161202729107),(30,14228693133),(31,812127053077128869831902789678),(32,12080078893),(33,12482781229),(34,79724056453164),(35,86321394720812),(36,12147957804),(37,112709673787436),(38,86321126219820),(39,1058448728715903020),(40,112709404557340),(41,1139545959749345412),(42,5704785945),(43,7969822202790015131801),(45,21559613671566608071167757321907975456358480486444),(48,636377653495402075076345151533),(49,137453047832757),(50,240186664894134611164583370772),(51,55616491349509745386070157),(52,106114550341728),(54,65289853441460719838240901),(55,102816485113900),(56,986392784549593116),(57,9445732885817342435424),(60,129756600500365),(64,9224335909991585497239),(65,139103993102500),(69,117110136389781),(71,10330559517483923038216),(75,1387138925356851205),(76,1531274456545304581),(78,1153060609606656096),(80,65289263105105319632732293),(83,139093858492461),(87,486432743442645017),(88,99517748945029),(89,121510733455388),(93,117110136283164),(95,15827869416879370706970),(96,16980344876),(99,29319624348471643982823449),(101,38386604771975918021410824),(102,117661972979867),(103,9445602263284059414572),(104,959369535638675603),(107,17181941996),(110,122609975935072),(111,12544348967910376710169),(112,945892586923709953572908474399),(114,486432744784920584),(115,14093884496543493054526),(116,17181941995),(118,10330613560679854186504),(119,3579082699059235029000),(120,1153060609606893596),(121,1135037413930541101),(122,16845856894),(123,14967054535),(124,12483272733),(126,9224241334399142281360),(127,12148056210),(129,7969952807730508144787),(130,64382421166437909583265888),(131,14093884496544902529055),(132,869297544701878316),(135,129205368479907),(136,87421577486364),(137,102815008776220),(138,120407194820636),(139,102814740275228),(140,120406926319644),(141,120409073868828),(142,9224241334398873657488),(143,986394433816969375),(144,1071986469458370604),(145,1585336894333091927),(146,76473228943144432673259565),(149,88521089064988),(150,121506840666140),(151,8744815142966182428816),(152,121506437898268),(153,138003005087931),(157,154487894032416),(158,990879888884989980),(160,2023550),(161,124829560837039681943593015),(162,37783433354946640403996697),(163,117112149655684),(164,102816082649132),(165,9224241334399142150288),(167,135255903879334),(168,139104060407995),(169,122608030015634),(170,139104194748586),(172,1062966624209264821),(173,106114751643692),(175,10330424396301230874644),(176,94905362862214706264096794),(177,12581071318170431037465),(178,95668317397088),(179,130868249317809644040781828),(181,75566940483368124358484100),(183,9335106460721517985940),(184,227057674412079),(185,13023838213037258874909),(188,88521357631584),(189,140754468946133),(190,139104127524960),(191,240176992048637069793811423236),(192,1108005918950777015),(194,15906586668),(196,1139548158973976672),(197,106113677393948),(198,141304224292960),(199,139104731414706),(200,106113677860960),(201,106113677795424),(203,162730942423048),(205,12544348980005004681236),(206,100067236438181),(207,846789374619841370900866195481),(208,1720444882952609847),(209,75566940505900969257918627),(212,62870636617056572025176197),(215,4685909891718796730393),(217,1918659562392644632580),(218,9445602263284059471916),(219,11074297900),(221,8117526766917120065580),(222,12148056108),(223,11074052140),(225,122610244370528),(227,2029317504987400634372),(228,1024065),(231,7748747065010334141907482415120439),(233,122608030015637),(234,1531274456948449300),(235,140754468700204),(236,119311239938145),(239,238047488933896),(241,37783433354947741056475161),(242,139105000063069),(243,532533),(244,15384998935372285378580),(245,1712269),(246,17181941804),(247,129204361715756),(248,102815814148140),(249,16577650814),(250,129205167022124),(252,137453383622834),(254,141300197212256),(256,56523849855561862413844524),(258,97318255829036),(259,94019318292524),(260,130303604662316),(261,139103053717600),(262,792727003912568876),(263,1062946280492531756),(264,1062946280492335148),(265,1062942981554798636),(266,1062946280089681964),(267,202317387923503),(268,116010624647314),(269,119311307055200),(270,9298212967625759424557),(271,12215214247),(272,99509694988316),(273,1126035160867233955),(274,141302077005920),(275,767561210076245998276498817028),(277,139103053258848),(278,1531274456545533971),(280,121510329843740),(281,14020088513050138386517),(282,9445602261634725052560),(284,121509793472608),(285,106114751782956),(286,106114751537196),(287,8707822575626961051692),(288,141302211256416),(290,101167217917996),(292,127243943961394303509946423),(293,16846250110),(294,12282388612),(300,572024226576744495),(305,77682560577619534917410966),(307,16846119038),(309,16980484314),(310,101167217672338),(311,12953493657),(314,436899743537504276),(315,767558489956258392607069175812),(316,122606217838688),(317,114912723607648),(318,121510733455456),(319,35665599322621070972993544),(320,1932165744700432471),(321,139103053766752),(322,121510732996704),(323,122610245099616),(324,9445723876418527690848),(325,1139545959749345461),(326,29319919527918515348176964),(332,135254628515995),(335,141304224292990),(336,202317387661329),(337,636372513937346227214912421932),(340,104466155389082),(343,1153027619828400191),(345,9445732885817342558304),(346,9445732885816805687392),(347,141303284752510),(348,106115691405438),(349,101167217795116),(352,107764287250541),(354,12148039828),(355,1139531116543664309),(356,1004422574275289185),(357,14027423841),(359,119311374155873),(360,9298154428528259072097),(366,8154442781860312612961),(367,119311374647393),(368,141304156643425),(369,1572991),(370,1396180759630766127),(372,871615573315140396604801155102),(376,1058452027854962863),(377,1720444884563615806),(378,16040452222),(379,71335257271255916770066476),(380,15906725932),(381,99516742271020),(382,106115691307134),(383,106115691176062),(384,2695483),(385,9335110950024809381932),(386,1058450378587562028),(387,105015911243902),(388,105015911112830),(389,12482781237),(390,1531274456680013844),(391,864796144299327633),(392,139101174423733),(394,995408229403279404),(395,8043699254927503286316),(396,11074158636),(400,117111747010604),(402,619040748924423076706096726061),(412,9445602261634724921388),(422,1126004372997955628),(423,99517748903980),(425,8670771446647633502252),(428,842272646120177692),(433,129756667355180),(434,141304223744096),(438,1139507473754980396),(440,139101375733804),(441,12581102844469347541017),(443,940872817863847740869385109520),(444,117110136266796),(445,16980467932),(446,192967377928208),(448,1126035160867184803),(450,122609976205438),(451,202318528913453),(452,139103053766684),(457,12483272749),(463,1126035161471164563),(464,1396149973036736534),(466,38387896309803697845026864),(468,9224444023324234137767),(469,1130524467044769940),(471,999917878962077875),(472,116012168552597),(473,129206911541292),(476,869295343665283204),(477,815245002183688324),(479,106115422920857),(481,101167217918105),(482,292183169190877664491053121606),(483,16040943742),(485,1153052361390276734),(486,9445859000902036734078),(488,999917878962077846),(489,99516675170332),(491,9445859000900962992254),(493,9445859000902036996222),(495,9224480053219892379774),(496,1004422578033639551),(498,131407344418943),(499,162738794184712),(501,139103053651996),(502,121510330736668),(512,1126018116490772645),(518,968380035307593881),(520,1711436586065502285),(540,9298154428528259072029),(558,140754468831419),(574,477435988608696324),(594,77682560577619534917451926),(610,15495837047794686419029),(611,4686035998008136097841),(619,12482682909),(626,15532708014095745040434),(649,140754468700347),(663,864790645264547988),(672,101167352012950),(676,1572917),(692,10330325317109160247304),(693,1769961385082691605),(696,106115154485396),(699,2892119),(701,3514709),(702,3547417),(704,130856313733286),(705,215507366297616),(708,3481929),(709,387348603703902224),(710,3481969),(711,3514697),(716,3514649),(718,106115154485412),(723,3449129),(726,3547433),(729,3481901),(734,3547445),(735,38385571736276898901295112),(738,1573044),(751,216061149134924),(753,3252551),(754,99517748904082),(756,3449161),(760,12550824068),(761,12987070831176964055057),(766,3449173),(768,117108257234972),(773,12148170884),(777,990909029164671124),(782,3394583760616229994504),(783,3514721),(802,37783433354953239219109968),(808,3383679),(811,1661896990164615260),(818,12148170917),(845,3416405),(846,139103926198485),(848,3383607),(850,3416445),(852,1878122549037973612),(861,129756667609221),(870,3911115109377417396240),(873,3137889),(876,139103926198300),(878,101167217713299),(880,12349513891),(884,106115691405456),(886,1387138925356941332),(890,116561924366485),(892,1058448727910678691),(896,1396185707433091110),(900,1396185707433091094),(901,3121493),(903,131403519107230),(906,1139531116543770772),(907,102816686710948),(916,990909030104080532),(917,13758660749),(920,153933775577108),(924,53332018438169),(927,64987511238522682488291475),(931,16624427273292065200537604),(937,139104999932013),(938,102816485245076),(941,10330568524683177787400),(955,2029317502238957109252),(956,180326417088537),(966,16980484140),(968,162730942431257),(971,162730741104665),(974,104465886896278),(979,3394583759515912667144),(982,99135090354650335810813960),(984,193520556818524),(985,15385147566806989971476),(996,117107988783132),(997,14027366544),(1006,129205166956698),(1007,990909028023566469),(1018,1157531219254452372),(1019,121504357056540),(1020,128657491927237),(1023,12483272757),(1025,137997166026805)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2373542,get4 s2373542 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2373542 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x19b2056c0ad0cd9 0x27c33640a5814a 0xfd6218866c813f 0x19b20c1c1830cd9) (w 0x4a43364187830e 0x2de05b866c8253 0x19b205cc0b90cd9 0x13433640ab8156)) (q (w 0x11e023866c809b 0x19b20bbc1770cd9 0xa14336417582ea 0x8e611c866c850b) (w 0x19b2115c22b0cd9 0x4dc336417982f2 0x4e609c866c826f 0xb7209ac1350cd9))) (q (q (w 0x5e402e4127824e 0x18aa039c2b300e6 0x3741a441798f66 0xb761e383db0922) (w 0x33627980cd0559 0x1cc21fbc117009d 0x41a1fcc0310ad2 0x41e1fc85910ca2)) (q (w 0x1a6c3d9819b03d1 0xf540ab82c88337 0x1c08d82b082af 0x81415443d583e2) (w 0x11c09c42058272 0x106020868487fb 0x1721c9c3930d21 0xcc217fc2ff05fa)))) (q (q (q (w 0x7cc1ed43ff8316 0xed437a440581ba 0x102608b8136880f 0x852155c1490555) (w 0x1141ba83690352 0x92c1d48490808b 0x19ea0d4c141078e 0x704297436983ce)) (q (w 0x2402a86890116 0xc4c071825304aa 0x3741eb41c186d2 0xda608982ac8627) (w 0xaae07a83070555 0xc2607a830906d1 0x29415a81530271 0xdfc05743698316))) (q (q (w 0x61c0ad8234815f 0x17211ac33902ee 0x4f219cc14b0226 0x105e1f6841580a2) (w 0x13e02781310605 0x26e04d81630619 0xaa20b1c2b90799 0xff409c86e90412)) (q (w 0x9741ea43038236 0xcbc13c815a861b 0x25c13b43d587ae 0x8160898204812f) (w 0xc5402281f10011 0x4d408d811705a2 0x832022c047027a 0x4ac09486130046))))) (q (q (q (q (w 0xaac154825f025a 0x8e07a834d0292 0xb4402e81490629 0x17c2094c11b0226) (w 0x4b609a82ad009a 0xc3213bc2f507bd 0x92c16e42ad81ea 0x8c02e42dd8282)) (q (w 0x99c12583608047 0xc24155805c862b 0xc2602486608557 0x1ca11ac2950469) (w 0xff404f80fb02a6 0xf32039c047027a 0x54e0a0824b078e 0x4f2197c18b065d))) (q (q (w 0x11c1fe81d383a6 0x7ce0f98312879b 0x1a22189c2d30cf5 0x1a2c33d867f0136) (w 0xc1c0ce84908833 0x220cec141056e 0x27c00442b7809a 0x45409b409f8156)) (q (w 0x97c1fb40ab82ea 0x1c3a0bac009022b 0xf5c196832b029a 0x53607a82b902c6) (w 0xcac198818705fd 0xbfc0bb832c82c7 0x14a43fb8536860f 0xcb614f86908657)))) (q (q (q (w 0x1982198c3ed0779 0x9dc02e43f7815e 0x5dc0c3802284ef 0x8e15c83290572) (w 0x44c08e82b70269 0x47611e815b0476 0x58c11e830702b5 0x2e605c800882c7)) (q (w 0x4da095c12b0551 0x6ea15bc0b307f6 0x6ee05d83ed067a 0xfe20cfc4f9033d) (w 0xd1c2c585e10ad6 0x39c3698122860f 0x1740a482a881cf 0x55e0ab83ce8553))) (q (q (w 0x75a05cc7c90171 0x34c08241d78416 0x8dc15040d38146 0x1e2928006820b) (w 0x75e348818d03ad 0xb40b8815f0d99 0xd84003800882bf 0x14402681170236)) (q (w 0x56a105c13d026e 0x2441324205840a 0x11c3744091848e 0x99605983bc848f) (w 0x1740a4812b0421 0x5dc0c3815b0dd2 0x58418083508257 0x2cc1b04149868a)))))) (q (q (q (q (q (w 0xa86105841702c3 0xd42180c1df0c69 0x150401a402b8056 0xa541ee80db0206) (w 0x5b430882e8806b 0x36e1a3858b0bc6 0xecc3ef81bb02c1 0xb141bc834f0012)) (q (w 0x69c1fb41038176 0x8bc05d825104e6 0x38c25183930206 0x45c2f240e38206) (w 0x4dc161868504a2 0x2ec07182310316 0x1bc07c40e38206 0x23413a410385b2))) (q (q (w 0x40e0b4840f0206 0xd8c3ef827d0309 0xb141bc834f0012 0x7ac15a416185b2) (w 0x56c18d83fb041a 0x47c034834d0562 0x6140e5827d0a4e 0x3e40f8823f0402)) (q (w 0x1b840dc80a9017a 0x58416c808b04a6 0x2a633d80e30206 0x92c18a87f90661) (w 0x3fc1cc84f304ce 0x1a1a05ec0bb04e2 0x1a4405480e38392 0x51c24384f28153)))) (q (q (q (w 0xd8c11f81210266 0x47e24782dc8207 0xa5c05a86dd04d9 0x38c33d80a90cc2) (w 0x12140d487f88153 0x2a605486908267 0x53a0b0c3970301 0x38c348414f87ca)) (q (w 0x60609581b482db 0x56c02e81ef041d 0x46408880470ff2 0x8c40c58137027a) (w 0xb840c087fe8223 0x121400481110233 0x44605c80a906c6 0x61423f839704c9))) (q (q (w 0x98405c829b0222 0x8fc3ff41118152 0xabc04b41818152 0x8a411b86a10b7a) (w 0xd5407285e70bde 0x90c00882e106fe 0x1ffa04bc6610062 0x614059818b0606)) (q (w 0x1ffc29382228373 0xccc1db82cf0a06 0xe5c05981b9012e 0xa6c0c0849b030a) (w 0x19fc05482610222 0x61204bc0a905ae 0x1ca2088c3bd0166 0x2e405481190462))))) (q (q (q (q (w 0x4660db81bf028e 0x2e408c84830221 0xb5c0db81bf028e 0x2a413080970536) (w 0x46c09c40978d22 0x2a416a80968223 0x4660d68796812f 0x83a04bc0970d21)) (q (w 0x149417c830d023a 0xafc34282a103ea 0xb5416b86010306 0x5d415041818152) (w 0x60c0db81bf0d0a 0xb5c16a82bf0c02 0x1a4404b80a90302 0xc9c08e409785c6))) (q (q (w 0xab414d81630046 0xb5c15f868501ea 0xab4342402384c2 0x8c16b82bf0172) (w 0x1524054809705aa 0xbea011c5290152 0xde429c8009076a 0x3ba0c0c78d001a)) (q (w 0x100c1fa81690126 0x24e0eb80c10062 0x3be33d82e30cc2 0xd8c01184850302) (w 0x6f407741b98f1a 0xfda077c0230372 0x6b411787f70ea6 0x19ec00683a30626)))) (q (q (q (w 0x6e604b80ef0046 0xd0435d871504d5 0x7e41c0860b0116 0x22e0068503072a) (w 0x2ec3ad81690275 0x1a141288273011a 0x22c345843f035e 0xa04345408b8062)) (q (w 0x1e440fc87530b56 0x22c0d3866507ee 0x3bc00681b9045e 0x62404b86610cfe) (w 0x22e04b800d05c6 0x1e341b1818106e1 0x3be14f81ec8177 0x1a44006832d02f5))) (q (q (w 0x70416680bc8277 0x2ec09d8687053a 0x198404581410cf6 0xcaa05ec0230d22) (w 0xcb40f68313001a 0x1a4405e82610a92 0x8e01183a30116 0x14140b0810306c1)) (q (w 0x121419d8363049a 0x1494342408b8ffe 0xfcc1f682bf06c2 0x2f41d587fe817b) (w 0x51c27982d70172 0xd8c126808b036e 0x1ffa045c2e30a0a 0x22c05cc18502c2))))))) (q (q (q (q (q (q (w 0x8c34880a90a0a 0x22e054869105aa 0x18e006815900c5 0x2f600683f50a71) (w 0x19ec05385290125 0x22c33082e30622 0xd82045c0230746 0xc840e681b706a6)) (q (w 0x13ca049c397028e 0xd8c12680931006 0x22c28280b90a0a 0x2a434882d50046) (w 0xb1c13580628173 0x8c05c867b00c7 0xa7c006817a8047 0x2e401181e70d0e))) (q (q (w 0xb5c11a40238116 0x25c01180a905c2 0xd4c0a7408b8d22 0x2402c81cd036e) (w 0x644036824d0772 0x1414045821b01a6 0x8c04b8035052a 0xb8c34880a905aa)) (q (w 0x3d415c83d4806b 0xbfc13b406d83fa 0x2ac15b813d008e 0x18040a082670166) (w 0x1b2045c0230306 0xb5c045406d8322 0xd8c0b580088117 0xae41a6808b030a)))) (q (q (q (w 0x2a4071814101ea 0x2a43ff8691006a 0xb5405440358d22 0x19ea01ac0350d22) (w 0x140c029408b8176 0x844040806680a7 0x1ba418d831f03ea 0x34418b836102b6)) (q (w 0x240a380530146 0x7b41b18023047e 0x10b420d878d001a 0x22c26b80350182) (w 0x171401a878d017a 0x63a029c0350176 0x14c282824d0126 0x14e01a878d06c6))) (q (q (w 0x22033c4a70351 0xe7c0c783810fbe 0x2d400683970836 0x12b409940818046) (w 0xef40b7839901fe 0x50404087f9016a 0xd2040c02300ce 0x29c33d406380c6)) (q (w 0x14e02980350746 0x8c1ee83950025 0x1a72009c035001a 0x4c1a4808100ce) (w 0xd4011826f05c6 0x18c029401380a6 0x8ec0ff40138026 0xd0c10a8213000a))))) (q (q (q (q (w 0x12141af835b007a 0x1ba415440058026 0x46c181818702ee 0x56c06c81008047) (w 0xdb400b8323064e 0xf41b78343080e 0x14d429c8013090a 0x17c2c54035801a)) (q (w 0x150c02e82eb007e 0x126425b84bf0a8a 0x137c089818f054a 0xf41d38135071a) (w 0x14e420180130666 0x55201fc493001a 0x122409a8053840e 0x18e0c783d9010e))) (q (q (w 0x14e41f58407007d 0x354031403f801a 0x18e2818319073a 0xdbc20387f506d9) (w 0x4c0de837100f2 0x1e3400685390a6a 0xe7412f818e8103 0x1160228128810f)) (q (w 0xbec037800300b5 0xdbc20383430426 0x6f41b880c100f2 0x14d202dc0130f1a) (w 0xd24066826b033a 0x9cc0048039073e 0x50400982510162 0x6d2045c2c5001a)))) (q (q (q (w 0x1a14170827502ba 0xa6c00782bf05aa 0x4c344840b0cc2 0x4d2049c67b0d22) (w 0x149c08d812d048e 0xa9c0f8811c812f 0x1441098215026a 0x82c04b818505a2)) (q (w 0x149c2478156812f 0x9740f881a509da 0x25c04f80fb061a 0x25e28181830026) (w 0xe7408b825f0e7d 0x6dc0df809f0012 0x65c23e4097812e 0xcdc24e834b045a))) (q (q (w 0x19141e285a70bfa 0x131426384e5051a 0x44205838f087e 0x1a2a008c37f0a16) (w 0xb8400880cf012e 0xb5c12182bf0d0a 0x19fc34880130d12 0x19ec348809305aa)) (q (w 0xebc24483de8023 0x8f40ad82ab070a 0x76413a815d0652 0xb5c34280f50572) (w 0x3c0a0840b057e 0xb5400986890cc2 0x102c330829b0832 0x24e33d80130d12)))))) (q (q (q (q (q (w 0x47410580450259 0x3d415c82ad013e 0x1a4400987ff0306 0x44049867b05ae) (w 0x1a4433d82d50d22 0x1161ac806e8023 0x1c0404c85f30eed 0x1a842fe861f0e12)) (q (w 0x102c32186490c9a 0x179c1c6814280df 0xb0419983550c3a 0x142c205806f0466) (w 0x882037c37f0062 0x1a2c0ec806f0e72 0x1a240248309004a 0x128c32b40258026))) (q (q (w 0x1a24205806f870e 0x19fc012850b0026 0x160a012c0110d22 0x186c2ef82e50be6) (w 0x136c1c8813f0d42 0x18740ad85e70bd2 0x1e4199821506aa 0x104424d849d0582)) (q (w 0x6f420580130466 0x24e287837f0062 0x36c0cc838f0491 0xb040ed82170366) (w 0x2642f98333038e 0x3b4047877906aa 0x17a42fe858d0c3e 0x192c326857d0b5a)))) (q (q (q (w 0x143c049864f0c92 0x1ce41bf80450d0a 0x102c33f83090062 0x23e13080130d12) (w 0xe1c251808d02f1 0x13cc066839d0432 0x102c07a82510572 0x1a1400986890282)) (q (w 0x94047806f0a1e 0x1a24348840b0022 0x4634880e30026 0x55c0d384f1009d) (w 0x76404d8419018e 0x19ec33f86890cc2 0x3041c486d90806 0x47400e8174804b))) (q (q (w 0x121c2448025013e 0x1b64186812b0242 0xb8c060878d001a 0x22012c0130022) (w 0xd40db81bf010e 0x48a027c78d0a06 0x1984027868b02e6 0x100c34480250e72)) (q (w 0x19ec00882e30182 0x6ac0bf40258026 0x31c13a85bf0362 0x1a24330800f0062) (w 0x1454073824304b2 0x1b4c0d0404f85ce 0x60c031406f8f62 0x63c03e80c10db2))))) (q (q (q (q (w 0x6fc0048503073a 0x1bc21d82bd036e 0x39c345804f006a 0x9434282e70a2a) (w 0x19fc3c680c10806 0x4c33d801105c6 0x7842d98202804b 0x17c437682b10b72)) (q (w 0x4dc01d8019011a 0xd8424d811b0222 0xee006837b0a72 0x3c0d68065018d) (w 0x19ec33f86890cc2 0xea027c0250026 0xee256826b0712 0x1dc26980270601))) (q (q (w 0x3f418e8131096e 0x97408787dd02aa 0x492013c00d03f6 0x38401f40638686) (w 0x19442c7857b0c3e 0x13e42da85bb0d42 0x40201fc5030782 0xcc191810b0792)) (q (w 0x341788339031e 0xe82019c5030306 0x31402f86a1044e 0x134c1ec805d0c52) (w 0x55425b8489097e 0x24401984f1054a 0x4d408982c9007e 0xdfc009803d002e)))) (q (q (q (w 0xb2c1c4845d0306 0x2c006853907d6 0x24411340178a06 0x17c35085bd0742) (w 0x1743148635018a 0x122425f84d307b2 0xa941648155096e 0x4d4019811309e2)) (q (w 0x5c041801b002a 0x11740c1837f0a06 0x14e41f582cb0712 0x77a00ac00b001a) (w 0xf1414686230696 0x1a2c1c7843f0246 0x9c04f8063002a 0x100c36c83eb0596))) (q (q (w 0x60c01d845d0a72 0x4c34484f9001a 0x8bc33d81ad06fe 0x4402782d305c6) (w 0x104012867f0cf6 0xec42424015804a 0xe4200828b0432 0x5e128800d0a06)) (q (w 0xe3c0918577033d 0x100c1f580170d16 0xb8c137866102a2 0x14da00bc0130d12) (w 0x9ac1c4811b00c2 0xb8c040800d002e 0x8640a185e6802f 0xfac199840706aa)))))))) (q (q (q (q (q (q (q (w 0x6e0068539090a 0x13541cd81430c51 0x3fc00d849b04d6 0x6bc34585030072) (w 0xc439c80170d0a 0x198411781d906fe 0xb8c00a826f0102 0x3433f80130d12)) (q (w 0x3a407840158022 0x152400bc00d053e 0x6e33d8011002a 0x79c34382d301dd) (w 0x54008867b0036 0x2b404580428037 0x1a1c02d80550cc2 0x440098689002e))) (q (q (w 0x134200bc01b002a 0x2c1bf81670c6a 0xe041ed8009096e 0xfc41f78095073e) (w 0x14dc330849b04d6 0xa7c137822f0a6a 0x34009868901de 0xfc4093400b8282)) (q (w 0x1a1c166805a804b 0x5400d80170016 0x8a005c67f0022 0x1ba41024011850a) (w 0xcdc0154015847a 0x73c176837c802f 0x127425c82f3020a 0xc6200dc50b06ae)))) (q (q (q (w 0xea416e4023822a 0x56c17f832e804f 0x62c0fe8279079a 0xae0c581fd0566) (w 0xf1c12582f9004d 0xce08b8138804f 0xd3a01cc0a50811 0x33201dc255014a)) (q (w 0x3d412882b903e6 0xf60fe81410026 0x14da01fc18d03d9 0x10e0c6800d0456) (w 0x144a027c00d0139 0x19a02dc0d702fa 0x52a030c365023e 0x46c09b80470042))) (q (q (w 0x440c582850222 0x2c29382d505ae 0x19ec3ff867b05c6 0x11c15183fc8023) (w 0x6d400a83290dd2 0xf44062802e8043 0x41c0cd84890b26 0x10641b08121096e)) (q (w 0x100c11c82250482 0xa6c00781b50042 0x96427c80010cc2 0x62c00882d5030a) (w 0x1a24121850b05ae 0xb8c33d867f0026 0x6dc10740018016 0x82c00a809f03e2))))) (q (q (q (q (w 0x474011820e802b 0x7d42928007013e 0x400a823906c2 0xb5416b81850316) (w 0x4433d82e30016 0x6348867b0ffe 0xc9400c83430439 0x11408d8139026e)) (q (w 0x4c005818b050a 0x149c1af835b04a2 0x5c400d815e800f 0xcd42c9862b0caa) (w 0x78c0a287b30c86 0x104c28584f90a5a 0x1bd43aa4011812a 0x4425182c1037a))) (q (q (w 0x2c1ad83e9000e 0x1a4433f80130d12 0x1e17180010cc2 0x4c13986f50909) (w 0xe435485a4802b 0x128c0d380ff0f22 0xeea00cc045045e 0xd4200dc1f70396)) (q (w 0x5c42cc858f060e 0x7140ee85a30b56 0xf8407b83c10b02 0x1dc19182b50512) (w 0xe0c08983e500ba 0xd9c11c80e50272 0x121400a833306ba 0xc4128801300f2)))) (q (q (q (w 0x5a010c7170316 0x3243a3858f0b16 0x9fc2d583c10976 0x17c0ee81a3074a) (w 0x4bc0e2848d05b6 0x4c29286f9021e 0x5e0ca803109f2 0x2fc2a183f906ed)) (q (w 0x16ac32886a50b32 0x7140ee85a30b4a 0x10ec1f080f70b02 0x1dc19182b50512) (w 0x434089805d00be 0x3cc1b5872b0272 0x8400b836107ca 0x2dc0ca80370036))) (q (q (w 0x9cc04680a507a6 0x128c11780190e2e 0x13e4005818b008a 0x1a4428580130d12) (w 0xb8c00082510cfe 0x1e3308031000e 0xfe43ad802d0f59 0x17fc0b8857d0b12)) (q (w 0xc41d685f90c06 0x1c2c0ea4017812a 0xccc16080110a5a 0x1c2098095002e) (w 0x4c344867f0016 0x198400086910a16 0x160de8004800f 0xd3c09e804d0c15)))))) (q (q (q (q (q (w 0x123c10483ba8033 0xe6c14c83d90272 0x2dc01d8503050e 0xa1400c83d304a6) (w 0x32c345401b8016 0x2342df80c50036 0x62c14280050032 0x1a1400082e30016)) (q (w 0x198400383930062 0x126c008401b8cfe 0xfa41c9801b000a 0x1a2434882e30016) (w 0x19fc33080010026 0xc8c15d4005800e 0x62c00c83d306d2 0x4340a484908023))) (q (q (w 0x5409a849709d6 0x4411c840706c2 0x8f40f0821f0f96 0x121410a82130666) (w 0x19fc0de818500f2 0x1c34286910a16 0x1400986610062 0x4171800b0316)) (q (w 0x104c19980168023 0x6f40c28011090a 0x198400380050726 0x4c34486910cfe) (w 0xe4c02440058002 0x40028007877e 0x634014400185c6 0x2c1718001000b)))) (q (q (q (w 0x7f414d814c8003 0xbfc13d83608023 0x443ff4015878e 0x19ec000800b0282) (w 0x7f403981628023 0xae417f82d50322 0xa141ed83d705ea 0x7f40a082670386)) (q (w 0x2c008867b0002 0xf5c00a82b4802f 0x2c0fe814107b6 0x10541b040158002) (w 0x58c013802b01f6 0x40fe814100da 0x19ec16a800b0322 0x742008c0170022))) (q (q (w 0x54c20282fd0346 0xc541b083c705ba 0x5c00880198472 0x2c0fe81410026) (w 0x1a4433d82d70002 0xffc13482988023 0x1ac03a8139027a 0xa141eb82b505fe)) (q (w 0x62c0fe82670386 0x1ec07f8484802f 0x4e409e836b06ce 0xad400a81eb062a) (w 0x50400b818b03fa 0x4e200dc00b0002 0xf8c14481eb03a6 0x7f4009801b01ba))))) (q (q (q (q (w 0x2c000803d0316 0x50400980170032 0x2c000801103fa 0xf5c15c80f8802f) (w 0x1a440a082670386 0x5c005800103fa 0xbfc17a83ca8033 0x37a00dc19300d2)) (q (w 0x10ec06e868b06e6 0x5407a80f88043 0x2c33f80010042 0x6a00ac0130d12) (w 0xb640de401b83fa 0x10e41ba836f090a 0x64010801b002a 0x4c3448661002e))) (q (q (w 0x400886910cfe 0x5b400880070016 0x460308360800f 0xbd41c581650569) (w 0x70c1eb83db061e 0x13c00681410506 0x154330801106ca 0x13c002805b0d0e)) (q (w 0x1a24000800706ca 0x1c2000c0130016 0x30a002c25705de 0x1e10a801f022e) (w 0x98c09a848b00a5 0x214044807f094a 0xd841a1818f0106 0x1414009800304b6)))) (q (q (q (w 0x3041f5838903da 0xd0c37a80a08007 0x4c01a848505be 0x2e3c68001052a) (w 0x95c20682ef0199 0x4600685050026 0x2200ac3e70909 0x5419f836f0066)) (q (w 0x3143ce828f038a 0x66c2c985a501d6 0x6141b0812b00a2 0x102c28282d7000a) (w 0xc4009800f0d12 0xbbc18282570cc2 0x434882bf0d0a 0x1ffa004c67b0a92))) (q (q (w 0x2400080158212 0x1a4407186910cf6 0x814003820a8013 0xd8411c80510272) (w 0x62c0028305030a 0x19ec00080090ffe 0x1a4416b86910026 0xbbc3ff40058cf6)) (q (w 0x433d8691000a 0x1a4433d8001002a 0x1a42002c67b0a92 0x1633d800505aa) (w 0xc6404183330f4d 0x4001837f0062 0x1b6400986890806 0x19ec00780050182))))))) (q (q (q (w 0x198439c80130cc2 0x2a003c0130d12 0x60c1f580030632 0x15a001c0c10002) (w 0xc9c0ad803505be 0x1e34009801d037e 0x26000829503da 0x941ae804b05ed)) (q (w 0xee40c78059047a 0x4240018009049a 0x141400980c1000e 0x1524002878d0002) (w 0x117418540038cf6 0xfc171868706ca 0x1433d878d0006 0x126c0f281e88007))) (q (q (w 0x3408c80af0b4a 0xc002822f035a 0x1a24330867b001e 0x4402040078026) (w 0x40018005000e 0x10c2a440078b8a 0x1400383130cf6 0x29407f40038006)) (q (w 0x912002c59d0ae2 0x93c148800505b2 0x1a4407180010006 0x198414983c2800b) (w 0x14188868700aa 0x43448003049e 0x26 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h44 h58 h64 h84 h100 h116 h120 h122 h124 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R (R (R u116 (R (R Z2698 u84 84) u100 100) 116) u120 120) u124 124)
  have u114 := (R (R (R u116 (R (R Z2699 u84 84) u100 100) 116) u120 120) u124 124)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u20 := (R (R (R Z3996 u60 60) u84 84) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u36 := (R (R (R Z4111 u60 60) u100 100) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u56 := (R (R (R Z4162 u60 60) u120 120) u124 124)
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have good : Claims4 f s2373542 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1076,Z2325,Z3713⟩,⟨(R u65 Z424 65),Z1373,(R u116 (R u114 Z2583 114) 116),Z4050⟩,⟨Z593,Z1590,(R u121 Z3038 121),Z593⟩,⟨Z795,(R u36 Z2029 36),Z3382,Z795⟩⟩,⟨⟨(R u65 Z70 65),(R u71 Z1169 71),Z2366,Z3763⟩,⟨Z469,Z1473,(R u56 Z2767 56),Z469⟩,⟨Z644,Z1649,(R u121 Z3143 121),Z644⟩,⟨(R u65 Z849 65),(R Z2112 u97 97),Z3488,(R u65 Z849 65)⟩⟩,⟨⟨Z266,Z1235,Z2389,Z3868⟩,⟨Z488,(R u30 Z1508 30),(R u115 Z2850 115),Z488⟩,⟨(R u7 Z710 7),(R u114 Z1758 114),Z3230,(R u7 Z710 7)⟩,⟨(R u114 Z910 114),Z2170,Z3574,(R u114 Z910 114)⟩⟩,⟨⟨(R u7 Z339 7),Z1288,(R (R Z2456 u44 44) u64 64),(R (R Z3957 u60 60) u124 124)⟩,⟨(R Z545 u67 67),Z1559,(R u57 Z2925 57),(R Z545 u67 67)⟩,⟨Z765,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3306,Z765⟩,⟨Z1023,(R (R Z2270 u100 100) u124 124),Z3644,Z1023⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1112,Z2340,Z3719⟩,⟨(R u65 Z431 65),Z1390,(R u116 (R u115 Z2626 115) 116),(R (R Z4137 u60 60) u124 124)⟩,⟨Z597,Z1595,Z3105,Z597⟩,⟨Z799,(R (R (R Z2058 u100 100) u103 103) u120 120),Z3388,Z799⟩⟩,⟨⟨(R u20 Z155 20),Z1182,Z2370,Z3826⟩,⟨Z476,(R Z1494 u94 94),(R u114 Z2786 114),Z476⟩,⟨Z679,(R Z1653 u94 94),Z3158,Z679⟩,⟨(R u20 Z865 20),(R (R Z2140 u44 44) u58 58),Z3512,(R u20 Z865 20)⟩⟩,⟨⟨Z288,(R u57 Z1248 57),Z2409,Z3876⟩,⟨Z499,(R u30 Z1512 30),(R u56 Z2869 56),Z499⟩,⟨(R u7 Z725 7),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R Z3235 u64 64),(R u7 Z725 7)⟩,⟨(R u20 Z922 20),Z2200,Z3579,(R u20 Z922 20)⟩⟩,⟨⟨(R u71 Z363 71),Z1317,(R (R Z2461 u44 44) u64 64),Z3965⟩,⟨(R (R Z569 u28 28) u44 44),Z1569,(R u121 Z2937 121),(R (R Z569 u28 28) u44 44)⟩,⟨Z771,(R u101 Z1933 101),Z3317,Z771⟩,⟨(R Z1046 u5 5),Z2276,Z3654,(R Z1046 u5 5)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1126 u94 94),Z2346,Z3753⟩,⟨Z450,Z1421,(R u115 (R Z2646 u113 113) 115),(R (R Z4165 u60 60) u124 124)⟩,⟨Z626,Z1604,(R u57 Z3116 57),Z626⟩,⟨Z803,(R u57 Z2070 57),Z3432,Z803⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),(R u56 Z1197 56),Z2374,Z3830⟩,⟨Z480,(R Z1498 u94 94),(R u114 Z2798 114),Z480⟩,⟨Z687,(R Z1658 u94 94),Z3187,Z687⟩,⟨(R u20 Z878 20),Z2152,Z3528,(R u20 Z878 20)⟩⟩,⟨⟨Z293,(R u121 Z1268 121),Z2420,Z3880⟩,⟨Z520,(R u30 Z1516 30),(R u56 (R Z2882 u52 52) 56),Z520⟩,⟨(R u71 Z745 71),(R (R (R u36 Z1842 36) u44 44) u52 52),Z3259,(R u71 Z745 71)⟩,⟨(R (R Z964 u67 67) u84 84),Z2218,Z3613,(R (R Z964 u67 67) u84 84)⟩⟩,⟨⟨(R u71 Z368 71),(R Z1338 u122 122),Z2480,Z4000⟩,⟨Z573,Z1581,(R u121 Z2944 121),Z573⟩,⟨Z778,(R u101 Z1937 101),Z3327,Z778⟩,⟨Z1054,(R u101 Z2307 101),Z3663,Z1054⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u71 Z1158 71),Z2359,Z3759⟩,⟨Z455,(R (R Z1442 u84 84) u124 124),(R Z2748 u113 113),Z455⟩,⟨Z632,(R (R Z1631 u28 28) u64 64),(R u121 Z3136 121),Z632⟩,⟨(R u1 Z821 1),(R u121 Z2100 121),Z3437,(R u1 Z821 1)⟩⟩,⟨⟨(R (R (R Z192 u67 67) u84 84) u100 100),(R u56 Z1202 56),Z2380,Z3837⟩,⟨Z484,(R u30 Z1504 30),(R u56 Z2808 56),Z484⟩,⟨(R Z702 u94 94),Z1730,(R (R Z3209 u94 94) u122 122),(R Z702 u94 94)⟩,⟨(R u114 Z899 114),(R Z2166 u122 122),Z3568,(R u114 Z899 114)⟩⟩,⟨⟨(R u71 Z321 71),(R u121 Z1276 121),(R Z2434 u103 103),Z3885⟩,⟨Z526,(R u30 Z1520 30),(R u57 Z2920 57),Z526⟩,⟨(R u71 Z751 71),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3263,(R u71 Z751 71)⟩,⟨(R (R u20 Z993 20) u52 52),Z2222,Z3617,(R (R u20 Z993 20) u52 52)⟩⟩,⟨⟨(R u65 Z415 65),(R Z1363 u28 28),Z2485,Z4018⟩,⟨Z582,Z1585,(R u57 Z3012 57),Z582⟩,⟨Z788,(R u101 Z1941 101),Z3335,Z788⟩,⟨Z1064,(R u101 Z2316 101),Z3707,Z1064⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1099,Z2329,Z3715⟩,⟨(R u65 Z427 65),Z1381,(R u114 Z2586 114),Z4057⟩,⟨Z594,Z1591,(R u121 (R u115 Z3039 115) 121),Z594⟩,⟨Z796,(R u56 (R u36 Z2030 36) 56),Z3384,Z796⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1172 71),Z2367,Z3764⟩,⟨Z470,Z1487,(R u56 Z2768 56),Z470⟩,⟨(R Z647 u69 69),Z1650,(R u121 Z3144 121),(R Z647 u69 69)⟩,⟨(R u65 Z851 65),Z2117,Z3508,(R u65 Z851 65)⟩⟩,⟨⟨(R Z269 u5 5),(R u57 Z1239 57),Z2392,Z3873⟩,⟨Z490,(R u30 Z1509 30),(R (R Z2856 u103 103) u120 120),Z490⟩,⟨(R u7 Z713 7),(R (R Z1760 u97 97) u100 100),(R Z3232 u64 64),(R u7 Z713 7)⟩,⟨(R Z911 u84 84),Z2190,Z3575,(R Z911 u84 84)⟩⟩,⟨⟨(R u7 Z341 7),(R u30 Z1305 30),(R (R Z2458 u44 44) u64 64),Z3961⟩,⟨Z546,Z1560,(R u57 Z2928 57),Z546⟩,⟨Z768,(R u37 Z1915 37),(R (R Z3311 u120 120) u124 124),Z768⟩,⟨Z1024,(R (R Z2273 u100 100) u124 124),Z3645,Z1024⟩⟩⟩,⟨⟨⟨Z35,Z1121,Z2341,Z3722⟩,⟨Z436,Z1391,(R u116 (R u115 Z2627 115) 116),(R (R Z4144 u60 60) u124 124)⟩,⟨Z598,Z1597,(R u57 Z3106 57),Z598⟩,⟨Z800,(R (R (R Z2060 u100 100) u103 103) u120 120),Z3390,Z800⟩⟩,⟨⟨(R u36 (R u20 Z157 20) 36),(R u20 Z1183 20),Z2371,Z3827⟩,⟨Z477,(R Z1495 u94 94),Z2788,Z477⟩,⟨Z680,(R Z1654 u94 94),(R u30 Z3178 30),Z680⟩,⟨(R u20 Z866 20),(R (R Z2141 u44 44) u58 58),Z3514,(R u20 Z866 20)⟩⟩,⟨⟨Z289,(R u57 Z1250 57),Z2411,Z3877⟩,⟨Z503,(R u30 Z1513 30),(R u56 Z2875 56),Z503⟩,⟨(R u71 Z739 71),(R u36 Z1822 36),(R Z3236 u64 64),(R u71 Z739 71)⟩,⟨(R u115 Z956 115),Z2201,Z3589,(R u115 Z956 115)⟩⟩,⟨⟨(R u71 Z364 71),Z1328,Z2464,Z3972⟩,⟨(R (R Z570 u28 28) u44 44),Z1571,(R u121 Z2938 121),(R (R Z570 u28 28) u44 44)⟩,⟨Z774,(R u101 Z1934 101),Z3319,Z774⟩,⟨Z1050,(R u37 Z2278 37),Z3656,Z1050⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1127 u94 94),Z2348,Z3756⟩,⟨Z452,Z1423,Z2700,(R (R Z4166 u60 60) u124 124)⟩,⟨Z628,Z1606,(R u57 Z3117 57),Z628⟩,⟨Z804,(R u57 Z2074 57),Z3433,Z804⟩⟩,⟨⟨Z178,(R u20 Z1199 20),Z2375,Z3831⟩,⟨Z481,(R u30 Z1501 30),Z2799,Z481⟩,⟨Z696,Z1712,(R Z3205 u122 122),Z696⟩,⟨(R Z889 u50 50),Z2158,Z3531,(R Z889 u50 50)⟩⟩,⟨⟨(R Z296 u69 69),(R u121 Z1270 121),Z2427,Z3881⟩,⟨Z522,(R u30 Z1517 30),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z522⟩,⟨(R u71 Z746 71),(R (R (R u36 Z1843 36) u44 44) u52 52),Z3260,(R u71 Z746 71)⟩,⟨(R u20 Z973 20),Z2219,Z3614,(R u20 Z973 20)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z1339 u94 94) u122 122),Z2482,Z4001⟩,⟨Z575,Z1582,(R (R u121 (R Z2945 u113 113) 121) u122 122),Z575⟩,⟨Z782,(R u101 Z1938 101),Z3328,Z782⟩,⟨Z1056,(R u101 Z2310 101),Z3665,Z1056⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u71 Z1163 71),Z2361,Z3760⟩,⟨Z456,(R (R Z1444 u84 84) u124 124),Z2753,Z456⟩,⟨Z635,Z1639,(R u121 Z3137 121),Z635⟩,⟨(R u1 Z827 1),(R u121 Z2102 121),Z3439,(R u1 Z827 1)⟩⟩,⟨⟨Z247,Z1210,Z2382,Z3854⟩,⟨Z485,(R u30 Z1505 30),(R u56 Z2815 56),Z485⟩,⟨(R Z703 u94 94),(R u114 Z1755 114),(R (R Z3210 u94 94) u122 122),(R Z703 u94 94)⟩,⟨Z907,(R Z2167 u122 122),Z3569,Z907⟩⟩,⟨⟨(R u71 Z330 71),(R u121 Z1277 121),Z2435,Z3886⟩,⟨Z529,Z1553,(R u57 Z2921 57),Z529⟩,⟨Z754,(R u101 Z1891 101),Z3293,Z754⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z2250,Z3618,(R (R (R u20 Z994 20) u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z418 65),(R Z1364 u28 28),Z2487,(R (R Z4031 u60 60) u124 124)⟩,⟨Z588,Z1586,(R u57 Z3015 57),Z588⟩,⟨Z790,(R u36 Z2022 36),Z3337,Z790⟩,⟨Z1067,(R u101 Z2317 101),Z3708,Z1067⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1105,Z2330,Z3716⟩,⟨(R u65 Z428 65),Z1388,(R (R u114 (R Z2592 u113 113) 114) u122 122),(R (R Z4062 u60 60) u124 124)⟩,⟨Z595,Z1592,(R u121 (R u115 Z3040 115) 121),Z595⟩,⟨Z797,(R u56 Z2031 56),Z3385,Z797⟩⟩,⟨⟨Z87,(R u71 Z1175 71),Z2368,Z3774⟩,⟨Z472,Z1490,(R u56 Z2769 56),Z472⟩,⟨(R Z651 u69 69),Z1651,(R u121 Z3149 121),(R Z651 u69 69)⟩,⟨(R Z859 u113 113),Z2135,Z3509,(R Z859 u113 113)⟩⟩,⟨⟨Z285,(R u57 Z1242 57),(R Z2404 u39 39),Z3874⟩,⟨Z493,(R u30 Z1510 30),(R u56 Z2862 56),Z493⟩,⟨(R u7 Z714 7),Z1765,(R Z3233 u64 64),(R u7 Z714 7)⟩,⟨Z917,(R Z2191 u44 44),Z3577,Z917⟩⟩,⟨⟨Z360,(R (R Z1312 u28 28) u58 58),(R Z2459 u64 64),Z3963⟩,⟨Z547,Z1564,(R (R u57 Z2929 57) u58 58),Z547⟩,⟨Z769,Z1931,(R Z3313 u124 124),Z769⟩,⟨Z1028,(R (R Z2274 u100 100) u124 124),Z3651,Z1028⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z1123 u94 94),Z2342,Z3724⟩,⟨Z440,Z1392,(R u116 (R u115 Z2629 115) 116),Z4145⟩,⟨Z599,Z1598,(R u57 Z3111 57),Z599⟩,⟨Z801,Z2064,Z3392,Z801⟩⟩,⟨⟨(R u20 Z158 20),(R u20 Z1193 20),Z2372,Z3828⟩,⟨Z478,(R Z1496 u94 94),(R u114 Z2796 114),Z478⟩,⟨Z682,(R Z1655 u94 94),(R (R Z3179 u58 58) u64 64),Z682⟩,⟨(R u20 Z875 20),(R (R Z2143 u44 44) u58 58),Z3515,(R u20 Z875 20)⟩⟩,⟨⟨Z290,(R u57 Z1251 57),Z2414,Z3878⟩,⟨Z509,(R u30 Z1514 30),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z509⟩,⟨(R u71 Z740 71),(R u36 Z1831 36),Z3246,(R u71 Z740 71)⟩,⟨(R u115 Z958 115),Z2209,Z3591,(R u115 Z958 115)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1336 u94 94) u122 122),Z2471,(R (R Z3977 u60 60) u124 124)⟩,⟨(R (R Z571 u28 28) u44 44),Z1572,(R u121 Z2940 121),(R (R Z571 u28 28) u44 44)⟩,⟨Z776,(R u101 Z1935 101),Z3321,Z776⟩,⟨Z1051,Z2299,Z3658,Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1128 u94 94),Z2356,Z3757⟩,⟨Z453,Z1426,(R u101 Z2736 101),Z453⟩,⟨Z629,(R u30 Z1608 30),(R u57 Z3118 57),Z629⟩,⟨Z811,(R u121 Z2093 121),Z3434,Z811⟩⟩,⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),(R u56 (R u20 Z1200 20) 56),Z2376,Z3832⟩,⟨Z482,(R u30 Z1502 30),(R Z2803 u120 120),Z482⟩,⟨(R Z699 u94 94),(R u36 Z1723 36),(R (R Z3206 u94 94) u122 122),(R Z699 u94 94)⟩,⟨Z895,Z2161,Z3563,Z895⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u121 Z1271 121),(R Z2432 u103 103),Z3882⟩,⟨Z523,(R u30 Z1518 30),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z523⟩,⟨(R u71 Z748 71),(R (R (R u36 Z1844 36) u44 44) u52 52),Z3261,(R u71 Z748 71)⟩,⟨(R u20 Z982 20),Z2220,Z3615,(R u20 Z982 20)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z1340 u94 94) u122 122),Z2483,(R (R Z4014 u60 60) u124 124)⟩,⟨Z579,Z1583,Z2999,Z579⟩,⟨Z785,(R u101 Z1939 101),Z3332,Z785⟩,⟨Z1058,(R u101 Z2311 101),Z3670,Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u71 Z1165 71),Z2362,Z3761⟩,⟨Z459,(R (R Z1445 u84 84) u124 124),(R u56 Z2755 56),Z459⟩,⟨Z637,Z1641,(R u121 Z3138 121),Z637⟩,⟨(R u65 Z840 65),(R u121 Z2106 121),Z3446,(R u65 Z840 65)⟩⟩,⟨⟨Z259,Z1222,Z2385,Z3861⟩,⟨Z486,(R u30 Z1506 30),(R u115 Z2843 115),Z486⟩,⟨(R Z704 u94 94),Z1756,Z3211,(R Z704 u94 94)⟩,⟨(R u114 Z908 114),(R Z2168 u122 122),Z3570,(R u114 Z908 114)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u121 Z1279 121),Z2439,Z3939⟩,⟨Z535,Z1554,(R u57 Z2922 57),Z535⟩,⟨Z758,(R u101 Z1892 101),Z3294,Z758⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),Z2253,Z3619,(R (R (R u20 Z995 20) u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z421 65),(R Z1365 u28 28),(R (R (R Z2511 u33 33) u50 50) u51 51),Z4034⟩,⟨Z591,Z1588,(R u121 (R u115 Z3036 115) 121),Z591⟩,⟨Z791,(R u56 Z2025 56),Z3339,Z791⟩,⟨(R Z1072 u69 69),(R u101 Z2320 101),Z3710,(R Z1072 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1108,Z2335,Z3718⟩,⟨(R u65 Z430 65),Z1389,(R u116 (R u115 Z2625 115) 116),(R (R Z4076 u60 60) u124 124)⟩,⟨Z596,Z1594,(R u121 Z3041 121),Z596⟩,⟨Z798,Z2052,Z3386,Z798⟩⟩,⟨⟨Z141,Z1177,Z2369,Z3823⟩,⟨Z473,Z1493,(R u114 Z2784 114),Z473⟩,⟨Z652,Z1652,(R u121 Z3150 121),Z652⟩,⟨Z864,(R (R Z2138 u44 44) u58 58),Z3510,Z864⟩⟩,⟨⟨Z287,(R u57 Z1245 57),(R Z2408 u39 39),Z3875⟩,⟨Z496,(R u30 Z1511 30),(R u56 Z2863 56),Z496⟩,⟨(R u7 Z723 7),(R (R (R (R Z1791 u3 3) u33 33) u39 39) u51 51),(R Z3234 u64 64),(R u7 Z723 7)⟩,⟨(R u20 Z919 20),(R Z2193 u44 44),Z3578,(R u20 Z919 20)⟩⟩,⟨⟨(R u71 Z361 71),Z1316,(R (R Z2460 u44 44) u64 64),Z3964⟩,⟨Z548,Z1566,(R u121 Z2935 121),Z548⟩,⟨Z770,(R u101 Z1932 101),(R (R Z3315 u120 120) u124 124),Z770⟩,⟨Z1032,(R (R Z2275 u100 100) u124 124),Z3652,Z1032⟩⟩⟩,⟨⟨⟨Z61,(R Z1124 u94 94),Z2345,Z3739⟩,⟨Z444,Z1393,(R u116 (R u115 Z2630 115) 116),(R (R Z4150 u60 60) u124 124)⟩,⟨(R Z621 u5 5),Z1600,(R u57 Z3112 57),(R Z621 u5 5)⟩,⟨Z802,(R u57 Z2067 57),Z3395,Z802⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),(R u56 (R u20 Z1195 20) 56),Z2373,Z3829⟩,⟨Z479,(R Z1497 u94 94),(R u114 Z2797 114),Z479⟩,⟨Z685,(R Z1656 u94 94),Z3186,Z685⟩,⟨(R u20 Z876 20),Z2147,Z3524,(R u20 Z876 20)⟩⟩,⟨⟨Z291,(R u121 Z1265 121),Z2418,Z3879⟩,⟨Z512,(R u30 Z1515 30),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z512⟩,⟨(R u71 Z742 71),(R (R (R u36 Z1839 36) u44 44) u52 52),Z3258,(R u71 Z742 71)⟩,⟨(R u115 Z961 115),Z2217,Z3594,(R u115 Z961 115)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1337 u94 94) u122 122),Z2473,Z3979⟩,⟨(R (R Z572 u28 28) u44 44),Z1580,(R u121 Z2941 121),(R (R Z572 u28 28) u44 44)⟩,⟨Z777,(R u101 Z1936 101),Z3322,Z777⟩,⟨Z1053,(R u101 Z2304 101),Z3660,Z1053⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u7 Z1139 7),Z2358,Z3758⟩,⟨Z454,Z1432,(R u101 Z2742 101),Z454⟩,⟨Z631,(R u30 Z1609 30),(R u121 Z3132 121),Z631⟩,⟨(R u1 Z814 1),(R u121 Z2096 121),Z3436,(R u1 Z814 1)⟩⟩,⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),(R u56 (R u20 Z1201 20) 56),Z2377,Z3835⟩,⟨Z483,(R u30 Z1503 30),Z2806,Z483⟩,⟨(R Z701 u94 94),(R u36 Z1727 36),(R (R Z3207 u94 94) u122 122),(R Z701 u94 94)⟩,⟨(R u114 Z897 114),(R Z2164 u122 122),Z3564,(R u114 Z897 114)⟩⟩,⟨⟨(R u71 Z320 71),(R u121 Z1274 121),(R Z2433 u103 103),Z3883⟩,⟨Z525,(R u30 Z1519 30),(R u57 Z2919 57),Z525⟩,⟨(R u71 Z749 71),(R u37 Z1885 37),Z3262,(R u71 Z749 71)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z2221,Z3616,(R (R (R u20 Z992 20) u28 28) u52 52)⟩⟩,⟨⟨Z386,Z1341,Z2484,Z4016⟩,⟨Z580,Z1584,(R u57 Z3011 57),Z580⟩,⟨Z787,(R u101 Z1940 101),Z3333,Z787⟩,⟨Z1060,(R u101 Z2313 101),Z3674,Z1060⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u71 Z1167 71),Z2365,Z3762⟩,⟨Z467,Z1447,(R u56 Z2757 56),Z467⟩,⟨Z641,Z1642,(R u121 Z3142 121),Z641⟩,⟨(R u65 Z843 65),(R u121 Z2109 121),Z3469,(R u65 Z843 65)⟩⟩,⟨⟨Z263,(R (R Z1233 u84 84) u120 120),Z2388,Z3866⟩,⟨Z487,(R u30 Z1507 30),(R u115 Z2845 115),Z487⟩,⟨Z705,(R u114 Z1757 114),Z3228,Z705⟩,⟨(R u114 Z909 114),(R Z2169 u122 122),Z3572,(R u114 Z909 114)⟩⟩,⟨⟨Z334,(R u121 Z1280 121),Z2444,Z3941⟩,⟨(R Z540 u67 67),Z1557,(R u57 Z2924 57),(R Z540 u67 67)⟩,⟨Z759,(R u101 Z1901 101),Z3300,Z759⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z2262,Z3620,(R (R (R u20 Z996 20) u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z422 65),(R Z1366 u28 28),(R u116 (R u114 Z2579 114) 116),(R (R Z4047 u60 60) u124 124)⟩,⟨Z592,Z1589,(R u121 Z3037 121),Z592⟩,⟨Z794,(R u56 (R u36 Z2028 36) 56),Z3380,Z794⟩,⟨(R Z1075 u69 69),(R u101 Z2322 101),Z3712,(R Z1075 u69 69)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
