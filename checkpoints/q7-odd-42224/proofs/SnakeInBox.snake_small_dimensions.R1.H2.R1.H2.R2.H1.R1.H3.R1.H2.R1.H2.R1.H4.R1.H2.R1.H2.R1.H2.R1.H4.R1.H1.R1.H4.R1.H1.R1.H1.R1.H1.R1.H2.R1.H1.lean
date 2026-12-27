import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2478454 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 69827243663455) (lf 155653) (lf 155653)) (node (lf 29139809902627) (lf 117659958689846) (lf 29139809902627) (lf 29139809902627)) (lf 35738222026805) (lf 68725987057693)) (node (node (lf 253969) (lf 3522841) (lf 253969) (lf 253969)) (lf 10920940888539839889416) (lf 106115691405487) (lf 7181475939)) (node (node (lf 819742003801809042) (lf 3244363) (lf 819742003801809042) (lf 819742003801809042)) (lf 3288719403) (lf 125907840311429) (lf 128108541542600)) (node (node (lf 6375596059) (lf 105563317338136) (lf 6375596059) (lf 6375596059)) (lf 1387141674136010772) (lf 5704933445) (lf 13651140118577370775602))) (node (node (node (lf 4630683653) (lf 9445881521099197104318) (lf 4630683653) (lf 4630683653)) (node (lf 95119098552483) (lf 139650460008506) (lf 95119098552483) (lf 95119098552483)) (lf 33538661785629) (lf 139103322218653)) (node (node (lf 10805715081) (lf 3375401) (lf 10805715081) (lf 10805715081)) (lf 1400875) (lf 9371810785588751483038) (lf 13134568226422340206660)) (node (node (lf 828750302635278472) (lf 3490145) (lf 828750302635278472) (lf 828750302635278472)) (lf 12819226791) (lf 114912455614661) (lf 16040943843)) (node (node (lf 35736342749213) (lf 116558702215196) (lf 35736342749213) (lf 35736342749213)) (lf 105015777091735) (lf 5839151175) (lf 974903))) (node (node (node (lf 40134926016521) (lf 3252619) (lf 40134926016521) (lf 40134926016521)) (node (lf 6641602578041397330052) (lf 138551887888456) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115557138589) (lf 123710025195735)) (node (node (lf 945853788618670227) (lf 3473717) (lf 945853788618670227) (lf 945853788618670227)) (lf 1053937981860438178) (lf 141300197744825) (lf 108203214782563847118798886)) (node (node (lf 981886983952629915) (lf 3285391) (lf 981886983952629915) (lf 981886983952629915)) (lf 106114751783081) (lf 7315497029) (lf 130307900350637)) (node (node (lf 88521223381137) (lf 125355600674856) (lf 88521223381137) (lf 88521223381137)) (lf 106115288703145) (lf 712729) (lf 8389615707))) (node (node (node (lf 24740957921293) (lf 3178765) (lf 24740957921293) (lf 24740957921293)) (node (lf 127005338443943) (lf 138553498501216) (lf 127005338443943) (lf 127005338443943)) (lf 35738356244511) (lf 12986944728738600452128)) (node (node (lf 30238650343447) (lf 3350935) (lf 30238650343447) (lf 30238650343447)) (lf 130304007577771) (lf 55530505183301) (lf 1908841)) (node (node (lf 121506572230797) (lf 3391869) (lf 121506572230797) (lf 121506572230797)) (lf 3959840803) (lf 123709085556881) (lf 140203773485287)) (node (node (lf 6644080675) (lf 138550008840236) (lf 6644080675) (lf 6644080675)) (lf 138001528627387) (lf 14832853203) (lf 2072701)))) (node (node (node (node (lf 1335429) (lf 14093884496544365527102) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 1490998) (lf 55528894275619) (lf 55528894275619)) (lf 33539064504365) (lf 105180088500219139439820828)) (node (node (lf 1433759) (lf 3391773) (lf 1433759) (lf 1433759)) (lf 97318121824393) (lf 106115691372703) (lf 15504023779)) (node (node (lf 1677910037) (lf 3457357) (lf 1677910037) (lf 1677910037)) (lf 3154468903) (lf 1026937276964839556) (lf 1925227)) (node (node (lf 10805829787) (lf 123155503644696) (lf 10805829787) (lf 10805829787)) (lf 101167217918116) (lf 6241820741) (lf 2023603))) (node (node (node (lf 11074084997) (lf 141304359002305) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565667) (lf 123158187999296) (lf 125905692565667) (lf 125905692565667)) (lf 95509714816837451367415836) (lf 139103053652125)) (node (node (lf 14027071633) (lf 3522857) (lf 14027071633) (lf 14027071633)) (lf 10994736874783114616866) (lf 35738356260913) (lf 13134568226422339960868)) (node (node (lf 32437539397651) (lf 3424613) (lf 32437539397651) (lf 32437539397651)) (lf 1450033) (lf 1044949476249747652) (lf 9224444023324234498218)) (node (node (lf 53330676293661) (lf 1277980) (lf 53330676293661) (lf 53330676293661)) (lf 7010591510958326464662) (lf 5839052823) (lf 7986798647))) (node (node (node (lf 92918464454789) (lf 3318163) (lf 92918464454789) (lf 92918464454789)) (node (lf 8412526040113757855876) (lf 125358553464916) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139101174472861) (lf 140202833862815)) (node (node (lf 46732801122323) (lf 3408183) (lf 46732801122323) (lf 46732801122323)) (lf 59926672416811) (lf 141300197728441) (lf 128108608413863)) (node (node (lf 51129505521691) (lf 3359091) (lf 51129505521691) (lf 51129505521691)) (lf 106114751733905) (lf 14027432133) (lf 130307497500845)) (node (node (lf 123705863938193) (lf 139649252048936) (lf 123705863938193) (lf 123705863938193)) (lf 864792845495992488) (lf 696345) (lf 8523833403))) (node (node (node (lf 9887797121270329483268) (lf 3244303) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 127005875364007) (lf 138553766936676) (lf 127005875364007) (lf 127005875364007)) (lf 69823350956087) (lf 141302345490641)) (node (node (lf 47832447049751) (lf 3506497) (lf 47832447049751) (lf 47832447049751)) (lf 103915460059277) (lf 46734412128261) (lf 7047274569)) (node (node (lf 990879889489084556) (lf 3539325) (lf 990879889489084556) (lf 990879889489084556)) (lf 12148170899) (lf 123159329734800) (lf 139654017663206)) (node (node (lf 11208532131) (lf 109963242962996) (lf 11208532131) (lf 11208532131)) (lf 105015911276699) (lf 16846151899) (lf 1711436586065559612)))) (node (node (node (node (lf 872488965) (lf 141304358887647) (lf 872488965) (lf 872488965)) (node (lf 29139809902597) (lf 109963645616186) (lf 29139809902597) (lf 29139809902597)) (lf 68723570860077) (lf 139103053766869)) (node (node (lf 2214731785) (lf 3178785) (lf 2214731785) (lf 2214731785)) (lf 101716705222793) (lf 105015911309487) (lf 15504007331)) (node (node (lf 2214797321) (lf 3490133) (lf 2214797321) (lf 2214797321)) (lf 7449468967) (lf 127008023060679) (lf 7315742763)) (node (node (lf 10671579287) (lf 139648178307096) (lf 10671579287) (lf 10671579287)) (lf 30239992635415) (lf 12544200348022960848916) (lf 1859795))) (node (node (node (lf 13221798021) (lf 141304291885248) (lf 13221798021) (lf 13221798021)) (node (lf 125905692598437) (lf 138551351017536) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472891) (lf 9298167940976811278492)) (node (node (lf 1543675923) (lf 3391789) (lf 1543675923) (lf 1543675923)) (lf 102816082665643) (lf 11806208975238779502624) (lf 1062977070778040516)) (node (node (lf 10404369013426501148690) (lf 3457383) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 35737416605737) (lf 1044949476249731208) (lf 68726792478765)) (node (node (lf 87046200935750735069642768) (lf 98967321215016) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 9076653869361651826838) (lf 999917328870719638) (lf 17114783927))) (node (node (node (lf 92919001391241) (lf 3449251) (lf 92919001391241) (lf 92919001391241)) (node (lf 56628003282983) (lf 139652204838996) (lf 56628003282983) (lf 56628003282983)) (lf 139100905906333) (lf 1008928926708973726)) (node (node (lf 29139004465157) (lf 3359035) (lf 29139004465157) (lf 29139004465157)) (lf 59927477755949) (lf 141300197630113) (lf 131407143297191)) (node (node (lf 51129505521685) (lf 3408249) (lf 51129505521685) (lf 51129505521685)) (lf 1466419) (lf 15906480325) (lf 1067481769849749676)) (node (node (lf 123708011454617) (lf 105564659515436) (lf 123708011454617) (lf 123708011454617)) (lf 1531963) (lf 598041) (lf 16980599019))) (node (node (node (lf 112710479126669) (lf 3490065) (lf 112710479126669) (lf 112710479126669)) (node (lf 1035927981531660455) (lf 139653412798566) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 34638576148511) (lf 1153045214564942032)) (node (node (lf 100615582834835) (lf 3195205) (lf 100615582834835) (lf 100615582834835)) (lf 130303739076749) (lf 117111747322053) (lf 7047258153)) (node (node (lf 990895282853224588) (lf 3441023) (lf 990895282853224588) (lf 990895282853224588)) (lf 12550824099) (lf 14430150867) (lf 1007735)) (node (node (lf 11476983971) (lf 126455917625396) (lf 11476983971) (lf 11476983971)) (lf 138001260044443) (lf 9224371956933029675162) (lf 141304224653533)))) (node (node (node (node (lf 1409392645) (lf 140203773386943) (lf 1409392645) (lf 1409392645)) (node (lf 55528894341157) (lf 125356808634426) (lf 55528894341157) (lf 55528894341157)) (lf 68723839311925) (lf 139103322218709)) (node (node (lf 5436088337) (lf 3211559) (lf 5436088337) (lf 5436088337)) (lf 8560081976655523119240) (lf 140200551866527) (lf 59930162520133)) (node (node (lf 828750302635278472) (lf 3244383) (lf 828750302635278472) (lf 828750302635278472)) (lf 16040468655) (lf 1646665) (lf 16040960235)) (node (node (lf 14966579351) (lf 100066027552796) (lf 14966579351) (lf 14966579351)) (lf 11437512780695877238806) (lf 14295908548) (lf 2023543))) (node (node (node (lf 22541129293829) (lf 3187075) (lf 22541129293829) (lf 22541129293829)) (node (lf 99517413499013) (lf 123158724870216) (lf 99517413499013) (lf 99517413499013)) (lf 103916399599773) (lf 69825498701915)) (node (node (lf 10403111059) (lf 3309873) (lf 10403111059) (lf 10403111059)) (lf 102816082649251) (lf 106115691421873) (lf 1062977070777794724)) (node (node (lf 102815008776339) (lf 3178861) (lf 102815008776339) (lf 102815008776339)) (lf 11215841098488869093392) (lf 1925339) (lf 68726792233005)) (node (node (lf 123705863954589) (lf 109962437656616) (lf 123705863954589) (lf 123705863954589)) (lf 101717107974297) (lf 9076798001593970114710) (lf 25233899624))) (node (node (node (lf 756688309946753156) (lf 3547567) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 10847144907794660253730) (lf 1753174) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 9298023808193998979228) (lf 6510338141)) (node (node (lf 83418980732527781374738436) (lf 3178813) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 90673421238059478307602444) (lf 9445602264933595480224) (lf 8781695141208057757862)) (node (node (lf 85837127663781805736280076) (lf 3539321) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 3557187603) (lf 15906480269) (lf 69826438324327)) (node (node (lf 1335331) (lf 123156845821996) (lf 1335331) (lf 1335331)) (lf 94905178124558541550665754) (lf 6241869851) (lf 17114816731))) (node (node (node (lf 918820095555379332) (lf 3211543) (lf 918820095555379332) (lf 918820095555379332)) (lf 57727649128487) (lf 69823216672815) (lf 1153045214564843680)) (node (node (lf 118209782161559) (lf 3227975) (lf 118209782161559) (lf 118209782161559)) (lf 8707655931444491223180) (lf 117111478853765) (lf 128108608659657)) (node (node (lf 4228128799) (lf 94568200896536) (lf 4228128799) (lf 4228128799)) (lf 1387141674136125476) (lf 14430134419) (lf 1007699)) (node (node (lf 15235113123) (lf 102266795671606) (lf 15235113123) (lf 15235113123)) (lf 9224227824150619963546) (lf 68725718605909) (lf 1153060609606779068))))) (node (node (node (node (node (lf 286725) (lf 14093884496544902529118) (lf 286725) (lf 286725)) (node (lf 55528088969251) (lf 123157516910646) (lf 55528088969251) (lf 55528088969251)) (lf 35738222026797) (lf 68725718556749)) (node (node (lf 148437157003280) (lf 3195163) (lf 148437157003280) (lf 148437157003280)) (lf 10920940892388331929608) (lf 106115691405471) (lf 6778806307)) (node (node (lf 963857191877664914) (lf 3260747) (lf 963857191877664914) (lf 963857191877664914)) (lf 3288719399) (lf 125908377182341) (lf 128108541542568)) (node (node (lf 4228112407) (lf 109961363914776) (lf 4228112407) (lf 4228112407)) (lf 103915996995749) (lf 5704933397) (lf 2056439))) (node (node (node (lf 4630814725) (lf 9445881518900173848766) (lf 4630814725) (lf 4630814725)) (node (lf 99517145063587) (lf 109964048269376) (lf 99517145063587) (lf 99517145063587)) (lf 68723570810925) (lf 139103053717709)) (node (node (lf 11879456905) (lf 3408169) (lf 11879456905) (lf 11879456905)) (lf 32438747504683) (lf 9371810785588483047582) (lf 13134568226422340206628)) (node (node (lf 101165808427144) (lf 3514795) (lf 101165808427144) (lf 101165808427144)) (lf 16040452263) (lf 128106595147973) (lf 16846282987)) (node (node (lf 53330676293663) (lf 117658213859356) (lf 53330676293663) (lf 53330676293663)) (lf 101717107859607) (lf 5839151127) (lf 8523800679))) (node (node (node (lf 40134926082057) (lf 3260675) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412526040113757855906) (lf 139651399532616) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 139101174472885) (lf 140202833862875)) (node (node (lf 29138736029715) (lf 3506485) (lf 29138736029715) (lf 29138736029715)) (lf 1053944579064430763) (lf 141300197744817) (lf 108203214755541699262988326)) (node (node (lf 981886983818403986) (lf 3309935) (lf 981886983818403986) (lf 981886983818403986)) (lf 106114751766697) (lf 5167947789) (lf 139104127639725)) (node (node (lf 106113677893785) (lf 126455112319016) (lf 106113677893785) (lf 106113677893785)) (lf 106115288703129) (lf 794709) (lf 8389615675))) (node (node (node (lf 42333143965709) (lf 3260685) (lf 42333143965709) (lf 42333143965709)) (node (lf 127005875314855) (lf 139653010145376) (lf 127005875314855) (lf 127005875314855)) (lf 69823350956091) (lf 123710025212113)) (node (node (lf 47832447000599) (lf 3375425) (lf 47832447000599) (lf 47832447000599)) (lf 103915460059301) (lf 55531042054213) (lf 7047274597)) (node (node (lf 121508719763613) (lf 3416479) (lf 121508719763613) (lf 121508719763613)) (lf 12282405043) (lf 123709085524113) (lf 131407411994799)) (node (node (lf 2886000675) (lf 100067638165556) (lf 2886000675) (lf 2886000675)) (lf 103916399648939) (lf 16846135515) (lf 68727732019261)))) (node (node (node (node (lf 1335443) (lf 14093884494345342271550) (lf 1335443) (lf 1335443)) (node (lf 29140078370853) (lf 138550679928886) (lf 29140078370853) (lf 29140078370853)) (lf 33539064504349) (lf 123709890978005)) (node (node (lf 11678236816) (lf 3440925) (lf 11678236816) (lf 11678236816)) (lf 101716168335497) (lf 140200686117047) (lf 15772459235)) (node (node (lf 2214797335) (lf 3211601) (lf 2214797335) (lf 2214797335)) (lf 4228243499) (lf 1630279) (lf 7449976939)) (node (node (lf 10805829783) (lf 125354526933016) (lf 10805829783) (lf 10805829783)) (lf 103366241173668) (lf 6241820693) (lf 2056419))) (node (node (node (lf 13221568645) (lf 141304358772929) (lf 13221568645) (lf 13221568645)) (node (lf 125906229436579) (lf 125357211287616) (lf 125906229436579) (lf 125906229436579)) (lf 106115557187765) (lf 9298167940976811344076)) (node (node (lf 14027202705) (lf 3195179) (lf 14027202705) (lf 14027202705)) (lf 10994736881380318609451) (lf 35738356162593) (lf 130307766132933)) (node (node (lf 50031738724379) (lf 3457381) (lf 50031738724379) (lf 50031738724379)) (lf 26941189365801) (lf 936859236700815496) (lf 1941613)) (node (node (lf 35736342700049) (lf 138548935098396) (lf 35736342700049) (lf 35736342700049)) (lf 9076653869361651925158) (lf 52232641372183) (lf 7986667575))) (node (node (node (lf 92919001325701) (lf 3326211) (lf 92919001325701) (lf 92919001325701)) (node (lf 1368103) (lf 126458065109076) (lf 1368103) (lf 1368103)) (lf 103915996946589) (lf 140202699612375)) (node (node (lf 29139004497941) (lf 3424567) (lf 29139004497941) (lf 29139004497941)) (lf 59926403964965) (lf 106115557105825) (lf 131407143526599)) (node (node (lf 51129237069845) (lf 3391859) (lf 51129237069845) (lf 51129237069845)) (lf 797232803100295312) (lf 14832771277) (lf 139104127393965)) (node (node (lf 123708011454621) (lf 98967589650476) (lf 123708011454621) (lf 123708011454621)) (lf 833265998702641304) (lf 794697) (lf 8255266875))) (node (node (node (lf 86321394720901) (lf 3260687) (lf 86321394720901) (lf 86321394720901)) (node (lf 819750800968704162) (lf 139653278580836) (lf 819750800968704162) (lf 819750800968704162)) (lf 69823350956079) (lf 141302345474257)) (node (node (lf 10256632915856673923090) (lf 3522881) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 130303739125901) (lf 55530505150469) (lf 7047274537)) (node (node (lf 990895282853224602) (lf 3359103) (lf 990895282853224602) (lf 990895282853224602)) (lf 12550856883) (lf 1728595) (lf 131407344877742)) (node (node (lf 11476967587) (lf 116560312827956) (lf 11476967587) (lf 11476967587)) (lf 105015911211163) (lf 14967070875) (lf 14020088513050138345532)))) (node (node (node (node (lf 1409359877) (lf 141304358887615) (lf 1409359877) (lf 1409359877)) (node (lf 55528894308389) (lf 116560715481146) (lf 55528894308389) (lf 55528894308389)) (lf 68723570860061) (lf 121510733455517)) (node (node (lf 3288473609) (lf 3359011) (lf 3288473609) (lf 3288473609)) (lf 128104984289417) (lf 105015911309471) (lf 15772442787)) (node (node (lf 10330320810210796666888) (lf 3277149) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 7449600047) (lf 14362935495) (lf 7449960547)) (node (node (lf 12819095707) (lf 92369446043676) (lf 12819095707) (lf 12819095707)) (lf 11437260579116744491030) (lf 121510330785989) (lf 1859763))) (node (node (node (lf 882795696314450053) (lf 141304291655872) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 99517145063557) (lf 139650862661696) (lf 99517145063557) (lf 99517145063557)) (lf 103916399665325) (lf 9298154428528259072156)) (node (node (lf 1812111379) (lf 3440941) (lf 1812111379) (lf 1812111379)) (lf 102815948431523) (lf 1441187619047604256) (lf 1062977070778040484)) (node (node (lf 102815008792731) (lf 3539303) (lf 102815008792731) (lf 102815008792731)) (lf 26941055115281) (lf 181426532859980) (lf 68726792429645)) (node (node (lf 87046201075363972919787536) (lf 100066832859176) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 9076653868811560468630) (lf 1108007568553951382) (lf 16577781975))) (node (node (node (lf 110511187435657) (lf 3482023) (lf 110511187435657) (lf 110511187435657)) (node (lf 56628540153895) (lf 123159664394326) (lf 56628540153895) (lf 56628540153895)) (lf 7084401006900703232156) (lf 1144037465621479582)) (node (node (lf 46731190509573) (lf 3391803) (lf 46731190509573) (lf 46731190509573)) (lf 90671650296583557193433100) (lf 7121298999747529801888) (lf 135805189808295)) (node (node (lf 51131384602653) (lf 3424633) (lf 51131384602653) (lf 51131384602653)) (lf 3691421747) (lf 13758931085) (lf 1135037413930401964)) (node (node (lf 123708011454609) (lf 109962706092076) (lf 123708011454609) (lf 123708011454609)) (lf 34638710399003) (lf 1794139) (lf 16980599003))) (node (node (node (lf 95118293049477) (lf 3178773) (lf 95118293049477) (lf 95118293049477)) (node (lf 1384489) (lf 2064508) (lf 1384489) (lf 1384489)) (lf 69823216705591) (lf 1013431976714698912)) (node (node (lf 118207768879251) (lf 3227973) (lf 118207768879251) (lf 118207768879251)) (lf 130304812884109) (lf 125907840344261) (lf 57731139051561)) (node (node (lf 1302559) (lf 3539327) (lf 1302559) (lf 1302559)) (lf 12550824083) (lf 14698586323) (lf 974947)) (node (node (lf 12013854883) (lf 1474612) (lf 12013854883) (lf 12013854883)) (lf 7010609527555859234970) (lf 1810525) (lf 139104127525053)))) (node (node (node (node (lf 2483134469) (lf 9445881521099734106334) (lf 2483134469) (lf 2483134469)) (node (lf 55528357404677) (lf 126456320278586) (lf 55528357404677) (lf 55528357404677)) (lf 35738221912093) (lf 123709890928797)) (node (node (lf 82209907429036952849055752) (lf 3227943) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8560118005452542083208) (lf 140200551833775) (lf 59930162520101)) (node (node (lf 87971199107208) (lf 3277151) (lf 87971199107208) (lf 87971199107208)) (lf 11745452199) (lf 4899528773) (lf 15906726115)) (node (node (lf 14966841503) (lf 102265050841116) (lf 14966841503) (lf 14966841503)) (lf 11437512784544503480342) (lf 120960574963908) (lf 1040503))) (node (node (node (lf 40133315338245) (lf 3195139) (lf 40133315338245) (lf 40133315338245)) (node (lf 125906229502117) (lf 125357748158536) (lf 125906229502117) (lf 125906229502117)) (lf 139100906021037) (lf 69825498701911)) (node (node (lf 12013723795) (lf 3375413) (lf 12013723795) (lf 12013723795)) (lf 129205167055019) (lf 106115691421857) (lf 1892455)) (node (node (lf 120409073868947) (lf 3195245) (lf 120409073868947) (lf 120409073868947)) (lf 11215908654132681342992) (lf 15705260236) (lf 13429720636300764741676)) (node (node (lf 106113677910169) (lf 116559507521576) (lf 106113677910169) (lf 106113677910169)) (lf 106115288719529) (lf 712789) (lf 2056315))) (node (node (node (lf 900803498022609028) (lf 3383707) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 100616656707747) (lf 138552827412566) (lf 100616656707747) (lf 100616656707747)) (lf 1564735) (lf 53332690051105)) (node (node (lf 83418980840614172431630340) (lf 3195197) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 97318390292645) (lf 9445602264933327044768) (lf 9076843046387410583718)) (node (node (lf 85837127663781805736230924) (lf 3187075) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 3959873587) (lf 8707854109071898083468) (lf 69826438291503)) (node (node (lf 2617548835) (lf 125355869110316) (lf 2617548835) (lf 2617548835)) (lf 94905178115550791936065562) (lf 6376087579) (lf 17114816699))) (node (node (node (lf 918828891648401540) (lf 3227927) (lf 918828891648401540) (lf 918828891648401540)) (lf 57727649128485) (lf 69823216672799) (lf 1153045214430625952)) (node (node (lf 100615985488019) (lf 3342663) (lf 100615985488019) (lf 100615985488019)) (lf 8707709976289488486540) (lf 125907571875973) (lf 128108608659625)) (node (node (lf 6375612447) (lf 98966247473176) (lf 6375612447) (lf 6375612447)) (lf 1387141674136125460) (lf 14698569875) (lf 1007667)) (node (node (lf 8338730055520019054755) (lf 105565330604086) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9224218816401005428890) (lf 68725718605853) (lf 1139548160517701820))))) (node (node (node (node (node (lf 141839281831940) (lf 14093884496544902529086) (lf 141839281831940) (lf 141839281831940)) (node (lf 29140078338083) (lf 125356540198966) (lf 29140078338083) (lf 29140078338083)) (lf 35738222026781) (lf 68725718556701)) (node (node (lf 1302673) (lf 3244315) (lf 1302673) (lf 1302673)) (lf 10920940892388331913224) (lf 140200686117051) (lf 7181492323)) (node (node (lf 963870386419851410) (lf 3293515) (lf 963870386419851410) (lf 963870386419851410)) (lf 4228259887) (lf 954875284611965060) (lf 128108541313192)) (node (node (lf 6375596055) (lf 116558433779736) (lf 6375596055) (lf 6375596055)) (lf 846777897163571364) (lf 51132995624981) (lf 2023651))) (node (node (node (lf 78582687194285503361908741) (lf 9408965512754617893054) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 125905424130211) (lf 116561118134336) (lf 125905424130211) (lf 125905424130211)) (lf 68723570810909) (lf 121510330736797)) (node (node (lf 14026940553) (lf 3424553) (lf 14026940553) (lf 14026940553)) (lf 32438613270563) (lf 9371806279240076607646) (lf 13134550210374361710628)) (node (node (lf 1269787) (lf 3375461) (lf 1269787) (lf 1269787)) (lf 16040583343) (lf 110514274869385) (lf 16040943787)) (node (node (lf 35736342732825) (lf 123155772080156) (lf 35736342732825) (lf 35736342732825)) (lf 100617327796375) (lf 6376054855) (lf 8523800663))) (node (node (node (lf 9740205143287027277828) (lf 3285391) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 8412490009117514285188) (lf 117661971955796) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557073053) (lf 140202833862871)) (node (node (lf 29139004465171) (lf 3522869) (lf 29139004465171) (lf 29139004465171)) (lf 1053944579064422562) (lf 141300197744801) (lf 108203214782563847118569510)) (node (node (lf 981886983952621714) (lf 3342703) (lf 981886983952621714) (lf 981886983952621714)) (lf 97318390276241) (lf 7315628109) (lf 139104127590605)) (node (node (lf 123705863938201) (lf 1376296) (lf 123705863938201) (lf 123705863938201)) (lf 101716973658265) (lf 696393) (lf 8523833451))) (node (node (node (lf 24740957888517) (lf 3162383) (lf 24740957888517) (lf 24740957888517)) (node (lf 100617059360931) (lf 126459138850916) (lf 100617059360931) (lf 100617059360931)) (lf 35738356211759) (lf 141302345490653)) (node (node (lf 30238650327059) (lf 3408193) (lf 30238650327059) (lf 30238650327059)) (lf 95119232770189) (lf 55530236715013) (lf 57731273498697)) (node (node (lf 121508719730829) (lf 3441021) (lf 121508719730829) (lf 121508719730829)) (lf 12550840499) (lf 123159329734856) (lf 140203773485231)) (node (node (lf 3422904355) (lf 102266661453876) (lf 3422904355) (lf 3422904355)) (lf 103916399648923) (lf 14832853147) (lf 1711436586065690716)))) (node (node (node (node (lf 10872832132) (lf 115457101795695841518534718) (lf 10872832132) (lf 10872832132)) (node (lf 24741763391493) (lf 139650191573046) (lf 24741763391493) (lf 24741763391493)) (lf 68723570860085) (lf 139103322218715)) (node (node (lf 1187857) (lf 3490077) (lf 1187857) (lf 1187857)) (lf 101716705222821) (lf 140200686117039) (lf 15369789603)) (node (node (lf 1677910025) (lf 3391829) (lf 1677910025) (lf 1677910025)) (lf 7449468971) (lf 56630687899719) (lf 7315742819)) (node (node (lf 12819112095) (lf 1245208) (lf 12819112095) (lf 12819112095)) (lf 103366442524836) (lf 5704818709) (lf 2056403))) (node (node (node (lf 11074117765) (lf 141304224555201) (lf 11074117765) (lf 11074117765)) (node (lf 99517413531813) (lf 126456722931776) (lf 99517413531813) (lf 99517413531813)) (lf 106115557187757) (lf 8265136760400524181660)) (node (node (lf 7674638256168252833928) (lf 3309867) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 10994736881380318601250) (lf 1441187619047702576) (lf 128108474179749)) (node (node (lf 10404224882845128286226) (lf 3539301) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35737416622125) (lf 1044945627757707400) (lf 68726792478821)) (node (node (lf 53330676293657) (lf 139648446742556) (lf 53330676293657) (lf 53330676293657)) (lf 9076653869361651925142) (lf 122609976631495) (lf 17114783975))) (node (node (node (lf 110511187370117) (lf 3350935) (lf 110511187370117) (lf 110511187370117)) (node (lf 30239321546787) (lf 1736788) (lf 30239321546787) (lf 30239321546787)) (lf 139100905971885) (lf 140202699612319)) (node (node (lf 29138736029701) (lf 3473719) (lf 29138736029701) (lf 29138736029701)) (lf 33538393350181) (lf 141300197695665) (lf 131407143526567)) (node (node (lf 51129237069837) (lf 3252619) (lf 51129237069837) (lf 51129237069837)) (lf 864788446912544912) (lf 15906513101) (lf 1135037413930598604)) (node (node (lf 106113677861009) (lf 100067101294636) (lf 106113677861009) (lf 106113677861009)) (lf 864792845495894168) (lf 6510157849) (lf 8255135803))) (node (node (node (lf 95117487743109) (lf 3293455) (lf 95117487743109) (lf 95117487743109)) (node (lf 1035923583082487970) (lf 1884262) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 69823350956063) (lf 123709890896033)) (node (node (lf 10256777031044749778962) (lf 3547567) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 130304007577765) (lf 55531042021381) (lf 57731273269289)) (node (node (lf 8117414157133615939724) (lf 3383707) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12282388643) (lf 6107603027) (lf 139654017663150)) (node (node (lf 12013838499) (lf 117659824472116) (lf 12013838499) (lf 12013838499)) (lf 138001528610971) (lf 14698569883) (lf 1711436585126035516)))) (node (node (node (node (lf 2483101701) (lf 141304358756543) (lf 2483101701) (lf 2483101701)) (node (lf 55528088969221) (lf 117660227125306) (lf 55528088969221) (lf 55528088969221)) (lf 35738221977645) (lf 139103053766813)) (node (node (lf 5435957257) (lf 3391779) (lf 5435957257) (lf 5435957257)) (lf 6789194545579406164104) (lf 140200551866551) (lf 1053968771944571042)) (node (node (lf 88520954929289) (lf 3162463) (lf 88520954929289) (lf 88520954929289)) (lf 11879702695) (lf 15436677319) (lf 8255299691)) (node (node (lf 14966579355) (lf 94568469331996) (lf 14966579355) (lf 14966579355)) (lf 11437512784544503578662) (lf 120960574963908) (lf 1728691))) (node (node (node (lf 1122313) (lf 141304157438144) (lf 1122313) (lf 1122313)) (node (lf 125906229469349) (lf 116561655005256) (lf 125906229469349) (lf 125906229469349)) (lf 103916399665309) (lf 9298167940976408625308)) (node (node (lf 5570207763) (lf 3457325) (lf 5570207763) (lf 5570207763)) (lf 129204227498147) (lf 1441187618913386528) (lf 1044961022799544484)) (node (node (lf 102814874558611) (lf 3178857) (lf 102814874558611) (lf 102814874558611)) (lf 35737416605713) (lf 1794253) (lf 68726792429613)) (node (node (lf 88521357631641) (lf 102265856147496) (lf 88521357631641) (lf 88521357631641)) (lf 106115288719541) (lf 1108003719927611542) (lf 16577781943))) (node (node (node (lf 110512261177481) (lf 3490053) (lf 110512261177481) (lf 110512261177481)) (node (lf 56628540137507) (lf 125358687682646) (lf 56628540137507) (lf 56628540137507)) (lf 9298023808194401632412) (lf 1144036915530088606)) (node (node (lf 46732801187861) (lf 3440955) (lf 46732801187861) (lf 46732801187861)) (lf 90673421238059478307651620) (lf 9445602264933595545776) (lf 9076870068535266394310)) (node (node (lf 85835946946058649289785356) (lf 3449251) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 3959857203) (lf 15906611405) (lf 1135037413527748780)) (node (node (lf 7084274890716363292816) (lf 116559775957036) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 34638576050203) (lf 6376104027) (lf 16980598971))) (node (node (node (lf 112710479093893) (lf 3277077) (lf 112710479093893) (lf 112710479093893)) (node (lf 26940786663461) (lf 2080894) (lf 26940786663461) (lf 26940786663461)) (lf 69823216705583) (lf 1153045214564941984)) (node (node (lf 100615985504407) (lf 3342661) (lf 100615985504407) (lf 100615985504407)) (lf 6936768500368374268044) (lf 112713432342661) (lf 7047028777)) (node (node (lf 2214846491) (lf 85772107743256) (lf 2214846491) (lf 2214846491)) (lf 1482805) (lf 14295916691) (lf 974899)) (node (node (lf 15235080355) (lf 138550545711156) (lf 15235080355) (lf 15235080355)) (lf 9224227824150620029098) (lf 68725987057755) (lf 1153060609606910172)))) (node (node (node (node (lf 4630618117) (lf 9445881521099734106302) (lf 4630618117) (lf 4630618117)) (node (lf 55528894275589) (lf 1523770) (lf 55528894275589) (lf 55528894275589)) (lf 68723839311917) (lf 139103322218701)) (node (node (lf 9731940489) (lf 3309863) (lf 9731940489) (lf 9731940489)) (lf 8560118009301034123400) (lf 140200551833759) (lf 59930430971941)) (node (node (lf 101165808427158) (lf 3318163) (lf 101165808427158) (lf 101165808427158)) (lf 12819226795) (lf 40136939708425) (lf 16846266603)) (node (node (lf 8191210140627843104918) (lf 105563585773596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 93696104730988573316399126) (lf 14765695172) (lf 974951))) (node (node (node (lf 22541666164741) (lf 3219847) (lf 22541666164741) (lf 22541666164741)) (node (lf 125905692565637) (lf 126457259802696) (lf 125905692565637) (lf 125905692565637)) (lf 139100906021021) (lf 69825498701855)) (node (node (lf 12013756563) (lf 3391797) (lf 12013756563) (lf 12013756563)) (lf 129205167022243) (lf 106115691389105) (lf 61029942616103)) (node (node (lf 837756402579759250) (lf 3244397) (lf 837756402579759250) (lf 837756402579759250)) (lf 97318524526761) (lf 1679437) (lf 13429788191944845393964)) (node (node (lf 123705863954585) (lf 117659019165736) (lf 123705863954585) (lf 123705863954585)) (lf 106115288719513) (lf 794711) (lf 8523849851))) (node (node (node (lf 900812294115631236) (lf 3211529) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 127004935774371) (lf 125359358771296) (lf 127004935774371) (lf 127004935774371)) (lf 35738356244535) (lf 6510338081)) (node (node (lf 1237015) (lf 3244349) (lf 1237015) (lf 1237015)) (lf 103915728511147) (lf 9445602263833815416992) (lf 9076870068535266164902)) (node (node (lf 88521223397517) (lf 3219847) (lf 88521223397517) (lf 88521223397517)) (lf 3691405347) (lf 1513262256791060552) (lf 1648378493627318318)) (node (node (lf 2885984291) (lf 126455380754476) (lf 2885984291) (lf 2885984291)) (lf 105016045559987) (lf 6107586587) (lf 16846250171))) (node (node (node (lf 918828892453732493) (lf 3277079) (lf 918828892453732493) (lf 918828892453732493)) (lf 10920688686960707141640) (lf 96114251527134608856825886) (lf 1859683)) (node (node (lf 118209782145171) (lf 3162443) (lf 118209782145171) (lf 118209782145171)) (lf 8707709974640019669132) (lf 125908377247941) (lf 128108608430249)) (node (node (lf 2080595991) (lf 100065759117336) (lf 2080595991) (lf 2080595991)) (lf 1387137825643986964) (lf 981902380739747986) (lf 811091)) (node (node (lf 1351717) (lf 109963377180726) (lf 1351717) (lf 1351717)) (lf 9224227823600260169882) (lf 68725987057749) (lf 1153060608667254972))))) (node (node (node (node (node (lf 1204357) (lf 14093884496544902398014) (lf 1204357) (lf 1204357)) (node (lf 55528357404707) (lf 126456051843126) (lf 55528357404707) (lf 55528357404707)) (lf 68723839311931) (lf 68725718491165)) (node (node (lf 1433745) (lf 3326235) (lf 1433745) (lf 1433745)) (lf 92919941079177) (lf 106115691372719) (lf 6913024035)) (node (node (lf 1253401) (lf 3342667) (lf 1253401) (lf 1253401)) (lf 7449485359) (lf 1026932878649892996) (lf 128108407095464)) (node (node (lf 6375858207) (lf 117657945423896) (lf 6375858207) (lf 6375858207)) (lf 103366442524850) (lf 46734814781461) (lf 2023635))) (node (node (node (lf 9463472261) (lf 141304359002337) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499043) (lf 117660629778496) (lf 99517413499043) (lf 99517413499043)) (lf 68723570745373) (lf 139103053717661)) (node (node (lf 11879587985) (lf 3457321) (lf 11879587985) (lf 11879587985)) (lf 58827831877675) (lf 1581121) (lf 13134568224772871192612)) (node (node (lf 32437673631771) (lf 3391845) (lf 32437673631771) (lf 32437673631771)) (lf 8781505959783715651750) (lf 114912455598217) (lf 15772442795)) (node (node (lf 35736342732817) (lf 126454307012636) (lf 35736342732817) (lf 35736342732817)) (lf 105015642742935) (lf 6376054807) (lf 8523800631))) (node (node (node (lf 84122371432581) (lf 3293443) (lf 84122371432581) (lf 84122371432581)) (node (lf 8412526037914533249156) (lf 123159530176596) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139101174472877) (lf 123710025162911)) (node (node (lf 46731190509587) (lf 3359031) (lf 46731190509587) (lf 46731190509587)) (lf 1417261) (lf 106115557171361) (lf 131407277777095)) (node (node (lf 1286173) (lf 3482023) (lf 1286173) (lf 1286173)) (lf 106114751766673) (lf 100344827939109294114897932) (lf 139104127590573)) (node (node (lf 106113677893777) (lf 138549740404776) (lf 106113677893777) (lf 106113677893777)) (lf 106115288604825) (lf 5704851481) (lf 8523833435))) (node (node (node (lf 42334217805837) (lf 3211535) (lf 42334217805837) (lf 42334217805837)) (node (lf 127005875298467) (lf 1867876) (lf 127005875298467) (lf 127005875298467)) (lf 35738356211743) (lf 123710025212065)) (node (node (lf 47832446984211) (lf 3440961) (lf 47832446984211) (lf 47832446984211)) (lf 130303739125925) (lf 55531042086981) (lf 57731273498665)) (node (node (lf 846764701413228684) (lf 3473789) (lf 846764701413228684) (lf 846764701413228684)) (lf 12148170915) (lf 114912656949392) (lf 140203773452463)) (node (node (lf 87650737709102135901454371) (lf 105565196386356) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399583387) (lf 14967070931) (lf 1711436586065690684)))) (node (node (node (node (lf 1089541) (lf 141304358985951) (lf 1089541) (lf 1089541)) (node (lf 55528357437477) (lf 105565599039546) (lf 55528357437477) (lf 55528357437477)) (lf 33539064438813) (lf 123709890977949)) (node (node (lf 2214731789) (lf 3522845) (lf 2214731789) (lf 2214731789)) (lf 128104447385737) (lf 140200686117023) (lf 15772475619)) (node (node (lf 2214797333) (lf 3424597) (lf 2214797333) (lf 2214797333)) (lf 4228243495) (lf 179226167279687) (lf 8255283307)) (node (node (lf 14966595743) (lf 138548666662936) (lf 14966595743) (lf 14966595743)) (lf 1499191) (lf 51132995510293) (lf 2056371))) (node (node (node (lf 13221601413) (lf 141304291885280) (lf 13221601413) (lf 13221601413)) (node (lf 95119098552453) (lf 1572928) (lf 95119098552453) (lf 95119098552453)) (lf 106115557187741) (lf 9298167940976811344028)) (node (node (lf 1204243) (lf 3326251) (lf 1204243) (lf 1204243)) (lf 96218878664867) (lf 1441187619047702560) (lf 130307497435301)) (node (node (lf 10404368998033204142098) (lf 3359079) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737416622121) (lf 1044949476249747592) (lf 59930565189677)) (node (node (lf 53330676293649) (lf 94569274638376) (lf 53330676293649) (lf 53330676293649)) (lf 9076626847213796245654) (lf 1108007568553951430) (lf 17114783959))) (node (node (node (lf 110512261111941) (lf 3416479) (lf 110512261111941) (lf 110512261111941)) (node (lf 30239724216359) (lf 138552693194836) (lf 30239724216359) (lf 30239724216359)) (lf 139100905971869) (lf 140202699579551)) (node (node (lf 46732801155093) (lf 3522871) (lf 46732801155093) (lf 46732801155093)) (lf 59926672416805) (lf 141300197695649) (lf 127008828350631)) (node (node (lf 18143888187405) (lf 3375481) (lf 18143888187405) (lf 18143888187405)) (lf 864788446912512144) (lf 14832738501) (lf 1135037413930598572)) (node (node (lf 123705863905425) (lf 102266124582956) (lf 123705863905425) (lf 123705863905425)) (lf 864792845361676440) (lf 794649) (lf 17114833147))) (node (node (node (lf 95118293082253) (lf 3326223) (lf 95118293082253) (lf 95118293082253)) (node (lf 1035927981128999074) (lf 138553901154406) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 34638576148527) (lf 141302345474209)) (node (node (lf 87421443301523) (lf 3178821) (lf 87421443301523) (lf 87421443301523)) (lf 130304812916909) (lf 11953868503918762827780) (lf 7047258185)) (node (node (lf 990895282651873420) (lf 3408255) (lf 990895282651873420) (lf 990895282651873420)) (lf 12282388627) (lf 5704933395) (lf 139654017630382)) (node (node (lf 15235063971) (lf 125356405981236) (lf 15235063971) (lf 15235063971)) (lf 102816351084699) (lf 16846119067) (lf 139105067180253)))) (node (node (node (node (lf 4630585349) (lf 140204578693311) (lf 4630585349) (lf 4630585349)) (node (lf 29140078338053) (lf 123157785346106) (lf 29140078338053) (lf 29140078338053)) (lf 35738221977629) (lf 123709890928845)) (node (node (lf 3288604689) (lf 3178789) (lf 3288604689) (lf 3288604689)) (lf 8560118009301034123428) (lf 140200551866543) (lf 1876069)) (node (node (lf 101715094462601) (lf 3211615) (lf 101715094462601) (lf 101715094462601)) (lf 12819243183) (lf 15436792007) (lf 7449960491)) (node (node (lf 12819095703) (lf 98966515908636) (lf 12819095703) (lf 12819095703)) (lf 11437512784544503578646) (lf 14765695186) (lf 1126035161941164210))) (node (node (node (lf 13745036271621) (lf 3162371) (lf 13745036271621) (lf 13745036271621)) (node (lf 125905424130181) (lf 117661166649416) (lf 125905424130181) (lf 125905424130181)) (lf 139100906021045) (lf 1826911)) (node (node (lf 1812127763) (lf 3522861) (lf 1812127763) (lf 1812127763)) (lf 129205167038635) (lf 106115691421881) (lf 1062975421309026468)) (node (node (lf 120409073885339) (lf 3228009) (lf 120409073885339) (lf 120409073885339)) (lf 35737416572945) (lf 1925325) (lf 59930162339885)) (node (node (lf 106113677910173) (lf 105564391079976) (lf 106113677910173) (lf 106113677910173)) (lf 101717107974313) (lf 1108007568553853078) (lf 16577650871))) (node (node (node (lf 110512261243017) (lf 3514795) (lf 110512261243017) (lf 110512261243017)) (node (lf 10846928735012546469922) (lf 126458199326806) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 9298010295745849426076) (lf 1843297)) (node (node (lf 46732801122309) (lf 3522875) (lf 46732801122309) (lf 46732801122309)) (lf 90673421238057828838834188) (lf 9445602264933595545760) (lf 9076870068535266394278)) (node (node (lf 85837127663781805736280084) (lf 3473785) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 3557187619) (lf 14832738445) (lf 1957999)) (node (node (lf 8265006124671624773776) (lf 117659287601196) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 94905178124558541550665770) (lf 6241869907) (lf 17114816747))) (node (node (node (lf 112711552966797) (lf 3326229) (lf 112711552966797) (lf 112711552966797)) (node (lf 57727112241189) (lf 139654889193596) (lf 57727112241189) (lf 57727112241189)) (lf 69823216705567) (lf 9445746397716005126304)) (node (node (lf 118208171548823) (lf 3211591) (lf 118208171548823) (lf 118208171548823)) (lf 8707709976289488486564) (lf 125908377215173) (lf 13282128667113555558440)) (node (node (lf 2214846487) (lf 92369177608216) (lf 2214846487) (lf 2214846487)) (lf 33538661720085) (lf 14698602707) (lf 1007715)) (node (node (lf 12013887651) (lf 139650057355316) (lf 12013887651) (lf 12013887651)) (lf 9224227824150620029082) (lf 53332555816989) (lf 1153060609606910140)))) (node (node (node (node (lf 2483200005) (lf 9445881521099733975230) (lf 2483200005) (lf 2483200005)) (node (lf 88255274378863047984037892) (lf 138550948364346) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723839311901) (lf 123709890863261)) (node (node (lf 10805715085) (lf 3326247) (lf 10805715085) (lf 10805715085)) (lf 8560118009301034107016) (lf 7084410014100092207262) (lf 59930162274341)) (node (node (lf 101165338640520) (lf 3342687) (lf 101165338640520) (lf 101165338640520)) (lf 16040452267) (lf 4899512329) (lf 15906726059)) (node (node (lf 1318945) (lf 109961632350236) (lf 1318945) (lf 1318945)) (lf 105015777091751) (lf 1761367) (lf 974935))) (node (node (node (lf 22541666230281) (lf 3227907) (lf 22541666230281) (lf 22541666230281)) (node (lf 125906229436549) (lf 1638472) (lf 125906229436549) (lf 125906229436549)) (lf 106115557138605) (lf 12913153249393756520478)) (node (node (lf 14161240211) (lf 3424565) (lf 14161240211) (lf 14161240211)) (lf 837765199746654370) (lf 106115691389089) (lf 108203214782563847118798918)) (node (node (lf 981871590655615122) (lf 3211631) (lf 981871590655615122) (lf 981871590655615122)) (lf 106114751783085) (lf 6241755205) (lf 139104127639781)) (node (node (lf 123708011454623) (lf 123156577386536) (lf 123708011454623) (lf 123708011454623)) (lf 101717107875993) (lf 712777) (lf 8389615723))) (node (node (node (lf 1155085) (lf 3227913) (lf 1155085) (lf 1155085)) (node (lf 100617059377319) (lf 1835104) (lf 100617059377319) (lf 100617059377319)) (lf 35738356244527) (lf 6510321697)) (node (node (lf 30238247673875) (lf 3277119) (lf 30238247673875) (lf 30238247673875)) (lf 97318390292621) (lf 1613893) (lf 9076870067985174806694)) (node (node (lf 121506840682651) (lf 3375485) (lf 121506840682651) (lf 121506840682651)) (lf 3691405331) (lf 123709085556937) (lf 1648386740300103726)) (node (node (lf 3422855203) (lf 1409068) (lf 3422855203) (lf 3422855203)) (lf 105016045559979) (lf 14967087323) (lf 16846119099))) (node (node (node (lf 918828892453707908) (lf 3293463) (lf 918828892453707908) (lf 918828892453707908)) (lf 10920940892388331929636) (lf 106115691405495) (lf 6913040483)) (node (node (lf 118209782210711) (lf 3195211) (lf 118209782210711) (lf 118209782210711)) (lf 8707709976289488437388) (lf 117111747289221) (lf 128108474212521)) (node (node (lf 4228112411) (lf 102264782405656) (lf 4228112411) (lf 4228112411)) (lf 11363464594523139899412) (lf 1744981) (lf 811059)) (node (node (lf 24741763391523) (lf 116560447045686) (lf 24741763391523) (lf 24741763391523)) (lf 1548349) (lf 68725987057741) (lf 2089087))))))
set_option maxRecDepth 524288 in
private def p2478454 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x65b58093012200dc04080010bba2f1c48680eb109e21e4472883d096a12cc44183d3025928ae5b4803a90831f443e9853a8cc3189c22487f88bb7176c2ec866080772f8c5b580dd006a2e0401d89e7132e2dcc5e9403b96d6037401d80150026005c01a800f10822304461885310ae24ac48885dd1456288c4cf83c717a7070c08c4a2b823e0efc1e3899d13f628945dc86e102362f4c0e28a2b14522d9c2de8a2d144e15c45ed484196d600dc0408015002600045d9837d01d60d5443d812d108222125c0cb8113e5304e1b9800c978f2dac0498091006e02042ee890d109e239400084b308ba304a5c0cb811186215c48885dd117a213c4728b6b024a03740498091006e02340408015002600d40008bf309660ffc20a84190802116c0968883107a21e407580ed08d2167c2de8c15178e046c0da81c514c2298c4ec8a1701161f3c15883f8978f26944d589ad132a209c5e34c159342293c5098a51150a1f5441386210ff117765b580370102004c00b80010b7603b443c883d110604bc2ee85d90b21304e0968883107a21e42dd80ec98231234247808a981f0a740f4829e981b11fc1d64c0b84be022a5c0cb6b006e020400a801300020e041be840106a62e040964c0988322fca603c41508322782602c1c50241300e1b983710019300618e808a97ff089414d4bfd8d121ac25b5c03916d627125fdc44d17f3089c1c54bf784762fd63a386b29113258c4444bf3896a2ddc1c04bf18aa2153c3fa4bef84c60a6a5f1c03713192e0e226838496d700dc4c68b8316d6105c0488013002a0e040498be311792fb63e787f497d729cc53a87cf0e8e1fd25f4c7ad103d2e065c080ea97cf10ec5a24b6981ba00d45b44be592561ee4429895697c7213c47284b497c3207453a4bc197820e225efc7db07f92f761fe82e307ed2f6e28887b30b690be603c82f897b3297c5ebc5c314992f563de87350fcd2f4e27b8b9b044a2f460068bcf8aea16625c2cb8516cd2f3647584b497971f0c3f44bc98b221de43f446d18da220925e3c7cf16892f163c183f69787251c4b34bc196ba2a425dfc4f70d692ef612d836d075d2eee5bd829e97731e841a9837d176f22f44278bb592a21ee25d9c35306f92ec624587b110392ebe56086a4975b1e845d5c35307292ea62e189ea974f120c0454ba584be2e765ce848717471e241d84ba1862e2e7e0c6808a973b121c1d44a9d90a62302447c859111d22d64a388b4924f2a744934b9b89ee2e2435a4b998682022a5cbc963124d2e56112800c97270f141c34b9184460e125c7c367070922762e18a4890ff15cc2cb4849913a03b4424887e971b14bc29685490a112e2e060800c97131e442cc4b87807227125b5c0dd006a2daa5c2c927109e25445b64aef8f5e16ca475c8eb15de1ee25c1c037131a2d8e01a80dd16c52e0643c8b7f92ba220a458c96311612df659d800c96f7277c1a18a2e96f31d1c3fb4b7795322392455c95d11552dd63c787fa96e70f141e389e696e30d941c34b6f86ca0e125b6c6e30f712dae4f98b69878a047a5b3c67f0dc61a925b2c7910b292d8e08f8b61878e28ba5afc1d114bd2d762ba80c0925325544944b5b904e28a25acc3c3078a26da5abc6ff078a08d414d4b558e7e2c6a5a9cad311412d460ca813e969f11cc4034b4d810614cc4338b4b92ba23fa5a4c3ab075e065c0814b478c36165a5a2c7f70ff21d0c55c4b438c4e1fe25a0c7cf0fed2cfe56f84b49243248c4904b3d8ae216d259dc369070d2c5e58b896a9673140c2cd48cf90b2233a59bc96d12d52cd63ea879692a725544a94b33965215d43cb4b318aea0032597c6890df61b5a596c36916570d9c0064101832202e40804b2984562c9e11f800c964b18dc4014b2386de0032590c5710b652c7e31387fa963b25c4465c95511952c6e3a2853a9633094c3604b1792da238a58ac61f0c1e14ea589c5c1146d2c4642c88c4961f15c42d749498f021fa44a48b0d92da257a585c5750b2d2c262dd8a36960f18143f44b05839e022a581c85b0ad62c064a4878095ff10d41c54afd8f521b043bf839895f701bc17f486f91f62136041884d10dd2be60dd81cd01152bde105837895eb108c579c21906f12bc60df81d301152bbe42c895895db084c1bc4aeb954e2592574c35506f52b9e17f82fb03d60b12572c60b0c2e14ea571cadf095d2b863f48adf91ca2b764b1896095b72b4c4a74ad98af61e5a56bc96d125d2b564718ad392da231a568c00700160912567c4af159b254c565c95511cd2b260ad815700ca04a40938ac7800a020c41d895d10cd2b16002883f908220fa561c6a31583230455fc94712552af61a9837a957721644754ab98c222ade311853a956b258c4864ab38c1a187429d4ab1810a021c24f4aaf89ce2ab60028533107e25344804aab88861fda554c5390c652a9e42888be954b1f0c3f34aa38fce2a863dc8a9f92c22a764b189509537254454cc96311790fae21c83eb05f52a5e3eb87d90a752a560e481b901152a4e22281cb09b12a46111823300192a3e0f5800c951b1854314853a95172a2c2de85cb146d2a2e52985bf14712a262de8a878b9e261a542ca450b7a291a541ca8114a6291c2df859509ee28e2540c5bd0b9628dc5228a7f89ee165253eca010b7a280a53dca670dc629b253cc2230019) (ReplayFast.packedGroup 6 0x347c0b2882b145d059668f85c902ca26343368a2f078e34a41e3854b0ace34ae02b81229a5301440914d2781ee022a692cc11103d05962e4898d1a3e0b1c51781d102ca0d241a08d2097d32fa43b54d218cf2192404541658fc20dd40e883c709b61374242845702ca3484411c0510159208641187831041348e3ed8a970c3e115a690c3c71822136a554c5371551347e2e18a5e9a3b1cd45334d1b80a2022a68cc2610ece1b5a31ac035050118be31a85350c5d316e0278c5a9a2f22fc1bd495581ba16ca45fc8bf12aa1fa268ac7250581344e15b853a9a23088415982f49a1f0acc0fd4d0d826a05aa685c055053934263de88069a0f01bc0e081709a0b256c41b800491e725344794d0384c6340602b829c90bf253442f4cff8f5a1a443cb4ba587762e9267ec5b50b6e15dc3294cfb8f8633e630087e899ef0f041c64907920e14ca662ccc519eb2b542574cf386ca10cc1c54cf184960eca677c2c107f933b633f86e718da32943514ceb86aa10041bd4ce986a60e62673c7870b293396313859699c718442f84b9f875e0eb41908b9e99c314942cc4cdf881a2f2a66ec5990f2a0e2a66dc38919b31e542cc4cd788820e3266ac77b0efe1fac669c8810d45334602b852c999f1a143438aac999300d46644ccd8a22311c36a868f0a75332e1a98c649947084c5d94ae9881a2ba254ec4e31945229e54e88a69993092c1414cc78fba1f7c29d4cc581c61eac1cb4cc3890604cc1f94cc1838e222a5e1c50d0d8524ae1a3833f011522065e1892a90b32164440486790ce020a65fc67f0d7d32f62218386997706540a24cb980ee0bf2429c853114d32de0958aac996b03cc0604cb384c60eaa658c3190ed922964528284995f08ec1c54acb8aa61ada452cacb114932b607e83ae995710146534ca98f422832480c9010a65329e0d284ae994b2e5c4514ca38cfe1a82650c78d0f06327e07c85b4991302e46444c9d81f20eb264dc45b075529c63ce8a70993303e41df83ac992f1bec3594c95822a0a52649c7cf14e93246078800c986f21043e8878d186d323e12d83aa991b13f435b4913841a0a12481c403095921164898533108a240a645c07705fd11be127846f07290b1618d81f1058932260c88144990f13ec35a4851917e2304428885312ca24ac3f587770d4532162048c7e990710ec640c2b705f931fe1aa8af6987f1a2437d8c3e98fb312411b829b0d661ad42a8802b0a092c160de8b0498f703e41d74c798d121ecc28886f90db531de3d48253072931d637d829698e71ed43db8a4b0b76295a638c6a318df1ddc3f34c6d8dce094c13f4c6b95aa12b2634c2530dda0a02633ca9b06f131063088c4084930dac23f83f68487090c004824898cb108c1bc4c638e3e14ea630c5e5027d317e0e68349078e136a5b7c3c308562dba46fc86b1282237a62eca9f0fcd316e11b829a98b3029c0454c57800a036441b895b10e5315611e8229001931363c68c4c98a7110c5a04c5188861fe2627c68909ee1be435a4c4d8b2a1f443e98c4b89fa14ea624c2370a061ad2623c6410aee16ba622c0f501152c3658688d098872bac6144c418ae6165261fc2250d6530f635e880498771a2c3584c39809a13e42964c37957213c42ca4c35814e0c640454839907223f42994c3381f214442da4c3186aa10041bc4c2f8cfe1a8a616c95d107530ae28b86fd0a2530a63de87e692ab25544b24c278e321db4192831f07e930962888bdb0f221b6a611c1950bd6194a405c1c1036a022a404c80b0ee22022610c7c907ad307e3ba877b100d2f26352891195820de242bc8bf1186214442b896512222f2260ec7a708e60e5a01cc77b0fd1000601c80011389306e327808a9833191c0454c1796c2022c60ac13309260fda5b0c2b116c12d8e1588b62980313dc3584be38c4a14ea5e9c78b0ff52d064148b408b7314442dc4bc7826a2d725e0c68d0d652e9e3a5853a806f23fc2994001806e00044c64b6988660fda5b0c49107e9223642b888c80032da400042b98f620eb2000c00105722d825c3c48901152e0624b849901152d8606e803516c204840e18a2e96e719143d7881e96d711cc5194b2386da2c8a5b1c13301150ae6000800f006a004c00a808d0122024c06e82b913e5243e41987f885732fcc20c83ff023e0efc4878b6301160ae45044b63836a046a515c2b307f5213e24b8a7485732ecc45e884f11ca300c259845b08d200441fa83f7057225e609a800c921f100420c8a1f01d6285c2e185bd14262854486c627116715c42cb40eb838a046a008c7d50fb629da000c01100260054048800101d62d8a445c481174d220e06e811e90b718ec403483d83121772075c0eb135117761fb83fb031a3002075c0eb13e512c619e808a81d7105c0aa80eb07010f5621e87f887a712541d640eb954e222a000c001170d00ee16982d90e220ab2000c0371456003c04880dd024a00ec5b5897501d60edc4be87a1078226045968093000226145ae8a91001a0e2c1ff844f086a12d44c7897f11c623943e1845d06b6216c42788c711a225841ca83d70fd2092c15085f303f604b63c8859681d700dc515800f01220374092803b16d625d45968093002a00445e089850bba2434487884f10a22394459808107fe10d4225844112fe25e44c082d307aa12c2040cb2d070d)) (q (ReplayFast.packedGroup 6 0x23460718a14907720ec00245b780920a52172ca2f088a058417283bd09a6341c19542e5945e11140b08d4309b2347c41582e514120d4c50e85b711a10b965b182e49afb27146bdc6f114cd2d8e5b181709a8728bc222816108b6350c1aa88d18f8635ec20687c306aa2ba445d896d11a20f64092816a9a87350c50e4d7b881a162c0b58cdf024a25a41ec88d791da235a6bcc657105d35de45d8d6592da23426a1c4451a0e222a5d0c0a71741330e34681fa98331dfc351493981fa0eb241bc005043e20dc4ad889691fb14cc47e895b12721cea368c6d107652e1e1a2808a96c710e403b8c18960325b458048ff85660fd2172c43911fe330c5b1807700e60b945c34b6388722d8c0b64cc38872341a60cc07305d62e1e60183f307ea04dc6a148ff88720bfc03788fe962b1f741fa48ff88720bfc17b8c8b00e60ac415982b71806022c006853b026603bc2bd80c0856b0ad40fd48858e921d0429d483f825e001441f8884918b14cc3ae88ff12ba24fa317c5b30f221b5a0b2c221001905860b289df02c217cc4628a2f1986359458a8cc30fc215fc317833f068e2e1c1b58d79183213340458d711aed35e60df808a9aef16ec2e489869ae31edc07f83ac98331f842bf862f162a0cfc1a38cc3085a2e1c1b58d590c66152c2dd85c90cf230644c34cc38afe1f8458a833f19860d1c6b84d758f1e207a6b9c3bd0239178e2f185df103d35a62aa855705f535966b485c912fd2c5669887e10afe17cc66183bd162a134c2168d519ad2287258ac57f0fc218bc2f9847f065635446b488bc918b058468f8a2f1aca0cfc1a38b150be623140e58d71877a35be6b5808a9adb03e42d84b15888a359419f8347170e2c526b5c0f50239359622281cb0be6359426983bd162a231666f896911da231457480cf13192c5650e8d47162935962bf87e1065617142e48a3f1aa226326a5c36b087234826a3c36b1a431f7415b83f49a2f2a7c3f24ccd92ee084c4c54be98426299a549c7dd0e321c7c549881c955307cc3cb4a938f120fd2510c48514e922f62e28a1082c30584448c5c5147d2196041886512b622420b0c165145e347c0b08d30894b021c04284a482c305844ef486b8ec220720b0c7e10afe330c0b08d57117a32a20b0c7e10afe330c2f9886b1ad2058450485bb1aca33320b0c161068e21ac51087e10afe2aa42f98cc3067e2fa45498a0897d320ac3ed8d210cc62fa441048c7884a035468b486b8fc221ac5048d47199921ae0b0833f068e231c22287e10afe330c435496181ee191c2d848c788b6222c4638a0882c31f842bf8cc30be625840b08d4b085a16ec5048ccd1aca35a666f896911da23144d480d515d1359645e8a149a971f842bf8cc309b220ac50485f315270d4c4d48a75084a03543de8d1682c305844b08a9310562824666ca1d118e16de2398a7482c31f842bf8cc312c22a4c335844509a60f1c0b045b18b621e1c2db4161962a0adc3ee83f307ea0584099813518060bd40148c55006203ac2958531020a14443814a218fc215fc5548c11111628844b488ed118a26a421280d506f62ba41a989f8944317cc66f8d4b144210944b5c7bd0fd125862bf8d651412116c463c3530b7617cc3f08a1d1a8e29643e18cdf14ea257c4b0896d12c6231c4b58951072e201c66680dd0c6e359e3d985110b6d35963f0888b1aa3330c2b180531aa2177c33c84c10245358e41c88ee91bf00d408d486b811604cc1f982df02cd11f623e88df010516ae4a0886a87f316ac36143f387f21e3c1f94ca98f3632a24c4c5c30b9226226b0c1fd0531357e10989da9abb0d4c63b4a538b8616ec5294b6396c60bea6adc073180535662f185e507ed355e3cf87a11401355650b8a210c7628526a9c06f02cd3546056855700de18ca6a7c45b09b13536216848509b1352e58a899a9a931f0c50e4d478afe16ec2e48a59131a330c45e4d4586fa229e453827e9a871f7429d45878efa161c3524d4181e616ca69fc0f90b6534f61d683ab01ea302a691c25f075522fe3de88be9987070c0e8862e82cb05942e484230be628bc4c68a750f7a1e6c3f4896112d2258c4768951118a171451f8cc3199b29b42e18a5f03a21ee437589c5078e34aa661c57f0b8616ec52f8a590f721ecc2888c4708461f843708d231732015c0298633199a14ec4e287630e4a2bdc642808b06a228742178cc29a77116c3ab88049a4f065c0454d258bc2177c2d74a718f3629c2691c7b30a22311c5cc852f199a14ec33185630ec6349c2db4b998a9e152c2944b258f66144434486d50b6e1d5c592492f89ae13740cb8b9886571224243808a82cb172468f81651a4628bc50489c51056108c4c681d10b8a28fc69d854b0ac62a5c608832a917b20ac3d786450cf2152c2b18a971a490cae1a98af7117a258c45188bb12da24bc463820b0a3234ec3318821103e1d5c3d68a6d0dd60caa69dc6790c8a21be2dd8a5886571e842dd825318ee1b141cc827f0502143c0c18093065621ba69cccd510a20de269bc2190416270269ac35315ed28f651e86f50dd2270a51ec9b90dd628f2691cd1f1a6228bc41581d1077a122c26b8d35058e1f841ba8d229a6b122c1de882b03a2136c3d8881f103a198c18c8d211a67028c0914d318b922632697c3491731127624d849d011534b607c812082cb) (ReplayFast.packedGroup 6 0x39ae3c685ae9cd31d9440e4e6784a60a0a732c44509b1398e7308735157e259c3f34e618e6a3752443c32304d504be1eb83d90e2204bc44389069c9f10fc7274e5f81fa15e45ed4e5d88960e2a389c7131601396e2bd83690f2d396656e87e89cab299c51f8e5514d9395e3448a6c9cab08ec7114e538d023752728c6371a11393e26b84dd068e30420bac46102ea12ba726c68d0019392e188830704fd39263e18413160d05d60ba83d89c8f0c1c4624e458652353a721c6810d41390651f8a591c7f31e4536446f86b611ba71ec27f04960eaa341c9010d062b1271dc32f08d612b271cc00d1c6f01cc0b84e358f6a1a4413386d69c67080441d4e31880e10344f34e2f8b922932716c35b18ed38ae2318d089c5311044d44e2788e6201219dc08311720cea712c337035612d2422c9a90896277a304c8450c110ae624582b89c271a0c7094e238d121be43594acd959a12b2489c5770f2d16e63d985b8807b07fc562803d122507fe0ff824d04fd388634686b69c3f01cc0194e1d9a62293270dc7730f7138663fc8e17889e26a270acba713a111ee3d089e288f311ec23c88669c27080c3514e1186c60ed41c24e0f88b633c2706c4051c1706a42574e0984fe0054141490388c6240a703c04305012d6e1b183b5070d298e1c5838d06c60f32416c829105a298a519cb5b1465381653a8827904e297a701c7fb1c03277c6ffc74714cd37f64168a5e9b971ecc37c8dca9bf70ca413f445f865e117c2564df9905229d26fbc7470ff537d63ff8df38cae20ca6f8c17902f6201a6f7c74713bd2f4e5e986b69bdb08e41c64ddf8802377a58bcb17095d37ae27986f90d6137a60448085069d379e3e8873f0ff537962318caa9ac7113c3fc48619ac613ba41cc83910c1378e26e84d7091224aa6efcceb08c6377a6f0c1a51351357e1058d5e9bbf2ddc25740ff81fe16d26eec86911812fce1058bf29bb711ac23688469bb319fc37386a29baf1f24231885a9bab083c3514dd38e321daa07fc0ff0ca616ba6e8c32104d9373e3e4885a9b9b137c3524dcb8a221a2463c86d506461db4135871903d21aca6e4c3190ed5216e3d2885a9b8f1ea412986e70cfe1b0a6e2cd3d06f9370e31c863d1699079e152868703cd3706199806105b12c6e3e887d3163536fe3a587430a7536f658e88049b77239454c8af69b6f033c1bd48118b6216d44088db69b731e442d94db78f221b526dac50b0b6136ce38b8db1800a22b41544d559aaa307a6d7c5110daa36b63c885ae92070cc44814ba78ff21ff43e887d3174d36ae1518ac69b5336a44ca8403133536a6202841b139d369e042834a9b4b1e9c1ca4da38f5a1d8436a41578c0206a40ab49bf94ba1bc44df4da1832202e40824d9f887201bc17a4d9d8f1a165a145c24b0732037408d828b02392bee21c8afa9b371ef44a7895912a22cdc55d8add1a1212bc25687e902f6175431f8097123f213448f4d998ec21a3c39448158cf6205433944b1868a12c26c9c47f085a0ef46cb84d3067e24ac07a8d929b2f0d0c1e384d29b2b140c018874d05fd364e1b583a9075a1e0c3da83f5056609b26c8c2b3162a14ea690c3731a4214ea6c2c5750b2936061a988f906f634f654c88c899c71f7c2f84a43932217445214b1399c62c4c4c14ce38b7e17444c34bdf8b9e172c4c14bc58b6216cc3d9851495071a2c3cb496d86d612545ef496386ae0d64562495d92b635a417d85530b35256e2aa894d8aa2166a4a5c7df112e0fda4a3c13309260fca4a0c36b092a24ee3ed83f4926f10b419f8347124524c63c48bc482730dcc5ae40ef86e615d407781390181248e445808b02660fca48ec7ed0fce17ec30387bf12011b762f287df0dba24561b883fa92131e342cc49058f2a166a47cc353072d1b763ef800d112e0dcc1fd46d98db21e1436e48978276003210fcd05158a225c4808733043d23c621c8a8291c31f4c671484b91c2212a457c8e1115d227e470889e910f2384443487791c221da299c91d0a65020e48e8082800b247400248439282210a431c94110c523b64a689369137253444d487b929a21ea46dc94d11f100de4ae80369077257441d48d392ba24ea45bc95d11e122a64ae88da912b256c48a489391da22a2438c8ed116d1e064b1878090ab258c42a486d92c6234a04dc9230135009649180248a8f251c2a34869928e24c20f3c96d03cd1e064a587808a8f24242a34533920a14ca0f3c89303cd215644a81e6813721c404d408390da020a423c8690105009642a8024800b211c002484390860012425c84b00092b262078ac8964b1be45924c17877e34f2541c36b182d294e5298a829503170c5404c258f6630925b6c79d16d934663d68d1899c715cc6714c838e86320a617c6e3185d2d861b58b6097f70d9c5fd4c1d86b630725abc05716ad354624a8d80950b294c5424d15863e34526a6c82b1a990b961728d851aa1363e2b1808a9b1b19fc3604d51935218146a84d8b8c8a19d26c2cd851a6136263d985110da93616517842d1b0a0ef423f84d29b0b0b946c28d89141133462888cd09b131ef41a988c71351361e43e85ab8b56020a616c0ed000a30b443c48c78c0a231a6c2ca2f0b8629d46a68d839056297a6c0c7b11aff1f6c41242e585ca34c26a1c79b14e92d8e1308326969718fc2998b4b122d))) (q (q (ReplayFast.packedGroup 6 0x4ee3ef813a8b6f0d142db46e58dca2a727b9c6ff1ee50e763d3839c993f1edc64f4e7386e239ca7dfc3691cb937ae3448dea996b15e465a4ba39b7e277a41ec085107928ce3db8ba2905b20b45194d998fae36626d1c68f1b451e163c18785063a0c94394497982e205ac03989789f7b07c41364dc586a6033c6e283989f77177c32a4fb984660e227dbc0a100b93ed615b83fa9f67004c62b4fb189ee16627d7c7430fed38ce1bd837901a238ca67accf517553eb6122838a9f572bac3f64fa9820a04827b2c5490acd0b8e0368007006200a417182db05ce0fdc056855b02be04fa74fc3fd03223a7a4a5c19b0bce194a09dc13b06e6002c003853912963d941fd4fa78f0a1aca7d2c2630f6a3aa27d1c74705fd3e8623f836b075516de11785b691b71edc7af463b8c7618e446d4c5b8dfe316a7cfc6ff0d613e7627b8c3b8dfe30ea5e9c5030d6e2f4c3458ab89d531bec7544f9b8e7e1fda7ccc32b1ae2022a7cbc36b04be3e5624883aa9f271a440064f91889218a43fe4f8f8f2a16ba7c6c34900920a7a7c5c439026a05ba5e1c6e50cfe2f0a7c4cf431de9138627084e515593e1e1d7819707553e161b781029f0701ac0b34f818aea2a443ca838896cb31242818b650d163dfe31286130a753df62cc859709be17cc350888191021fb27bdc5990b2e153c283429b852e0a6c1a64f79852e00a414e4f77868a0124117829e991f0db46474b6596ca31227afc0b91ebd3dd63d1846b0eb620127b9c04f046e0a7a7b8cb3b15212e461b38b909edf10d41c34f6d8faa0d9421b83f69ed710745ea4f6988822d6a7b3c5110a593d9618e82c09ec711fc26a40fb86de0cac07d4f6188960e3207dc0fb01150e761ad8473073903ee07d83ac895706bc25583d703ba0c045634f5f8322040a7aeceb700193d6e1b68267075d3d6636485149eaf00241364f5580561422123c0070016091a14dc29701460a6a7a9c0d5019626125c3c317170d3d462128417146132b63de8cf897470dbc6564b95846e2e525b4c36516d10ea65d183a89e9f062462c4acb863a0c840fd49138fb21ebc48945598ab22b2a5c7c22b171d3d361b48f4b87860e1a7a4c40f07b13d1e4e6820b1365337627c8cdc9e8b0e2c1c4843f07993d0e3df872d0fcd1a0e340868287630f1c1a483410656022c07a83b09e8303c408f4f3f84120874062821e9e6b1eb479a4ef78bf63bda76fc42507020de406280d10ef60d5c01c8ac50fce17ec3038ede9e7b086439a8c650ef61f9a622c7b518893cee2a088ef9a0a23bc2774f3980720de279bc9270d453cd63b3848d10392fbe1df8bee9e6714447364f31877e03d40904f2f8246062c08f4f2d9742048a795c54109dd226e44d88469e5303145624f2788ca211a792c9631e313c8e18383030d813c861b6804b00193c7e13187b5077e0eaa78ec3af0f2a2bba78dc7730efe1bc41098c670f713c66062837a9e2f0de43bf86a49e2b08245624f1384261aa2788c1b7038e022a787c68918f2221c6c44d7589161ec426b84d51aea30d2786c5111ce93c2e3ce86eb0f713c2663b82530efe1b02783c7bf0e621f9a782c88118513c0e127824d158d3ba677487e89e03137c2ca4eff95a62b5c1cc86c301ba142c2da48118a22204277ec25308d21e9c3de835308322eac77988c912d225cc54c87e70fd220146848eaf15ee15143ac85d511f93bce1a98abb1622233c77984ac9b7b1e9c36d86d504961d5c6de8baa9df71e1c2cc4ef98bea3bde3e087e89deb1fa43f385450bea2402779c39504ea0de2778c7a904a631a428e86c29ddf12b425a8e9d08ca3bb60d78b4c9dd70cdc0d784b49dd317cc2cb4ee787020de406689629dcb219c423883b12c6030c1bd4c1998320de26bac18b031e35d2771c6a11dc31ddc3f24edf8e5a240276ec46b1db711b45a64ed9805600c414d4ed798aa273a76ac09d00b93b4e11c800c9da330a42348ae29d9f1ddc3f44d759aea0eb2766c41d09593b2e1b687b504ce0eca764c7fb0f161aca763c68d0d6a1acc3a285049d8b16c42da8cfd0f2a066c6b84ec3845a2e0a758ceb10d613af63e28ebc9d830a0c01a81209d7f15c42ca4ebd8f8e2d32745c6a5006a3a2a75dc0dd0b613ae634787969d6f1664015811e9d6b18442cb4eb389f216626ecc2131bb13ac601885049d5f0d4c5764ead8fa618443fc4ba7974e273a755cd3d073139be1988e6e9d430e2466d836906ce3a82754c6890db53a9e06e86371789229645284b49d4b1e542cb4ea38c2214ea750c50300193a7e1fe83f5085e04fa74ec4671d37068c257484387320e54421818310fa03b274cc419080e279274bc32106462072749c31b1d2523fe1b888fe9d2b0dcc09a83f69d231e9c06a8e909d2707c41604e91882e11a46c04e8f86a611a41cb4e8d845a0d9421983849d17137c2954c0d86d63032744c24b1935236e28788db12012ede5db837a9d0f1e545a34e8584a631dc362886911993a0e05d81049d031e243c986d50dbe1bf40f9826a9cff182c32186749cfb24242a78d9c9cf7032c205837a9cf31dec4024c45877a0cac1d583ad04d23112729c72f1ca539de1b183b9075d39d63db80f9167939ce15e81fa9ce30cac26d48b786ba0d7c41d451f8a3e005c2e785c3008a13bc45b885c9cdf083c6764e6d8c8a2c3a59fcb3f0fd9) (ReplayFast.packedGroup 6 0x214c5cb89571c361a8a538c439001228ac15982f1203235ec40a837113e6407c81287ff14e10e6e1b8843905660bc40048a2b0a7624540998b8703fa40641c58be887270e6c3ba8392a0530bd40fd8315069d40966608439001228ac15982f120320dd45f484390566002451582f1203220548109025205640a2816c8c1154e2afc4b28c70a05710646bd8c67141140a68058a2ea04f0584512502599822712810ccc1138a10e4159800914560bc480c8a67204210e415983710d22099c0fd8681001228ac178901903fa25048058815149a28bc53a84190f7a1e6c6bd87b91e3625644a88b11172e2b741c086a50b1e1fa2810c2b306e21a4413381fb044e27ca80bcd6902e1402e15982f108721a0440a893705ea089c80584a702e229340b089f2a02726ec3788a48a0171a040e58bd8a0130acc178843905f60024515853b18fa36648054e4b8aaa05b25a9c77f0ee60e52566c7dd0fb61db2535cc6d16a6357240ac009145620546df8a72902b2b3453982b305e210e417d893705fa088411381ef03fa1a040048a2b20320dc40ec87d507ea116c5d08317138a27cc526834f1af6028c535894114ea1e6c3dc894f12b2254459b8b11172e205429d87090e521d5c402877b0eee1f1c1be86a30d4a035c0648541155929ae4f98a0907921e847878bb9129e033c5698a6b13192b3621c800914560acc178901914cd29ae08c80dd11f1205631481708d03404c5398439001228ac15982f12032205466089c506e2404481290090d22405c0fd81fd05f61cac6bd845b0d7627cc533901f0ffe1ef43cd87b914d6253c4ac8951166e224c5cb8d09100a392c5668f130baa1a0429f88c4a03f27cc6bd845b14ea40844a08a2f1412106480f5021927611fc4458ca9038e4084535502586e20acc40a8691202e07ec80482f1202210e40048a2b065224dc1768ba1204a116c0b885f30c4a409c6cc853aa04f28bc570c9f314ea10643de8ae1095940968098a72a04718940b85017a012116c40a8cc105e227141b890110872002451582b32032092c0f4826705ea0bf4194872b13e6405c533501f8f423c3c7798958a02f1bc4109827f1142228c5698b970d461dfc3b98395141140566bd87b89b3f0e045d98d0f883227ea178c009145610e403b82f118f9330612e8d0e89c313844774c679e1e0d4c6334b878962344240ac81520112b3617d82f50e5607f43514acb924e2d9a40ac2f1202633045c38acd0872002451582b320320dc4808881505f60bd439581fd202e24ec417861b02e1205656682b305e2404c5d08317126e2b2c0c9808b015620d4418861b10292e1e17884391a220d145d08317202a2b2a566c2f108722d0c6608acb03262b345c38d10959b0dc480882f10872002451582b320322b345f4c9c517d227ca566c37120220bc421c8b4319822b2c0c9800914560acc80c845b1b3e1cac17d8329126e271453989f3145e29b420c8acd1e15156e312855a9b3f10e45a190171256367a80bd01f092a28bc80b90218be605c280fd00f14e329c45338a6d203b1ee44938c2e9b3f403c21c8b4308fe24ec44584dd0796341c2f98a7114e629ae3dc8951172e2b743f287770f7a1a8c5354cc186e240445d08d9f1982407c24b8b81152a070480e501f938a408480f8a94a04327140c6901d0382022c80fc4911dfa29ca5a1c7d51685407652f901b8b9e263277eca7513e628bc5368efd14114066114888505f9405e80789f314e610643f6896916220de41a98cd514093236114874919192f8e3de885a95970acc0048a2b087205b448a8be285e30acc0048a2b08720dc403b806f0a76222c5c08693122a1f740c988f109462b2c19282f10e51367e1598009145610e41b882211a22367c03b853b0d26245456590158326022a809c009145610e43ea86271b7e1fea808c2271cb9402e18b900aa01f2714533900d8dce29b2805c937094540260048a2b087223fc73e8c7ca00f299c3798a3ea00b1fdc2aa87f896eb2dd41c5500388e63692800ca9915ba00e41bd4fff882e12d4257838106f20cdc6ed8ffd81a2258a7fdc4510e8e1f4c3fd4a2b887204dc3ef8c03145524ee242893a9ff312041f94ff78a0624127facabf185d3fce10b89629fe30af448a4fef826e05b27f6c22b07153fae03982fe9fd3020c4a149158fba24527f3c2b105e93f963ef8fe3826e0fda58ac71f16293f860e3806b02e1349e26e84d7062e028c6934d418af23502686c435038a3432773c4191dcd3f7e39985ff0fd93f763de8f4318521fa439985f5169912867c383ab03f60c742504fdb842208045624fd9877a0eb20d8c86503613f5e3a486b69fab089c7694fd3983e31da687c3710d2208846874ef1842619fc1a987a904a60e6446488cd172e214c4348ef10d493f4673e8cc69f9f1b9c7e74e8f8f4e3a3a7e7c67f0f52094c6518ddd0d853f3609b816e9f971f7438f83fc9f9304dc6714fc78f221ac27e2cc011f8713dc5c44fc1992618443fa4f09878e39ce02881189b2b13fc6ca4c338f6e30ca3aac6931ce51d3e3a785370ea93bc63768ef09b2b00bc6ca4ec78f523c22742c7a91d0936460048ec690231eb440840ff8f6e03fa491c42f124531f61b88d9098b7316c63e4cfb882633ea787c7a10f7139ee37c8f0e953b0d5473d41e786c2079a0abc41f02ad)) (q (ReplayFast.packedGroup 6 0x305e24e8c1697ff096c5ff4bc98ee61dd45e450b1808e048a857c053215512ae0d184aaa15b014c04550ab8382048a854cf3313193de602583bf04c60ea41d78f791742046262dc6fb18b5383e025811e84fb12b4707827ca14f1c2c72350a58faa23c284fcd0711e130ae36f8c2b0dad2ec62e88a3e95f71d8434786de94530dd45148e310832283a514d0a51461285e84f84170802266a501c8290f9e2ec2008ca0314520ffc00884170832105420089a514c2276450b849506d63a5466083f71a8e003409b88f1045e2bec29d401186ea1e2c3c687cf0fb600445188e31141d42962008a1ea147289420c8a4ea14328942008a12a13f283c205899c95f70d143a58afa9ef3098c7bc8b22a13b1f5c541509b8df61a246248b230f2d426631389a8a123299c3778a3ea08315c42bf8a0b13f2266482089cd0f9e1fec3a58743212214ea84bc49506d60eca84ac4f10a75424e34484f7180231045aa50918c963f22847c43d07ed42362bc8796a117172c51f5089a0ca1fa22e6c5cd147d421e34486f9180229645aa85710c2229fa842c8290cc1420e3468796a10313f43a486b8a0ff13e4006507d8c4a4152799c5d1147e350c83c85c91e650f4e1b583d29e671e643ce879f1e6540b681683789e6729645268f3314d92d261338b48a0f727fc4d089d514261254314861520a141e62e78a5ea0ef13e42ce4011883210046878a1f00220dac3cb507588a237da839c6f5147d41c63cf8a589aeb05cc3294bb19aea2ec2837ca470c422682836c68904621ad2835c0bd0be141a60f4826aa0cf116c5b950658be616726afc71111f934de69b8d5f135d418e5f48378a0c31dc467c505f8c3641762b88a7e95872b0c1bc4a2d94de10645164f67809e13d47b34d0f9a1e282a82dcc230b65405e03b9016a0b315c42cc5057980e28c421189d0a0ab13fc2ce4f519ea226ac20c899ca0a7356429d50519a8e14ea827c6a7209b137c2ce4c75972a31d25a1c02b0a0d22fe21e8b428bd317a43cb43a3917e0de207fc0ff0a220e8a825c4cf098a0eb21d1cb3d07461b6a824c5771f9141168228a3e8a0b00bc2ac8504994b3294352504789f60032822c5c71499410e7008a72a083282c4ff8627133140fe27b859c9eff293c7bf89aaa07b118c81e40ff8f22144458780ff0bbe04b281ec401095d40ee21d87faa073113c805503788ba12b264cc7b706d6326281ac0310a0d365e0e18d96a067076c563503180e605ba817c0e71075236e1d588db075140ae1de90298386134a7fecffd070140962f9896aa03f07c4135501d86c60ee41c4501984160e02805c36307720e1a64ec7b71939402622e8e0c9c17105c7055003886e0e1a42fc04510be211a7fac20915593fae01089629e5308ec6794f059b5a1b7a77ec2530725392e1178fea99ef08b467b4da586b6400a6b4c2130501344620c8c2898fb3ca44804c5d81620e62604c33516992e1e371901c95c30d4c2348da4952b3fd446040df86be037c1cc4a4986b6400c515cadb0f71262e10989111bb1255e62e8f0a928f0d4c1bc49159f0e3e5c045476f93de1bc44d847698b1e40948058cc10d2210e415982f107360dc44f9822705ea0bf42aa9029014e05c22c7c4390d020dc43b7858f044e0e141dc8e1c8b1f205421c82b30ede2504178839b128e14dc3b48915152a255c22d88ff0f7600245159019170e1a044c5858f0be628bc80789f308321fa44b489651622254c1bc87750f71262e1598439001228ac17890190ede251c5c38be88b1f0ca480789c5145e07645338a4d13e610642c7898b181212d44528013019223940b88ac515ba07147c48a5e8b1f163c4c5c19f02e1163e51789f30832302425a88e515322e5c56e83790fd21dfc4c586a50b1e29324c5ca49019e262a54ac43905660bc41cd876f128e255c22d853712821da434082f51ad207a4193808b02e2341c54a89891499255e21c82f105661dbc4a38b8712820e6c29e8537102a1f843408009145640648078769122a255c11382f505fa0ca42aa854d106228bc5268a6d14ea1e8c3dc85c312b2297c55d867b033e12ca4abc43917d2255c39582fb065228bc5338a4d13e62b8439684190bf2240425688e515320de4538c38101ae258a4abc9c5145e299c5368a7513e6376420c8f04922b11fc48a476f873614dc21c82b305e20dc43b78937127635a43b489151116071c0b84915856610e4178893705ea07a41cd8d69064e3c440b8476f873610e415982f10ede24544ab8ba114e208845c382fd0266392a538c76f138929ae5bb8abc92af34444e249158ede10e415982f107e604cc4ab476f902a0acc21c837104e629ac3b7891511fe1e2c3ed81fb044e3bf2535c8150872002451582b305e2406417a81fd044e28bc81589f2922b0e6c21c82b305e22e8448a82fd0aaa05c248ac32908b610e40048a2b05660bc480c81fd044e29aa3b7c31504e10e6e21c800914560acc17890190a7631f434987dd08b60e6c17e82fb0e5207f41138329062e29c448a876f128229ae5368a0914ce29ac4f9491587360acc21c8009145614ec48a813320424022538c2b308720024515853b122a04cc1788957970e27121cdc009145614ec395843905e20acc48a8133170e1a4c63e901906e2299c4e2839b1af629c411382f503f60ca4125827f1146) (q (ReplayFast.packedGroup 6 0x3f6a249c2f10dd63c2c4ac8abb1126237c58885c309261dd62de8a5889271f5435d87b7101e10ec5b0910308b6124c67e8515215a046c0cf8775095d203e4ca89d503522cf42b88fff0a2a166427b8d3685e31bac78589591576224c46f895115ba253c56b85c307721aec17885bd101e2a1454589d714b62f1c340841912d600342f99076901f0dac35d87b71eae163c4078c0713c227541d9896b167a15c412585f30a1629fc361867f13b53dfe21c81470832428c7bf90708b1f10e42c7836b0f6e3d5c40783b32202090a46fc331041643ec46f828484fb0cc410590fb04fa237e0cf88de85e3256455d843d0b7a2a3454290a515162f1c85a8627023613e4278817100a60034178807a951b1edc7ab880f1519441619b8846a2071f5421d824386d6090a880c26d0f1a1f7c04486530b652a3621e8a8ca1ff253c4ac8b371576201c32ec65d095d203e2498491011642b440750a5833e070487d903d13ae429450a50fd998e177287dc41521a543e65aa8a72a1ef100450e4b7796ee40f27abc0f90f6e145464f8cfd0b621e540448085036a252c08d83b31eae017287ac037127e1d7a879c9ed082e268a878c4af095a025c19681b08957007c200835508c61f244a789591aca2aec1ec903d095612b2877c05103820462605cc0b075120063bb88010d8143b6115800c9ba3374473b50b78faa42da7dec31b1f792a363ea836b151943ae25684af066e06c2874c43920e13bb67838eed21a5439e0da8166a1cb105419890d90416434c71d846d050a438e04881b0a1af1f241aa8401207a117c0ba81b108c6025c2564a8d951a435a121c24321ad3ece1c0828506ae0d647d950e193da268c4eb81a9082e434a546c43d0faa0fd415e8a8d121d3cce24883a906360fd26a9c9ed21b2275a523c1351aa6022a1cfc4631439090e1d981f107e901c621e87d5182a1edc1cf84910116090c3aa8a47151a04dc0388170848710f43ea824303de1e5c2bb8f3302e2379c038c0710a753cce21e87d51e662a3286fc1a91c1a12bc86eca1713c9436e30a816aa1b3105419884aca1af0ecc1fa831b04d9435620f8ef71e0e434c48381a1034e213267cc7bd083e33e2869c33109692f8e5f185c3148928664a78951166e2b7484490631ed629546eb8a18a1a325644a88abb15ba25ac4e38a1f12062782867c0b118ad43361df82630f6a015c37e8bef053a07f41948379095a0d4464d50cb866e376a864c1a1034e211a7edcfdb1ff9431e21d8df6a15311b474d4a7193ae211c1058a7115ed3ff67fe8378a13f118c706465b88c640f432d8d08a113296c6eb8a1ea0b7416c4dd5071978e1a0468388f10f1a1f743ef859b001a13fc29d506393ae375c4e7505b94260d543e48463207a30c467583d9095a08442554f5b8f6a3d6a603cc0713ea10744e55051936210644e350418c5201d40b84f338e7e20cc3fb4f1d9d3228a44fa4d43808e0032439cd0510e5306e5aa8a6697e71f543fb46d98db61b643478cb096ef2ddc61843ed82661ed41b588f101160fb413483aa97931e6429d4bc786d603c45e34b9d86622fca5a4c20b18622ddc4814a5d8f6a09a424883b2948f2a340b540fd871208cc7bd40c186de15e407e905b018128e61db826306c61a4411184a08f331f4475c45e380162d22008c79d14da1e8450480111a861e642f1826320e2191485480f9077e3c724ecc135018100463d08a0920e2350c79985e304c6004424583bb075203e44c643af9836207a008d0a90f3241c407c8b9d0bc60efc1318a33075e1e541b68c3318b63d7484883bf17ae098c6a187a10f361e640088a471472003452e84e3093a2f242db821913b13d7607c8f5c98b71e4c1318c5b1645178e2f189c4973b42a483880f90bc6430c4e244ab816612aa2f1c7a1141242a42f183bd20e203e45ce80f90239347e49589de96f3111c5bc4a61931226122f1c5e321521e845048d4320e2191407c8aef1ace15c44dfc8911499178e5178d1f0bc5269658890628eeb105c4d445e3a0e2178c8548d430f421dc43ba89a520a226fc50289ff14161bc484449bf84e61dc43ba9041137e298452e8a4704260de45e48aa709be25943f485f31d7d4106820909f0b9628d284fc5cb200e1dc43ba8a3b14824226109837917922a9c26f8965211141461ff8419082e343c7a88a2920ae12546a38f7f213d269683885e321521e844d28a0904e641444df8a5d148e084c2b88bc920f7137c2cc5051a11641062888e75149926963f090711a861e841ff8417082a10044d29051208227fa4d2ca47121a2692828d0a9082e1e846a18415080241442e58a35121a267a828c3ff0f9e14446198e750aee41ec85089d50ff612543a590508bc7347c2f14c799866397c37c8c790aee099c5aa800d09f63f1a40bc047101f070408d45e3a0e2293485487a10f32350c504857121821a2407c85b316461e5c3eb880f102e178a862c7410d6d2e761de8af904d22e727bcc3bf04c63de459183aea1870efc13183a8a183140c2cc45e38b32165c2f18c4a90d71f5c4354cd399a61f9a85fc7db1d2942f6281823d0d6d42ee0158f7aa08f03e46064bf584622fd2408c6fb0a22015c63c88110a5a097407990469a37047409180f71a3542e615b8d98a16f10ec3fb50b58c4e1672859c7d91895427e3ed8439213d) (ReplayFast.packedGroup 6 0x30ce1df811f023a43bc0258b23173d292e5258070982b1bec5ca8bee97c716f413187b5077e43cc4d189ed03522f8c3dc8a8b0dc2015c5f7829d03fa2ddc50a836b122a029c0914be392b203fc55d8a15095e0dac64d4a3384c61ed41df80f914662ef4707800c978f015c561c4f70dfe14b2546c7b7150929c607c811e94970efc7d94a1992d225aa4eac77b0eee2b0a4e9c4af11c6239459b8a99183e0de24d3ccc90241252e07c8ec480e301c452f465b877217d61b18d4a80e301c4517458f88a214963138d9d121d12ae40b808a88db269c84f8a1a85e327c44f68f0d13d109f62e585bd0f7228dc378908714a901c60388f2500e20bc44e185c31376172c78689b881ff256458884aa818308fc1158bd080e31dd403885c305e2167c23687b9149a15c4786900701fe4304591407180e2253c4ac8951166e2aec56e80c106c60ee46a5827d2112149467c89a88a4b253c59b908906c6254456e85250b8625ac2f9858f070e16741c48597089600c42ba90ed1431163e5f18463142514961ff838684fb0ee41b19039070e26a41ff844d0352434c83140c192b22aec03880c1028e0e7c86f40c192a22b744ac8abb129e2cdc0388525018209f42c78f1d0cb5163e038894f166e030413e8a8519fa2d2469b427d93ca375c4f640c1929e2cdc03882f10f6e03e413e85c3018215c42d986370b1e279471589f48b1f253c59b87b701f215c42d986370b1e3c344ac8b110b9612ac508458f94de38ac50d427d921a09f2292c9591622265c4cd84ab99d612ac618427d80e2170c060cbc713d501c61b580710772400c6a58ffe80e30bc403880c113e60dac2e185bd0f7211b413e852514b203fe3da86e11a9603fc8394525882e293c0508969195909f637886e10a4a1ed437a86e106d6352c13e857101fe2cd4344900684fb404c63c8a34836b254456e81b519f227d20dac0a112b103064ac89f301432c4455d8fda80e316f4050836b05e211b43da807113da352c3dc85c30dc21bd44f580ff13d101c617880a108da26a43dc86e10de2170c0388a590dea1ed41b580f901822a3413e9021087206d451a9007001a15c486041b58a2232840da427d9a9603e437a86e10f6a163c2b880ff1482274c13e8969204a165a2c7c0f90f6a27545279013146a09f43de8973164901c60388525950a2a2c8498a5480e30dac0388d4a88db295c2e18525149502862de82f10142269c4d187b501f2170c4d08b3d0a22172c4cf427d882a09f20dac0f906d630cc6b38c2312960fda050c95115ba0dac17880a113e227b43da80f90182352c03889f5151a170c4b589eb035f17cc45940a192b22c4455d836b05e206d43f087d5087a11b460a8d4b1efe291405080f1035e23c47ab90aa836b254456e8959157606d42e18a5b148a1064688896b215238ec2f985f50a8a3bb463141b592a22b744ac836b0f6e03e4060858f14ba2a3413e8a710b8625ac2f988b30369354e78d86a4836b275481084391a0e00340458073036a05c2538c36b14ba2784810843914e109f64498abb04f92a361b58a5d07fe301c8108a71801a01cc40b808b145b04cc873458f81f2254456e8959157629bc516858f1a2225ac8548e3b13ba17d42a28eec88db01c452c41af93ae354c20a90fb08da11ac0d78a7080e310f41b587d5182a1f843db80f901822a3452e808b0382046c023800d1d96205403842f185e2297a838cf0b129e25646b28abb1622435c7edc41720e23c667ed83591e3141c671d90c9095e432c25a42f185e228ba82dc23f045613dc5e84fb38f6e03e47628d4b023e3ecc28a503d880a4372178c2f10d7614943ba50198b7a27b2730c67f0dce39827ffc3871ede0ffc21985bd1346275c7ff81a912d22aec8694fff94b632b44d14f7f8faa10f4313890e9e67105480c4ba9886e0e12178c2f11efe2ea41b18f329eff3dfc2e189bb178e3c2a7d9c04d16453dfe178836b1e67352c54240a186d6047c08e8f330142022a7abc8f1102a350a6a5c7b701f20e8608f811d01422e7a178ca2f0b860ee435d82f113d616f429289ec85e30bc42e186bb0742352c4dd85bd137a149607c85249a9728a47858bc71eae03e46a54f5792a22b744ac8abb129e2cdc32dd08912d6196c69b4d4b8d76149246fc21318610e8617885c311be03e479286eb1e16253c4ac8bc7166e2aec58888931a96041c0a383a119f9237e2e186bb11be26ec2928f258b7a26f246fc2f10b861aec3758f0b129e256459b8abb1126237c5e38cfd0a4a352e4d481a9207a34de2de8a148a4b1edc59e85710a2a16cc2cb85990bbe1494329818f023533f6486862720c63674228890e978f25645888abb129e3594850905a85e30ee417889f2901f0ffc48744938836434a178c2f113890e8620a8bc685e33c2c4ac8b111576170c1dc82f101f203c407a81170742124c67e8f51101e16f44d14cfd9e1625645888abb0faa16f45428a8b21c2268c21d88ff16c206a47ff800d011607f403689db89f200ca249cf0b12a22b744ac889316221bac1dc8107028e124c4ed85bd150a296c4b58bc70be6318e87489d6978f0cc41058fb315ed276e6038d4b1efd124e1b587d5087a423c1fa8137150a2a2c85a862709e2318c3fd42f185e2124c7a88f0b12b22aec58889a9101f06a425784b5066e3ffc6ed82111e4a))))) (q (q (q (ReplayFast.packedGroup 6 0x21f23ccc7991e152556753880690671d0c419479995b635720dac1b5145d1e161fa902107f51dbe2a887508c7b1a441b88b34889706a420f84ae873714ec3ee8ffe836b06d43ba427d806200320dac1b517ae01c42b8827d073626cc4e389b108d2128c4c985970b32189430985f30a7628644e0844b136a101c4b58d0f12be172c5b68ad3166e26e44f089c2889715c44ec8365086a1f741c581fd0062003480881ef135e1e5c39a87b3170e270a1cdc27d17ae06d4038839b08d2112c53984a383521804715444b894626a43b790150ae2165c2f981070c7a11a44a7895915a62cdc55d89dd0f3227c44f08f7b0f0a112c4aa47858f0a43424aac5710b2e184c11c80730716255461190e70ca527c65378a1b080e343a4eec95115ba253c59b8ad30ae2166423489d906ca10d41c58a39006227744f0cbdb0a223c124eeca6514de00347b5901113b91dbe2b885970b3217cc86084f70ede41cc3dc476f88d225644a88abb15ba1dbc3cc89e112d629ca4f0c3ff0f0a08ec6578fbf16551e666648903143d1e164f08407139d1dbe21a8f7e8947041c31e846913ea27c4251876f0f72253c59b8d090c6e3e5c23644a38ae2166427b846d8b9627a21cdc5711416278c2cb85990be6153c1cd908912d628144b286f112a61ee21cdc41f080e10744cc89f9139a0e6c4ec83651da6397213ec9c500e22f5c2b881b5020e09f4234863d210e1e6423687b9200e1bc453287b317b614442cb80f7161e1844329446d835224342b8895912a22aec5cb8e0d1d8a12bc1ff89f30b2e1664308862309be11b43d98a1d06ca2f22236ca6513ba11b43788dbf17f633cc5428239001a348429d80ef0f0a128a3ccc27d08d2041c31e90870ae21e643dc859909ee41ca3ccc571218206a44ac8abb1d8a12bc1ff89f3165a165c2cc8caf0c22277462587b30f3109f6486857113c626640d4859909be422450286f10f7225644a88abb172e124c4e6844d04fa33cc54281fd0f662d9c503427d97c638344fc41b580e206d413e8f2514fa2ee42c7c5bd14b509f60da8f2517ae06d46de8469020e18f42c789a9082e3bcc2de895904fa295a2c7cbd7036a36f41a9846919f2163c2de89d69b7b01c453e463d88d218f478583f9129d06d6038837517ae15c483181b5136641444e384690f7a28644e08d0f16da1ee44e185cb0dc21ecc4dc851117b630e46de80f31f25343e3de846921fd28662cc84f70d03172c4dc41b58ae20dd46878a19177229a434081b51fd71bc43dc46818d0226aa5dcc4690832404c69b89690cb225aa340c35308d233e41ba857f020e278453486f104261ee46338bb9129e3c7456989d90d023a3c570800d016209340078c56943311a42cb85990be613dc50c8d9f8b962902687cd0f14161ef48448a050de2084c78d87b9154625644a8872d16222e5c56e8ef506f2367c7f586a4a113166427b85cb13f9418e5eb857100e2243483189b3132611a40d48417095e172c47188e511ce26e45698a9912a63a3c4a387b901ba07f43708bdb1736270c5b689c0a0c701c45eb890d20c611a484481a9082e33d477984af12b2239454c894704ee1ee2844cbd7210f24344d44833906642da831c9990142256478585cb0f72281c4fe86f11b96281227dc4fb0d7118be464896f11f22eac40280dd04961d5c3175021832604fa56cc37315b1404e2348d3712e634227b7c3651edd400e12690ce9fff0dcc09a8fb50a753f6e3ea843d1bee18543148073047a320c29d4ebb84a61bac3628afd0a163aea6c6c2531b1939e61298da491730c0c1838e7907290ce604188b906713f4e20b80d514d612ba4aac78912a93ece5c680310a5913b610a84ec9f2f2cdc5698f9692ab0d443ca8955072d3e5e2888d671e0b03747824f8f86220e5250ccd370832286231ec63d1e153c163d98393072e092c3bd8c1f100a18dc3ab8f04929701344a54f7f86ca27645bb4f578f123e3a79bc07114112f0e1298bc29ddb2b546d24ecb866e069c2594ec58662106c2564e2b883e38aa73bc0d5157938ae571896a9c3f1ddc79b4dd78faa243a6ddc02f0a0d34de20c8ef293b30dcc4ec4cfd86ca400a4ecc0f313b133e620a8dbb21b133261988ecc994304dc86d4b538db61b540f4888687f32b5c56982530dd630cc77e8b5307f12a161b28a85071619f40fe86a4950b0d9459a487d95ae2b4c234825318ee30cc77e8ec706ba0d7c0c2875b01da21e443e8a851075326e3a390b698f30e541cb80e71e0513b627686a498c729cc203841d139d30ce5698b371fa518f637584690c792f8e234846313f12dde594838a95972db42718aca916f138c5b3463d92b2224c4a78b3715ae2b4c1298c771dfa3b1c1af8c1f0eb618f4076887910fa22dc542c5ab066e38224ecc57913b128e67bd80310b3128ce10c838080e301c453a494b89f608f470f491586c60efc5468a8480e328cc1b18071077e2ddc0258051151a252c3da82631cee24540788a3900192a3602b804b0712088c11a8b311ef5252e5468071077e2ddc02b851512952dde5198071077e0d8c542cf4114f30e247dc8a7894971dd452f494b92962a12250c25b191e1a3425083df03f528ce52f8a2f00e2292c5198be30f6a0efc61980f50b7a2a2c4f680570dfa42bc5f78123011607f40cf8f9716ee2852525ca4b0ee9) (ReplayFast.packedGroup 6 0xedc2fa886e93b31ed41d54993878a32fa2fcc0571ae90fb653985c913b20fb44e28da908321ef44c486571cba05ec4c9896b0f72287430185f90b161bc41aa8b4919d635dc6af49d988c628742e4899387da27144c98a091b5226a44c48657131a071461e8d7d0dd641cc37a85bb14da296472089d90a2203e41338269001a25842554c3d935210643dc895912a22aec4498add21ca25ac4ef85f312f310e44bc43ed94e63b4c4f98a6d0b9226241f6841f1bae26a21f6c98d138a0fb461e86890f7a262432b8c81160e30a4395817b0f721b8483985bb0d662f0452c823f1cf6397c006417b929e256459b8abb02f6201a640c7bd12be259459b8953100a1ee42dd87570dc241cc6c48a58987b116c2318469143a28241b283b90f6a0eb4254c0f910dd0fb64c687bd1312195c6bd8a670f72253c4ac8951166e2aec4498add160e3dac4d489df108a07141f6880702f6101c50e8769095217cc307861f1b7a1f94006872b047201cc640853a89531da40e28d0d1c710fb62318469143a282425483b912d617cc1f644a987fe0d8c3da83b9187a07f42544dd7883a101c4ef8dd714393b4e2e48ed3138a3b6643e8a0898f71edc63d4ed390de27cc32d898c9d6b1d4438f83650f0a001c0058fac9d4f08e46794dd786ca10d43b48dd687db10e41f64e5d92be25a459b8abb02f6342271ec3d71c57078c12c49798ed225e2663ccc71fc614ea706c2b1069d375e6798239001a04d46de8f8b02d601dc03785dd0fbe0e6a6dec60f0c3e0e6a6d7c1770689357e3de83d71abe30a20bdce3b095e05ec8754da98f7a02844b48b069b3f3f544ef450997e214226bac1c50245355602b86fd0a2233442978b8d1f66158c76c829f071a0984226834c8b231ecc6d740c7818e1642683ce0f16452c16582812087db341c1f6816a9a6f2c1408e812301ea42b2687cfa514d933f621b8ba916762ca265fc22d1ec12c1e20f8b06996717e43f44ca18f6a32ca4d7ca911faa26ba61ec36307092f061158bc097530d945d449898ffe129c4c44bab8c522eaa48fc91f0c7d302639382c0974f1fe43ea8ba6977318548244bab8e8a1fea1eac7d507a92e467838c0896fb084c10588fc963b23cc2774b178e860adc17b4af58d161aca546c62914fb1d2c3fd48158faa1f8440a8df71fb629f24c4c07113112a2e4b183788c731f1c31c880694c3173c53044a988b612a471e4a7d8c5218547ff800c94f33bdc79f4a2995ea1cd47d54345803e23e40588344942f3bbc1978b4c93a7003411f838c90f313dc0608c4e80e301c453a4345895a12bc1a28baa90672aec58884b51e324412407c7930711197645d895f157a162c4b545b788d22b4c59b8c3d15c1163e23484af21e205dc6f88b1d1d1d0886110825d05310d161818097206508ce5c88b7c80e301c452f41d786d20e220dac8bb154e3594473817521e1063e57a8aeb17a9029e2b98eb480e301c451740798e8610ec15b8c8305ee0d1403c407197ae06d403880a7031e075c1e2823314fa163c23483c50cba25ac2f985259f02165a119c3ff14ad075e1e285710b32165c407854f14ae058c31885df13e220cc3c4836506ce3d5c2d98455001a03dc75981d70a2a16dc3648f76831f029c5eb80710466406453e84690a4a16f45458a5b1a1e19740c787b918522954370872b1f89149620c858e846701c45eb80a7036a08cc4fa89e30f7a11a458b89f508d2128c4cb8e99180e27643b4800d009608bc039803309f211b2119cbd700e2029c0da8a09046611a453987bd162d08ce20c8f5120ae28a43b489d9001a012c1178073006613e46cf418f8f7a43fc32e87b9185225ac34e865f0cb2274a08aca790aea03f2053ca1717ae06d41e28cfd014e01c443c8525141211a408a8057023e048c06e819f095e238c5698b37072e30746aa4115942e2f5c0da8a8b014f0f142b8890d0b2e1844407818f13e220cc3c483671eae16cc006811504663acc05382950a2a1b2414f4833878a29e20c7c18f0ca503f61c4823501f9203e1e28123023a012c54680f3165514961ff8525078a0e341c3822d0f2a0d946728da88a4b0ffc2928997207a106c3ea89cb1066203a50bc87913e5243e4ad853a90f31dd45eb890d0ae2243c79b8469135206a47058cf511ca2a644a38abd03b6031406885970c2211a470588e315a63a3c06e8bd70ae2167c0da8107177220ec02b8879178a35d4076490f86ea2f5c20b84150802243c48685bd1941243e1ff8995142e1f54487883390662ae2650c3ff21e628543138dd6962f19743f486590cbe2c5c68440a782463cbc05381d68cbb257c4b48b37157619746844c2381e600325e4c353118d2ee62348107028e06a420b8e0b19ea238c47288e704962b4c54c89531d1e251c55e8f0f01ba02c40fe801f03b61b8408d883b053221e405380ed02e6075a56dc1370c2a40c2542c6891b1129be3718cbe94cb0f1452bcb91071a08cc5be4a1b8df629b250cc469129e25645698abb16222b84256894704960ca46b04a07887a32820b2c22f02c927c61e2857901e6047c02b8bc493c30f14116844d07190cf619e8fe693bb0f1467e49c3882a2bda4c9c7bd08d234dc1a98419202625644b4897319f21fa461485d50f722014301870b0de223f20dac1b514bd21f623486eb1e16253c4ac83f91126)) (q (ReplayFast.packedGroup 6 0x195c37887b9129e25644a88ad3166e2aec5888893172e0fb43f0800514121b64072875d100a20243bd87770f8a1f1c3e48397072a13b412687a50852084c65186a501922aba3d2c18511ba2364562889501ce18fa3aec79b13121bc43dc894f07da001432b8ad3166e256455d88931412039460286d90fc225445cb87a50ef61ddc3e287c70f920e5412788c50eba139c49f86a51152084c21447a58f361bc43dc894f166e201c31b8a09180a17143d240e58de21e6c107833104fe12cc142824f1be2438a002c9890f361bc43dc894f166e25445cb895915762b4c32b8ecb14123014002880510121dec3bb87c7072e0e542768185049e16ac48d8c790c7d0016639879b0de21ee44a78ad312b22aec7658951172e1dec3bb87c5072e0e54276824f049a1d744a28943109a03940024c738f361bc43dc894f0b8a2cdc40386370f4b16ec5368a3f0f4a2962602c79b10f91b663cd8e3b095e37c487545f594ce27c43ff879b13120fb44c686d9129e2cdc4ac8b11157617d44f98c731e3e26244d489c5077e224402b84a918093c7e4e289f301aa105c25684af11220e041bd81a70342433410c877b1f7229b2639cb111576237c05090d9143a26a44ef81c50c4225e22fac363077240e44d488b71d8a17d44e248b793be11345c182391676304a36cc7b90dc616ec63986e11afa29ec8488a591a06098c28886d88dcb1b9416788b693e329342348a0908c62874533898908c63fec4c68fff112227c44f9836b0faa116c3cd89a91e3e0714310843d0f720fd480889590542105410c8b1110e20de41c08d3706ae035c56281711bb6017c19a82d293e3116c80980d513e1297652e8f2493e3105c1b5879b1e3e1ee44ac8b1101420e044e2821913e2277a78fcd7d1e3e29ea809c4631ffe27ca808c9a913be07144bc4fff990228724c4c79b0ffe129c03889891309297607c86470a222974856852e9ff70fb45264d538426354a7f9c3630772327259ac7b716693f9e3ea84370ff50f3611683cc9fc71bfc11a8b9a9fb7180c47e4fd5a12a1652609c00d044f089c4ef405989ee14b429480a500b200a45cd49cb9826265c21c89ca982710d421989948c7b18f46094fbf8e3e0fea609cc1316691756614896b0a8a17548534aff86ca2bfa7dccf7506713ece39c8731120d3eb63ef8c4a8d7f1c2c34286be9dbb032c56d4955966e2b4c3e489551839128e23484a29ca31ccc76e462f8f7a004445d8a99166e39443174fa58dfe2e6a7cbc7d520753e4e3ea90c69eff140c2ce4b07866e2c1a7bcc573189616727bbc78d0fba1f7c62585948eab3abc69e8d5c84e30af43aa8729064609c27b3c6250c260e6a7b0c67f1ef93d7602b804b1ef538f62a2812e913f08fc1c443ed8f360fb20bdc46302f50c461ad8ad31aca2cdc6d28c21100a0c4438b8e3d0eba227c4a247278f6a098c1d946958e4e07e434a4f51845a33ca5dcc64117712e4e5c983c506d226bc1c64eef887a3cf26f8c1771be21dec1cb49cf880a106c777897f136a27844e74e3d86b61f2471e8da49e7f035420b8abc9e7b0d945c94d7793ba278a37dc6fb1aed3cde21e843b13293cbe31b87570b213c9607c8d66868b0ddc1a2462f8f4e18ba5c8c32d17210b8e29a82e29d771ea475d44a1844a128278ec4231e7936063da8d809b1b1ea46c64c178f62305a2f1c7b50bc5334637e8cd09ddf129c7774e5d8f6e3972784c7cf210918be3d9862e972310745c84833882e20ca63cc7ab18f10b8e04282e28f4b1e9c7cb44a186da12821fcc7a507f116de00885b68da31ec43684a498f4e292267ac01119e901e629b80789453108c5144115878a04525cec4151739291e21c8a469e0b1ed484d4ef38ae23d726c0c6fb1ef12b6e0088d80902b114440a480188722b6a3b8c771100136363738d8c97871eac5e145e386da178a778c6fd1ecd2e1e3ce8b868ddb1bb47784dc580223712546c45115192c5e21d8b169ddf051c81e439b88720e6a769c3c51f71397e20f90609cbb0ef48234e398df641b26ebc6151ff536f60e68f08991b1a3464648f9802223e2530c65714c128f61398a3c9b77129c78e4a5d86d629726d7c7b1212d0f4e3d883d290d71eb44354afb8f5a2bea6d4c697208533de21f8cf699af0f0c66b45538aa636ea6cdc31b203d340e1df86e114f6340c8484d778d122fd26afc051052934de0648d0d86b20dea640c43720152c1e0d384b493e30efc3ea843b16c234da1f6c3ed14e519764a7895915a62aec5888e8f095e2af46d7894687db17244f889f3083234344b585f30f7a2c1c4d483ed0ffe129c4188989131a07146af8c810f721b842e2858b0cea28fc31b80571a1225cc59b8abb162219742568381141235d619481fd077e0a7a6afc98d07da32fe65f886e9a1b27c44f984190f7a0fb413989890cae257c4b48b3715762c442e485bb131a296465f8805095a12bc18380971be206c44238339118e3fcc7fe4cbf88b6118c2348a1d193228224f8c9f11a6132063de894f166e20144ac8abb1312195c2dd84ad060e366a61ec22d13bd27c64c487bd13e22c1c4d483ed078a35d402b88909693025c19c49f187da0f145a4898912be25a44b28b371576254c68487b90c6e1b842dd85c514b228fc4f88057152235d414f89a90652107c2564b499a620fb42348a090beb) (ReplayFast.packedGroup 6 0x2786257845b08ba28743ed8365104a1e5c1fe81f91a2926564f889f2821f2654085810f15b526564f084af021229aa0eac1d520f117761b289950f2e2bfc1118a91026a42fc1fd84971811027e0b5809f0bb9075671781d513b7170452c46cb88ca0cb476641d5894e041c0ea8c07020e129c0ea86450ae22bbc06e8ae50d9628244ed89f295cb067c0d28d8b0c3626a2365c4a703aa19142b88aef01ba282450e89f3171a27820eac6450ae22bbc3d78e6d168e1b2c0ea8ae50fae2dcc40d8ab1032e0c9404541d58c8a15c45778d8b0ce2062c0ea46cb8c8a1ebc3ed836516e6206c3cb84970e421b2c3b547a58f621f6c3d2896c971b1f6c83349af967626ba41ec0e314b5012621c822f00e60cf427f8625009224140b8883d01152e0e3098fcc809f01cc0274b57887201cc0198d95056e0bd25a8c5730a752bd63a08af4960b2d94006493986de24e24edc45d13c1013e02789da95c7032c55e4adf88ba33ec56f844a95ab337c5758ae883ab02a40ea4ab38aaa1d4a542c9010f823bd252ec219128d28662f9905c93e3332c1028ccb042e3b924f0c4af15aa23e24e7c21d1e29100e50e840313bd027e0b7809f02d5273677086a2932715dc32585b2809301241178032931311344ef497386a60d544fc4961831a127a342c3610eee19fc34287e91fb61f9a4a2c4950755250e57187e68ecf1d9c536493f97e21d145fe493586a6282248fc51114f50f361c583cd070d2376392831f0ed5236680287f70e3214ea45cc361155922a66c48a6c912b1174504487d8bd62d423e3c41f13511f1629e853a8df7180c37d47a59a2a20723aec7251d251bee39c87ec8dcb1f6c53a465d886a26a21b0c7c119650a961b082a51841196e2e28a408b1f1f747df44918fba3ed21cdc16f02d601dc03790fc836b3e2c03b839a834f00342588e4a82f743dc4f940e581ca2242075ceb10d65039607580e507da26343cd800502f6287423187c9034e27cc0da86e10df21ee4536895910fa2aec504890307720d8c45b41b58a321e6c0da8ec511c6239c59b8953100a3c2c3ab85bb14da2a1452c41b58d2e1e6c70089df17ee08ec72a8793036a2e0a0d3c989000a03ac0bd8a1d0f92118c072879b0cae41c40508a6d12e61be42dd8805100e3cbc52c417b8ffe2624002898d07da03ac28c80e50f361a5c0bd8959157602844f98365034e3b1470089df116e39540dac3b91db1069e2348c81141105ee28c82730f723c2c37085bb14da390452c8dcb0a2209a44b08d8f14b903ae44880e507da26340028989138a03ac50e84630f9205ec4ef86fb13c229b44f980d519d6377c45d8aa7034e068459b88e71f7212b20bdc0570dfe195c2dd8a5902f627cc11a8b57078a196c125829f14120ca4776903682f71f24231879b06aa03546758ddf11762a9c0d381a11aca2cdc4738f491842201c256812b0602247a075c98d131200141f689c500ae1bfc28c8697197e05ec4f980eb1c02277c5fa8f970d162aca075c0e5131a1e6c00289890cae16ec52c80eb0f7206d45048e771d223f4c45d8aa702ee069c5698b3711ce2b84256824b060639042d5858f0d7a246c3e3863f101106d61df8c9901f2124458240eb8f36256432e8abb01d628246ba84ac82f70f1467e40e59122039400283ed131a1e6c34b89890cae1ffc4d486210dca256455d81b51c02277c2288f971bee28743dd817a8dcb071428c82731e1616ec5368e4114b2372c288826901f22584856811a836b0cc44d48621095a240c22d8469143a28243ea843d06d61d72072c5c5147e0fb400286971312039470089c50dfe26a44ef862108a208c476440e5931200144c683ed0f4a17142dd879b0d2e195c37287b913521b840e289c514b2015c07289f30f8a28743e48355036a34dc6758c3101ae08140918d05077e24d4504858f0ded1f1631087d5087a1fec5dc8b548dcb256455d83ed131a00144c486570f4a12b437283291412271437f8057077e2ffc7a08f7300191e9622d846308d2282450e87d506d626a4310843d0ebb2eac6f38cc68b6f1da44e6458f8f3628643dc85b71176238c73b858e8bf317d406b8217070117d65628963040a3192214c69d185103ae55d8b11095a12bc7fe832d21910016526800514cd03961e285f8800b17d44f88989131a00141f6842901ca03ac4e283ff1352277c0e28621172627cc20086d992f22872075c415080626a44e289f31dde2872072c42907da03944f885f5000a26344c480eb0f3626a44e289df038a1884228899313e619743dc86e114f642442dd805714b2144471b8b8c81d710a41f680e513e217d4002898d0f36262432b89a9138a071431086d914da1b943dc86e1212216ec02b8a590f6614446688c47171a00bc075817102d210f464446e58f36253c4ac8ad3166e2aec2578df121e110a61f689f10bea00144c6842907fe105c4e789c51e7a27ca214c3ed01ca27c42fa8005131a271437289df13c227cc06a8abd11762a9c5698b3711ce10a2372c9f10bea00144e283ed01ca26344c486d914da171451f86fd0dca27cc06a8e91157a037445d85bb15a62964570824b18491b9625383c51aaa21ba36cc79b0dc61ee44ac89510cba2aec5cb89f3095a12bc1e286e5033e34ac51f44298f3612b425781a7034222e419c40e58bea2822002c79b1312))) (q (q (ReplayFast.packedGroup 6 0x1daa36fc6df14d91b5e36b8a6c8db71b6c53646d58daa29b253dc6bb14f51b3e3678a6c8d9b1b34536468f8d1e29b228bc6bb0a2d09be35d826e8e071aec38147018d761c0228ac6bb0a291c1635d8704a03f12143ed8edca0270d4c57982191529404626c84d706860f2a7ffc40b1ced3ff60bb84ae9ff708ec34590c49ff320a46284fe986a62ede0088bb699ab0f1c2188dab09ae0d24445470d92a22b744ac8b110f863cbc3f382010e19214639a885119aa2bda7edcabb1d9612d2736cf431dee2af44a380d1018a39b4104860715593f4e7bf8fcd961600327dfc0cb0e5a1ccc00880c306f60e041ab821d0d3a2ab43dc85fb200225427dec46303b93ee602b80f91a5a2e9457c4fb58f9236ca7d7c4470faa364c5b08af89f5b2be46c941dd8f9207727d4c47f06d60fd27c6c4471f5d3e2e2288b1e9bef111c6fb4f7d80ae0f1c14f4f73939e24027b1c43118c53cf626e84d7068e222a797c355081a0de2792c3c71b553c7e3088ba2875f1ebc60883ae862311cc18844298022253c21487b89e2b10c47b14c2d86aa0f6a058c0b118593bd622d839696bb0da45ae4eef805202b25a7c7c9169d3bb620883d896e712143ed882b16e53b963d087c308e62b7c378831112be2f52770c08501463ea276ec7af103937463d08aa29abf137426b84891a5d2b7e39a8aa29217137c35448d787720d8c00580f11ba20eb232fc1a9082e12d22aec3bf06da096c6af8c1684b30efc078836f21de305a0a4c7c3080e11741ad87a1129e25644a88ad31aca2aec44d8add072e0f640ba84af15461fa405b85d9029238f2097c7c3080e11741ad87a10f72226c4b487e90fce151404d88c915a621b447183d907ae12bc2ec87110cbe0524304409b8f86101c3d087b9113625a43f387e90a8a11741ad8397072a042c47188e91aca0f641eb817d016e176418481e30e2204bc5568037169a2b7c0a4814d1132242c00082590dea09e42ae809a821711741ad87a1072a0e5c3e184070fce1fa42a29037095e0c0c13c8097021605dc32f833903623bdc5c8489b88ba0d6c3d08abb119e235c81b84af072a0f5c0ba8303012e09e444d8e2a961b0f6458687e698e710e4639816c81cb1724072470d92b22c44574835512a22b743f48545129e004445c85850e193b66620853a9d97224c55d84ad04fe0a140bc830f21c53b2656e8b97041e301275cc41f0de2083c24988e5172e2b7460245d78bae1e02758c9cf1dcd343654f87ec94d71eb4535470d8e1a2c02061c0c31a1922e669b88b89d2325645888355081a36dc64bc95115ba253c3e183550022337c7a187e70a8a182434d85d716011a263448c969cdb1fb439a87e90f7e3bdc008869d043a08243dc821f12a203148004a7180ae0efc5384e699e0e1bec1b0890089f71bfc27d4cbb8bd632ea72ac01106aa1f245804e51846e3e32725c57901e616d2407c503047e203c35b4dab89ba13540e6888a9ab71f241ec8c21024e04a46d5439b826e05bc6ad839a9b630e641ca818301d9077623a801f18420f64402871703ba02cc6d84db388ea007c2398c1d1b4a308440280b103b636ca71bc97306f138b63eb8e689c4f038c76e4e1f8dc229ec36b800d04ba35f2708c0110f3e27b2493c9270f7137c620a8a3293a336fc4e84927924e1a826f0c0a70a75150e39b82d90a861aa2669d02d13aa1dfc6694ddf88e62552652c7c91c4d1bce33f84e30de632946344d958f862c020c7c423031d2eee0fe821917750b761fb82dd07f92ebe65188c1157e214c37982130cfe3f3c634851d0d490dfe5d7837e97f30d9c5fc4d8f8fba3eb26c5c5711ef936263df872d0fc935d623184070ba935563ee87969a0b0de43bf904e8bab1ef43cd894f12b2254459b8abb15ba342440285d5095933f62ce8cd18aea41fa214c8bb12be10a41bc49d986d627624a2c7b11289229e0bc90e28d7f1f9c3f485450d7e23f223bc20b06a6094c4538c64830311dc1ec8181100d2fce2188bf2998f2bfc4ba4cbf86aa086420483789967222c58a4c79856e24dc17d4c7388723c441588ff898e306a420d84b487bf25b47de8dae857f0f7c18e82be88eb11d41eb830d1009318e3ea87f8988f1f743c24c098b3609f41c549af935e3842603c6f10f361ee44a88add12b22aec3de841f160e3bdc7288aa2980b1cd46384bff8f5a2d4a5fbc45d1c592ee62a8859c9757166c84e90b30f2d2e4e7bf800c971b387c5514b4786622712572c45f16992a465b38b9712a22db2535c7d71d7126563e1894f12b225446b28abb15ba0f5c0ba84ad132a1f9a4f0c7c30f722a8c4a789591aca2aec1eb8175095a265618082c90671247e0f481ed075501c60e78af900e11d7e3cf850d0dd21b0a2eec363076a0eaa0eac2130509043e50489db1c5e1ebc2b8810f07fe318c603841d083e1f6c2ee410f93be38bc0ea84a7021e20d20d5cfe90ebd043e2b881070c8a2bbc080891f0356043c4f941ab820e15c43228aef0202247c2e887af1cda119423389e114d606940d587a1132a28fc4d48a990a22417c4a88a7b0f7129ae3d084b511ca239c54c89530f721b844f98a3f14ba251c53389f183fa2e6a4f0c46708ca15c43d08335132a28fc54c851112a21ee47d88a7a923f17442b88b471bc215c432287af1cda1e844f088e712a61ee451f8fe3123d) (ReplayFast.packedGroup 6 0x42455e407d8e5628bc16082e10e3a01f41fd83f30f2a0d94240888b031229cc18e893b14bd0c764f9879506a22bc4146898d1d0e011c8608eb302460f1c4d48a6721222fa4212902c851b166427c8bb083130b8438e82c100fa0fec1b289f3145e0fcc44584810f2a1e247d4853918362e8c10c873f0e321c6c004872b170e21f44c68af9008e3acc09183c704d61c1c36b407d945e0b0417085390a6e001c18e87430a6a20ac09f8089010a062403e8c4703260a3243ec5cf0523297c6fe861918c50a36482887d0fe213641a5828d052200ca43ec3e9120a1fc426b482b8c4e20aa29ac539063a2e8c60d80070e56137c27c8a3f0a6a22fc2e58dfc8a6b14e44d48c4706a20d944f982190842244451f86ef0d510c7638e8fa914121cac539853513e60d4c18e84df0a0600c401784f914ce1d3c17a8937068626a44e28be9084a401c1bc8ac10d510c76395871d1f5228245398a750f7a001c18e882b0be6186c52f87e512be2b4c66c853513e62c54659845b0b9e23e44c680dd102d20ae4828fe119650c7629c8cd9188d0b861608a2f063a0b823a5c5550a7514d6003836507162ca411c874e863b2ae46318dfd063a130444584c50b9e42c44c6431d8faa2ae475283f4858320ac38f8ab90faa0024003887d0a6a1d2c1608089063a41f409f8ea507ed21f638f8de090571c7c170c2e10a761d342b990c085c3155482a41d1945e28743ed848503a218d417088291056297c43e893107ee1e541b88373001a24ee759908a9263297c38f893b1262003444b853b128315542a88d8492771c7c1598ab30ea615442de8ebf14b124c61f7871f090a24c4264c573099124c64ad853b0e9a356459c487d905212143ed893b0f121e541b88373001a21f441287192182256c3a6487d92760dcc1b8800d0f2a12141f9819510fa1664281803100561d3c4958b5685c318d451784850fb62a4c170893b07e61e243ca881f0bd6243a170ca2f090a1f6c1708821103e23743d642e1945e121431a82e1152617ac264c53b063f15545dc42e1890a1f6c49883f7103a0dc418f8d1509920b8452f84d915f2406a31ac635145d1e962aa90528c6b29345ec8b7310dd132617082b11a990f9e30287ec83a32874517848507ce282439583ff085610c421789f314e626a40e88a4d0c0a3eac73b41d1945e28742188a73085627cc008842f135210b43a789df07fe12141f38a090e5607445b98a5f0c021fb42fa89690f722c442e586e1199627c451f41d1945e287424284c9086210b43ed8a590b8218d42de898d103a297c38c81d115661d4c2a6867a89931ebc52c85bb149a1324366c5bf147d13265178a1d090a10c43d78a590b8226342de8a5f03a218d43c38789085a1d3c73f8a7f156613247e545f592b225445888add19962af448e8217018a17d231ac82b0c6913265178a1d086210b43a7848507ce1f6c38c84c9104a20843d7882b149518d62de8a5e899328741f28a2f085e1f6c0ca887d017e02e42648a83145e1ebc52c86510b8226340e8811c899328bc50e842b13e628241a9842d13be0ffc24284c9098e407c4358a590b8226341e389c504162bdc37582531182214c31a811a87cf28bc1b589410d9a14e41f38fca8d9b10c421687b10fb61d4c29a83e712da3a4c7d08daf09920ef440f87a5131a173c0cc800b14be2dcc08143e7885e1ec41b587db07ce1b3443e8e9f103e13241e946cd8f620dac3ed80bf017236bc1e984c9103a3a5c6e986cd0f2d250651789411bd20b843ed8b611a9a251452f4d4d95e235324a2ca2f128a406a6f4c945131a1f6c124894106d62c547498daf1ebe2dcc83c494586d60ef44a28b1512823a4c18d8fac9ab7103c6ad464381f235ca1f8cbb70dc21ad46bd42f991ba0c8c3b58dd304da14dc29c800903d204fc0428de905f10fae53a82e38c86297a0afc4390a961554039813302be24ac80b82ff07d60ac41f883ef05c6022a2adc4ff0ab516de4fc85b71331372621b8c6294db1e6c3dc46bb8d76372246bc6bb11ad1a5635d869491bb1aec46e49d993b229b25ffcbff14d91a263448a6c87bf1aec1ef4a6b94d629b26e9c6bb1ba524fe49f8a6c8c7b18f4536462f8c5e29b2393c72714d916462c88a6c84e31aec1384ca1994229b243cc87914d908861108a6c947b1aec51e4c15982a29b2121c6bb04852d4e5a98a6c9e1b3c345364f5b9eb629b22f1c5e314d920464088a6c965f2cbc5364c5b98b629b2818d0b914d940868618a6c8da31b44536486b90d629b25fecbfd14d92bee57d8a6c9e0b3c145364e399c7229b26c0cd8114d930ae6158a6c9de33bc45364d679ace29b263acc7514d9403635d900ca01f1aec80745b98b7229b2660ccc114d93aa67548a6c9e6b3cd45364e7b9cf629b25f7cbef14d93a067408a6c988b31145364deb9bd629b2711ce2314d938d671a8a6c9b3336645364da39b4629b26e5cdcb14d92d8e5b18a6c9a3334645364b25964a29b267fccff14d930fe61f8a6c989f313c5364c25984a29b25edcbdb14d909a61348a6c84c3098453646c98d9229b212ec25d14d9099e1338a6c8a23144453647618ec229b23b1c76314d91a463488a6c84c7098c53646c78d8e29b2369c6d314d91eb63d68a6c8f671ecc53646fd8dfa29b23dac7b514d91be637c8a6c84db1aec136476b8d76)) (q (ReplayFast.packedGroup 6 0x8c434441539d5e37746c6415182a605441bd4c1388422bca607c74320612f0e10986e719a5255e7b988fc927b254456e895916222f0a166c42d05991cee20c86eb0f3a1dec3bf803912c6255c360893d0a8a1c2c39d451d8f3a2e14634851d1b8d2f661da8363087e0e1a5e1c2131dbd2ebe2039036926f0f0c6f6470d885a24dc17a42db85b624da06bc3550832004406b412f88320b840a4812e81af1ee438680d7176d2926375825314912dce57c825f192a2e92188c7a706b6104c3e1831116e526be163843f135d2dce1aa879b08261f0c5518bb714da1ccc39680d1018a25644a88b1115ba3cbc77b8ff496af3594569835b072a0f5c12582a1064d0c4621486e306212ce61aa840d0f86004466f8ad50746257c5698d65166e36ca170c35300221ee46338bb7129e25645698abb05c20e5a45cc419128e082400f8f431cda315c3f686031171226e07883d2825f1f0c44d809b025e25a446487e91532162c5744aa58022171437787b912b2325c5524af182161ee2560c9591d222a965888c3095070adc3a082fc94a7032c008841f0dc61ee45db89590ef62c447df8aa294971b8c47e4a3386c60edc1c449f18f6a3e8201fc03d050600fc423496d86c60ed41c4494d8f7a2a8a4a2c36704460f041c449418eae1b7a49dc6ff190d24c61ad8d94924f0734694491386ca0452432c1cd188906ce43281b2921f13dc82c48fb9e36398a46bc4230e6a08643718cd291a7153c2a58530913f13dc5e390590a2d21f64898c4a90d3108c39a901290bf0f1c680485d83fa3e92417ce570f2d20ae49b892b05be04cc63943e7884a0f9a411c40d15491f8e41087d70d751f3611c838a8f4b144472547818f62235a3a6c3b906c6227a39ec7cd02560f6238fc7a10f92379447188e70622254c3718f0e8e033c0435446f387761f542188f1508fe092426b83411e9d121e1318f050aea31d21d8c2a51ab5096e1e3825b191e0ec4243832b181e2be404e80a510451bb634887b506da1e5a36eca710a2a39d233bc35508160de22e3c43d163d163e5888b971a09163623081a1095d0b4e18582d28b0f222c1fb4535878e116c56d80dd091a304457c8e728a4310c479244e3884228ca264c5211f8e16ca261c3c7098634bc1c2c0f507510d1626983f7026634ba18fc3bf19410c7620a8abb096a082c76542e19ffa0d120fcc2671c6a34ec1d540cf884a32b2064c4d7062a062c62c4093881a07e450e404586ea1a5c5f489c5201a01142e380ce808b2714806867f06ea1a5c5f4804517662ebc45d88c115a6214c55f84ed062501164e2900d06ea1a5c5f480c90126011475788bb05c22302049c2530cfe0d4c00886ed09c61bcc3528041124a24b45698ad7112635745e18c6d03060c146c38db0808b035c4e28253201a19fc1a983750d2e2fa4008831d10a62afc4348c6d1ad20c4c6ec86a50b0e3634168809311921c2c2a08781008a1f8c42e88d30e790c7606b89c5201a19fc1ba869717d2233418988a3172e1634352431384a60d4c00883991aba060c6368d69060a024c42f42e1938a2b4c6ae8ad71b1a0c4c129835300220e640c1900d0cfe0dd434b8be910a62afc6368d691bb21a942c380930e1615045808ebd0355033e129867f06a600440678dc517663f3c6a280e301c222ec460850f15ae214c47d8f231ad200fc42642cd9e7a36ac0dd892a83eb3d3400641898692208a05fc281059a0a0a03ec1d1143a04ec517807d017e062209cc67714bd02fe09c80bf0992256c2cb853b0ea60acc36e413994e602fc6018a750e5600342ba81f5128214ec3a987df04920fec1fb8a0905620b9c22d8483097e33cc4f98139084a291c4d441399852257c56988f901ba04e20f7c00b05661da43c24189945e01f453980bf180629d4395818913e607bc00681f9063e14ec3a687530fbe1a3411482b311fe3ea40fd845b1412092c5d688c915ba30a20fcc425084626a43b489de83df300c05f800b0aea07d40f787a507ee1f7c4a6853a83df15d44ad84830a761d4c4958b0b0c16297c41785cf1b5626320c4c38516762ca460982c70e9d04ee50e8a2f03a201f405f8c030522062409d8241203504ee09d87911572318c14887d518061cac0f7800d03ea16f452c8cb5203507d644b890e83df1a5c0f781f503f21a441fa8b871116130c2608be9052e0a5402a87008277299c6ff8c1b0d1a04ec006418983a229d450e8a2f00fa02fc55c8189183615cc53382910cae294c533829120ba422a160cc4f1761062655c879b05221f54601872b0eea15c43cb86970f66339c53d867f09be249a05fcc030e5614e438e871b017e306c5d1829110fa26340c489f304830f0c65e418984322e1c3ba81098ae21ecc3cb40bf94e6300c53a80bf131a3d2c3de8c03162a116c2c78cb30e3e1c747d48a090f4e14e439589f306a6042400687850ed2277c2118c2912be25a45698b1111f22bdc06e8dbd138904264f9872b001604d405c89a91b7a10944e28aa31af61b84839874104822e6a05fca7318062c5422d858f0e3e1c747d48a090a721cac0848135017e26a40c489f3019610946218abc83131c6c38e872b07161e5c0fe81890e82299c5c387b313b506263a786af0b3104265398c030e5600343c2876913be1d3c0848fed13e504262118c2912be25a45698b1111f2) (q (ReplayFast.packedGroup 6 0x297a65bc129196d18ce2a786329497118474d471188ba0d6c3e188e311ca239c6b28add12a60f5c69487e91e1e1c442a28a4a9a53104c77b45059cae388c28286b69a0b207c40d849b0ed5329e288870693c3101c4f04c6f8f6614446924c2d883e329a5ffc41f159f2b3c3dc4baf8f3634225d2c1bf03a6022a5c6c4651699195e413865697171e845c68f0e96fb1cd45c34b75885e2d5e0e584d893c30d6c3d087b908ba253c4ac814915a62aec63b8baf095e025c4f04aa1954233ea41fc7af0c8a207a059c01f04022df43888c2d07ae05fc059883e96371f6c4784a13928e23045538abf12ca31bc35349d7884a18041d140b58022273c34d8359160202d41bd41178f6a045a4cdc5450e1623f24ccc5c11489195e32b87f8813f1f7c09b809e91a3183430e853a8b6303e471f85110b6209a45ff48bd89ee186c2ce464396be190a364c3c30239193e1e18a39024642ec66d45598bd6194a279c5c9149a13cc2e085d1020e09cc7858a7514da1b8451f805980b2144452c45018ae6182c53f44f394ea35ec53644cf86c61ed43cb440986b611cc77644038c6e0b163d985711a51039e3e78ff88163239c4a988e5172e386c352405b816228bc073805b0476193c64987d5149a0b0e20180e481cf324c3278d6881631f4c3e8853b163602c432780e7149907ee2b0867a816302c416181fa84db07a413642c38fa21f4c29d89f308920ffc02d81fd0c9e1f541618a9912a226fc7858c7285870de41c083550d9107ee4e2884116361e2c0fd82a189e63e7a0fdc64f137d045e1318b2e81cf170c6fe8d048163357c221805b045608fc0fa8d3080b72dd44f98d850c9e1f3c3e887d50f16016c1ff88410e8a156435b86b309e6153c3fe80b1143a10244ef40b18f061e2c17f82fd068624ac26884cd19620b143828e1d0dbe144c07b811c80b71f4c3e8853b0f161d1435986e10d6e13cc32787d500b62edc1aa88bd1425016e3c587450d6e153c2ac8d850c9e1f4c3ea87830f1e016c1aa89730d9211247c8816f02e23224825405b8f161d1435986e10d6e14042a784f30ab236143278c930f361f3c3e987d501621a2428a80e708923e440b781711e2206dc6fe8c89099e071c26881c30f72194c5d285b100b6253c504829515a6092c08b40e79352035452640b19b0e1e2c3a286b70a0213cc3598d850c9e324c3e787d10faa02c422480e71ea626a2073c6c90dc21e6c3dd878d0f1e1e2c0fd80710f72253c07382a10e0a31120fdc6c90dc21e6c3dd878d0f1e1e2c0fd82a101ce253c3dc42a1933203544ff41fb8f1e1e2c1de8d7301e200340918c4d00ba07ec04382c281cf35945698c1d08e6369406e83d907ae092c09282a103f62e2a058cd870f161d1435986e10d6e14042a7854909e615646c2864f19261e6c3e787d30fa21f543dd87830f1a1e3c3fe8dfd0e0a1ee44a7895915a6359459b8b1106f2007c6d380e711a238740b88107188a1b247a3818116e6307423982a51b9e02c2468cb370f3613145308af9188a070c7a386c908e632543ab8b568d93284c06a899a822f36941cc88d112fd039e043876d01ce01c47888f53134236dc4ba40e7810a194c04683791c3a02b40b886c9077a045c7a385b30a261b7c1258bad1b4a0e6423c89b5133628540738e328d93134c22d84a510b61b244de8a15190a275a364cc7b0d92327a6d3c4d1099a3874699805d024536560448da69b0f1e2c3a286b30d6e14042a784f30ab2361432787cf0fa21f543c184470ffa0bfc17e834312560d1c26884cd19620b14382805d1c3a1b7c28980f702313616517864f16ea324c6b4c7d5149a05ee0bd80e496eb193c649878b10821d1435b854f16ea0ffc2218a2f01ca29326afc64f1499313638282668c9f1f4455c8c4c87231dfc1c886c28bd3158c29545e78bce17a22f6c5ed0bde1e5a1d7c3491a5e0d0432787e3075d357602b8b5f0242136c07b8d2e9ab7158c0e986789ab308d40eb4bff8c8e022c85685630a5d20463d7851110221be472b8da30b5e2ffc35986b50aee154429d487d8ae229ac72b887c9a9b2d7c08e4d3b8df2395c6004d298a2216ba054c675015219c2682c61d0ff934063228d6c997b191440d4cb3986e329630c87f8992f2d7c33d4b738f4e3ed24f0c40713c125563d3895490a3082c4284b0d8f862c3256fc7bd15bd11d63e4847483031f240c049af878e2dca2c6c4050b19249e1da89ae839b0f1c4934189839a062264ac7a719492d3e3d38b4e991f0ef47dc4a5f8776357a52ec41514b901c604380708caf186483746318cae18c2316c6570c5918ae32b862a906b195c41a45698cae15a22b2c6570ac9194e32b86528ca3195c32846798cf2297a339c67314bd19d633a8a5e8ce319c452f467b8cf6297a0e7c1cf14bd074e0e98a5e837306e452f41bd837a297a0dfc1bf14bd19063208a5e8c1f183c52f460d8c1a297a337c66f14bd182e3058a5e8cd719ac52f466d8cda297a2b0c56114bd158e2b18a5e8ccf199c52f46638cc6297a323c64714bd19a63348a5e8c93192452f46458c8a297a332c66514bd185e30b8a5e8c3f187c52f461d8c3a297a2afc55f14bd186e30d8a5e838b071452f41c98392297a310c62114bd186630c8a5e8397072c52f4c758e7e3002639c7451bd50bbe177822098d31ecc28886da98b3) (ReplayFast.packedGroup 6 0x29d42d3800d045e01cc516833d020a202c08d45a78fb610e474a8b81092e12640e08a46809f386c027841914e6339466890b4809f10e41a9837903fa013c2bcc00d1ece027c0da452d882e2b8a27dc6e114f635f4848822102161e442bb85710af200344548a4d1de2172429d800505bb1d8453a42218dc229ec6be9091021614443d98bdb0b5e0664110819118d222a4191808b00aa14b429784f90ac600342e780f31319064634781910259088652685c30b9219140028a7482171a4412e8c688173277c3d08a9912a20b7452c87b90dc202e42e185cb0b9e293451f898d0ae23ec453d8d7d0f6614445ed87a500ae30e407b800d0962088205cca9912a21e843dc82dd14b222ec59b8ad313be02e42348e8f15c2037412585a709f6201440487bd0c6e29cc6d4810a89f7092c37087570d7a1ecc6e7410b8dc2296433789c504622fd47d38db881732a644a887a10f720b7452c88bb15a6277c53a87af0c8a02e427d810b14e638145f544fb8dc229ec84885111b5a0c0a085caa712ca239c54c89510f421ee445d8ad30216287420c82dd0cde27143708a5913be1a5c39086e9147e417452685c906c226346a084fb001a1da44d48bc90c0a0f9c06a870f11fa150442b44fb8462252c27d89a90e560f9a390ce57060628fc2e288b314990c0e1818c688cdf29643758d7b0dea41cc72083039ace09e612580dd19d102e616e8a5914ea191454c89510f421ee4553896511ce22ec56989df0be609e4702866f14e6106408587ed0fd2287439587bb0e1e1f0405c89c50dd61bc4839903111fa31bc3e240b994b21ebc37083530f420c0c06e839708b6209405c8a7b21221d840c8cc6f0a222e6429d40b998b208c437488dd147e13ec60183f507fa10e405c819118c10c0e5778571149a17242e28e03131909e62f982dd14b229d432287af153225443d087b9154e259447388bb15a6277c3908a730832042c3f48a1d0f7620fc22d8b8111f22eb425684af011a09e4181817706711c8653a86e119261874306881b0a761d843908f0b14f62fd44e245a78dc229ec612909085bb2a644a885bd13be1e843dc85bb0b8216fc526898d147e169c1a782ef05ba29ca1a7c6e1069d0b761c784a706ea277c2cf8a9912a216f43d087b90b7629342e0898d0b7e28fc2d38a75154e259447388bb15a6042c50e8e3f08320b743ed8e350dc20d4c1398d091692116c5ee8b6305160a6271fce351b42046c0e78b811c7e34245b14e3f8792047a71ac6e100ae0d3e6be850109ee3f0c44286b085bb386c3ed86e1094e0ca425684b508b6067c16e8da10236014c02b834f138a35f418a83190dd63f0c3d686d69c67013408d4e1b8f2a3acc6014bdd845e300c5ee4b63839e06f404584b10ece0ac45b14d09913e29ea5a4caa711ce22ec56988f9175a03a425684af06062d22177c6e100ae1f8470286191bd230dc5f587f90fea41dc0068a7b05dd169e2de88bb166e2b4c4ef87a108d23a3c2d38d09169e29cc50e86191bfe3e5a67cc46906a633e44e285bb0b7e293451f8e1310bb10541a98a5d06f221745334e1386a633e44e284150b82263445d8aa715a6239c47c84af01ba067c2df8e038236015c51f4dff90fe2e8a196c41506f60de425684af21e20344102832d158a43226f5cc1b14ba2e8a6f4c6191615374e23485d49abf070c4d4482b9352277c4158a1c9ab310ac52b4bb3878640a249dc34115f108de11b893a96971f5479b8e02955f395c35949f19436271242acd5900190a9e15382a31699113e539844f13e51a0e4a78b3715a61ef43cd846915c220142ea86bd05c114ce19b8e6689db0eec6fe8a5f1abe06fc69784d4830b06145a5435d8e6a374a185cb971e2d0aae1dd826313e109361b4908c819b08440668bb283cb2b746c48b9709da1ccc2998901155a22b410181e5049a0aac185839484072b14341820306ba093442a44ed9b12384c3f287770d4213b45574de5884a3ce26eecaf902452d166498b449ba708646694dcf9cae1b5a674c01119d1138621280110f722a8c4a8877b0eee1efc3e08b9715ba2edc35087ed07ce031429f84e09b8b25644a88b1115ba3b7a45cc7330e5a1094008869d0f72254456e8ef712ae0d640628bb6843f087c45c4c5b88fe092481588da890f1bfc5df429b8f6a098c78281171436121c62d8f870aea0c642588b950535326e64d8f931be61862691c7b70656348c7cc4cc588ba0d6c6624dbd8b9e3812654cca90f7136062218a56988f0af46234d2d8be629fa5d4c4371ee22ea2038cd2d01f201c45cf4d5986ce0e22011c02300420e02680c3c51ab117e669b85f89993086420a8f16914f18643fa484784a61bac785879912b2119c2328abb1126211c6648e25066e2c1c25a88a70505332674e8eeb108e0cbc23284ac982b36040788c149783117409749d388ba0b822f0c05b06c61ec4346879704561e043fa8bc11c421784382852317e218b4680857c90cf0f0c5c78b3b13a507fe20e87a906621bac1298f0b179a253c4ac895115a62b5c55d889315ba332436582831c1207fc7838467012206ac433902f15f936de44583f49b6707140914db1849619f436f4dab8f362b7a6d3c95912a2224c5cb8e8b0509361e33a854b0cf136162e586449ae718743fa44e5843613943524d698976048a6afc32b03a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b842e4898d036222ec4608aa715a622d4473896506c21bec7348f0711da241c457828b143a1f6c17c8a090cde13ec36589c50d2e015c37b829901ba03dc47c8ce908b6119c1258255104a2e445a684b5011a023c045803b0632358214cc057038a046a145c1b1154e259447388bb15a617244c685c3038a05ec1f68a7514e6004420c80d704b216ec52c86450f5e171451f87b90dc22bc466f8823141217cc3958d1d01f235b42648672836317244c685c3038a05ec539841901ae171451f8d370bf239a44af89691aca2aec0d88a1d06aa31fc3e189c502ea34ac19683bf112906c60bd8a730832035c2fc8e6912d22aec4af8ad30b9226342e181c5028e0fb453a801104b216ec52c86450f5e171451f87b90dc20b1c25387db05f228241a989471a6a1b2c0fe89c50516015c14c83291d9a12d422d846703622094046831906990be607c84951ace326478589c484b325644a88b1104872b742fc8e6881af035c0bd83ed14ea16ec2e1864514b1035e06b803314121724254898c81af035c50e80331412277c0bd83ed14ea17244c684a710de0f4c1df8daf1aa21f6c1b584950f6235046b686d107be090c21c82f881af05ec1f68a75006628243d885c9131a170c2dd8a590c8a03e42d9878d0b9226340198a090b76296407c817b07da29d43d88a730b8619142d987951ada035c1aa87c3118e26a40e28531001a046c40b804d093a145436840d786aa05ec53987c3118e26a41f68a750f6217244c68259138a035c37590730ab71e94437453182f629cc3e180110b860d541f68a75006628243d884190b9226342dd85c514b228fc32280f91ace16cc2b581db1e1627141df8bbc83b7253c4a88b0115ba1a120bdc39b03b605ec2e18e0482f717242bf84a706ea1ffc002817b01ca37cc34b8417082a26a43108b4a873717242bf8c9300b600120edc39b0b86076a229c4951fc90e6e2e4857f000a039434b83ff082a38043fb41db94ea076c322886e83b70e6c53a84a710de02a63d7883f103602a40ed867487370e6c53a85c9131a129c1ba86210b76171452c8a3f0c8a20fc05c807914122e0401982c708a50e6e53a83778ff223442dd8a590f5e191440d87190fed0cf62b1808a85df299c05388a70b3a04b42cb872b09be2fc43c385750d5230bc29d90910ec213e470f42e199d637c450e843b13bd078640d881f03b712745c0832512c102e63228079093a20fa03cc1cf0ac619e2027c5630cf500ce4ef80b9009e1a5c0198a4d1e7e26a403c8a1d080233ac61882ef1a6e07f437081db14e6016c5468dd715ea14ea0edc01f05de117420083530f4204bc3e186eb106e07842c58583129101e605c8033149a3cfc4d485c9131a013c4ef8769102a0fb453a85a7001a252c44840338172277c1a981db00660dec675807883b702e44ef835306f230c403cc417083228744d4839b14e500ce02781fd0066287422e82ef0dc201e44e281db0dd22e6c51f41db809e277c62c8bc11b5101e63cc8c4f20e500ce1bb81fd009e277c25380790ed210e40ed8033180615e2019c4390a0601cc0198b83150614ec3a4855b1972322c0528e0c83b7277c05c839b14e6013c3d081510dc21ee4170868308b6012453a415188721da457a9081160a14ec1b98f67013d01e600f837703fa013c34b80b913be0d4c25389a9018a0cf44e2883700f2076c53a8c9b08d22b845398cf511921ef40a88e58867b1e8478c8847189e41cc3dc82e112b2119423390c9106501e64d481fd009e277c19e8a731b523e4c21d8bd300f22ae219ec04f0d2e09cc41b81db03fa3e9451f89df0f420cf410f895f12ca2b4c4a98ce90f72037437086e90b7e2bd43d68e3914b2264c625433d83fa3e9451f89df0e56316437485150f72253c56b81e103b61d7c52c87af1b0a2c3a10fc7ed123a17cc56281d91fa5013e05c89df06a60dd43d08a67009e1ee44a88add05de287419e8a7308321a0c1bc82e114ea07f4104821d17d2116c10f8a4d009226a4270c8b909c101263ed8769087242fc006807300922e0c29d82b705ea0fcc09984b0843f0d4c20c8379043a08247578abd1e8617241b08d37043d0cf602782ef143a299c05c89df0faa14c44d48769073629342e4898d000a29d42d3800d100201cc19e8a8d0a750e6e3ea843b1f16189c1cd8dea8a6302e402782ef143a14c44ef87a10f72256455d8353082e3cfc1bc82e1149a07f42348e050cbe0ca458b8ab911661dd2298c7d513be14c44d48f3f17ce2932298c9df0876299c3b488bf149a17244c6800514ea169c006880100e62e8c3fe86290a760cf66078c83045e0112177c40113a5013e53d8d7d212213ec52c804f143a0bbc2e0898c85df02e461881fd19d62f04539845d0802296437089df06a61e8402b833d0532092c1ca88c9119621b44b885bd13be07742dd82ef14990cf619484b1067a046c06e8c6b11f10cf62de81bc809f13ec52c90911afa29ec3708a670172277c1a9838f198217044c68057009e26a420b8f3f157a0de452680c503fa1a744e78e1b067a00342ba80ef09620a641258261011602342988ce9175a03a4793453191922b742de85630a5e1b4c367863d123a29ca19ec6e1000e41dc27c88d3006614c4484806d0ad2182c336853b02360adc6d08105032e0ff2027c98d00ae0e3c21c804f000a) (ReplayFast.packedGroup 6 0x271408b812f14ce35ec5f48cd2825f00ec52680091352186c001898d1cae04bc50e8f7f1eee300c08489da825f395c253800306ea00541e789c50076293400489a90c3626345e0815114121eb40aa81651725045e253800306ea00541e789c50076293400489a90c362634395812f143a2f0450487b50262395c0a8815502ca003485e811713bd05961b685e310fa3afa0aac57506de2eaa0a8ca751aea13ca098c009000626340088a671af62b043dc412f894e000c1ba8015079e00ec52680091352186c08b89df006625e450481b903921ed41b5808b04d23e5208bc03b149a00244d4861b0006263468e85d100b340fc51f40158076293400489a90c36000c4c68419002201644ac895116222b74061801514ce2b047588f431e3a28744ef80331982282400d872b0e6624042e98113887225e40da81b9034d006e6888a75163607244bc4015935210643f08a4d1436395c5b280150e5634443f687e7104629d43bd87bb0f821efc50e83790c12300c0fe853d0212313c0a887530a26368a00aca1b083230fc3448bfd001a07f42ba8f2f128e28745048d8f1e090026001898d083200ec52680110196069400489c5003601644ac895115762c4442c8add185a12d429680c307020dec22d8a0903be0d443bd87270fce03747df82cf0226005441b40598f7217042e88a59147e15c43d9851104422b0c7548287189d006e00489c50006263420c803b149a294c533801b154e25942e885c1147e296428084f720ba17cc30b87ed0a761cac61d401b800626345298a67001227140658419007629341c081fd00361ba451f8501090e1e44345853b0c2e29fa00dc41901960dec3bf877b0702077c54e80c30a5a294c0d280110f722f34551894f12b225441678ad7157621644478add200220dc7918c2d1dee266c00a801b0d82044c0aa8257030622645bf81308013000c4c681a5019610640088273173a059434b80091e161bac4a7895912a22edc5e68ad716220e04108827515ba1cea004c27302ca000c4c6803b149a00440048a9912a21ee437090730b820162004c0cb04e6059420c803b149a0e040fe82c08007106401d8a4d0022041c001817b0012271483987b912b225445888add022e282409789df040a26a40508a750f620a7472b81b109fa140c5918a970f2e15d42c9800d1ef208a413382b48363106478c891d0e5606c435b429d947e00ec5268515042f39d414542058c363dfc585859d025a21fc0068c4b164608a415a8c4d15e904be4e28b47003a0c7208bcd350065002614e817b000628fc01d8a4d094e185c30d860b0a76002450483bf022e1b74145411785361c8c08b40098d161c244d4803b149a1f84253837500660b1c22c812f143a1f7400482050dc21ba46248c03001a04242ba8a5914d633e453a420586a6106400887b918ce2edc4a885f5042e08140628add0e723bdc556412f93c21174374812e801300240058c03188d0a7601d8a4d000628fc459828b8b7e29620dec1cf037a022a0bdc003147e106401d8a4d0022299c848835d0f72277c4a88add051626a4552861b038a1b62001c03b149a1064001861b038a167481f84df14ce023c69583bf141200cc68e82191425023e5338011138a35f45f28d52800700ec5268419002226a40018a09011e05ec14e89c5003a05944ac84f70f723c2c3708bfd0e561fb42f9903e853b00ec52683bf0532299c68e8f6b11ae208c53a8263143a12544ec429980ae29c45e38517182905ee0478003141226a401d8a4d13be05ec06b828b14ce08c47d2428b80221ee44ac8b111dbe087410484e082f7023c4d4803b149a10644e2816509ee05ec785895916223c6448e872b03622e2435b41b1807629340fe90651bc905ee0a78c4e82cb27140088a671afa24f43dc414f9f6208a411e8b30811f000c50489a900762934008896512a61ee404789df069e035e3708d0900ae0efc5f78f4102c9023e008896512a61ee4370896910e22c4455d84190076293400e8d0900ae0efc1318c1517de0a745338d1d03fa0ca46f882d9029e12d200ec87116222aec4e28b471d8a43ec1058f331e32053c16990c88007106401d8a4d0066000c4b48b1110ba34d44e240038066106401d8a4d003a000c3228a7517aa25ac50c8a668007129c3f0837500660b1c22c89a90a32106401d8a4d14b2035c67c8bc114ea28743d68e1b0fb605ec20c8f071dee0d4c001401d8066106478389a91dee129c3f08375058e11641a98519007629340478a5919f229d406b8bc10f5a287470d87db02f6000e5338d1d1452304c10c891d0c0e23045538a1311e6241c45a88e709de22bc3658003003a0ab416b417b8df214046278e5718021e5c39585750fda1e142f99077151d035e0198a5919f200ec52688d703fe145c5338bc71389023e01d8a4d083215c404787af0f6629d446b896b1a5a299a047c03b149a15c425387e106ea0b1c22c8b0f1a8216cc28880f711ae299c53f8501218217cc30b8c610a76003466f8ff1143900ee00885c9131a05ec53983ed083229d406b85c304b21ee437085bb0b8a296451f87af0c8a350401d89a90c0a03548008ad51192287417c8a091e7e19bc27d8aa710ae27144b284df07ce1cac5ca86b8807705ec1f68a750b8629cc008841901ae09642dd8a590c8a1ebc2e28a3f0f72)) (q (ReplayFast.packedGroup 6 0x45c69781bb1e61045e1b78f2082270efc14a89af00a239c2050c5cb0b7a28fc6478a58807716747b28085014a048c08d8b0b11660ef4082401d88620a42001c13114b21b340988a59000629cc004803b149a045c4c68de90142282400e80330c3241dc006836d029e299c65f8a9912a2044a0a7c619207d04c6004803b149a000c539812f8c3222ca08bc03b149a000c539800901af1864047c5c1011d028600e845d006600ec526800314e6002430c88b3014e296467c8e1314ea38146f58bec803b00cc01d8a4d000629cc0048619143a1f5405088a71c0a007467c808e803b00240018a730076293430c801d011f22cc52c401d943a28241b5800314e600243ea803b149a028445388270c321fec04789a90066105425380d70196165c2ce898d0f0e15d426f811312b22544588801d172e0efc08b8f7f0942003208bc3bf00660044533821919922e148488d03063e2e846954113807629340018a730012186400887b90b7e28fc81f8d7d14f6015c1df8d031e5a0c7a06bca1d14120dac01d8a4d000629cc00486190faa02843fd808f135200cc00885bf0b8228fc4c680d712b21ee43708fc5006610545338d7d14f637c4681831f154e0ca422d88e70959035e20a8b11003a0b8414c8a668143000c539803b149a02840538c1a81431cac0018a730faa00cc20a82c700762934004861900221a5c10c8b8701421ee46be909101ae28241b587b504c6044c3a884f10b39044e3478719021230aa06bc697002200ec526800314e6002430c8033082a1cac10c80a10f721f5452e84fb1182296455f8cf914ea3814177408f800629cc3ea8033082a00ec52680090c32004421e88bf163e3814395808f18362d5410c80a10f72035c50484fb19f2296206bc03b149a00240018a730faa10f458f872b011e306c5aa81470cae0dac613803304322e1c3da8415007629340018a730012186400880a10f721b846be82630b2e1e4436b40a192b2163c4a8408f800629cc01d8a4d0ae63392019c03b149a000c53980090c32277c0198a09011e0ffc20b8401135228743ea8f9711e22e8c0e4806f1fdd023e06b898d011e2ec400887b913be00ec526800314e6002430c8c370142045c50e408f81ae2634047803b149a170408940d7811e00cc50489df007629340978d7d01ae4242097c009007629344ef800314e6186400887b9014228743ea811788763e5c53e87431bc102864ac8b11129e2cdc6b2803b149a000c53980090c3200441aa8c3119d6029c6ce8ba3114e3ef4702408f93be00ec526800314e6002430c80110d2e016c6d490751f26229c4d48a1d1c0a0d546f48f7f001a076434682290d661b843dc8bb712b203440628b11014220dc6184009800629cc01d8a4d011e002402d812f12b22aec2e7898d0262045c4ef80331b5228247c589a90352197c705845b060a05944e288331496287421d8f931a8e2ae208bc08f025e256455d85cf131a2c444498117029e002409881658dfe422a098c00314e600ec526813102ab26a40a8c90d0ee9053e4e28b471dd643ec4e190d904163ccc142827f03460d5c1ac8013061e2b1a098d08b022e04bc4ac8009011e00ec5268b9b03fa053c63389df14120a6400e41178b7a1b840018a73001200ec08b8a4c825f002401d8a4d000629cc00887b90b7a1b8408bc5cb14b228fc82e8ab901873f0c63a400980762934008811714ce023c0018a7300762934253895912a22c445cb8009058e086465f8af314ba28741a8877f06ae0d6450487d5018626a421e88bf0b8e37cc395849518321a9c58a86ef00461d4429e88ee8187299c4ac8b1100122974504808f15e60d641ab877f197e28746f8821912a22e5c55d803b0cbe382c00e80d101960ca422d884b131a23d46818c9919921a8c52c85bf1e5500264ac8abb007629340018a7313be00cc50480091c16116c0618a1d0faa10ec6a38ab901ff37fc3fd40c392b22aec53380091c16197c182832900662824588803b149a2a7407f858d11be30c44c68a75067227140fe83bf0aba023460b879506de00347798eb300931b3452c4009806628244ef800314e600ec52684a71352114402480ff14ea1f3c00440498c4e277c2288a1d00922e9a047c00314e600ec52684a707fe105c20a8401135200cc50e8a09117e01263ea85c706d62e8c2298df280132c7c0538ba2800700ec5268419000600244e2808f14ce04bc4ac895116222b740618f1d0ef61ef43e189df00660de453a8a1d141207f424a80491352180445c87ec825f023c001803b149a004408bc7b90b7a044e52c85710441030e20c8003011e299c2e58a3f0012271401d8a4d1e3a3e243f487e713be00cc47985ff1412030c089869d01ae3b9c4c6411380221ee44a78951016a0c2a061c02309dd023e001803b149a16f42e5805994b2243c51f40098006422c1398009000600ec00aca4d0b7a243c52c400980061064008837514ce35f45f4808f0f72334c2a0895912a21cb45888add06f2008c4b18a84800700ec52680091352186c00a80590006006e2e8898c802b005401d8a4d001226a430d8003131a10640088a6714f6235c3dc89df006625644a88ac114122c4456e8a1d01863ac47a1876900361cac39989010ba6045c08989c4822f00443dc8951172e00ec526904d1aa5005620c8375002a) (ReplayFast.packedGroup 6 0x94c37085ed0c1218a62dd8a4c8c13395c6008b550bf316f428045f18b7a37f22f6cd7b0496094c37a8e408bc70d4c4eb45d98452277a2ebcfb1207e15cc3a545d38dea39046bd45c78d22003213cc2790db516b63d48efe8b4f08c44ef452b8a9e234c363852a8ab30f1c2c942899b060a242ac881e8b272d7c6c184da8b1f253c78745858b32165c26f85f31dc515f61ad8473184115e63ed8b81104915ae21884a08ad31f6c242881c8abb2d54453442d885a277a2acc6491a5d155e41c80688a8318042a041959702207c40e819511ba0ff22a0c1a9167d11ae235881e89cb037422d8efc86830f1c2728af9091a0d0426a41d9920e0764425453188860f0c5af8dfd09ad13b622389de89cb135c26e848f1a5d0cd63fc8f8d15710a1e2b88dde84eb13b41dd80a106d61bcc23f87d51f52092413a88db066a0a1c74985370a721cfc6f3868b0c5a13947ce85310b7e2a1a298c5cf13050cd605087d51f520aac2768695066913ee06584e289cb0eec23f836b0faa092437982750f6e35c449c85ed027d0cd61b58a61151215c459a42879bee0d0c11882870aae0dac23f8b1720a503f62df85c50b9619fc3ce86ef0a3214c44ac895115762c445cb90d309ca2f3456783350ba203f208bc437194903f628a80fd022e26f44d984fb08d2272208bc51501fa26343ce811709f629145008a5d08ba27b44898a1489f71ebc3228b0f1499045e08b8a0d1bb62b7c231855909f5045e2348a7481fb150408b8985130e1edc2b88b0f0c8a03f44c8897b1bb6156610c8a8a81fb0edc1b180fc8a8326f44bb8e75137514c63ce87b889cb1bbc272452d82ca39d44de44fb941626cc4be8d7713f10a9620787c91e920a9465b4401823a3edc08f434586c61e443c385710aea15cc59486b30d6e312c27b8503001a144c38282670802330a0a8c4fb068a28fc5268151094228ba277c78d0fa21f4c7ea415182a229321a2c4ef149909d61dd827508fe0dac1a244fd8fa23e6a277c4ef09f7112451744ef8b9613bc51744f38e561c02277cdfd060a1e343e887d30a76189c4ad87fc89c324ec66a44d19e3e1fda264c7b30b5e3d5c3c8878d0dbe366c1fa44c384c2217a254c645107e356c60844a19bfa32ca24ec3c300a63772245c5eb032a1942244c089091a3b740988820867b2e9433a867b0c920cf2243c539174510a672b8c4f180207f43958c4306f102d621487bd14da25344ac89510e5a1ccc5888add06f225ac05a869b0bae2402235c0791701119638a871288b311947c7439788ce0e5a05bc6211ac5026e3d0845d06b6238c569839711ce254c4728add1aca1f0c203809b07b21f9c3f4817d016e1c442ec8e3c88a71bc40a4443b878a34aa20bc5c9000905263d081490f71100639286de87cf37f43fe43df8ec220921e9c1950ab10f3e2cd895b206a0e2a1dfc68d06e21e5a080c5730c822f140808ce2876300ec33d43a7994a1ff43c687d10ede16521d2cba30ff90e86305853a870b1ebc59e434f96e63cba00fc013003e0a021a6c35f18b905264a78ad317ee05220edc58503b50cb63d086eb16310c7e02d87f8863b1bd4703431b88862d6a187c05b105d0c2e5af864309ae13742458489065602ac03c8fbb0cf5032606484d48317062c04542759f520dac2688f110636316a131c2630dfa09d2182cdfd19490be6414843120090bbe30d88b285c307f4557410382063d7c0448cee80470de478b8c1906ae0d640118f3a85a73acc00642c18c3233f42cb42ad97461fea128c75b04a211ac7ba87711011042e37e810a853b1a3424342998d1e35520f8c25319d1066e46887f30fa214e43d6886b0ec2366440d819b057e07dc0058cff03e22bec2d681310c3215f2038c0f91cea1edc2b885151d6e16cc5918c9d18f601c4190819b21590a460e2861b0ce901960328061051f0d6c1d842899b062e9426d4287888e3e8a13ac3bb09120cac6978d0a84db1a3c394425f8bda17c212dc60d0271095e51b887914a908866f4861904fa16720dac3a70642022c85681b483bf0ee41b183a0831b03d404483b906c606340ef8388840b266c402418d831a03d41dc811c83bf0ea41d6826d0f6907260fe890a837304ac0938b4c82cb0efc52c816518f6098c36e8bd7022d059652c80f9077e341a08bc11714b21edc07c83bf02ca2c8c63d825f04c606e45cf808b0346066c28a8d6c837301440dac1cf0241059652c80f9077e383a08bca590f6e03e41df8c9d0f2a045c2d9811d0c8e073c605411794b203e481083bf0752092c64e8795022e19fc3ce86e30f72253c56b86c30a16327a08bd08b14b203e481086dd077e32743c98b23046e2272089c6e9147d02860508057022e03e408981b503da0894147825b0f0e28e40dc85bb0b8a05920dcc6cd148906d608980a1022e03c4014800c8363122c53a41a789120e12050c0a1077e053a0bdc6550ce5053e5af8122822f044c1df828700a20cac1d44113877e053c0bd81210226053c08b83bf00a20a2473841a380ae04820bdc11304be045c0bd4113822e053c52f83bf022634bc25c838482f703d41d38c5f0115053e49d89ae822f045c12f814e82cb0efc02b80511a4628da0a7caf9077e07346b74117822e0efc63d8a59077e130c14a80570d9904c62ef8650822f0efc08b8131052a26bc1d281208263))) (q (q (ReplayFast.packedGroup 6 0x36945fb895911262c4406687570dd601741088291069a29d43d0835b073236940ed88210c8a1224171864506b61e841cc846f131a1f3c06f80e3153a27b42218c5318a24014333853b09b21d0c194803f13bd0a4622d8981052228c407181db0f9e20fc513434d869a076c41086450ada1044244c83d131d10467848e1c869b29dc4d68dfd1926198470e421184a6253c5698da514ea03343ab89591622253c5698bf704a636941ad8c7700ba08442088b5f08b6076c1a68821190a19244ef832d125626ac24484d88823116c148899d1462076c31087cf1042358c17189e70fea32144e8421180ba094c1ad894f15a631dc6d28bf712b22c440668757042228bc2058e77190a277c22d835b16be10440ed88210c9224ac26c848914e5104653b8a511bfa12245a242118f42094c1ad894f15a60e6406e8bf704210d361ad894f15a631dc22d825300ba1e841cc80dd12b2224c3758b5f069a27d41e1859306523b021a6c94f15a60d6c63b845b0a6227ca108ca2f16be1b244f941db905a360c518405d86b61e844a78ad304a631dc6d2846f17ee254456e895911262c4406686eb03b61044108858f020e0d6c4a78ad3073203741398201145e360c5268b5f00ba1b244cb405d8c3619ec2ce811b0a4e0294015805c8403253c569895916220802108c10708b6369423782910b1e26b427a89f704032ba4797821104020d32208c1db0f42253c56982531b4a03343758a75129e094c1ad8ad30732037463b847108b636942378bf712a22b744ac88930eae163c4c680df01c6143c2c089df08223c1c01f85a5866606aa2c7c7c3082634a43f387e90e16181c87a450f944a289c2b887af0c8a16ca0edc7a1129e0d6c5698c7704a60e646d2846f17ee254406681db15ba392422d850f13be29d43ab8a2f0b03360c41086450c9224ac2b6844516ad15b64ba80e31345143e20886fb1e0e0d8487a41db92a22b7472487a1129e0d6c5698c7708b62fdc4ac8893019a1d5c12986eb0596076c25784f5135112be4a78ad317ee28ba0edc7c312a22b744ac8b11095e279c7188cdf190a076c57444af9c922d7c6c188210c9212bc495832d05ca265a257c9df190a27ca196c92b1cc90b2e4a78ad304a6369453a42c98c8a2d7c1e18e4f0cea277c2f982c908b620fc3f18592859310443e1835b04a631dc46488cd10da2b7442983d70fd60b2c164827e852311745b541ff8522071451281610ce9054e1a984af04020de2066c58f019a1bac3d0850f1e1e253c56b8b37065a3aec3bb86370c8a200c53a40cd8b02033452c85a502a61bac4f98a2f13c215b450e846903fe1a9e79489de819b29642d28581019a16fc51f89f3078618a482d8ea08b4b054c2d28a58895f0d4c1bc8abd042212ba2d4c05d00562e2485e45a58c521bac06681070f42094c2df801f14ce163c51f835309ee140445e89a9084a3f0c11489df15ee22ec5698ad719d216a43624229910a1adc85e822917a1054e0a98a72803f094c6c6821312662c444678893003e328a0a9c58f14b2054c2d28a2f0b76293430c8d9d014e1a9c70284690ad91a9e3fa872b183639bc5d145a593e6163c6fe84430b7e28fc2dd8cb31499054e2c780cd04e60d4c00185bf145e28fc6fe8b5f0d4e28742d28c9314ea18a430c8cb3114e19d41ff82e302a6306a353cdfd003a10c4526804514ce0c7c27ec4fd11a1169637587a11cf211cc3e488cb1d0a25c42d2880c8627084c00fc01f0625163e2c78ad7065a1ddc3d08b370a1e1dd475d86371006094c3758afd0d8a037428585c3149a2cf434dc7af14e91a1e1e18b2919b5163e375858e8adb143c375856d1d8d143e37587a1145514264d4844113e513d62208cd7176607f46fd448987fe111c57b89de870b13d4284420d8f9e20a422180e70786135c26a8af9037630d4244410d8ae21ebc59e8fb10a2903364c685c10b9e1bac3d087b9131a160412986eb0f42253c4ac8ad315ae2cdc588889301be2bf419686c501ba19f43bb86870a161744086850f050223dc0fe883b019a08344f989df1c5e0e1427b8fd70d350e165898571178a0e1431b880314851a6e27b85011ff614ea2c0ca670adf1bac6c6856d95ae163a1a6c34d18ad12be1a6884286ff0d9c7f64339803e0d3443980da86572b4c59b8da5100a092c4a043019bee277a13ac43104e905d619584d481371df42c0856f0ada3dcc1bf409786b6117420387c3013612bc81b8097132a1a6c1eb817506020ce234dc7a111aa3594465895f15e11a562ff80b28d1308ec4ef4685847e1be464342bd857a1e12341cffb13bd19be3de879b08322a8a336c6190cae29f439587430a761a8426f8c40853b15c42ba8b310a262e5414e42f988622d043ea848510520be45498ea318c5197e2138ec88caf18643fd464f8ec21a3c29c851111522bec74086fd1b3609ac6cc81ef0e9d191e3228d5a8c131e7453740a98c8a02a2118c6ff04623df2102c40d08e61ef41a987a107b22c34436896f040917e65af85710c9d17b634787b30e321b7c65386d6867b35ec2f686e104a6092c30490730c52395c6008647067a29d443c89f306a610a41ff840d00f90cf65178e5718021eb436b87610ece0cf44ef87490bf214ea19ec7e1058e2acc2de8d830679191e001887913e51826839860914e518b622188668c13) (ReplayFast.packedGroup 6 0xb1c1a184db182229d41888b390bf6052c102412b96be18646fe83b081a7287404789a908160d6c03181e106f622ec56980d3131a0f1c5af812b14ea307406e81a3147e1e84143828a82570dd409585350ab104ae6c1834116be0d0c69784570c92186433a40d381a629d40f08d8300c617442e08a3f14b215c42548a97024f185c2cb40d3943a0d6c04789a908160dec45d8b3715a6018c2398da5183a389c06e8a590ae2174451f8bdb176e1af464a4063949a172452685c3149a21bc4c6812b14e6034c4f98a4d143a0bd41ad808f13520354205837b11763594569806303c209cc2cf816314ea1f242398da5183a15f41ec83091c56049c094884882c737f43e78535107d04ae17a80d313e6287404789a9149a1f0c5e440d3949a034c69840ed8fee1ff43e888d081a72f5c0f08b5f0782293469588908133078450e808f1352103c67b89de80c729342e182330c52287417a816314ea11cc3e4835b0f4229340f0808f135237f453984130c0a39244af896912ce2b4c6b28b37111e15f41ec818108ea325440385c90e2e04a4095863f1232245c48d887b115600dc2d580ed00c60e7412a8ac50552034c274873902b602642a34233949a34c450e82f502c629d42398a4d03c2023c4d48b5f078e0c944f9840b01aa08ca192c62914b229940f083c7149a171451f80571ad235720b1ca4d0b8629343ff8163192607846c185c5147e12a443742a19b061914254878b152e0a842af85550ce1058e53981e11b062934253832513e617240b085bb131a29645af8162864b29340f083c1064a21bc52681e11b060ebc2c98d30864b360c5268c110b762964323889085eb293450481e1014234c2177c08f1352103c205841313be27cc7618a7285c70eec8488a7b04c632820f0ca2f011e26a40f081a9143a101417182ef05ea28243d0845d159e0b2c2e785bd21222634189c10b14b10bd680d8003122a27ca177cbd703c10b8e0f08bd7145e000c4f9823503c2173c4c683c51d410786517800313e6023c4d48a1d080a09cc0f082e314ea1e6c2318a65131a17240d28cab149a238c52b83b71412331438f8a5914ce3f8c14342e3845a29cc00189f304e629944c68a57076e2824177810e845b000c4f987cf104e329452685c914ca26320f0ca2f000627cc0f083c5076e263450485c9149a035c5178a1d011e09cc17a41e1845a293451785c9131a023c4d48a1d080a039453a82e3073638142dd8a5902ca1ebc322883f0152206c558861d064a07840458679032e068c2b342e3945e17244c6808f143a09cc5398455058e025c50485bb02c908b6517800313e628741398313131a0b8c163844d045a29cc04b8a3314110ce63d88a74856b1a4c15a4313945e000c4f98a1d011e09cc48a8f811412165c30c82f594e61154177c2c7012d0b8e04780d708a90b5e0978a58859729ec56742598846096215ec0752045058e3228674811f058c4c685c9149a173c30d808e82c7058c1e283c7057727cc158c003145d08ce56d80dd034622420b1c16314ce08cc4f98d01046a3a841c48a4d06ce00342e1804b1b6508ce0018a2f0386048c02b8a3f0b9617142df8a4d05de29620b1c69702c60714695811d0246424406e8051046600440018a2f014228241a982b1125e37f46c187b914e629d44a7818f15a6277c47c845b1b2d0ac60018a2f0d2e42441ff8449088a29cc1ae89de8467058c0e2812300a2012c34b8d2b212227cc15882bb149a3dbc50e8233088228bc20b89e114ea28245968c168577186c29241638d2e170c52682bb13e63e042cb8f5d0246058c52b42bb800628bc0e18d2b21150ae65178009801227ca158c9f3089e08ca148c23506ca0e22044c05b16f1002e31386110c4618643ea84310112002c1b882bd0a7502261e38571039a0224445829100ae3acc611811e81130f1c04481bb1a350a46329808b011215c45e280f318c20fcc15d853a84230ac44ef420d89c21482100c8290681036643b80d883eb253c569895911262c4412983131945079e00886e30f72254456e88d70c0210940a98d89200229e43f6415380221b8c6e287b8829b0bd44ef410b8a221ecc37e810b0f4a30e4006407182ca26ec4de89b90ae203e47868eb700e22c8c15c410d8126003201fc6eb0f4200fc3dc405d847613dc7e18ffb0bae1ada01fc03f00ba0b2c0a684af020e1e843758253129e0d6c569839901ba31dc22d80cd0eae170c2e585bd02a604344d589a1133e268c10087af0ae22cf44cb83c319c2047a086c10704a6253c1ad8ad318ee116c4ac889309ea079c0868a4f040227aa086c7af020e094c4a7835b15a60e6406e8571021a16b433f8a69040227ba0f3c9ed0402296a0a9c7cf10523b744d18f091489053601f85c3129e25644478871112600fc02e8153029a2b4c5fb8a2f05961f3c02e894f007e0d6c5698c7708b603343ab820d10523b7480c414d8f421bac5508ad317ee03344fa8a31149e0f0c0ed89df029a07f41078ea114d10536207810704a60d6c569839901ba31dc2388da508de359413f828103ce1694199803506721f2c38b870b02320f6c16b819f029a2b220edc3c3087e37b45fc81f482a71e8401f805d020e094c4a78ad312b22c4420585bd02a5038e23281aa80bb26342e7803f86b6253c5698c7708e2116c3d082530732)) (q (ReplayFast.packedGroup 6 0x23c4d487bd118e2934212804b0036395c2148c4902561ad2089c003145e0284504835301fa1b8404789a90f7a231c52684250096006c39581131cae10a46248bfd025728fc6018d8f0b7e042452c4113800628bc0508a0906a60f1c04789a914ce424434e805713ae053a07ec08f13521ef42128011009609cc3dc8aa3016a25643958a67162227c4170837880b3277400d404b80b2263400d804b14e603f44ee89f281fb012c5398059131a000c00580fd1499002e517801b041a17c452c843104021f541e8813b00161fea07ec003009629cc02c898d003628bc10680638b8637f2025c059131a03f44f98003145e0f1c02586e9022628fc52680570b86053a025c059131a03f44f98003145e0284504804b011e26a4031879d084a17d43dc406380b2263407e89f3000628bc0508a09078e023c4d4842500961e7400d89df16f60b340318231147e1ba47f487b9018a034406a8951149a2b7410f406381fa27cc0018a2f011e26a41398a6714f6079c031811f9b0629d207ec059131a006c1e280fd1d1a277a07ec11f025603f4006412b80360d9402c8ed31319047e02c898d015e34045338a7b011e26a4213804b0f3a1ee45be89510436081c56e8ac5123903f600d836500b226341e282230711034e68687b8809701644c6801b009627cc1e280d313be0a4468e40d380360f14746404b80b2263404789a90006109451780a11412012c53d86e9022628fc52686051cee16ec2e18aa714b22594150896b14e9012e02c898d000628bc1e3801b011e26a4139806314ea1214025873503ce2dec2c9404b800628bc02c898d014228241a9808f135210945db808f135201644c6872b000628bc0318a7514ce0354526889f147e02845048353084a1e743dc895916220de40fe85cb003612143ed8059131a0f1c025814f1b06164c60180511a5e0a4c7d3819480c701644c68003145e02845048353011e26a4212879d0f7a29b47f48bc9129e254406280d1149a2b7477b896b0be6181c2cb8ccf160501663ce808f1352018c539805914ce29ec07e89f30196109408f80d3016a2534536815306b21ccc396895112ae17ec80040d3803603f44f98003145e173c53a87db1b061214069411f8432138c68e8a9481fb0164533867f14f6018c539879d0036023c4d48101145e17240d2841f0f722b3c4a88b9715ba047c21989df16fa03f468e821b0d4224743f6853f1639047e539801b14ae0edc504846914ea043e7a8810e8203006c1e08d5880b3172452685d10b820162069c83f13b5026627b896b185217cc3958fc714fd018e0318a750036026400189f3086e173c116409994ea006c51782f90c69018e3ff806300361f543f0808f1352026425380030b9206944f98a4d076e10dc504846901a637cc32b81010836277c6d48e0114f619fc6548951172e19b2080c01b0faa026400189f3086e1ffc2e48a4d094e018c04789a9034a0edc504846901a637cc32b8619020e1e741658b550b8214040808a5881a7006c00189f3086e1f543ce808f135237245f387f71572277c39f841b059502660318a2f078227cc2e7801b04ea2824218808f013226a2031c0631c5d02666fe80ed18c61cac3068c1b1746108480940638036018c51785cf0039018e00d8003175227ca00dc1e10036018c04c8a0880c7006c0f081630036173c095811f13e6004400d8063143a023c4d4898d0226034c5508a7281a7018c095898d0226047c4f98a1d0022006c0698a750b7a1ee452c894f0ae22b4c6ef8fb11eba220c60e40d381a62632089cd090225034e0f08201088e277c3e78063023e27cc069801b143a172c51f85bd113e296453385710f5e086465f879711822afc5b384df171104ae00d901b0036422c00d806302161dd208fc0d30036078450e808f13520f0452b8d81087e29cc4ef8cfb12ca24a40c0898d071207f411a8a671a3a172c6178a3f08761bf457c84cb0985034e00d908b03c204ac06980bb030226341e38057023d06062e7801a8257006c0f0812b02c70f1c80d412b83da07cc00d81e10b9e263402b82951a5e06ec2de812101ee2962069c79505a6018a04cc0a12035006e03180991412006c3ca836d06de04ac0068eb3147d006e0f0809914120eec00d8ca104c6058a00dca1d03c2026450483bb05de02844c68063011e26a400d8a3f030227cc06580d30dc20b8c7d88b9b0aea2e520c0c063003628fc50e81e1013228241dd82ef04e60c6c4938fe31f0229cc4ef8a6705c634747b0401b83c2026400d8a0882c7078400d8a3e8257078400dc0a10035034e50e8355176d02660f080d313e60f04031812b1f02058c1c48a3900c6034c4f981e10782058c1c481fd1f0236045398a57087e277c0958d1d14ce28743e180990b2e16642f9860b212a1fac4b28929185e29ac7728a7482c7034c4f9806303c225141e08f8106d2003475981e101a627cc1e08d8114e6295c21f89df025628743e1809902c5012e025814e82c742445398d1d1ba104ae0f080d313e60f04095806282972ec44c6412b846a3a82069ca1d06b6018c0f0808f1352102c06980cb131a0f1c5af8d4d1a5603740958a730f86058c6c18a7508e63074464886d15ba0f640a5896a82c7078403180d3011e26a4065898d16be0f1c695814f025629cc6a681cd06ea28741398d2708ae) (q (ReplayFast.packedGroup 6 0x91203dc2c700f50406163834a81fb2b9c4ef40f785fa277a076c2fb13bd01de03b89de81cf1d244ef40e585ee277a065c2ff13bd031e1638454817f0b1c22b40b98866277a05bc22f13bd02a611c89de813f08f44ef408f868e277a031c44513bd012e21c89de806b10fc4ef401b949a002c4e28e2f131a012c53985c30b8a16ec51f8a59011e28243d08063013e28bc1e18b5f006a006c05b8a7514ce35ec3de8a6d129e2cdc05f8a1d06ca10ac05480b909a632c43ee872507e902fe536894f15a6307406e811c81732564449894f166e14443d98b5f078610ac05484d30992135c19486691b4e36c413f40a996be0f0c22d84811116120c40390ad0ac618dc6d980b90ce500d65af83c3001627143758253019a1d5c0548a7514da29244a78959143a2b4c449842b04fe0a04194803509a6139409040a9801627146c187af0ad20b2450e409f9c5e2634526804b0b86171451f85bb14b2023c50487a1001627141f68a750c8a02fc22d809f0dd63c2c4a78ad315ae31dc77e80dd1b6a0e4204fce2f131a293402585c30b8a28fc2dd8a59011e28241f68a75017e191400589c514e6027c0548a1d170201e44098497037a158c33990ad0fb602e46378591086a187c37c864f0a7502fe3d78645017e14446b385af01ee1e342bb882507be14ec3b3855f037a42b42958672817f002c4e2803f019a28743ab8d7e8173144463786330bd102a625383d1029200fc24f83210ba5027e00589c5093203dc50e803f1acd023e005836307723fcc63d818d0369018e2dd8a590b8a28fc539800b138a023c4d4809f0152018c51740a9871e16ec52c85c5147e002c4e280a9007e02de00d8dca8153002c4e28d7b1c922a7c787409f83fa287404f8b6f145d027e50e808f13520e3c539800b138a0fb453a86450f5e1f6c235809f0dd620446bd409f94ea107c30287a1001627141c787b9129e25644a88ad315762b7458383610fd21fb401c87790f7e027c40880cd18ee116423381aa813f2ad4302800b138a299c68e82150d3e031c0f2408f801627140fe8a7319ae28bc0318aff1439018e3d0814908ba0d6c13b8395080e09ec635404b949a170c021c04b0fc238bc4c68a4d008628bc0318a75082e03941ff809f1b521d1c5aa841b058626a41b2808e813f0ffc526839b0ff6234431089a9080a106c50e89df047614145414063904e018c226809f03362fb204fc04300c61fcc4138a2f073602a44374063904e010c517839b06ed010e1e184431bfa14c45af8b3b01da137402187cf1406039c60888d10e32018c77040438a62110c1e18dfd16be137418b80ed0c5a002c04f8c5100864014468860d0e863ad41a5831b0949027e00580be809738bc4c68a4d0016012c04f8bd7016e28bc1e184430a622d7c07684dd062e02e405fc7d10fa61fbc29d8dbf03f60d2a05cc3c3088602e42988b5f09ba0c5c076869700163144021900511a218343a18eb506961294185889081731f3c1bb40b797ae027c025869700162714717898d149a0e6c20b8a7506ee11344ef820f159628fc437800b138a02e40318a090eae033204fc04b0d2e29342e18057949a37f47028417145d012e3ce800b138a1bac717898d149a299c3168a2f0096282402b8f0f129e2b4c56b8b370b8638142348c771dfa0fe460f80dd0722296431b8db4811f185404f405794ce170c00589c500ae00fc50e40638f5e32f202bc43709fa318a025c00b1c5e2634533862d145e016c526903906c60ee43a689a9116e106c07285c314ea38143d88781001a1a342f08c1b0e7e179c68240439bfa02da00ec043063a0a0c05f82cf0fcd006e6c187ad0c8a144473584a88017002c4c68e2f0016263400d804b00ae28bc1558a09003a29cc04789a900c627cc06584251fd22af42e885c10dc222ec51f8a5915a614443d9857117b6064413c406380ae04045174057803a29cc005898d0096006c04789a9094e000c2e481a5083e27cc526836500ae28241db8ca100c63a3452b845b07c229d44ef829b0f7a34744a14057801626342e48a4d000627cc00e8a73011e26a4025801b071e043c53a8469185a238c2e885c1166e28fc52c8403175d0076005898d0b9e002c4c6801b00ae28bc00e8e2e80af002c4c685c9149a035c02b800b131a129c6f987ff1b79015e00d800313e610dc005898d0b9229343ea85cf1949002e0058a4d0b86015a031c4951941002e0058a3f00b3012c085877500ad002e00589f300360d9428c85c5022a293202bc01b0096002c4f98057145e018c53a87ad01fa293402c87911122002c4f983c500961bf468c81bd1a55016600589f3078a006c74689df06ca3b4c02c8a73011e26a40258057145e018c53a87ad01fa29343ed841f19fe1e5c0068e5703ae226c5338d1d03fa28245c5855b212103f61b283c51f02166408a85970532182c84a4063801627cc02c8a73011e26a420f83c500360fb45268e8d13be0a447c089151eba048c68e8a09033e3b4202bc00b13e6006c1e28d588017012c00d8003145e0f1c0058a7300ae1f6c24280630096170c2e585bd149a0c4c51f40638f5a360c79a82888017000c517801b001608340318a4c80af29d40018a2f014228241a980fd011e26a42128113185225a4588837903fa04ac3708003145e0f1c533909100ae2eea095c0fd0dc2) (ReplayFast.packedGroup 6 0xf1c18c810102d23f82017c371000a079c0e1802703a202dc1b2836b106210bc0238087124600bc0c789e2808f10bc29c8537008e01ac7f0862b0cd6048c26680ac831f1d5c3b18319019a0c5c269402f86d62824539835106ca070c002802703a202dc4188a75031e05a4217871906e200140f3875703861e4c7f080f7124600b4017876306321adc06684d3078e270205bc3710f1e1e2405b881f104a079c3b28a2f0a7214dc2178d83124618ac7f041d186ca05320afc7951d66057c52041c58de20a82013c365004e053600189f2804f00140e183650f2a0d443c98a2f085e009c0a9814d038a05c4016802f03a237f41ea41d183a20a844f98a73149a108c2c583f083a329d415089f314e6108c10583a2838b0d943ca802702a618840b4c9f314e605845264087885e021c445414d804e28bc0e1837306d61e2405b86450c92360c0828b750ad20c642554027838628bc217878f0f260f440b4857f0696009c0a68133026e0fbc1e981c51fc205c404580750a761d940e88728838b0584539414d82d6059c2ef80750c55009e0e18a2f085e281c820853b029a0f4c32981670332009c08d414d885e02dc414814c82d30d944f9800502a229cc2e58a4d02bf1e541a88eb31d4a43042f98a291475054e30d8596829b1e3c54987f680af18841ea8de700ad03de0b883e502d102de5c083dd010f0fa47c1400586ca012c0398a2d0386059c1f780b706d603dc0438239090e0a04002839081ef012c0398a2d000a022c07b8029038605c40b383ef06ca02dc1b587950c363acc15e81230aca0f2414880ac810f012c0398a2d0386059c1f7836b000a022c07b817106ca0fa4043802900e605340a989e7204e28c20a9c291059619ac056414d8bca18ac0af8a2e810f022c03980b7094e0e12002c0f7013e012c03981c302e2059c2f283ef07d21e3c3c48087047214ec30f82bd0466057c18c837b020e0012043c1c3009601cc0b383ef029a121c043414d8f1e1e4c1a68728810f0dac1b2804b00e628b40e1817102ce0dc41b980f704fa021c53a82950052027c1f780b707d217cc1a8872b02a61c64193824b04de053430d81c50596199408d80dd1b421324288823a852b00443d389e2847708ec32d8a4e84771ef43f2895f15a60e6450441c58f120e6a0a6c2f50529021e29b808707de17943c787890f261d941a381c5072e1ca409887f120b218aa07bc04b00e6070c0b881670bca0fbc1b28a2d016e0dac3ca878906a21e4c07b814d05321cac2aa853b03c2052438c8395010e0c541a5839b047620d40e2423b8c563acc53a8a2f14121c1c11d84690dae1e644e3439b820e186c1cb8005800a29d21cbc087068e19940e2439580e6012c0e1816707de0a6451680b706ca0dac1c8c08b070b011c14ac3c9024508ee20c85f30fda26944b440b7852a02dc0a642398f1e08e411d853a86f720d440e437795ee0a821a6c31901d90d2e1b289f28573004423d41c5970238b20e1c1c503860d9415c4005800a28ba1a3c7650af10d0e1b182ff18890d060788400867f14a429783851ea90cd60e289a8823b349c08e41979b420fec1f981971d05018e03189a8865b15c4380432589e61fd2190c415084205444d4429d9a1e286c72b8f0518920a72132c61b1351068e13281a319850c767028ca48397072c4d442df841a07f416f82ef0b2e137c2f98ecf0d490c6e50e82130ced0c5e25383c716b226c2189c413179509ee68f84d8816b1e6c20683551e5e208c34e80b483ef07dc13d43119bfa229a072c42d1c4204541b88d8f1b6e023c072430986ce420a182c4f7179e1a1a060c0c112d90bfe043849c85fb110c18242db8ae60b6a17dc57117b50be63ff8d7885ef107476442f59af21362179c1f306d62192177c2df0b310bb615b879304610bae1b4823085d3107486942e786aa208c3e18cdf0d2a3cba155c0e9072d007e373801e8543002c4e2408184ea0aac1e182a101010aae0068a0f06ca0aaa172c0b9006a283a171c905059e166a170c0a919b90b7e054822716610b6e3c680b9053607bc59842cf84ea0e2c0548b30859b089c13e427984f2075a044c08913bd017602e89de83b7076c4ef42cb865a277a163c5a913bd08a611489de82070b1c08142c9858e0e9a161c33513bd0afe53e89de856f42f44ef42b5858e3652159cf4513bd0abe5ec89de85571f344ef42a1926e277a14dcea713bd07be0f789de85331c344ef42958962277a149cde313bd0a4616d89de85173ebc4ef4289a022277a143c2c71565057e0af89de850331e44ef427b858e0afa13cc2c715a109de15a89de84eb2fe44ef4263879a277a12acaf513bd091624889de847b0b1c3ae423b951a277a11cc80113bd08ce80b89de846332bc4ef422f910a277a116c8ff13bd088e64689de843f2da44ef421b858e3a4a10acc5513bd083667989de840f344c4ef42059a42277a100c95d13bd07ce6c989de83db0b944ef41e7858e34520f2cd4713bd078664189de839b2d844ef41bd97f6277a037c06f13bd01b603689de83770ba44ef41b585d6277a0d1c2af13bd066e16f89de832b0cfc4ef407f858e01fa0c8c2b713bd0606163875282c70bcc4ef415385da277a0a4c74113bd04ee17389de82570b1c3a8407380e6277a08ac2b313bd044e22889de821f0d0c4ef410b858e))))) (q (q (q (ReplayFast.packedGroup 6 0x124c05482bf0322040a09dc39f1902052a081c8970a750276231845b03fe027450e8e1706c60e2c80590990faa3db41fa8fe7026a04ec0f58b15079e086c3c3857102060eca04ece172132116c2538be30faa0d941fa8dc9071607ac6fa822080f7002c539879b14ce0b3403d8feb054101ee0ff8c37013a195c395861914ce01ec4a88b97094e298c2ce81c503910b36539807b20350b066fa87f883d331bc17d409d80f626343cd89891c2e0a840d281e880f71e6c243809d00f6385c15081a903d3124c0cfc8e712a6405203dc09d00f6121c0ff879b094e402c4d98a0506621bc43dc8959157631c4481909913f237d4631409d80f607fc05386190b3a0ddc752812d09be42540cf900b0716027450281fd1521067e2438437054235ec50e89030f3623aa03dc48703fe0e3c23484a90c322d1c2ce88b320ee137c278807b054235ec533820f016102761608c370cae0e2c38c81e90dbe148c36b407b896612b40cf83ff083605c40b5807b013a0b32254c469090e07fc053879b0b7a296445982fb2132403c0d4841b159d121e0ff80a7094e26240de82d90582188c29d87d1090e37d43fb44a5908a099416c449f8aa605c2242c13502d50a3e5cc848480d711cc14784eb00d51276239806a89370c5c34d841889330c5c34d8b0e87f70ce41fd44978f7a345c5364495a08a17144c1449187c22f82247c40107e2022a246ce57099d122e19c81b1082d12261ef831f0a7512162948f550a5d113e3488aa885f70bec22782c4848f0f1c6af84dc828b059c06582470289120e21e87fc89031a6c18b8b2088f701bc0b644758c6e03742dc402392b225445888b97004511c6132859688d71bc449e8a6c88cb084c4888f1288af070c43f43fb87c62f820f7c2650b390456025811503de04dc1fd4429891610a20f0c55303c111562688e1488a316d4227c1990871113609a800c848b04d4122404d809a048a224c68f05ba106436f83170a25051e2b180ac816b25644a88b1115ba02d2063c147018d111e0a38630817f051c05f407f828e01fa09fc147027d05060a38140827b051c09e4143828e050a0b3c167135105b60b689a882df05bc4d4416b82d626a2089c1131351111631089a88883187c4d4443f8c1e26a20dbc1b7135101be03789a880e701cc4d441c7838e26a20e0c1c1135110be21789a8887b11244d4407780ee26a221dc625135104de09b89a8826704cc4d4415d82ba26a209ac135135110e63ff8652886b1ffc3b644338ffe1952214c82514e9106640d8a74882f207c53a4415904229d2208c64914e9103e3268a748807126453a4401891e29d21f8c48d14e90fbe24d8a7487db192c53a43e98ece29d21f2c81914e90f8e24a8a7487c31eb453a43df8fb229d218fc7d714e901ae207806a8137160c04d428f881e0a3a0fcc36d03f10196207806482f705ec33d40578846015a038c3bd00e10b2618f82c887bb107c2a042718d2609c21a0c00706810f6e39f85ec87ab0c1c2d243d3884621421e6c05b0ab903de3da80f685571eac15540e58bb20392161c4ed05850c2e1de830a87831e545bb43b78df216c21d7c7bd10090d76211835c808b002c02243a78f3625321d0c7df15b109b63ee826c834717640d141ef86e207ba1cece570d09045e3ea811685231a2c14842db86ca0b6a180c05b0601069e1de81a687371ecc3d24399801635f21cbc00b17d10e560ff8a248723367473e83a0870b010c4f9437b8ff21fdc24388d086ef1e1c2cb436182ca343c2cf851286ab0104299434f9e863a741a742bf8c460afa019c4150065001674c841f000a26a21a7cfdf1df2285a1a6c0d118f903261da83630bba03241d6434b8f3a1bac1988bcc8097012c4d4434792b225a472f87b886573bdc7a18fdf0aad09b60c8826c864f1ffc41843178c8a29d217ac44307190bbe60d87f682f7209c0bd42cf8f2a0b3a16cc5971d4a0b3a16ac5730c16165a166cda1023505c60b889a8839f014c0e781228597027408c42bd867a233c6d242a79b4a34f47ff40679b82019a151c68d04562efa13cc3c304f10a667b489a88523052415b42819b361ca2033c2d905aa019c153426f87863a82121cdfd086213f47b140b392a202cc11dc0d50c0a109480040b392a22b744ac8b11129e35944158355081a2ba47978cdf10460d8430180b284730b3417742338ae61f4c26741ff894e079e00d82ba83a317cc30d87c712d5070e30989a8802b09cc6be85c3002906e63c387910f920caa015c3bd2162048c622802b19b1063e2118d3483170d4c206834f15d105a6239895482bf099445941538c8219d20a8c5c9133103de1d583ad04d2062a05bcc37114d021e4ff85c513f901d64ff85bb140101ae1eb8f49054606e202bca990485011e00d89f3000605a2002c37306e2001400640278be22962002c005004e07442e18150804f074400281510afe070c503843d2082015c29d4005800a009c3ca815306ca172c3ca8eb302be27a2017c5cb1445009e01381c3005e011c1b281d102d1011e3ca8fc901ee01d429d402f805e1cac0e18005004e074405b8a7514e60d441a58423185225a45888376805f00bc0e181d106ca1e3c3c9872907c60fbc0b4816a805f009c0e88365005e011c4f38a31144a170c0ff4047805e00141b281c303a210bc04384d709b2) (ReplayFast.packedGroup 6 0x1b2420883170209078e5af86f1023e21a41e980830be619ec33a831707d6296429d85bf0abe28fa0bec01b02f906ee029898d14ce1bc4018848f06ba0e3c0dd89f304f20e420ddc48f023e29342e28a3f0ac6011c64b417d94ce27cc378873506a60f4c21184650b122932029c05314e5020e1f0831f05ba2f82029c03100a6263401a811f16be0f0c23d4053854211741318031023e299c04180531a3e06fc208816280a7299c131803108ba11841c7808313e6047c26d83cb023e1364216831b143a22ec08f81630822014a0b1c4150cea1d5c30b860b019a053616e853a80a72b5c3d0831707d629642df8a3f0252014c33f8dc70b4224c2029c11f09b20f84029828882531e3418f853b212a185c2ca4053823e158c0298c97015a185c0dd81630a760c7c26940838de21e84253845b1442123c04689f3084a0d4c18d8a1d117623043e18ad31aca214c55f83d907ae2eb447c846f025205f40f180831e060cec45681d50552005c0a6445d80621174230cb5f1319117652689f3023e129c229c5bb02c219d418b8a588807158c64b426380620e3c131823d80c6072c08f823d09b2347c20880470ce908f603181cb091e011c09fc06f02e102fe08f8b5f077a06c426d84d7067202fc15a86e506d6303411e839301e204fa1c8cb5f0d92021417f85f9020904061f0848f02010dc618f8390866f10440ce431d84ca072c1de81ef0cf6053c2a4852716850a2604583e917c1047671483c30239098e01881cb00c6129408f826307960a241b884dc84c7099401881cb023e04ec0f7867b02d6149c259421d877a05d209cc3eb0271082602584030436022a088c425002204443dc414d8e5a390a018c00b00620a82088c3fd12a2371456e8209043a3bdc7a18aad069a0d645db40d79dee0d32018c1e7006204444c680d714e5044651781e700620444533814d0de226340d28eb908a6098c19c81a51d720a34378841f0f722f345678951065e0cdc22d8b97063a287437280b905360b6c0f2821f045a225c3cb853b041a19f430b859b03fa3732229c067073d098e3cf8262863b1f0c20f87b907fa2b3c551895108c21cb456e8ef71699098e2438a58839f1bc41cf411792fa114c4bf406786ca02e4131403183ce119c15d806714e6324c70286191bd2229c504859d0aa20ee40c6901d095200c40e7406794ce044451781e705760b5437884af1926381430c8117114e0c74459859d143a1cac5d183ff14b2137c22e835b041e1aa449280671aca1cf2257ca7308cf079c517811114ce107c37882bb08ce282419c81df095e40740788a591b3e1e7c17b8bb488cf1bc41c7846689a30bdc4a842df8de2107c3dc83fd12b2254455d8b9715ba2c1c77b8f4305be27e42c68ae488cf3c3c4a88b9715ba0bdc16f839e88271e840d0846717fd0ff6303873301a50fee3b98d8b1aad0aae49e89e280cf0d6c20d8331124a24b456988710556019a1f7c38513e90ba633d88d1051e1c0c16e41cf87de073c283423d86721b941fd83e3047a0ff2142c78d093507162098a0e82230a8451781c514ce1344088898d0b920e5413282bb1b3a29cc70b831c82230cc4378820f09c20bdc47288a305d2044414244d1838a34c426841c5838a324c70284451c320aea0e2c1c514e5134e34782dd0e5111261f0831f089107160838a67145e134c0e282a109c3107410783311fb624b44b48c0489a71324268c3950997129415d43fb8dca0fea264c57f03cd130e3728114889b100c10d844d02e112ce33a811b062e3682258ca9912a229b2257c0f90901066e1f181e480e701cc60141339abe018c2698d1f02660fcc0cd816688f7137426b83718802347a0e4c16b039205c209dc26502750bbe75682ee836b1c6c38c88a8822b0dc408a416d826e11ec0b6888b036a0fca181c317060512ae5108be082a718345af815289071114241439387d6122a149c367021504765af811d029d038623c825301c20e4a03bc43b00ee05c2064c1b1067203220bac293036e071c68f817486930d2424744a9a03a0ee42ce827d06ee247a0e7c1cf011508f611e83aa81ef070404583ef01ed127e0268123021642b41f7891e800f001c12284570b3242547bd44878f361e7424c85111761100e3728403090d086e372884f0435121e025813307ed1136037808a880b0c7c20b43cf83620ce45f043b3862e105a146c795094e17241ca814d06d20d9c146800c873f28744f08a08859b1c6409540cb87c20b7418f82810dbd01b603685550a963bbc065410197c2136c1f481008583004418d8a9b1fd508860d8811f09b5086e10883f483d72b341b9813507ed07767e8817102d63a9408a81c980e611320cfcb371aca11cc0ee413b893e07ba07fc11301fd040e2b88eb305f60b141cd87b31806171c2f3407b80f6053204ecb6d1fd616f478689bc80f729cc0ff807b013a426470b8bb10b3a26342a98103066a05c2081ce1703fe426425385970f1a0b0204ec09d00f629cc08182a102762624803879b03fe0b6430c81a90b9628442028ace82771e6c0cf8ec482070a8404e807b14e607fc3cd81031d8a239c4a98feb1476172c2df861911662952081c1ff053601ec16d8f7a813b01ec53981ff0f36116c234800b013a04ec4d98be3140a1f5421b83651eda0fd47f5895915760e2c0f582210352)) (q (ReplayFast.packedGroup 6 0xce4517803114ce06341dc901d1a9607f4378806706621cd45be83dd0b7a172c07b849f146d019e80e900b07720d8c42280a9044e0d1c55d844b08b632441d64019809628bc533801912fa1bc408b8f0f09a2019a00cc04b145e079c5338069003201e2046c84505b101e60e78a6680d31bc439a841d05ee017e4a883fb0f7100661b286e514ce1bc41ba857f00620a6c16d80b904ea086c02f80af000e03bc30081a9083e0d1c0458abb111e0234225845b043e049444b815702b2081400c853d01b601a4431887480bf02e413a829b0019012e51781e70afe00c4533804b00be00cc4bd405f8062299c2bf86f1006601e4055895912a22aec4478add015a017c6dd89e51dd63d0c7ef8ef908be292c5a640ad8c0206a420f844b1dee362425a8eeb1fbe0cbc5a6817f02ae056400c832a81573c2c2e587b913d23c347084079841e2df42de80758b960bc202fc36b07c61b944e5804303360fdc03b8039826e14ea019c6f1002200cc10987b919a625644a8872d0e662c445cb8add15da0e0478b8ef906b200e401089070c020362025c6f105720f243dc805f0096000c4bd405f92b22c446dd805f1d5e27ca02fc9e311be27e2025c05f00ea1bc415c87b912a20bdc021804a80eb1bc415c87b912a22b744ac8abb0c02107c155844b1b120ff47758ef708262e3202fc6f105721ee44a88add12b22c4455d8351000a3bac576834f13c5012e37882b90f72254417b804b098608240378167026a350c09140538de204444f3404f8cfa19fc1f087968087070410440318016010c0298c930062047c02f817d00ea0ce424583cf082201e44c68101064602b45d2804f011501e6018811f00a6324c03a848b08220f3c0218b5f04420c6404580ab00f200c45af80530252110c4f98a6700a600c40948431143a13b410c804300ea088408f8c93091610441e78319011602ac3ab805f02fa32fc45d88c115ae2afc33d88d10106145c3048b6705d2146c51f410187563e141d440798c3219ea03ac031023e014c02f807900e902961f4849080f3324c0be89da80eb00c408f80531926017c0be812909da010c4c68b5f09b60ad403a83110c3237a4699867b020a022c2a6856702420c642938ce717c101d6018811f0086017c029898d16be136c094844314ce324c0be84ed00f201d408089f3008a2932051ca670cfe403c351405f94ce014c01881290086047c22d81b10802123c1f884bb0972017c05181510c32013a02fc11f131a017c18b8679014a048a02fc98d023e017c30c8de90cf60414052812080bf10c4221843d131a047c253805f080629342e28b0880bf01d44c6860d00bd04a6021805300620534649811f09ae04a420a86670ff10536018811f00a6123c0e9804309ba324c652807902a2028e18b80a280f3263401881d31a66010e0058053192600c408f804303620ef42458393079e05f44c6841100f2053426380ad02a20c4438c812b0a9a05ea056c0530c3202b20a6c0530062047c4c68c93194a06c40be8150815b00c408f8053036202b404188d0815b00c408f80531926122c33181b102fa1c0c28b828f2089021e0ad87f68087014c6498031023e010c0be8087029a02b420a83cb08862aac0add005059902b60298031023e324c021817d010e02b41f083cb0e06145c2218c51194a198c19f8b12815b05340298031023e324c021817d010e2f84056861d07960b34555414d80a600c408f8c93008605f404384ed015a18340a688d90829053608f84110cce09ea056cc510795021e02980430062324c08f8a67015a021c20b40ad9926047c1f080ad07fe10c450e8a090786056c1ad8311054227cc395898a815b32940ad8074810f00c4021805300f2324c08f8be1015a021c50440ad862218645dc82cc810f299c02980310086324c08f8be107d610445af815b01060fa4468808b0a7615840bd407980a6324c018811f09da0dea021c053192600c408f84b7194a01e402183ca80f3014c6498031023e12dc65284bf091e299c0bb8079015a054c24d8d87010e056c0a640ad8062047c0298c93096e02b20bbc0310786014c649811f096e329425e84bf07e2123c2008a2108b6129c533831707d61fe4222805f00e9056e5268045070902b6652826280bf29342dd8a1d0572041c04689bd13da0c6c20580d51176230c2e28adb15a6223451b846f215a158c056817b00be17cc0ad8177036505f634d83b2809f013c5d840538016014a094c4d709aa06fc61a40538542014c018811f037605f424583df0b9229342e88129147d05f60be8052837700c408f81bb02fa10541448ba5141217240b18a4c85131d5c1f480cd141106ee018848f023e028c0bec31713b5047600d89f28147356c5d8405394e62634150803116be06ec029811f02fa04745048339077a02fc26d83630bba3f6418a80f50116028c0a7411d82fa06ec0188b5f00a6047c144811d077a142426b428994ce083c378803116be1cd408f84231a7217cc33a831714120c74131c86f1499047608e89e282fb014c0be80308377014c0dd898c83c7072c03184d8837700c40be8b5f023e06ec20a8a09077a122c110878f063e023c0ca876b188906ee5af811f0822347c26d83bd141105f60d88a0880a729cc150805303762634533803102fa078c0188b5f071e047c4f9816304f2) (q (ReplayFast.packedGroup 6 0x1cc021800900f628bc5af806914ce08640058a73073237f400083bd004a28fc2e28a4d0c32029c6b58675116610ca012cdfd05420c2c321843114b20c6c4608abf0b76293405b8c370c321cac19284031bb21e5462240018086000451f85c50b7e0b5c526400187320a8453380690842282469a88c1157e394c45a88bb1aca0d4c0218dfd043200240168001149a02dc2b5872b143a27542328dc100d500061cc82a114ce01a42108d3511822afc72988c311760d4c02180d500da1cac39b809b0002025450e400194ce1cdc6b28ad306a6086400487c9183a11cc72a849d00ca0a9434c8001004901b653382a100d210842dd8a5901aa0e6469a88c1157e394c45a88bb1aca2b4c1a980431bfa2d7c10c800913aa11946e084e7093a2874218809500da23441ed824b175a39146a240959bfa2fca016ca67014600b439580b68087010c4f94079813a26e2021c0690842299c10c80090f360e642e5804280d327cc0048a6700d201ce3de82a108461bc447d4069801201ec1508069145e01cc4c68a73087a38742508bb080e7002403d82a100d228bc19a8a73087a11146fe848300da2934250813a80db37f42e28a3f192e157c09587d10ff101a680d80090f36299c7f58959162232140308a73143a01a45048e5d0ee901a653380090f363fac4ac8b111a6a170c190401f85f6007c1624061801201ec517400980d20022026c43b09fe0b8a022c1c3006310ec29d401f838617ac0b540138d360f7c1f684168013007c009800903b62632009c0690025005e0ae83f28027011400f80090062299c150801313e61bc400882130f7225644a88b1115ba005c3008de4802f263410986f100221ee44ac8b111e5e2874510813280270a8453386f1008a09cc00f8009002625ec66683cb002204440d887b900c625645888f2f12fe1b94261836b0492082404a8135011e01bc0e3800d00da05c2009c2a114ce1bc4018804500120ef415c87b912b225445888add002618044f982131bc9004e4f98a67008a0a843788009077a0ae43dc89591622084c7978d5f003e018c2538a090152004c2668a1d03da293403b807d00f2005c010c1c30a75004e53382a1006201143788009077a0ae43dc801f00c62824054821312b22c4449a837906fa3cbc4a78ad31abe25445cb807300261aa405580210be617f4030882b1a9d004e53380450542084c37887b912b22c441be8f2f003e00240318893129e2b4c13984a70e56013426c83291a3e20ac13f81d502e628fc0b0824f0026010423e8060809b007c00480631442123c1f884bd009a01bc29c80fc80e70f846af8063143a1b945108073082e029426c81eb1a3e04340cc8e3281572b745cb89cc8153084c4ac8893129e2b5c378851d03e902561fb83f5026e081a043c3e10d1e0b7436b4061975a400c47c4045808a29cc00f80091bf2324c161405f80c60872026c01f0012018c5108401091e347c0378144805b293405489f280530f0c7148d5f070e2dc41c68367021600a4016811902e2059c2f28c88803f00c484580312036018400d808714ce1cd415086f104e6007c004804d0686109c32f805e810f0a841398061003e0f84004803114e6006c6fc8c93155631442218ead010e2ae40648be1083210041f886510ae20f6c227826a80c327cc0308a6705421bc404a40738dca12aa030c03120360184210801f00120e646498df914ce0f8401882a104e6170c52680730e561fd455c868f01060b740d884010832172c06581310a2228fa039cc9307c216f42e58a59147e3c342b8839b0a2228247598353001a171c232844f09be1b7c75f82dd157101860048df9192610f40398045949a170c018401f8062173c4c68a670062018400f82a10b96083c5be8a40803f007c030801b00120f0c12082f50f2a28e200fc0610062299c00f846d054229cc39a84231785007e15089f300c214540838031008a170c00f8a3f042e293200fc0310b96007a022c273001237e40188a671abe10f402281b1077a135a030c061001600240188a67009a0a8410780ab14e602b639a84270c02220473040ab9bf2110c0648a091bf2324c555872b08860f0c676832909aa0bfc247404d80120f0c6af8e29071a3d2c026829280c3299c0188061054227cc107879d0dc614642108042803f10845048a6704320d4c757801f0eaa22ec460898b15a6214c39781f118da060c1ea40618012357c005803114ce1b8c4f9804503620ef4030809586ba29ca030cdf9087a135a022ca0900c201146fc8c93087a2934039d0990ff10186371867f043224d42e185bd141221a44e38a4f14b6094c34d85710b5a228445d892518da3abc1688dd4809f357c1e38df9087a135c1a4824680871ee42e1802280330dcc12240178a7604dc021807302dd002600582a10062173c0188a67145e0024198820f003206a420d86f10b96170c24988a511ca23a4058888911622e5c49080170a86394c28f886100c202542fb85db02b1006600c803102aa079a004ca2f0032324c0188a6709920e5400489890de202ac4c6900b059e2824787895912a22aec5cb9009143a0d94106804f03fa41ec35240aba1320232004ca2f001200c2054c045141101e616e826c8087010c2264019803201a62e7803080330a8400c8a72809709fc74484ac80332634025801906c6) (ReplayFast.packedGroup 6 0xe601185bd14b6009452040338b96008a00fc007004600240008a67003e279c2de8a270ae222cc2cc854f00661bc401c8989108237d422a4039916615c42cc854f00121e6c0028023000201142238aa10bca283c1728365196a0202019c9e7004600044db8b59187a075c1c485cb06ce0b4c5114025804600243cd8103004a287200fc0070002076c4f94005806a007c1ca8023000200240298004800f406c0114005803e0ac400f8045000e008c004879b006a0e54533803300ce19fc37182a10f7200e44a7895912a2263456b8b3715762b7403283ff201600142de89ed0f6e03e473a806b0a16116c67886c280cf00cc00f804514ce001c0118035072a00043da82a10de200e44c6806700de01d2035c0090f7a008c42d8baf13da18dc2b88d3e80cb008c0048a671c763bac8548fdc800f00d400f839500460004004800700a71f84089909900f637d470a4007804600243cd8035003e0e540008a67008a001c3718065054228bc7f584970cde253c4ac85f30bfe224c04689e30ade1d64029406594ce001c371801f008a00243cd8035072a00043968733054228bc7f5894f12b225444498add0006014c4f18845011a17cc21d81c312d614ec20389f906ca0a6c122806c80a72b5c0048b3704a2008c53384691b8e30cc6e183550c7500ce00f8a2e800f002400f804500461e6c5338035072a000415086f1145e1ee44a78b37000e125c33785f3011a278c2348659175d001e011801f054228bc004804514ce1e6c37887b91aea00d41ca8001007200cc02989e313f2211416783650536001c036405394ce1ccc39680090f36008c37887b912b2224c4a78b3715a6254423483af0c72391c462890108b2093c186835f1c12080a022c00900f628c200fc01f0073173c011401780c606dc0e38d1f1116022c108801701d9007e022801f0012000403180350046014c01c898480a70004055801f931a0a84049801f14ce008c0008063094e02b450485bd00ca00fc4a78ad71b8e142c02983c316760202029cd5f0002018c011800913da27942b881dd00d6172c3c18efb13d213e402940ad80121e8c5338feb0152282201cc03912ee0eec17c81748073263c004879b0002018c53382af12f63fac05a897f08fe079401c81b7038e347c04581cd04221e343ef82010a7502ae011800905f2017a022c093131a426400080631abe05c402285531882166c3c682ac808b426427780fe8073011401c401f931a01bc04980011abe018c01180090b9628fc00f8a58812700d4526406f8b7a008a029c115001a300c09a858700de071c0b340358b86008e0118a4d006a014c0e58a6705421bc4004802303fe000404987e10f7a29b4023811d014702cc0f6409394e634c4029800100c637f422283e71746054c43740538046293469880230036299c15086f100a600245368951047627ca029c2a100460fbc53386f100121e6c3dc8959162200d45af800101aa0b0465181f3141100d60f38023804600d400084ca806b002401a82a114ce1bc401180ab00a6028c030c79b0f722a7c0e840538012299c378879b00c2024c02987b9074e0ff44ac89510e5a2aec56e8e3b160e3bdc53386f100121e6c5a68c0703422ffa049c00900c2299c378879b00022c2c16c8239203a3fac1d383fd12b225443968abb15ba3bdc04982df1c762c1c2098b4c81570a8401a8009131a1e6c5338feb12b22aec4a88add0de2028c20f8c2d1e860ff477b8e251c763b6a051c023145d024e004879b14ce3fac4a88add07fe3d0c4a78b3715a600044fd82e5149211bc4628c9480c3000453383ff083e0b64029403580c2008e00080a300c6008c5af826503ba076c150800914ce1bc401a8a6d12b22c440498a1d072e3cba051c0a30002008c0ed8b5f0542299c0f982c113e5028e00480350542299c37880010046076c536895905562c444f984251d5d00d6000803480db16dc006403594e613b40554023854209cc000800914ce1bc401180a30126052c056803505c20abc536894f12a22cdc5cb8add059e09d416c82d50b0a16642f98617212a1cac26f800d062601b41b48b6703fa0aca036ca1d00121e6c000820504da116c0364093812627ca056c02313e502ae6fe86191d5a0e92049c0010949008e1508a670de200243cd857f0002084c0518a6d12b225445888add1e5e02ac13280630396052c28c8a1d0046024c0e4403980ee00e40b540ab84261bc421283fd07020de477b8f4306ae0d32051c001029629cc27684a0813b03c46a6409b8136129471889e48137107c0e2406d8eae0eba035cd2508a216ba034c08b04220fca014c8a9036a31a41918434800301b41cc800914ce00042138daa800301a4000806d0036002c1cc806b145e00a404ac15f00e7276c4c6406d80d20004004807b145e006c5398619088637f41644069a0360e64005806900d628bc00487bd14ce1cd400082a10052109c05685cb1ba228fc1a18a0880d70024533841d1b5501a680d800900f628bc53980010036002c1e1824104f21e541b382f504fa1662032c6f11e1d010e2158443054200b601f8a1e804b144459b8ad308e62d3c60e81b908e900064f98a67001201cc000806914ce0864021800900f6263451784fb11822afc2e88a73073228fc6fe8e1d016e170430c872b065a2962000ca670012)))) (q (q (ReplayFast.packedGroup 6 0xac40034019803229ca035c1e901b500e6132810d007100665048093000e0d4c00c806b03fa01ec211807919961b845538965013200d203dc1fd02e6027c5988471084a0e8c2f98fcc80d70444035803500f329b44ac8b11031e0a82035c1110f7a046401c842500f601e401a8a6d1fd2254406880c515ba0b544b58ef71dd2039c3038b310e12076201ad073054100660038353012616f407f81fd0032108c1d181af14b100660fe85e31abe16f41a98173013e018c03b8b3108ae01ac20680350a76285400c800c806b027c0b98b31033200d42cc800d0102021207fc111211502b605680ff01cd02163d980f31a82115c08d8439010a066a035c3a30be622cc035409394e6024c003812b03fa28242118ccb154e2a644c6896512a217447878a3f0dc20262095c1110295031e3ef815a812700c40a5407b815a02d4370872b074d00c60aa8035012602c429d8a890291001e00389f302820d8c03d81d7030204ac1dc8387203a05ec04b8b3103aa0704372831f018e00c20ebc11907be15cc26741c183aa166c18f80e682bf039c29d8093016901ee1b1815f030204ac1dc8d4b203a144c04b8b3103aa077403d85988303052c0afc1550222044c0e0815f02f62cc40ea895b0e3a06020a0c00713e60a641b181d702563d2c622896d0856021404b8b3103aa07940a081e083cb04ac2f781e1801a03c45ae41dd8f6a046436d86d504d21c8c21a41d78046052a000ce4d000107562468000800b001417741d184de00020e7c3cd000107361218000839343e400041c59fee00020e1c36100010706151800081cb039400041bf86fe00020ddc2ed000106d6175800083670a7400040c1818200020d4c3050001068e18480008343068c000419b858e000204fc09f000106662d38000831b3f0c0004183842a00020bfcdef000105ee3448000811302240004177856e00020bac229000105ce2ec800082df175c000416b8d0600020b3c3010001026604c800082cb3ec4000415f873a00020aec00504ad056e1df800082b30f040004157861e00020aacd3b000105461a28000829b243c000405b80b600020a4c501000105161db8000827700144cd413594fe0002061c0c3000104ce11b80008263227c000412b8e9a0002094cc730001049650d800082472cbc0004121964a000208cce570001045e49f8000822b388c00041138df20002088cc4f0001043681f80008217203c0004105845e0002081c0050d7d0406728800081ff095400040eb81d6000207ecf7f000103e6594800081ef430400040e79896000206dd05d00010366353800081ab088c00040d3971e0002064cd91000102e676b8000816f2d5400040b58d6e0002059cc49000102c60a48000815f1cfc00040ad8d6a0002055c6ab000102a61128000814f08fc000409784560002049c0e7000102363a2800081031abc000407b8d5a000203cc503000101d6358800080e31acc000406f8d160002035ca810001017627b8000809335ac68f402f84ee10d436f4021823e0f7c1c94007800e29ca00fc0011cae1adc0658c4a800f27cc024801f0042008c504800107c2395c3d082a120e628bc787895912a22aec56e86cb083a0e7c003865d21aa181c39c80d2804721e40004021800227cc02486a700ba008c150401f800227cc00f8049131a00bc0108879064e01ac5048001084e21e43cd8071054101ae16a8265066a07bc459867b0cea3d9404284328043000401085cb10f227f2010c0670b7a01ac517879b08d210742ea8a590f720084839406b8b7a26f4010868080cf000472b8a1b18920f1411a8066805f0004024879b13e6007c4c686a700ba01ac504802f013601bc038d0730f72374c517406f936e025c4da402f80da128c017406d908a0022035c0010d12395c50d8c49078a019e6808854809300044f9801f1cae01241f0898d078601947508371047e08ac4338b3107061e5a032c0531412000418287a1009a10ac150907315422872029c0011c52219a024c00113e6007c4c683050786014c75082d51a9a08fc115886708560e0c644800d196a0122029c9f3003e263450480010f360c1402683ff1c5210ac1508cad12d225944a985cb0f720af4508404d90ce0002022c0010f7a38a413281cb06fe05ac0928045081225fa022c001198e04d4593403b8002395c35b8aaf1896032c7ac844880732d7c031826502d62c2c0ee8cbb007619ca01ac0011cae34ec37c802880670f7c1f5860b0ae6097a010c0210001008e839839f145d008637c82a31cf5007e4f9800110f22ec2003c00700010026000823105d60dfc00682911fee0134010400786ca1b94599838a800b1a5c000c001004600243cd8a67000a01ec0ff85cf083e263465685cb12ca254c037800702ca3fac03c40079412002403d80050946008a000c093145e007c0038a67000a00040198045006a0a2c01c4035806600d428b80230b7a00140048a670a5a11ac52d403580121e6c002803514ce167c73a8e5d0a2a0b0428c8070808b001c00f803314ce001400082f300730b04150403380020abc4f9402581420ef478680f906823d6c779401f945e2824002801f054200243cd802314ce3fac4a7821312a22b744ac8b111dbe0004160842d000e041c2de80a900663f4401c82bf14b2029c0008571004a166451c81e10a75) (ReplayFast.packedGroup 6 0xa2002c7b30232044c2888b530229000e00280070022005400181cf1bfa0aea00ac005002202dc05c40038576000c00a800680231ed402d85730c221bb40ab836f0061001e0038005000600ac012802300ce144c0088ab90006019c00883e10066039c2cd8ed90aea03e4046801e8067016c08c85730c22396c0ab81a3006307140064011823202bc06540078022001c002879b0062186406880fd0066144c0128fcd0b2e06fc51784371c2e0a845f18ec511c628fc50e85bf03722802019c12f000900c601580310b9616f40ae40318056004415890188057001402d81190f6615c408480f7004a09345954025857600460028003002237e40128b5f004f00ec0e74025800a00441f08025004e37e402d81190056144c018808d015e14ec2b986110b2a02ac36d844f006500c6002805b02321fd47e080cb156d00ae002805d022604a40618ed8804f00146fc83e1000e016c001811900b20494059804f0a26045c36d807f0daa1594191818905ba123c045853b081e105a012c005002237e402d81190212009404680af0a7618444594025800e001402d81190fea3f043fb86230a760b7404181f70e51004600280111bfa0b540e740118eea01ac0058005006a00443cd800700b6000c2bf81190ae204241a8802508da0c843dc894f12b22c4457b89b302d226d2012c4430099004600284a707a210c403e80050022009c5f940118ae203dc0084007800a02c40038119000a02d415d4007800a001c08c80b5027a0a540bf812b02aa00d4012802b08162872015c9730f72253c4ac8b111c6e2edc504819f143900960b386230c2205fc02d84ed011204640bb800301ca2cc4008800d01de081429d8d1f11161304262819101da065c165401182321ecc31e4007823202d44f94005800e0ac4008802b000a000c1de81b1004a008408f8b5f0106136c07381ef0062030405f403180060ef40244025804a00460038011056100be1308122802300140288031000e00bc0088a7280eb112408980868023000c5af811f12e6108c03a8a0900220a8451f805f117616fc5698a5909020c5c06e8ef502c501d60aa81110e5607f471b8aa712ca01d42f98d490fd501d60018b5f023e04d420186750f1a123c20880a5011500c60038051000a0dd415d811900060f8401886e5023e2d7c5108083082e0294208853b0116185c0fd405180f629cc0178051000e0044211807500ba055408890650e5607f43f68aeb1c6d024e0088eab1995014601780051442001c00884230016014403ac0350f722564588805f941234d4150405187c204640aa811302222d4c288816502de1e5407f402f805e29ca018c5730742031c07b800c805f001c1ba80050576000c0178051023e2d7c01d8105006100ee1f5860b0ce900c60188a3f000616fc52c848101e60b540c1803a80a3017c1ff840d084a287425383e10232130c028405f8542004401880350f72253c4a88add12b22c446b28ef900be25cc5db8011143a2a84173405f894e0f8408c83d10dca2884216822d00a301f40bb80988067046436d88870da900c6089811100ea15cc0b2402f87c2000c08c83c7024a02cc0cc810f015a0a7c14b857307be0144130825d0f2e123c0458af9001a02f405d840f03390016002807a8057000c02c81c2803305ec80e400594e60064003800508461ef43cd8003077a1ed4012809d16be00ac017872b18520e9c4af86e1166e07e4006402f80062d7c01583bd013a1ed40aa803514da256458882a1001a32141338fa1143900960018015804a1dd2002c0050e5600640018025000e046400a8039084a0e9c01a805d029205d200ac0a105f2017c21283a70b7a00d400a89bc800b0064001802502aa00d4289811902ee0bcc00383bd14da25644a88b1115ba2c8c002809d012600ba002c2f9019e017a001c0330062027c0028003145e03540018a2f1bf2016c4538393016d035604f898d01aa02342e68031013e37e401981b10106017476c40d582aa1732002c0330062027c4c687b50232001406a808d015e046a06ac03301aa027a07fc6e505ba10a47e5409f931a001c0018a2f01fe173c01980310362047c041809f17620a1c08640ff800e000c51780310066173c0108105013d00c607f80308257016c84c843d0ff5046e29d85730466055c14689e681ab27cc05cc05b036605440ea40b180b602c406a836d04ce05cc13b8b510dd902c608c817f02ee1ed4598800d06de055a018c98d000e00c453984230232027c39583a70b822ec4370802914b1027e0aa8bb0806300c45d8402f8f6a046400681a104ce00ba049c0b903fa3cba019c11b07c202c408c812b00b6024c30c898d1c0a3294453808d015e05040018a2f1ec610f429d83eb0066105c4708193013d050602d8e05114e0f8408c8005039228bc1468032800b016c6fc89f30886001209ecdf9011102d60bf8177016904ae0588a728237006407fc093131a03445d840db80b60bf2068c155029204a4062c0af0a7502d64c481b5037a0032058c7e1000e00640588093025628240a581fd199622ec569811902260c0c03940b18256024c00c814b0226052403a409f817a04f204ccb31013101d60cc8119020a01d4073831f05ba0a040434099943a300c372879681272a240a68bde810b02d4058853a8033001c00c82b080f7)) (q (ReplayFast.packedGroup 6 0xa82000c009131a00440ff81a5000e000c00087a314e60a8420f86eb159e118c06c8a1c8013000c003898d0012004414681ff001629cc150841d069606b404a4011800a28ba005ce1700b642641c587fb006202042cd4009800a079c0368007800a0aea000c9890001001600280330036008c0028007076a074404e80c1012e09f2003c009002a001400583c30022004c0038a0a8027000c008800b000a010c026401180160014032801a801700240088017001d001e22180071e9a034c0064009801200140058013088629ca009c04d0009002e0048005002e29cc06d801a8013282400182a10012002c0088005147a0f0c3de8f0f03b625442138add1ba225ac39585f30c0a29340e8810b012e3f32005c05300090026504800300120a84785895115ba2564449894f15a6004437580230f7a03343ad87590016109c6e8896b1dee15147d98901006e004c00182530f46260c06f803d06660384426400b80060a8401f8a1d01b20012004c00305423c2c4a88add12b2224c4a78d650dd6008c3de8005002238a40e58a0904a6002401f8021008a002c00e8a108043006c002401380723bf461983f90309002e1b28265090a06fc0188c0880130014714837500120472002c003004600440028033006a0284382801300062d7c1de82210042047c008805b0016009c1e7802b00521aea009c0030026004428a811f036200bc0124013823e2d7c00887e1002626fc13283b0806b008c0028014805f0c5c34d85af0f1a05f200ac003023e004428a8a3f0542282400180cd0eae16fc52c83170d360a142d7400f800614545898499002900160118033000a004451f8a730b7e171452c802f1499001601982a10046000c5af81070dd609cc008803513e6082c2118a6d074e25644a887310e722c4456e8c65070225ac1ab83590be6017c002825901ae315c1de842f001e053c76a81708073000c129847906660104141403580061ef4375879d002200d44f9842514da0e9c4a7895912a22b5c59b8b1115ba3bdc4b58a3f1e3204ec0818919075e200c28681870c7d00d600187bd0fc22d7c37584a713e629b401c8a4d008e028a019c011029500be6fe8153039d009652085bf14b5008e008908a802f2f7c008c035002e00bc008864304c5004601a80170022008c1314011802200d400b8003004a07341c28a090542293450e8253054d00be80d898d002e38ba011c0111bfa016c18b817d1ab6123a00bc0111bfa002c02d8149018a0c42000c17f016a06d40dd8000802329cc01d8017007600bc008401396be02841de81b1017e0ce4010822103e606540478d1f01f6008a008c0110026098a008c003002200d402e81310292063401980030f3a27cc150817514b2109437580bf0416282402f80cd06a611dc12988bb01260ccc18380e90b46038a017c03b0f7a00440248263006a00443218a4d005e0472024c00313e60a8421286eb14da254456e9025021900ee01d8e1c802700d408f83171ab6123c009817d063e14ec2af80470ce100ee0a68072806715c40938149023e0c5c34d8d5b0a76123c20240178352006a008c03b00a629cc01a81cb094e00440198017023e114c4f94017800600cc15086eb002e27ca019ca4d04ca0432008c003006a00ec15086eb0396129c0198011077a29344f981ed1e160ca468f8959034e03d444989a68023282401a803b00660a8411e800300c629244f98011149900ee01a898d0b92293402e82651d7e276a01ac5c3006900ce6af8063006500d6526814d0ee900ce02e818d02ca01dc22b857503060212018c57502b100ae037853a80531c640754023828603d419b401fa03a077c07880f8800b0a846428a1c8007000c00289be802f09645364005802e001400f81450051005624a8a4c800b000c0f380051122008a005c05b011a35ca002c01f002a00140058e05022604a4018848f07e2074c2b1802b20d2045405b860d027100ae0188e0507c2046403a86d70a760f9412d400b804a04f470283e100b6000c08c81250056045c5d280310802123c6978033001603ac057853b0c1a0fac3fc84b7020200342bd906b02ad00ce099807f00aa051a018ce0507c2016c20b80830065002e05480c8800b000c00589bf000a00a60018262804b37f402d8445087a1fe200ac025003e00a400a803114e6282401184251cee16ec45d8ad3023229642e28a3f02260c0a018c015005229cc00187bd149a00be5e48a08805300a400a802f0016000c00f8031137e29cc08980030232108c5268a0900be22ec569830310dd00ce1f5853a8063007c0e5811f006219d403181cb023e104409f8d1f091e078a018c119087e110408284890a760b741408074805f000c0f3802f0016000c4f98031112227fc52789bb146a063c37a84b08063282401789f3004629cc031803514da253c4ac8ad31aca2cdc588818b002100be00181e7057200bc4f98a73000629343de893505422824105807900ae0cf42dd896f0126296406e8120805f27cc53981131412000c5268063002210342398b390b76162c52c862f1579005e0018e1c8023129c0b08a1d105607b400b8011020900ae1f083e9005d001e1e180a705e9001600380048053000c0f340258006006a011c0031499007e0018bd6802b000c08e4011826e05b40e381b7111601a2003c1190226) (q (ReplayFast.packedGroup 3 0xa0c04881aa801729cc0008003000e036400c82a100221bac1cf4005854200440028a730002000c78589591576240c19886eb04e6003c00382d500c23b3420e859d06ee2c2c07e8d9d001a11a41d380e7003e03e44fc872b04e10016000800300220a84003801901b22f8c0058003000a001c06c82a11e16253c3ce800f094a254456e8b370dd60dd404d83af074e25ac77b813a801f172c2de8a3f029a2962005c02d141500260ff8010800300440ff898d0006004400980010836069400540018002406c0038009001d004e80d8094801305ec02e814902d62e240af4001931a00240008011034a106c001800b8696) (ReplayFast.packedGroup 2 0x48003001e001c16a82a104e600046f48619016e03e4086812d0e0a01c2000c011000a002c539800300020a8419886eb000e1e743dc841d12b225441a58abb11262b74783800d14120ee41b1901d067207f4025400d80060cc4375879d0f72256455d8ecd02f2224c06682530d96)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478454 : (runProg 6 (evenMask 217) (s2478454,get4 s2478454 0) p2478454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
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
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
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
  intro h28 h44 h56 h58 h60 h64 h74 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have good : Claims4 f s2478454 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3225,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z866,Z4042,Z866,Z866⟩,Z1501,Z2345⟩,⟨⟨(R u7 Z304 7),Z3439,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z994 u28 28),Z1581,(R u57 Z2493 57)⟩,⟨⟨(R Z540 u67 67),Z3665,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u7 Z1132 7),Z1757,(R (R Z2694 u120 120) u124 124)⟩,⟨⟨(R u7 Z720 7),Z3945,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z1314 u28 28) u58 58),(R u44 Z2119 44),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3261,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z891,Z4064,Z891,Z891⟩,Z1517,Z2371⟩,⟨⟨(R u71 Z365 71),Z3508,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1023,Z1603,(R Z2562 u58 58)⟩,⟨⟨(R Z597 u108 108),Z3762,(R Z597 u108 108),(R Z597 u108 108)⟩,(R u71 Z1172 71),Z1845,(R u101 Z2738 101)⟩,⟨⟨Z761,Z3971,Z761,Z761⟩,Z1373,(R u44 Z2172 44),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨⟨Z160,Z3322,Z160,Z160⟩,⟨Z911,Z4112,Z911,Z911⟩,Z1538,Z2409⟩,⟨⟨(R Z436 u74 74),Z3568,(R Z436 u74 74),(R Z436 u74 74)⟩,(R Z1072 u69 69),Z1639,Z2616⟩,⟨⟨(R Z649 u69 69),Z3823,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1213,(R u37 Z1911 37),Z2786⟩,⟨⟨Z795,Z3993,Z795,Z795⟩,Z1431,(R u60 (R u44 Z2233 44) 60),(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z261,Z3372,Z261,Z261⟩,⟨Z950,Z4151,Z950,Z950⟩,Z1556,(R Z2459 u64 64)⟩,⟨⟨Z499,Z3613,Z499,Z499⟩,Z1106,Z1724,Z2647⟩,⟨⟨Z687,Z3874,Z687,Z687⟩,(R u57 Z1253 57),Z2052,Z2843⟩,⟨⟨(R u1 Z821 1),Z4015,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1477,(R u101 Z2307 101),Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3235 u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,(R (R Z4046 u56 56) u120 120),Z873,Z873⟩,Z1505,Z2351⟩,⟨⟨(R u71 Z330 71),Z3452,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1002,Z1585,(R u121 Z2516 121)⟩,⟨⟨(R u44 Z550 44),Z3675,(R u44 Z550 44),(R u44 Z550 44)⟩,(R u7 Z1141 7),(R Z1763 u97 97),Z2700⟩,⟨⟨(R u71 Z733 71),Z3953,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R Z1338 u74 74) u122 122),(R u44 Z2128 44),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3294,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z897,Z4072,Z897,Z897⟩,Z1525,Z2375⟩,⟨⟨(R u71 Z369 71),Z3515,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1046 u5 5),Z1608,(R Z2567 u58 58)⟩,⟨⟨Z605,Z3778,Z605,Z605⟩,Z1182,(R Z1865 u108 108),Z2748⟩,⟨⟨Z774,(R (R Z3976 u56 56) u120 120),Z774,Z774⟩,Z1388,(R u44 Z2179 44),(R u57 Z3014 57)⟩⟩,⟨⟨⟨Z179,Z3326,Z179,Z179⟩,⟨Z916,Z4134,Z916,Z916⟩,Z1542,Z2418⟩,⟨⟨Z450,Z3574,Z450,Z450⟩,Z1080,Z1645,Z2630⟩,⟨⟨Z656,Z3833,Z656,Z656⟩,Z1225,(R u101 Z1932 101),Z2798⟩,⟨⟨Z799,Z3998,Z799,Z799⟩,(R Z1442 u124 124),(R u60 (R u44 Z2239 44) 60),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3385,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z961,Z4156,Z961,Z961⟩,Z1560,Z2469⟩,⟨⟨Z512,Z3618,Z512,Z512⟩,Z1110,Z1730,(R u60 Z2655 60)⟩,⟨⟨(R Z700 u74 74),Z3879,(R Z700 u74 74),(R Z700 u74 74)⟩,(R u121 Z1271 121),(R (R Z2061 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩,⟨⟨(R u65 Z840 65),Z4022,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1485,(R u101 Z2316 101),(R (R Z3181 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3245,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z878,Z4053,Z878,Z878⟩,Z1509,Z2361⟩,⟨⟨(R u7 Z339 7),Z3469,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1013,Z1590,(R u121 Z2529 121)⟩,⟨⟨(R u44 Z564 44),Z3713,(R u44 Z564 44),(R u44 Z564 44)⟩,(R u7 Z1148 7),Z1799,(R u37 Z2710 37)⟩,⟨⟨(R u71 Z742 71),Z3959,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1355,(R Z2142 u58 58),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3312 u120 120) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z903,Z4077,Z903,Z903⟩,Z1530,Z2379⟩,⟨⟨(R u1 Z389 1),Z3528,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1051,(R Z1630 u64 64),(R Z2588 u122 122)⟩,⟨⟨(R Z625 u5 5),Z3789,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1193,(R Z1870 u108 108),Z2762⟩,⟨⟨Z780,Z3981,Z780,Z780⟩,Z1392,(R Z2218 u108 108),(R u121 Z3038 121)⟩⟩,⟨⟨⟨Z184,Z3333,Z184,Z184⟩,⟨Z924,Z4139,Z924,Z924⟩,Z1546,(R Z2430 u103 103)⟩,⟨⟨Z457,Z3589,Z457,Z457⟩,Z1091,Z1652,Z2639⟩,⟨⟨Z665,Z3859,Z665,Z665⟩,Z1235,(R u101 Z1937 101),(R Z2802 u120 120)⟩,⟨⟨Z803,Z4002,Z803,Z803⟩,Z1447,(R u60 (R u44 Z2243 44) 60),(R u121 Z3136 121)⟩⟩,⟨⟨⟨Z288,Z3397,Z288,Z288⟩,⟨(R Z968 u67 67),Z4161,(R Z968 u67 67),(R Z968 u67 67)⟩,Z1565,(R Z2482 u108 108)⟩,⟨⟨Z522,Z3633,Z522,Z522⟩,Z1121,Z1749,(R u60 Z2662 60)⟩,⟨⟨(R Z704 u74 74),Z3883,(R Z704 u74 74),(R Z704 u74 74)⟩,(R u121 Z1279 121),(R u121 Z2093 121),(R u57 Z2919 57)⟩,⟨⟨(R u65 Z849 65),Z4029,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1493,Z2325,Z3198⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3257,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z882,Z4059,Z882,Z882⟩,Z1513,Z2367⟩,⟨⟨(R u7 Z343 7),Z3500,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1019,Z1595,Z2547⟩,⟨⟨(R Z593 u74 74),Z3753,(R Z593 u74 74),(R Z593 u74 74)⟩,(R u71 Z1165 71),Z1818,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z749 71),Z3963,(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1365 u28 28),(R (R (R Z2167 u74 74) u108 108) u122 122),Z2999⟩⟩,⟨⟨⟨Z153,Z3318,Z153,Z153⟩,⟨Z907,Z4107,Z907,Z907⟩,Z1534,Z2385⟩,⟨⟨(R u65 Z424 65),Z3550,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1060,Z1634,(R Z2593 u122 122)⟩,⟨⟨Z637,Z3810,Z637,Z637⟩,(R Z1205 u56 56),(R u101 Z1901 101),Z2773⟩,⟨⟨Z788,Z3987,Z788,Z788⟩,Z1423,Z2222,(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3339,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R Z940 u3 3),(R (R Z4143 u56 56) u120 120),(R Z940 u3 3),(R Z940 u3 3)⟩,Z1552,(R u44 Z2436 44)⟩,⟨⟨Z462,Z3598,Z462,Z462⟩,Z1102,Z1656,Z2643⟩,⟨⟨Z676,Z3864,Z676,Z676⟩,(R u57 Z1245 57),(R u101 Z1941 101),Z2817⟩,⟨⟨Z811,Z4010,Z811,Z811⟩,Z1470,(R u37 Z2285 37),(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3424,(R Z295 u69 69),(R Z295 u69 69)⟩,Z977,Z1571,(R Z2486 u108 108)⟩,⟨⟨Z529,Z3645,Z529,Z529⟩,Z1125,Z1753,Z2676⟩,⟨⟨(R u7 Z713 7),Z3941,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1310 u28 28) u58 58),(R u121 Z2106 121),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z856 65),Z4034,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1497,Z2335,(R Z3207 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3232 u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z868,Z4043,Z868,Z868⟩,Z1502,Z2346⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3443,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R Z995 u28 28),Z1582,(R u57 Z2497 57)⟩,⟨⟨(R Z541 u67 67),Z3666,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u7 Z1135 7),Z1758,(R (R Z2695 u120 120) u124 124)⟩,⟨⟨(R u7 Z722 7),Z3948,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1319,(R u44 Z2121 44),(R u121 Z2935 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3262,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z892,Z4067,Z892,Z892⟩,Z1518,Z2372⟩,⟨⟨(R u71 Z366 71),Z3509,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1025,Z1604,(R Z2563 u58 58)⟩,⟨⟨(R (R Z598 u74 74) u108 108),Z3763,(R (R Z598 u74 74) u108 108),(R (R Z598 u74 74) u108 108)⟩,(R u71 Z1174 71),Z1847,(R u101 Z2740 101)⟩,⟨⟨Z768,Z3972,Z768,Z768⟩,Z1375,(R u44 Z2174 44),(R u57 Z3010 57)⟩⟩,⟨⟨⟨Z161,Z3323,Z161,Z161⟩,⟨Z912,Z4113,Z912,Z912⟩,Z1539,Z2411⟩,⟨⟨Z443,Z3569,Z443,Z443⟩,(R Z1073 u69 69),Z1641,Z2618⟩,⟨⟨(R Z650 u69 69),Z3824,(R Z650 u69 69),(R Z650 u69 69)⟩,Z1219,(R u37 Z1912 37),Z2788⟩,⟨⟨Z796,Z3994,Z796,Z796⟩,Z1432,(R u60 (R u44 Z2235 44) 60),(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z262,Z3376,Z262,Z262⟩,⟨Z952,Z4152,Z952,Z952⟩,Z1557,Z2463⟩,⟨⟨Z503,Z3614,Z503,Z503⟩,Z1107,Z1726,(R u60 Z2649 60)⟩,⟨⟨Z694,Z3875,Z694,Z694⟩,(R u121 Z1265 121),Z2055,Z2845⟩,⟨⟨(R u1 Z823 1),Z4017,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1478,(R u101 Z2310 101),Z3167⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3236 u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z875,Z4048,Z875,Z875⟩,Z1506,Z2356⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3454,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1004,Z1586,(R u121 Z2519 121)⟩,⟨⟨(R u44 Z553 44),Z3690,(R u44 Z553 44),(R u44 Z553 44)⟩,(R u7 Z1143 7),Z1765,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z736 71),Z3954,(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R Z1339 u74 74) u122 122),(R u44 Z2130 44),(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3300,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z899,Z4073,Z899,Z899⟩,Z1527,Z2376⟩,⟨⟨(R u71 Z370 71),Z3519,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1047 u5 5),Z1614,Z2579⟩,⟨⟨Z609,Z3780,Z609,Z609⟩,Z1183,(R Z1866 u108 108),Z2753⟩,⟨⟨Z775,Z3978,Z775,Z775⟩,Z1389,Z2188,(R u57 Z3015 57)⟩⟩,⟨⟨⟨Z181,Z3327,Z181,Z181⟩,⟨Z917,Z4135,Z917,Z917⟩,Z1543,Z2420⟩,⟨⟨Z452,Z3575,Z452,Z452⟩,Z1083,Z1646,Z2632⟩,⟨⟨Z659,Z3835,Z659,Z659⟩,(R Z1231 u120 120),(R u101 Z1933 101),Z2799⟩,⟨⟨Z800,Z3999,Z800,Z800⟩,(R Z1444 u124 124),(R u60 (R u44 Z2240 44) 60),(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z284,Z3386,Z284,Z284⟩,⟨(R Z964 u67 67),Z4157,(R Z964 u67 67),(R Z964 u67 67)⟩,Z1562,Z2475⟩,⟨⟨(R Z514 u3 3),Z3619,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1112,Z1731,(R u60 Z2656 60)⟩,⟨⟨(R Z701 u74 74),Z3880,(R Z701 u74 74),(R Z701 u74 74)⟩,(R u121 Z1274 121),Z2064,(R (R Z2855 u103 103) u120 120)⟩,⟨⟨(R u65 Z843 65),Z4025,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1487,(R u101 Z2317 101),(R Z3183 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3246,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z879,Z4056,Z879,Z879⟩,Z1510,Z2362⟩,⟨⟨(R u7 Z340 7),Z3477,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1015,Z1591,(R u121 Z2532 121)⟩,⟨⟨(R Z567 u28 28),Z3746,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u7 Z1149 7),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z745 71),Z3960,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1362 u28 28),Z2148,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z3315 u120 120) u124 124),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z904,Z4078,Z904,Z904⟩,Z1531,Z2380⟩,⟨⟨(R u1 Z392 1),Z3530,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1054,(R (R Z1631 u28 28) u64 64),(R Z2589 u122 122)⟩,⟨⟨Z628,Z3792,Z628,Z628⟩,Z1194,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2770⟩,⟨⟨Z783,Z3982,Z783,Z783⟩,Z1393,(R Z2219 u108 108),(R u121 Z3039 121)⟩⟩,⟨⟨⟨Z185,Z3335,Z185,Z185⟩,⟨Z926,Z4140,Z926,Z926⟩,Z1547,(R Z2432 u103 103)⟩,⟨⟨Z458,Z3591,Z458,Z458⟩,Z1097,Z1653,Z2640⟩,⟨⟨Z668,Z3860,Z668,Z668⟩,(R u57 Z1239 57),(R u101 Z1938 101),(R Z2803 u120 120)⟩,⟨⟨Z804,Z4005,Z804,Z804⟩,Z1450,Z2276,(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z290,Z3412,Z290,Z290⟩,⟨Z970,(R (R Z4163 u56 56) u120 120),Z970,Z970⟩,Z1566,(R Z2483 u108 108)⟩,⟨⟨Z523,Z3635,Z523,Z523⟩,Z1122,Z1750,Z2663⟩,⟨⟨Z705,Z3886,Z705,Z705⟩,(R u121 Z1280 121),(R u121 Z2096 121),(R u57 Z2920 57)⟩,⟨⟨(R u65 Z851 65),(R (R Z4030 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1494,Z2329,Z3204⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3258,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z883,Z4060,Z883,Z883⟩,Z1514,Z2368⟩,⟨⟨Z360,Z3501,Z360,Z360⟩,Z1020,Z1597,Z2548⟩,⟨⟨(R (R Z594 u74 74) u108 108),Z3754,(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,(R u71 Z1167 71),(R u44 Z1820 44),(R u101 Z2732 101)⟩,⟨⟨(R u71 Z751 71),Z3964,(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1366 u28 28),(R (R Z2168 u74 74) u122 122),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨⟨Z154,Z3319,Z154,Z154⟩,⟨Z908,Z4108,Z908,Z908⟩,Z1535,Z2388⟩,⟨⟨(R u65 Z427 65),Z3563,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1064,Z1635,Z2594⟩,⟨⟨Z644,Z3811,Z644,Z644⟩,(R Z1206 u56 56),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z2776 u56 56)⟩,⟨⟨Z790,Z3990,Z790,Z790⟩,Z1425,(R u60 (R u44 Z2226 44) 60),Z3105⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3341,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z945,Z4145,Z945,Z945⟩,Z1553,Z2439⟩,⟨⟨Z464,Z3599,Z464,Z464⟩,Z1103,Z1657,Z2644⟩,⟨⟨Z678,Z3866,Z678,Z678⟩,(R u57 Z1248 57),Z1957,Z2824⟩,⟨⟨(R u1 Z814 1),Z4011,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1472,(R u37 Z2291 37),(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3425,(R Z296 u69 69),(R Z296 u69 69)⟩,Z983,Z1572,(R Z2487 u108 108)⟩,⟨⟨Z531,Z3651,Z531,Z531⟩,Z1126,Z1754,Z2677⟩,⟨⟨(R u7 Z714 7),Z3942,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z1311 u28 28) u58 58),(R u121 Z2109 121),(R u57 Z2925 57)⟩,⟨⟨Z859,Z4035,Z859,Z859⟩,Z1498,Z2339,(R Z3209 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z3233 u64 64),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z869,Z4044,Z869,Z869⟩,Z1503,Z2348⟩,⟨⟨(R u71 Z320 71),Z3445,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z996 u28 28),Z1583,(R u57 Z2499 57)⟩,⟨⟨(R Z545 u67 67),Z3668,(R Z545 u67 67),(R Z545 u67 67)⟩,(R u7 Z1137 7),(R Z1760 u97 97),(R (R Z2698 u120 120) u124 124)⟩,⟨⟨(R u7 Z723 7),Z3951,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1336 u122 122),Z2124,(R u121 Z2936 121)⟩⟩,⟨⟨⟨Z61,Z3263,Z61,Z61⟩,⟨Z894,Z4070,Z894,Z894⟩,Z1519,Z2373⟩,⟨⟨(R u71 Z367 71),Z3510,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1028,Z1605,(R Z2565 u58 58)⟩,⟨⟨Z599,Z3775,Z599,Z599⟩,(R u71 Z1175 71),Z1848,(R u101 Z2742 101)⟩,⟨⟨Z770,Z3973,Z770,Z770⟩,Z1381,(R u44 Z2175 44),(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3324,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z913,Z4132,Z913,Z913⟩,Z1540,Z2414⟩,⟨⟨Z446,Z3570,Z446,Z446⟩,(R Z1075 u69 69),Z1642,Z2619⟩,⟨⟨(R Z651 u69 69),Z3825,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1220,(R u37 Z1913 37),Z2796⟩,⟨⟨Z797,(R (R Z3995 u56 56) u120 120),Z797,Z797⟩,Z1434,(R u60 (R u44 Z2237 44) 60),(R u57 Z3116 57)⟩⟩,⟨⟨⟨Z264,Z3382,Z264,Z264⟩,⟨Z954,Z4153,Z954,Z954⟩,Z1558,Z2464⟩,⟨⟨Z505,Z3615,Z505,Z505⟩,Z1108,Z1728,Z2650⟩,⟨⟨Z698,Z3876,Z698,Z698⟩,(R u121 Z1268 121),(R (R Z2058 u103 103) u120 120),Z2847⟩,⟨⟨(R u1 Z828 1),Z4018,(R u1 Z828 1),(R u1 Z828 1)⟩,Z1479,(R u101 Z2311 101),(R (R Z3179 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3237,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z876,Z4049,Z876,Z876⟩,Z1507,Z2358⟩,⟨⟨Z334,Z3456,Z334,Z334⟩,Z1007,Z1588,(R u121 Z2523 121)⟩,⟨⟨(R u44 Z555 44),Z3708,(R u44 Z555 44),(R u44 Z555 44)⟩,(R u7 Z1145 7),Z1773,(R u37 Z2706 37)⟩,⟨⟨(R u71 Z739 71),(R (R Z3956 u56 56) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1340 u74 74) u122 122),(R u44 Z2132 44),(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3306,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z901,Z4074,Z901,Z901⟩,Z1528,Z2377⟩,⟨⟨Z386,Z3524,Z386,Z386⟩,(R Z1049 u5 5),(R (R Z1628 u28 28) u64 64),Z2583⟩,⟨⟨(R Z620 u5 5),Z3783,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1184,(R Z1868 u108 108),Z2758⟩,⟨⟨Z777,Z3979,Z777,Z777⟩,Z1390,Z2207,(R u121 Z3036 121)⟩⟩,⟨⟨⟨Z182,Z3328,Z182,Z182⟩,⟨Z919,(R (R Z4136 u56 56) u120 120),Z919,Z919⟩,Z1544,Z2424⟩,⟨⟨Z454,Z3577,Z454,Z454⟩,Z1087,Z1650,Z2633⟩,⟨⟨Z661,Z3854,Z661,Z661⟩,(R Z1232 u120 120),(R u101 Z1934 101),(R Z2800 u120 120)⟩,⟨⟨Z801,Z4000,Z801,Z801⟩,(R Z1445 u124 124),(R u44 Z2241 44),(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z285,Z3388,Z285,Z285⟩,⟨(R Z966 u67 67),(R (R Z4158 u56 56) u120 120),(R Z966 u67 67),(R Z966 u67 67)⟩,Z1563,Z2476⟩,⟨⟨(R Z515 u3 3),Z3620,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1115,Z1732,Z2657⟩,⟨⟨Z702,Z3881,Z702,Z702⟩,(R u121 Z1276 121),(R u57 Z2070 57),(R (R Z2856 u103 103) u120 120)⟩,⟨⟨(R u65 Z845 65),Z4026,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1489,(R u101 Z2320 101),(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3247,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z880,Z4057,Z880,Z880⟩,Z1511,Z2365⟩,⟨⟨(R u7 Z341 7),Z3479,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1017,Z1592,(R Z2537 u97 97)⟩,⟨⟨Z577,Z3750,Z577,Z577⟩,(R u71 Z1161 71),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u37 Z2714 37)⟩,⟨⟨(R u71 Z746 71),Z3961,(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1363 u28 28),(R (R Z2164 u108 108) u122 122),(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z141,(R (R Z3316 u120 120) u124 124),Z141,Z141⟩,⟨Z905,Z4105,Z905,Z905⟩,Z1532,Z2381⟩,⟨⟨(R u1 Z396 1),Z3531,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1056,(R (R Z1632 u28 28) u64 64),(R Z2591 u122 122)⟩,⟨⟨Z631,Z3793,Z631,Z631⟩,Z1196,(R u101 Z1891 101),Z2771⟩,⟨⟨Z785,Z3983,Z785,Z785⟩,Z1421,(R Z2220 u108 108),(R u121 Z3040 121)⟩⟩,⟨⟨⟨Z186,Z3336,Z186,Z186⟩,⟨Z932,Z4141,Z932,Z932⟩,Z1550,(R Z2434 u103 103)⟩,⟨⟨Z459,Z3593,Z459,Z459⟩,Z1098,Z1654,Z2641⟩,⟨⟨Z673,Z3861,Z673,Z673⟩,(R u57 Z1242 57),(R u101 Z1939 101),(R Z2805 u120 120)⟩,⟨⟨Z805,Z4008,Z805,Z805⟩,Z1461,(R u37 Z2278 37),(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z291,Z3417,Z291,Z291⟩,⟨Z971,(R (R Z4164 u56 56) u120 120),Z971,Z971⟩,Z1568,(R Z2484 u108 108)⟩,⟨⟨Z525,Z3641,Z525,Z525⟩,Z1123,Z1751,(R u60 Z2667 60)⟩,⟨⟨(R u7 Z707 7),Z3939,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1288,(R u121 Z2100 121),(R u57 Z2922 57)⟩,⟨⟨(R u65 Z853 65),Z4032,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1495,Z2332,(R Z3205 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3259,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z884,(R (R Z4061 u56 56) u120 120),Z884,Z884⟩,Z1515,Z2369⟩,⟨⟨(R u71 Z361 71),Z3505,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1021,Z1598,Z2554⟩,⟨⟨(R (R Z595 u74 74) u108 108),Z3756,(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,(R u71 Z1169 71),Z1822,(R u101 Z2734 101)⟩,⟨⟨Z754,Z3965,Z754,Z754⟩,Z1367,(R (R (R Z2169 u74 74) u108 108) u122 122),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨⟨Z155,Z3320,Z155,Z155⟩,⟨Z909,Z4109,Z909,Z909⟩,Z1536,Z2392⟩,⟨⟨(R u65 Z430 65),Z3564,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1067,Z1637,Z2601⟩,⟨⟨(R Z646 u69 69),Z3813,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1209,Z1905,(R Z2777 u56 56)⟩,⟨⟨Z791,Z3991,Z791,Z791⟩,Z1426,(R u60 (R u44 Z2229 44) 60),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3352,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z947,Z4147,Z947,Z947⟩,Z1554,(R u44 Z2442 44)⟩,⟨⟨Z493,Z3601,Z493,Z493⟩,Z1104,Z1658,Z2645⟩,⟨⟨Z680,Z3868,Z680,Z680⟩,(R u57 Z1250 57),(R (R Z2032 u39 39) u56 56),(R (R Z2829 u39 39) u56 56)⟩,⟨⟨(R u1 Z817 1),Z4012,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1474,(R u37 Z2294 37),(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3427,(R Z297 u69 69),(R Z297 u69 69)⟩,(R Z991 u28 28),Z1577,Z2488⟩,⟨⟨Z535,Z3661,Z535,Z535⟩,Z1127,Z1755,Z2683⟩,⟨⟨(R u7 Z716 7),Z3943,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1312 u28 28) u58 58),(R Z2112 u97 97),(R u57 Z2926 57)⟩,⟨⟨Z864,Z4038,Z864,Z864⟩,Z1499,Z2341,(R Z3210 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3234 u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z871,Z4045,Z871,Z871⟩,Z1504,Z2349⟩,⟨⟨(R u71 Z321 71),Z3449,(R u71 Z321 71),(R u71 Z321 71)⟩,Z999,Z1584,(R u57 Z2503 57)⟩,⟨⟨Z546,Z3670,Z546,Z546⟩,(R u7 Z1139 7),(R Z1761 u97 97),(R (R Z2699 u120 120) u124 124)⟩,⟨⟨(R u7 Z725 7),Z3952,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1337 u74 74) u122 122),Z2126,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3293,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z895,Z4071,Z895,Z895⟩,Z1520,Z2374⟩,⟨⟨(R u71 Z368 71),Z3512,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1032,Z1606,(R Z2566 u58 58)⟩,⟨⟨Z602,Z3776,Z602,Z602⟩,Z1177,Z1857,(R u101 Z2745 101)⟩,⟨⟨Z772,Z3975,Z772,Z772⟩,Z1384,(R u44 Z2177 44),(R u57 Z3012 57)⟩⟩,⟨⟨⟨Z178,Z3325,Z178,Z178⟩,⟨Z914,Z4133,Z914,Z914⟩,Z1541,Z2415⟩,⟨⟨Z447,Z3572,Z447,Z447⟩,Z1076,Z1644,Z2626⟩,⟨⟨Z652,Z3830,Z652,Z652⟩,Z1222,Z1931,Z2797⟩,⟨⟨Z798,Z3997,Z798,Z798⟩,Z1437,(R u44 Z2238 44),(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z267,Z3384,Z267,Z267⟩,⟨Z958,(R (R Z4154 u56 56) u120 120),Z958,Z958⟩,Z1559,Z2465⟩,⟨⟨Z509,Z3616,Z509,Z509⟩,Z1109,Z1729,Z2651⟩,⟨⟨(R Z699 u74 74),Z3877,(R Z699 u74 74),(R Z699 u74 74)⟩,(R u121 Z1270 121),(R (R Z2060 u103 103) u120 120),Z2850⟩,⟨⟨Z833,Z4019,Z833,Z833⟩,Z1481,(R u101 Z2313 101),(R (R Z3180 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3240,Z35,Z35⟩,⟨Z877,Z4050,Z877,Z877⟩,Z1508,Z2359⟩,⟨⟨(R u7 Z336 7),Z3458,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1012,Z1589,(R u121 Z2525 121)⟩,⟨⟨(R u44 Z559 44),Z3710,(R u44 Z559 44),(R u44 Z559 44)⟩,(R u7 Z1146 7),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u37 Z2708 37)⟩,⟨⟨(R u71 Z740 71),Z3958,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1341,Z2135,(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3311 u120 120) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z902,(R (R Z4075 u56 56) u120 120),Z902,Z902⟩,Z1529,Z2378⟩,⟨⟨Z387,Z3525,Z387,Z387⟩,Z1050,(R (R Z1629 u28 28) u64 64),Z2586⟩,⟨⟨(R Z621 u5 5),Z3784,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1187,(R Z1869 u108 108),Z2760⟩,⟨⟨Z778,Z3980,Z778,Z778⟩,Z1391,(R Z2217 u108 108),(R u121 Z3037 121)⟩⟩,⟨⟨⟨Z183,Z3331,Z183,Z183⟩,⟨Z922,Z4138,Z922,Z922⟩,Z1545,Z2427⟩,⟨⟨Z456,Z3579,Z456,Z456⟩,Z1089,Z1651,Z2636⟩,⟨⟨Z663,Z3858,Z663,Z663⟩,(R Z1233 u120 120),(R u101 Z1936 101),(R Z2801 u120 120)⟩,⟨⟨Z802,Z4001,Z802,Z802⟩,(R Z1446 u124 124),(R u60 (R u44 Z2242 44) 60),(R u121 Z3132 121)⟩⟩,⟨⟨⟨Z287,Z3390,Z287,Z287⟩,⟨(R Z967 u67 67),Z4160,(R Z967 u67 67),(R Z967 u67 67)⟩,Z1564,Z2477⟩,⟨⟨Z520,Z3632,Z520,Z520⟩,Z1117,(R Z1734 u33 33),(R u60 Z2661 60)⟩,⟨⟨(R Z703 u74 74),Z3882,(R Z703 u74 74),(R Z703 u74 74)⟩,(R u121 Z1277 121),(R u57 Z2074 57),(R (R Z2857 u103 103) u120 120)⟩,⟨⟨(R u65 Z847 65),Z4028,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1490,(R u101 Z2322 101),Z3192⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3253,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z881,Z4058,Z881,Z881⟩,Z1512,Z2366⟩,⟨⟨(R u7 Z342 7),Z3488,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1018,Z1594,Z2541⟩,⟨⟨Z580,Z3752,Z580,Z580⟩,(R u71 Z1163 71),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u37 Z2716 37)⟩,⟨⟨(R u71 Z748 71),Z3962,(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1364 u28 28),(R (R (R Z2166 u74 74) u108 108) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨⟨Z152,Z3317,Z152,Z152⟩,⟨Z906,Z4106,Z906,Z906⟩,Z1533,Z2382⟩,⟨⟨(R u1 Z398 1),Z3534,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1058,Z1633,(R Z2592 u122 122)⟩,⟨⟨Z635,Z3795,Z635,Z635⟩,Z1199,(R u101 Z1892 101),Z2772⟩,⟨⟨Z787,Z3984,Z787,Z787⟩,Z1422,(R Z2221 u108 108),(R u121 Z3041 121)⟩⟩,⟨⟨⟨Z187,Z3337,Z187,Z187⟩,⟨(R Z938 u3 3),Z4142,(R Z938 u3 3),(R Z938 u3 3)⟩,Z1551,Z2435⟩,⟨⟨Z460,Z3596,Z460,Z460⟩,Z1101,Z1655,Z2642⟩,⟨⟨Z675,Z3862,Z675,Z675⟩,(R u57 Z1244 57),(R u101 Z1940 101),Z2806⟩,⟨⟨Z808,Z4009,Z808,Z808⟩,Z1469,(R u37 Z2281 37),(R u121 Z3142 121)⟩⟩,⟨⟨⟨Z293,Z3420,Z293,Z293⟩,⟨Z974,Z4167,Z974,Z974⟩,Z1569,Z2485⟩,⟨⟨Z526,Z3644,Z526,Z526⟩,Z1124,Z1752,(R Z2670 u56 56)⟩,⟨⟨(R u7 Z710 7),Z3940,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1305,(R u121 Z2102 121),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z854 65),Z4033,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1496,Z2333,(R Z3206 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3260,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z887,Z4063,Z887,Z887⟩,Z1516,Z2370⟩,⟨⟨(R u71 Z362 71),Z3506,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1022,Z1600,Z2560⟩,⟨⟨(R (R Z596 u74 74) u108 108),Z3757,(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,(R u71 Z1171 71),(R u44 Z1833 44),(R u101 Z2736 101)⟩,⟨⟨Z758,Z3968,Z758,Z758⟩,Z1372,Z2170,(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨⟨Z158,Z3321,Z158,Z158⟩,⟨Z910,(R (R Z4110 u56 56) u120 120),Z910,Z910⟩,Z1537,(R Z2404 u39 39)⟩,⟨⟨(R u65 Z431 65),Z3566,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1070 u69 69),Z1638,Z2615⟩,⟨⟨(R Z647 u69 69),Z3820,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1210,(R u37 Z1910 37),Z2784⟩,⟨⟨Z794,Z3992,Z794,Z794⟩,Z1428,(R u60 (R u44 Z2231 44) 60),(R u57 Z3110 57)⟩⟩,⟨⟨⟨Z247,Z3353,Z247,Z247⟩,⟨Z948,(R (R Z4149 u56 56) u120 120),Z948,Z948⟩,Z1555,(R u44 Z2448 44)⟩,⟨⟨Z496,Z3610,Z496,Z496⟩,Z1105,Z1712,Z2646⟩,⟨⟨Z682,Z3873,Z682,Z682⟩,(R u57 Z1251 57),Z2048,(R (R Z2830 u39 39) u56 56)⟩,⟨⟨(R u1 Z819 1),(R (R Z4013 u56 56) u120 120),(R u1 Z819 1),(R u1 Z819 1)⟩,Z1475,(R u101 Z2304 101),(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3428,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z992 u28 28),Z1580,(R u57 Z2490 57)⟩,⟨⟨Z538,Z3663,Z538,Z538⟩,Z1128,Z1756,Z2689⟩,⟨⟨(R u7 Z719 7),Z3944,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1313 u58 58),Z2117,(R u57 Z2927 57)⟩,⟨⟨Z865,Z4041,Z865,Z865⟩,Z1500,Z2343,Z3211⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478454 ok2478454)
