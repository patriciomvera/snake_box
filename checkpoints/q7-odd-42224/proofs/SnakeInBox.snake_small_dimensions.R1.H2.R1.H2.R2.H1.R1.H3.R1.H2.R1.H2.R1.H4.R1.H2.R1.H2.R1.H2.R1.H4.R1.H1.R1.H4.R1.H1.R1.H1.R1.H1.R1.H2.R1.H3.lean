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
private def s2449839 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359079) (lf 155653) (lf 155653)) (lf 29140078338083) (lf 103915996946589) (lf 108203214782563847118569510)) (node (node (lf 148437157003280) (lf 102265856147496) (lf 148437157003280) (lf 148437157003280)) (lf 8560118009301034107016) (lf 9445602264933327044768) (lf 139654017663150)) (node (node (lf 47832446984211) (lf 117661166649416) (lf 47832446984211) (lf 47832446984211)) (lf 16040583343) (lf 5839167571) (lf 141304291885280)) (node (lf 8117414157133615939732) (lf 106115288719529) (lf 123709890977949) (lf 3326251))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (lf 125905692565667) (lf 69823216705591) (lf 7047028777)) (node (node (lf 11879456905) (lf 117659287601196) (lf 11879456905) (lf 11879456905)) (lf 129205167022243) (lf 1026932878649892996) (lf 1876149)) (node (node (lf 1677910037) (lf 138552827412566) (lf 1677910037) (lf 1677910037)) (lf 106114751766673) (lf 14295802005) (lf 3449251)) (node (lf 10671579287) (lf 94905178124558541550665770) (lf 1826911) (lf 3473719))) (node (node (node (lf 22541666164741) (lf 3539327) (lf 22541666164741) (lf 22541666164741)) (lf 10846928735012546469922) (lf 140200551866543) (lf 16040943787)) (node (node (lf 29139004465171) (lf 138550545711156) (lf 29139004465171) (lf 29139004465171)) (lf 103915460059301) (lf 936859236700815496) (lf 8523833451)) (node (lf 32437673631771) (lf 1387141674136125476) (lf 712729) (lf 3178773)) (node (lf 88521357631641) (lf 33539064504365) (lf 6510321697) (lf 3547567))) (node (node (node (lf 24740957921293) (lf 94568469331996) (lf 24740957921293) (lf 24740957921293)) (lf 57727649128487) (lf 1441187618913386528) (lf 130307497500845)) (node (node (lf 86321931657349) (lf 123157785346106) (lf 86321931657349) (lf 86321931657349)) (lf 4228259887) (lf 100344827939109294114897932) (lf 14093884496544902529086)) (node (lf 51129237069845) (lf 11437512780695877238806) (lf 1810525) (lf 3178785)) (node (lf 1335331) (lf 95509714816837451367415836) (lf 59930162520133) (lf 3424597)))) (node (node (node (node (lf 1335429) (lf 3195245) (lf 1335429) (lf 1335429)) (lf 55528357437477) (lf 1564735) (lf 127558852591782)) (node (node (lf 11678236816) (lf 117659019165736) (lf 11678236816) (lf 11678236816)) (lf 58827831877675) (lf 55531042054213) (lf 974899)) (node (node (lf 87421443301523) (lf 1638472) (lf 87421443301523) (lf 87421443301523)) (lf 35737416622121) (lf 1744981) (lf 3162371)) (node (lf 1302559) (lf 106115288703129) (lf 139103322218709) (lf 3457325))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (lf 99517145063557) (lf 106115691405495) (lf 128108608430249)) (node (node (lf 14027202705) (lf 1409068) (lf 14027202705) (lf 14027202705)) (lf 59926672416811) (lf 179226167279687) (lf 974935)) (node (node (lf 84122774184073) (lf 138553498501216) (lf 84122774184073) (lf 84122774184073)) (lf 864788446912512144) (lf 5839151127) (lf 3547567)) (node (lf 14966579351) (lf 105015911211163) (lf 12913153249393756520478) (lf 3440955))) (node (node (node (lf 9740205143287027277828) (lf 98966247473176) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 127004935774371) (lf 7084410014100092207262) (lf 59930565189677)) (node (node (lf 29138736029701) (lf 109963377180726) (lf 29138736029701) (lf 29138736029701)) (lf 130303739125901) (lf 745549) (lf 68727732019293)) (node (lf 10404368998033204142098) (lf 1387141674136010772) (lf 696345) (lf 3293463)) (node (lf 123705863954585) (lf 68723570860077) (lf 1153045214564942032) (lf 3260743))) (node (node (node (lf 86321394720901) (lf 105563585773596) (lf 86321394720901) (lf 86321394720901)) (lf 10920940892388331929608) (lf 106115691389105) (lf 1067481769849749676)) (node (node (lf 117108257235077) (lf 138550948364346) (lf 117108257235077) (lf 117108257235077)) (lf 7449468971) (lf 14832738501) (lf 141304358887615)) (node (lf 85835946946058649289785356) (lf 105015777091735) (lf 68725987057749) (lf 3227943)) (node (lf 6644080675) (lf 139101174472891) (lf 13134568226422340206660) (lf 3162463)))) (node (node (node (node (lf 872488965) (lf 3342703) (lf 872488965) (lf 872488965)) (lf 29140078338053) (lf 69823350956091) (lf 57731273498697)) (node (node (lf 3288473609) (lf 1376296) (lf 3288473609) (lf 3288473609)) (lf 10994736881380318609451) (lf 55531042021381) (lf 811091)) (node (node (lf 118208171548823) (lf 125358553464916) (lf 118208171548823) (lf 118208171548823)) (lf 35737416572945) (lf 51132995624981) (lf 3227907)) (node (lf 6375612447) (lf 833265998702641304) (lf 139103322218653) (lf 3391797))) (node (node (node (lf 11074183301) (lf 3441021) (lf 11074183301) (lf 11074183301)) (lf 125905692565637) (lf 106115691372719) (lf 128108407095464)) (node (node (lf 5570207763) (lf 105565196386356) (lf 5570207763) (lf 5570207763)) (lf 90671650296583557193433100) (lf 15436792007) (lf 8523800631)) (node (node (lf 101715094446217) (lf 138553766936676) (lf 101715094446217) (lf 101715094446217)) (lf 3557187603) (lf 122060220711062) (lf 3178765)) (node (lf 35736342749213) (lf 855787295844155546) (lf 123710025162911) (lf 3244349))) (node (node (node (lf 110511187370117) (lf 116558433779736) (lf 110511187370117) (lf 110511187370117)) (lf 100617059360931) (lf 1581121) (lf 59930162339885)) (node (node (lf 46732801187861) (lf 125356540198966) (lf 46732801187861) (lf 46732801187861)) (lf 130304812884109) (lf 1794253) (lf 1711436586065559612)) (node (lf 120409073885339) (lf 846777897163456660) (lf 1794139) (lf 3277083)) (node (lf 123705863938201) (lf 68723839311925) (lf 1153045214564843680) (lf 3244363))) (node (node (node (lf 95118293049477) (lf 123155772080156) (lf 95118293049477) (lf 95118293049477)) (lf 97318121824393) (lf 141300197728441) (lf 69826438324327)) (node (node (lf 117110136283269) (lf 117660629778496) (lf 117110136283269) (lf 117110136283269)) (lf 11879702695) (lf 14832738445) (lf 140754603065534)) (node (lf 88521223397525) (lf 104465954168998) (lf 68725987057693) (lf 3375401)) (node (lf 11208532131) (lf 139100906021037) (lf 13134568226422339960868) (lf 3318163)))) (node (node (node (node (lf 1409392645) (lf 3252619) (lf 1409392645) (lf 1409392645)) (lf 95119098552483) (lf 69823350956079) (lf 57731273269289)) (node (node (lf 9731940489) (lf 102266124582956) (lf 9731940489) (lf 9731940489)) (lf 102815948431523) (lf 117111478853765) (lf 2072805)) (node (node (lf 819742003801809042) (lf 139652204838996) (lf 819742003801809042) (lf 819742003801809042)) (lf 106114751783085) (lf 5704818709) (lf 3293443)) (node (lf 4228112407) (lf 34638710399003) (lf 9298167940976811344076) (lf 3522869))) (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (lf 30239724216359) (lf 140200686117023) (lf 7315742763)) (node (node (lf 10403111059) (lf 123157382692916) (lf 10403111059) (lf 10403111059)) (lf 97318390292645) (lf 4899512329) (lf 8523849851)) (node (node (lf 828746454143238280) (lf 139653412798566) (lf 828746454143238280) (lf 828746454143238280)) (lf 3959840803) (lf 6510272597) (lf 3260687)) (node (lf 53330676293661) (lf 35738222026805) (lf 1843297) (lf 3408193))) (node (node (node (lf 110512261177481) (lf 126454038577176) (lf 110512261177481) (lf 110512261177481)) (lf 1035923583082487970) (lf 1441187619047702576) (lf 13429788191944845393964)) (node (node (lf 99516071190675) (lf 105565599039546) (lf 99516071190675) (lf 99516071190675)) (lf 8707709974640019669132) (lf 1679437) (lf 1153060608667254972)) (node (lf 981871590655615122) (lf 65424633159703) (lf 6107586587) (lf 3440925)) (node (lf 106113677861009) (lf 33538661785629) (lf 6778806307) (lf 3457357))) (node (node (node (lf 918828891648401540) (lf 139648446742556) (lf 918828891648401540) (lf 918828891648401540)) (lf 6789194545579406164104) (lf 7121298999747529801888) (lf 140203773485287)) (node (node (lf 30238247673875) (lf 1572928) (lf 30238247673875) (lf 30238247673875)) (lf 12819226795) (lf 123709085556937) (lf 141304359002337)) (node (lf 88521223348365) (lf 104465886920854) (lf 68725718491165) (lf 3162411)) (node (lf 1351717) (lf 139101174472885) (lf 61029942616103) (lf 3391845))))) (node (node (node (node (node (lf 286725) (lf 3457383) (lf 286725) (lf 286725)) (lf 55528894275619) (lf 139100905971885) (lf 131407143297191)) (node (node (lf 1302673) (lf 105564391079976) (lf 1302673) (lf 1302673)) (lf 1400875) (lf 9445602263833815416992) (lf 139654017630382)) (node (node (lf 47832447049751) (lf 123158724870216) (lf 47832447049751) (lf 47832447049751)) (lf 8781505959783715651750) (lf 6107603027) (lf 141304291885248)) (node (lf 8117414157133615939724) (lf 106115288719513) (lf 121510733455517) (lf 3375405))) (node (node (node (lf 4630814725) (lf 3473785) (lf 4630814725) (lf 4630814725)) (lf 99517413531813) (lf 69823216705583) (lf 13282128667113555558440)) (node (node (lf 14026940553) (lf 123156845821996) (lf 14026940553) (lf 14026940553)) (lf 1053937981860438178) (lf 1026937276964839556) (lf 1745077)) (node (node (lf 18143619768329) (lf 125359358771296) (lf 18143619768329) (lf 18143619768329)) (lf 106114751733905) (lf 120960574849172) (lf 3482023)) (node (lf 12819095707) (lf 94905178124558541550665754) (lf 69825498701915) (lf 3522871))) (node (node (node (lf 22541666230281) (lf 85772107743256) (lf 22541666230281) (lf 22541666230281)) (lf 10847144907794660253730) (lf 140200551866527) (lf 130857723322538)) (node (node (lf 46731190509587) (lf 139650057355316) (lf 46731190509587) (lf 46731190509587)) (lf 95119232770189) (lf 1044945627757707400) (lf 8523833435)) (node (lf 32437539397651) (lf 1387141674136125460) (lf 794709) (lf 3211543)) (node (lf 106113677910173) (lf 33539064504349) (lf 123710025212113) (lf 3178821))) (node (node (node (lf 42333143965709) (lf 98966515908636) (lf 42333143965709) (lf 42333143965709)) (lf 10920688686960707141640) (lf 106115691421881) (lf 139104127393965)) (node (node (lf 99516339658901) (lf 125356808634426) (lf 99516339658901) (lf 99516339658901)) (lf 7449485359) (lf 14027432133) (lf 14093884496544902398014)) (node (lf 51129237069837) (lf 11437512784544503480342) (lf 68725987057755) (lf 3391779)) (node (lf 2617548835) (lf 106115557187765) (lf 59930162520101) (lf 3473749)))) (node (node (node (node (lf 1335443) (lf 3211631) (lf 1335443) (lf 1335443)) (lf 29139809902597) (lf 35738356244535) (lf 130857387475110)) (node (node (lf 1187857) (lf 123156577386536) (lf 1187857) (lf 1187857)) (lf 58827831894059) (lf 55530236715013) (lf 1007715)) (node (node (lf 100615582834835) (lf 138551887888456) (lf 100615582834835) (lf 100615582834835)) (lf 35737416605737) (lf 6241820755) (lf 3187075)) (node (lf 2214846491) (lf 101716973658265) (lf 123709890928797) (lf 3522861))) (node (node (node (lf 13221568645) (lf 3375485) (lf 13221568645) (lf 13221568645)) (lf 125906229469349) (lf 106115691405487) (lf 128108474212521)) (node (node (lf 7674638256168252833928) (lf 138550008840236) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 59926403964965) (lf 127008023060679) (lf 974903)) (node (node (lf 101715094462613) (lf 139653010145376) (lf 101715094462613) (lf 101715094462613)) (lf 3691421747) (lf 6376054807) (lf 3383707)) (node (lf 14966841503) (lf 855787295844155546) (lf 123710025195735) (lf 3522875))) (node (node (node (lf 84122371432581) (lf 102264782405656) (lf 84122371432581) (lf 84122371432581)) (lf 100617059377319) (lf 9371810785588751483038) (lf 68726792478765)) (node (node (lf 46732801155093) (lf 116560447045686) (lf 46732801155093) (lf 46732801155093)) (lf 103915728511141) (lf 876621) (lf 68727732019261)) (node (lf 10404369013426501148690) (lf 103915996881045) (lf 794697) (lf 3522841)) (node (lf 123708011454623) (lf 68723570860061) (lf 1013431976714698912) (lf 3342663))) (node (node (node (lf 95117487743109) (lf 109961632350236) (lf 95117487743109) (lf 95117487743109)) (lf 10920940892388331913224) (lf 106115691389089) (lf 1135037413930401964)) (node (node (lf 117110136316053) (lf 139650460008506) (lf 117110136316053) (lf 117110136316053)) (lf 7449468967) (lf 15906480325) (lf 141304358756543)) (node (lf 85837127663781805736280084) (lf 101717107859607) (lf 53332555767837) (lf 3260711)) (node (lf 2886000675) (lf 103916399665325) (lf 13134568226422340206628) (lf 3211615)))) (node (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (lf 55528894341157) (lf 35738356211759) (lf 57731273498665)) (node (node (lf 3288604689) (lf 138549740404776) (lf 3288604689) (lf 3288604689)) (lf 10994736881380318601250) (lf 11953868503918762827780) (lf 811059)) (node (node (lf 118209782161559) (lf 126458065109076) (lf 118209782161559) (lf 118209782161559)) (lf 11215841098488869093392) (lf 46734814781461) (lf 3252619)) (node (lf 2080595991) (lf 864792845495894168) (lf 121510330736797) (lf 3424565))) (node (node (node (lf 13221666949) (lf 3473789) (lf 13221666949) (lf 13221666949)) (lf 8412526037914533249156) (lf 106115691372703) (lf 1925227)) (node (node (lf 1812127763) (lf 109963242962996) (lf 1812127763) (lf 1812127763)) (lf 90673421184014633310388236) (lf 1646665) (lf 7986798647)) (node (node (lf 6789122479188201341064) (lf 139653278580836) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3959873587) (lf 14899929238) (lf 3162383)) (node (lf 53330676293663) (lf 103366643761306) (lf 140202833862815) (lf 3277119))) (node (node (node (lf 110512261111941) (lf 117657945423896) (lf 110512261111941) (lf 110512261111941)) (lf 127005875298467) (lf 35738356260913) (lf 68726792233005)) (node (node (lf 46732801122309) (lf 1490998) (lf 46732801122309) (lf 46732801122309)) (lf 6936768500368374268044) (lf 1925325) (lf 14020088513050138345532)) (node (lf 102815008776339) (lf 1499191) (lf 6376104027) (lf 3326235)) (node (lf 106113677893777) (lf 35738221912093) (lf 1153045214430625952) (lf 3260747))) (node (node (node (lf 112710479093893) (lf 126454307012636) (lf 112710479093893) (lf 112710479093893)) (lf 101716168335497) (lf 106115557105825) (lf 69826438291503)) (node (node (lf 7822230218758660702340) (lf 123158187999296) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12819243183) (lf 15906480269) (lf 140754602934462)) (node (lf 88521223397517) (lf 104465954168982) (lf 68725718556749) (lf 3408169)) (node (lf 11476967587) (lf 139100906021021) (lf 1062977070777794724) (lf 3342687)))) (node (node (node (node (lf 2483134469) (lf 3375481) (lf 2483134469) (lf 2483134469)) (lf 99517145063587) (lf 69823350956063) (lf 7047258185)) (node (node (lf 10805715085) (lf 105564659515436) (lf 10805715085) (lf 10805715085)) (lf 129205167038635) (lf 125907571875973) (lf 2072789)) (node (node (lf 963857191877664914) (lf 123159664394326) (lf 963857191877664914) (lf 963857191877664914)) (lf 106114751783081) (lf 51132995510293) (lf 3318163)) (node (lf 6375596055) (lf 33539064422427) (lf 9298167940976811344028) (lf 3359031))) (node (node (node (lf 13745036271621) (lf 3383707) (lf 13745036271621) (lf 13745036271621)) (lf 56628003282983) (lf 105015911309487) (lf 7449960491)) (node (node (lf 84672462880915) (lf 125356405981236) (lf 84672462880915) (lf 84672462880915)) (lf 103915728511147) (lf 128107132035269) (lf 8389615723)) (node (node (lf 828750302635278472) (lf 2064508) (lf 828750302635278472) (lf 828750302635278472)) (lf 1482805) (lf 712789) (lf 3293455)) (node (lf 53330676293649) (lf 35738222026797) (lf 6510338141) (lf 3440961))) (node (node (node (lf 110512261243017) (lf 1245208) (lf 110512261243017) (lf 110512261243017)) (lf 1035927981531660455) (lf 1441187619047702560) (lf 139104127639781)) (node (node (lf 117108257235091) (lf 109963645616186) (lf 117108257235091) (lf 117108257235091)) (lf 8707709976289488437388) (lf 6241755205) (lf 2089087)) (node (lf 981886983952621714) (lf 11437260579116744491030) (lf 14967087323) (lf 3473693)) (node (lf 123705863905425) (lf 68723570810925) (lf 7181492323) (lf 3211601))) (node (node (node (lf 918828892453707908) (lf 94569274638376) (lf 918828892453707908) (lf 918828892453707908)) (lf 8560081976655523119240) (lf 9445602264933595545776) (lf 131407411994799)) (node (node (lf 30238650343447) (lf 138551351017536) (lf 30238650343447) (lf 30238650343447)) (lf 16040452267) (lf 123709085556881) (lf 141304359002305)) (node (lf 121508719730837) (lf 106115288719541) (lf 105180088500219139439820828) (lf 3195179)) (node (lf 24741763391523) (lf 106115557073053) (lf 108203214782563847118798918) (lf 3424613))))) (node (node (node (node (node (lf 141839281831940) (lf 3228009) (lf 141839281831940) (lf 141839281831940)) (lf 29140078370853) (lf 139100905906333) (lf 130857454854342)) (node (node (lf 1433745) (lf 109962437656616) (lf 1433745) (lf 1433745)) (lf 32438747504683) (lf 1613893) (lf 1007735)) (node (node (lf 10256632915856673923090) (lf 125357748158536) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 1450033) (lf 5704933395) (lf 141304291655872)) (node (lf 8117414155484147122316) (lf 101717107875993) (lf 139103053766813) (lf 3391789))) (node (node (node (lf 78582687194285503361908741) (lf 3539321) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 95119098552453) (lf 69823216705567) (lf 128108608659657)) (node (node (lf 11879587985) (lf 125355869110316) (lf 11879587985) (lf 11879587985)) (lf 1053944579064422562) (lf 1630279) (lf 1040503)) (node (node (lf 2214797335) (lf 126458870415456) (lf 2214797335) (lf 2214797335)) (lf 797232803100295312) (lf 1761367) (lf 3490053)) (node (lf 14966579355) (lf 94905178115550791936065562) (lf 69825498701911) (lf 3359035))) (node (node (node (lf 40134926016521) (lf 92369177608216) (lf 40134926016521) (lf 40134926016521)) (lf 96218610196643) (lf 140200551833775) (lf 1941613)) (node (node (lf 46732801122323) (lf 102266795671606) (lf 46732801122323) (lf 46732801122323)) (lf 130303739125925) (lf 1044949476249747592) (lf 8523833403)) (node (lf 50031738724379) (lf 1387137825643986964) (lf 696393) (lf 3227927)) (node (lf 123705863954589) (lf 68723570860085) (lf 141302345490653) (lf 3227973))) (node (node (node (lf 24740957888517) (lf 100066027552796) (lf 24740957888517) (lf 24740957888517)) (lf 10920940892388331929636) (lf 106115691421873) (lf 1135037413930598604)) (node (node (lf 117108525703317) (lf 126456320278586) (lf 117108525703317) (lf 117108525703317)) (lf 3154468903) (lf 14832771277) (lf 14093884496544365527102)) (node (lf 51131384569883) (lf 93696104730988573316399126) (lf 68725718605909) (lf 3178789)) (node (lf 2885984291) (lf 106115557187757) (lf 59930430971941) (lf 3490133)))) (node (node (node (node (lf 10872832132) (lf 3285391) (lf 10872832132) (lf 10872832132)) (lf 55528894308389) (lf 35738356244527) (lf 1908841)) (node (node (lf 2214731789) (lf 125355600674856) (lf 2214731789) (lf 2214731789)) (lf 10994520702001000833058) (lf 55531042086981) (lf 1007699)) (node (node (lf 118207768879251) (lf 117661971955796) (lf 118207768879251) (lf 118207768879251)) (lf 26941055115281) (lf 5704933445) (lf 3195139)) (node (lf 2214846487) (lf 106115288604825) (lf 139103322218701) (lf 3309873))) (node (node (node (lf 10000375941) (lf 3391869) (lf 10000375941) (lf 10000375941)) (lf 125905424130181) (lf 106115691405471) (lf 128108541542600)) (node (node (lf 1543675923) (lf 100067638165556) (lf 1543675923) (lf 1543675923)) (lf 59926672416805) (lf 14362935495) (lf 8523800679)) (node (node (lf 88520954929289) (lf 126459138850916) (lf 88520954929289) (lf 88520954929289)) (lf 3959857203) (lf 52232641372183) (lf 3211529)) (node (lf 8191210140627843104918) (lf 104466222637226) (lf 140202833862875) (lf 3178813))) (node (node (node (lf 92918464454789) (lf 105563317338136) (lf 92918464454789) (lf 92918464454789)) (lf 127005338443943) (lf 9371810785588483047582) (lf 68726792429645)) (node (node (lf 29139004465157) (lf 117659958689846) (lf 29139004465157) (lf 29139004465157)) (lf 130304007577765) (lf 876635) (lf 1711436586065690716)) (node (lf 102815008792731) (lf 12685058197) (lf 794649) (lf 3195163)) (node (lf 88521223381137) (lf 35738221977645) (lf 1153045214564941984) (lf 3162443))) (node (node (node (lf 95118293082253) (lf 116558702215196) (lf 95118293082253) (lf 95118293082253)) (lf 92919941079177) (lf 141300197744825) (lf 1135037413527748780)) (node (node (lf 117108525670533) (lf 109964048269376) (lf 117108525670533) (lf 117108525670533)) (lf 7449600047) (lf 13758931085) (lf 140203773386943)) (node (lf 85837127663781805736280076) (lf 105015642742935) (lf 68725987057741) (lf 3309863)) (node (lf 3422904355) (lf 103916399665309) (lf 13134550210374361710628) (lf 3244383)))) (node (node (node (node (lf 2483101701) (lf 3359091) (lf 2483101701) (lf 2483101701)) (lf 55528894275589) (lf 35738356211743) (lf 7047274569)) (node (node (lf 5436088337) (lf 98967589650476) (lf 5436088337) (lf 5436088337)) (lf 96218878664867) (lf 117111747322053) (lf 679987)) (node (node (lf 118209782145171) (lf 1736788) (lf 118209782145171) (lf 118209782145171)) (lf 11215908654132681342992) (lf 6241820741) (lf 3260675)) (node (lf 4228112411) (lf 864792845361676440) (lf 139103053717661) (lf 3473717))) (node (node (node (lf 13221798021) (lf 3506557) (lf 13221798021) (lf 13221798021)) (lf 1368103) (lf 140200686117047) (lf 7449976939)) (node (node (lf 10134659219) (lf 116560312827956) (lf 10134659219) (lf 10134659219)) (lf 90673421238057828838834188) (lf 4899528773) (lf 7986667575)) (node (node (lf 720660063086346376) (lf 1884262) (lf 720660063086346376) (lf 720660063086346376)) (lf 3691405347) (lf 14430027926) (lf 3211535)) (node (lf 35736342732825) (lf 104466155389082) (lf 1144037465621479582) (lf 3350935))) (node (node (node (lf 92919001391241) (lf 123155503644696) (lf 92919001391241) (lf 92919001391241)) (lf 127005875364007) (lf 35738356162593) (lf 13429788191944845590604)) (node (node (lf 83418980732527781374738436) (lf 138550679928886) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8707709976289488486564) (lf 1925339) (lf 1711436585126035516)) (node (lf 120409073901723) (lf 30239992635415) (lf 6241869907) (lf 3375389)) (node (lf 123705863938193) (lf 68723839311917) (lf 6913040483) (lf 3293515))) (node (node (node (lf 112711552966797) (lf 1277980) (lf 112711552966797) (lf 112711552966797)) (lf 128104984289445) (lf 141300197695665) (lf 1648378493627318318)) (node (node (lf 7822230220957683957892) (lf 125357211287616) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040468655) (lf 8707854109071898083468) (lf 1153061708313116862)) (node (lf 86322065875085) (lf 101167352037526) (lf 51132995575837) (lf 3457321)) (node (lf 11476983971) (lf 106115557138605) (lf 1892455) (lf 3514795)))) (node (node (node (node (lf 4630618117) (lf 3408249) (lf 4630618117) (lf 4630618117)) (lf 125905424130211) (lf 34638576148527) (lf 7047258153)) (node (node (lf 14026940557) (lf 109962706092076) (lf 14026940557) (lf 14026940557)) (lf 102816082649251) (lf 117111747289221) (lf 2072757)) (node (node (lf 963870386419851410) (lf 125358687682646) (lf 963870386419851410) (lf 963870386419851410)) (lf 106114751766697) (lf 12544200348022960848916) (lf 3350935)) (node (lf 10805829787) (lf 34638576050203) (lf 9298154428528259072156) (lf 3408183))) (node (node (node (lf 22541129293829) (lf 3408255) (lf 22541129293829) (lf 22541129293829)) (lf 56628540153895) (lf 105015911309471) (lf 16040960235)) (node (node (lf 1220629) (lf 126455917625396) (lf 1220629) (lf 1220629)) (lf 97318390292621) (lf 114912455598217) (lf 8389615707)) (node (node (lf 828750302635262088) (lf 2080894) (lf 828750302635262088) (lf 828750302635262088)) (lf 33538661720085) (lf 794711) (lf 3326223)) (node (lf 87046200935750735069642768) (lf 35738222026781) (lf 53332690051105) (lf 3506497))) (node (node (node (lf 900812294115631236) (lf 138548666662936) (lf 900812294115631236) (lf 900812294115631236)) (lf 1384489) (lf 11806208975238779502624) (lf 130307900350637)) (node (node (lf 99516339626131) (lf 116560715481146) (lf 99516339626131) (lf 99516339626131)) (lf 3288719403) (lf 7315497029) (lf 69827243663455)) (node (lf 1286173) (lf 11437512784544503578662) (lf 14832853147) (lf 3490077)) (node (lf 123708011454617) (lf 68723570810909) (lf 1876069) (lf 3195219))) (node (node (node (lf 253969) (lf 98967321215016) (lf 253969) (lf 253969)) (lf 8560118005452542083208) (lf 9445602264933595545760) (lf 140203773452463)) (node (node (lf 47832447000599) (lf 139650862661696) (lf 47832447000599) (lf 47832447000599)) (lf 12819226791) (lf 123709085524113) (lf 141304358772929)) (node (lf 6936696433977169445004) (lf 101717107974313) (lf 123709890978005) (lf 3260715)) (node (lf 29139809902627) (lf 139101174472877) (lf 108203214782563847118798886) (lf 3457381))))) (node (node (node (node (node (lf 1204357) (lf 3178861) (lf 1204357) (lf 1204357)) (lf 24741763391493) (lf 9298010295745849426076) (lf 130857454854310)) (node (node (lf 1433759) (lf 116559507521576) (lf 1433759) (lf 1433759)) (lf 32438613270563) (lf 55530505183301) (lf 974947)) (node (node (lf 10256777031044749778962) (lf 126457259802696) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 35737416622125) (lf 12470404365078758055954) (lf 141304157438144)) (node (lf 8117414157133615890572) (lf 106115288703145) (lf 123709890928845) (lf 3440941))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (lf 125905692598437) (lf 96114251527134608856825886) (lf 128108608659625)) (node (node (lf 14027071633) (lf 126455380754476) (lf 14027071633) (lf 14027071633)) (lf 1417261) (lf 56630687899719) (lf 974951)) (node (node (lf 10330320810210796666888) (lf 1835104) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 864788446912544912) (lf 5839151175) (lf 3514795)) (node (lf 12819095703) (lf 103916399583387) (lf 69825498701855) (lf 3391803))) (node (node (node (lf 40134926082057) (lf 94568200896536) (lf 40134926082057) (lf 40134926082057)) (lf 100616656707747) (lf 140200551833759) (lf 68726792478821)) (node (node (lf 29139004497941) (lf 105565330604086) (lf 29139004497941) (lf 29139004497941)) (lf 103915460059277) (lf 1044949476249731208) (lf 2072701)) (node (lf 10404224882845128286226) (lf 11363464594523139899412) (lf 5704851481) (lf 3277079)) (node (lf 106113677910169) (lf 33539064438813) (lf 123709890896033) (lf 3227975))) (node (node (node (lf 9887797121270329483268) (lf 102265050841116) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10920940888539839889416) (lf 106115691421857) (lf 1135037413930598572)) (node (node (lf 99516071190661) (lf 1523770) (lf 99516071190661) (lf 99516071190661)) (lf 4228243499) (lf 15906513101) (lf 14093884494345342271550)) (node (lf 18143888187405) (lf 105015777091751) (lf 68725718605853) (lf 3211559)) (node (lf 3422855203) (lf 106115557187741) (lf 59930162274341) (lf 3277149)))) (node (node (node (node (lf 1089541) (lf 3309935) (lf 1089541) (lf 1089541)) (lf 55528088969221) (lf 35738356244511) (lf 7047274597)) (node (node (lf 2214731785) (lf 126455112319016) (lf 2214731785) (lf 2214731785)) (lf 10994736874783114616866) (lf 46734412128261) (lf 1007667)) (node (node (lf 100615985504407) (lf 123159530176596) (lf 100615985504407) (lf 100615985504407)) (lf 35737416605713) (lf 5704933397) (lf 3219847)) (node (lf 4228128799) (lf 864792845495992488) (lf 123709890863261) (lf 3375413))) (node (node (node (lf 13221601413) (lf 3416479) (lf 13221601413) (lf 13221601413)) (lf 99517413499013) (lf 140200686117051) (lf 128108541542568)) (node (node (lf 1812111379) (lf 102266661453876) (lf 1812111379) (lf 1812111379)) (lf 59927477755949) (lf 15436677319) (lf 8523800663)) (node (node (lf 101715094462601) (lf 1867876) (lf 101715094462601) (lf 101715094462601)) (lf 3557187619) (lf 14899929286) (lf 3227913)) (node (lf 1318945) (lf 104466222637210) (lf 140202833862871) (lf 3195197))) (node (node (node (lf 92919001325701) (lf 109961363914776) (lf 92919001325701) (lf 92919001325701)) (lf 127005875314855) (lf 9371806279240076607646) (lf 68726792429613)) (node (node (lf 46731190509573) (lf 123157516910646) (lf 46731190509573) (lf 46731190509573)) (lf 130303739076749) (lf 181426532859980) (lf 1711436586065690684)) (node (lf 102814874558611) (lf 12148056213) (lf 598041) (lf 3244315)) (node (lf 106113677893785) (lf 35738221977629) (lf 9445746397716005126304) (lf 3195211))) (node (node (node (lf 112710479126669) (lf 117658213859356) (lf 112710479126669) (lf 112710479126669)) (lf 128104447402149) (lf 141300197744817) (lf 1957999)) (node (node (lf 117110136348821) (lf 116561118134336) (lf 117110136348821) (lf 117110136348821)) (lf 11879702699) (lf 15906611405) (lf 140754603065566)) (node (lf 85837127663781805736230924) (lf 855785096552431766) (lf 53332555702301) (lf 3326247)) (node (lf 87650737709102135901454371) (lf 103916399599773) (lf 13134568224772871192612) (lf 3277151)))) (node (node (node (node (lf 4630585349) (lf 3391859) (lf 4630585349) (lf 4630585349)) (lf 88255274378863047984037892) (lf 69823350956087) (lf 7047274537)) (node (node (lf 82209907429036952849055752) (lf 100067101294636) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 102816082665643) (lf 125908377215173) (lf 13651140118577370775602)) (node (node (lf 118209782210711) (lf 138552693194836) (lf 118209782210711) (lf 118209782210711)) (lf 97318524526761) (lf 6241820693) (lf 3285391)) (node (lf 6375596059) (lf 1531963) (lf 139103053652125) (lf 3506485))) (node (node (node (lf 7231862348606289805445) (lf 3539325) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 30239321546787) (lf 140200686117039) (lf 8255283307)) (node (node (lf 10403094675) (lf 117659824472116) (lf 10403094675) (lf 10403094675)) (lf 90673421238059478307602444) (lf 40136939708425) (lf 25233899624)) (node (node (lf 828750302635278484) (lf 138553901154406) (lf 828750302635278484) (lf 828750302635278484)) (lf 3691405331) (lf 122060220711062) (lf 3244303)) (node (lf 35736342732817) (lf 1548349) (lf 1144036915530088606) (lf 3375425))) (node (node (node (lf 110511187435657) (lf 125354526933016) (lf 110511187435657) (lf 110511187435657)) (lf 819750800968704162) (lf 11806208975238779502624) (lf 13429720636300764741676)) (node (node (lf 86321931657363) (lf 139650191573046) (lf 86321931657363) (lf 86321931657363)) (lf 8707709976289488486540) (lf 15705260236) (lf 16980484317)) (node (lf 120409073868947) (lf 34638307581975) (lf 6241869851) (lf 3391773)) (node (lf 123708011454621) (lf 68723839311901) (lf 7181475939) (lf 3342667))) (node (node (node (lf 918820095555379332) (lf 138548935098396) (lf 918820095555379332) (lf 918820095555379332)) (lf 128104447385737) (lf 141300197695649) (lf 1648386740300103726)) (node (node (lf 1237015) (lf 126456722931776) (lf 1237015) (lf 1237015)) (lf 11745452199) (lf 1513262256791060552) (lf 140203706269886)) (node (lf 121506572230805) (lf 855785096552431766) (lf 68725718556701) (lf 3522857)) (node (lf 93469629776035) (lf 106115557138589) (lf 57731273482279) (lf 3375461)))) (node (node (node (node (lf 2483200005) (lf 3424633) (lf 2483200005) (lf 2483200005)) (lf 99517413499043) (lf 34638576148511) (lf 57731139051561)) (node (node (lf 10805715081) (lf 116559775957036) (lf 10805715081) (lf 10805715081)) (lf 129205167055019) (lf 125908377182341) (lf 1876181)) (node (node (lf 1253401) (lf 1753174) (lf 1253401) (lf 1253401)) (lf 97318390276241) (lf 121510330671253) (lf 3416479)) (node (lf 12819112095) (lf 67623924883483) (lf 9298167940976408625308) (lf 3424567))) (node (node (node (lf 40133315338245) (lf 3441023) (lf 40133315338245) (lf 40133315338245)) (lf 56628540137507) (lf 140200551866551) (lf 15906726059)) (node (node (lf 29138736029715) (lf 1474612) (lf 29138736029715) (lf 29138736029715)) (lf 130304007577771) (lf 1044949476249747652) (lf 8389615675)) (node (node (lf 1269787) (lf 139654889193596) (lf 1269787) (lf 1269787)) (lf 11363464594523139899412) (lf 712777) (lf 3490065)) (node (lf 87046201075363972919787536) (lf 68723839311931) (lf 6510338081) (lf 3522881))) (node (node (node (lf 1155085) (lf 92369446043676) (lf 1155085) (lf 1155085)) (lf 26940786663461) (lf 1441187619047604256) (lf 139104127639725)) (node (node (lf 117108525670547) (lf 117660227125306) (lf 117108525670547) (lf 117108525670547)) (lf 3288719399) (lf 7315628109) (lf 14093884496544902529118)) (node (lf 51129505521691) (lf 11437512784544503578646) (lf 14967070875) (lf 3522845)) (node (lf 123708011454609) (lf 68723570745373) (lf 59930430972003) (lf 3391829))) (node (node (node (lf 385041) (lf 100066832859176) (lf 385041) (lf 385041)) (lf 8560118009301034123400) (lf 9445602264933595480224) (lf 139654017663206)) (node (node (lf 30238650327059) (lf 116561655005256) (lf 30238650327059) (lf 30238650327059)) (lf 16040452263) (lf 123159329734800) (lf 141304224555201)) (node (lf 8117288054694580748428) (lf 101717107974297) (lf 139103322218715) (lf 3309867)) (node (lf 55528088969251) (lf 139101174472861) (lf 108203214755541699262988326) (lf 3539301))))))
set_option maxRecDepth 524288 in
private def p2449839 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd5426489c7073e08d401f80390736213c4238857109a0c744f7c2270c5609ea1cdc013002a023c048807d00fe00ec01e824106ae0d5426489c7073e08d407b803f0072003c1cd876a938f0f3c4e3833f13db25443dc476b939a1dac4f5c9eb044e087444d889f001a0e344f249eb91ea2294488838d13d308644f3c00d13cb036c09c476b8ed618ac13e838d0d3e23ba1cdc4c9073e01f403f803b007a09041aa8357046a0244047803f002a004c01c83450f221e4c38f87210f721d644e3839b139b23b4482889d071a0c741138278938f0f3c22b439b81ee022c01c839b130e18ac113889b071a09fc4e2c31b138702240e3813a930f23d41c6881f8a86132a1cdc08f007601fc03e8013002200e400180010ed618ac13e838d0efa05bc29d839b020e0a343a1880190521dea3bec5770d3223ea3b5c8f5114a0e343b544c9807600f411a80f7007e00e4264877c8f931a8c43e476b863a09e2266c9870ead132629d839f00fa01fc01d803d04820d641ab823501ee0244047803f0026004401c80030002041c3a187470e1e1c5c3bd876b0f920a34147824309520e6c2ed863b0992115c3db872b100217ec4e1881f0999270e42b86a11091207e40f86550455207e306878384fa1d561c588be8cab195445d8227112919564e382231149132626484cd911a1a8443e44c98caa132426646558aee15ac4e644c98ade05bc3aa872b100217ec306827d099208aa2b7c38b071a22c2264c27f099222c418e88948993150c4e5439f80fa00ec07b8001073e041c26483d907a614ec3c1803d007215ba266c84f138a215a144c07f00061dec2668288899303dc11a807d00fe00ec01e824106ae0d54000839f020e13241ac8091011e00fc00a8013002200e4001865508ae1ee43dd871f0e421d5c3c28791103e05bc15b833f0aae18e414484cf0e1e1f343b3870b0486201c4e189e38c1e1ada4ebc5010d2d270e4eb877d8efa1e0e42886a310911df644888bf071624243c188be845722cc11589048cab03dc11a807d00fe00ec01e824106ae0d54000839f020e13241ac8091011e00fc00a8013002e004401c800f00061df419f89c30f221e4c3ca87cd0f9e1c7c39087230e161c3c40e87590f0e1ff4403876702de0adc12186390caa27762ea860f0bd919562fa8525046a03dc4eb8655109e214442b8845092e18ac25884c28cab19542b8889113ba278630686b693bb27744efc38d11f12776265827d043a04ec09c89d911de276e06d800c93b3077449349d78aee19523bec03d01ee01f401d8001073e041c01c877c93ab1e1c41087fa93a71be447949cd939a274c458887d11720e343ee49d393961a7448544cb899604ea3bec53b10b615be45f85290a0f17dc48a44cb91ea077449144c98122023c01e803f007601fc03e80150026004401c8003000213242658507078e052c1498751101a1df2283c9d30e3e1ee422b8507067e1e4c39087590f0e15ba4e9c7570f0a15be0b784df056d141e28382b70f121c8c3ad816f0ade15d442d88bf0a5227462fb890f0fba23ba4e6c84f10ae21144e2c62b13891f760ee813a8a0f194429d89cc873f01f403f803b007a09041aa8091011e00540098011000600043a187470e1e1c5c3a6877b0f9e1f743b58243138613340a58289073e0f1c03e807f007600f41208357046a03dc048808f007e005400980110072141c0b787570eb61c7c39187b90f12115c15b865113a2150c4e6c909117e273442d49d1846a03dc484885b117e272e294813b1396273e4e3892e939b14a43c149cb9106077444547838bee24444e388868bef03ac09c452987120e2c441450780fa01fc01d803d04820d541ac8091002a004400084df0aea0adc3c187850e561c7c40a881d0bee14a428349c98d3a1a8c48b49c5909a215c4228849070e27124e3c62b07162716115827c8bef1a5c2fb86b6899b13340a2829285131f3c3a6807d0002052c14484ce93870f6419f87930e421d643c3816f056e137c2ab8639099d09060018001020a09043a3880d0ed527064bd8770937f06940ac49bd8102133c39a88290f9d26ee1b88375034e046a4d7c9af10711e8e39487a2937320ec41c49b79042207a4dac97d103504660d080b9023126ce2d086de907f20fc3cfc8210f3d26c611e85fc935f20ec3db49ad8b1e160426b49ab8e521e624d4c6970da220544d3c83b1055269629d8900934715dc36849a183b602224cfc8150d2d1cf635985fd0d260d8238ec0810e3a1cf24cec1c703b202224cdc205068126661ed899784260d024cac1cb03be02224c9c729104926461068340931f257c418498d8e4e1f924c5c32d06850a9616d82d703e60a924c4c98308b5261e41787b8930b1b444c1c7b9130320bc416497f92f6206a4bec83b100125ee41d879a92f3116c4bbc81f10421eea4bac00501021c34414873492e70014388c7130e2125c62f5896f8f2a25b640987fc92d70cac1a149698e521efa4b3c82f0fbd25962468963800a133c38888190fa1258626a859c92bf1c843c9495d8d7e1b3a4adc6cf12b31adc4abc82d12ab20bc40e4953903a25464178790929f07540e28088929b0fec0eb847e8453086c114800c929703640064949929214f42a589009293246c29f8902928f243429e890e928b233429e88ce928724bc4a0c60f1269) (q (ReplayFast.packedGroup 6 0x1dae1c6876a8f0b1b244e1476b8a861f74481457586560d12265c695049a23243c3890680ef0c741c6857504460fd403b835103ea252a239c14b01ee023c01f808b002a004c00b80110072003c3aa84cb0c1a18a431584730c5218ac3b5838d13851dae1c686c90ed609143c289e70f7d1e164f389108ed70e34364831d054e1dac13c89e90f7d11ce1c687dd063a1f843c28089038e10cc23c83b707fa11ca3c2c7dd0f091f861c687dd0d921e1640f8543119e249419585d50f09132e1c6831d054e0a0413f8219099627ac4f389c30d2a09343dfc8cb12261e1e19585d50c1e1e161a2878392de17b2265c31d071a0a0411384cb13851df6355876d86560d72265c38d04fe1f7434a824d0a862494467832b068a1e5440984cb0baa183c3fe85ec8eab1d5445f407785a60b5427980768eab15d41c6813b0272071c06c875500191d7e2a188b48eab0914044456b885a0222239c56b08e615dc49446c984961b2238dc13b0272071c06d871a8ea30bcc3a4c19f01111c6e006824701121b26218836e8d2b0c6c125827e8cab1c8c3ca456b8ad611ce0b787590e421e4c3f083470d2a14721cfc7290ebd0e7640987888297052c454435992aa1fe21a7c31b01110d361c687dd11460cec2a186c8829703dc048808f002a004c00b80110072003c1a6814b117d0a2641787f882cb0874006414b82ca0244047803b00fa0054009801100020f641a4878f0f261cac390879b0eb21e1c0b782b70562155c26f8639099e0a243e9870f0e2e1d0c3a88105020e052c35a839c869b1a841ac834d0c1a1a741cf83df12750d36350835907160cec09f869d069e09f41a68779045623ea1a7c229069e02ea1a6c38b05021a741c58655069a11cc099465587160d4406c800d03ea09241d98941073e0f7c1e388e8873f24ec32782b713aa17c21cec333073a0d72115c3df0c9e15dc11582b686b30e2c2fb84cb06af150c488416582ca0902159c76d020e1c6c3a4428d898a130c27184a2848300f4448422b82de1e24409875a82cb059403e807f007600f4120835506ae08d407b8091011e00fc04580150026005c0088039001e08ac159885b00260054047809100fa01fc01d803d04820d5c1aa89c706b208d407b803f002e00e41cf8909051a183431489350baa17b4294c7f90e3e20744f1428d8eaa09f414689f111290e7e01f8909073e18ac49745018f7e264c35b439f807208d40098015011e024403e807f007600f4120835706aa271c32a8782856700ec159885a8573183431485ed0baa2162159c0390022005c0098015011600ec01f803d011e03dc09f823500fa01fc120800f01220d5c1aa816504560acc1cf83450f261e5439087230eb21ff415c89088597183431485ed0baa23da15cc9df0572183431485ed0baa24d215cc27d04fe271444d821905720c5c165800d011214044f288ee8a0304ec0e4819f11e60eac2b588d9078605ba1cfc0390022005c0098015011600ec01f803d011e03dc11a807d00fe0904007809106ae0d540b2822b05660d143c987970e421c9c3ac87e5139a003c01c808b007e03dc3b5808f007601f40098017002200044c3839f071a1df428e816f0a7615641e18107029613263a188290e990e7e315827d04fe089c4e2889a85670acc423884d0aea2122159c8b913ad08ae159822b07a6115c15887b9105e1e12159c3d9067e0ac426487928457216c11588bf0ade14041cf860d0566193c283c69d12750e7e10d856f04fe23e418d839f0019140613c89c511f10ace2f889d5056513264108786845722fc2b789cf11da08ac264439f81b20e6e04481c70265059603e807f007600f4120835506ae04fc048808f002a004c1cf839b0a0e14044e3887d0d4604fc1cf839b0a0e140401e807f13e6005400b800302ca221a280c03d0076211443d807f13e60a0c03e824106aa08d407b80150026005c00780030a52140443e45298a52087c00680d9017514a644183f50a5207dc4a583508a0f00ec283885a8aeb0c74111838704f1141e03f803d073e0e6c03e803b04820d541ab80f70122023c00a8013007215d44fb89c70eaa141c45f49f780fe00f44f98235002a004c00b8039001e000c4eb8501868a1e5439187fd0a0127d6454831d11f1275e2b786c90ef20c7413c82230432279c45a4779916217dc47746c9912a17dc44f457580fe00f41cf839b13e601f401d824106aa08d407b808b002a004c00b8039000615d41a288b902cb0594280c5ed0bde18e4147877b0e1e1d9c3078242851b088c45f4165873e01f403f803b007a09041ab8091011e004c00b800300021fe43fe871f0e461ee43f18457077a0594146851d0ef614043878743020d15d603f803d13e601f401d824106aa0d6400a8013002e000c000878f0f2a1e5c39587230e4e20543fe87e50bde18e414787790ef61c2c38788070e86041c28089d70a3a1b242ba865893e7000c2ea85d704860a3c4008766917315bc4f989f5044622c42a1813b03ba22e24fac279063a0c5c04485430276072447949f38ade226c44a84c913e308a406c81388993271413c439b80fa01fc01d803d04820d54047801500260044264839b111a27c434f888693e30d143c987210eb227cc2bb89f093e705bc1ee89f18d32224a1cdc013002a023c048807d00fe00ec01e824106ae) (ReplayFast.packedGroup 6 0xe2c2dc87dd0e3604ec09c8169039203643ac80890452003439082450ff6272c165827c80fb000407b803900fa0e2c2b7407d807203dc000808b001e01f41db838b02961a7443b83d5077e2184239886682970edc1e983bd07ae0e2c34e88e908e622aa03ec87501ba0244047801300220902000c0dd01ee0244047803f0116005400980110072003c00088b3029623b41c6807d10ca21aa03ec07d11b623b41c6813b038e022436488c906560bbc1db83d908e622720a5c2b910d6052c1c288c90aea1e4438f87b908ae236c4e183b7079a22740ba819d0269115e1dc84568297052c46d89c3076e0f342ac889c833b07043ef8089062e0a5c0ce414b8772270a000c00102961d6a3c4c43301111e162208443011105d61f780d7001a086414c817507651d6e07b803913be04ec0e788f88ad716bc37944cd884223f20cec14f02e613320bac14d02ea06740444179829a02220a5c001001e00e400b8013002a022c047809101ee22fc4e183cd076e05e41c2814b0eb602242b588d28eb705340e0813501ae1d6c44b800d0ef70a641d9475b8aea1e4438f87b908be1d3620483ae8e1f110449e44cd899a00322b5c5750f221c7c3dc845f08120eb41d7829d052b053c006414b87720f441db889911d2052c47085430d3623720a5c179070a23142ba87950e461ff43c8871f0f7207442c8814b026a237406b853b001a237c14a80890b62173437c845f082e23aa14ac219052a091418b87bf05aa27bc30686450be2238a1ccc1d1026905e64e183b7027604e40e080d702f20e6409d813902e21f7a1ccc3b7113200340448219052a067618b82d2800321d40088013002a023c06e874d13be000445f4105827604e40e387df011202dc215800d053a0eb203ec32d07860bba000c00f0072004400980150116023c07b80dd0e9a00041db83c307b2239c03e88a911f20c7423c807f885615aa03ec47311361f740e388a3011210ac1d68543053a279c44f4001801e00e40088013002a022c047809101ee03743a6803b00fe01f4001800102d21d643ad87210e461e4c3c48575068e041419687430e1e1dec3c28147033a04ea19fc5a50dc50676426833f112e06741cc433f8fbe21c419f8089038e10f442c889a90e3231c44b846710b30ac414183b4909b11cc1f288f88f0b23143c288d88fc706743ef474d8e9a21d2239c13b02721f7c0ce80b70112003418b821908e51f7e1d783b3033e27123a6c2b9117d1cae18b808885730f3c0b482b906911c4e21f83728ab304ec09c81c102f2035c044800d053a0c5c266c21905a5132639588390dc50e66044833f849610ec1b742ef82d20cfc15cc95f0eb10906266816881bb0374120414b81ca04d20a3c2b1056e18e414940dd8076132417780dd070e21340a386a310a1037601d84c9001e00e400b80f7027e0bbc01f884f0296210c00a86a310a215643f187230ffa0ae406e80ba857308a400686a110ae0ae44ee827d049221620a3c14b0122023c01d807d000215644f987df020a1c7c3a187b90e1e118422f874d0732051a264c2ef01ee00e41c584c90adf038c09c44c9829621d2177c2ef029603dc01c84c90e2622c4431856f10cb073c09d471b90d21f744384713829603dc01f808b002a004c00b8039001e1c4c3ca87970e461c9c3fe87e50ab21c6c476886b11fe0e340e780e502651c6e38d838d10d223bc07281350d3e074447a88f313ba14f447b892511e11c6e38d8139027603944eb471b90d221b438d89e50276219400681c70f0e0224306831b13d51c4e0a5803b00fa005400980010aea0d14082832d0e8a051c389874e8993132445f49f382960244047803b00fa15643ef871f0f72000422f840b13e5132626487970e4e1f942ac87910e3e1ee40a5813f01ee0244047803b011601f400a8013007200044e1845f076e0f341e883b90812051c3a6870f0e86041c29e89f913f6039409a81c103a2228c4708089052e0ec24fdc69b10ed27e61d788dc8ab3052c01d807d0026005c000853b020e1d0c387874d029215642ab851c93ef039443a49f3828e1d3438787430a76041a44cc3cd077222624f8c437087202224f5c27f03e20a024f4c42906e5275e0e788ee93ab092c04444c9829600ec03e8015002600041a4834507720cac2648146939f0a6416a49cd879a0f4445549c783a204ea4e2c2f90111052e01e814b11211d5e4178756938711844f683489327111c1b9494b849e09f2177c03b10b5052e01d885b02960bbc1e7808f002600541a4809112961e424c3c699127513262648104899b133423042ef85de22fa4aac7fd0d6e1c8c41142ef81ee00e41c5813b0bee24440e4813901b2022c007800d04520224122827905de07da4a5c71f0f7211824a0c6f11279115e205845685830ed416083ae924b12ac29a4911924e22e62a1891491071ae432786ce8a5314a44ee45018a02118240fc6bf0da11fe628e868d0da1052e01d814b10b51f8640988328f7f086418b824504f5052e0a588f88ed7091c1ba4473848a09e21cdc9f50501052e0a5815d01ee00fc04580150026005c01c800f071a0c74239807711661dac47f839b0c1a1e1c46486c90112071c09980db001a086412382788f0f1aac195834509971e4438f881d0d6d0e6e18e838d050209fc1138219120a003426580db0735))) (q (ReplayFast.packedGroup 6 0xc843a088eb0d8e14242b081dd0632111c4fe88d2888f1bf4223479b87ba034451847418d8e1d044698a5f14cd1d06416831906421e6c1fd86c70a1207743a0494d822216c4298479b881201fc3cd88d2905b1b1c28481dd0ac220b44a68a7907ca14ec4698a6714f629f640f88370f821e6443a80d10ee929ee51e88de94f31b1c28481dd08fe1bf4469856113fb0cac43a893d07ba034435c8a30929b27f4416894d0dfa234c533c8e70f362986210893c93fb20b41fd89ad935a258614d83ac91d71b1c284896113e201fc47588370f821e6443a83dd01a20d0c3ba832b118923ae2b0881f14c223ac1ee88398d721b42416c50914ce234c204879b865614ec2b086c711ce297c48f86bf078a207c49e882b105a20dc41d882f0f821e6c41c881d0f320d7c37189fd01ee168429bc4ab0a6d299e19d86c700fe1f760ee84fd00ae02ac533806d00d6156c2e8846d0fba04f405a80f494ef00e409a4741811205341d88299057a282c0be4427884e1d040404739901a1ce2296c52d0bfd275e35289d694eb150c2a4885494e707e413d4a71841a2292537c32b112d29b62a1853b123501f603e82d68abb15741d74a6b8d521aac4664a6980da05f2533c0ab09e201b42ce4a65881211fa531c3e5085e11fa530c9ad10cd297e284853b0a92247c42d81dd147929761a2865504c9144e34885130bd9296e086853294b3044c29949d586e60dc408789d4949b092c1b844738d7211ca0eec1cf03ba166a51fc03101e919ee526854907b6158447c885b127a1ae435286d1105a20dc41787c1103a1e642a289090cf627f649a85430a76249c48f81dd0d6e185c448838d00b604ec09e8113017a25ac469467b8a12150c29d8927123e1adc255875b0d8e183451f8a5300b6015c2ce8a0309ae224433d864111ea022447383e713f9295e0d3808894ab156c29749398d4a24e251fc4ab0eb6294c2628a0309ae170c27e867b147e14da529c4e909ca12fa528c4ab0c0a14dc4d9c66f13650d3e23e8483034e0d3a527c43308620222526c549146e23e437e885b03ba15144848a4d09fa27c45274a3d8dfa16bc2e884fd1479293e52685c30de529362e885af149714ec48f4a4994121c841a04a47842608144464a458656266a521c54910b528ee191834e888f1bcc2e18a3a888b111422380889483044c09d4a3f8222022251ec9f10de528ee2e885b3011128e602a80aa92c3134c4b04a378a86249a51ac64f125d28ce089891e8b3f093433e86068b37167c268859a94630d0c239c79308e61b42517c641054528b614d84d69457086414c82d294530a640fb4a27829e0602512c05904fd288e35c86e2944301b45104241820a0904510c1cd030d287e413870900091f1640c87c48e5f206439746c987021b2250ec6bf143715c43684a19870e0d423ebc7d7099d285e11a8378942b17543098859139617aa509c32d07720d0a508c32b06c11d261ba837305fa1d2240fc3c5103d283e2048378941b0fdc1a84a0b81c2035c0064a098d1e1a4c3698a078e9617aa502c05b098527fe01c89fe940712ac3024a0186561fe24c5c20d0ae91dd61e2898a8cab19543ba49ff846a09a24fec42d075705341d547fd83a601fa253c4a70bfd1f86190831901111d2e3f087fc8e531ca43a549fb8f72116a39ac735010117ee2ea85fa93f306940ad47238e461dd24f9c14512c527be127837093cf0bd434049df822a0dd24ebc6ab11ad1f463e884ce93a306d422d49cb85121dca4e2c1130a6925be05c896e934f044c1b949a188120dc249cc6a712711f9e089838506e504b609682788fa7091c1b84207840e09aa1ddc3bb08b11c5e3f384cf0e2e1f4a20ec239083a0d724b7c1a102b51c863c987950e421c8c41887fd0da61a2c2f548f58782238a479c3f111db0a6c16c48e3865a266a451c1c9134122760898374913312ac3128608912f1acc11e835c90e317ac432c68b0d9d2166309823d04c9213611e861904cd20d64a983408ff710a41d747f987b60d023f2c0b70f7f15740ac47b383b20c8c1c684808e831ce440687b281ab001406a8709104e1d023bcc231044200323aec1110a651d6e2d5852e8eb3043c0444755934e1e92393c98f0ab11c7e028849909851c6e05282f501111c2e38587cd099d1b9e08989248dcb0cb41dc83408bef17542f5456f896218a425645598d721b3a239c8211061115e31e868106020bec1d643bd834a157c2da434d839a070404442ef8dce1a1437242cb8d8a0e8215cc6890d1e1b8a120c06d020908ae2f6819d92de0d020bac7930f2e1c8439388310fca1fe20b4c6b108420d7a01ec68f0da1000601e80011121052e2d88088820b00fc04480dd829a10f41d7403f852e00fa03ec29702f101de0a780ba80771f3c26740018076000442d403f88760eb2008c7270eb9000606e80f70122023c01e803f011600540098017002200e4007800106760e2c03e807701c604cc0e781d10ef2150c4794077921204141c585f70676052c2a1877910da01dc1a683df1391052e0a5838b06761c6c4798755069a1a741ef892882970e2c3ee88f8820b0e2c2fb833b02961de443689d102d21d7434e8727122e20d42b886d10d7e23741f181048297052c2a1838b02720364006813b06761c6c47987550d3a071c1a68929011208ac12289ca8297) (q (ReplayFast.packedGroup 6 0x1bfe37d86ff125523f64e988fc952324f437cc6f9124d2a3e37f8926951b0c14132440d8612103422c418f831e06443714a89845e0d424d7c3b915111cc64d7845a8e171c2c3984a8b890611f421987e09513284c2088a8894e3081453846558caa09aa544c9ed08b5045e08b8534950f1c943ca4a858832106c38c4a818baa184c2f54a7b8d8a104419f4a6d841217aa08bc1170b6a14ba357c2fd04b10cfe357833e94c71acc11e86130baa17fa530c7f1068929462d185a7137928be1868061056d198e331865f09ad20fe41f86e0940b1ee44a8899a93c7032c1a149d58102203c33a4947894a14c242ac63b000a1dfc14743bb86160eea427c28512e920be041832490531ac41ae416b8ae206e40b54827924618744454819834202e408e481787de01b41694273846a0d8407b813504e604da3f9c6b91036209440e89b912d22604511845b08b21b440c885530b52024c38e87f2902719e432146eb8ba61bac2e5472b863e1caa406c42907ca0e0c23c87e1021e0dca404c31d071a11e2402c49f006a199416d48038a4602dc1d747f586561d941a187f192a21e723f4c7e910aa153c48147e98a9a152c42747d9887e0ed23eac2c9058a00da3e3c32f066225ca3e0c14d087a0ec218cc43f0759054e1f2831906420eaa084c10902a602ea1d5c07f075602223dac6d50d9e159c2bc86bb0fa11d96195835e82af055c0064217943e25cc3b287d10c9a085a082c3ef02091e063da87808edf1ed43b747538f6a1d4a267c7f1099d02063f88080800b1fc40024715901a1c523d7c81910091da640c87688e8b20643a247a790321f1a01dc82900750ea641483a88f1720a4404477790521eba3b1c8270fd11cfe3e087768e771f043c54697905e1a5a0f7c82f03dd1cde41787a6812f1fd404b40258fea0092270c81309c11c9640988028d2f205c34b44e18fb21382267c7d5099d07be3b181ee812f1cfc04b40818e76020238cc737010100963928024800b1c6400247158e2a0012479c62514a109061f7824090770e144ea48218d4e278a40ac65f11e517de30785f682d30ccc0b4469587021a523f2ca6d128d1f7617d8a2e8f3305dc3f247798dfa298a03ec07d0ef21e623d2c5d50bf91e6643a85770fb91de652188f907ca1de41c1842908f11de603e87790f32234a3cdc4ab14091e6635c832b0f2221d23c9c7470e731ce404047918aee1e6a3bcc8f90a8624f4531870d8dfa249a03ec07d1485142e352893c889f093418143a98e1a001203ec8f907f6052c03e838308f2102421484310866293c0368a210306035c0ad84d515020a9203ec8f907f6052c1d4847f146e1bf403e88d3089e275c19588e714c2142a227c8d30c8a24f447384210f3101f6227807c8e9f2244330c61d125d113e330874f030d0ea647c83fb0296102422789f113ae2a141d4832d0a171afc53d8799078a1afc19687750f1e1e443c9883b105e20843d28815103a20c41d183a10d6e207c09f82830a16060416a869701ae177c3bc43a98752239a542c3a908120fec540c64511ce1e6619686bf078a1b3c41b87c10f321dd453dc3c5017a145c0c0881f027e20dc1d187ab8f821eaa470c5b90e01113e1d4840907f60214041806d1442113c0c180bd01ae04fc0ad855f0a86238437e85cc91c3233c470832b0d7e0f143ba83a3100f1e3c223c83b0f490ea61fd842f00fe275c0368a2101ae0384403806d0752224422386b70c3a1de63bc892e888f20943e08799088e234a403ca2b00191d4605287508f9b1a4c2f54709800a085c38488270ec9195e26787cd104e201c32b44c98b421322518c6930689267e18f80888e9f0fbc3a747cf9076267a3c4c0f7046a0d82330c3ef01ae038400682c385320eb203ec3ef0cc21e2403e82c3075901f61f7807d03051e261f7806d14420b5c06b80e114611d3e16483ac8cc30fbc16d806d07de0b6c16a8071052e0a64044800d029a035c08480ba8cbb198432e84d68e23052400287110e9d19ee27e85ca8b8b133c33a87cf1052202a2cdc9b91035111e1f7806d14420ea405e81f90ae90ea61f7818307520b4a0eec2190019052e33d814b115106b6191831b08fa070c044414b888e15840d688f914f617140ee8a7b0d8e14242cd831906421e24540814b08ea022453e88529503072c04448538a7615244294a7d822e0dca0a5c6c70a12166c0ee8319064229ec1f287890aba1674272853b0a9217440a5885294f7077418c83210f12022408789ad87060dca416c4ef09e20b5a2e2ca7d0a92212a0eeca430d8e14242b081dd0706171423c83e50fbb29f447345c586761424363859b0ac210a452787dd14fa20b20d6c447146e23e41fd8a7b06320c843c489ad0ac22a040eb838308fa17140d680889507044c29849ad87f629ec18c83210f1226b20d6c10f035a05dc09b4a7b87f6075c2b08a7b08f20e0c4d68a81903e20dc3e087990eea032c42d49ad935a239a53fc06d149d29ee28486c70676293c2a2854912121f7442d4a7980b604f2535c3ef12c1299e4ab86cc90af2114106885694bf015c5274a3d841a24ba518c299001927f631e86f091d710bc49e482d8a8a236a223c4470ec31514484473381021ccc4138760888f19ec47c8a37088e290a3a0c0850106113a223c8a90d8e14240ee844714d628f44eb4447905a) (ReplayFast.packedGroup 6 0x2ec2585c89117662c2c4a74bb39122067c5d881cd01122c2e21d8b0b12752ec64938baf8a9a216a585c93d117e23e449a8b0b11a50886110865d05b12eb65d188bf12760f4436a883713560d041958a0911a12eae0d1875105e602240508135027a0da440c4ba98d720cfa5d3c29907de0eca167c2990ef60fbc03a806d09ae01fc3c283b3034604142268b4706020b3c321481785320fbc10c881707662d1c5d2c1a301112e761798b9c974722444978ba18c2624d25bdc32b16f6225a5cfc29907de2d1c1698b9d82a61132023c891008e1956497861f1211011e42d88bf12120f44023865506912e6e2108828807b25444c0803d06852e661e7846108b60d241a08311150a2e5e06687c68ef70fbc0a8877a972b10bc1d64b9388560ec25c8c96d0bed2e3e10887c6971b01c416d4b8b8102203a14fc42b053e0eb25c4c29705a52e1e0a883ae970b18fc1d64b8383a601a40c34a57890611f417980a114ad289e06c83ed03a2289a064c3d101912e06326856d0da90be65ae837103ee0be42254b7f841607f44b941bd8e6606f25bec2b9112d28a610c8a28960308342ea832b0d6608f41b0879d0f420a243918725160217b2543c613150d2dee3d187fe95ab1ac456a4a878baa1acc11e898b150e17fa5bcc15103092dde31f83b4900b0e3402a81328cdb127440246678cce134c3364b018c322c02402c02f10092c563598b1487570f9c1d54a1d879628725bac6ab0d6d05ae1eb816a88ab1ac422a48fd8cc622a23f1c0830fc51bfe37f88fc8213036c0844b7387de0a560c3818100e20a525b8c1f504b1298619580cb14c20d825b7c2970759156e2ad85b696db0a6c1d94b6b802603525b4c98f0da92b7e08e813a83430ed40d08ade83cb0c8c0f247a788520dc22d2c5a50b461e9a5b3c0ed01be003253eca4f14fa02225b2c24b16c710ec1b841ad835a11ea308c3ef029e0612253c6110baa129a5b0cb4316052d7e243848b12c52d761ba81a706e12d6e2c98b598b06135a5a7c0b9169d26ce2558a03136614ba5abc6ad083219cc3704b558fba1bda5a9c3d511052d4623c830316311006200835088ab0ccc210836483cb016414041bb837611541d081e505ba25d25a7c1a102350a2e3e8828b0e312d361298374911704dc013813a894700ac2514539910e222c29c88888467001c0058232933f0bcc4cf4b4b87ba0f3c47d4b498d72286a0b2c22d02c92d1e17c82fd03ed2d161e383a296871aec32386ce968308d413c45d98bae176259fc38d06460c6c527808906ef043c1bb4b3d8216279259dc203042a030410b4b058ace2c1257cc3dd06920d0406080cd0d1e0cbc01e89730d9e159c2bc8af89673084c32787f90d1e1b3a518c485017a28c42f64a1f89ba1f0e50f87c309252cde01e8340966b0d642f54b338cfa10dc378494b870a252a565c4ab15952cc6074800c965f0e14087813a8ed31da438c4b2d818225ca595c4130e312ca63e38b20964f0b8c16f85fc964b093c1c2837096471a1c349861d041a20d435b4b2181820d0a58fc3410d2617b258ec20312e52c6e10685f09633070c0e9808889e306040be84f100f12c5e35386170d6d2c5644b823d0d2617f2589c6bb0c961b3a3a5c74b0ab12c4611c823712e92c3e4bd897d06c217fc586c0f7094a14d2585c23d082e1ac435c832b07a21db412f879d106e21044a886cf0da21b8451189911336137c33885530cad097e195896913561e8c12f8458907f1ac43048605046a19bc41f876c961303942914b078ac62c1635e86d096071b4436784df0ac61f4212fc35d04be0d02580c6b3047a213425b85fe95ff06ec4de4afd862206ec23040c986920d0406487c68f9b1f341a04afb8d161b3257cc6470fa12bde015803504f92bd604c805c95e714cc1ba82fd0356112a578c3d508b12bbe129837895db039c0064ae98d822ba2575c269007204ea574c6c313792b9e07b853095030834540499186562642572c1d30646120a571c7f106c1276e07489da95c303dc2d0853295bf0ed41d683e702b12b760d9845a8e2b0d841ae871503321d1c0834adb87a20efc45740f5827604e40e680f485470bdc1514ad9829e0eba56bc6b101a22b5a151c1f505452b5e1e784170fe92b56195841706bd1e9e25487a70fa12b4e2658342958b0e0c527837106e609543ac46498c922b12568c37f06e92b3e5278480959b0cd419b83a8959716bc2974ac987f6120a563c23d04d12b061fd847e8ea71d4c327896d10661b3a536c98f06811d4e3278a6c82930e841d1863902921d4c3eb491b87ea2b02481c9030956246a562c5d714d92b0e2d08a22958311f4241832113e1062e207818b08b52afe17582e304c92af635f83cb1345062e0c583a295770b8c2e24ab9860a299255bc5d70bd12ad6484891f1133226449a441d86661072559c265046a0dc22ecc7d10bb225ca558c30908321162557c00d00e2061a556c2530c0d2aae1df83c511612aa62a48914954f0ccc44b4aa58822288a551c3f710e92a8621086e0862b02043c683148e2f21d420088a88af71c5c2bd4a9f886a0dca549c5d91525081e4bb8458808307ec4b98041040d07ee0fd823704c92a7603880369537290c48a4a998b421b8a54bc6870d6d2a5635588ac952707fc2f549d38812285a495c265002a09a21ddc4110775)))) (q (q (ReplayFast.packedGroup 6 0x191c1e885650fa211643dc895106820d2406987c683e3224447c892f126a24f445f8a8107a21d2a098c429026103ce12d84d3008e0fbc004877b05320b3c110800b059a054c5ca8a2b05ae0b4c416864509ce07e410f867f0262102403f81d30156061c05e80f300ae234c4488ba3125e22fc4c5878f0f2a25ec4b68a6f0be2244c244890682630a641f782cf02a60b4c10f81f104b60b5c273882d008e00240058b5106060eac58c80ab030e04c407942cd84b60fbc14c82cf06c60b341b387510726086438082d9029a18ca1c9c36311210d9e5158890859b0d8c1f78299059e0ec40a682cc86c70fbc1b3836305850d9e10383ef0ef60a64167822105a607e410f88f911ae22fa1b1c25d04b60fbc3bd8299059e0884182875106c60d9c16c864509de061c497893511a6038c4998a1486cf0c1420483ef0ef60a64167822106cd0d8e1f7877b05320b3c110836286cf07e410f839286c70c14204825d174623e449a88d310b608f4091425b87de1dec14c82cf0442135c161840904b60b6416b864303f2087c18282f306c60d9c3418319072724d4469892f09ea22fa1b3c25b05320fbc1d9814d0a36198a1b1c29907de0ecc0a682cf059b1c04448425b84b61dec32283ef059e0a641d9814d0e020b0c2048221125e23e444881530dd610a41698ba3126a234c0fc821f0baa22fc5bd85ea84b71dec32283ef059e0a641d9814d0e020b0c110892f1122096c33082cd043e0b4c0fb8305046a09943b987230512208c54b85ea859b0fbc3bd8299059e08843308207117e0b343f486db1271096e1f7877b05860a6416781f905a61d441d9814d0e02114440b80a903ee088449982071122011c48a84090d8e096c18c825306ce24f4381893506a21ae435287990a862c5c493881b0992173a12dc3ef05320b3c3bd83b3029a1c040fc81f7046a0b0c1698305168e08844998207125e2244204804711a62e7c12d836301c6216c30e812396ea206c412897b12d21cfc09143638ea2245422886c7030e0d442cc8393175616bc297854509562422091c45f06b6048c134435b86c61a241ad481785a607dc17883288fd31ff41f7877b05320b3c110833b12660fbc14c877b059e0884103851b0fd2235c40b494f8f2a257c4b6883110e1235e1e886610e0e234a40bc6eb11f11fa63fe88908a371ff444883ef05321dec1678221125e1fa41f7829904a607dc023877b059e08840fc83190dd6081c48a88f9127a0f4435c86a50cc21adc5918825103a26ac1448981069217b428d86d08fd30a6412981f7043e22fa3b8c25315de04ac1b846eb87de1bac21482c28dd71bac1f7877b0532054c3fe82cf05a6087c11081f9117e224446986610f0d1bae14c82cf07de011c103815305a6087c3758451017a061c48a814b117d1bae02381d71221198e14c82cf07de0b5c3bd84d70586204c5ce463389de060a2ebc6930d0e0d7227ac859138229ba103c77b040e198c49d42078bae24ec14c82cf07de0b5c0a982d90432087c0fc80470ef608840f083ad08121d441798891117e24541948661014202a427a8319127a1a9435b881b104a20744dc89ab0512081c26b86330c8619bc370868f0d161b0c1a285eb0bda034c06284dd12c513d645f88d3071e1aac5ba8787103602f4065897b09ea216a2ebc3ef0ef60a641678221125d13d609980f70ec9081e2cb84f51462061a023c69b12760fbc3bd8299059e088410387fd11221a8c023894f0ee207dc0fc82d70c8a198420485f5117e24bc16686db0d721a9435b88171036209440e89b90e7e0a2451186e1157e1bac58d85530bae136c2e242cd917e1984204893d059a0c6447c88d307a2267a166cb95085201fc4eb88d703a6205c3c380bd0ac2061a023c299040e1dc40fb894f0ffa0b3c34d86a307de1dec110830502a60b343a882f3174e068c04480a9147a102402381870ac2164c3f4881309ad1fa647c8117917e24f41e886b9130a1162023c1a303ee07e400580bd01ca1e6408b881309ae13d424a804711f1045e1ca844d0e0626ec2e9811709561fa251ec69b127528a62c981868ee3253c20482070ffa0b3c44886a307de1dec14c8221046a07c412982d305b20c1432288bf0ee224ba4cfc6ab16ea097c41247718c3a083413287710ee625ec14485eb0d261a1c1ae88d2929f0fbc16148c7869215d441ac3d1118d0b3e1f782cf05851ff61248a288f872d7c3e1470796ea0cac41a47018e5628aa103c3ef040e0b0a375c2d705a619140fc85ea86b30d644ee4207859e1a6c3fe899f040e0fbc3bd829904421a8c37582d705a619140fc8ba3129e10a45ca87010b162c2a375c20705321a6c3a882f302a62e9c0d1808901521c1c381858b0dd5267e16783ef14560c7c1798ba5174d081e16783ef174e068c103899f1455081e35182cf07de1dec14c8221040e24ce4488a3d117d081e35182cf07de1a6c3fe8ba703461dec14c8221081224cc32282d7060a054c448893b117e23e449a83d1040e2c5a499c3ef0d36253c3f08932929f253c21f88f917462eb42b08b0b830e02f445f878711a5253e5d18939927224bc49a85f78d6e0d642fb493397460fbc34d8429172a01fc241839101ca28842b089391276205e35b881d05122604366868b0d7217ac49947fd8d461d4440b87fd161611043c2894f039a) (q (ReplayFast.packedGroup 6 0x25f42a185f5059e14f448387e51292228449083bb008e0f4441c800d0ac2126458449078bea2ee43ab8b9b113e0de429a8235094a1a7c2ff85d51149235e0ae83d1168e241c482475787de2ee45cd8ba28b2b0c2c1028b4d0b2a09aa131c30b040a2d341318595835e29da167c82512d20fcc29e82590fca235c4a483bb14e2165409a8499092a061c02b800d059e01e212ccbb91736096221dc3f11745006e1e781b9081210f421d845b01121edc3dc808b13721d5c4a8816f06860d2400d868f05721f1c5ab85a70e3109661f982589777206c41289b912d21b8c2dfc5bf08b52e6e21e843b01122d6c5cd48d7835e07345a688d71142041446f4b4d879a2d3225cc4b911ad2ee625789c4976f00ec4058676976b22dc1e7886e9767116c22c8093060e06f20d9c01f07720cb420886c51036209422389690746235c0d984588dbb01540e681328bfb1a2c36e85fc8b7b16f422d46af86ea1abc1b94bb188b2116c18881bc95ff2c4c57f8b4c975b07040be441b879a0c2c5cf8205169a2ac420d826b174f023c0de4259974e09625d1cba304b12eae4e589ec96d70d24135832f06622daa5d4c8b710de22840dc83cf16992e9e1f98ba294d3053c534808897470de40fa83ac973f0f34185845884b30de41d682f704b1286e35c83d714352d3618584609597116c0dc8a6d8a8621b251bc0d915d928665d485431219285605680d4941f0e14127805b0c5209fc18289a108b127b61888a84939b06c40db871893972dfc3e0492988362b723e0c7c10681248e20888d70b7a288a487c92114f623a2481c903110d241607282409207237419686c50822235c3728a130746116410581b2919f2d340064827939a23041ea88948d1321f41e888928b2f165c03981868a172b6c46c88c08097012c00644b993da1b921ddc10b00ed0be610286e513da0eea08ac25508760de205dc115138202ea10dc37d049e086c17c448b93ca04e4074876b0019078635389350d56234c5078a190226222c0f08890836702bc0d941e18d56234c50781e10a1610d450c81131359121e3f088a880df01bc0c341e183c2283c35588d30a1628642d78a5885171d8448a41e191f228dc0f0422b879e21d20f0ca19173e283c28586ab0d0a1a245658ba303c2234446588cf11aa187410683410456257c242883113961b4443a85611611078612e850b0d521a143448113120a209c4948923121e08344e283410456240c3c7879512be12142458487088e1c8c41886d10ac212e4291826b04ce03a407280db062208d40068875157e0de40f088e708120a2a482c6e7174a285443a854b0d122414485820d14da272a5d2c54b11fd2856072854b0caa1a143448905121608341a0822b12be12144188a1497470edc1e883cf168e20d44cf88d91136039421f8961120e0902565c6c714321aac5d28ba31596232a5d2c69b121d2e8e50786e70a961a6c47f4b9f946e2e5a5cec0e100962e6e0e68134972f1a7c48a4b91870a093c1b74993821e264a5c6c24f167e09fa503ca070d9d2dee08989e8953b038454e4b5f8536204a145c6850d120e8c1d08143028a05044b9828a94e31654584483b81c20032343c445107508ae3438689045506ee02b8a70836706cc0dd4b5b80ae0222538c1cd0279283e538885a91170e1412783748ea3013c44581390ea200c413c49d38cde180c50782ee84c711644e982628adf182c2b7860696a3153c4844b4b8cf2182a46cc33b16962aac1e888d896972d2c47d486990d20f3c1dc886696970ee44744b4791de0f4448b4b2d91de0ee446e486991b20f0c4344b0b925e186c4844aef82a2135a565c69b11a92afe21f8378952f152c4844a15942a1b42538c54f1212142c52386a70d5229c24a7c94f068129c648f8acb1269291e2a68926946312642914a2b8c42242250cc6a9123d28562b08522941b18e432b487b948e29c443d49cb8d0a286a4b8c971068123de49b83d111ed20d641a88d493830ef4299489b939a23ec1ed889a93771274291499f969621dc1e888688abb157426b498580561282239c47306810dae255853506d618224bac975121125fe4e585ec92eb151c48a47058e0a1b6249cc4970a45241e48b8b5b10ed235e20883b908b520b620584589013073c404482983c625d2411c0710309205e08083a88fd3073c23c47c1972e0d223ccc07101c2061a3bdc0e314191d2e0fa82568e5f08141a4470180921cbc38c46eb8406258a341c0210f8d198e11e835a8c6708945c645f7844628622ccc333173513d6106826689b30f442ac44d3965a1f42264c0ad06c10eae18789bc8727183c2fb43678656105c414436397221e5207cc33701f20d8216cc33317360b364bf86b684b7161426b422187ce2b9403f81ac840f0cac1a0413196ba2d94044412381e61fa428d86eb0ffa0fbc14c82cf04b60eb420482071122234c47c88bf043e0b4c16c81f7060a1d442778235024604c2103c3ef05320b3c07987fd0ef608843a741f19176187443e413190b6038c0c340f387de03cc08bc409058503ce1f782cf053203cc3e087010632096c26c84d3040e1b1c023877b04422e8c33f8131022e087c16982d9060a13bc273870311f2245449a893d0d5a1adc2a18825124e25a42e981af08bd045e1f7893303e2191416b830511f224bc48a88bf022e) (ReplayFast.packedGroup 6 0x3d428581170a8614f435b860d122a039443a81b9087a06cc12888bc822f09642a1852101ca045a07ac0f50a86152c29e86b70c1a245407288750366098e45e88b70dce22ca0d9c1b901ca267c0d9891f04a3036c07481130a6a003429985a1155a1dc44e984090e6106ce131893681eb209440e825912d226ac4c081b301ca03a406d887701ea218c00683d110721dc420485bd0b2906ce12c8a6d0ebe20744c0882512d2150c48b8a0b168e156441c8123156224a426f856304a1037634d80dc81eb22f407a887281bb03743f2412b8a86244a06ec69b01e6150c48986e7174902ee05d822b017603cc447854b0dce221205dc43b017603cc06e836b0d6d02ee05d812b06fe027c34e881b1372243c2a186a31432104446e412b903a26044128969103626e405d81b30b361364285812a8b3722bc53d88b68367206c4dc80bb01e6044c26c85330b4206cc4578aa5118106ce40d89b9022614cc2d0859b0dce20944d5854b0366236a2cdc937154a239226cc69b09b1148641289ab10c6219c0d9ca1303661b9226cc0bb0a86045e08b88b4817702ec1bf809f0d461f92128caff113d02ee07980bb04a214f435b80dd123e0dae306809f06d628aa131c1c1106e2d2212cc81d1302096450d88c084b307044124251904a22fc0e0c9ab12d203d205dc53d01e602ec06e86b70a86247c31086e711fe1a7c32a41158d3e247206ec6b70c3a150c496869f122502ee29e80f3017621cc43781130a6a12ac2a5886a817720744c0882512d203cc08a88bd116e044c05d80dd1182166c4948ab10ab220e42b0856309be2bfc1208894822b03cc128881d130220944b481150a86248448683d109b220e44948ab10ac2158c26f8aff1209045640e89810512209408980bb04b204542cd82630a42150c41c85610382148c29a848509561a7c12088a510f6195428dcb230bd9070644f851b07de2884006808900e207040c34521822a22ac28d83ef0a41098e39f896904c5166e08a83b7104e146c290c00d00e22e7404483bd829a2eb212cc113103a26044128969126e23dc3ab84d9107224a455888a70ac6137c57f4251923e03761f980dd0226096408a8089039a04d404c89c102f903ce079892681eb0f3c07a812f93960cc459040f59562273422d89ed08c103ce47c825101ea03cc09780bd01d603941de8875037214f421ec8df135e22da1dec11315e60dca097c25101ea1424079812f013e1a8c16788e904550b3e29e88b684a303d42cd80e501d603cc2fa812f04a20b3c29e888910d2255c58b425181ca044c29a837506e61abc257853304a22dc4204843d0b420ef40448b5b02760ecc0538521076e131c2ca89e08b3703cc04f80f5025e08ac351859a90d324845a4886e8b37027c58b882512d226ac2cd853d116e21bc5da89068b372c5c412873f1356185c04f8509023e057429e8949124222dc0dd83d114d60414450412f8d3603d62cd80f510d2150c44388dd122e04bc30b8411077e038c35b8977159521a607a859b0a861a74097c12f116903d607a80f30fca17d4089853506ea0dcc35784af04a2102421e808916b604ec0e68543110e245c43686170d720f5c5dd86b681eb17d407980f50fc91cbe1e6872e81eb044c29a86af06ea0dcc257800b0012094421e808916b61a7407a459b81e61f9404fc113027204dc04f874881e703cc47c412f817a04bc4408887135e03940dc885e825f02f458b8825022e25a44d580e5142621a4483886681e703cc2a1837f025e21f445a88af082214f445b81130a661a6c2d08b171182166c511412f81e6150c09788e91102221c449853d0822222408985330d3e16844468a230b362082474c8d9162e23a408b412b921e20e4491812a91d32c5c40e8981104a26ac4b4881b13721a7c47488391246239a474c8e912620eee10686e4825f150c09783698d36221a115c53d111104be0798543162e1a6c08b412b8a7a237a08bc825135625a440d8447165a240a079c37f117e22442a1837f0bea185c58b882512d226ac39f812f017a04ac0798117133e2ac4494834306920cbc198820b07522bf439a41178bea185c58b882513561cfc07980bd12d2206c4dc822b14e20d0c1a4868f06620eec1f881170372116c1b48460822f21b443780e901b60cfc08b800c94e317d430b8b17104a26ac39f80f3059f14f45da422b817a08ac16781b908b60d0c230833117550da61888b7f15090b3e34d886c84570edc1e683cf10c221b407480db001a14cc14c83bd076503ce08f815d01ca282c079889f079a29aa097cb17104a26ac4b4854306fe08ac089810b021e04bc1b482cf14e2267c483853d10dd29c658b8825135625a429e87e512922ea443783f1058600fc0dc8b99001a02240fc806b11af126401b42cf962e20744c088250e7e26ac30b837f023e057416788d70a7a1f94490883914d61584482c905114129ae185820516d6266a46bc82714d6235a167c69b0fc908ae167822b133e2c5c4128969135621d4483c1b908b611841888b99150a082c59489ca8b2b20944b4881b1372288c22d81b910ed08ae1678617162e20944b4873f0b2a150c115843b8a7a247a1ddc53d175108ae2fa83bb07e200fc21d8409087a14d42578b5b026a06bc115845a87771a6c44f42cf8c2e2c5c41289690e7e165440e89811036))) (q (ReplayFast.packedGroup 6 0x10241db837f03ea07e4200473181c604da382c82b106e26e44b4819114451b761d086af83d6090a14ac12305291a262c0858f0a411a0e0c680768d031ae41d08a0d0ab10646558845b03222ec232ac6b9038220dc2fd44a783a2038c09e440380b618a4255879b098a0a3425384fd01ce2bdc1408351049a100c19340c381861472313c055027911764518137027a043c5ad43d387a606dc22e409f8226027c3b58a3688bb0c3c22e42cf84460b3a2fdc3d7134516fe2b286d08b4f00c400643738fa600320fac37306a2039c1b883ad03ea00321b9c10b06e5166e36d84510b350bee17d82a487572c4c1d545a3841a081432b459b803629d2229c6c30b461b8a200c40908a62aca167c0e3080109665828b3a83e326643278b6880ef007c3b280ad00ed006e00d893c80ef116422d80770ed904563c7882b12d6145c41c40f58432092413d407785be024c414401b8036249a023c999131e220a00dc8f911721a8c2ca88b90036011c1678945082e01dc29e892101ea045203bc3d104b1011e00d88b90b2a011c2d388c1115a1ae420b85fb1182105c0f8886301ca2b6c413807702460034027822500e200dc24c859a8b4f22e400d8595008e234c2d3841712761ae42fd45a787a2267c44d88d901ca048c03b800d009e089403880370932169a07ac6b9177616fc35b8559107217942e085bb01e917ee2df86d10b7617043988a228b7f20ac41b89b912d216fc511458586561e4218bc071044a0c5a2a9c0e310e912460a88585092114b630785fa862f27d416d41dd844a077212fc3171711086e35c841704be0cac1e8852d104a20dc42082b90da215642a986b70dc215cc31a861d0cad011e02389268257105c30b8b171036209410d873f025516f657086e2808f011c47c4563875a158c1d9436b83720f5c22d4047808e10ea098c0350019011e02388b90f92165445c8047003604c411541f1837215c41b541318d46047c0988417118222f434f81f10d6e206c4dc8a230b420d6c2cdc54b116508ae35188ac808f006c0238595045625142de82598a7a2482098c41702622c5c10d881a808f006c19d88b90b2a011c43f86891126105c35c869f111a096441086b7111e152c3068885095620fa12cc6b9082e2eea023c33b0b361a7c2de8931008e09642ebc61d0d6d011e02388768b7b105c1e8852d04be20dc2dd8838808f0cac20b82b90676142408f88ab1262187410686b70e0e1e1c40d850b12f6115c0238ad506ce00340568237001e03522d3c54b1215166e41a88d50d721a7c468861d041a2c8c35b895b104a207432389ab051226045818341118e1a0c2f645958d3622e224dc49b0be515be3ce876501ee14ca2b1c1a302b114e60738a888a5b105c12f88411445096e11b8a1484a30fcc06b814f15b20ecc14d829704a205f40c0807504b514860a78b6d09ad136611e86170c021cf42528ae6897308f43d2431381021e34189421f843e273a253c28d006a130a0d9c20f03650d6e4dc897b095614dc07b835a892f0bac1ae413182622c5a1adc35b06be08d434786e10cde182a248c0e11045029602880a488af035c03b444d847a129a225c311036e117a21ec30b07a611621b5c3d706d50ea6068896a86d7262441c43598d162cd21abc02f0941097e1e8825e80ef043403b42b9879a28145cf4251833e1132118c30b15e1086e4be897b047a185c0bb86630bae14b2095c97d12f6105c11e889702ee198c58a8335066e066c33981070e861d1c09583a883770d741af8101162106ce24885ec82ef25ec4dc8b7c8263185c20b81308273208424483588263209439f881b137225f44bd823d112e198c58a8337057219cc2d381070e861d1c566812b8e720c4449540bb84260d2200dc01b1279029624d82311539006e00d80bb070a029402780550d4604ac1278ad10262042c10d800c825702ec052805b095e04e2052c0bb070a006c052812b0876249a095c385022604ac04f4139938a1f92095c76b15d9029606c810b0271006e49388f90176006c1ab80a50fca0e14072812b021e14f44a488b700b618a40dd894b027a02240fc81af16ca12e446f401b82ee006c21d412b81ca0e1409b86dd0e91006e05d83850226027c4e281b30ed602f4257805b027606bc128812b0a8622d443689170ae226bc46e801b0fcd05de0bb88f884a32794598417782ee0dac12843758c4e05944a5436b81760d5c052c53d049e0e145da886f116e06e41b586b71292183402d894b04fe07e418284b91386237c05e8131014a04f21b5c82512d2268422d4177817609441c28357049e15bc5ae8371060202242258055039a0fcc09e84570d021c14320817707650d5e12783850226277c5c8876b0ea20032128c6990d3602ec1c283570fca044c4e28375094a08d412841b3870a027c06b81b286d3016c24b862b0985094609585d50c1e1adc4da85fe83670e14089809f0ed620ea08bc68f0d1625c207ac45b0f6e1ee44dc895105720d02079c9ff027502ee49380bb11f103765ce8088817703cc05d80dd111e045c1bf80d901ce03ac07a8538822f03cc06e888f017602f443e811711261a242a1888701ca03a406d885f001a06e42b88771007a10244fd411781ba150c1b440dd817603cc06e837f01b2039c075812b0fca03d608988ce81bb02ec05e80f301ba) (q (ReplayFast.packedGroup 6 0x1cac3194101813e1a6400240ff81ba034c108834881bb25cc3e382010ff100be2f28558800b245449781b70b361b6c42d809f02560014017845110ea22a40e885910d3a22fc1dc88e704a2048c3a1402f879a1d2a002c12b013e03fc08a81b7000a216c2cd802f0d4a21d444888a903a216442028191117e037435b860d12862c2c29d805b123e12ac3cc828c805f04ac04f80ff022a06dc002885b0d4a166c2dc8875112207442c88101126a063c35b860d161614ec02d891f095617ec3ad828d01c200bc1cc818702fe0fcc4b7418f8d4a206c412897b137225a422d818f176504ae04f812b079e1d2a095c115036e0014448809f01fe216c2cd8101126a1514484812b117e2b5c07b853b124a247a095c4510716100c52541018d4a183c35b80dd0e9503fe0db88d2800b1a942cd85b90c3a1adc40d8825103a25ec4dc896913561cfc144809f0d8e001446981c101fe04ac37082ef0d1e1a2c36086c30d8a0d7c1ae81b3046e04041f0820d131617b406289648203066c3d887ad12e61d8c08085a882571a942cd861d0d6e206c04f80050b7225ec4dc882512d21cfc46980ff02560704363881d051206ec347868b0d821b0c362835d0472171433a848d101617b43bb820d07c106ee352861d0d6e206c4dc86e30b42234c0958545045d03fe30e86a504120c2c132845f04d608e40c78ba6800b166c352861d0d6e206c4dc881d051220944b4897b0b72112c469812b000a1b84177868f0d161b0c1af835d0366066c11c87390fde06ec2d4400584821a9430e86b7103625ec412896908962074144868f0d161b041af835d036608e411b86751022203c38e80ff00090906352861d0d6e206c2a289b90dc61684117c53b126a24241ad891e82571a9409541c18d4a2ac422d818f176106de49781150d4a166c04f885b0506206c4dc8825135625a434e88bf038206dc2cd887511220e143b0805b045e271a0dbc891117e03441e7845908b61d841a48343036e06c450782130d1e1a2449a41c1935625a41dd81c1173e239c43a88a903a2164412042838d6e14ec306874f12862c2c48f824f0956182208ac915082e234c20888e7125e166c38b885b0d3a1d8408a88bf08121a9443a875103a216441f986b7075a1d1c4128283079a084c4d5873b06820d24129832f017a034c4b98187150a017c18782b0822b10243a580d1079e057435287510d6e20944d581c106922244109811511511d463a78b2512851d2e34e88be8e8f21d445481d115b20b0c3a1c83b0a41166e35286db08a2006c2cd88508e2f027c48a451b841a146a382c37f134d1c0e2b986568dbb1b7443183ef11291b761f683eb10c11ad631f83b28d132d5c1894685818e1472341c0ed030d16f64dc897b0d8a16f40b4456f83c21e3c4a889b9158615ba340c0e9146119ee2c9858308b9195626f8148813f1a9404f4613866625ec22389b90b320b2c37082eb0c76184c33a876f10210de612783788c332d6c260418f831a063c347835e8c270ccc36286dd0b310cf606883cf12d501de19e80768adf1ac42b743ab860e0eaa26cc6b309b117f61ed8b3889731acc25c45fb8c521e6a1d5c3d5075506ee35a81ba86b71ac41ad45f787022e3216cc6b105b107c61ed81f08acb0fbc534452182462dca28ec1e10fe912461f784908a171a142fe44b98c2612e2226c6b508990e4e353839289db186458044a783c2298210fc3eb043d11761f7852088af0e0c5bd441b83b22012200c1e10ec90df6228850a86af0fd42fb42f987121dea171c4ed06ad0b3e17b874a852b158428e4253818a086e1988342822b016c1c283f1007e0ebc451845d165e02dc0ac80890f7e157c33d409f813e24ea06ec81b104a25ec4b489ab15aa116c4b58683040d027e2a4809f117e0f4414a88390ac21ae42fd887501ba1b6c22887030b36216c0e8825304361adc30685450a2e173448485a100b6288c42089b912d226ac08a84590692234c18281f9070a0a02129c85b01ba094c5254295813e22fc1e886b901ba09742cd85b9105620dc4dc89691356152429d885b123e094c370845908b60b8c049818f037a1c641898791171e1f02129c409082e1f9c469409f813e290a10dc6b9103626e4370882512d2166c2dc853b08b20b8c3f9409f8b361ae404f85fb10ea03741c584a700b61d820fac0930625027e06e838b013e166c4158837106226e44b489b714461adc2d0860d0a76151448f890914b6016c11484a7050221d418283d708b1027e52180dd082e234c1be809f149506461c582ce81bb24ec2a4821b03ea224432a83d10d72166c2dc87050322037441c86b711ce15cc2b285170c3a0cb417c8a13100e1a0210dc41111ce152406ec1f51122086c469865510ea166c2dc885b03a20a543a786171456188429d8935123e2ad422b84ab0226094c12a800d129a037214ac85b10ea0f4435b8825103a25a439f8981083620e4454856104830fbc0918a0b052907d649d88bf0a92224435081f48323206c41289b912d20644371422f8226292a0fac85b0d72166c2dc8661125e1adc40d8825103a26e44b4873f130217ec5a9887511521c5c0fa86e303220efc4738123048215842c0858f0d121b340068645045e01c447684d68483048c07181d1144e2aba0fac0e30822105c47388d303ea20e42b0824083eb) (ReplayFast.packedGroup 6 0x13ac401417185320682004c00901d22eba004c00903ee18fc217869f030a199415f866d09de148a01fc8f9085e1bcc47c842f007e090c1d389fd0abe069426b84ef09d6200c29181f701de05c4072847d054611fa1d3c42f075d090e12188f8863313bc2ae4243922a24441218a4a854728ec1c842118aee1b520e0c8e711f210bc01f88d30c8a0edc1f183e907ce22fc49d8875038224542bb8b690751070647c88e707d20f940d0c69f0ccd046e29f890881bb209440e89ab130228044b587b50422030406e403f91f200fc08d84d503422dda08dc3e907ca19ac26881a10fb20a8c3d38abf08e20e0c37981c110b615340d4800b124e090c08d41a187ce0e9c18c81f703421bcc238871286330f941f486670ea2216c2a689270d3e090c4298914807f23e418c87fd057e00fc3bc85fb124d1de64ca87788bf723e42fd8bae8ffb17ec42d87fb06322e141518abf169e090c52345fb87060a1c5c2831905460bdc2fd4743878e1d0a2d6c93d0b5a249a265c1e10f62132a3fac6a50d6d1dde3bb893486f30de449a47f393de24d207ac0f512690dd61ba89348dcf1b9c49a47e596be24d23f1cb4b126917de2fb89348fbf222c49a45378a6e24d22fac5f517411f763fe89348fb726cc49a47c9966624d23e0c94b12691efe56289348f7b204c49a444f889e24d22cfc59f12691ee647989348f6f249449a425584aa24d2126c24d1269180e30189348493092449a44ab895624d233cc6791269093e12789348c5318a449a46258c4a24d2305c60b1269181e30389348c13182449a46058c0a24d233fc5f50cfd1ec62fa8942896317d4258462f8bea18ba316c5f50c5912be2fa84ae8f5b0cac4cb821306c51eae23f847d063a0e423d2c18d08b51e8e19587988f3702dc3af479983c22b4a3c6c38d07d21d1c23e832300fd1c8632787211412266a3b2cb43160a25ac10380cd01821d94101857912c51e1e07489ba8997132c319476d818e191c32681e1017e0d0c1a4832f042a17944b186b70ace00f440e476780b6044c52086c91339195636280ac8c270ff4406803f133917ee4ce880c8a3f147c09e45c188520eb2140c05b071a0a022bdc3390fa115ae241847d064201fa2abc32d078a0d0227bc38d0e8d0fce2108612805f078440d802f0d6d0e9658c85fb052e05cc16b4313865a0e92130c0290155090e21786fd0ad5058e04180a115bd057e241847d086628ea059c6bf077e102c19986ab1036209440e897b088e25a43b4898106be0e8c0c5845b12b61b44059855702be19520a4c6bf077e102c19986ab0d6e1da441b86d10d9e137c04b879d12f61cdc3db83a30742116c2ab86390b82057c2bd40978d7e0efc35586b70ed220dc36786d109be102c199835f06ba04943db87bd088e0e8c1d081930166155c17281eb0c7205244b1803b137a0fcc0af81630ece1f6c00082430c42098427b8096824b102c19986ab06ba0d7c35f83bf0d9e1b4426f882d08b60b7c1308093024a06342e08313037a2c141d5476988160ccc35589690f461eac416845b06ba0e840c582df012609843b486ae8eab0e8c3aa86ce8d0701c434145df8d720cac355896b0f1e257c4a88831103a2d0c36788390d6e19342ef876d0af51e0e1f785fb030504062a481008bd7260414482090bd515562aa86968ef70ce4064421b92ae1b5205fc0bf0435091612982448eef016c314827c8ee320944d5832d078a278c3b7c81d1302206c35f832d03c2207c5a186cf09be15ec2f1876d8aaa1f3a3b2c6d50c9e1b4435d8b0503c2179410a82030d6e085c40e80c10079122e02d83850226122a3b1cb13036e066c3e8449b8c56126a3afc55f13f11d6e0f0832d0d8a1f3a3abc10d0a691d4621a810b13591d1e241847b03b201fa3a1c6c507460b2c0a08143109d078e1b0835d0332041a056c423003e10840b4859905961b8405681e310a91a1607e86848d53078435488b68e2f0f3405d4703929e045c3498a068b7b10842de46c38d8a2a8230fc5d50912187c4bf884c8d131afc3e7404787b6011a1cdc1f904260e6a15dc3af05760ed233ec98b0f2a25b4391861f041a1754543884d096e17b21a3c783068d0c5e15383168cef1aec32386cc8ceb048c423402f8f1e20ac0178340884b10ac5b74197884a0e8c0cb86e28c670cb410983c10681184603f8b848bf70fbc58c829717250a8615083ac8847108c1d082e90dc117ae32788708bb7102c553435986b2256a2dfc30b11210b7635f86b712b6206c412844712d20e840c5845905ba0aa4189401b83b6267400d437b86f60dc2135c20d04d5166e5c58676893b1a7c497409b8302026c3ef445f8a82247a22ec413060e2bc20e0c1c10fb1112e07e8920809b0fbc112807104be12742c9804d030e1f8c04444118b062de2202c07100a6235a201c0c712d50fce2058a1d13060daa1f0c81f131e1dd21ccc7d10d7a2c0a1adc213040d0ce610a8b1c830b2d541d6409b830a026c0c0430f95f617aa026c04d044a00da0cfc19f08910a360cd868b0baa176c36887030d9d0a1e21f8370850719f449a42518656234a122c19b12c509065018934845f102c46941f78abe26fa0dbc573036d07063ee86f08377190415141b78ca61b520cdc6bd0b7d05e60bc8874831f0ce414382ca82ff09140fb412b8c2201d422e4115801a))))) (q (q (q (ReplayFast.packedGroup 6 0x161e255852e814f162405385868b6327642c045af8d62195216ec3bf05b916ae102872088471afc3aa42bf8d8a108a0cbc6c5032d04b61c6812c83b30e3415f402783b2009a2c8c6b10d850d6e1c1876682bf0e040af4085879a0d6a00dc085003513fe2dc84fe8b1f16e42da458d8ba2249a2c5c5cb124d16262e689268b0f172449345818ba6249a0edc1db124d077e0ef8926838b071449341c98392249a0e5c1cb124d15fe2d589268afb160449345758afe249a2b5c57d124d158e2e3892689f713ec49344fd89fa249a2aec5c3124d151e2d889268a3316cc49345138b5e249a27cc587124d13de2c7892689eb163449344f389f2249a276c58b124d07460e8892683ab075449344eb8b22249a273c589124d075e0eb8926896f12ac30444a987b2265a253c65f0fc9127e2bd8656889b20744c088251356113205bc3e5016d12263538529109a12dc531444d841a2be2218c3bf10590fce1c4853882930f4403b80b302910b6630b823d05b104b64ce824b025a1b221afc6b106660f2c35f835f065a1a941e586bf12b61e643fa864d0c8e03340608825103a26ac4c08557160a1baa1afc02f0c1e0fca056c32d078a1afc0f0881f07c211cc415897b088e26e405640778656078435b87070f32206c412897b12d201dc1af424587a2081c101801f16861d9406a86d50ae6091220dc10b0e25052635f8769012e052441b879d0da2254428b8774863307842a2861b0d6e20943b78318874f049435b43a5904a1dc418cc9ab0dc9010e06381e107ae183c35b8799104a1a3c4d5876d12b50106020826900861c62176c6b912b50b861248776858b0ccc34442bf83b2189a158c6290fb50abe0ec87be837f1ccc0df42438c52090a151cb230ea5090e02d85f684230f6c32782130c1e1c0a0fbc4e909ca131a0f2c3db0c9e1eb20a9c1530fc20af40a6878283c70f7410841c7878a25720e0c4ab0ead06960c7874281330e3412387d3167e10c452789eb133a02640518a388343122c25789c483330cb41e18340830b0b9c158417f80fe0eba07dc38d0812147407b843713e2267402a813a81e30fa427b40bb87b202ea069c38d08de0ddc51d40cb88f20ebc0a68a3a80ef1e9403b40c582460e9400680df0a4102461e280f111cd012619d85dd126622442fa80490a8e032a024c8910bea175419d85dd126601242ba867d0f1e1e544bd872312da06cc0ab4049912217d419d85dd12660314048804913221e3c07d8794812308f42ea832b03c213b4244861f0bda01143fb87ff12f625f439f8a6f089a21640cc82e10f26078a024c0d3112208f42fa85d506560cec2ee893303c205fc391896d0e4a216427a8157150217b428984b9055e02443ce863509ba1a5c02486cb0e5a1e2c32c417f81a622442fa85d50676177449987a102ae1dcc14485190bd9055e11e832b03c20d84537819910b213d417080910e0103ee448897b14de25f425c82ed047a0cac0f08361033217d42ea833b0bba24cc391896d10b213d454085ed0a26024431a84dd0f9e2ba42cd40cb847a175419581e10196129c2ba8a8714ba03f407d878f0f2a12a44be87230f962c9c27a80430e3902de2b58747038e1f8201fc29d02fd009e1918a388013002447c88e7004e00fc34d8157016e1a7c333866509a2002a0b8c5cf124d02de01f800d127a24ec35c86450d461a7c45f86670cca078427784f309ce13ac05b83b3075e1e0c15f807f08d621d405583dd12b62c2c02c874e82af23e4013893d12761ae401f86450d461a7c45f86670cca078426884ef09e613ac005800d016e0ecc1d78783058a01fc43a83dd12b6183458581e50e9d02de05b85228017002c14c81230ac503c61ee83db00d321d409188a8807f1a6c49d893d007e216c35186b9170a102435a86110c7e170446986b109aa191445f832b00d200342b1812301ca22a41ed8559105620dc4bd89ab0802266c07b841b112101a645f8645016e053c05c887508360f74448895b0d3e198201fc93b170a102435a863f0b82234c26a8645007e053c43a86a3117e031c1ee872712d500fe49d8645001a158c09188a9007e014e35188be807f0f6c2ac882b106e25ec4d58401024225aa013c8f9004e00fc34d86450b82234c49d86a3117e014c49e86b9000e01a407885610b16249c366882b12f61a8c45f8b850c2210242a6840110b603dc5ce40f197061842034c4d50ac5014e49e80ed10ea0f743938156807f009c47c869b075a1a8c45f807f085200fc43a80ed00d22e0c20884ef09ad00fe46980531279009e34d863f11f2009c01f80f109de2d62078c0ed0c7e03c429140278c7e03c449d84290d460c6445f802707ba0f6c43a88a9052e2c6434140f1893e13ac33240278a4624f449d86b90c7e1914074802701e2216c45f81e112b618342a789090d3e131c2738664807f21d401f88d282af02f44b5403f807e24f2029c93b0c8a0cac1ee8559106e26ac1a180c710b6014c34f866480a713bc3c3403f92761ac435c863f0c8a1a8c34f88bf0cce0cac1ee82bf0cda15644ad883716161d3c4d58053068602f43ea400991f2239c21781c1048600fc37d86fd172a0ebc31f8927085e002456c8b87029a135c2778157001a048c0d0415781da2e0c04482970341002631f842f02e2055c003800882af00340ab84d709de) (q (ReplayFast.packedGroup 6 0x34052876082131a7c01bc0f511520cac19d86ab125e00dc35b881d1302040c473810912760f444b5834100ee02f40fc8203042a24cc20481f7122a013443a81fb848a136a026c12307de2b640068071009a104426b829b05a60ec40a6872a83ef0cac1e88341042a080c4c8896b168615240cd8253042d042601b810311ce24bc45483f103ee21d4091869b122a152442d8005127a07d400680e1092201c408484d70b2e07341a6878516dd07de07a833d013504262538815044a0122081c3b903f500de3d88059006e239c118893b0183247c29d809b8d36245201bc059123e2c2c3a787b10c1a24bc07a88a906560cec22883530fba150442d805b013621d41e7833d12d60d0448a80bd018207e42f28339006e0034084872b04f608d41268089011607dc32c877d02062caa0fbc79d13021a6c3da893a806f18340038681093207dc01b84c700d613fc2b5856309ae0f3414d8819023a069c1da409b90b6016c1a983ef0136001449e81f5001a08940708071077a097c08e834d026907d61f780d715b21e142208443039a159204dc09b07a228f204dc3ef065625ac1a080bd03f21014006867b013604aa0d7c3cf0805043633c893c80b318343d8874f1616049425587b70a5e06a40d784b704820bfc04480590986131424c84fd001a1534086885a835f24542a185490a26001449e4125849212da07ac8a90d56254440e81af123e1adc30681250a86152c2a689151212216c34f87b10e9e12ac3db81c100b61c7c088800d0e5603d2092c951103a1aac35b81af123e1e3c4dc897b024a105c56a836701ee07d422786e10d72261a227c2350c1a19bc2fc8606824b254440e86ab0d6e06bc48f878f12f624f4289844f024a261a227c60d0f620ca4585412592be20c43dd8951103a1aac35b878f12f6049447383d1035e0f4c448860d123e22a42ee844f0c2a242434f89150a92066c42d8a5b08b2003409188750b0a15dc0f180d10c6e195c26e817488b3089c052849b10ea19140f1444f86520bae175890886530ca425b43d3923e185c330862114562ad4194c537060f08d407b865885d71a7c2e442c18d321ec20fac7b10f6e2c2a0d7c951103a1aac35b853b122a0aec34d893b06a6114419d88a90a4a254440e853d0d561adc29d89150a82216c29f890905d624f44af88310f761e3c4bd812511ce0f4c1e881af06521834195825d05be07d43ee840913b60b04183827304f50f4e1948819079a076c3c282bb05be0c1a194c05b05771a7c3a741af8c1a1144182845908c210240d782bb10320f3402b805b0652224417882f50c2e181a1e6c13b026a0e3c4ed82df0fb90146074805102690c1e0ed81c901121cac1418297089d0b7e34f87b083eb257c3dd878f12f610043be810308b2116c16f81f485d71e3c4dc897b0d56105c56a852b144628f215cc4170a82216c17588750a76245404280e505710bae20b83cd00ee0bac05e80d1122a0ae4042c08509390ae619582b911220f342a0885b0f1e257c4bd87bb0802116c07b81af0a7e04d402d890885d70f3419584170d5614741a181030a561e3c4af897b13721eec3be86e305de0f4c36085f905d62752100c3cd06860d0422c845b17660334100830712e62732267c849078a21721aec1cf10e9054e43a88a902a6239a19ac84b108619d45b3431187121fa2173c31b133900b60c0802d03050a461888ac6846f193c32f41ff85122c7a0f6c381049e1e9a0d9c9810cee0a240d9864d099e1f444b1877f03de07b411b829105ce0d720f7c9730bb207fc19a823703dd06ce33b8a930d9a1a2c2f481b312c919961ee8b368cbf084c381465983c2284226dc3dd03c21adc4ad881d0d1e1a2c35d86bd051226043cc85e90daa078c06084db0f851956412881d1356260457c42458c9a191c1ee81e10bca1adc40e8981160a127c19880c10f31085e10b82448a03293c5268a7c86eb275c35b432394760c8c0a6817e8617038c32a401b9482044c00d87488047008c010834881ff094c07f42698fbe042c1ba4231881605220fdc40b00ed023e1ea86b30616185c11e8b170a02206c412881d12f625f44b4873f130208c422e8269125607ec5898415011e166c39a88170e7919560e8813c8c7f08d430546398b1213942c643658812119c232813b027a03dc1a58b4106c9189e21c89f11476077c241461f828627ca302c38708f611f40e58a3a8b3b12b430244e989d21672207c40f15b9186e1e58b0485f70bec16b44d1895618c21dfc4d109aa1992049c3bf012517ee2558a548bef0e2405b45f587ae27422f7c3d712f21ada2f6c6a51445174e0e581df0111174620989bc86b31aac1ac8b748727193c1c9443187ce0b760eb847e81270ccc35586b70816206c41280b312f625a444b843108b6024c16e45a392b22872189c5130de502be00f81fd0b4618e418983a1032a02bc38845cf840e1e544af896d106221942f7447387ba15c423940b183c20ce42f183310f9e02c41a144df89be18d432b45b58a82243204dc151013513d62ba84f509ad14c60898899095614c412a85b48b9b044c1c189d90276015c52789a68b9703ac1c481368b93151448a4087810e20ba1aac69306aa17fa2e3c4fd0981170e02d89d9027612040888a3a8b7313f40ef858c8b6b151c0448b5b09fa13122d9c9d9026d) (ReplayFast.packedGroup 6 0x16c484853f010b0164125899d070a28cc09d80550a02247a03bc99d070a07643ac813680b30e1444e891f070a034c13c805b023501361278385113a090c00a4043870a09e40968055159d00de2a5853d12120d6c48f401d8a46138c34f84a0802b046c48f4003800624ec03b809a800701dc48a83d100060054448812f125e010c412881d1356260400e85fd0d1e1ae435f88a9006e0d041a1893d11ce234c0fc80bd087e013443a8571048a1b52021c12f0006078435b853d00b2247a00ec3d1000604bc497854b121200544488077122a17f45b086d10d9e22a401b87c50ada234c00e80430bca0214064885a8087078435b881b103a02c40ff401d8046124a00ac25d025e000c1e881e1067624bc3a78933003a1adc38184dd104a207432389ab13020d0401187c70731000e03b89150d3e041403b8915002a21d4276800310b60f440f0892f0f62084435b88a9006e209440e83a511a626ac4c088e7017e1dec5a181230086191432687d10aa204540478890822b078435b8825135620741448077122a083428d8349090a02f4291410587a20cec0828891022a04bc497866112661c0a08ac105112201dc48a811511ce1a7c00a800310b607844978661074a1ada08ac45100060cec082839500ee245400a887509da045409588a9006e148446981c503aa022412a8b62825701dc48a801510ea13b4001885b146a049e2a789391211045600a887500ee245407680df001a048c454869f1469041603b8915002a21d4276800310b60f440f08147104a20744d58981017e2e5c49783a50ef62d0c2fe88e7115200dc3ee88d30086191432687d10aa2023e5b383ef0a4204ac0e2811480870f44367868f020a0d0c0ea80bd0a410056001885b07a201dc48a81e1018e06d404788910086051c412881d12d226ac39489810bea11840d780bf06920d0c20488d303ce1a3c1bc86cf01ee1db41568127002a1c220a3c6b70a82247c34f80588087000c42d8077122a010c24e408f84ba023a001c077122a1a7c001412f80ee2e5a07fc53f123d02360ed81c90111000e001890907a201dc48a81e1125e2c2c11b86b7115220744c0812f10ea0c6427681d101ca1484473400380ee24541e8800309da07440728b0912721214497801d14f20e144698037146a084c2e7401d925e0784448874f12aa146a001c077122a21d400188d3003a03fc0468077122a0e140a3892f146a2d4c10881c7127a093c14388e6828f016c2458369096209a207fc01d0006234c43a8077122a22a407f8085093a04be0f086b7104a26ac57c8215040607ea07fc875011f01dc48a808d8d3e22440f0892f0e9e113435b401d8006234c43a8077122a078441889b70d6e007445482bb010b183416f805b070a1f0459e81dc803b078441889b70d6e183441b873b135625a41e88077122a007416f805b070a093c13487c104fe24bc51a81f9060a1c5c15b816708c1007639d89ab12d222442df843d169a0814397812f02ce06144e6400380ee245401b8003106e26ac0424003806e0f4403b8915003a000c289893d11061272001c03710ea12cc03b8915011e08c434f83d116262c141958002803b00dc1e88b1310ea2c1419584b300ee2454046808f04621a7c001c92f146a07c425482130f6a15e43ca895f0b9e1f143eb839d0f76124c3c0845d0006007414982b4811f00dc48f82b900ee2454108808f096224bc1b48890811b01dc48a852f0956084424e407783c2152442d80771276027c1e8893d0292150c0f486b70c1a14ec2a2891f1212144c52d808d10ea15dc068803d07c21e7447381f511a60cf41e9805912be05d44488831090a078c32281650be5023603b809f127a150c49d81e107a205240f4853b123e144c2a289090d6e18342a4885b01fe1e3c3ca895f12f60e743dd8831033606dc3b18b130f5e1f5c3c0818b11ce07d446983d300b2117444885dd00b6188c29980f70222100432c8409082a08d411f86f7075626f4230808b011a02240a382f514e5062e07f895f10621eec3c7897b0a92216c2a18077013e24f449d81e107a205240f4853b123e144c1d38a5911a503fe2a4885b0a86074403b893b07a205242a2890904a603fc3b1882b106e111c4b481bd11ce0cb447186bf142622440c580bd14f208041c2822e837b01dc49d83d1029203fc3b1883712d220ac4bd854910b6150c0e8815d013e24f40f081e90a76247c289854512121adc30682a708a207d4469832b12d6081c522845d017a07e4448827300b609ec1828af108c2102420a81bd0dee022c17a832683eb044c21f85370fce2c5c44841e9904a20744d5819f930203fc3b1414980ee027c49e803711a6152442d85430a76247c2898a588207206c40e87cf13020a3203bc0770206150c54840778206150c03b41038a12040203bc93d0a92216c0a484eb09ea21d41e7853b0a8a247c48485130626040c377840911a619e41608076829324f42a4885b08a214ec2a2891f1212144c18986ef06020c4c289810301ea16243c2819e821313f404441038a2603d4222831281eb076c27e858c814b13f42c0403781ea00dc2ee8109122a029447383b914261b941298987003e040c20583b906561aac0a486bf0c2e1c240f485170a1e26a2052c0f50212245419e88750a92216c01b88a902461a6404f893d03ea))) (q (ReplayFast.packedGroup 6 0x166402e818f127e04cc461405d80561aac11e8333103625ec1b080f7112e10242cc85db01b619bc02086f500ba144c07e853b11e103f6199881b12f6225c204823d00561aac1b080f7104a1cfc30b89d901fa23041c481a1060a2baa07ec81b12f60ccc44b8409026622fa02ec91511f227642e588be80831bfc38688fa80570ccc355881b12f608f444b8599083a176c40e8981104a1cfc4d580db0c2e040c02080fd044e047c199881b12f60d8407b825d01f223e4386891513b200ac2e58862805713b407285810a4604d425e80a30056017207cc81b12f620944d580f881fb047c2048599083a063c1138879040e230c07cc7750aae082c0fe810480831aac40d897b047a166406d8617127a206c11e833312f60d8407b8897083e10242cc841d0bb620744c088250e7e19bc113885b01f203f40db822511520f245898041061a166a113c6bf0796186c36786d10c6a15e45db41b791e2144c29941038d56206c199897b112e08f41b08599083a176c40e80db0206260455e8409036e22a449e866f11f2089638686f50a2614643f0822507f60b72112c84301fa21ba0dbc3c9036e2c4c0cd8bb6820720744c08abd0d56206c199897b112e10242ed88250e7e036c337823d0c2e07ec081821d040e21d210ec81b12f6176c47c41038d7e20744c08825135608744588aab103e23d40818774843b2af44ec870d0dea146410e87e1043201f4431421d915223d445f42198fc22b020fdc81b12f608f42cc893c8393144c4ec83891236162445485610392102418941c987921afc199823d112e1e743d0873713021c8c1d086d305560aa4132418f881613320abc32b02ae07f41a040db831e072430b86ab04322dd440d897d1372036c26c868b0b42144c36f893c83eb04ec05a813c8393247c0e481fa82af0cac1a0896b041607d200fc20d003e055a0c7c18f12fa1aac10c843b047a185c39e8b0d0c01063e30b818e8433185c35582cc842f21d41fb88be840f0fdc17c831103f22a32100c3b707fa266c45441ff8d4222fa0fdc92f03ef185c25c897d031d041608280d483eb041438a41f38e1a189c30241f1949e11ea03bc0770fe5079e348850d0a0a140c2bd834682ab1ae435283d112b500fe0aa803f0111078e33c84d5095609043f18629059e095c3de800b0ccd0776353852c83b718ac113828080b30f1421086b906561aac1d184230e6e20f402c41d58c7a182c2688606836b19840da81c98d3e06f629d8914836b198411a823d0c422ad20d7c621156a19820d3c3070c1106963598b0e82cb0e340d0407b8e1a01ec0b286f28343276438684808037044c1c189ad153e297c00d418f90362dd20c5c33308420b2a0c2c1d509fa162a0bac42f0de1059e1f288a882cb146451d40678e16019a0afc3e50849052607b84090cc504be1c6812f133a10dc18d847a828f11f42418741034e0bcc044413387f20e244ec8a8f08f904c61fe88a8825f11f42418439147504b601489c51111032e1e386c5168a063c30f40bf870202fc21480ca825713b40eb80ed03022e0c0a6829f011104a6173878c8213144c18985b913e102c62e985890b021464084402f805e1ae43fa82ed104a2074323864d135626041a088390162178c2aa87d0824b104c24b40058a920012059c6ab01661ada08dca8f0db1007600e8580822b16bc2ab401f8026007c1334105866e1322059c81b12f6176c05941038a22040a074c62b00b6023c3c4827c81b71aac30b89b081a727642e6847d090610d42198a4f015203d42ad8580817f170458c82f70f4d01de127862900ed0266318859c80470d0458f87cd065e0cc40118a1e810b19cc11d841916ae142c17740658c520492030c06500c20ccc0d2407b8e1a174c2404077870210cc5278a3b144900ce1b682fd01122d6c019404d823e013435186a10009016626f86e0809b0dfc4c9893c808705140a089bc80530e1448f889d049e068445c8029123e044c1c2889d0496093c02187490112023c0d584af1505010e02a803383b604ea014c7e7123d005600a8033005209dc04c402980660054021810b0052003200ac033070a013400a811313be01643b585a6802b247c29d8014809b00cc125804d048e042c2d38076809b092c4ce8385027500c621a893c804f282c43a4015804e245402681a10062005201bc43306ed00c602681a1096202fc34a899d070a1c7c597800d147627aa013c04d00660e14042835b006224540138037009a0d6c25884c1070a2cf427e8a4f06e5009e1c28b3d06b600cc1378275026212ec24a81f3043200dc026838513b20324597851f01ca16042c5807b0e1a16dc01384d5149e022433f8302806b16dc2c54031896200d401889150d0203240ec84c109ca13fa042c91501a602fc042800c81a70134019822d0c5903264ec813c810b00cc10e8084817f042c06d8058810b18b40264059870a1b244ce8132808700cc1c2826d00aa293c1b74033870a0164042813b00860164019838500aa09c4567408f80b604ea042c043049600cc0424043806601640af8385008628ec2328376810b043c1b687b301110166173812c8067021429f80590496023c03b810b048e00340748059049601dc0478129021e0224085804d010a149425882470a7623fc0068033098214f427e408f80b2092c4ce83850276) (q (ReplayFast.packedGroup 6 0x23c099409380520e34473807306661aac48a802d10ea0fe449d8abd0a8a20ac484897b00b60d942e14079922a150c48a80290e1a15144848109149501de386810880e724544698029002a290a037c02d10ea0f0c1e5815680cb0e0458587b100ed0156041891e805323e401488e6800b1a843518005122900a600188bf005a21d402a893b0d421a8c48a8549157a216c415883112f626dc01480930f62025a02ac0030e9500a6469853b005100b602a885b005a23e4023c0030a920312016c17b00ca015442d804712760ffc0d281d7151e13ac0d68ae509060c7451d854f034606ac4848183005a05c42798078808f015442d854d00ca01cc11088e7024601bc228893d03ae011c45489f5159101ce091891500de1b1c02a885b127a238427681d700e602f409088e707ce02fc29088d311520cac093412180e602f403786c711c2075c091891509da24f435c805510b61144032832d078a011c45489f502560fec23c88d30302102409f83a302421ea43cf8168808f0cb402389148257114445489f507f611e453f818680e701bc36388e103ae048c48a84ed127a1ae402a885b08a21a940328191115227d41fd84790d06102403988e7078a1dd4095878f0a9e293c4dc8909153206120c8c06f0d8e23840918915127a0f6c095819111ce0cb4023419187ce02fa095c91500de24f40ae88d30bbe1272091c055148504661ed81e880df015442d8aa90a1201bc082c8f90006031607188be80df01bc02a885b0a9a13b438681c080df015442d8105117e000c47c854d03ad019602a885b1552046402a885b03220e1c45f838111a60f9c34d893b00de0cac032832300e622a42a68431085e24f4023c047093901ce22883e7072e0024091867b018901be1f3854d09da075c095802d00de2bba032c11903220f9c02a885b08ee0194037854d09da04ac577802c80df03b40398a2880cb04640c883e708a20e5c004869b12760e1c45f846d15b2048c45483db08ee00341d68b87075e0194150829d09ae053405e80890b2601ba091c123062e003208cc5090136239c0c88387117e24ec1e28119017a037c076800d00cb06441c388bf0702234c195805510b61e642a785411212247c16f80648233015442d854d11ce24ec0db88a903220e1c45f838111a60cac02a885b09da075c08c8471038224f4093c047024e24ba0e0c1cf08bd04660c881d709da239c0db88a9070e22fc1c0805510b6060408c81c0839f144c2c441c18a9e1504484891f127224bc26587b6836f06441c388bf03c20e0402a885b02ba0fec0d284ed03ae061c0c0868300ea04642a0891f0a461a7c24284a10a6624bc3db85130a52183c3b88374834b01545d7419191f2000c0bdc8bf020b015442d80e58a92038e351891480ab01541c5838d01c322fc058c00311f1015602a80e5122a150c02a80e3117e000c47c81cf01ca245407080b108f228ec2a2853b1212247c088808e8163038402a80e3117e000c47c801511a60cac0e780e5122a02f41db817b07ce0d0c473878f12f61514484808f01ee05a449e870d01620c6c0d040e180aa038c45f800311f2005446981cf01ca245405e840901c20edc05c40e180aa038c45f800311f2005446981cf01ca245407080d7017a041449d80410173147407b80b8820b015407188bf000623e400a81cf01ca2454547810501e2051c05cc08f0ec1015602a892f03fe0154497800311f2073c09e805b05d501562ee81a503a229e409b813d161603dc02a80b903c2000c47c801511a60cac0c8834f151e1c3435b893b127a206c023897b1152100420488088323000c47c85dd16160edc1ff83fb127608dc45440b9834a074409e8055009e177453c8b0b026e22fc0ab81910d4606dc1a884f1017208a20dbc91507ee0fb447c88e7000a024c49e868711a506962a1891500a6000c47c81cf14f22a5a0c7c003117d055e28388be826712bc29a4129852e22a2078c12901e1047606c8356820b1bec097401f903625ec412873f135608f400f898a8207078430786b7103a2604108857107ba03e433b803d04b21b5207cc1e10c1e195435b4083895618a403281c10e3e003200dc0291112006c442405d90320474041817e80830244006402b8c2e1aac35b802b008207ec02e821d023e1aac30b823d10360ccc4bd88970812036c33785430a7a0414081887710da03e435188628207047c11e881b066625ec44b8409104a1cfc10381030266245c07c88b48267047c11e881b06661a7c0d285d5126203e445d4103916e03e4490405d8056150c40d802b00ba040c4bd85db11f207ec40d833312f6225c20480db0cde041637d86f082071aac30b85a31392230202ec6ab0056010408f823d103625ec41289ab078614f40ab404190b61534015c333103625ec44b84090d5608f41b085990bb6036c337802b00ba040c02086f50a2603f4225885c820724fc07ec69b1535017611e881b12f6166449e80db0cde20944d5881b12f6176c11e85990666225c015805d02062764204804101fa1bd447a8519115208643f08877040211fa081c409031e0104378405d805608f4199881b12f6225c2cc85db104a26ac06d866f00ba23e41e183a911ea22a4204833313b2040c02086f50a321f8423f82011275040e49f869b123101760158333103625ec44b8409047a) (ReplayFast.packedGroup 6 0x23e41c486a107c624bc1a8820901b2039c454800d0bee002c1618299077e11bc16a4015800e21d449d8005112200543508660802b0f5c2bb86ab0d6e206c40e897b1302066c36886d50d1a1a844b38577000a22444978a35041e179c06181b2800f1aac002889103f20be447c809f127a144c350852f125e198425284ab0d6e26d45314005800a216c554800510b60074014801511f207b44698007127600b443a86a3117e031c1ee87a312d6153c2a0860d0f1e242448f897b0956069c3db4015800a011c42d400781fa001601d89150a86005447c803b122a040449e803f12120014003403b8076014a01fc03b117e15140714007807622fc114838b005218a43bb859f0492023400680e714f1001601d88bf002a23e4002893d0d4624541c5800701b2015401f835080ab005447c801d007622fc1c58005127a106c46980d90d4224bc01486a3122a1a7449d802d10ea0f5c0fc8223115228d42a283591212183453c859f011900fe3b0803b117e0e2c014862900b6167c0468a7903ea0d2c170800c800b00ec00288be802b00ec45f869d127600741c58029005a21d41f1801500de1a8c46989150d5615dc02a81f313b224f435c86cd105626e42a2890900b6023c15881f500b900ee014801d000623e41c6803f127600ec217806300ab00a42a1854b0a7a245402a890880c71c343e4807a807f000c47c801d0d3603c401f8914807724f400188f9002a234c195803b005a21d435c8791122a0f740318559106e26ac1a0869f0c1a000c47c838d125e2c2c02d839a80c7000c47c801511a60cac01d802d10ea1ae43c889150d3e000c47c801511a60cac1c68029003a00b443a892f146a2c2c2f288a900b611cc3ee89db019100ee01688750d721e4448a83dd03c200bc24e4029807624ec3a5803b12761a6c48a8003007624ec014885b003a23e4078803f8a862a3a01dc02910b61a9c016887500ca00fc45f800307ba23e41c6801511a60cac01d87ad125e018c30a82df1212245402d83a90a861e3c4ec808f019225ec05a8a3f01d1018e014885b007e22fc00188f9002a234c032802d10ea00ec35383dd01ba1ada01dc02910b600fc45f800311f20054469838d005a21d41ee801d115227d405b803b03b6242430a80630f4500ee01f88bf000623e4016887504ba24bc3d88103007601ce386893c807f1b1c014885b003a0e2c03988a907d6088c3508539007e0d441df80d900160032039c02d10ea0f7c03286a700e61a8c48a857700f3086c35b40738d421ec2032c02910b6191403288bf007e22a43508a34807f00741c583eb044614e41a880d9001a0a64005821f07660c7c01f406f803a191422883e30d4228d445489f5023a0fcc10f800c80cb00a442d802d10ea000c1ee88f9002a234c032861505be242448a8577075214ec2a1895f123e20c403b883912790196014885b000623e41c6801d005a21d412e803b127a10bc032864f020627d40d04065800623e4014885b002a234c195802d10ea0f743cc802d10ea24bc031c0d1172d00ee014885b000623e400a88d3065600b443a83dd0d4e1ae40178585172e24ba014c6a7005a21d4014893b007624bc3d880e5117e031c1ee806500c600bc17687f501f20cc43268647103a127c2b3803c80c7007407288bf000623e42a6893d0e1a10bc0314065842602ec51a836280c70c4c22f403b8a922e5a014c69b155100760148065117e078400e803b11ce00b443a82df00c6168c49d40638d3600ea014c01d175e007454b801d0076020c21d401d91ce00a400e88d300de005442d803b005a21d403288bf018e018a032c6a30075018e031869f00c9018e4738059865a1e6200ec03b003a014a027cb5110b500764738333007600a401688750786018c05e80c710b60e344ec80c90b6629e402780f7003a24ec35f80590e1a24f421081690f3a1cdc4c083a302c220e202cc0290076018c05e802d10ea031c42d89d9071a29e4064804f003a24ec2d981d90676239c12e8a57080e0a9c18e848113e224f41af80ad0ace058402c401d93b2139c547801c80c7239c016887507860ccc01d802906861e3c4bd806310b60e344ec8073127a05a407b808f12121aac2de80fe80e70cec03980fb02c901ce386812f13b20c7451d84070a32139c2c4406380c624f4014870d0a9e15044848109123d018e4738333005a21d41e183430f1e26e44bd84210b3205a434280f7123e153c48487b70f3217e42c8403b922a152448a8543122a292c42d80791276018c45f891511ce01cc199802d10ea03441e183430f1e111c4bd803b005209742928093127a1b14210859902d2062c1d182e50d5e05040a182b281272a3c07d831280f301cc03188bf11ce00b443a89150d7e1612031c915148622e401483870076245403180d901ce08a400682490eee1d82031c9d9070e245453c8760807724542a18093037a239c0398079127a108436283330d562454014802d10ea2a3c49d83cb0aee2af44158837106625ec22389b9073e062c1d18197057e164437185490c76050c0a285a90fda1fac3f78745100200ec39c810700c6115411f8973051e033c247865302de02542704093922a290c473807300f224f42108915005200b443a89d9071a024c45f83c301a202e2049c1bd123e01e40398353012600a41c689d9028e)))) (q (q (ReplayFast.packedGroup 6 0x6b606280c313ee0e0c0d685810192138c25e8984826b02240af8940818f2a8c2a98389018d033e05080ce812b0414061801d0d4601cc09a8391012a07a42414135818a0414061807313ee073c0d68581030212f409a41d38706027a0b2c01502ca074c04441fd87ba07840fe86b683ff191c55b41fd80f2207432a8981040608545828b4312c60334198879883f72c1406641b18d5606c420a85ee80f315e4326807883f3113445641f58e9623020d7c58109ea0704317810c811f06bc0a4808f076902365488121030a1624046817a83e71a7407041db821a190a082c1050a12041a0a6c16503a6076c08e41358b1204d4090881880cb254440e87f4809b052403a402786ba007423c8487029a0ec40268065004e05f20f8c48303db11f40f4c163090d06de0a681b680ab060402a811c839f03144fb81ce83cf11a403b418382f611fc0b8848680df05440dd818300fe01bc1d841e382420ca207dc57513b203ea0dec1a5037905fe2d681c2818f276406380c88073062c01c811c82f305e40bf409f813e067c0cd848703e1023e047837082cb05940f141d38e1e074a0f1c015029a0eba0edc06d01110766018894080d704840bd403380d613bc27282610065011e4a0848102be011a0ebc1e1017e254c2eb41d5806201cc24041d382520eb20e8c14f075d069e08e818100d2015602a81a6839f073c0d6418f831e1a8c08441cf85c604720e6c1210b19070652981c0808710840214185824206120e4c1210a5d071e35c8a670fe907160b181610111070e018817a838312fc25184c4830f1edc0c3858682b705f4019823302b506f60c886d8837701b40c14023904a20744d58289004506de0c18065076106ce30e844d0fe90676106819d163506be0a48940835b27dc0628522835714d40c3c1a9030d069e0a7800c82bb04340c2860b024212b2053c589014e069c044402f904a20744d58981005d00b60ae802c82b305740ac417d82fa21d20c1c18310e906060c08874834f071443a41a589d621d20d1c4f710e906862be8874833f070c43a406d80da21d202ac05510e903b607688748337074c43a4199839a21d20cbc3e710e906461ff887481af035c43a40df81be21d201cc03910e9062e2c9887482a3054443a414d829a21d20b9c17310e9053e0a78874830f1b6c2c741858dde24f20bdc6f3127905d637a893c82e3146449e4165888624f20b1c4391279058621b893c82bf0a0c49e41578dda24f20a4c43f1279010e1e38042828f143c0f34061878e018201ac0350b0103961ed80e4828b196c0ea414187b616aa069c38301a504fe312853082731ae4370413787b608da024c005009104ce35282ec806f0e0c01b412f800a1d3a095c0051265049e08488ee8247011414840cd819a134a00ac01510e9019e5828b431702019a031c0630c850486289893c806b1be401a411d830e21d208ac3c113221fc42cc4111859e190a057c81d015e00f6068857707ba00f2057c81d130220944d5881b088e054c19683c50eea155c40f81c7033615cc057410988a2041e00380e08207160c43a410187b6291207fc32b078a04543ba40fb8afe162207cc5490b6903c6104813881df232c2a288c881d3232c29d88cc81cf151c3ae404387422d14142804281cb25440cf40e3800e22fc00188bf1276052c48a40dd83c22a5206cc0ef10e9033e0fa8162818f295c09b401d803a21d2062c4ed10e9030e0eb8874817f239c1068198805f1a941e2832d0aae071c2f2802e81771b6c470408d8602023205cc3d50bd502de157807a816b001444840b385f622a2043c2a7010d027e54588a8812f184c45440958f5622a2049c15f1151023e15381ba81071974454407d945a22a203dc80d115101de03e88a880eb2584454406d80da22a2035c06b115101c616388a880df0b244544065857a22a2031c29b1151017616888a880b70a9c334405580e222a2026c2991151011e1538324807f0a94454403b85ae22a201cc075115100ce16d88a8805b0a9c2034029864222a200ec3fb115100561f788a880170fd44544007922a00144488aa910b61a7449d85430a8a14ec484891f0016234c3558007003a23e41c489d9005201dc350893d0cc21ae43fa881b1372005447383e3005a00cc23c89e70c820eb200ac7f5103625ec00a816910ea03dc3984033904a1cfc40d89b9095627641c483e3005a11e4182863f04c900b64ec8389081210ac03f842d0dc62d6c27e85a1061600b42c5402993b20e2400288910c2e08f406d866f005224f43fa82d910362094473897b0e7e0f8c1328267060a00e423c8149027500a600288910e1a05d40e488e6803b2aa442d89150d3a150c2a289090a76247c00588d30d560014448809f127a144c0198409003a185c58b881b12f625f444b866301ee251c1aa401d9552216c48a869d0a861514484853b123e002c469809f127a00cc2898005112224ec00e802911ce1e1407a86e90882023427e858b16b600b42fd824107da13dc31281e309ad00ce2898587000a224406d866f0ded00b625585fb09d2171a014c451072e02cc015844905fa06ba00ec0051122110c08888e7005614da005c37f0e0a173444e88f9009a00ca003c53b123e1514484893b000e21d400586a1000a22443308015957a255c5ba400b83f2001444888e7002a) (q (ReplayFast.packedGroup 6 0x1f61d783ad02a201f202ec05d06ba07b2038c10d0c0d01ae3be825b0801017e51e805e80cf00740e940638096005400e88eb02c60714243806d02b500d648a8035117d012e02688bf00c624bc05a861d0095018e34d805f922a150c005405d88f6120c0cd81c4809b1a8c003404b826e24ea024c6b70a86008a008c9f70021005600281f3002900d602488d2805b043403140118022053200ac015003315340054015816a24ec00a86a3020d005647c8107001624bc00a802d001624bc30e800300960134412881d12d20e7c4c08019006a0df44578afd16862e04583840d081e26f200cc57103720f5c1b58b050cee118457e8b81061226f40ca816b02da0064033404d962e152c35b88b30dce1aa2025c209072614f4023c54b04c500d64fb81490dba004402683af0072005e0a884d6802b187406e838f0d6e005c00a802d8006212200bc82513560df400b8991117d005e45683bb1189005600b861d01ba1adc40e80b90022005200bc61d01ba1adc40e8981104a25a42b883d703f20dac33b807915fa2c140d885d0802b27dc30e80dd0d6e207405c801500d20594036817d029e012c09e401183320592005c005006a04140398011005a070c0ec81710016216c1b882ff00ba174c050808880170414039800b005a070c0b881d9006a27640ea82f5011202a4023810513b2002c03883f9117e24bc005810500e20fa44738131042600d401681d500e6070c0b881d905ea0224054866f002201ac319878f0f2a25f44b6858109ea005c25881dd13ba06bc25a8908808f139c2c0402d820a01cc008802d00d6117a016c00b0d36041403980350022002c42d89d9090201c41fc892f00d604c402f80e9008e22fc0248914802324bc005810500e200d403984090062058c0e2816108ce1194008802d01f2139c050401187f20edc039885b002203ec090818501ea163431c808d0cde028c273813b027a03bc26b80f7017a043428e80db10f9004634d83e907f2064442d807308a2004404a89150a8a2692008c0e910b615d40084071806a0414043807300e22502043c10500e6002c0e281df006a120c018869b00be03e4016c1210059017e054810503be01cc0e6885b020a077c0678035800a041401a838300bd017600584e700b9017e005810500e6216c34d803100d603e202ec10500e6002c018805d002e13d202ec10500e6070c2ae803100d618bc25881c112e900d6005810500e60174035805f00ba0414039817b00161a6c469892f0016041402e8073128216b40b889d90116005c0af84f50112135c27d803480bb002c02e805f8d3a0e4202ec00b020a01cc34d846b038a24bc02f80f5010e03ec0c2863901de022c02e40878182002a02fc087020a0e2400580730d3611a42358161038a058c475840908a224bc09085ad02ae026402f81a481331a6c49780950132022c43f88cb01e22322045c91500921d2a043c1050712002c039846308d211ac0b081c502c623ac228892f010e022c07a80c1030a02342c6809d0dae14bc05984af0c060572045c69b081204842d6805f81d21a6c008c9150a76239c06e811f0116222445b80bf078603443c787970a8a14744bd8011120210745ad84fd015600d402f856102de06340df4087834a021a050c0a516a1002e002800a810301b40dd879b023901c623e847b03961c6a005c0b5001604140398071038602040054071820a01cc050808102ea031c2e988d30a9201c448a40c78cde057c06d88d2814304140e28073005a0206090845e80af001c45f402d8b722d42005c93b10b602d408289d90102002c0398057018e234c1c1802d09020dec4d682f1021e0224050800701d60322063c057010204144ec800b00e6042c0638383042e11f2085c92f0412187408289d90c9e01cc1ed8a490ac2162409088d3035a035e5258914818f031c45640578016015c08240818016020442d408f8186007423f4081820a015c03980810386234a040c9d900e605c424384810706234a02bc03111a5002e49d80b50016020442d892f020a015c02989d90c3a01cc0f28141002e15842c08589024216b448f84d70a7e13cc4844057800e015a040c00b10b624bc30e8105026e014c0e28073122a151448484fd01c616c202bc92f117e1874327832b02820f6c0ce85151229002e005893a802f04344a0400b820a005c42d800b00e627641c481f0802f02d406b808f020a01cc497801700ae121c0e5817100e1015e497808f020a035c0858353002e22fc0398481072201cc23f8167017e239c3c7807300e205c402b407182ea162433784f90ad6036c02ec10d09ad015e4be86ab024216b448f853f1212015c2ea8a630a4e0b1202bc07308fe04d403984fd00ae16c405584f900e201740ed84d6802f18743558451081223ac0e2808b117e0f7419580bf11ce1e3c3ca86bf12f6111c391896d07460e843be8401083a050c0c981eb01022c4418a877f04d60a3c00b81fe81af041406b810b93b2216a06bc915117e01cc22880a78a76052c2c48121123d025627e85b0811f0d4c04a8007020a0d4c04a801d018601cc047847f090e05c40718588811f0074061835300e623ac0b181c502c2121c241839101c6021e036811d0376035c3af80a6805b01cc4ec83830062120423e802d010e27a4047817f02160562023c1c5008d) (ReplayFast.packedGroup 6 0x1c29e8003001224bc09681b31241006e00486a5000624bc29289c508ae12bc0eb84b30035005e008800d00a624bc0018001016e00560eb80b4801b23e4469800300a602d400486a5125e175c40d820d103a260441289ab15f200040eb81670022047c00f80150d36001c29e8921001a242a00ac54b000d00364bd800700121edc0c3858701ee157c3a684008007009c00681270d36000a008cbaf000d000e00680b1001a0054001800700121a940138127125e00842ea860f0d6e004440d885b12fa26e4351853d116e044c4e28017094a102450b85fe804300340018007004e049c008885b0d4600b4023401780121ae4003833f0bda22dc2d08a588007009c00681270d36001c00486a5004e0034093892f002a005c3078003016a23e42eb81c702aa206c412856d0e7e1a8c45681f70ce20082001c92f002e183c006801500121a9401381270c8e193405a88f90bae206c412873f000608ac010c97d001226e40428007125e105c531817714a2048c2d240178012003400a80070d4a24bc0138127016a187447c86b7103626e400b81c702aa1a8c45684170b7617b200bc00d016a23e400a8027024e000c115892f0c9a191c00486a5000e187435b88250e7e206c4dc897b103a105c09c8453157617143e8812504720ba419b892b03dd00560c788fa801b0034008c54d000d002e00e819f0336121c03f80890252002c01d400d802e00340048001003a009c00380150022214200ac0010066003642d80b5006200344978007004a234c29e80150056206c4be8a63094a1a8c4fb835d000200740038009116e22bc01081a6804b0024356892f0bae007c4694011802221141c080bb013d004642e8001125e187400880bd01b20cd442484cf00b1004600486a50002007449786a31092175c017884b085201d4008819b004900ce00380090176019a00bc69b006100460088016801b216c016803100020d7400e89f7000e00242a58909001a247a018c027122900b629e8006804f150c00340238186008c0474025803a024c0bc4023803a06dc2434007804624540128007018624bc05a861d0012008c0848001004e1b1c35c87f501c6015c014c0af00ed009e49d8a43000e000400e8a8f034a046c47e80fb1495001e01189151486008c003892f016a187401380090fea207401e88be804f02d40fa892f0c3a002435286b7104a26ac01289d9000203440eb898b00f6234a012c107004704140008025003a008c4ec80c513ee069c35180b5001224bc30e8a3d0fea20944d5805311ce04ac2ab4025804a000401186a313b202d4497807b03ae22fa012c009147a02d4497861d0d461fd441281f9135622fc1ee899080471a8c45f80b5125e187400486a50a1200041068a3d0fea209440e89ab1302155c01280c5003a030c02784b311ce008c048805501da037c02040178072005c0c04025841a18741ee807906920d045828b43065e0332010ca55035614ba00cc08902520ec2000c04d0001005630e8b74800322fc49780090042006449780090042009c0c788f9000a24ec00080150b9a0302000c001002b2424009c545013500064698029013604bc05a892f00260f64522879512da19243cb898d0f1e0cac0138a8f01a214ec48f84ab002a191432881470002239c1f4802d0db2121414a4001925e1944223897b0656084c00486c502d210843ad804300c2032c2f080010049005649780b500260f6429d891f095603440978a450f2a25b4324839d0f1e111c4bd832b004e2a3c4ec82130012045c0ce8a2f090a123402188e707d200b400a84f5028a08d43be8ab914b900b61f48a8f0db2039c27a829f0a5e157430c4029925e1a6c01a4027917e004c1ec892f04260024352812f0a960122009c8bf001224bc00980218d7202d41ed861d0545004e009801981fa24ea009c18f016a004c47c893b0322069454781bd01360056547825d125e002428485451212034c2d8809511a600d4279805b0c22239c08a82350a76051448f40138b2a24ea006c187001a161a008c1030316135a006c1030abe0602004c04d00320022005c1730761002602f804b002a002c49780b5001222fc30e81e1041a1adc412881d1356260400685710cc9003642d820d0c3a078435b88251356155c47388eb004d002605a892f0c3a017c12e804b002a1144004884910ae0e440f081fd00621adc00e88251356155c42580690ff6059403e814f005201b40cd800d00ee00cc42883350239002605a892f0c3a002c02f80150706037435b8825103a26ac4c080090ae222fc1068664801322fc497805f016a187400a838301ba1adc41289ab041a155c1ae804b003a114412888d3068a02f400f801308ea239c03b89150072002401680110206135a009c92f016a002c02f861d002a0e0c06e86b700960074469820d104a26ac1288341068a155c40d897b06ba20741448051002617c404380210ac215a4035815314c9004e497805f016a083430e86b7104a26ac1a280bd0aae012c00a801d0e7e206c4bd825d08a2191401f847f060a121c0a9826504d60624484814b0472004c022842700d500fe0258015003a23ac0e2816108d2018c03684d5007d01461ae801d0d8e239c475817b08fe07442438153008206a402880e2810f2604144830e803f0834412873f103625f430e8489003d))) (q (ReplayFast.packedGroup 4 0x1608c87f480030064002802d00020042002c0070009004600180d6800b01340168005003e005449d88d3005e0f741d4853b0f1e25ec48f8545121200440f14015803e001449d80030d722454004c58511a50016082801f002a0014001802d00120a2c49d801100060f6c48a88d3004a1e3c4bd81e31495005e0618073002d002601680c300e6008400480178b120074061807302e2020424381c5011d00260d081a30012135c0868111005500560018107002a001400188bf002e1d844658917110e23fc080862100c9005e4698015117e00bc49d801d002e1fd440d882512f6111c4dc89ab01fe002a00ac003020e037401888bf1276000c48a86b904a202d44698205003603940da853b107a009c48f80f7002900c645f893b11a6000c48a801d00160f1421080ad0a76145c48f856f12d500660018a9a801711440a588e702a601dc0058019001100be0018914805b000c45c401982a201bc0cd819f00fe0062015c15d002201c2013c1e115c62802012c8d3148a02d2010c07311d6059c0c1401f809a22fa00dc7f5104a26ac08080b4802f28ac05a4001827e000200ac7b9000100463128000801b24e4000400981060002003c6990001000e34f8001831e00c447c800d002224bc001800100a6005c00380970029001e029801b0962) (q (ReplayFast.packedGroup 3 0x3c0648af50239000e00086b90d8e276430b8451117e1fd4001891501c600a2004c005009d001e54b8005800e24ec00280030016035a002c0190d72000c06b802d000a173448a800900ad002e0168073024216e40e2817a800b013449d802d0032030c228800b001a001403980a7117d0016000800d016a185c00288be801b24544fb80c50019002e000802d003202d430b80c308a2000c0058383122a22fc03b8b17060a121c4128037021e1cfc079400b91a600b400c8003003a02d4005807300ba00bc03980c308a222fc071801703ce008a005c001003a0b6445f800b1229004605a88f511cd000600180010515) (ReplayFast.packedGroup 2 0x4d01c2013400380030002001425789090a7e072448f40038006001448480131275000e00480b5000e00044ec811f0c2e09740028003117e08141ed87f50266209440e864b0ca626ac4c087f9069220e41978331017a15840128011023207ec06a8383032e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449839 : (runProg 6 (evenMask 217) (s2449839,get4 s2449839 0) p2449839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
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
  intro h28 h44 h56 h58 h60 h64 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have good : Claims4 f s2449839 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3784,(R u1 Z5 1),(R u1 Z5 1)⟩,Z869,Z1543,Z2619⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3983,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1022,Z1657,(R (R Z2856 u103 103) u120 120)⟩,⟨⟨Z509,Z4106,Z509,Z509⟩,(R u71 Z1175 71),(R u57 Z2067 57),(R (R Z3311 u120 120) u124 124)⟩,⟨Z701,Z1425,Z2359,Z3525⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,Z897,Z1566,(R u60 Z2667 60)⟩,⟨⟨(R u71 Z366 71),Z4009,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1067,(R Z1761 u97 97),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u44 Z550 44),Z4145,(R u44 Z550 44),(R u44 Z550 44)⟩,Z1222,(R u122 Z2163 122),Z3333⟩,⟨(R u71 Z742 71),Z1469,Z2382,Z3577⟩⟩,⟨⟨⟨Z155,Z3886,Z155,Z155⟩,(R Z938 u3 3),Z1594,(R u101 Z2742 101)⟩,⟨⟨Z446,Z4032,Z446,Z446⟩,Z1107,(R Z1866 u108 108),(R u57 Z3116 57)⟩,⟨Z602,(R (R Z1310 u28 28) u58 58),(R u60 (R u44 Z2233 44) 60),Z3412⟩,⟨Z785,Z1505,(R u44 Z2448 44),Z3620⟩⟩,⟨⟨⟨Z261,Z3961,Z261,Z261⟩,Z977,(R (R Z1632 u28 28) u64 64),Z2798⟩,⟨⟨Z477,Z4058,Z477,Z477⟩,(R u7 Z1137 7),Z1931,(R Z3233 u64 64)⟩,⟨Z659,(R Z1365 u28 28),Z2329,Z3469⟩,⟨Z811,Z1525,Z2547,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3811,(R u65 Z22 65),(R u65 Z22 65)⟩,Z877,Z1553,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3991,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1032,Z1726,(R u57 Z2922 57)⟩,⟨⟨Z520,(R (R Z4110 u56 56) u120 120),Z520,Z520⟩,Z1187,Z2117,Z3317⟩,⟨Z705,Z1432,Z2367,Z3531⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,Z904,Z1580,Z2683⟩,⟨⟨(R u71 Z370 71),(R (R Z4013 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1080,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z574,Z4151,Z574,Z574⟩,(R Z1233 u120 120),(R u44 Z2174 44),Z3339⟩,⟨(R u71 Z749 71),Z1487,(R Z2404 u39 39),Z3593⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3942,(R Z163 u3 3),(R Z163 u3 3)⟩,Z947,Z1600,Z2760⟩,⟨⟨Z454,Z4038,Z454,Z454⟩,Z1112,(R u37 Z1875 37),Z3166⟩,⟨(R Z621 u5 5),(R (R Z1314 u28 28) u58 58),(R u60 (R u44 Z2239 44) 60),Z3428⟩,⟨Z791,Z1509,(R Z2482 u108 108),Z3647⟩⟩,⟨⟨⟨Z284,Z3965,Z284,Z284⟩,(R Z995 u28 28),Z1637,(R Z2802 u120 120)⟩,⟨⟨Z481,Z4063,Z481,Z481⟩,(R u7 Z1145 7),(R u101 Z1936 101),Z3246⟩,⟨Z673,Z1373,Z2341,Z3501⟩,⟨(R u1 Z821 1),Z1530,(R Z2562 u58 58),Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3825,(R u1 Z36 1),(R u1 Z36 1)⟩,Z881,Z1557,Z2650⟩,⟨⟨(R u7 Z340 7),(R (R Z3995 u56 56) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1047 u5 5),Z1732,(R u57 Z2926 57)⟩,⟨⟨Z526,Z4134,Z526,Z526⟩,Z1199,Z2124,Z3321⟩,⟨(R u7 Z714 7),(R Z1444 u124 124),Z2371,Z3564⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3876,(R u65 Z69 65),(R u65 Z69 65)⟩,Z909,Z1584,(R (R Z2699 u120 120) u124 124)⟩,⟨⟨(R u1 Z396 1),Z4019,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1097,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z3012 57)⟩,⟨⟨Z586,Z4156,Z586,Z586⟩,(R u57 Z1245 57),(R (R Z2218 u105 105) u108 108),Z3372⟩,⟨Z761,(R Z1497 u125 125),Z2415,Z3601⟩⟩,⟨⟨⟨Z182,Z3951,Z182,Z182⟩,Z954,Z1606,Z2772⟩,⟨⟨Z459,Z4044,Z459,Z459⟩,Z1122,(R u101 Z1891 101),(R (R Z3181 u58 58) u64 64)⟩,⟨Z635,(R Z1335 u89 89),Z2276,Z3446⟩,⟨Z797,Z1513,(R Z2486 u108 108),Z3665⟩⟩,⟨⟨⟨Z290,Z3973,Z290,Z290⟩,Z1002,Z1645,Z2817⟩,⟨⟨Z486,Z4071,Z486,Z486⟩,(R u71 Z1161 71),(R u101 Z1940 101),(R (R Z3259 u123 123) u125 125)⟩,⟨Z679,(R (R Z1389 u89 89) u123 123),Z2345,Z3508⟩,⟨(R u65 Z840 65),Z1535,(R Z2567 u58 58),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3854,(R u1 Z40 1),(R u1 Z40 1)⟩,Z891,Z1562,Z2657⟩,⟨⟨(R u71 Z361 71),Z4001,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1054,Z1753,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R Z540 u67 67),Z4139,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1210,(R u44 Z2132 44),Z3325⟩,⟨(R u7 Z722 7),Z1450,Z2376,Z3570⟩⟩,⟨⟨⟨Z141,Z3880,Z141,Z141⟩,Z922,Z1589,(R u37 Z2710 37)⟩,⟨⟨(R u65 Z424 65),Z4027,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1103,(R u44 Z1833 44),(R u57 Z3106 57)⟩,⟨⟨(R Z596 u108 108),Z4161,(R Z596 u108 108),(R Z596 u108 108)⟩,(R u57 Z1253 57),(R u44 Z2224 44),Z3386⟩,⟨Z774,Z1501,Z2435,Z3615⟩⟩,⟨⟨⟨Z186,Z3955,Z186,Z186⟩,(R Z966 u67 67),(R (R Z1628 u28 28) u64 64),(R Z2777 u56 56)⟩,⟨⟨Z469,Z4050,Z469,Z469⟩,Z1127,Z1905,(R Z3208 u125 125)⟩,⟨(R Z647 u69 69),Z1361,(R u37 Z2294 37),Z3454⟩,⟨Z801,Z1517,(R u57 Z2497 57),Z3675⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3979,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1017,Z1653,Z2843⟩,⟨⟨Z496,(R (R Z4075 u56 56) u120 120),Z496,Z496⟩,(R u71 Z1169 71),Z2048,Z3293⟩,⟨Z689,(R (R Z1393 u89 89) u123 123),Z2349,Z3517⟩,⟨Z864,Z1539,Z2601,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3789,(R u1 Z6 1),(R u1 Z6 1)⟩,Z873,Z1544,Z2639⟩,⟨⟨(R u71 Z320 71),Z3984,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1023,Z1658,(R (R Z2857 u103 103) u120 120)⟩,⟨⟨Z512,Z4107,Z512,Z512⟩,Z1177,(R u57 Z2070 57),(R (R Z3312 u120 120) u124 124)⟩,⟨Z702,Z1426,Z2362,Z3527⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3862,(R u1 Z45 1),(R u1 Z45 1)⟩,Z901,Z1568,(R Z2670 u56 56)⟩,⟨⟨(R u71 Z367 71),Z4010,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1072 u69 69),(R Z1763 u97 97),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z551,Z4147,Z551,Z551⟩,Z1225,(R (R Z2165 u105 105) u108 108),Z3335⟩,⟨(R u71 Z745 71),Z1470,Z2385,Z3579⟩⟩,⟨⟨⟨Z158,Z3939,Z158,Z158⟩,(R Z940 u3 3),Z1595,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z447,Z4033,Z447,Z447⟩,Z1108,(R Z1868 u108 108),(R u57 Z3117 57)⟩,⟨Z605,(R (R Z1311 u28 28) u58 58),(R u60 (R u44 Z2235 44) 60),Z3424⟩,⟨Z787,Z1506,Z2463,Z3632⟩⟩,⟨⟨⟨Z262,Z3962,Z262,Z262⟩,(R Z991 u28 28),Z1633,Z2799⟩,⟨⟨Z478,Z4059,Z478,Z478⟩,(R u7 Z1139 7),(R u101 Z1932 101),(R Z3234 u64 64)⟩,⟨Z661,(R Z1366 u28 28),Z2332,Z3479⟩,⟨(R u1 Z814 1),Z1527,Z2548,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3820,(R u65 Z31 65),(R u65 Z31 65)⟩,Z878,Z1554,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z334,Z3992,Z334,Z334⟩,Z1038,Z1728,(R u57 Z2923 57)⟩,⟨⟨Z522,Z4112,Z522,Z522⟩,Z1193,(R u44 Z2118 44),Z3318⟩,⟨(R u7 Z707 7),Z1434,Z2368,Z3534⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R u65 Z65 65),(R u65 Z65 65)⟩,Z905,Z1581,Z2689⟩,⟨⟨Z386,Z4015,Z386,Z386⟩,Z1083,Z1799,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z575,Z4152,Z575,Z575⟩,(R u57 Z1239 57),(R u44 Z2177 44),Z3341⟩,⟨(R u71 Z751 71),(R Z1494 u89 89),Z2409,Z3596⟩⟩,⟨⟨⟨Z178,Z3944,Z178,Z178⟩,Z948,Z1603,Z2762⟩,⟨⟨Z456,Z4041,Z456,Z456⟩,Z1113,(R u37 Z1876 37),Z3167⟩,⟨(R Z625 u5 5),Z1331,(R u60 (R u44 Z2240 44) 60),Z3439⟩,⟨Z794,Z1510,(R Z2483 u108 108),Z3651⟩⟩,⟨⟨⟨Z285,Z3968,Z285,Z285⟩,(R Z996 u28 28),Z1638,(R Z2803 u120 120)⟩,⟨⟨Z482,Z4064,Z482,Z482⟩,(R u7 Z1148 7),(R u101 Z1937 101),Z3247⟩,⟨Z675,Z1375,Z2342,Z3503⟩,⟨(R u1 Z823 1),Z1531,(R Z2563 u58 58),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,Z882,Z1558,Z2651⟩,⟨⟨(R u7 Z342 7),Z3997,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1049 u5 5),(R Z1734 u33 33),(R u57 Z2927 57)⟩,⟨⟨Z529,Z4135,Z529,Z529⟩,(R Z1205 u56 56),Z2126,Z3322⟩,⟨(R u7 Z716 7),(R Z1445 u124 124),Z2373,Z3566⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3877,(R u65 Z70 65),(R u65 Z70 65)⟩,Z914,Z1585,Z2700⟩,⟨⟨(R u1 Z398 1),Z4022,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1099,Z1818,(R u57 Z3014 57)⟩,⟨⟨Z593,Z4157,Z593,Z593⟩,(R u57 Z1248 57),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3382⟩,⟨Z768,(R (R Z1498 u89 89) u125 125),Z2418,Z3610⟩⟩,⟨⟨⟨Z183,Z3952,Z183,Z183⟩,Z958,Z1608,Z2773⟩,⟨⟨Z460,(R (R Z4046 u56 56) u120 120),Z460,Z460⟩,Z1123,(R u101 Z1892 101),(R Z3183 u58 58)⟩,⟨Z637,Z1341,(R u37 Z2278 37),Z3449⟩,⟨Z798,Z1514,(R Z2487 u108 108),Z3666⟩⟩,⟨⟨⟨Z291,Z3975,Z291,Z291⟩,Z1004,Z1646,Z2824⟩,⟨⟨Z490,Z4072,Z490,Z490⟩,(R u71 Z1163 71),(R u101 Z1941 101),(R (R Z3260 u123 123) u125 125)⟩,⟨Z680,(R (R Z1390 u89 89) u123 123),Z2346,Z3509⟩,⟨(R u65 Z843 65),Z1536,(R Z2590 u113 113),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3858,(R u1 Z41 1),(R u1 Z41 1)⟩,Z892,Z1563,(R u60 Z2661 60)⟩,⟨⟨(R u71 Z362 71),Z4002,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1058,Z1754,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R Z541 u67 67),Z4140,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1213,Z2135,Z3326⟩,⟨(R u7 Z723 7),Z1455,Z2378,Z3572⟩⟩,⟨⟨⟨Z152,Z3881,Z152,Z152⟩,Z924,Z1590,(R u37 Z2716 37)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4028,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1104,Z1856,(R u57 Z3110 57)⟩,⟨⟨(R Z597 u108 108),(R (R Z4163 u56 56) u120 120),(R Z597 u108 108),(R Z597 u108 108)⟩,Z1288,(R u60 (R u44 Z2226 44) 60),Z3388⟩,⟨Z778,Z1502,(R u44 Z2436 44),Z3616⟩⟩,⟨⟨⟨Z187,(R (R Z3956 u56 56) u120 120),Z187,Z187⟩,(R Z968 u67 67),(R (R Z1629 u28 28) u64 64),Z2784⟩,⟨⟨Z470,Z4053,Z470,Z470⟩,Z1128,(R u37 Z1910 37),Z3211⟩,⟨(R Z651 u69 69),(R Z1362 u28 28),(R u101 Z2304 101),Z3455⟩,⟨Z802,Z1518,(R u57 Z2499 57),Z3690⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3980,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1019,Z1654,Z2845⟩,⟨⟨Z499,Z4077,Z499,Z499⟩,(R u71 Z1171 71),Z2052,Z3294⟩,⟨Z697,Z1421,Z2351,Z3519⟩,⟨Z865,Z1540,Z2615,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3795,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z875,Z1546,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z321 71),Z3987,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1025,Z1712,(R u57 Z2919 57)⟩,⟨⟨(R Z514 u3 3),Z4108,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1182,(R u57 Z2074 57),(R (R Z3315 u120 120) u124 124)⟩,⟨Z703,Z1428,Z2365,Z3528⟩⟩,⟨⟨⟨Z61,Z3864,Z61,Z61⟩,Z902,Z1569,Z2676⟩,⟨⟨(R u71 Z368 71),Z4011,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1075 u69 69),Z1765,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u44 Z553 44),Z4148,(R u44 Z553 44),(R u44 Z553 44)⟩,(R Z1231 u120 120),Z2170,Z3336⟩,⟨(R u71 Z746 71),Z1472,Z2388,Z3589⟩⟩,⟨⟨⟨Z160,Z3940,Z160,Z160⟩,Z944,Z1597,Z2753⟩,⟨⟨Z450,Z4034,Z450,Z450⟩,Z1109,(R Z1869 u108 108),(R u57 Z3118 57)⟩,⟨Z609,(R (R Z1312 u28 28) u58 58),(R u60 (R u44 Z2237 44) 60),Z3425⟩,⟨Z788,Z1507,Z2464,Z3635⟩⟩,⟨⟨⟨Z264,Z3963,Z264,Z264⟩,(R Z992 u28 28),Z1634,(R Z2800 u120 120)⟩,⟨⟨Z479,Z4060,Z479,Z479⟩,(R u7 Z1141 7),(R u101 Z1933 101),(R Z3235 u64 64)⟩,⟨Z662,Z1367,Z2335,Z3488⟩,⟨(R u1 Z817 1),Z1528,Z2554,Z3713⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3823,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z879,Z1555,Z2647⟩,⟨⟨(R u7 Z336 7),Z3993,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1044 u5 5),Z1729,(R u57 Z2924 57)⟩,⟨⟨Z523,Z4132,Z523,Z523⟩,Z1194,(R u44 Z2119 44),Z3319⟩,⟨(R u7 Z710 7),Z1437,Z2369,Z3550⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R u65 Z66 65),(R u65 Z66 65)⟩,Z906,Z1582,(R (R Z2694 u120 120) u124 124)⟩,⟨⟨(R u1 Z389 1),Z4017,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1089,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u57 Z3010 57)⟩,⟨⟨Z577,Z4153,Z577,Z577⟩,(R u57 Z1242 57),Z2188,Z3352⟩,⟨Z754,(R (R Z1495 u89 89) u125 125),Z2411,Z3598⟩⟩,⟨⟨⟨Z179,Z3945,Z179,Z179⟩,Z950,Z1604,Z2770⟩,⟨⟨Z457,Z4042,Z457,Z457⟩,Z1115,(R u37 Z1885 37),(R (R Z3179 u58 58) u64 64)⟩,⟨Z628,(R u122 Z1333 122),(R u60 (R u44 Z2242 44) 60),Z3443⟩,⟨Z795,Z1511,(R Z2484 u108 108),Z3661⟩⟩,⟨⟨⟨Z287,Z3971,Z287,Z287⟩,Z999,Z1639,(R Z2805 u120 120)⟩,⟨⟨Z484,Z4067,Z484,Z484⟩,(R u7 Z1149 7),(R u101 Z1938 101),Z3257⟩,⟨Z676,Z1384,Z2343,Z3505⟩,⟨(R u1 Z828 1),Z1532,(R Z2565 u58 58),Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3833,(R u1 Z38 1),(R u1 Z38 1)⟩,Z884,Z1559,(R u60 Z2655 60)⟩,⟨⟨(R u7 Z343 7),Z3999,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1050,Z1749,(R u57 Z2928 57)⟩,⟨⟨Z535,(R (R Z4136 u56 56) u120 120),Z535,Z535⟩,(R Z1206 u56 56),(R u44 Z2128 44),Z3323⟩,⟨(R u7 Z719 7),(R Z1446 u124 124),Z2374,Z3568⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,(R u65 Z71 65),(R u65 Z71 65)⟩,Z917,Z1586,(R u37 Z2703 37)⟩,⟨⟨(R u65 Z415 65),Z4025,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1101,(R u44 Z1820 44),(R u57 Z3015 57)⟩,⟨⟨(R Z594 u108 108),(R (R Z4158 u56 56) u120 120),(R Z594 u108 108),(R Z594 u108 108)⟩,(R u57 Z1250 57),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3384⟩,⟨Z770,(R (R Z1499 u89 89) u125 125),(R Z2432 u103 103),Z3613⟩⟩,⟨⟨⟨Z184,Z3953,Z184,Z184⟩,Z961,Z1614,(R Z2774 u56 56)⟩,⟨⟨Z462,Z4048,Z462,Z462⟩,Z1124,(R u101 Z1901 101),(R (R Z3184 u58 58) u64 64)⟩,⟨Z641,Z1355,(R u37 Z2281 37),Z3451⟩,⟨Z799,Z1515,(R u57 Z2490 57),Z3668⟩⟩,⟨⟨⟨Z293,(R (R Z3976 u56 56) u120 120),Z293,Z293⟩,Z1009,Z1650,(R (R Z2829 u39 39) u56 56)⟩,⟨⟨Z491,Z4073,Z491,Z491⟩,(R u71 Z1165 71),Z1957,(R Z3262 u123 123)⟩,⟨Z683,(R (R Z1391 u89 89) u123 123),Z2347,Z3512⟩,⟨(R u65 Z849 65),Z1537,Z2594,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3859,(R u1 Z42 1),(R u1 Z42 1)⟩,Z894,Z1564,(R u60 Z2662 60)⟩,⟨⟨(R u71 Z364 71),Z4005,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1060,Z1756,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R Z545 u67 67),Z4141,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1219,(R Z2142 u58 58),Z3328⟩,⟨(R u71 Z733 71),Z1461,Z2380,Z3574⟩⟩,⟨⟨⟨Z153,Z3882,Z153,Z153⟩,Z926,Z1591,(R u101 Z2729 101)⟩,⟨⟨Z440,Z4029,Z440,Z440⟩,Z1105,Z1857,(R u57 Z3111 57)⟩,⟨⟨(R Z598 u108 108),(R (R Z4164 u56 56) u120 120),(R Z598 u108 108),(R Z598 u108 108)⟩,Z1305,(R u60 (R u44 Z2229 44) 60),Z3390⟩,⟨Z780,Z1503,Z2439,Z3618⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3958,(R Z190 u67 67),(R Z190 u67 67)⟩,Z970,(R Z1630 u64 64),Z2786⟩,⟨⟨Z472,Z4056,Z472,Z472⟩,(R u7 Z1132 7),(R u37 Z1911 37),Z3225⟩,⟨Z652,(R Z1363 u28 28),(R u101 Z2311 101),Z3456⟩,⟨Z803,Z1519,Z2541,Z3699⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3981,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1020,Z1655,Z2850⟩,⟨⟨Z503,Z4078,Z503,Z503⟩,(R u71 Z1172 71),Z2055,Z3300⟩,⟨Z699,Z1422,Z2356,Z3522⟩,⟨Z866,Z1541,Z2616,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3810,(R u65 Z21 65),(R u65 Z21 65)⟩,Z876,Z1551,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z330 71),Z3990,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1028,Z1724,(R u57 Z2920 57)⟩,⟨⟨(R Z515 u3 3),Z4109,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1184,(R Z2086 u33 33),(R (R Z3316 u120 120) u124 124)⟩,⟨Z704,Z1431,Z2366,Z3530⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,Z903,Z1577,Z2677⟩,⟨⟨(R u71 Z369 71),Z4012,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1076,Z1773,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R Z567 u28 28),(R (R Z4149 u56 56) u120 120),(R Z567 u28 28),(R Z567 u28 28)⟩,(R Z1232 u120 120),(R u44 Z2172 44),Z3337⟩,⟨(R u71 Z748 71),Z1481,Z2392,Z3591⟩⟩,⟨⟨⟨Z161,Z3941,Z161,Z161⟩,Z945,Z1598,Z2758⟩,⟨⟨Z452,Z4035,Z452,Z452⟩,Z1110,(R Z1870 u108 108),Z3158⟩,⟨(R Z620 u5 5),(R Z1313 u58 58),(R u44 Z2238 44),Z3427⟩,⟨Z790,Z1508,Z2476,Z3645⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3964,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z994 u28 28),Z1635,(R Z2801 u120 120)⟩,⟨⟨Z480,(R (R Z4061 u56 56) u120 120),Z480,Z480⟩,(R u7 Z1143 7),(R u101 Z1934 101),(R Z3236 u64 64)⟩,⟨Z663,Z1372,Z2339,Z3500⟩,⟨(R u1 Z819 1),Z1529,Z2560,Z3746⟩⟩⟩,⟨⟨⟨⟨Z35,Z3824,Z35,Z35⟩,Z880,Z1556,(R u60 Z2649 60)⟩,⟨⟨(R u7 Z339 7),Z3994,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1046 u5 5),Z1730,(R u57 Z2925 57)⟩,⟨⟨Z525,Z4133,Z525,Z525⟩,Z1196,(R u44 Z2121 44),Z3320⟩,⟨(R u7 Z713 7),(R Z1442 u124 124),Z2370,Z3563⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R u65 Z68 65),(R u65 Z68 65)⟩,Z907,Z1583,(R (R Z2695 u120 120) u124 124)⟩,⟨⟨(R u1 Z392 1),Z4018,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1091,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 Z3011 57)⟩,⟨⟨Z580,(R (R Z4154 u56 56) u120 120),Z580,Z580⟩,(R u57 Z1244 57),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3353⟩,⟨Z758,(R (R Z1496 u89 89) u125 125),Z2414,Z3599⟩⟩,⟨⟨⟨Z181,Z3948,Z181,Z181⟩,Z952,Z1605,Z2771⟩,⟨⟨Z458,Z4043,Z458,Z458⟩,Z1121,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R Z3180 u58 58) u64 64)⟩,⟨Z631,(R u122 Z1334 122),(R u60 (R u44 Z2243 44) 60),Z3445⟩,⟨Z796,Z1512,Z2485,Z3663⟩⟩,⟨⟨⟨Z288,Z3972,Z288,Z288⟩,Z1000,Z1641,Z2806⟩,⟨⟨Z485,Z4070,Z485,Z485⟩,(R u71 Z1158 71),(R u101 Z1939 101),(R (R Z3258 u123 123) u125 125)⟩,⟨Z678,(R Z1388 u89 89),Z2344,Z3506⟩,⟨Z833,Z1534,(R Z2566 u58 58),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3835,(R u1 Z39 1),(R u1 Z39 1)⟩,Z887,Z1560,(R u60 Z2656 60)⟩,⟨⟨Z360,Z4000,Z360,Z360⟩,Z1051,Z1752,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z538,Z4138,Z538,Z538⟩,Z1209,(R u44 Z2130 44),Z3324⟩,⟨(R u7 Z720 7),Z1447,Z2375,Z3569⟩⟩,⟨⟨⟨Z87,Z3879,Z87,Z87⟩,Z919,Z1588,(R u37 Z2708 37)⟩,⟨⟨(R u65 Z418 65),Z4026,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1102,Z1822,(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64)⟩,⟨⟨(R Z595 u108 108),Z4160,(R Z595 u108 108),(R Z595 u108 108)⟩,(R u57 Z1251 57),(R (R Z2221 u108 108) u123 123),Z3385⟩,⟨Z772,Z1500,(R Z2434 u103 103),Z3614⟩⟩,⟨⟨⟨Z185,Z3954,Z185,Z185⟩,(R Z964 u67 67),(R Z1627 u28 28),(R Z2776 u56 56)⟩,⟨⟨Z467,Z4049,Z467,Z467⟩,Z1126,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u122 Z3201 122)⟩,⟨Z644,Z1358,(R u37 Z2285 37),Z3452⟩,⟨Z800,Z1516,(R u57 Z2493 57),Z3670⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3978,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1012,Z1651,(R (R Z2830 u39 39) u56 56)⟩,⟨⟨Z493,Z4074,Z493,Z493⟩,(R u71 Z1167 71),(R (R Z2032 u39 39) u56 56),(R (R Z3263 u123 123) u125 125)⟩,⟨Z685,(R Z1392 u123 123),Z2348,Z3515⟩,⟨(R (R Z859 u89 89) u113 113),Z1538,Z2598,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3860,(R u1 Z43 1),(R u1 Z43 1)⟩,Z895,Z1565,Z2663⟩,⟨⟨(R u71 Z365 71),Z4008,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1064,Z1758,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z546,(R (R Z4143 u56 56) u120 120),Z546,Z546⟩,Z1220,Z2161,Z3331⟩,⟨(R u71 Z739 71),Z1467,Z2381,Z3575⟩⟩,⟨⟨⟨Z154,Z3883,Z154,Z154⟩,Z932,Z1592,(R u101 Z2736 101)⟩,⟨⟨Z443,(R (R Z4030 u56 56) u120 120),Z443,Z443⟩,Z1106,(R Z1865 u108 108),(R u57 Z3112 57)⟩,⟨⟨Z599,Z4167,Z599,Z599⟩,(R Z1309 u28 28),(R u60 (R u44 Z2231 44) 60),Z3397⟩,⟨Z783,Z1504,(R u44 Z2442 44),Z3619⟩⟩,⟨⟨⟨Z247,Z3960,Z247,Z247⟩,Z971,(R (R Z1631 u28 28) u64 64),Z2788⟩,⟨⟨Z473,Z4057,Z473,Z473⟩,(R u7 Z1135 7),(R u37 Z1913 37),(R Z3232 u64 64)⟩,⟨Z656,(R Z1364 u28 28),(R u101 Z2317 101),Z3458⟩,⟨Z804,Z1520,Z2542,Z3708⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3982,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1021,Z1656,(R (R Z2853 u103 103) u120 120)⟩,⟨⟨Z505,Z4105,Z505,Z505⟩,(R u71 Z1174 71),(R (R Z2061 u103 103) u120 120),Z3306⟩,⟨Z700,Z1423,Z2358,Z3524⟩,⟨Z868,Z1542,Z2618,Z3783⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449839 ok2449839)
