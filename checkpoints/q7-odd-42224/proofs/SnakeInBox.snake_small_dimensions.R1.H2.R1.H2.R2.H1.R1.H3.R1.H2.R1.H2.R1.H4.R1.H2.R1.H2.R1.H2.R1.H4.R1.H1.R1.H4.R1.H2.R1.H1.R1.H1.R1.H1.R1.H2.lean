import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s1795834 : Store4 := (node (node (node (node (node (lf 155653) (lf 12148048020) (lf 136905372803241) (lf 126459138850916)) (node (lf 99516071190675) (lf 125908377182341) (lf 3326211) (lf 99516071190675)) (node (lf 12819095703) (lf 1777753) (lf 3244369) (lf 12819095703)) (node (lf 127005875298467) (lf 12986944728738600517664) (lf 105563585773596) (lf 127005875298467))) (node (node (lf 7231862348606289805445) (lf 104465886920854) (lf 1957999) (lf 7231862348606289805445)) (node (lf 30238650343447) (lf 128107668906183) (lf 3277079) (lf 30238650343447)) (node (lf 123708011454621) (lf 66526963769417) (lf 3391845) (lf 123708011454621)) (node (lf 7315267629) (lf 128108474179749) (lf 125355869110316) (lf 7315267629))) (node (node (lf 95118293082253) (lf 12953575607) (lf 811091) (lf 95118293082253)) (node (lf 10330573015638421454868) (lf 62128917192721) (lf 3391797) (lf 10330573015638421454868)) (node (lf 24741763391493) (lf 119311307448473) (lf 3457393) (lf 24741763391493)) (node (lf 12819243183) (lf 62129454243941) (lf 123157516910646) (lf 12819243183))) (node (node (lf 11879456905) (lf 1153027620231053472) (lf 140754200363224) (lf 11879456905)) (node (lf 121506840682651) (lf 12544200349672429617172) (lf 3293509) (lf 121506840682651)) (node (lf 125906229502117) (lf 53332555767837) (lf 3539325) (lf 125906229502117)) (node (lf 106114751783085) (lf 66528037642281) (lf 131954818023496) (lf 106114751783085)))) (node (node (node (lf 10872832132) (lf 12148048020) (lf 7584194667) (lf 1884262)) (node (lf 99516339658901) (lf 179227241021511) (lf 3514795) (lf 99516339658901)) (node (lf 18143888220177) (lf 53332287348809) (lf 3391829) (lf 18143888220177)) (node (lf 1035927981531660455) (lf 9445746396616225063072) (lf 1277980) (lf 1035927981531660455))) (node (node (lf 40134926016521) (lf 1400987) (lf 16108085478) (lf 40134926016521)) (node (lf 118207768879251) (lf 8560262142083443769480) (lf 3522841) (lf 118207768879251)) (node (lf 123708011454609) (lf 119311441764553) (lf 3539301) (lf 123708011454609)) (node (lf 792728653582860428) (lf 127558718357668) (lf 105565196386356) (lf 792728653582860428))) (node (node (lf 148437157003280) (lf 106115691372703) (lf 8121147479) (lf 148437157003280)) (node (lf 119307817394327) (lf 123709085524113) (lf 3522869) (lf 119307817394327)) (node (lf 55528088969221) (lf 136904298930329) (lf 3408249) (lf 55528088969221)) (node (lf 8781505959783715651750) (lf 66528037642343) (lf 109964048269376) (lf 8781505959783715651750))) (node (node (lf 1543675923) (lf 55531042054213) (lf 140754200363224) (lf 1543675923)) (node (lf 720662262378037388) (lf 120960574849172) (lf 3260743) (lf 720662262378037388)) (node (lf 30239321546787) (lf 123709890928797) (lf 94568200896536) (lf 30239321546787)) (node (lf 97318390276241) (lf 136904835916005) (lf 125358553464916) (lf 97318390276241)))) (node (node (node (lf 4630585349) (lf 11437260579116744491030) (lf 62129722662957) (lf 4630585349)) (node (lf 99516339626117) (lf 15436677319) (lf 3326217) (lf 99516339626117)) (node (lf 87046201075363972919820304) (lf 48934106505241) (lf 3539285) (lf 87046201075363972919820304)) (node (lf 89464347790445215167578120) (lf 7181492323) (lf 116559507521576) (lf 89464347790445215167578120))) (node (node (lf 110511187370117) (lf 532509) (lf 13577312605488510992464) (lf 110511187370117)) (node (lf 118209782210711) (lf 1941713) (lf 3309863) (lf 118209782210711)) (node (lf 11208532131) (lf 123709622509721) (lf 3178861) (lf 11208532131)) (node (lf 1062946280693858444) (lf 108203214782563847118798886) (lf 123157382692916) (lf 1062946280693858444))) (node (node (lf 11678236816) (lf 4362592305) (lf 7986667575) (lf 11678236816)) (node (lf 972865490711134344) (lf 6107603027) (lf 3211583) (lf 972865490711134344)) (node (lf 99517413499043) (lf 6376087635) (lf 3506553) (lf 99517413499043)) (node (lf 35737416605737) (lf 57731273269289) (lf 131954281152576) (lf 35737416605737))) (node (node (lf 1220629) (lf 1459221259681832964) (lf 141303419248833) (lf 1220629)) (node (lf 4228128799) (lf 103367511432038939215151174) (lf 3490121) (lf 4228128799)) (node (lf 56628540203047) (lf 1826911) (lf 116558433779736) (lf 56628540203047)) (node (lf 106114751733905) (lf 136904835915977) (lf 123159664394326) (lf 106114751733905)))) (node (node (node (lf 10000343173) (lf 11437512784544503480342) (lf 132507057823917) (lf 10000343173)) (node (lf 7822122132367603810436) (lf 44535120437257) (lf 3260687) (lf 7822122132367603810436)) (node (lf 88521223381137) (lf 53332287332377) (lf 3277151) (lf 88521223381137)) (node (lf 1044931881915941000) (lf 13134568226422340206660) (lf 126455112319016) (lf 1044931881915941000))) (node (node (lf 756688309946753156) (lf 1564735) (lf 9445818463007429755056) (lf 756688309946753156)) (node (lf 18143619768341) (lf 1941725) (lf 3457321) (lf 18143619768341)) (node (lf 24741763391523) (lf 123709622493385) (lf 3309935) (lf 24741763391523)) (node (lf 4228243495) (lf 130857454854310) (lf 136351522422836) (lf 4228243495))) (node (node (lf 5435957257) (lf 141300197744801) (lf 206716307161176) (lf 5435957257)) (node (lf 6241361947) (lf 46734814781461) (lf 3547567) (lf 6241361947)) (node (lf 95119098552453) (lf 6241869909) (lf 3391869) (lf 95119098552453)) (node (lf 62126769446953) (lf 66527500738633) (lf 117661166649416) (lf 62126769446953))) (node (node (lf 29138736029701) (lf 125908377215173) (lf 3187075) (lf 29138736029701)) (node (lf 10805829783) (lf 999917878962077846) (lf 3293515) (lf 10805829783)) (node (lf 127004935774371) (lf 1576312102422495262) (lf 131951596797976) (lf 127004935774371)) (node (lf 3691405347) (lf 136904835899593) (lf 125359358771296) (lf 3691405347))))) (node (node (node (node (lf 141839281831940) (lf 1482916) (lf 136904835670185) (lf 131956697071716)) (node (lf 99516339626131) (lf 1630279) (lf 3350935) (lf 99516339626131)) (node (lf 14966579351) (lf 53332287348821) (lf 3293521) (lf 14966579351)) (node (lf 127005875364007) (lf 12986944728738332016672) (lf 117658213859356) (lf 127005875364007))) (node (node (lf 1122313) (lf 12819194011) (lf 62129856897071) (lf 1122313)) (node (lf 47832447000599) (lf 8560262142083443769540) (lf 3326231) (lf 47832447000599)) (node (lf 106113677861009) (lf 53332287234073) (lf 3424613) (lf 106113677861009)) (node (lf 7315234853) (lf 130307497435301) (lf 131952938975276) (lf 7315234853))) (node (node (lf 95118293049477) (lf 12953575599) (lf 811059) (lf 95118293049477)) (node (lf 10330573011789929414664) (lf 1513262256791027728) (lf 3424565) (lf 10330573011789929414664)) (node (lf 55528357437477) (lf 136903762026649) (lf 3482023) (lf 55528357437477)) (node (lf 11745452199) (lf 66527500755045) (lf 125356540198966) (lf 11745452199))) (node (node (lf 14026940553) (lf 1153027620231053472) (lf 17181909224) (lf 14026940553)) (node (lf 121506572230805) (lf 120960776315076) (lf 3342661) (lf 121506572230805)) (node (lf 125905692565637) (lf 6510321693) (lf 3383707) (lf 125905692565637)) (node (lf 132503030849709) (lf 62129453998121) (lf 1638472) (lf 132503030849709)))) (node (node (node (lf 1089541) (lf 12148048020) (lf 7315742821) (lf 136355548954736)) (node (lf 117108525703317) (lf 179227241136199) (lf 3547567) (lf 117108525703317)) (node (lf 53328528777241) (lf 66526963769431) (lf 3424597) (lf 53328528777241)) (node (lf 1384489) (lf 6913040483) (lf 98967321215016) (lf 1384489))) (node (node (lf 40134926082057) (lf 12752076954) (lf 16108085422) (lf 40134926082057)) (node (lf 100615985504407) (lf 8560262142083443753096) (lf 3178785) (lf 100615985504407)) (node (lf 8265006124671624741008) (lf 136903762043093) (lf 3359079) (lf 8265006124671624741008)) (node (lf 1062946280693907620) (lf 129757741613220) (lf 109963242962996) (lf 1062946280693907620))) (node (node (lf 1302673) (lf 12819292319) (lf 8121147447) (lf 1302673)) (node (lf 119307280490633) (lf 132505178546321) (lf 3359031) (lf 119307280490633)) (node (lf 88255274414894044026257412) (lf 136903761928345) (lf 3424633) (lf 88255274414894044026257412)) (node (lf 1450033) (lf 62129454243881) (lf 117660629778496) (lf 1450033))) (node (node (lf 82814444134824463330082835) (lf 55530236715013) (lf 25502253148) (lf 82814444134824463330082835)) (node (lf 990879889489084564) (lf 1761367) (lf 3342663) (lf 990879889489084564)) (node (lf 56627600613411) (lf 15101304989) (lf 98966247473176) (lf 56627600613411)) (node (lf 106114751766673) (lf 128108608659657) (lf 126458065109076) (lf 106114751766673)))) (node (node (node (lf 2483200005) (lf 11437512784544503578662) (lf 7315693613) (lf 2483200005)) (node (lf 117108525670533) (lf 15436792007) (lf 3162383) (lf 117108525670533)) (node (lf 106113677910173) (lf 66526426882073) (lf 3359063) (lf 106113677910173)) (node (lf 10920940888539839889416) (lf 6913024035) (lf 117659019165736) (lf 10920940888539839889416))) (node (node (lf 92919001391241) (lf 434221) (lf 13577312605488510992432) (lf 92919001391241)) (node (lf 819742003801809042) (lf 1810629) (lf 3326247) (lf 819742003801809042)) (node (lf 11476983971) (lf 136903762043081) (lf 3309933) (lf 11476983971)) (node (lf 1433647) (lf 108203214755541699262988326) (lf 125356405981236) (lf 1433647))) (node (node (lf 1187857) (lf 4362592289) (lf 2039929) (lf 1187857)) (node (lf 972865490711117960) (lf 5704933395) (lf 3277119) (lf 972865490711117960)) (node (lf 125905692565667) (lf 1810525) (lf 3539321) (lf 125905692565667)) (node (lf 26941055115281) (lf 66528037642341) (lf 136352327729216) (lf 26941055115281))) (node (node (lf 46730922074131) (lf 1459221260487139332) (lf 141303889133792) (lf 46730922074131)) (node (lf 4228112407) (lf 103367511432038939215151126) (lf 3162443) (lf 4228112407)) (node (lf 10847144907794660253730) (lf 53332690034775) (lf 117657945423896) (lf 10847144907794660253730)) (node (lf 132504104607889) (lf 136904835915945) (lf 125358687682646) (lf 132504104607889)))) (node (node (node (lf 13221568645) (lf 12752183462) (lf 16175177901) (lf 13221568645)) (node (lf 7822230218758660702340) (lf 99135754527523827993837576) (lf 3293455) (lf 7822230218758660702340)) (node (lf 106113677893785) (lf 66526426865737) (lf 3318163) (lf 106113677893785)) (node (lf 11745468587) (lf 13134568226422340206628) (lf 131952670539816) (lf 11745468587))) (node (node (lf 900803498022609028) (lf 35738356211759) (lf 974947) (lf 900803498022609028)) (node (lf 13745439023113) (lf 1810573) (lf 3522857) (lf 13745439023113)) (node (lf 29139809902627) (lf 136904298930389) (lf 3342703) (lf 29139809902627)) (node (lf 7449468967) (lf 127558852591782) (lf 1474612) (lf 7449468967))) (node (node (lf 3288604689) (lf 106115624206496) (lf 1693419988264484952) (lf 3288604689)) (node (lf 6241394717) (lf 12544200349672429731908) (lf 3178821) (lf 6241394717)) (node (lf 125905692598437) (lf 51133398294557) (lf 3416479) (lf 125905692598437)) (node (lf 62125695639569) (lf 66527500738601) (lf 123158724870216) (lf 62125695639569))) (node (node (lf 46730922074117) (lf 117111478853765) (lf 3195139) (lf 46730922074117)) (node (lf 12819112095) (lf 122060287959190) (lf 3342667) (lf 12819112095)) (node (lf 100617059377319) (lf 123710025162911) (lf 1245208) (lf 100617059377319)) (node (lf 3691405331) (lf 136904835899561) (lf 131956428636256) (lf 3691405331))))) (node (node (node (node (lf 1335429) (lf 1482900) (lf 9150666052579047833768) (lf 1867876)) (node (lf 117110136283283) (lf 56630687899719) (lf 3449251) (lf 117110136283283)) (node (lf 1318945) (lf 66526426882133) (lf 3342673) (lf 1318945)) (node (lf 819750800968704162) (lf 12986944727638820388896) (lf 125354795368476) (lf 819750800968704162))) (node (node (lf 22541666164741) (lf 1564843) (lf 1648379043718709294) (lf 22541666164741)) (node (lf 47832446984211) (lf 7969930299079227113608) (lf 3408153) (lf 47832446984211)) (node (lf 123705863905425) (lf 66526963769369) (lf 3457381) (lf 123705863905425)) (node (lf 97318390292645) (lf 129757943210180) (lf 1409068) (lf 97318390292645))) (node (node (lf 11611119757) (lf 12953575583) (lf 679987) (lf 11611119757)) (node (lf 10330573015638421454856) (lf 1513271052884049936) (lf 3473717) (lf 10330573015638421454856)) (node (lf 29139809902597) (lf 136904298930377) (lf 3252619) (lf 29139809902597)) (node (lf 12819226791) (lf 57731273498697) (lf 131953610063926) (lf 12819226791))) (node (node (lf 11879587985) (lf 140750441808032) (lf 17181909208) (lf 11879587985)) (node (lf 121506840682645) (lf 120960776315028) (lf 3211591) (lf 121506840682645)) (node (lf 125906229436549) (lf 6241820701) (lf 85772107743256) (lf 125906229436549)) (node (lf 132504104607919) (lf 66527500509225) (lf 117661971955796) (lf 132504104607919)))) (node (node (node (lf 1409359877) (lf 1499191) (lf 59930565189677) (lf 1966192)) (node (lf 99516071190661) (lf 127008023060679) (lf 3178761) (lf 99516071190661)) (node (lf 53328528744465) (lf 53332287348761) (lf 3473749) (lf 53328528744465)) (node (lf 22542605918217) (lf 7181475939) (lf 100066832859176) (lf 22542605918217))) (node (node (lf 9740205143287027277828) (lf 532533) (lf 1974385) (lf 9740205143287027277828)) (node (lf 118209782161559) (lf 22146793562) (lf 3178789) (lf 118209782161559)) (node (lf 1335331) (lf 123709622509769) (lf 3457383) (lf 1335331)) (node (lf 1062946280693907596) (lf 1062977070777794724) (lf 116560312827956) (lf 1062946280693907596))) (node (node (lf 1433745) (lf 864796144030826654) (lf 7986798679) (lf 1433745)) (node (lf 972865490711134356) (lf 132506252353681) (lf 3473719) (lf 972865490711134356)) (node (lf 95119098552483) (lf 8265118743802991411352) (lf 3449251) (lf 95119098552483)) (node (lf 26941189365801) (lf 66527500755017) (lf 125357211287616) (lf 26941189365801))) (node (node (lf 10134659219) (lf 55531042021381) (lf 141303956250817) (lf 10134659219)) (node (lf 990879889489084556) (lf 48934106488855) (lf 3408201) (lf 990879889489084556)) (node (lf 30239724216359) (lf 14832803997) (lf 105563317338136) (lf 30239724216359)) (node (lf 132504104607917) (lf 136905372803303) (lf 131955623329876) (lf 132504104607917)))) (node (node (node (lf 4630683653) (lf 11437512784544503578646) (lf 13429734148749317144620) (lf 4630683653)) (node (lf 117110136348821) (lf 1646665) (lf 3211535) (lf 117110136348821)) (node (lf 106113677910169) (lf 53332287332425) (lf 3473751) (lf 106113677910169)) (node (lf 10920940892388331929608) (lf 1876069) (lf 123156577386536) (lf 10920940892388331929608))) (node (node (lf 110511187435657) (lf 434205) (lf 13577312605488242360368) (lf 110511187435657)) (node (lf 963857191877664914) (lf 1941701) (lf 3375401) (lf 963857191877664914)) (node (lf 93469629776035) (lf 119311441666201) (lf 3162479) (lf 93469629776035)) (node (lf 4228259887) (lf 108203214782563847118569510) (lf 126455917625396) (lf 4228259887))) (node (node (lf 2214731785) (lf 35738356162593) (lf 1693419988264484952) (lf 2214731785)) (node (lf 10671595675) (lf 6107619411) (lf 3350935) (lf 10671595675)) (node (lf 125906229436579) (lf 53332555817045) (lf 3187075) (lf 125906229436579)) (node (lf 62125695672361) (lf 62129454227529) (lf 1572928) (lf 62125695672361))) (node (node (lf 46731190509587) (lf 14295834821) (lf 141303352131776) (lf 46731190509587)) (node (lf 6375858207) (lf 103367511405016791359471638) (lf 3195211) (lf 6375858207)) (node (lf 10847144912193109418018) (lf 53332690034719) (lf 123155503644696) (lf 10847144912193109418018)) (node (lf 8855301943827497287824) (lf 136905372803301) (lf 131955757547606) (lf 8855301943827497287824)))) (node (node (node (lf 11074183301) (lf 12752183446) (lf 15906676909) (lf 11074183301)) (node (lf 1237015) (lf 99135754527527676485877768) (lf 3326223) (lf 1237015)) (node (lf 123705863938201) (lf 48933972287513) (lf 3490145) (lf 123705863938201)) (node (lf 11611234467) (lf 13134550210374361710628) (lf 1376296) (lf 11611234467))) (node (node (lf 900812294115631236) (lf 35738356211743) (lf 974931) (lf 900812294115631236)) (node (lf 18143619768329) (lf 62128917192777) (lf 3309873) (lf 18143619768329)) (node (lf 55528088969251) (lf 123709622493337) (lf 3408241) (lf 55528088969251)) (node (lf 7449600047) (lf 130857387475110) (lf 105565330604086) (lf 7449600047))) (node (node (lf 5436219409) (lf 140750441922736) (lf 206716307046488) (lf 5436219409)) (node (lf 88521223397525) (lf 12544200349672429731860) (lf 3195205) (lf 88521223397525)) (node (lf 99517145063557) (lf 6241869853) (lf 3441021) (lf 99517145063557)) (node (lf 91882494649641645491191824) (lf 57731139051561) (lf 125357748158536) (lf 91882494649641645491191824))) (node (node (lf 46732801155093) (lf 15369674949) (lf 3227907) (lf 46732801155093)) (node (lf 10671579287) (lf 118761685827734) (lf 3178833) (lf 10671579287)) (node (lf 127005875314855) (lf 15034212510) (lf 92369446043676) (lf 127005875314855)) (node (lf 1482805) (lf 128108474212521) (lf 136354475212896) (lf 1482805))))) (node (node (node (node (lf 1335443) (lf 12148048020) (lf 1941613) (lf 131956831289446)) (node (lf 86321931657349) (lf 179226167279687) (lf 3482023) (lf 86321931657349)) (node (lf 53328528793625) (lf 48934106603545) (lf 3375445) (lf 53328528793625)) (node (lf 1035923583082487970) (lf 141302345490593) (lf 131951865233436) (lf 1035923583082487970))) (node (node (lf 22541666230281) (lf 1564827) (lf 1648378493627318318) (lf 22541666230281)) (node (lf 10256777031044749778962) (lf 8560262138234951729288) (lf 3490073) (lf 10256777031044749778962)) (node (lf 123708011454617) (lf 66526426767385) (lf 3506533) (lf 123708011454617)) (node (lf 97318390292621) (lf 129757943210148) (lf 100067638165556) (lf 97318390292621))) (node (node (lf 385041) (lf 106115691372719) (lf 8121147495) (lf 385041)) (node (lf 10330573015638421438472) (lf 132506252353737) (lf 3506485) (lf 10330573015638421438472)) (node (lf 55528894308389) (lf 123709622395033) (lf 3375481) (lf 55528894308389)) (node (lf 16040452263) (lf 57731273498665) (lf 1490998) (lf 16040452263))) (node (node (lf 7674638256168252833928) (lf 1613893) (lf 16712007896) (lf 7674638256168252833928)) (node (lf 121506572181645) (lf 118761551593620) (lf 3227975) (lf 121506572181645)) (node (lf 1368103) (lf 15101305045) (lf 92369177608216) (lf 1368103)) (node (lf 106114751766697) (lf 132506789404901) (lf 123159530176596) (lf 106114751766697)))) (node (node (node (lf 2483101701) (lf 34638307581975) (lf 7584194661) (lf 2031736)) (node (lf 117110136316053) (lf 14362935495) (lf 3227913) (lf 117110136316053)) (node (lf 53330676293657) (lf 66526426882121) (lf 3490133) (lf 53330676293657)) (node (lf 10920940892388331929636) (lf 6778806307) (lf 105564391079976) (lf 10920940892388331929636))) (node (node (lf 9740205152083120300036) (lf 532525) (lf 62129722499121) (lf 9740205152083120300036)) (node (lf 118209782145171) (lf 1810641) (lf 3227941) (lf 118209782145171)) (node (lf 2617548835) (lf 136904298930391) (lf 3539303) (lf 2617548835)) (node (lf 1062944631225090188) (lf 1892455) (lf 117659824472116) (lf 1062944631225090188))) (node (node (lf 1433759) (lf 1581121) (lf 7986798647) (lf 1433759)) (node (lf 972861642219094152) (lf 5839167571) (lf 3522871) (lf 972861642219094152)) (node (lf 99517145063587) (lf 6376104027) (lf 3473785) (lf 99517145063587)) (node (lf 62125695688745) (lf 66527500754985) (lf 126456722931776) (lf 62125695688745))) (node (node (lf 10403111059) (lf 1459212463588810756) (lf 141303956119745) (lf 10403111059)) (node (lf 990879889489035404) (lf 52232641372183) (lf 3457353) (lf 990879889489035404)) (node (lf 56628540153895) (lf 123160135106716) (lf 109961363914776) (lf 56628540153895)) (node (lf 132503030833297) (lf 132506789404873) (lf 1736788) (lf 132503030833297)))) (node (node (node (lf 4630814725) (lf 11437512780695877238806) (lf 16175177957) (lf 4630814725)) (node (lf 117110136283269) (lf 44535120453641) (lf 3244303) (lf 117110136283269)) (node (lf 123708011454623) (lf 66526963769429) (lf 3539287) (lf 123708011454623)) (node (lf 10920940892388331913224) (lf 59930162274341) (lf 125355600674856) (lf 10920940892388331913224))) (node (node (lf 110512261177481) (lf 368669) (lf 13577312604388730732592) (lf 110512261177481)) (node (lf 1253401) (lf 1613965) (lf 3408169) (lf 1253401)) (node (lf 1351717) (lf 136903762043033) (lf 3285391) (lf 1351717)) (node (lf 7449485359) (lf 130857454854342) (lf 131953475846196) (lf 7449485359))) (node (node (lf 3288473609) (lf 1441187619047604256) (lf 206716307161192) (lf 3288473609)) (node (lf 10537361555) (lf 1744981) (lf 3440961) (lf 10537361555)) (node (lf 99517413531813) (lf 6510321755) (lf 3219847) (lf 99517413531813)) (node (lf 35737416572945) (lf 62129454227497) (lf 116561655005256) (lf 35737416572945))) (node (node (lf 46731190542357) (lf 15369576645) (lf 3162371) (lf 46731190542357)) (node (lf 10805829787) (lf 122060287959238) (lf 3244363) (lf 10805829787)) (node (lf 100616656707747) (lf 53332690001951) (lf 125354526933016) (lf 100616656707747)) (node (lf 3691421747) (lf 132506789388489) (lf 1753174) (lf 3691421747)))) (node (node (node (lf 13221798021) (lf 12282282134) (lf 131957302001836) (lf 13221798021)) (node (lf 30238247673875) (lf 99135754527527676485861384) (lf 3391763) (lf 30238247673875)) (node (lf 106113677893777) (lf 66526426865689) (lf 3514795) (lf 106113677893777)) (node (lf 95669055742114) (lf 13134568226422339960868) (lf 100067101294636) (lf 95669055742114))) (node (node (lf 900812294652502148) (lf 1432179870104141854) (lf 974899) (lf 900812294652502148)) (node (lf 48929945346057) (lf 53331750363153) (lf 3375413) (lf 48929945346057)) (node (lf 29140078370853) (lf 136903762026697) (lf 3441009) (lf 29140078370853)) (node (lf 11879702695) (lf 1908841) (lf 117659958689846) (lf 11879702695))) (node (node (lf 10805715081) (lf 140750441922720) (lf 141303956185305) (lf 10805715081)) (node (lf 88521223397517) (lf 12544182333624451366932) (lf 3227973) (lf 88521223397517)) (node (lf 99517413499013) (lf 6510321749) (lf 3473789) (lf 99517413499013)) (node (lf 97318524526761) (lf 66528037642313) (lf 126457259802696) (lf 97318524526761))) (node (node (lf 86321931657363) (lf 14295801989) (lf 3252619) (lf 86321931657363)) (node (lf 12819095707) (lf 122060220711062) (lf 3211601) (lf 12819095707)) (node (lf 127005338427555) (lf 1843297) (lf 94568469331996) (lf 127005338427555)) (node (lf 1387137825643986964) (lf 136905372803273) (lf 1835104) (lf 1387137825643986964))))))
set_option maxRecDepth 524288 in
private def p1795834 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x16141fe83ac855f0abc1b582350afd0abe37a82af03c207ac32e82d70e261c9a157c2af05ae1c4c12d42af85ae197438982c9006a1c72138c2330baa021c14a8353055e038c33b859f0b4615a4225870b00fa152c2a486730a9a156c2ae850905ba0b84168801708d60e5c2048271055919de35f82d706de1c94395872d02261b3c33b472d8e4a114c23946778e4a19dc395c2d706de07ac394472581c61c7e32e82d706de047c0f580410e490abe15785a088e711cc12f45a184661692157c2d70baa1c4c2d082af0e3e078416b836f0e4f0144391c0d5045606740d386eb01d11c7e11985d5010e0b5c2d0871308a611cc1304537839e076c269c23f09a6012224cc5370931168632e82af85ae0dbc38981eb006a0104157806681cf039c22c408786a60b5c38f836f010e16840f687270e461ca608f825a8e4f19741a9871f010e168416b836f03da038c08f80410d7e1c9622c80e701d20ae40ae45a181c6167c2b4844b0e1601f42a585490ce615342ad81370aba1424170826708d6101c1cb85a107ee0eb2391c1ed0d7e19de16b836f01c61164073862586de1894070811300a2066c11540e78a92156c2a5854d0aba0d4c03880e7098204dc0d882cb880e11aa071c317063e15d2043c5a50e3e038c01a865d05ae1c4c0f6808681c7169438f82d70e2607b41b782cb0cba021e1b7862500fe038c04386770011189615c86248e4307dc345462586de0aec074867503590b2e16586248e3f16940f684710e3e197412e471f8252099238ec2bb00cd12e60ff84b9031d1c6e34484b903fd1c6622b87178a96153437e42d988820b641ce4715859e0b72389c11b024e0dba388c10100a11c3e15982af0545091e124824700a11c36056866e806700cc033470b889611622acc5590ab6152422e4709859e0bd2383c2bd086d1c161f084568e070fdc1d242fb813a0dc417d4701829a06740d446ff833a04d2339c6730cc10b5616a837305e11bf62ae846a8233010408c80ee88ef155423b800289bf151426f448f8a8a123a37dc609089e171a37cc5f708a2171a37bc22d0b75123624682dc8d971b2c2c444fb89f60ab237ac2350b111bce07c80fb043918be18c807d06be031c31784c08de30e2c1e386890d720e6a377c1f7042d0a7615f829c8caf087c10e81c50cad184e2ac861308b1198e33186088ddb04842ff46eb810e01fc00446e987220e4c26146e786be0b72372c0a1013e11fa371c1470cc11b860b085a48983130428486df83fe111416e4655883a0eaa25cc65509711b7611b85a48c3711b430d46db8146114410a46d9848a1b5e06a822a8dab047c32e46d381aa096c368c1eb0d9f078402846cd845a1752292c52507311b2e11885d48abf11ac292c55f0a491b2610185ba8c2307fc308845c895302542c4448b891612a2363c08f04091b1604a82048d8701140d746658cca12e2243c4870971187630e845a8d83058410446ab80ee1aaa35fc44b0b8d13de27b82ac8d7b18bc28446bb873e1ae632684b68d6f0d2c23346b584d20f541cf46b386c21aba358c39d08820b7a357c31504d20b82356c33708c91aae08586a68d530c74353c02b018d1a9622386088d4701f416f46a1879a116a33fc4470896182433f85c68d3f09f41d5469d8282065a34dc04503611a5e01583270d1e1a5c061469988ba030434bc551094f147c25343a9874e0ad41d4469586421172349c3e3057a0a72348c0ad043d1a3e193845c8d1b0a341f583ba8d17113c0b782128d130f1c0b7818e87eb0fd42b1c46d08c5144e2b1851289a7126429b84d28d0f0194028468582c6054c004468384f20fac1d4442b876e0eec0e3842a8d0302ac0284031806209ec15344f383e60794028427184e213cc2aa84da88f311e427982ac8cff02b4331467d87160e6a33dc3e508b919e62ae850b8a9a142a33ac19b0ce9055e0ab82028cef067411544f589ea0ab233ac0d500a119ce308845889070ab424184fa8cbb090c32e41df83be0142338c3ff08c1053e10282030106053a337c241043919b624682de835706740d5466b8896115c30886608cd3054410444e98a6e13a2333c52508ae1996243854e8cc70a3417e455f8a86157a330c1f703fd197e1c583c30739197612280508cb714942a1850c8cb3070432bc0fb00a1195624384c48ca7184c290465184f20ea2327c437073e14f4326c55b0a41192e18282cf05bd135e1018205010218da12bc3d308ae135c12b464981020812323c2df0c2a1522291c54d0a4519162e681270bf1190e26584b48c830cac232449580920ab424a855709e918fe1f484628a3b147c28e463d810a0812267c48b099d18ee2a6854a8c7314ac2a3463782aa0594004463582de0ec2319c48b099118c6260862f8ab61292246c489098d00be024802f09261554246462d812a0822315c44f0762110c10b4629808206c2313c4eb093b0124241849c8c4b0104033450f883205841d344898912143a311c55b0ab118861a184648c3f0544004461d8996151a295c5630a55132e2b184ca8c37100423144d78a96153426b447f8006012423d8557092911f6001847f08f918661cd84c50c2f150c29246158ab61422261c003055a11f42a284f6890b121426146138ab61522308c5490ab613020aec2230359053e0a7815d0011108e0b884230761) (ReplayFast.packedGroup 6 0x30c3a1c07300f611ca107c48b093e083c062473d87d2119a338c33f0ce119f620781470cf9091e08f8113048e1cf2253c269094d1d0613382e88e7f0cfc23343fb859e01f4373403b87f6079c0ad81990c520eb400d803a8d5f0ccc357471788761c5c22a473d8da20972059c2fd05ee040c03680b285f3027417c473b857a0f8c21a44a780fa129a35ec6bd01811ce619d84648e6f042c060473583b215f2357c40308cd19b619582f68cb711cc27282868a4f09a41ee86af0cb60e7a253c147094e110c220866d03fd129e0a3852685f7129c28e80c105f60e02266c49709991a0617382b305c91036123821b043a060c34041bb881a06ea399c14303aa1044378473183f207ec239472f82de0652396c1ed04c10ede0e986e4838f07b4132418587760edc0e381848e570b7c394c6bd01851c9e167830706be11ac2ae850b05ba01f42dd4715860e1c52392c3190dcd1c8e2ff85e30bee0b1c19683888e3f176c14685f08c5307ac31441bb871a19620dbc1bb036e063a38ec38d07311c4e22083b28d6313dc1c7847c841f083c0ca416182c2080a25ec64d0c2a09b40a486b083bb012425e81dc855b105415685328e07016c06346d785a20b6a367c3270bad02c612d80b10da11a8e1c786a284930994124825e8d3b1b3c23e80250d391b3e09c8169031d14d6109853504291ad614383b28d57074c0cb46a3827a0e6a34bc18f001e0652349c02b03251a161c983b286eb0dd41c04111839e153c24c8553093e00ac15e8195037610d2073c0e70221092612484f28cef0fc433b467f87f219de199846686ab0b441aa82dc8ce709dc38141f5809e012c0fa4527873a14a42938633091207fc22286a288f3099412f82490da1108e162847909f90d8603b83610ce6108a33ac29b073a13b632684ec8ce7129430a86ae8c9f127c245864e8cb3050c1cd464f832e065409b8167040e087c038809d0185040610d821f0202189603680b48c270c6403b836105b9170e1f483a68b47075420882bd0c9d108621084328b3f120426482888b1b113c0b783c707160eca2c2c167032515fe013810d018d15f601583e3032d15a606380c1004e1b922adc02503250b4e16982dc8ab3024404180088aaf104435a455582a2080a2a6c0090a97020c10243fd87ba0ff22a2c3ed08c50a9614682a48a870a0c2a0c02b0d2514de01583230d2514d60b681690dc914b6372816d039a0652290c1690272064a28fc6270515146e1f483a888c30fb42304509808206a215dc24104b60aec36845038af60c942ff44f98af60c9c2f144f589e203940d682b705d113c615c82b505d113be35281810011092e06a824b045507860f081eb09cf197436b805089c30f9434b44d5866a19fa0fec45103f9000e26a80028967135425944a389aa128a248c4d509210ab628d82ac8093146c02444dd8a36138226cc51b0a0512be2a284ae8993151427344c18aae13d2239c55708e512ee2ab84dc891b155424644ab8aaa14d224fc4d9097501ae2ad806a8937147c27844998a86150224bc5430a59124e2a184ee855b13e4156406b893e01aa024c49b0091123624980488903125c02440038902000a241c1d90a6d108e18a86aa83fb0c1c0fe4341889e108a018c341006111ee1e1867c85e70e2c1d841fd859e028c17941ef89320122019c6f50066021c16b81fd03dd11ce23d800287fb09a414d40338baa038c2ea803304b5088e0b7819282bb0f6c1f0860281970d7c18b861308d500ce2ea8087006501fe2a78617073d00ce32e86bf0082046411180ed00e201fc09b815d080e00cc164847307fa11c406543fd8082088c24183fd0e0a115c1ed86850c050ff60208223026e154c2a484d90ab6132429083fd03fe1714221868507c20e6c2e14483826e16342cd866b0d0a0f4c2cb4473826e17042ca866b0d0a0f6c2fc42c986be0c5c1644033856200ca032c0650cb107be0f7804508e507be34d804503dd11ce07780ed003a035c04d41ef88e603bc07680d701360064158806683c707bc0f1805088e703b433a81a88197010408c82cd0712032c03343fd808204641118071026e1982111c0ed044606a2043c233010e16921b7c11300a1021e04386f4816302c410e42bb81560872072c2b9057606b2071c24104b5021e1b580870baa0dbc07281e103d60144089824706a61b6439182b9034a038c15983ab0c0a103c1e9855908d503962ea80e5010d0dbe2ea836f010d0f260688035048d0dbe15d82b905660d4c07281ed03ce07840f585fb0b36014418b811301aa1b6407481a500e20eac16482d9828e180a072c2d70482039412d42c98982156c2a48459087e10f424681fe855f111c1e48454810f021c11a836b0b1109c616c82da810f08cc04385a481cb047c0728624810f1afc04340e784e20122043c0870baa0b5c1b780e7055e1c9422981eb03c207b4028811308e50abe15782d70e2607ac0f0836f0e3e1c9a073c087055e175416b836f01ce1c7c3948624855f0c6c18b85da84e3124c2aa84aa810f08cc2ea808704e20abc35f835306d60ff422c82350592152c2a485650b0e15f42a6855b00fa157428484c105ba051409d82d305a2000c23584810812120a1fec31f046a1592164c459046a152c2a485650b0e15342ad807d0aba142426082e1026e099c2358407081e)) (q (ReplayFast.packedGroup 6 0x3a403886f70b5217342e785bd03ee1c6a05ec065039608e4099803f000a06740228153000e04d40d7813702a2026c05e80e901aa078a09ac18b083607d40e0413383160674022813302a206a40bc813482ff0d7c37a4179837e0622099c19d008a054c0998605028e16ea099c19d008a054c2ea81d9045a04ca05ec6070b8a180c05e85b6826716cc2da85a7081e1bc207fc4cb0e42171a07ec089040103ee10c843f042101be11685d500de067402281e101ca03b4113825a80df00140ce81e102f201140d481510dfe04dc0a9803f035a0ad420381330db204b4082812102360dbc08f837d056200e40d98243045603fc07d806f044203f207dc2eb02fe17e42d885950bce15d438f80fb07ae01f417f82f70bfa0274180869882ff06a409b81ad080e15ec2dd85ef02f701f41af831908d615842ae86330a161b7a07fc6030bda16dc2cd85fb0af201f439384a7059217d42f080ff0c1503f607e817b030205fc2c885670e4e164a0bfc57b0bde01f4317802502fd060607e85f90b2a179c2e085750be201f405186e30c6203020bfc35f0e4e1bd42df84a50ad105ee0bd856a82bb0d4c2af412b857203b208cc4430876084a07fc333054903ee2f3871f0aea0eec25383f10bb502f634486430e41013623984ff058500fe28485bb01f605e4022859d033a054c01f821f009a04d409b80bd0dfe06b4203860f02ba1b34120865d0d7e171c08f87190cd601c41a980ee817b04ac10f404d843e08e407d8179008a167401f8509033a054c0b3813102fe06040d481af039607840328407009a03fc02881e3017a046411685d282330cfc1ed8147031e12d425b8487099619342a7839b088610ec10987050b8902f62d985b90b4e16a42db83db0896115c12b85470aa61524265849f0c4608640ca80bd08d615ac1a9808b023105e60bc867281f7067407d822b008a035412681e98b3a077e38081e903bd0936159850901f609340ce822b01aa0b9406e856d033a1b4c11542e5808a0db417284f105d213d418081af04ce09d40f081e3026e0f8c35284550a921934273865f0b1e181a273c5b3067f08b42e642b3807e183a07dc045056603ea16cc59b05b216da159c5090daa15b201fc03f067e139a01fc03f06760aca0a9c153083a06ba01fc03f06860aca2c5c1e30dfd00fe01f821f8a12067411580d5043e15b637b85d4849b054c20e869e843f1b4427a80dd04b500fe01f812b808a019407dc227009b0db4076404b83ee1b6a01fc045033a00142b6803f035a06a4098836d056a03ec158804d0096019c1b784e705d209341958625043d03ee32e822701da03ec095456d808a1c02284c1510c59139e28482b28383070427343c1878215b430083cb0c0515b61e383d70c0d0f062cb859b07821662273c1e104990ade13e84e6856715b4273819d056a0acc15b81ad00ca089c076456d833a08ac340836d008a0354045809505c6099c15a827d0d8606b409b814d0396078c368856d0b5608b42c545ab8b560f8e39a83d707c6177239ac60307ba17822d5c5ab045a15aa2d5c5ab0d7708b42db45ab8d7612dc39a822d0b551aee326858f045a16ca2c7c40f073d15b62e8856d0b9217342c783dd081e1aec2be450984ea139e1b682e2826704c4099817f0a12139a3adc27b01260b9a3acc33706960a3a14ec02905391d5e03e82dc897b01ec25e42d380e60b4a39bc3e10a4618ec1cd843b0e091c46121822a8b4709a42d146ff883606b216fc26906360b7a37ec35f05c11bd6311846a8d7b099412f8245848a13ca357c19b035119f6132825f0382018438841458112081209dc145027611f2339c14d0dfd02ce05986808b47050c1f185a28763113c1d8411187c604422b9c3cb0cf913be2258456882f105c339448589de1afa075c0ef01d6010c06b8008880704cc0c34311880211a2031c06300710c3613c82e683e3028c186873682b705bc1e88310806f07c408286cd049e05dc2e381f700fa100c1af82330b4a079c132825b0ae2197401b813702b607fc302848507f7103c37e41f182ee171c357831900fa0fec05186bc82ef1b340bb86f4806f07c401b421b8482086a0cfc40f08d50666147842a816b09a41ce406f80de02d20bdc1990b6d05de120821b02f605dc2b981e703e2067c27346af8d5e17da27ec4fd058915ce1b7825a8773103c2af83b88ae30c0c2ea41c984b607241b743bd848209721dcc40f07160f041cd430388da18320ccc5ad0b6216bc2d9840f0e4d03f607e81990bce0c342f2419986320c1c2f840fd8ae215d41818572806f00dc0cc40b581fa02d2150c3b905420ef23aac03d01a11d4e066801901a11c561b287148e3f1c7c2ba85e70b2a17e4253c31d07ba129a358c02b0646031a0aac1550405125e24b821685bf0b7c22083988ca710fc221865308b50e361c686b08ea3063c332c66508b5136e23b84db04dd194e329839a8e9f0f9c287436f823e0dba3a6c05700b210da3a5c05900aa0e0a389c447079e115a178c71305e10ec6345816f08860ec23a4c63907691d0619584668a2f0cac172451582da05a423f44cd86a61d0224bc18d0185111604e828305f90c4622780a306220a1424b82f5088a110410b84cd0765125e22785170a2a133c24b821708860eca336c32b0cda0bf4081837c8e8f102c09e84c28e8b) (q (ReplayFast.packedGroup 6 0x1bd2159c2690e550a9e28785a4854b18e422d4187894a185403b8714809f013c0c3428f85a20b72145c3d70286063a003c0f1000d06ce002854d012206ca13ec21d071a0e743a38398843b0d6436b41c589fa0e0a027c101009e0714312821c81df024c07740b3865602ca13bc4b30a75070e22781c280ff0f6403f4257881e1cda0e0c44f0381077e22681de81d7001407541c1878e070201fc447007d08c61f08194842b1cc410a41d18462161a0c0c38b03a2050c0c08688849b00ac0ca4221859e0c1416e40af843a02bc004407b80f60882125c02b07ca065a123c6b10589053618c807d06aa0b4c0a6422789221412110c025018d072632482050392080a10fc2050112162210cc3f9074d082636085a482e71c242728288825f04bc0b941df86120f4414282f08393023430f4185851e06120e1c16f079e0ed4315828305f107060b782f2835705440d5402d8d2e00b20d9c15f041106161f48185077604c428d41af882e1812067c27907ee0a8a02fc0ad019e033402f86568353070c201417d87b611520bbc081011a00220a2c56d028a1b2a088c2310b1100de3668111006e15ec22485f70e1a1afa0aec5e307ca1a52090c28102c60eaa088c60f006e04440ae81210af5057601b857b0c4211941808349069618fc23183ed02b904463668037022215ec0e486fb066e02b417e8291043a07041e44111806e1b34236846f022205dc180857b06960d0c0ae41778d9a0c0c23785ff006e04440be82350cee15ec30285e30b1206a40bb85ee8353022c340417d806e15ec37c840d02460aec2d04111806e11b439e83e9022215ea0bbc3150351048635681c882231d64215403783661b3401b86bf0d4a05f410d40b1863e1b3a031c6bf0c1d00de2ce80630d9a00dc30784490bee1afc11a85890b42048412080b080f30754306406380c606cc18f807d087a17fc164835f0e4a05dc09b850b0c2a18142ae854908d619ec22e84070bc60efc0d74063836602dc21d85ff0a0617bc11a858900c618140a383db02ee117403885490c9a0e74133836d05d1018e11a85890bde11242fb86a5016e0e5403185e300f218341f381df0b4101e633d85510936154c245802b07ca112422382bd0222150414f828b09ca12ec10c807904e508662bf86b1020e147a0d9c0370c1d018e13c83eb06520a3415382a30eb6018a0cec3e108b905de21f814707b618420aec6050bde18342ff81a90bc500de01b846502ee057401b817708c60fcc31f83f10bfe178c39c819c82ef05dc11680370baa18242d08235089e16242e38179848e11e20bbc03708c618fc1f9817702f206762ce8605094e17ba0bcc177006e18fc23183ed07e608b41df85d50b3a18343028179005606ca0bbc03708c60fc42f1415d8bfe1824197821e806f05dc11686fb006e00ee0cc85d4806f08b42b8817702ba0fcc2338301033a00ec21e85ef006e181409a85e2807705740bb822d07e6067423383010ae210b41bf80b7087a11d42f7803700fa0d7c37382350a1616242d0855d059600ea108c0f3018905de0bb815c8393087c304419d8b8e113c2288609039217da0aec15d0421066623785fe82bb0dfc0ae843d0b3a171c22784510c1217dc33b85e3064605e42f7807d045a067437385710c0a143421683e90856124c2a141798b8e11442fb844f0c120dfc21d866d06561d04141873d077e0fb4302860d028e103c29b84ed07350576108815d0b3a178c0cc85ef045a05e42ea41998bc600ac0cc83bf08be086210fc44d0bed086611682350d9a15c42c481b3056e18120ccc7410bee113430486cd08da06620aec15d042317fc23786cc82bb10f40ae807d06320d7c37385110a1608b4319855d0ae211ac203840f087e18141fc81ff026e06be13b83ac82bb08441fc83f107fe16742f7860d0c0a182420781af089a15cc038815d0bed084639f85ee83eb0e141a7837883d3101c1d341df883209f41d241a9887a04d61af813481cb01140d480e5003a03ba0e4c3f30e8105760ae85168383096410e41b3828e10ec207839b0a52127c2c2821a835f10ec21f814707ae103c30c81fe82f300ac1af8179013a19ba0cec147087a10fc03e84a703fe176c26384890e49062621d841107ae19620c0c6b9073905e621e807d063a1ca43ab415380b210d20a6c13b09ed04d6134840f05b619e42354133805a04ae247848081ff05bc07d40bd80e2026e09b820080ff0c6c134807f08b501be0a3819280cb01a410b403f8786199c23d403583f6027c10b40058aaa001403785ba800f03cc0604005833a0114002824b0b16001421480070aaa15b2003c2410179001601f8005033a01140a9800700ca078438081ad03520394203841b056204dc0a88429017a08e432e811f00ce03bc038809b006a171c2ce83c1025616cc30081f703fe03fc25f412b8b761b8c25f84c50996185c390839f0bd609a42ef40bd833a01140f081a902620722032c19d008a02f4099813500ca05e40a681df035e03540954179817a167209ac7010b3904ce05e819d008a08ac06a81e8817b06740998135017a08ac06a81e30c1904d6099819d008a06b40d4841b02a21aec2e840bd8266062c0ce804502a6072c03280bd026a06bc20382b9083603bc30186070b8a022416c86f0826b01940e5819d008a054c09b8151044e) (ReplayFast.packedGroup 6 0x8a4004858b02be058c0ac860d0b7618142ce801b02f617ba007c2b901c20a441b685ef000a093c02086290cba1a6c11581a701d2055c2ac860f0b761bac2bd869b03ce16740f6860d03960d4c19b817b0c0a003c17982190dea0f2c2f1853d0e0d01060d281130cba010411281ac822706940f2825a81c3001406b80e10011003e002824f080e072c0d281e703d6078436881ed0b3a069c08980d50c1a055c074860f00e2156420784090b76181417983cb0352086c2e381f702de12e400786eb0af5003e1b685ef06a60cdc0c581110baa0c6409b81470c0a05341798511093e1a6c0e581e10352086c2e3800f02de17dc0f8836682f7051c0bd416d82da0f6c0c9818f036a06bc2658547006106be015844b07b600d410980fb023207e405d80bf0006116c32985490816185432684fb073a092c26d41a38292156a01bc0370ddd061e01382c882fb0b1c08e833f0685055e00285d501d2068c2ac85bb06da021c2f7414f8b12061c2fb412f829e16240ab86dc824b0cbc0e3407586360f64134839905be0e7c38e8441071e004c03a82db00060d6c27d40ad87be103c38b812e8123024410240a984920ef437984f280231ccc0ea814308960f4c20884ef031202a42a985490a7e127c32684370866065c0db81bb073e0af4008842704de137429c40a987a6115c0c485530a9214fc24f864d0822050c0ea8197073e10dc3a68011053206fa028c1170252014202fc16f005608840f88521028207341db403180be0da4049857b0062018c22b8449015217dc09280ad0cad057604782e680bf18141ed805f08b902a601b84490b7617dc198833880bf18141ed80930af6017c05485ef060a17dc26a8456815318141ed805f060200c413a405f8602018c049857b0bc60c3c18d85f70bde115c01b85bb011e017a031c45300c602a42f183e508ad02a622980630e0a1834229806308ae0f6c0d74031812615ec0ae817d06420c5c18585e30bde17dc389845701520a341df83db0062181400482f102620b920bec17d08aa18141b4c3e107ca0da4306415d812615ec22485f709aa057219cc6bf0d2202b402f875301021212049c339012618141ed845c833b1bb41244093833a024c1b4c4170bc5067619c819d0c190ce618f8325060202dc2f784f904eb0ce413a82e285030a04232416182c216921b3c67f0bc50d562748518869b023c334405580aa039a157c2bd053e126c2a882ae86970a3419682a286930b54233413384ae04ca15bc2b708c90cd619f8127068508861e882208613113418440a9866a02a21a3c37f06990d161bf837c86870e242ff4125824a17fa094c1290bfd045e08b85fe824f049c2ff4331866217fa196c32d0bfd0cfe1a385fe859b0b342ff42c7858e17fa19ec37b0bfd0cee1c385fe86730d9c2ff433786d617fa199c3690bfd047608e85fe865f11c42ff432b867a17fa18ac3490bfd0ade19785fe85030cec2ff4257867217fa121c3450bfd03c6078847e8087095c1fd401b83d6010c0f2801b05d108a6089836f0da21aba0d2c1a503c106ce0d9811306de1b44121825c82d7185416e844104960b8431182bb04d208a4260816b09ca1ad2108c69d032a009c24041bf84de0adc16141338422021418641158286155a07cc11509e502a614680a881270f94347406f8c8e116a02bc0c701860424372402184be06fc07c8686803f05bc0fb8037042e1c84079868900de06d402b81328037024c140801f0036008420f4309861e1a8203fc14300fd0c0e18f845a858b0a1c34242298c2a12f412582d30985038606a80e10da208a4072413586be0f54134840f026a110416242fd8a8a1822027c3af009d08461088608830b061430441a9875e06a2150c2a10c110be63a7860885eb19dc30442f38b861822178c6830c110b9634686088307060c304428d851a182216ac3f10c110a761f7860885270ebc149428f87ce182213ec3ed0c1109de1d7840484cb18fc3044135862a04d2125c359051d088e3a8805703250886015822283ff09dc21341eb808a1b4406a81a280cf019c028417b881e05ea06ec0dd052106ce132825f03d6197208fc6bd023e0dbc32e81b283cb0dbc148819b01be06b20efc35708d506e619984648367079412e40ef86ca0882021c04301dd068e14880ec83431484296412f881e0f541cc410d8342068c12540498c2a193425e82d30091012e0868027070a01740cb404984d209f2017c3e5089205bc14281df03660b541da8377072204640de829c801f028c03e81f7006e141c28884cb0a2618cc245804b042e1c240ff80c30182001c0dc8497001e01540178049050a12c409742d9839e076c0f740a981520bf214ec29d0929048e132825d024619720c6c7530ea9029e10b821301e6029a097c18d025d0b260ed81948123024416442d1850a19d2165c3f70ca1093605182cf0a8e144c17a81fd0aa6122c26582170db605a40b7816d01ea167c14480270e8a13920f8c3d10499061e0c381f08593152c0aa8008858b149423542bb881611aa15bc4df0a010a461b7819b0e210a2e1e9858e809f013c08041f180ee07c20c4c3d70a4618ec0c4845684ff075414542118c6e1a0a0d9c449050a0f341d940f181e20842010c04304fe0082059c6710656118414880b28223093c2b68111045e06cc2d242b5880e)))) (q (q (ReplayFast.packedGroup 6 0xc031833f00c217dc149800b058e0fdc07482a304ce17bc0b783cf08960c14167817b08b6044c037800d0a8e1524265861500ca08743744061803e16ea01ec01f0b76002c00f85f702d2021c22583cf007a0c0422d81130a8e110c265868b047203aa01ec1690006002c00f85f7010e0cbc149818b00e6018418285ef011e081c06e8165007a0b9c0f982cd07420e8c21c40618006002c093816f079e062c225845b0226151c22184cb042e1a2c04e823901a2063403080c080e70cbc1fb870f00e5021e001800b024e112c1e7816f00aa17842db833f016217b4182845b0226151c2a484430996185410b809d019a01c404480ef0b0d016e0938037824a169200fc20d006e0a4c00f82330b4a17d4005800309961c8411c822d0b96049c197872c803f168400f860d00b6018e22583cf02de01542f1405b8016000c19f82c7019e016c265852b0e42070411c822d0b9a0cbc00580030b9a1914396405b841a00de2a38062803f183422583cf02de015400180b7010e007c02d80370969021e306817b02260e2c02d4037899614ac01b82ed0769016e05c805b0bd20c1404340b980160cbc366405b88960f3c0b780550016016c18083050bae0b1c1fb82a90046064c0ca813f0396056202dc44b079e05bc02a800b000608cc2d28419010e175c19f82c707ee0aa402d8438810f08cc2d2844b079e116c2a384cb0e4208e40b780550016000c11a822d010e049c3964087810e16040be85c8803f05bc0e081470a5e18cc267849f003e1b8a02ec3cf00a6070202ac2850e920c2200fc00d003d002e02a852b0896002c180802f00ba05bc1e7862b088a0ed202ec02f02de0f3c02a852b0c56002c18581030886112c00180b706420ed414384eb0946029c03484ef0a9e12642a9849f0c66019c07981c1062e0c042f985e50bb209e40ae85af0cc204dc165805d0be901561e780548163023c1864067805e0f3c1d880538a560152017c3cf0896132c014c54708ad002e0b783cf089605ec38585470aa2132c289852b093614743158103076a0ec40798393001608ec014802f014a0bbc02981d903ae095424681c480a71a5c0ca847d0e961202014c70b0a8e132c1e7852b0762002c0b7862b08960ed42a8851d02f608ec079816f079e094c01481ef093a14642758053050e0a5c12881948053019c02c802900a60d54143405383ea0e0a005c70b0a8e132c1e7852b076205bc0bd8053031e06d42258223001501761e7818b08a601740da81db093a13ac1438295057a09dc0f4843080bb1cec21a8287058213ac248802c80b7008c08b4053826e1b2401cc01d0ba9002e31580f309a5000e225857b0072002c19284590a8e14ac0b783cf099618ac2bd844b0072002c192817b076a154c24580350142040c1c983b1017606d40b9828700be088401585510936058c1ca805b00060abc00b8132807305bc1e7844b01460c4c0b8861d0c55002e2bd80930af6039c0b1839502de0f3c0c5844b0a8e154c2a884cb0a56127c24d80350c56040c1da83b101420e4c14180bb036a016c19380bf050e064c27284eb026e11cc24e800b0282014c2d2803900ba13e403ec2790ca9017618f8301016217b416383f70551016e1e7816f093e02ec0da80a10916016c14384e509d611cc24e8025001a1c0a02dc1b50142127c245816f079e088402f80030172077412a86a6800700ac02d805d0d4e0a7c006800308ee138c256814b00fa09ca073c16f079e112c38285470aa615242a88107099614ac245849f0c46126c31581030762061c0c280a107260e44193802b03e2088405c80c7039e039c0998017053e10bc24a835d08d506161e7816f030e112c265852b006a040c1da862b072602ec14380a1039e189a0bdc3cf089619920b9c4e509d611cc24e800d0afd041e0ec816f0a8e154c083849f030e1a5c09941718a56151c225831308b5058e2bd8171020614ac0b14171871618120b4c3cf0896115c2a3852b0382181205dc1f10d2e196a05cc49f017602e4006820f036a1b920b1c5470125056621c8157883216920a6c0a30e8605ca061c0a3060e030a039c2c7066901562a384ee800f12f41b28359098601cc003805480930f7418e8048826705bc22784cb0a5618d431583930dc9047e0f685a48097012c211411d858e0a741a5411b870a0d3c1c140d3867e049c069401987b6112c0b781c10b1a00d414384e5003211cc39881bd027a085c111801a820f14ac265834102e208ec08c402d805a08c2009c10706e900360068013032501960fd8064822f072c0ca411388960f3c152810388960f3c31a40f789e60982076c3e50d2501b6036866e81d70cbc12f80eb04b90086010825c81d7045c27940e586520392074c2c704ae04cc14980ce81cb0a3433182f702060d12070c18b05d60a540ad818481bf07242d240dd824e0cac06940d786be0ee205ac38b078a02d2045c333023a022c07540d5865e047a060c32f024e098a033c1d70e5d01560608055018501162ea812f003a16ea020c46d05f9007611a85a1000a162200dc0a30142120437284c90589006639882150426027c0b48472801f18541708267056a0eaa002c00f03d6006c06e8005008a03b406b80d50012007407280190362066c15880668037003c00280eb02360a4437680f706de037c2bd80d70336) (q (ReplayFast.packedGroup 6 0x17bc088861300aa175200cc3db003205bc0d1400b801a000401a860f000616ec097859d085a0e540198415001614c429984ab09b208242128071008e091a006c0030b7600343028061846e02442c4400d882600d400185bb000204bc2ce81430c1e0f6c0498549046e05fc32686230b1211ac2f7839f012a1332000c001001a016611b85888003000c2dd80290001003600185bb0d8a000601a860f000616ec097859d0bde01642c481110baa0cbc0ce86bf0b8e00341f28001063e024c2a9848b00f6127c002810d00c201fc00d8605026e0a3c1d4400d8222175419786ed000200d43078093063e003419b872280c30f9401581a10189000601a860f02221754000800480b3000c2dd812f0b3a00d430780930a9218542a9848b0a8e14ac18f807706ca03bc35480c705ba0b842fb85e3004610f4133832d058e047415583cf07ee05ac3024055800a1622022c5c70b3a056c2f140418cba04a435e4035808204442ea846d006a15ec1fa8605008a0a042f7831d04d201541df840104fa16741c5802b094e16ec00b82b702860b442fb40558222158c2ea40458222175423684630222175423680450c8217bc1af83f50c0a00d42bd80410802167425385bb002e104c0a18527009f01c410240458222175401a804108da01142f784630c3616740548058808b17dc02080350af60c8c08885d507ea181414a846d05ae0d7c13482cf068e0b6c18884690a1a167413e849300560a141fe40418222175423685e307fe118a01cc0030b7500d60a283f5006a01141278144806b00d41ff86b6806b00d42368144806b00d401c8245024500d602086050b3a178c01a85d507ba09a436685bb002e060417e4041828a171c120846d0cde02ac27982630192119201cc25f01f2048a01ac6210bdd005e1028061009e081402980350072156401485ef00e2005c2b28203026e01542b786b30a1a185c05a8041026a15e202ac039040604dc0148055002e013c2f7846307fe0b5406b8578809f00e401a82050406058401085770102002201cc05f009e04bc01c404f825e015423280b7006a00a42f78205002e0d1c05b846305aa013c2ac814f0b8d00e602a81b900a600a402a85ef002e00e42ce858906c2178a030c08d010200d400440558222175402a85c700bb00d41028203004201b40044055840a015401a81770af5015602e80550042080a02ec0290bde017402fc1610c09017600b8111040a020c02e835f0ae2080c09b83b905ea053a02ec017022215c409a85e280ab02dc1028029013200d42ac4029840600d431e80210011005e02a80170486119200bc055022204bc2ea859d0bc60a0423282b70bde0c0418a85f7006a15ec102807100ba00a402780170201017601582cf0b8e038405182b30c0901662bd85c704fa02cc0ad85f680ab0664029c1110ba9001600285a480a305e42d2404d8242169201ec34d0b4900e60d985a4806b15542d2403385f21692017c6690b4900b628485a4805311e42d24027883a1692012c1510b4900860af85a4803f090410d80210cdd00762a48615003a02f437e401d86be185432682710df9006e01386aa802f060c0284001889605bc1e783030a8e132c01a8553093e122c295851300020c7c00b801f0326088c0db8025003603fc10b87310039007e0b78035028204e423984e5003e046407d83b301460a1a00fc13902de00d40a08473037a007410b80a10dca074c108401d837a1344272811108860ecc14381fd01ea08fa00bc16f0056088402f81f10a42050407f81d3039a03c2006c5530916151c28980a3049a1c240fc81fb0512053427280c3004a11ca001c01d0d99000600083cf088613bc31c810280030034005801f06760174017801700060004198816f0896085c04e860502aa05dc066401f805e000c005800106620f3c22581c30a5600a2006c169003e175400b80030016000419880b702de0f3c225802f00ce003411e84570a8e153c2958499076a070c01e833d045e18342d284190d82078c0d58176803f00bc001800b024e0004198816f079e019c006823904c6072c0ca802301a20274029862a802f16ec00b80030016000419883cf005e019c27782390a8e14ac0e1833d0c1a08b42ea8127065e03da00bc003016e05bc1e7844b00721c14033800d0a8e153c11e852b093200f41da400d879e112c243854f08ad000600f800100ce00bc0b783cf08961c142a3852b0c5603cc2a78499076a000c05b800b0aa6127c241800d086a0a5c1618227005900360ed81528003000c005804d024e0f3c0b780b7003e019c22587050aa6127c2a784990a8e14ac1da802f0c5603cc01e81030726110c02e8193032a072c0ea81db05b2073c2d28481094212bc00680a70002052c01982350bca022c2c1400d88960f3c0b7801f0e0a151c2958553093e06540e78067005e18ac07981db090207542d28193026e040c1c985490c2a01740018055014a04ec23e800d002e192c30285e300fa135c2d6404d879e05bc00180b7003e019c22587050aa6127c2a784990a8e14ac1da802f0c5603cc01e81030726002c2e58055014a01342418194809b112c382854f0932154c24f8483086a1a5c02c804c807b08ec0ec8435032a016414b812b0059007e0b4803d003e000c03085b70ba208bc2d286c101120742030c5f70016) (ReplayFast.packedGroup 5 0x11ac1cc871d02920d7406c84430882130c04f806a803f0d8c0cf400980320034097859d0062152432683db00121924042857b040e0ba4000813704ce163c306401986a60034097859d006215243118019002f067c306400d8c1e0034012857a801b183c01080170c0a044409785d50076003423282650bee090c00f8044802f00843078017025e167401a860d03aa050c014803b08ca0a0412185ef0bc60454294849f0af900a6307822f002d008601480210c1d00a63078017025e167401a860d03aa1624048860502860f5c2088205012a15642f782030262168c2f1817f01ae0d2429e84210541009610f8021846e005a006c199056d000e001860500c20582001c03107b6000c006860d0033000406f857a801b00c41ed80030a92103c002858906ca1bd2001c54f093215243268553093e050c20981bb000608dc1cf835f06b2162413486ed09820034120821b04b613fc3068167039610dc0c8874d058500560a183db082207540c4803f0a7e10cc01884110286154c2a4849f0c9a09fc0db81bb0d4607fc0ba4013881e0d94235400d865e010407540038c46104c23540018002003400185bb0216162400980910c09004e000800d0216162408785d50026167409785bb04660012009c0350c1e0034000810f021616240498549000616ec009841302fe1b142f74013800a1752006c0010222004c2c485d5020a0032009c11101aa1752006c237006d002e24f812f0b3a065428a864f0b8d000600580030b7600342f780350c1e000400985490c461934097859d003218141ed840b0e3a0aec133835306c612a4174400d806a183c00185bb0002003400985490c460d7c15d805e801710b401a860f000616ec0008325001a004c2a8851d0a92188c30a8553093e122c097859d0016005403d835f070a0b4c2618021055a11aa010c35f064a0f6c024813d009500660068157000616ec01a860f0002004c2a9848b025e167400c804d001200bc153807107ee1ac42f14019810a082200ac0030b76003401485ee802704bc018859c8017003401a860f00020c9400185bb025e167400585c701260d5c2a485510c2a14741c0837306a217dc00985ef0222092c30985d500e2162408f820100a2038c012802104b202ba009c12f0b3a183c0498551064a013c35882fb0652178a005c0350c1e000419280030b7604bc2ce809306ae151c2a985490aa2132c295849f0c2a188c24d851d03be046c009838106e20dcc1a885f7001618141ed801900561a9c15f80c500d2027400a829b05060bfa00ac397002a145407640198bee003401a860f00020c9400185bb025e16742f1801901ca))) (q (ReplayFast.packedGroup 4 0x34097859d0062001c2f1860507b600242f782690636000c35f800b000a103c30680010af6007402d4005800e178c00685ef0c0a09a4097859d00621524326861507b601d41cf8589026e03f4002400b882601fa004c6c7001a004c30682d7025e167401885490c9a154c24580070bc618142bd84f9002201742e38009051602b409b820b00e2025435380db0b1100263028013025e167400680070bc600ac01885490c9a0f6c306840f0d46154c245826704d60024038809509c21a9c2c480a1013e042402b81cf00150046006860d025e1674008801480130034097859d05d20d4c04d8042800f1814088800900b204442ea800d025e167400386c5000617ba003c1110c0a00242e380070bde0044009c0010d8e15ea008c00d025e1674008860c800f04bc2ce800d00120f6c20980310a92193432c844302860e7c35181bb0c46154c24f848b0a8e132c2e386bf0baa09b406580130af6000400d831f02da005c29a86e5000d004e376812f0b3a022419f80d3019a008c33e8197065e01e2004c5d50012037c002c5ef001a04bc2ce80310a92188c2bd80010c1a00140098588801301742e38019003e002404b827b05d1007e006812f0b3a00c42a486230c9a0f6c096802d007a00bc2c4857b00e20004306840f003e095c17182670516) (q (ReplayFast.packedGroup 1 0xc42a48001000615ec00380090bde0c7c1b28077001d00260008005000e08dc013869e800f001400082370dc100162c480910001000e26b800180a6) (ReplayFast.packedGroup 0 0x720014006812f0b3a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1795834 : (runProg 5 (evenMask 217) (s1795834,get4 s1795834 0) p1795834).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h58 h63 h64 h92 h93 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u125 (R u121 (R u93 Z3138 93) 121) 125)
  have u127 := (R u125 (R u121 (R u93 Z3144 93) 121) 125)
  have u117 := (R u125 (R u121 (R u93 Z3149 93) 121) 125)
  have u109 := (R u125 (R u121 (R u93 Z3150 93) 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3937 u63 63) u127 127)
  have u67 := (R (R Z3938 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u39 := (R (R Z4130 u63 63) u127 127)
  have u103 := (R (R Z4131 u63 63) u127 127)
  have u62 := (R (R (R Z4167 u63 63) u126 126) u127 127)
  have u102 := (R (R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u109 109) u117 117)
  have u38 := (R u102 Z1905 102)
  have good : Claims4 f s1795834 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z1335 u89 89) u92 92) u94 94),Z2691,Z4153⟩,⟨Z469,Z1758,Z3327,Z469⟩,⟨(R u71 Z748 71),Z2223,Z3691,(R u71 Z748 71)⟩,⟨Z958,(R Z2458 u64 64),Z3965,Z958⟩⟩,⟨⟨Z87,(R (R Z1393 u89 89) u123 123),Z2806,Z87⟩,⟨Z499,Z1852,Z3427,Z499⟩,⟨Z800,Z2240,Z3776,Z800⟩,⟨(R u30 Z1091 30),Z2583,Z4011,(R u30 Z1091 30)⟩⟩,⟨⟨Z287,(R u93 Z1580 93),(R u57 Z2926 57),Z287⟩,⟨(R Z569 u28 28),Z2031,Z3564,(R Z569 u28 28)⟩,⟨Z876,Z2264,Z3829,Z876⟩,⟨(R u71 Z1163 71),Z2648,Z4043,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z366 71),(R Z1656 u94 94),(R (R Z3099 u122 122) u123 123),(R u71 Z366 71)⟩,⟨Z682,(R Z2143 u58 58),Z3639,Z682⟩,⟨Z908,Z2342,Z3879,Z908⟩,⟨Z1210,Z2665,Z4110,Z1210⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R Z1339 u89 89) u94 94) u122 122),(R u62 Z2755 62),(R (R Z4161 u63 63) u127 127)⟩,⟨Z478,(R (R (R Z1788 u3 3) u33 33) u39 39),Z3337,Z478⟩,⟨Z769,Z2228,Z3708,Z769⟩,⟨(R Z968 u67 67),Z2487,(R (R Z3979 u63 63) u127 127),(R Z968 u67 67)⟩⟩,⟨⟨Z160,(R u125 (R u93 Z1493 93) 125),(R (R (R Z2853 u103 103) u117 117) u127 127),Z160⟩,⟨Z523,Z1869,Z3439,Z523⟩,⟨Z804,Z2251,Z3783,Z804⟩,⟨(R Z1123 u94 94),(R (R Z2591 u113 113) u122 122),Z4019,(R Z1123 u94 94)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1585,(R u57 Z3002 57),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z579,Z2055,Z3570,Z579⟩,⟨Z880,Z2268,Z3859,Z880⟩,⟨Z1177,Z2652,Z4067,Z1177⟩⟩,⟨⟨(R u1 Z389 1),Z1726,(R (R Z3103 u92 92) u123 123),(R u1 Z389 1)⟩,⟨(R Z699 u94 94),(R (R Z2168 u105 105) u122 122),Z3647,(R Z699 u94 94)⟩,⟨Z919,Z2368,Z3941,Z919⟩,⟨Z1220,Z2675,Z4134,Z1220⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1362 u28 28),Z2766,(R u1 Z39 1)⟩,⟨Z483,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3359,Z483⟩,⟨Z782,Z2232,Z3715,Z782⟩,⟨Z993,(R u57 Z2499 57),Z3990,Z993⟩⟩,⟨⟨Z182,(R u62 (R u30 Z1516 30) 62),(R Z2880 u64 64),Z182⟩,⟨Z538,(R u102 (R u101 Z1934 101) 102),Z3505,Z538⟩,⟨(R u65 Z840 65),Z2256,Z3810,(R u65 Z840 65)⟩,⟨(R Z1128 u94 94),Z2616,Z4027,(R Z1128 u94 94)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u30 Z1608 30),(R u57 Z3015 57),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z597 u92 92),(R u57 Z2070 57),Z3608,(R Z597 u92 92)⟩,⟨Z895,(R u37 Z2287 37),Z3863,Z895⟩,⟨Z1193,Z2657,Z4075,Z1193⟩⟩,⟨⟨Z440,(R (R Z1735 u33 33) u38 38),Z3310,Z440⟩,⟨(R u7 Z713 7),Z2191,Z3658,(R u7 Z713 7)⟩,⟨Z935,Z2382,Z3951,Z935⟩,⟨Z1225,Z2681,Z4140,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1366 u28 28),Z2792,(R u65 Z63 65)⟩,⟨Z488,Z1831,Z3386,Z488⟩,⟨Z795,Z2236,Z3754,Z795⟩,⟨(R Z1022 u92 92),(R Z2562 u58 58),Z3994,(R Z1022 u92 92)⟩⟩,⟨⟨(R Z188 u67 67),Z1553,Z2911,(R Z188 u67 67)⟩,⟨Z547,(R u102 (R u101 Z1939 101) 102),Z3512,Z547⟩,⟨Z865,Z2260,Z3824,Z865⟩,⟨(R u7 Z1146 7),(R (R Z2642 u113 113) u123 123),Z4031,(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 Z341 7),Z1642,(R (R (R Z3075 u28 28) u58 58) u64 64),(R u7 Z341 7)⟩,⟨(R u30 Z662 30),Z2126,Z3620,(R u30 Z662 30)⟩,⟨Z902,(R u62 Z2335 62),Z3874,Z902⟩,⟨Z1200,Z2661,Z4106,Z1200⟩⟩,⟨⟨Z454,Z1752,Z3318,Z454⟩,⟨(R u71 Z736 71),(R Z2218 u105 105),Z3668,(R u71 Z736 71)⟩,⟨Z947,(R (R Z2408 u39 39) u63 63),Z3956,Z947⟩,⟨(R u57 Z1250 57),Z2687,Z4147,(R u57 Z1250 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z2693,Z4154⟩,⟨Z472,Z1765,Z3328,Z472⟩,⟨(R u71 Z749 71),Z2224,Z3694,(R u71 Z749 71)⟩,⟨Z961,(R Z2460 u64 64),Z3972,Z961⟩⟩,⟨⟨Z141,(R u93 Z1487 93),Z2813,Z141⟩,⟨Z503,Z1865,Z3430,Z503⟩,⟨Z801,Z2241,Z3778,Z801⟩,⟨(R u30 Z1094 30),Z2586,Z4013,(R u30 Z1094 30)⟩⟩,⟨⟨Z290,(R u93 Z1581 93),(R u57 Z2927 57),Z290⟩,⟨(R Z570 u28 28),(R (R Z2033 u38 38) u39 39),Z3566,(R Z570 u28 28)⟩,⟨Z877,Z2265,Z3830,Z877⟩,⟨(R u71 Z1167 71),Z2649,Z4044,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z367 71),(R Z1657 u92 92),(R (R (R Z3100 u92 92) u122 122) u123 123),(R u71 Z367 71)⟩,⟨Z685,(R (R Z2164 u105 105) u122 122),Z3641,Z685⟩,⟨Z909,(R u62 Z2345 62),Z3881,Z909⟩,⟨Z1212,Z2666,(R (R Z4113 u63 63) u127 127),Z1212⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u62 Z2758 62),Z4162⟩,⟨Z479,(R (R (R Z1791 u3 3) u33 33) u39 39),Z3339,Z479⟩,⟨Z771,Z2229,Z3710,Z771⟩,⟨Z970,(R u57 Z2490 57),Z3981,Z970⟩⟩,⟨⟨Z161,(R (R u93 (R Z1494 u89 89) 93) u94 94),(R (R (R Z2856 u103 103) u117 117) u127 127),Z161⟩,⟨Z525,Z1870,Z3469,Z525⟩,⟨Z809,Z2252,Z3784,Z809⟩,⟨(R Z1124 u94 94),(R (R Z2592 u113 113) u122 122),Z4022,(R Z1124 u94 94)⟩⟩,⟨⟨(R u71 Z320 71),(R u93 Z1591 93),(R u57 Z3003 57),(R u71 Z320 71)⟩,⟨Z587,Z2056,Z3572,Z587⟩,⟨Z889,Z2269,Z3860,Z889⟩,⟨Z1182,Z2654,Z4071,Z1182⟩⟩,⟨⟨Z410,Z1728,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z410⟩,⟨(R Z701 u94 94),Z2170,Z3651,(R Z701 u94 94)⟩,⟨Z921,(R u102 Z2370 102),Z3942,Z921⟩,⟨Z1222,Z2676,Z4135,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1363 u28 28),(R u62 Z2771 62),(R u1 Z43 1)⟩,⟨Z484,(R (R (R Z1817 u67 67) u97 97) u103 103),Z3382,Z484⟩,⟨Z787,Z2233,Z3716,Z787⟩,⟨(R Z994 u28 28),(R u57 Z2503 57),Z3991,(R Z994 u28 28)⟩⟩,⟨⟨Z184,(R u62 (R u30 Z1518 30) 62),(R Z2881 u64 64),Z184⟩,⟨(R Z540 u67 67),(R u102 (R u101 Z1936 101) 102),Z3506,(R Z540 u67 67)⟩,⟨(R u65 Z849 65),Z2257,Z3816,(R u65 Z849 65)⟩,⟨Z1129,Z2618,Z4028,Z1129⟩⟩,⟨⟨Z334,(R u30 Z1609 30),Z3052,Z334⟩,⟨(R Z598 u92 92),(R u57 Z2074 57),Z3610,(R Z598 u92 92)⟩,⟨Z897,Z2329,Z3864,Z897⟩,⟨Z1194,Z2658,Z4076,Z1194⟩⟩,⟨⟨Z444,(R (R Z1737 u33 33) u38 38),(R (R Z3311 u126 126) u127 127),Z444⟩,⟨(R u7 Z722 7),Z2193,Z3661,(R u7 Z722 7)⟩,⟨(R Z940 u3 3),Z2383,Z3952,(R Z940 u3 3)⟩,⟨Z1228,Z2682,Z4141,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z1389 u89 89) u92 92) u123 123),(R u102 Z2795 102),(R u65 Z65 65)⟩,⟨Z490,Z1842,Z3388,Z490⟩,⟨Z796,Z2237,Z3756,Z796⟩,⟨(R u93 Z1051 93),(R Z2563 u58 58),Z3995,(R u93 Z1051 93)⟩⟩,⟨⟨(R Z189 u67 67),Z1558,(R u57 Z2920 57),(R Z189 u67 67)⟩,⟨Z548,(R u102 (R u101 Z1940 101) 102),Z3515,Z548⟩,⟨Z866,Z2261,Z3825,Z866⟩,⟨(R u7 Z1148 7),(R (R Z2644 u113 113) u123 123),(R (R Z4033 u63 63) u127 127),(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z1653 u92 92) u94 94),(R (R Z3076 u28 28) u58 58),(R u7 Z342 7)⟩,⟨(R u30 Z668 30),(R Z2138 u58 58),Z3632,(R u30 Z668 30)⟩,⟨Z903,Z2336,Z3875,Z903⟩,⟨Z1201,Z2662,Z4107,Z1201⟩⟩,⟨⟨Z455,Z1753,Z3319,Z455⟩,⟨(R u71 Z739 71),(R (R Z2219 u105 105) u123 123),Z3670,(R u71 Z739 71)⟩,⟨Z948,Z2415,(R (R Z3959 u63 63) u127 127),Z948⟩,⟨(R u57 Z1251 57),Z2688,Z4149,(R u57 Z1251 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z2698,(R (R Z4157 u63 63) u127 127)⟩,⟨Z476,Z1773,Z3333,Z476⟩,⟨Z758,Z2226,Z3696,Z758⟩,⟨(R Z964 u67 67),(R Z2461 u64 64),Z3974,(R Z964 u67 67)⟩⟩,⟨⟨Z155,(R u125 (R u93 Z1488 93) 125),(R (R Z2830 u39 39) u63 63),Z155⟩,⟨Z509,Z1866,Z3433,Z509⟩,⟨Z802,Z2242,Z3780,Z802⟩,⟨Z1103,(R (R Z2588 u113 113) u122 122),(R (R Z4016 u63 63) u127 127),Z1103⟩⟩,⟨⟨(R u102 Z293 102),(R u93 Z1582 93),(R u57 Z2928 57),(R u102 Z293 102)⟩,⟨(R Z571 u28 28),(R (R Z2034 u38 38) u39 39),Z3568,(R Z571 u28 28)⟩,⟨Z878,Z2266,Z3854,Z878⟩,⟨(R u71 Z1172 71),Z2650,Z4046,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1658 u92 92) u94 94),(R (R (R Z3101 u92 92) u122 122) u123 123),(R u71 Z368 71)⟩,⟨Z691,(R (R Z2166 u105 105) u122 122),Z3644,Z691⟩,⟨Z910,(R u62 Z2348 62),Z3939,Z910⟩,⟨Z1217,Z2667,Z4132,Z1217⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1341,Z2760,(R (R Z4164 u63 63) u127 127)⟩,⟨Z480,Z1799,Z3351,Z480⟩,⟨Z776,Z2230,Z3712,Z776⟩,⟨Z973,(R u57 Z2493 57),Z3982,Z973⟩⟩,⟨⟨(R Z163 u3 3),(R u62 (R u30 Z1513 30) 62),Z2859,(R Z163 u3 3)⟩,⟨Z529,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),Z3488,Z529⟩,⟨Z811,Z2254,Z3789,Z811⟩,⟨(R Z1126 u94 94),(R Z2593 u122 122),Z4025,(R Z1126 u94 94)⟩⟩,⟨⟨(R u71 Z321 71),(R Z1604 u127 127),(R u57 Z3013 57),(R u71 Z321 71)⟩,⟨(R Z595 u92 92),Z2057,Z3577,(R Z595 u92 92)⟩,⟨Z891,Z2271,Z3861,Z891⟩,⟨Z1183,Z2655,Z4073,Z1183⟩⟩,⟨⟨(R u65 Z415 65),Z1732,Z3308,(R u65 Z415 65)⟩,⟨(R Z702 u94 94),Z2179,Z3653,(R Z702 u94 94)⟩,⟨Z922,(R u102 Z2373 102),Z3945,Z922⟩,⟨Z1223,Z2678,Z4136,Z1223⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1364 u28 28),(R Z2776 u38 38),(R u1 Z44 1)⟩,⟨Z485,Z1818,Z3384,Z485⟩,⟨Z790,Z2234,Z3721,Z790⟩,⟨(R Z995 u28 28),Z2541,Z3992,(R Z995 u28 28)⟩⟩,⟨⟨Z185,(R u62 (R u30 Z1519 30) 62),(R Z2884 u64 64),Z185⟩,⟨(R Z541 u67 67),(R u102 (R u101 Z1937 101) 102),Z3508,(R Z541 u67 67)⟩,⟨(R (R Z859 u89 89) u113 113),Z2258,Z3818,(R (R Z859 u89 89) u113 113)⟩,⟨(R u7 Z1137 7),Z2619,Z4029,(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 Z339 7),Z1614,(R (R Z3073 u58 58) u64 64),(R u7 Z339 7)⟩,⟨(R u93 Z628 93),(R u57 Z2076 57),Z3613,(R u93 Z628 93)⟩,⟨Z899,Z2330,Z3866,Z899⟩,⟨Z1195,Z2659,(R (R Z4078 u63 63) u127 127),Z1195⟩⟩,⟨⟨Z447,(R u102 Z1749 102),(R (R Z3314 u126 126) u127 127),Z447⟩,⟨(R u7 Z725 7),Z2194,Z3663,(R u7 Z725 7)⟩,⟨(R Z943 u3 3),Z2386,Z3953,(R Z943 u3 3)⟩,⟨Z1233,Z2684,Z4143,Z1233⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z1390 u89 89) u92 92) u123 123),(R u102 Z2798 102),(R u65 Z69 65)⟩,⟨Z493,Z1843,Z3390,Z493⟩,⟨Z797,Z2238,Z3762,Z797⟩,⟨(R u93 Z1054 93),(R Z2565 u58 58),(R (R Z3998 u63 63) u127 127),(R u93 Z1054 93)⟩⟩,⟨⟨(R Z190 u67 67),Z1559,(R u57 Z2921 57),(R Z190 u67 67)⟩,⟨Z551,Z2028,Z3550,Z551⟩,⟨Z868,Z2262,Z3827,Z868⟩,⟨(R u7 Z1149 7),(R (R Z2646 u113 113) u123 123),Z4035,(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z1654 u92 92) u94 94),(R (R (R Z3078 u28 28) u58 58) u64 64),(R u7 Z344 7)⟩,⟨Z679,(R Z2140 u58 58),Z3633,Z679⟩,⟨Z904,(R u62 Z2339 62),Z3876,Z904⟩,⟨Z1206,Z2663,Z4108,Z1206⟩⟩,⟨⟨Z456,(R u102 Z1755 102),Z3321,Z456⟩,⟨(R u71 Z742 71),(R (R Z2220 u105 105) u123 123),Z3689,(R u71 Z742 71)⟩,⟨Z952,(R (R (R Z2432 u103 103) u109 109) u127 127),Z3960,Z952⟩,⟨Z1288,Z2689,Z4150,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z1338 u89 89) u92 92) u122 122),Z2753,Z4158⟩,⟨Z477,(R (R (R Z1787 u3 3) u33 33) u39 39),Z3335,Z477⟩,⟨Z765,Z2227,Z3707,Z765⟩,⟨(R Z966 u67 67),Z2471,Z3976,(R Z966 u67 67)⟩⟩,⟨⟨Z158,(R u125 (R u93 Z1489 93) 125),(R (R Z2832 u39 39) u63 63),Z158⟩,⟨(R Z515 u3 3),Z1868,Z3437,(R Z515 u3 3)⟩,⟨Z803,Z2243,Z3782,Z803⟩,⟨Z1105,(R (R Z2589 u113 113) u122 122),Z4017,Z1105⟩⟩,⟨⟨(R u7 Z305 7),Z1584,(R u57 Z3001 57),(R u7 Z305 7)⟩,⟨(R Z572 u28 28),Z2054,Z3569,(R Z572 u28 28)⟩,⟨Z879,Z2267,Z3858,Z879⟩,⟨(R u71 Z1174 71),Z2651,(R (R Z4049 u63 63) u127 127),(R u71 Z1174 71)⟩⟩,⟨⟨Z386,Z1712,(R (R (R Z3102 u92 92) u122 122) u123 123),Z386⟩,⟨Z696,(R (R Z2167 u105 105) u122 122),Z3645,Z696⟩,⟨Z917,(R u102 Z2366 102),Z3940,Z917⟩,⟨Z1219,Z2674,Z4133,Z1219⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1358,(R u62 Z2764 62),(R (R Z4166 u63 63) u127 127)⟩,⟨Z482,(R (R (R Z1813 u67 67) u97 97) u103 103),Z3353,Z482⟩,⟨Z777,Z2231,Z3713,Z777⟩,⟨(R Z992 u28 28),(R u57 Z2497 57),Z3984,(R Z992 u28 28)⟩⟩,⟨⟨(R Z164 u3 3),(R u62 (R u30 Z1515 30) 62),Z2875,(R Z164 u3 3)⟩,⟨Z535,(R u102 (R u101 Z1933 101) 102),Z3491,Z535⟩,⟨(R u1 Z814 1),Z2255,Z3792,(R u1 Z814 1)⟩,⟨(R Z1127 u94 94),Z2594,Z4026,(R Z1127 u94 94)⟩⟩,⟨⟨(R u71 Z330 71),Z1606,(R u57 Z3014 57),(R u71 Z330 71)⟩,⟨(R Z596 u92 92),(R u57 Z2067 57),Z3579,(R Z596 u92 92)⟩,⟨Z892,(R u37 Z2278 37),Z3862,Z892⟩,⟨Z1189,Z2656,Z4074,Z1189⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z1734 u33 33) u38 38),Z3309,(R u65 Z424 65)⟩,⟨(R Z704 u94 94),Z2188,Z3656,(R Z704 u94 94)⟩,⟨Z926,(R (R Z2378 u109 109) u126 126),Z3948,Z926⟩,⟨Z1224,Z2679,(R (R Z4139 u63 63) u127 127),Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1365 u28 28),(R u102 Z2791 102),(R u1 Z45 1)⟩,⟨Z486,Z1825,Z3385,Z486⟩,⟨Z794,Z2235,Z3724,Z794⟩,⟨(R Z996 u28 28),Z2560,Z3993,(R Z996 u28 28)⟩⟩,⟨⟨Z186,(R u62 (R u30 Z1520 30) 62),(R Z2885 u64 64),Z186⟩,⟨Z546,(R u102 (R u101 Z1938 101) 102),Z3509,Z546⟩,⟨Z864,Z2259,Z3823,Z864⟩,⟨(R u7 Z1139 7),(R (R Z2641 u113 113) u123 123),Z4030,(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1631 u28 28) u64 64),(R (R (R Z3074 u28 28) u58 58) u64 64),(R u7 Z340 7)⟩,⟨(R u93 Z631 93),Z2117,Z3616,(R u93 Z631 93)⟩,⟨Z901,(R u62 Z2332 62),Z3868,Z901⟩,⟨Z1199,Z2660,Z4105,Z1199⟩⟩,⟨⟨Z453,(R u102 Z1750 102),Z3317,Z453⟩,⟨(R u71 Z733 71),(R (R Z2217 u105 105) u123 123),Z3665,(R u71 Z733 71)⟩,⟨Z945,Z2389,Z3954,Z945⟩,⟨(R u57 Z1239 57),Z2685,(R (R Z4146 u63 63) u127 127),(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R Z2801 u117 117) u126 126),(R u65 Z71 65)⟩,⟨Z496,Z1844,Z3403,Z496⟩,⟨Z798,Z2239,Z3763,Z798⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z2567 u58 58),Z4000,(R (R Z1072 u69 69) u117 117)⟩⟩,⟨⟨(R Z191 u67 67),(R (R Z1577 u29 29) u63 63),(R u57 Z2922 57),(R Z191 u67 67)⟩,⟨Z555,Z2029,Z3563,Z555⟩,⟨Z875,Z2263,Z3828,Z875⟩,⟨(R u71 Z1161 71),Z2647,Z4042,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1655 u92 92) u94 94),Z3095,(R u71 Z365 71)⟩,⟨Z680,(R Z2141 u58 58),Z3635,Z680⟩,⟨Z907,(R u62 Z2341 62),Z3877,Z907⟩,⟨Z1209,Z2664,Z4109,Z1209⟩⟩,⟨⟨Z467,(R u102 Z1756 102),Z3322,Z467⟩,⟨(R u71 Z745 71),(R (R Z2222 u105 105) u123 123),Z3690,(R u71 Z745 71)⟩,⟨Z956,Z2435,Z3961,Z956⟩,⟨(R (R Z1312 u28 28) u58 58),Z2690,(R (R Z4152 u63 63) u127 127),(R (R Z1312 u28 28) u58 58)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1795834 ok1795834)
