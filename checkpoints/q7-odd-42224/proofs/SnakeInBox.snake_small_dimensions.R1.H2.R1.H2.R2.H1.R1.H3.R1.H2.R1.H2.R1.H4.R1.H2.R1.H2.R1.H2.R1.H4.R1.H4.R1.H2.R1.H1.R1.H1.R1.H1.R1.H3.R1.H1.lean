import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2478545 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 3440927) (lf 141839281831940) (lf 141839281831940)) (lf 55528088969221) (lf 35738356244527) (lf 1053968771944571042)) (node (node (lf 14026940553) (lf 3490133) (lf 14026940553) (lf 14026940553)) (lf 32438613270563) (lf 116561924366468) (lf 68726792478821)) (node (node (lf 84628054252200188107210772) (lf 131951596797976) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 62126769446957) (lf 119311307530437) (lf 974931)) (node (node (lf 12819095707) (lf 1753174) (lf 12819095707) (lf 12819095707)) (lf 3825655833) (lf 105181121531399715726917660) (lf 140204578824415))) (node (node (node (lf 10000375941) (lf 3359023) (lf 10000375941) (lf 10000375941)) (lf 56628003282983) (lf 106115691405487) (lf 1062975421309026468)) (node (node (lf 15944596496403) (lf 3514795) (lf 15944596496403) (lf 15944596496403)) (lf 90673421238059478307651596) (lf 7315529805) (lf 130307900350637)) (node (node (lf 7969822190145161576596) (lf 139648446742556) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 132503030833297) (lf 119311441649815) (lf 8523800679)) (node (node (lf 35736342700049) (lf 126458199326806) (lf 35736342700049) (lf 35736342700049)) (lf 12953526425) (lf 139103053652125) (lf 8389402689))) (node (node (node (lf 92369178402948) (lf 3440955) (lf 92369178402948) (lf 92369178402948)) (lf 1035923583082487970) (lf 9371810785588483047582) (lf 1044962122311188646)) (node (node (lf 117108525670547) (lf 3162479) (lf 117108525670547) (lf 117108525670547)) (lf 1433647) (lf 15906480269) (lf 62129856929895)) (node (node (lf 102815008776339) (lf 1409068) (lf 102815008776339) (lf 102815008776339)) (lf 12550856883) (lf 15101272277) (lf 8389615723)) (node (node (lf 106113677861009) (lf 138554572243056) (lf 106113677861009) (lf 106113677861009)) (lf 1548349) (lf 140202699579551) (lf 3514795))) (node (node (node (lf 385041) (lf 3227975) (lf 385041) (lf 385041)) (lf 128104447402149) (lf 869299194305118368) (lf 1080992019110461608)) (node (node (lf 47832446984211) (lf 3506557) (lf 47832446984211) (lf 47832446984211)) (lf 12819226795) (lf 14430150867) (lf 1974385)) (node (node (lf 8117414157133615939732) (lf 126456051843126) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 93696104730989123407855654) (lf 14967070875) (lf 8389615725)) (node (lf 11476983971) (lf 68723570745373) (lf 1013431976714698912) (lf 3490067)))) (node (node (node (node (lf 10872832132) (lf 3227943) (lf 10872832132) (lf 10872832132)) (lf 95119098552483) (lf 35738356211743) (lf 13134568226422340206628)) (node (node (lf 7674638256168252833928) (lf 3490135) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 10994736881380318601250) (lf 21878194247) (lf 62129722662989)) (node (node (lf 88520954929301) (lf 94568469331996) (lf 88520954929301) (lf 88520954929301)) (lf 62126769446929) (lf 990910679573217428) (lf 1007667)) (node (node (lf 14966841503) (lf 1966192) (lf 14966841503) (lf 14966841503)) (lf 4362543145) (lf 139103053766869) (lf 140204511707358))) (node (node (node (lf 13221666949) (lf 3391797) (lf 13221666949) (lf 13221666949)) (lf 10847144907794660253730) (lf 106115691372703) (lf 56631493189671)) (node (node (lf 5704425491) (lf 3424613) (lf 5704425491) (lf 5704425491)) (lf 130304007577771) (lf 7315628109) (lf 132507057823917)) (node (node (lf 32437673631771) (lf 1376296) (lf 32437673631771) (lf 32437673631771)) (lf 132504104607889) (lf 999917878962077846) (lf 7986798647)) (node (node (lf 87046201075363972919820304) (lf 125359358771296) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 94902964506261946789871642) (lf 69825498701911) (lf 3187075))) (node (node (node (lf 42333143932933) (lf 3350935) (lf 42333143932933) (lf 42333143932933)) (lf 57727112241189) (lf 4362592305) (lf 62129454243941)) (node (node (lf 702645114753925252) (lf 3359091) (lf 702645114753925252) (lf 702645114753925252)) (lf 7449485359) (lf 132506252353741) (lf 132507192090855)) (node (node (lf 1286173) (lf 125355869110316) (lf 1286173) (lf 1286173)) (lf 12550824083) (lf 1008925627905638552) (lf 8255266875)) (node (lf 7084274890716363292816) (lf 4094124061) (lf 1843297) (lf 3227913))) (node (node (node (lf 1433745) (lf 3195211) (lf 1433745) (lf 1433745)) (lf 128105521160359) (lf 1613893) (lf 109412288176133265261609002)) (node (node (lf 100615582834835) (lf 85772107743256) (lf 100615582834835) (lf 100615582834835)) (lf 16040583343) (lf 14430134419) (lf 132507192107217)) (node (node (lf 2214846491) (lf 105565599039546) (lf 2214846491) (lf 2214846491)) (lf 105015777091751) (lf 53332555817045) (lf 139105067180221)) (node (lf 8338730055520019054755) (lf 103916399599773) (lf 6913040483) (lf 3277079)))) (node (node (node (node (lf 2483101701) (lf 3457321) (lf 2483101701) (lf 2483101701)) (lf 125905692565637) (lf 34638576148527) (lf 130307766132963)) (node (node (lf 10403094675) (lf 3342685) (lf 10403094675) (lf 10403094675)) (lf 1053937981860438178) (lf 876635) (lf 68726792429645)) (node (node (lf 119307817394327) (lf 1277980) (lf 119307817394327) (lf 119307817394327)) (lf 132503030849709) (lf 1761367) (lf 13651140118577370775602)) (node (node (lf 35736342749213) (lf 123159530176596) (lf 35736342749213) (lf 35736342749213)) (lf 106115288719529) (lf 139103322218709) (lf 8523849841))) (node (node (node (lf 22541666164741) (lf 3522869) (lf 22541666164741) (lf 22541666164741)) (lf 127004935774371) (lf 105015911309487) (lf 108203214755541699262988326)) (node (node (lf 1677893637) (lf 3359079) (lf 1677893637) (lf 1677893637)) (lf 130304007577765) (lf 14832771277) (lf 139104127590605)) (node (node (lf 50029859659795) (lf 125355600674856) (lf 50029859659795) (lf 50029859659795)) (lf 450611) (lf 48934106603545) (lf 1900760)) (node (node (lf 123705863954585) (lf 139653010145376) (lf 123705863954585) (lf 123705863954585)) (lf 105015911211163) (lf 12913153249393756520478) (lf 3285391))) (node (node (node (lf 9887797121271134814221) (lf 3522881) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 57727649128485) (lf 106115691421881) (lf 1621357445551800420)) (node (node (lf 1237015) (lf 3449251) (lf 1237015) (lf 1237015)) (lf 7449468967) (lf 131956429430988) (lf 140203773485287)) (node (node (lf 85835946946058649289785356) (lf 139649520484396) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1387141674337452052) (lf 6376087579) (lf 16980599003)) (node (lf 2885984291) (lf 4362575917) (lf 123710025212065) (lf 3326221))) (node (node (node (lf 1140957193) (lf 3342667) (lf 1140957193) (lf 1140957193)) (lf 128105521225897) (lf 55531042021381) (lf 16040943843)) (node (node (lf 118209782210711) (lf 102264782405656) (lf 118209782210711) (lf 118209782210711)) (lf 35737416622125) (lf 51132995625029) (lf 132506789224625)) (node (node (lf 4228112407) (lf 117660629778496) (lf 4228112407) (lf 4228112407)) (lf 855785096552530086) (lf 68725718605853) (lf 139104999932092)) (node (lf 55528088969251) (lf 139101174472877) (lf 6913024035) (lf 3522841)))) (node (node (node (node (lf 4630814725) (lf 3309867) (lf 4630814725) (lf 4630814725)) (lf 1368103) (lf 69823216672815) (lf 130307497435301)) (node (node (lf 12013756563) (lf 3318163) (lf 12013756563) (lf 12013756563)) (lf 26941055131685) (lf 1925339) (lf 110016824881924623630434348)) (node (node (lf 101715094446217) (lf 125354795368476) (lf 101715094446217) (lf 101715094446217)) (lf 97318390276241) (lf 103367511432038939215052822) (lf 1859795)) (node (node (lf 35736342732825) (lf 138552693194836) (lf 35736342732825) (lf 35736342732825)) (lf 12416639145) (lf 139103322218653) (lf 8523751489))) (node (node (node (lf 92918464454789) (lf 3506487) (lf 92918464454789) (lf 92918464454789)) (lf 127005338427555) (lf 140200551866527) (lf 131407277777063)) (node (node (lf 5704491029) (lf 3178857) (lf 5704491029) (lf 5704491029)) (lf 8707655931444491223180) (lf 15906480325) (lf 9298240007368016167084)) (node (node (lf 102815008792731) (lf 139649252048936) (lf 102815008792731) (lf 102815008792731)) (lf 3959873587) (lf 14564384981) (lf 15571026104)) (node (node (lf 123705863938201) (lf 139653278580836) (lf 123705863938201) (lf 123705863938201)) (lf 9224227824150620029082) (lf 140202833862871) (lf 3416479))) (node (node (node (lf 112711552835717) (lf 3227973) (lf 112711552835717) (lf 112711552835717)) (lf 89464347826477860678582308) (lf 106115557171377) (lf 15638257833)) (node (node (lf 30238650343447) (lf 3391869) (lf 30238650343447) (lf 30238650343447)) (lf 11879702695) (lf 5839167571) (lf 1080995317913796782)) (node (node (lf 121506840682651) (lf 116560447045686) (lf 121506840682651) (lf 121506840682651)) (lf 1499191) (lf 14832853203) (lf 17114816699)) (node (lf 11208532131) (lf 68723839311901) (lf 123709622460577) (lf 3260687))) (node (node (node (lf 10805715085) (lf 3260753) (lf 10805715085) (lf 10805715085)) (lf 8560118009301034123400) (lf 117111747289221) (lf 9224444023324234498218)) (node (node (lf 963870386419851410) (lf 117657945423896) (lf 963870386419851410) (lf 963870386419851410)) (lf 35737416605737) (lf 12544182333624451366932) (lf 1085498367650955440)) (node (node (lf 10805829783) (lf 131954281152576) (lf 10805829783) (lf 10805829783)) (lf 855784546461073558) (lf 68725718556749) (lf 8523800639)) (node (lf 24741763391493) (lf 1135012671898730652) (lf 15369789603) (lf 3326235))))) (node (node (node (node (node (lf 1204357) (lf 3178785) (lf 1204357) (lf 1204357)) (lf 3020201989) (lf 35738356244511) (lf 1876069)) (node (node (lf 11879587985) (lf 3539285) (lf 11879587985) (lf 11879587985)) (lf 58827831877675) (lf 125358017388676) (lf 59930565189677)) (node (node (lf 84628054252196339615170568) (lf 138548666662936) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 35737416572945) (lf 121510330785989) (lf 974899)) (node (node (lf 14966579355) (lf 1835104) (lf 14966579355) (lf 14966579355)) (lf 35737953558569) (lf 123709890978005) (lf 140204578824383))) (node (node (node (lf 11074117765) (lf 3211569) (lf 11074117765) (lf 11074117765)) (lf 56628540153895) (lf 106115691405471) (lf 1062977070777794724)) (node (node (lf 1677893651) (lf 3195235) (lf 1677893651) (lf 1677893651)) (lf 90673421238059478307602444) (lf 6241755205) (lf 139104127639725)) (node (node (lf 7969822190145161576584) (lf 94569274638376) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106114751733905) (lf 999917878962176198) (lf 8523800663)) (node (node (lf 53328528744465) (lf 131955757547606) (lf 53328528744465) (lf 53328528744465)) (lf 12416524441) (lf 8265136760400524181660) (lf 7584096321))) (node (node (node (lf 1155085) (lf 3211583) (lf 1155085) (lf 1155085)) (lf 1035927981531652258) (lf 9371806279240076607646) (lf 1071984270166769830)) (node (node (lf 117108525703317) (lf 3285391) (lf 117108525703317) (lf 117108525703317)) (lf 3288719403) (lf 8707854109071898083468) (lf 69826572574823)) (node (node (lf 120409073868947) (lf 116559775957036) (lf 120409073868947) (lf 120409073868947)) (lf 12282388643) (lf 123709622493337) (lf 8389615707)) (node (node (lf 123705863905425) (lf 139654083887216) (lf 123705863905425) (lf 123705863905425)) (lf 4362575931) (lf 1008928926708973726) (lf 3547567))) (node (node (node (lf 385055) (lf 3260743) (lf 385055) (lf 385055)) (lf 101716705222823) (lf 869299194305052832) (lf 1925227)) (node (node (lf 47832447049751) (lf 3359103) (lf 47832447049751) (lf 47832447049751)) (lf 16040452267) (lf 14698586323) (lf 7584194609)) (node (node (lf 8117414157133615939724) (lf 131953610063926) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 93696104730989123407855638) (lf 14698569883) (lf 8389615709)) (node (lf 12013854883) (lf 106115557187757) (lf 1013431976446263456) (lf 3522835)))) (node (node (node (node (lf 1089541) (lf 3309863) (lf 1089541) (lf 1089541)) (lf 125905692565667) (lf 69823350956087) (lf 13134550210374361710628)) (node (node (lf 1812127763) (lf 3539287) (lf 1812127763) (lf 1812127763)) (lf 102816082665643) (lf 21878325319) (lf 62129722662957)) (node (node (lf 119307280507029) (lf 100066027552796) (lf 119307280507029) (lf 119307280507029)) (lf 91882494582086001678942224) (lf 972894631594852500) (lf 811091)) (node (node (lf 8191210140627843104918) (lf 2064508) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4362543129) (lf 121510733455517) (lf 140204511707326))) (node (node (node (lf 13221798021) (lf 3424565) (lf 13221798021) (lf 13221798021)) (lf 10847144912193109418018) (lf 140200686117047) (lf 65428391780391)) (node (node (lf 15944596496389) (lf 3457381) (lf 15944596496389) (lf 15944596496389)) (lf 103915460059301) (lf 7315496973) (lf 139104396091597)) (node (node (lf 32437539397651) (lf 116559507521576) (lf 32437539397651) (lf 32437539397651)) (lf 8855234388183685070992) (lf 999917328870719638) (lf 7986667575)) (node (node (lf 106113677910173) (lf 126458870415456) (lf 106113677910173) (lf 106113677910173)) (lf 94905178124558541550665770) (lf 53332690001951) (lf 3195139))) (node (node (node (lf 42334217805837) (lf 3375425) (lf 42334217805837) (lf 42334217805837)) (lf 57728185999399) (lf 4362592289) (lf 57731273498665)) (node (node (lf 954848893111279762) (lf 3539315) (lf 954848893111279762) (lf 954848893111279762)) (lf 3154468903) (lf 123709085556881) (lf 140203907735787)) (node (node (lf 18143888236565) (lf 126455380754476) (lf 18143888236565) (lf 18143888236565)) (lf 837769598262853778) (lf 1794139) (lf 8255135803)) (node (lf 8264866511433774596240) (lf 8389107771) (lf 53332690051105) (lf 3178765))) (node (node (node (lf 1433759) (lf 3244363) (lf 1433759) (lf 1433759)) (lf 101716705222821) (lf 55531042086981) (lf 16040960235)) (node (node (lf 100615985504407) (lf 92369177608216) (lf 100615985504407) (lf 100615985504407)) (lf 8781505959783715651750) (lf 14698569875) (lf 132507192074417)) (node (node (lf 4228128799) (lf 1523770) (lf 4228128799) (lf 4228128799)) (lf 105015777091735) (lf 53332555816989) (lf 139104127525053)) (node (lf 1351717) (lf 139100906021037) (lf 7181475939) (lf 3375385)))) (node (node (node (node (lf 4630585349) (lf 3522857) (lf 4630585349) (lf 4630585349)) (lf 774711505958748292) (lf 34638576148511) (lf 130307497681093)) (node (node (lf 12013707411) (lf 3211615) (lf 12013707411) (lf 12013707411)) (lf 1053944579064430763) (lf 181426532859980) (lf 68726792429613)) (node (node (lf 119307280507017) (lf 116558702215196) (lf 119307280507017) (lf 119307280507017)) (lf 106114751783081) (lf 103367511432038939215151174) (lf 2056419)) (node (node (lf 35736342749209) (lf 125358553464916) (lf 35736342749209) (lf 35736342749209)) (lf 106115288719513) (lf 123709890928797) (lf 8523849825))) (node (node (node (lf 22541666230281) (lf 3359031) (lf 22541666230281) (lf 22541666230281)) (lf 100617059377319) (lf 105015911309471) (lf 131407277777123)) (node (node (lf 46730922074117) (lf 3408231) (lf 46730922074117) (lf 46730922074117)) (lf 130303739076749) (lf 15906513101) (lf 139104127590573)) (node (node (lf 50031738740763) (lf 126455112319016) (lf 50031738740763) (lf 50031738740763)) (lf 483379) (lf 53332287348761) (lf 1900728)) (node (node (lf 123708011454623) (lf 126459138850916) (lf 123708011454623) (lf 123708011454623)) (lf 138001528610971) (lf 12913288357932669026334) (lf 3293443))) (node (node (node (lf 95117487743109) (lf 3547567) (lf 95117487743109) (lf 95117487743109)) (lf 57727112224777) (lf 106115691421873) (lf 132506789404901)) (node (node (lf 17044108140563) (lf 3187075) (lf 17044108140563) (lf 17044108140563)) (lf 7449600047) (lf 123159329734800) (lf 140203773485231)) (node (node (lf 85837127663781805736280084) (lf 102266795671606) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1387139474911428628) (lf 6107586587) (lf 16980598971)) (node (lf 2886000675) (lf 4362575901) (lf 123710025179297) (lf 3162383))) (node (node (node (lf 2214731785) (lf 3539277) (lf 2214731785) (lf 2214731785)) (lf 6789194545579406164104) (lf 1459212463857246212) (lf 16846282987)) (node (node (lf 819742003801809042) (lf 105563317338136) (lf 819742003801809042) (lf 819742003801809042)) (lf 35737416622121) (lf 51133264076869) (lf 1085498367919587536)) (node (node (lf 6375596055) (lf 123158187999296) (lf 6375596055) (lf 6375596055)) (lf 855785096552530070) (lf 53332555767885) (lf 1139548160517701820)) (node (lf 3020202019) (lf 139101174472861) (lf 13060772241828668530722) (lf 3195163)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3440941) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 30239321546787) (lf 69823216672799) (lf 1062977070778040516)) (node (node (lf 14161240211) (lf 3342687) (lf 14161240211) (lf 14161240211)) (lf 59926672416811) (lf 15705260236) (lf 139104396091627)) (node (node (lf 119309428007061) (lf 126454307012636) (lf 119309428007061) (lf 119309428007061)) (lf 132503030833321) (lf 119311441748167) (lf 1859763)) (node (node (lf 53328528777241) (lf 139652204838996) (lf 53328528777241) (lf 53328528777241)) (lf 12416639129) (lf 139103053717709) (lf 8523620417))) (node (node (node (lf 92919001391241) (lf 3522871) (lf 92919001391241) (lf 92919001391241)) (lf 127005875298467) (lf 140200551833775) (lf 131407143526567)) (node (node (lf 5704425477) (lf 3359083) (lf 5704425477) (lf 5704425477)) (lf 8707709976289488486540) (lf 13758931085) (lf 8855504637150434525356)) (node (node (lf 120407194837147) (lf 100067101294636) (lf 120407194837147) (lf 120407194837147)) (lf 3691405331) (lf 15101272279) (lf 15571026104)) (node (node (lf 106113677893777) (lf 131956831289446) (lf 106113677893777) (lf 106113677893777)) (lf 9224227824150619963546) (lf 140202833862815) (lf 3449251))) (node (node (node (lf 112711552966797) (lf 3293509) (lf 112711552966797) (lf 112711552966797)) (lf 89464347826474012186542088) (lf 106115557171361) (lf 16175145189)) (node (node (lf 47830836387863) (lf 3416479) (lf 47830836387863) (lf 47830836387863)) (lf 12819243183) (lf 6107603027) (lf 1144046262788374702)) (node (node (lf 121506572230805) (lf 117659958689846) (lf 121506572230805) (lf 121506572230805)) (lf 34638307581975) (lf 16846135515) (lf 16846250171)) (node (lf 11476967587) (lf 4094009373) (lf 1013431976714764496) (lf 3293455))) (node (node (node (lf 11879456909) (lf 3375445) (lf 11879456909) (lf 11879456909)) (lf 8560118009301034107016) (lf 125907840311429) (lf 1941613)) (node (node (lf 1253401) (lf 123155503644696) (lf 1253401) (lf 1253401)) (lf 26941055115281) (lf 12544200348022960848916) (lf 1085497268139327664)) (node (node (lf 12819112095) (lf 138551351017536) (lf 12819112095) (lf 12819112095)) (lf 1515577) (lf 51132995575837) (lf 8523735103)) (node (lf 55528357437477) (lf 1135011022429847708) (lf 15772475619) (lf 3440925))))) (node (node (node (node (node (lf 1335429) (lf 3359011) (lf 1335429) (lf 1335429)) (lf 6778363941) (lf 69823350956091) (lf 59930162520133)) (node (node (lf 14027071633) (lf 3359063) (lf 14027071633) (lf 14027071633)) (lf 58827831861283) (lf 125358554259588) (lf 68726792478765)) (node (node (lf 84628054252200188107210760) (lf 139648178307096) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 62126769446953) (lf 121510599237829) (lf 1007715)) (node (node (lf 12819095703) (lf 1867876) (lf 12819095703) (lf 12819095703)) (lf 35737953558553) (lf 139103322218715) (lf 140204578693311))) (node (node (node (lf 13221601413) (lf 3244337) (lf 13221601413) (lf 13221601413)) (lf 56628540137507) (lf 140200686117051) (lf 1892455)) (node (node (lf 46730922074131) (lf 3375461) (lf 46730922074131) (lf 46730922074131)) (lf 97318390292645) (lf 7315497029) (lf 139104396091621)) (node (node (lf 7969822190145161560200) (lf 100066832859176) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 132504104607913) (lf 999917878962176150) (lf 8523800631)) (node (node (lf 53330676293657) (lf 138552827412566) (lf 53330676293657) (lf 53330676293657)) (lf 864792845495894168) (lf 9298154428528259072156) (lf 1729451533659799616))) (node (node (node (lf 24740957921293) (lf 3244351) (lf 24740957921293) (lf 24740957921293)) (lf 1384489) (lf 1581121) (lf 1071983720075411622)) (node (node (lf 117108257235077) (lf 3457393) (lf 117108257235077) (lf 117108257235077)) (lf 3288719399) (lf 1513262256791060496) (lf 62129856897071)) (node (node (lf 981871590655615122) (lf 117659287601196) (lf 981871590655615122) (lf 981871590655615122)) (lf 12282388627) (lf 14564368537) (lf 8389615675)) (node (node (lf 123708011454617) (lf 139654889193596) (lf 123708011454617) (lf 123708011454617)) (lf 68723839311931) (lf 1144037465621479582) (lf 3383707))) (node (node (node (lf 148437157003280) (lf 3342663) (lf 148437157003280) (lf 148437157003280)) (lf 97318121824393) (lf 869299194036617376) (lf 7315742763)) (node (node (lf 10256777031044749778962) (lf 3383707) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 12819226791) (lf 14295916691) (lf 111225344864161882050265136)) (node (node (lf 8117414155484147122316) (lf 138550679928886) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 93696104703966975552176150) (lf 9224371956933029675162) (lf 8389501021)) (node (lf 15235080355) (lf 106115557187741) (lf 1013430876934635680) (lf 3211543)))) (node (node (node (node (lf 872488965) (lf 3375401) (lf 872488965) (lf 872488965)) (lf 95119098552453) (lf 69823350956079) (lf 13134568224772871192612)) (node (node (lf 82814444134824463330082835) (lf 3359067) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 102815948431523) (lf 1753287) (lf 68727060930605)) (node (node (lf 88520954929289) (lf 102265050841116) (lf 88520954929289) (lf 88520954929289)) (lf 97318524526761) (lf 990909030104334484) (lf 811059)) (node (node (lf 1318945) (lf 2080894) (lf 1318945) (lf 1318945)) (lf 3825541145) (lf 139103053766813) (lf 140204511576254))) (node (node (node (lf 7231862348606289805445) (lf 3473717) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 96218610196643) (lf 140200686117039) (lf 108203214782563847118798918)) (node (node (lf 1946361877) (lf 3506533) (lf 1946361877) (lf 1946361877)) (lf 130303739125925) (lf 100344827939109294114897932) (lf 139104396091565)) (node (node (lf 50031738724379) (lf 117659019165736) (lf 50031738724379) (lf 50031738724379)) (lf 8855301943827497287824) (lf 1777753) (lf 13798732086115580952630)) (node (node (lf 123705863954589) (lf 131956428636256) (lf 123705863954589) (lf 123705863954589)) (lf 94905178124558541550665754) (lf 69825364451415) (lf 3227907))) (node (node (node (lf 9887797112474236461060) (lf 3408193) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 57727112241161) (lf 4362477601) (lf 62129454243881)) (node (node (lf 954846693886673028) (lf 3252619) (lf 954846693886673028) (lf 954846693886673028)) (lf 4228243499) (lf 132505178579089) (lf 140203907735783)) (node (node (lf 51129237069845) (lf 131952938975276) (lf 51129237069845) (lf 51129237069845)) (lf 11363464596172407341076) (lf 6376104027) (lf 17114833147)) (node (lf 8265006124671624741008) (lf 33539064438813) (lf 106389051217826615441096736) (lf 3195149))) (node (node (node (lf 11678236816) (lf 3260747) (lf 11678236816) (lf 11678236816)) (lf 128105521160357) (lf 46734412128261) (lf 15906726115)) (node (node (lf 118208171548823) (lf 94568200896536) (lf 118208171548823) (lf 118208171548823)) (lf 1450033) (lf 981902380739747986) (lf 132507057856721)) (node (node (lf 2080595991) (lf 1572928) (lf 2080595991) (lf 2080595991)) (lf 105015642841255) (lf 68725718605909) (lf 139105000063196)) (node (lf 24741763391523) (lf 139100906021021) (lf 6778806307) (lf 3408153)))) (node (node (node (node (lf 4630618117) (lf 3195179) (lf 4630618117) (lf 4630618117)) (lf 1026915284316102818) (lf 69823216705591) (lf 130307766132933)) (node (node (lf 10403111059) (lf 3244383) (lf 10403111059) (lf 10403111059)) (lf 1053944579064422562) (lf 1794253) (lf 59930162339885)) (node (node (lf 119309428007063) (lf 117658213859356) (lf 119309428007063) (lf 119309428007063)) (lf 132504104607919) (lf 103367511432038939215151126) (lf 2056403)) (node (node (lf 53328528793625) (lf 126458065109076) (lf 53328528793625) (lf 53328528793625)) (lf 12953526455) (lf 139103322218701) (lf 8523849793))) (node (node (node (lf 1188963496839159812) (lf 3408183) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 127005338443943) (lf 140200551866551) (lf 128108608643271)) (node (node (lf 5704458261) (lf 3457383) (lf 5704458261) (lf 5704458261)) (lf 6936768500368374268044) (lf 14027432077) (lf 130307497500845)) (node (node (lf 10404368998033204142098) (lf 131952670539816) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 417827) (lf 53332287332377) (lf 1769656)) (node (node (lf 88521223381137) (lf 131956697071716) (lf 88521223381137) (lf 88521223381137)) (lf 7010609527555859234970) (lf 123710025195735) (lf 3326211))) (node (node (node (lf 95118293082253) (lf 3178821) (lf 95118293082253) (lf 95118293082253)) (lf 57727649128457) (lf 106115691389105) (lf 15638257893)) (node (node (lf 30238247673875) (lf 3219847) (lf 30238247673875) (lf 30238247673875)) (lf 91277957943850287122169894) (lf 131955422757008) (lf 140203773452463)) (node (node (lf 85837127663781805736230924) (lf 105565330604086) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1387141673934684180) (lf 104576584825608357357961242) (lf 17114816747)) (node (lf 6644129827) (lf 8389140541) (lf 123709890961617) (lf 3211535))) (node (node (node (lf 3288473609) (lf 3211601) (lf 3288473609) (lf 3288473609)) (lf 8560118009301034123428) (lf 1459221259950268420) (lf 16040943787)) (node (node (lf 963857191877664914) (lf 1245208) (lf 963857191877664914) (lf 963857191877664914)) (lf 62125695688745) (lf 51132995510293) (lf 1085498367919587504)) (node (node (lf 6375858207) (lf 125357211287616) (lf 6375858207) (lf 6375858207)) (lf 828762948696850582) (lf 68725987057749) (lf 139104060407996)) (node (lf 6778298403) (lf 139100905906333) (lf 15504023779) (lf 3244315)))) (node (node (node (node (lf 10000343173) (lf 3457325) (lf 10000343173) (lf 10000343173)) (lf 56627600613411) (lf 96114251522628260181950494) (lf 1062977070778040484)) (node (node (lf 7748434236364146507923) (lf 3408225) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 59926672416781) (lf 1679437) (lf 132507057873069)) (node (node (lf 6789122479188201341064) (lf 131951865233436) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106114751766673) (lf 122610110881991) (lf 1728691)) (node (node (lf 35736342732817) (lf 123159664394326) (lf 35736342732817) (lf 35736342732817)) (lf 106115288604825) (lf 121510330736797) (lf 8389533793))) (node (node (node (lf 83572548509828) (lf 3359035) (lf 83572548509828) (lf 83572548509828)) (lf 127005875364007) (lf 140200551833759) (lf 1071984270166999238)) (node (node (lf 86321931657363) (lf 3441003) (lf 86321931657363) (lf 86321931657363)) (lf 8707709974640019669132) (lf 15906611405) (lf 9298240007367613317292)) (node (node (lf 102814874558611) (lf 102266124582956) (lf 102814874558611) (lf 102814874558611)) (lf 3959840803) (lf 123709622509721) (lf 2056315)) (node (node (lf 123705863938193) (lf 138553901154406) (lf 123705863938193) (lf 123705863938193)) (lf 9224218816401005428890) (lf 140202699612375) (lf 3457285))) (node (node (node (lf 918820095555379332) (lf 3342661) (lf 918820095555379332) (lf 918820095555379332)) (lf 89464347826477860678565896) (lf 7121298999747529801888) (lf 15638241449)) (node (node (lf 47832447000599) (lf 3441021) (lf 47832447000599) (lf 47832447000599)) (lf 16040468655) (lf 5704933395) (lf 1144046262788341934)) (node (node (lf 6936696433977169445004) (lf 123157516910646) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 65425170161687) (lf 14832853147) (lf 16846119099)) (node (lf 12013838499) (lf 8389107757) (lf 8302034753247350751392) (lf 3326223))) (node (node (node (lf 14026940557) (lf 3391829) (lf 14026940557) (lf 14026940557)) (lf 1400875) (lf 125908377182341) (lf 62129722712165)) (node (node (lf 18143619768329) (lf 125354526933016) (lf 18143619768329) (lf 18143619768329)) (lf 62125695672361) (lf 12544200349672429617172) (lf 1007735)) (node (node (lf 14966595743) (lf 139650862661696) (lf 14966595743) (lf 14966595743)) (lf 4362543159) (lf 68725718556701) (lf 8523604031)) (node (lf 2751766533) (lf 1564735) (lf 15504007331) (lf 3490077))))) (node (node (node (node (node (lf 1335443) (lf 3211559) (lf 1335443) (lf 1335443)) (lf 6778298373) (lf 35738356211759) (lf 13134568226422340206660)) (node (node (lf 14027202705) (lf 3408215) (lf 14027202705) (lf 14027202705)) (lf 10994736874783114616866) (lf 1630279) (lf 68727060930661)) (node (node (lf 84628054252200188107194376) (lf 92369446043676) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 62125695639569) (lf 990910679573217476) (lf 1007699)) (node (node (lf 14966579351) (lf 1884262) (lf 14966579351) (lf 14966579351)) (lf 31339772715033) (lf 123709890977949) (lf 140203773386943))) (node (node (node (lf 11074183301) (lf 3375413) (lf 11074183301) (lf 11074183301)) (lf 56628540203047) (lf 106115691372719) (lf 57731273482279)) (node (node (lf 1946329107) (lf 3391845) (lf 1946329107) (lf 1946329107)) (lf 103915728511147) (lf 5167947789) (lf 132507057823949)) (node (node (lf 1269787) (lf 105564391079976) (lf 1269787) (lf 1269787)) (lf 132503030800529) (lf 972895731106496662) (lf 7986798679)) (node (node (lf 87046200935750735069642768) (lf 139652339056726) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1531963) (lf 1826911) (lf 3162371))) (node (node (node (lf 24740957888517) (lf 3277119) (lf 24740957888517) (lf 24740957888517)) (lf 22542605918217) (lf 4362592317) (lf 1908841)) (node (node (lf 117108525670533) (lf 3482023) (lf 117108525670533) (lf 117108525670533)) (lf 4228259887) (lf 1513271052884082704) (lf 13503584177088541573166)) (node (node (lf 981886983952621714) (lf 123156845821996) (lf 981886983952621714) (lf 981886983952621714)) (lf 12550824099) (lf 15101272217) (lf 8523833403)) (node (lf 123708011454609) (lf 4094124077) (lf 1144036915530088606) (lf 3178761))) (node (node (node (lf 1302673) (lf 3162443) (lf 1302673) (lf 1302673)) (lf 128104984289447) (lf 869298094524989600) (lf 7181459499)) (node (node (lf 10256777044239291965458) (lf 3211649) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 16040452263) (lf 14698602707) (lf 132507192107241)) (node (node (lf 8117414157133615890572) (lf 139650191573046) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 93696104730989123407757334) (lf 1810525) (lf 14020088513050138345532)) (node (lf 15235113123) (lf 139101174472891) (lf 1859683) (lf 3227927)))) (node (node (node (node (lf 1409359877) (lf 3408169) (lf 1409359877) (lf 1409359877)) (lf 125905692598437) (lf 69823350956063) (lf 13134568226422339960868)) (node (node (lf 10134659219) (lf 3277149) (lf 10134659219) (lf 10134659219)) (lf 129205167038635) (lf 1884359) (lf 62129722466349)) (node (node (lf 101715631349911) (lf 105563585773596) (lf 101715631349911) (lf 101715631349911)) (lf 106114751783085) (lf 990910679573102740) (lf 679987)) (node (node (lf 18144022470681) (lf 117661971955796) (lf 18144022470681) (lf 18144022470681)) (lf 35737953443865) (lf 123709890928845) (lf 140203706269886))) (node (node (node (lf 1122313) (lf 3506485) (lf 1122313) (lf 1122313)) (lf 100616656707747) (lf 140200686117023) (lf 108203214782563847118798886)) (node (node (lf 46731190542357) (lf 3539301) (lf 46731190542357) (lf 46731190542357)) (lf 103915728511141) (lf 14027432133) (lf 132507057627309)) (node (node (lf 32437673615379) (lf 123156577386536) (lf 32437673615379) (lf 32437673615379)) (lf 1466419) (lf 53332287348821) (lf 15638143161)) (node (node (lf 106113677910169) (lf 138553498501216) (lf 106113677910169) (lf 106113677910169)) (lf 94905178115550791936065562) (lf 52232909938719) (lf 3252619))) (node (node (node (lf 9887797121270329483268) (lf 3440961) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 26940786647049) (lf 96716463925156082222497824) (lf 62129454227497)) (node (node (lf 954848893111279748) (lf 3342711) (lf 954848893111279748) (lf 954848893111279748)) (lf 4228243495) (lf 132506252353681) (lf 140203907735727)) (node (node (lf 18143888187405) (lf 138550008840236) (lf 18143888187405) (lf 18143888187405)) (lf 1387141674337452068) (lf 6241869851) (lf 16980599019)) (node (lf 1335331) (lf 68723570860077) (lf 123710025212121) (lf 3244301))) (node (node (node (lf 1187857) (lf 3293515) (lf 1187857) (lf 1187857)) (lf 128104447385737) (lf 55530505150469) (lf 15906726059)) (node (node (lf 118209782161559) (lf 100065759117336) (lf 118209782161559) (lf 118209782161559)) (lf 26941189365801) (lf 1744981) (lf 132507057856689)) (node (node (lf 6375596059) (lf 116561118134336) (lf 6375596059) (lf 6375596059)) (lf 105015642742935) (lf 51133398294557) (lf 139105000063164)) (node (lf 2751766563) (lf 106115557073053) (lf 7181492323) (lf 3490073)))) (node (node (node (node (lf 2483200005) (lf 3244331) (lf 2483200005) (lf 2483200005)) (lf 1026915284316102788) (lf 69823216705567) (lf 130307766132901)) (node (node (lf 12013723795) (lf 3277151) (lf 12013723795) (lf 12013723795)) (lf 1417261) (lf 1925325) (lf 68726792233005)) (node (node (lf 101715631349909) (lf 123155772080156) (lf 101715631349909) (lf 101715631349909)) (lf 106114751766697) (lf 103367511405016791359471638) (lf 2056371)) (node (node (lf 18143888220177) (lf 131955623329876) (lf 18143888220177) (lf 18143888220177)) (lf 101717107875993) (lf 123709890863261) (lf 8523751521))) (node (node (node (lf 1188972292932182020) (lf 3473719) (lf 1188972292932182020) (lf 1188972292932182020)) (lf 127005875314855) (lf 140200551866543) (lf 131407277777095)) (node (node (lf 1946329093) (lf 3539303) (lf 1946329093) (lf 1946329093)) (lf 8707709976289488486564) (lf 14832738501) (lf 139104127393965)) (node (node (lf 10404369013426501148690) (lf 138549740404776) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 417811) (lf 123709622509781) (lf 15571026104)) (node (node (lf 106113677893785) (lf 138553766936676) (lf 106113677893785) (lf 106113677893785)) (lf 9224227824150620029098) (lf 140202833862875) (lf 3350935))) (node (node (node (lf 95118293049477) (lf 3195205) (lf 95118293049477) (lf 95118293049477)) (lf 89462576903014139050622984) (lf 106115691389089) (lf 16175145191)) (node (node (lf 47830433718291) (lf 3375485) (lf 47830433718291) (lf 47830433718291)) (lf 11879702699) (lf 1728595) (lf 1144046262788374758)) (node (node (lf 88521223397525) (lf 1490998) (lf 88521223397525) (lf 88521223397525)) (lf 1387141674337337364) (lf 14967087323) (lf 17114816731)) (node (lf 87650737709102135901454371) (lf 35738221912093) (lf 123709890961569) (lf 3244303))) (node (node (node (lf 5435957257) (lf 3244369) (lf 5435957257) (lf 5435957257)) (lf 8560081976655523119240) (lf 125908377247941) (lf 15772442795)) (node (node (lf 963870386419859607) (lf 116558433779736) (lf 963870386419859607) (lf 963870386419859607)) (lf 62126769446959) (lf 12544200349672429731860) (lf 1085498367919390896)) (node (node (lf 86441664369572614550798358) (lf 126456722931776) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 855785096552431766) (lf 53332555767837) (lf 2089087)) (node (lf 3020234789) (lf 864795044787617948) (lf 15772459235) (lf 3277083)))) (node (node (node (node (lf 11074084997) (lf 3522861) (lf 11074084997) (lf 11074084997)) (lf 30239724216359) (lf 106115691405495) (lf 1044961022799544484)) (node (node (lf 1220629) (lf 3490145) (lf 1220629) (lf 1220629)) (lf 90673421238059478307651620) (lf 5436448837) (lf 139104127639781)) (node (node (lf 7969714099905612644488) (lf 138548935098396) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 132504104607917) (lf 122610110881943) (lf 137454121795762)) (node (node (lf 53330676293661) (lf 125358687682646) (lf 53330676293661) (lf 53330676293661)) (lf 12953526441) (lf 139103053717661) (lf 8389533761))) (node (node (node (lf 92368641532036) (lf 3391803) (lf 92368641532036) (lf 92368641532036)) (lf 819750800968704162) (lf 7084410014100092207262) (lf 1071984270166999206)) (node (node (lf 117108257235091) (lf 3342701) (lf 117108257235091) (lf 117108257235091)) (lf 8707709976289488437388) (lf 14832738445) (lf 1957999)) (node (node (lf 120409073885339) (lf 105564659515436) (lf 120409073885339) (lf 120409073885339)) (lf 3959840787) (lf 14564384921) (lf 8523849851)) (node (node (lf 123708011454621) (lf 139653412798566) (lf 123708011454621) (lf 123708011454621)) (lf 9224227823600260169882) (lf 140202699612319) (lf 3482023))) (node (node (node (lf 253969) (lf 3162439) (lf 253969) (lf 253969)) (lf 92919941079177) (lf 869299194305118384) (lf 16175145129)) (node (node (lf 30238650327059) (lf 3473789) (lf 30238650327059) (lf 30238650327059)) (lf 11745452199) (lf 5839151123) (lf 1144045712696983726)) (node (node (lf 8117288054694580748428) (lf 125356540198966) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 93694038668630720082395158) (lf 14967070931) (lf 2072701)) (node (lf 15235063971) (lf 8389107741) (lf 1013431976714764448) (lf 3358995))) (node (node (node (lf 11879456905) (lf 3424597) (lf 11879456905) (lf 11879456905)) (lf 32438747504683) (lf 125358554316997) (lf 62129722712109)) (node (node (lf 48930482233353) (lf 126454038577176) (lf 48930482233353) (lf 48930482233353)) (lf 35737416605713) (lf 121510599237843) (lf 974947)) (node (node (lf 10671579287) (lf 1736788) (lf 10671579287) (lf 10671579287)) (lf 3825655849) (lf 68725718491165) (lf 115457101795695841518534718)) (node (lf 6778331173) (lf 35738356244535) (lf 15772442787) (lf 3522845))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x404419c83311ca1faa523c06509261f5446a88688a031c64280861e948b164c2844a438cb61cc2520c76f147f1dc435189ec947b167c3b84a3b8e9a1dba51cc5910a1128de32a8732913f228444f4a3589c2149a41dc7c31075238e47288e2946703744c04a3182fe02540794a2f89c61c7a516c2230c5d28ae3548321057e01f437d48318f8620c2514c4e10a45289e37485e0944b040c511c8290ff7236c3f64295910220ba05fc0bf09ca14220cfc295144625b4323819f13161fec3984a238c8e23261d08732895710ac25547c791921c4201bc065006e1f4c46987c68fbb015415f47b780ca1edc3ee4a2180aa01b250fc1f7069d28761ee8a15840a0d3a3e2c1bb00d912ae1ce842f064a28540364295852a255c0cf898b0f121b344c3848f0d9e1afc3c683fd095625b4212896b06720f2c3e28a1b925228661cf89e4942b00ec4e947c58e520dfc1118361106620dc3e287bf104e22d41a7862f03d607fc0fb85e7130a284e4a087ff8cb627ba255c37d07fa1ca425587ff11e9282e23484f88fff0cc43ff87c510660d8c06880dd130214a429d8a0c8fff0f544138351015a02d4488897f0f42260c2a08593139a177a255c3fd0e5212ac3ff83a312520f54198822306c220cc41b87c50f7e209c45a834f0c5e07ac0ff81f70bce26144a089ef8d5218723ffc7390ff7151c50644ab87fa1ca432d865f130a24a42f482230c5e22d43df8837078b0cc41b04295833e262c3c486cb0d9e1e341fe842b086a10f44b6806d14160a54506429d83fe0d3a14dc53f13010a564c5896d12d61d141e289ef12fe01bc2678a1311ea0e2c14a8a030bb6063404189cd0a5a14ec4888981015e0fe443e887f0f721eec3f6884d0ff623740808107089e05543b380db001a0a74255867b009e1bec3e5865f0f5224a43e982f300c90a564b684cf142623d41c5898b12d61d141e289ef12fe285424d85871222066405787ff052a0a6c33d8a1786661d9c1a888e193a2237214ac911015e25b40cc838b131625ac1e28745052a19ec37387670e7223841fc88818f8222023ffca1311ea02bc021807902aa178c3ff83f90f86220a50ac96d071612f425f85971222066414a4a138386151c2f142959222262c4b6896b078a02bc14a87b910522846199835087f314b429d84f709b2260214ac4cf12da262c4b583c5109a113c17686fb0cbe24a417c894107f2076e15f82bb03b60a5214dc911131625b44b583c50e8a0dec1cd83f911ea0ccc05a819906a2209c414882b0f8a1ee43dd883d109a23741d5844f0ece09f414d82ed141f0aec4a049ef8f42260c4f785830b1e126a46cc8db11b1282e2b38a0b12fe27bc506c7a1130527be2a089ee9417159c2ba857d130624444e68a02941325fc503c39b140b151439a4a03899e1782500c7290bd207ec11186090c5e2294458c8e5116127fe394838305f2088c227836113fb212c4fdc8e51065279632f873284a3000403287ab11aa1f520cfc78d04a21e2436689870d961b3c35f89e50dce196c32f876f0eda261449483c10ace27244ef89ed03fe24444c1897f0172067c1aa89f986660cc44b5843512ad067e48880b903fe17a4413882b105a20bc3e287bb0f7e1f0445887fb11562204304860b094a11c40cf862f0e021ca427b89570a5a14d439a89f7873623d20cfc9110782088c10e8957085610d421e89e312da25ac0368297033e01bc3e7c15502a6013c09587cf0f5f00043d6c7af0f5927d630489f3905a27c646388aa93df133c2ed49e58f1a0ff412887890d9a261c24786cb0d9e1afc399873106f614b44f7876f0eda0f042b389c913be27b4488897f017227c44ab872906620d44413882f0f8a1f04419888106c613dc06884d713c927c621e839b06d6278c0368549064214ac37d85590962126a4f7c37b0cf61ab43528941130a08142f48609114a22ac3e287bf116220b44f78957085610d44b6896b07a20ccc1a749ef86f61ca4198862f069e088c1e88929073e25b2128c7890d9a261c24786cb0c8e1ccc3c6837b07fa094435686a50d5625044c2849b0c9624a41d1839f073223d44b6895707a208143948331069e209c3e2883306c6034406e898113cf139c29542518c8e1cc429683fd0e660dec3b7876d078211442b389c913be25b44888983033e27b44bf89e704a22614325892907460e6447a895701721ca41988351104e20a43e287b910661fb44268361020e113c10c802f05da09da128c97f130611444b6819f078214b41fe837b0c8e188c23480b904a213f4494888107321f044ab882f13d30cc41a842518a5a02e44f484fd04a2220c22788518f8621424f3c9ed12fe272448889df1306067c2b383c106f6191c0f589e713d224a24f6c58913d7166c24d49e98a5a02e41ab8829105e1ee43e087ed109a220422784f704aa136408389810a7e23d24f3c1eb139224444ef837b07460e6413588f512ae1bec0568729066212c41a6849b104e15642c487c50a9220cc29580d106c5279626c852b1301278e215843507ed278646d887c93bf16144eec5950935276e0338069087d276600084930f5a233443549d78b221db24eac4990b49274e13c827b03b2090a4e8c7bb10550c9e26783270df1273e46d8828939b06f40d6806c93970fbc0df8462939316344e3c5a109351b1611386c50c5d) (q (ReplayFast.packedGroup 6 0x29ea5e5c34106e51b1639486c497930c7c5c84af58d462bd23fec3410ff92af619c8abc96d30b8c5b44bc78bd218ba5e2c42b08c92f0e2dc85de9597136406e85148fb31f6403247e580022b2c3f247ab8f5600025e0c119011120f6472883c94db020c5364bbf8e1a18223e3c8e50f8d0c46190831100d92ef614683b697771d6c1db47f5826a1eb600087ad0fe92ee60788372976f1c5c3c6455b8ab6155c3c64a6b94d60d425dac4bd097e0aea5d9c71706e12ec63358788975f0d041f48baa975b0d045d5c75b051e0eda5d4c6cb0f152e9e47581ff11f92e9625884bd0ded2e8e0ff89b4974301fc0164b9b8eb619ac3c54b8f87ca2e6c5c74b9f83c61c7a5cec3df079624325cdc759084a0f9418a8ad102720ed41dc834716d21e2a401c0650fa6234c401444380d2019c2214ad3816a24123ecc8c30fb10eee3668ad316b90ed61dd871707692e660ff8948972f0cc45774b958ab615741dc4b9380aa05725c8c3e3171f10942314b8d953601b4187846297170d4c5c4c81104b12e1e563881106a52e1626c84f6952b0dcc1b880eb15292e0e2ac85570a452e06214842700d92dfe45587bb069d2df610281f712612dee56886f696f30cc450f4b77864629a2339c78f0f1a1c5c3398371046e1b625bac43b087a01b24eac49713a92dce191806c96e3136428b4b6f8e061c045a94b6d8bea2d725b5c5f50bee1b7a5b4c67505212d9e104828d05692d9614681e896c70ccc1e5835496c301540da81668f4f234c3d3800090b3233442c4b5f92e61e744bc47c9919a1f225aec6cd0c792d6e2fe871e94df0e445374b59937e1ca44b34b57934e1cac4b34b55862e117a5a9c351052a13da5a8c65f0e712d3e1ea897c90e321c42494b4d8a6a02d45a34b4b83fe193c12e4b498d52188a58cc5e90c962b1c58c8608968f041c5a2ca2306a12d0e19983c306a12d06198836491571c2438687671156182259fc5ef0be227624fec57509ed0e161c283ff0672113c4fe8b2c967b1c1c27b4b3b86622b9259cc0d901aa094259bc1ff166b0cc41a94a1187962842599c38b06ad2cc61a98a6b8e1e13da408ca6b102123463b388d109ed2cbe29d8734965b0374395836296570c74187806c91bf1a1c30348ab91be22aa594c5410e691fc62a085068f871f0c3f847d58faa0192593ca23020d2c962f4862c96470e845024b218746281258fc9f306a92c7638a85e5095e141a58dc183028d1efe02d82bc85af1efc408429385ae0a4a43ec4b309621dd2435c86b09251fee3fd887c9633229c40745cb8b96040258bc535034a040258ac3a30e652c4e1fe837096230e84587c53f0e692c363d189c296171d344c64b0987362c1e2a38734960b0fc43ba4b03872e0dca580c1eb06a52bfe05a84f8821b04341394afd8d6e1dd257dc6b10c3921b6117837083f307e412e47b189261ec44364af980b60afa4efc21f08220d823f7c8a10fdd20ae38985f713be1db23ddc82b105a1eec3df88dd11561d9c382860895ef14fc5284af3878e2bca57ac3eb051e0af2579c333143d2bc6077837495df1ca4111836095db191c303860f0bd208140ff894b0cb2248a3e2c3ef08be119c21787c4958f192c111825895472b1c3b784b715452bae32d873295b7162456d4ae98b2215042874ae7816a0d5a442c8e51109085e1a0841f0771085610a8005042d2b961ee834e95c719bc24d4ae18aba051256fc1c106460e74232484780ca10743ec88c3108d2b760be808300d92b6e271850c95b31b242fd863c8b6b16d4273852295af03ac0364ad589c6141a569c7130f1529fe3a68a7e95a30ca418a806c90cf020c16e806c8f531ea44338492959f0ccc1e1834e959b17a43044acb91aa1eaa564c66b0db60ba417183b6958f1dd43b88aa18d361aac5504ac589b21452561c74707552b064f9834e957f0b9c16e827891a3237443fc8d110fd2af6392841506c52aee3fe806d027210cc1dc47fd85161ff255cc67b054521a643484928ffb10c41db47c18f821ff253dc3c314f52ade21b843900d92ad62dc878c95670a341de44238ea61d644e244218842108a558c30d00d92abe3d189e513112ab64c18aab8f462622554c3ed0ee12a9e21a8372954b1d343b84aa38e9e2a863a8849a953f167c1f98770953b0f441e1893c953710b4217806c953309e40ec827a952f107c1b94a95846601b2549c29509f12a461e883d5129d2a3e14a8354951b0d24545c34700112a261d08734950f17d430d4a858cf6159c3b641c98bb617940be81c8950710f41b94a81897212dc3b6473b8a8e1cea53fc6cd0f1529f63a6876c90c7230c4314a7b87fe113a53cc759077d29063a68a4091bf231c46f422d84120c34116827694ef22bc418835294eb28144bf4a7388561e2a538c9f30c15108e211806c94df08cc213837694db0b6c0bd806c94d71efc416481d918e2072534c31300d9229e46d88a694cf1ab43b74a658e9e27b2531c4d909f129861ef857d0ecd297e107827694bb19644c34a5b8fca1fce46a87f294b320ac468881a902b1acc3b7434d87a60d3440a4829939e213240ac3d3089d1ee646a8814869b21343dc88290699295e32e873a915323444544a55935226e44cf85b914a71d343c44a518caa1cc2527c6b10c4212dc3ba480d93f62032526c1830289292e29c87349493) (ReplayFast.packedGroup 6 0x27f414a8350998306941c58b4c92d30f2c4b44cbf8a7228a265ec2e519770b9c3c54cb585be32d200cc0b1195e041c3f689cf13c20d4c00c8afe9973081c1a94caf8022004c6574bbd868e2ef265bc349027a0ee2646cb2d191a212265ac1e1052132ce3988657091d32c629d85b90a4614a438a84e9165e2ad41cc818501e52a5e1a08a9698630e340ff8c310e1a1c2c657ca9306a532b63128660986307fc6184cab872a1cd2654c17901e5329e2838509194b00a42414ca38b1e13242f24ca18b0616dc2ef40ab806202ac0834c9f87262e0456bc37106e608f456b4c7d8d0631f264ec343068a00222d7c86b0b5e1eca64dc0db01ae094264cc1fb05fa1a2c58c4c97863e323e1f7846296db2db43668c8e992b1a4c60c4c938c8218f4173823e992314ec3984c8f8a3a1e3a5e9c65517a532363f1883897a717d4320863d0daa08fc00281d9181a2f4c30f4c8b872a2cba531c53114c532262988b84990f04a40c78152990b0e54215846099070e545c08460990314d44fe4c7f87fa1e3a3eec31d0fb931f62f58c1885a30b44164825893bf0ce44ef4c67867203646334c7b8d961d543c44c7990d617b43d74c7786722bba0cac19501b2041263ac42b06e507c62f681f098e7139c38f4c718d8218b20fcc03103f131be0f6821b04b131b61b08bd906c531ae2448630840300c4100825c98d31c1c3a4874b189621c234cc46b0d31319e209836298cb1a943b64c638e9e1d4462ecc5f18b90bee17d825c98c313242f041978066065c0834c5f8d62126a62ecbed136931463568c5098b708643174c59929a1a944a44c5786662f9a20cc41b08321f520f8c1f10c11315601981a1020d314e62587b098a31acc4da4c4f90b211d2626c853189713dc25184f88f631ec4447858098931eac4034c4789b604b42b7854d0aa9311635987728a9b136c2a684f6968702d45a14c4389b213743f2c7e501cd31063de87d510aa1eac26e84f709f2128c23a41a9900606a261fc15509fa010c234802c987b19ec3b64c3b87e21f4a61cc3f3120d30de33e85eb0c1130d626d856909ed30ce0358067065930c630588af115a20c444083530e1e2bfa1d7c12b075d034e0fb838d15ce20b440e882f17e60a8c14f804b008e034a617c2a3053e013414187a90f9530b61ca87d388ce11842148b2a81a702d4199828104fe0a0c43588710f5e1edc26e812b01a61f4a615c96d12ae30a61ca8732973307dc5cc4c2787ea1ab448e4c2595fe0054253804c982330442934c2390ae232c24483530c5a30863ef882c983f103420787b2983b17a43258608983727c43044c1983f6182260bc66b0db130560d28199122d304e26c8535162e14543f5c8850fd5304607885c50a45303e29a80af0aee13da606c5f50caa1872605c57709f91b6e31e864105ce1b6a604c2dd0db1301e2b4857310e1301606e872b06720e1c413882f13f622143f78b2d06ca145c08184130822088c0198c038f66215c2454c018e52088c3258c008b97037426c8535104e20bc44287ef1102172a600c5e90c61172e42485cb09ed2ffe1f88bfd8d5a1dd25fdc8d506a52fe601981a3020d2fde14085f103ad2fd626e80d50fad2fce17d804505452f0e29d8bc297e30fc45ee4bef929a2fb6355849a97d71adc5f4c6a309352f9e05a835097cb1c4c3c44001800220641434be38cae1cca5f0caef101a09625efc4150e4a0ce41c38abd17b20d825eec7710eea1d3c3a886b709352f6610f8bd88dfb104437e4bdb84fe09425ecc21b16712f5e33d860897ab19542fa861f0c3a2f4e25c848097a3195c3984bcf80ce0caa5e6c72506c11bf619c821f04fe0d8437e83aa97971b4431e4bc982fe025407c4bbb87d2015415a4bab8e2a1422565c3e90fb90dd636885fb0cf108be1a08209045e0dd41b880eb086201b401d831904e52aee20f83e30726117459580eb179529e61468bbb093523961a48bab0935236e198887906a223564e7883491a71d742b248cf8bee1c7a466c341086a29e2465c335066e1eba463c8c5176a0aec25d850c918b12f425c850c91871d7443983b8918304e421983b4917b0d0421a88bb8eb20eda45ac3e3061e0c7444c48a38bd61f1a450c9310d0e24d244cc42100da04e41da488d868e0ef2444c90703fe246243cc33106c521ce0a1800890df0aec434c69d093512ae21684aa90c30fa455d48498e562b2a3dac8490f691fe642487f88fa321243e844939132124a032c89900c9000644c800090b7226442d485f918621e2404c8cd10111f9e46687e690af233443045f391aa17ca429c8d510d11eae46a87aa907f235442b47cd91aa1f323dec8d30f79208646988c0903f234c42f408d90a60232409c85310252016429881e9003236c41f47d391421f4a3f1c8a11111006e463801a8fc3231c46247df918e22d23edc8e50fb51556472855485ab239416a41d791ca075a3ebc8e50fad1cb6467872c8e23232c3884669917a19a23edc8bb0cd117ce45185f28aab22342aa44ad90e612b2249c86f09250b5641082d483af20140eb4177900205da046c7e301191f5e3ef808c8fa71f8404640658fb601923dec7d300c91ece3eb806480371ef400d40018f6600023dac7b500012e3e5e48b8e952b0e5c54a4abb86822aea500c64b14012b2e2988aca963b163c58e4a7b86fa))) (q (ReplayFast.packedGroup 6 0xef26ddc3c307fe236a461c6a30edd0ab606e853319950aae033803b01f2048a148c60d0c1e179c323863e82b3014c001802b003e0aac15282ad0772022426181590289050e0a18349000e000c24c88c305220ef26dcc41f06820dc2505c5e70e16282c30f4db787c625aa10bc41f0ea6085a5dccb81177201b210bc3e70682085c04a83729b370fcc2d087749b2f0e344944d93840a1a2c6ce4d9187e629a25aac3f116a9304665f8c11092a155c6c4cd49194a141a6a1c45f08c20c4c6a94bb787020e344924abf87d204f40b242e585ca34844e9cd891b350b9632f826106f60c9439c8cf31a420b9455f86f50df212cc269806913a52afe5db86fb1a8601a41738abe9a871b7c24b84d313a702044e94bb78cd61ba436f8d9100d22afe55f8d4304e90b9619282e504ea09e400f803d00d20c9c26786df0cd61bea172c3251b221764267846505ca090c002803d153109866cb8bb711ea0dec6db82611b2536de1bd89e49b2f2edc47a837b13ca365a6dac759086a1e2a6d4c79d0d831e7c4b946698d820a0c3344da789b215f405788d0976f2edc6d388f49b1f13b438f4b1f8d16081458f8d9c976f0dec370826116e723d4339c38112ad098621587351b1e19cc3998b7304c2354c5db84649b1f10ac0358a6f1b521c5c1a2878d0a3e03d25b9c735165e2dcc0358a6f1b52344e1a280f496e710ac33985d30b762dcc5e2426188560984034806b0626363a130c42b0e6619cc1308bb78646099c036818706ed098621586730e6a1ccc232817d00da01e413087171a262eda130c42b08ca05f422f867319e61cd43998a730db2125c24c866b0cea170c29c851f0b460dcc1bb876d068209846d9c2b907f536c61ee820506a936be28e87889b5b06242e14d9b9b3623ba6d5c50b0a1212dc2414da9846610ec1b84da7871625b2436c275003e09e23edc34310d905fe14287da812b02540bf4da59b3a26a222ec45d05d6354a148c2e10521368e19c896a9b4310b4367878a9b3f1a1c6cec5e90c9218226cdc37d11e536663c989029b2f0e2c4bc4d958702256a6c4c38b1b11364e1c089629b231bec37c82e70cd61b7a6c4cd8912a9363e0e584649b17362c6c689910a66263a6c6c5350a6226726c5c8f711f614bc47c4d89870223ca6c3c7d90fee291c09a8749075905fe0bf80f4947314dc51c4d858b6e1d5c3c64121807e048a00ec121003a048a6c1cd81124e0e2c4754d8187120e344794d7f9afa249c1be89249afb0e241bf89549af724a41c4896c9af315f46444d77936226bc3c889ac96bf2d7c4bd4d759ae625f43cb89789ae71e843d189c09ae302e405688f69adf0f7c1e9897a9adb2a8c63283c10ace2d4a6b5c2e105ca07a26b4c6b3147531ce3ab8c729acf0f341d64247848e0d926b2c42b08bd358e385860698f317ac63c4d61873a0c8c1898b8100da357e07583768f4f1e9c42a84729abb1b54216878a9ab71424283809f08d229c41ab480990121eca0a8c15102aa153c09b42c98b72148a162c2c9058a18ba6acc0a706a1355e3298a869aab07fc3074d538376354a57cc31b15f1354e0d5806c9aa310ac230845f02fa219a067c5570ab6033c3c44d4f8d9a1e240c4878a9a9b04ec2b24d4b8e0a1d9a6a4c4e10a721422658c53b1962351e3988d458cb2123a6a1c01f007935060df8466944b14c406e8331016a28945f34d3f81ba1f0c41d810502d62cb269eca25166d34ee10f821b04a1091e12381029a73061c0794d378b2629140df85070bca031c25784829a6b0c7c354861b0c3a1bec10884af090134ce23485069a63195c6964d2f8b72148c294871509d203cc0c2878c9a5b1b341dd8b5d0c8617f4695c2e5047d34a62708539197e28d468481870a12155c2e24d27814a02cc3d54d258746345a691c65b0e7134861cc89e49a3f2ccc1a780b11195347634381ff1696203c4e788a7177f2efc1a74acd8d0e07fc5664d1b88562b443758a8394e61e3c38b818715052ede38b87550eae0dcc1b885c301ea1e3c00386390482197c36c417d82f205f45db4d0d985a06ec0d58b811a1934661cc8d178cba1cca68ac39919e5344e28f837298b71afc62d4d118c9e07fc12c4d0f8cb2190a592c6490e421b0c5924ce1870e33825dbcbb706e53436595845e9a1717e430f861d0d621202524ca4910f134262938523030e023c0794d078bea125c34f8c0d19ef33dc30d47cb8f7a01363e5804c9a0b13642894d0389c2141a680c5fb0e3d33fe2c4850899fb1c2c30642cd81b60b344234cfb8cb6186c25786fb0de60b7436f4c1d83fe307267cc64103b2324a67bc02b090133d65a2810099e719643994cf188ea1ed442e429d86620a725eec7510b121dc249ecbdd1279333e2a487349907333c24d40cf885a1b62065c0cb0006033a534c39f19de320c5c081ab14d2117a677c1bb19db0c8c2334ceb8ee21dd4674c751198d339e24d874f0edd339629c873099c70d94419810299c302d42e58b3699bf163424d4cdd8a821cc266dc0b511b53366102835699af1c543a8874f0a0e12e424d4cd58b2a1614669c6d1093530c605a8c308ff7066427b87fb020133463e38826999f1d443b847eb8a2a1fac0804ccd8e9a1c7a665c19b02012a8e352876f15461c4c30d4cc98b221dc2663c69f18bd33165858c64998714d419880b50702) (q (ReplayFast.packedGroup 6 0x8040198c23183d2bc64c583e90ea61dba558c39b15e12036563880d172d0ace0028a8d07d2016c1598a78846308c46e5431996ce0c645584acd974624d2463c75314791efe08f89368d830dfc47746a18bba25da30bc9c30f2a25e22eec97512aa3084566444193662cdc4b0422f926e1e7449a411f926a01fe3c88938807b0a341f48347007a15043df87190e2a0edc1de82b3030201fc1048b67063235ac036407f87d20014546828d068e00f42a087bf0e2a0edc159843102ae1c642c98dd5045e047c03f44318416185c15e422f8b26150421b84350e6a27340b380c3084a0e9208fc347051a0edc1de81810b8e047c53682db0bba021c036411f851a0d1c15d82b503b210c203fc541023d00f66ea8347051a001454683e9007a030c2a287bf0e321c541db83bd056606042e18157045e01fc15d82b50c2e07642208ab716c216745d8849a88831514218811f8cc21cc203fc18114da0b6c036807f023e04941b58bc8845f0acc14683e916ce08bc18c8ab71c29055e1a3828d07d20edc1de8181056600145468440807b0a340028a8d07d200f453c83b500b604e40ab8441862221ba0abc3e9000a2a3401e8a79177a0a341da87150272055c3ac8e1f1ae9055e59588c702ae118a01ec03d056629b4350818106220a3445a8e1f07d2110445e8d74888300f41598a6d0d420604188828d116a0ff46ea8e1f0882027c5dd8d730d812eee4b98bbb12e1375627085390f7d2eee5dd890112c625e406e8533034a1cac5244bbb8dc21e746b9897a8d430a340028a8d07d2058c446859d0935185e3508e1a88830a3401e88b505b629b41598347000a2a341f4816702ba16741d98181093601b42ff83190e3e0e9427f8734845b0cc4596403d8566387c1a3828d000a2a341f4803d045a010415d82b510de185c0ec81df0cc2110424d859d177612cc03480891aa637546d489889777108455b84310766058c0bd81cc88631c7c564843088831d6c335871f08631914270848c85670a340028a8d07d20d1c02d80550936108455b85ff111a1d6c0c08861088235ac17482b30cf108b61468005151a0fa41a3820916ce2eec02d849b0bfe22346b58e1c807b0a340028a8d07d210c41048b671776016c01e849b045a223470ec18100d910c670f828d000a2a341f48e1d117a230420f843100da01544378d749c3b0014020828d151a0fa439983a508ae108402a82bb10de38740444e1f800a2a341f487530b3e2fac3b94e1d89661342437c2bb0d5e21ba70dc6b5093535d66ba86c09c2b0b6c70a4e199c32386c4d9864d1369386e325864f1375386649889350c9224ca70bc7931aed30861988c2115dd385645a84409443141c0ad850a8f7f0a340028a8d07d20d1c70a87bf041617e46b58e1708ee126c350888d057a06045104e178bf2082c28386210b3a1a8424d47bf9c2a0a340028a8d07d236ac3df85070b3a056c446849a8f7f0a341f48347000a120c25c84b709761efc15d81df14da058c1d9871e9c2b0a340028a8d07d22ef453c83b50ea6167402d81390a0e12e415d8311165625b4709ce0d131538464f983569c1f262432789849c1b1e7c4c44e0b8d0e183a360c9af0d8226b211cc1d903c208e45dd88989c1314fc2464e078e9a38163b784bd0ee12f3620a8bcc9c071acc1fb4c39925e24dc2bb8c389c0302dc4654ab394460d5a546c3e9027e1d745468ab2971b0fbc0b18055171937fe05a84f69177109445d4dfd8cb6188c37d84af09a537ee3c989649bf31be425986f49bef1d646d042038406232a6fac57509f937ce1998db09be31a6c3ba4def80ae0afa0d1c1a3006604126f6c46708c20ca454d4ba98eaa2ea26f5c4d30ded2cc64f08b309bd30dec2334de78cb6186a5b1c3dd0d260814470488d8eb62232470c74516c623843b34de585160ad223fc47f0059378e2c687709bc316346efc69b093537763ec87e901cd376e4dc840b12bd347e1ea8d1e83fb07f40f787ae9bb3190c31e87130bfa29cc6ae823e9baf0e4c1b948038b7214f42ef41a79006069a6eac1bb037a25ec6e9cd73135d34ae3668bd516da17d40028d2b0c7d374638b871d0f1218dc2914dcf87fa0ffc3c68dcd8eb225aa6e5c3470bfa08245b24a2989c228a468481871b56000c0794dc987d20ee2318c64b0c61308641d88ae8c6317a43948223166e30843184dbb827e0592364c28f0d3a1b2433c4d578aee02e426c852f16a534762a383a316a1342e39887350cbe0e92469c13f11a533ee58585890ed91fee05787fa99b7193c68e4b438d4e33ea067c757019d28e61c08cda853b0dfc14e433b87162d0a052c0a506751af62708a388d731ae424b86bc81a70f6c0694247870e091a636c38718d9033e24c80ce94930e045244caf817632ba623c74b188d2fee1c08bfa98ab0df46dd4acd8c9a2b325fbc0051a152db63298b6c845f0e5c117489987ca226253cc34714f128961c08a2482fb10f40be4af98d5e2be259bc37f166d0e3e1c78c5497eb0cf45fb433b86762fd20a1c75d028525a61ea89688fbb0fbc3ee4bef97d62fba62cc6a51aad31466288c5886eb1d541ba4bcb8bf62f2a638c4db09ba1ed46384dc783c20902638c86510e212246384dc58c9a0c1412c4bfb866202d45fd83649b872cb46e0c83b0e211fee2be87fa9b7f20441a74dbd851e) (ReplayFast.packedGroup 6 0xd5a2eec0350f921eca196c2230659146e1068dee89eb0ce45e6448583fe0dfc12d445d86fe2e5a220c42b0f1d10c617c81f7053d09d61cc827487670dfc5bc437583fe30741b3c9f3159d0c660ff8ac118390bae3a98aa8857b16643b842b387da231a158c3d106620df4148cd93040a2b02118c7a312b9077e1f28cef0842350a0abc33106fa0d3a08cc51b0919033629d848c807b077c01e407f82e2040201ecaf107d20a3401e88bd056601fc4608119092e1b5c0668d750c2d047e3d089ac82330c4435782ba819b107c08c403d80fe125c01e83e9000a0a341598347000e047c45a88bb05762ed435784b30dae046421081bb02ce2f040664119851a0fa415988b5056a076403f82bb09662ed401e8005000e117417588991aa602240b381190199047e03f8af107d20a341598157023e08c4536829104120c6415e813917610a4608f83e905662bc403f81570462249c2428321156e30ca118c28d16ce0aec49386af0521047e0ab807f15e21d7c1f4828d05662ef41da875902720c6408f82bb0d5e1efa08fc311023d055e578828d07d208c41588157177a0ed43ac81390622185a158c231048a01fc578803d07d20014546828d056610c41a382bb056a19ec35781eb1c3226d44bc8d7d09e9055e118824500fe0fa40028a8d051a0acc21882ed02ae0af433d86af136a25e44dd896307122b3458c415794da0bb41fe823100fe2bc41f48005151a0a34159843103d635f41b381570eb20ecc0b1815d0b2e027c15887a112ea25dc4aa8331170d0ac64b98795136108c61f48005151a0a34159843115e208c45af8bbc84630ff43cf8d7d0d4101fe57883e9000a2a3414682b30862126c53c85ff111a1d6c1fe813900fe0af415d867903d60bb445a831105b608c415886dd117a35f41b3879f0d410d9e4dd8963101a26d2158c07f051a0fa40028a8d0936223409c82b106e908c614683e9000a2a3424d888d02720acc03f82bb062222d418c848515e101fe1f482b3051a0014546849b111a04e418c8af1068e08c41b38441124e22ec03f444187d20acc1468005151a08c4218844107d207ac15a88b503fe25d2220c36704620fa40028a8d14f20ff4578828d056610c422081df12ee35d445e8d7d0bb911061b38005151a19ec1f482b3051a29e41fe8af1007a10c41a388b5117608e420f8421037637a42208791137111060dd84411b3a1e444df4441915e20c44528abb15a6110255dc9fb172e1e444b3436784620014546849b0d3a19ec1f482b3051a223409c831914f20ff421889b512f224d445a8239083e0ad470c89bb12c607ac2f4860906fe3082118c005151a126c34e823107d20acc146888d02720c6449a838906ce2bc421889b50cf600f41a381df1c3213d445e8c2286cf0014546849b0d3a0fa4159828d111a04e418c823108622b321afc5cf0f110cb61b3870306bd08c63cf8af083bf08e41188af107d20014546828d056610c455d81df065a07fc566879f12e90cb60ef83e9000a2a3414682b308622bc46a0832d0f3e26d2196c34707d20a340028a8d056610c401e8af104720ac41188d7f1576077c6a0832d0cf6383c27ac3d50ebe35cc3cf8795135a265c4b189c3053a1d64413882d0f760edc4fd89f10ace15e42b683fd086e2adc304860f1746273403786ff0bd613d410f8bc3148e236c07189a2865b0acc14683e9057a07641964d41847225b20efc2b3051a001454683e902ae21bc3ad849b0d5e0af40ec81de957708e41188af1124e2aec0ab875918671e5449c4abb84620a42158c3e9051a230455d8311068e17f411d81e90562001454682b3086222f411c823115e212141968d7513692b263cf899695770fa40028a8d051a0acc4378989051a0fa445e82391aea2bc2242c92705231e7c49a4239807a0acc1468005151a0fa400388b5186608e420f8abb14f203345da8166847308e41a3828d07d22bc445d8791131908e66bb848518660fa40028a8d051a22d411882b3056a21bc01e843103d608e415d8347117626d449a8963166e209c41689fb13e2272c210806f07fa0cc44e18725132e19ec1a38005000e35041d080cd1202057463683b308e22b241484d77868e0a3415983e9000a2a3401e8af1116a21bc2428c33117636a44cb80b51aee24026d4c3e915a736a43c88ad3133536a61d084669aef0e846a04485800a0a341f482b3116a2a34578875f068e22ec43784849783118c2338bc1084130ce1f48005151a0a3445a82b310de0d1c45d8af10ebe06fc242ce17090a270a511ca23020112163af879d1aed0cb61f4828d05662bc415d88b503be0cb445e8d75051a22f430b432d84120a3415983e9057622d40ef8c3315e21d7c01e8005151a10c41a38375065a25e430b8759076e2adc0438d73135a165c24284c286eb0a3415983e905760014546849b14f20dd470a432d851a0acc1f482bb116a077c578832d16bf1d646ba432d868e0fa41468af103d60acc15d88b50c9e08243af83b714da0b6c3cf832d12aa021c6d48e0b08d2130c2cb8b5e9b5322bc4188b37013e059c2cb8da89aeb1e7c3c8897c98471e544e141df851a22d410481df07d2195c188864111821ccc3988e0907492f261ca8db895e300145468af117d6262a5ddc8a718392ec625e816297471c3437f836096c31c842f4838904ba)))) (q (q (ReplayFast.packedGroup 6 0x14344d2494b928a1c9c4a549c38e621d3436586e70eda33ec4f549b98d921cc432c848f121e1ca4395886e921f25744b08d2f11131c9c4ad46c98a7215044ce872b12b9143639389bc88fb07ac23e85030d92222223ec50d0e5e11f2472c731116b15044c1486f8e62197432c848f13421f762708a290a4d1b263a683f51479140e5be8b99124511f63a686c913da1a7c28185f7119e18841a1834508fa0022281c7190a061882364c50f0d6b18543b6450d8e621404286850513da1a7c311450d8e9a1db4286847d0c26327466644c39a72148a11cc20f0bea27ba108c171108d05764fa834e808301041cc839f02ba1abc11c84c304221abc1e08e070ee21ad44aa893f0e520f6c4bb890f0cb21634398849b0da236bc5e546b587821dc470383d107a624ec48487290b1a252c24d86590da22f2c6d7873084231ad41e882108d6b24ec39589448d5f1d343ac815a847301041cf839902ba08e44c583d512d90aa635783d5042108e61e08e070ee21dbc35686a319be08e4154843307a611e64aa872912ed10ce485872912350aa632c8c9105520f4c4b642a9921e2474152c7a3122d08e635a83d304232554395897082bb01041cf83c114da25f45a783d107a60f0c4a8892112d61d4c0acc7711c0a1dbc2c68be8808310cc020898b07ba250209cc95107ba2712020c433008225ac1e5898a808301043ac8b94808303ec0ac83a508660f0453686c90272109422b8455138a259c1ef84210e52248402a89bf0472010447283b102c6057425e80270fb901060048041027a0224258816282731b240ac843307822e543c5898b07be04e435a890b156a1ca448b891b0d9a1e7448e413981f60e941bd805b196e1e343c58bbd092e0024108828b1aa62e3c5c886d916560aa415285c1027230340b1815d0b3a027c4dc872b125a268c611899e8423016c24a83b5116a0ad44378bb511ca04e44e5821108f2354c36a89b90e5226ec3ce89aa937324944b1895f12b225a605a8c2291cb016c15a8bb5004e059a364c0fb02b20e94219837b14da00a415dc425131900a61e080290f1a0aec2b085bd0ab616fc1da828b0d5e0f7c35a8d5317191ad6485872b12291abe4b2872b13490aee3c583c10d5e0f7c15d890b09361ca4368891a857723945de80090936015c1478b9b116a0aea357c96509361ca436889bc80530f045de8a6d0e0224e44e2896707be1ca43958921137e269c65b800900ae1abc24d813f076a0ee4145871b1aa6058c0ae858b0b0e027c0138029133626c4640888310622cdc4dc86550c3d1abe5368bbd196e002402b85fb0d920a3c4e183b7076a22d415a871d042200ac4dc8c23016a266c29c8a2082b310cc1ca815b02b2130e548897b07ba24fa0adc96b12d20f0c4bd415988660e546a18a6d169e0f041a08759086a22f401e83b9196e218409f81390012014c5d684c302b612dc25e84b102b22e8456544c3878210cc1ca8d43007a29b41a08b4f086a1d641dc813f175a32dc004886100a604e43fe8baf06f61c04381878b0f1a11e46b7892712f625bc05a86af0d6a0d4c41788811902130c4b946b583d607fc56589750622303436c46af8d6a1abc4ba8c2312f1130e4e684cb02ce00a42614479818e352423c85410b8511ee35a847a9adf0f544c54479818e11e4287447b842211ec3114d439ade247c1ea890e969f2d3c4e244339a8610cc4b583c7128110ce1e08a6d01f610cc1d28b0b0ede38143b88b95084a2e6c6a04d43878229b407d8433074a2c2c3b78e050ee21a8c5ca8d4312d6126c1e48d758b1a24426a1c4251a83156c24d4b9594da2632337cb95093510ce3af83c114da0e5433783d107a60f0c219896b08462c063b88e050ede0af42c2849b0d462422337c3c112fa1d3470387710ede2c0424d86a30cde24fc45e8d17878e25aa580c55b0b1a10d457ac90f079225aa219c75f078229b41e883c312d6108c219895115c71dc4702876f086a22f42ad8ae2886729b43af83c312d6108c1e983c106f61ff46a18435086624844d8806d00aa345c4cd85350ee202d453689210e021c0c2b38d410b1a37fc24d888315ea20c45804d179242167c68b4d43878625ac1a0875f08460f045de875f07820f441e983c312d6108c1db8d17172a35045d68b690f1625425d6cbad0935350670385a11241345e3af84230ee12c5e05a838b162d33be28380290a113296283850915023292645c535130530ce040808704f12a2e32c87308127024c5454bb18cb224a2536cbb114d9308e37f870303fe193c34389f506a529b653687230e4a26044ab8c219916260a5d8c79717612f365e089b694db29b44b648d389ce234a5d8ca6d12da1c843928bb0978307fc1c687010e0602d41a9898b130620bc4408c809763261c4ab8c291747195c4c44b798dfe2de25c3c64f0c112de6345864f1831296e045813514b6039a5b3c65b19212d7e3cc89ba96331e644da4af18f32265a569c75312d52aee3918799134529b63cd8a6d151a2aa629d8982951b1c8c4c04a79935e14ec4d24a6d8e42231e3cc898711832f444c448bb8e0636fc12e489998a2253c35489c08e6f0e6439b488d873e345a406c3e70edd20261f38bc9083e1ccc133845e8f7f0f6c4f446dd814602c43da46d781ba28e2350ce0106ad185e404822a83c3078411f45ff83ee) (q (ReplayFast.packedGroup 6 0x294a12ac6ff136a2704566891d0e9a29f43b8867b07ea0fb4304894d12d6095461749b9802a0d6423e8b9500820dec370804f9c1e013a3e8c39501fe1cbc23e8b9512de1f443cf89971396033439647d188fa189407f872f172a03ec4cc874d0fa2265c4e586cd019a1e2428e85488fa301041bd801508fa264c1ca896f06b22e54370864f009d005600a80ff137214b4020837b0e021c0c43a80b516a61f442ba8bc18cc6260a3e8c37b10ea02d4296872f0fa22e524dcc0ff002a26e25dec9950e4e263a4dccbd7059a198e29d89ea802b03fc397852d08fa2e54020837b0e021c0c2fa8015125602d45f3882f11022bfc234861b0cc624d44e58c59019a24dc4fe892e8cc70e544938663072a249c2fa872f0d3e1ac424d87a3125e03346c283690c8100561ca80ff0a5a2e54020837b0e021c0c43a80b517ce20bc440801513fa2ef44b9853b13712ef6381837b17ce14b44178881016a1c044fe879f0e5e21764c48983019a272a00ac39506b225b42fa872f0e0214b4381804106f62f9c417888115fe11a430d861f03d602d45ca80150fa31c04381898b13121d346b640158cf6180c2968305059a262c29d86b3130200544a042cd8f46260a00ac0b50e062f9c41787ef071e1c044408c4b15fe20b440e8b5314da0a7c151801508ea21743e88c25033215bc1a6810101a60b32396c7a1132103fe39880ff0e5a24943948bb112651cb607d80ff074a11145eb80ff01f60e9439687310c8e11f45ca804106f6195c4c48bbd12fe02d46118984977b1114510472d888a1cb258ec9bd0e52259245dccc714f91f864ac8729132903fe1ca80ff12d91cb65288bd681ff03fc49446638f3e24da262c7a3125d03fe1ac873108fa2e5439680ff0ebe198c26287a1091e27ac21d86e5978226a2262c48f0f421312331c65b1c1913164ca89910e4e263c21dc5b90a4614a438a836b156903fe39883590e5a191c5ca804106f61c0438180ff0fc221d405a8be7105e20b444089f10876262c247874d0cc6159c6448dff130214d426246638e9a191c37f86e514fa19ec373869b0d5a1e2428185bd0c12317221dc70317ce20b44f8882f11021f0405a87010dfe34e44dd89c1136a2b3418c874d0c1619ec2358a7d0ace37fc29a89ad0b722ad42cc878907fa10d421d891d12d61b640cc834d02a6321c331830305e604b4523487588fa25fa3f0c73106b21cb407f86e10cc11b9637f8bbd03fe182433d8a7d0a1903fe398865b01fe2622315c3f5102903fe24787310c8e11f45ca80410e0625fc4c389eb13161d3407f8cc1098b260c2dc8ab506d614a207fc70300820dec23e897f17ce2744427882d0fc220bc4408b950e9a02d418286030e0200cc01880ff16a62bfc625856708ea1db441f867b0d6621d44a087a303ee13145c5862b0dc903fe29a80ff1306113c1fe8ab48e5b191c23e8b9500820dec31286550cae26243cf804f931229b4437804f0fa21cb2027c3050e021bfc381897f130a262c05a8be703fe1d34417882d11761f0444089f1006600c4305860916f211ac33d8941009e1db43b7856707ea37fc48880ff02a921be38086ff0e0625fc4c2898b016a2f9c29881ff0e9a20b45a989f10ace30f4304447d81f611f458e8399073e2554394872b12e214e44374b1d88fa2c7429c89b8963b11f458e8bd6952325dc1ca888991122a424bbc9710e4e25da5ebc96d130e0e545d7c72912ad2c76398865713121cc423e8b9501f62ebc3ce8bd7124e27d458e892e97af1e745eb4b1d872a34bc2dc86350c6e37443c7878918e6115c3aa8b1c97af1cc432a847d06f625b44c289831372308c27080ad1a6e24425d7c9290e621954323847d172a01041bd8a218e0626140ff834f13e727cc5104b1d963a126a5d1c5911949288637f898b12da26145bc8609128219ec1f88a3a93eb249c49683950e5624924dcc96d072a27ba23ecb9501f611f44fa83990f4226e24faca210a8214e439789f508fa2e545d187a117ad2e8e22280fb074a12344e5811e944311f45ca87a11442123c5d789ea97432454393891a94431cc45d189f58f3e11f62228b9501f611f41cc89b90f46288429c89ef92ae1cac4c0447d888a2e5407d83a513de11f43978539091a26244e589eb9722261a4e1c9290c96261a23ecb9514da111407d83a513de262c3a687310c8e2e844f5847d17a2270c247878b06d610ec51a8bd70b22275c3b886ed0d5a17944e689e288fb2e543a6847d13e627d25d0ca6d0e622e5422280fb074a27bc4c5874d0b922e844608d490cc2123c4e18a3506d61e2a6a4c74d1a72270c3c58789087a170c2c484e3194934e64dd872713452e86398865b131127be3d188b50f46262c5d0844501f60e9423e882d13e22e54398864713dd342e499872712592f5e4d5872713392ef64cf8727136527be3a689ef0a062ef4497859113ae329435186b71797138c24d4bbd83fe26124f7c6ff130627bc4c24ba1972a29442478ba1175f13842918bad8b72260a23ecb9500820dec3818351069e027c056847c97432e345c8c72713012e36528898691131ca44444a9192c21cac4d04a298d4a141430d85f713d928863988d0b0cb2258c39489ba93eb1bfc4d689b5159a27be5eb89d693d7196c52889ad137616444eb87270c2a340c4d149cb87761b341b486428a1b) (ReplayFast.packedGroup 6 0x33e07d80150e661cd4154802914da28dc4c68b0b02fa033c3af864705fe2ec20bec6c9165221d44b940cf81f600545368b0b131a1cd41e08e050ee2033c2a4858519a60d7a067c015165205f2014c0fb14da19bc0678029039600541958734886710ac16e87170eb21d541b983710a3e1e3c1738bb904821b646e3832903b21b9c5e281bb00f236ca195c52d13c6262c4bf80b50aea2dba0efc42b14e61e3428f85bd14de1b6424b81398cd6168c53e40cf972a03ec0678261002a00a40e582a90e6a14b409c896c819f2e545368b0b0396005439a80cf03be0e345db8d0b05bb10ac3c6851f06e60ddc1a18cbd0481077e0678b950052072c00a87350a5a04e64f18139130e25fc39480b516de255c2bb872d117904e600a87350396278c2e480fb0a91033e154896c8053072c2e482a9002a29b41e080cf027214340ef8479005222f45db41df8b9214341e089e505ba22f458e83cb07be25ac0ef843285bb25e43ce897a805329b400a82a902720f043998479117a2c741e5896b0eb210943c5845f0dd60f0400a82a914da04e423c8b1d079625ac212846108be020c3ac878b05ba0cac36c8497005122f62158c8508be020c45d871706e20b645dc48bb9aa229ca23cc3c108f2056c3578341086a22f41b8878b05c6371a286c3c112ee14341e583df07ba25ac5d0894b0eb210943c6878b08be118416e831f03561b6424c85c282730f044be89c5137e04e41ef8729124234344b3466f871a26341308928819f0f045368b0b0ee238140e585c9055200540be866f117627944b6898d130e033c39485a314d2255a45dca6d16161dbc3af82a9002a1ccc3238b9512da22ec33086e714e519be1e08b0b0ee238143b7875f0d3e243c4c68987078e1ca44b58957068210d43374875885629cc3c6863906ee0dc40c38d128397072c00a8733146e195c32c82a90c8e29b46cb8bb1131a26243ce8a208397172400a8733146e195c32c82a90c8e29b43818d97176226344c4898503fe05f44bf80b5184627cc1a9417d94da2634154896d0782005439a80fb0a7227bc2158c8508be05f404181cb10de262c1e583dd12d625043ac886090df2c2c51e42a9802a1cd443a8bc10552005439986571c250aa63af8875002a0aa44f58423965e260a154c2a910ea0e2c00a87330c8e1cd45368a371762260c4c68b290a760bfe4378980855321d422280150e6a1ccc53683d50846271453c85110a1a0bfc1544423878229b41ea83c312d6108c3b883d310ea26e64c18599122121d643a8015155d21d643a85c9002a1cd4296873313722e5433089e715221e841c587010e0624a44bf8985130e262c05a8b5306321f462b387d0952311141e083d507a21abc5488999179a24da548c6e10ede1dc4373869b17de155c3c449fd931627d6533894093cf21d400a873513c714e44f549b9802a2bac555490f931620544a048bb8dfe24a44bf8957131626140ff80b5166e1dbc416867b183521d600a87330cae2aaa17fc44507861abc4b58341086a0dc431c878a808326fc39389a6802b03ec380870306f601045ca8015073221d405a8be7105e220417f8c81121e00541cc88750e0202d4381804106f62f9c417888105fe320445d447d8f3e26b217fc01507322e5407d82ff08fa243e3978659091e243c372c729130d11f600a839905fe22ea1aec5bd13cd0bfe00a839f12da00541cc837b00822e54381887517ce1c044178881181e02d429a8b530ace30d462587ef162e06943d1898b0e062f9c4e8884f104e20f43a68a7d0ee2309c38189571222250406c835d01aa0fb4227896b05e20bfc6c340998e9a1ac4666849b0132159207fcdf90bf6126a00ac47d172a01041bd80fb0e021c0c07f852d0e5e00541d284450dca27d44958c91016a2d4c49785670aea24dc61c8aa48dcb03fc296804106f61c043818875016a2f9c4178881137227f437249b9802a03fc39788bb93de217664889828dcb0dec43a80b501fe14b4381804117ce20bc440870116a6159c37280fb002a0e945ca85c9181e2f343a687e18ee21cb61f989108dcb03ec00a83a5088a03fc397852d08fa2e54020837b0e021c0c37287e1152202d45a98c910ace198c58e857513561ca44ae46638cc616f445d46e5802a03fc296847d172a01041bd87010e0621d405a8b530dca15d412a8bd28dcb03fc38088750a5a1c0c020837b016a2d4c2b380fb002a0e9423e8b9517a6123428e898b0cc71d343b884510f19013e3668b6d1a5618fc21681d9047d0056494804f17ae013c00a80ff0e5e198c3af872d0f4227ac64886e48e5b11f45de8c910e59198e027801501fe198c38088750a5a1c0c020837b016a2d4c2b38b95130e2f344c283190fa319ec53e404f92520e544b687d101fe14b438080b50e0601041bd8b530e5e2e5402785750f3e217212ac0cd1305013e312801506b203fc397847d172a01041bd8255019a272c02742558c4a1c0438187d1016a0dec02080ff0a5a2d4c2b38be7105a26e441787ef071e220457f8c4b103a00543978b9504aa26a44d789ad03fe11c43a68a7d0ee22aa453f86ad0d9a353c3c4867b086a251c4f185c312d60be40a4854b185d095605a870306f62f9c41787ef0a5a0e3c3808881189620b44f8881d16a6159c0d28cc1181e30d400c825513961b342468bcd0a3a))) (q (q (ReplayFast.packedGroup 6 0x33fa2e2c97b09c232fc51a8a57030e171424a85891b112ee63fc8c069527055c10289b4817702ec2388a9317712c7605d847117720a5427e40a981522c725dcc0bb19712e861d18a56861b0c346f24b9587a2287a0c0c3b703020ef25c9c4b90d752e1626c84dd01c92de61fa8bfc830306040a24b6f826e054a5b6c7711c0a37843b74b59891a2a325abc349027a36f424d4b1d89ba2d4a587c223178d2bd611184f495af196c5514acd817227a2012c02509052a3632a8a8c92e325c44c14aaf91f2251a546c5f51926190400281d917a92a2635985b494d71f24238803494ab102c202895291f71d14382c33311f50576384870502b928f63cb891c93e71e5c4a649ef82e214522b1c56309d907f60fe83371ab127762f4864b1929271e1e885fe937f1d4c38f49718f3625b24a5c7a3134522ee4b688bb130523ee6688ace91f30fd453386ad0e9e1d444e38774917b1e4c4c548bb8f3626322dac7530b6921be4e789e114d520562a2898e8e4f0b7c6e341a780e6069a218c3d108611c0e09e8b9300d91bfe1e989088d4315dc05c8b848d1f0fd44374663832206743d941fd83fa1a841a742798b12166c27f8279093511fe14a835688f30f4c1ab42798e9e340211dc5fd0475077e546898c80f701ec3c641cb87e22052085c7550eae126a076c2371ac101ee2e0806c80971a3c02582a2809f08dc6b08278808307040d7806c802b03b400a804f08fe14fc4f54015802a013c3818727072a2cbc00a804f0e4e1c0c1ca8a4b008223ec03d88bd0e66072c4f289010f3a240c3a683f303bd01ee00a804f19561c0a020c8f90082252a027ca3d07422c3c4b88a3d009e11e423f89ef0a8e0e8421586631aba29cc3c6863917920ddc085811101d622ec232806d0b862cac03d85570ac2057c1fd46638e2e1d5c4f9837100ce18e42e1878e88ff2a2451e4479919228f2027ca3d074225c4591804f0e661cd4679854713de1d346ae842b14e61e3431c837706e203a40858113022203ac1a18c3b08ca01b42e1821500f6125423f8008809f25c400a86550bea28dc5288c2907420e7c29686ff192214e447d8bd30a3a11e4481879d009e240223cc3a1002a23dc61486ff06f61d34331878d08f2159c21288e912d60f246b88b6e92e3005447c8971137e14fc482853b11f61ccc32b8797120126fe00a88f90e6925de3c9898c92e300544bb88f90e661cd432b854712e22634391897d8f2e268a4b8c9b10e46267247cc3a1072a26fa460c7890a3a18f2372c7570b7a1e22076c97d002a03b437288890e060e8c587470391de1ca447f46ff91de1cac47c46e581da196400a87330c670e8c47a40ed92fa03b4372895681db25b44be80ed147a27bc29f88c0821f1e844c540ed92e225f455780ed0f3e262a076ca3d13de14fc46089ef147a14fc31987310e6a03b43d1892f0b72294c3688637021d18ce398874d0b7a139c6e887890c6633322dac3eb0edd03b651e89ef0a7e1cc43238af70e6a35fc37f87030f4616d407681ff069e20b44f886090cf629f44c185b919aa294a076c74d0a221ddc52a89a90daa18dc2dc8ab50a5203b421f45b58c8e1d3437f87030b6a07fc1a7882d13e218245bc867b0ede200e1f589408b6b14443bb8a5513521b4431b85b90b6a043e294810f13ba200a557c97112fa28f44f783c10d5e0f541e983d1131614fc5e887311c0e1dbc3b88aaf123a25342c68bea955f1e8c5578dd10f121b443198c7309352abe2dc85bd154f2fa44a346f38e9a1e2a043c6f3010e1bd211dc23b0c812a565ba8a94952320a42274a798a7616e4648873514a618dc21d497d92fa2c2451e4a6d93961cca51ec01511e925f64be8a3c94d30e6c39a4a3d93d6005452d88f493ef233c23b472791f21c9c47f497d802a25f44fb8a5b11e527de4be89f70cae28f452dc39b161d27de00a89f70e6525f64b6897d0cae2ab20acc3f502b128f600a88fb0f4624024bec97d002a23cc1cd873292fb25f44b84a2192fe14bc4c049f396ea2b5a4bec0150e660e6c4be8901091a272a4bec0150e660e6c3d188fa88eb11d4245881f10a925c64b8897c93c71e7c4b1497d931a28844be89f313c63244392865714771e644b14a2196b21c84392896092fb25f4392895493e727cc51089b10cae2c32510c015137e278c29f873093e71c944f3c79b12b9278e5ab87250e46256a4dfc9050e4a23ba4bdcd450e7125ce4d1879f134925c64b8801512e62cbc39a854712ef241439188f892e700544fb4041961e01024b8c9730e6a25dc29f897b12fa1c8c4b8497b92e61cd44bb853f131a1c8c4bcc79b133925ce00a839b12e525de00a8973920a23cc4b4c79b11f5010602087210e4626824a5c9050e4223fa487caf507a60f0c4864875875a21b60b68a5a8d9308dc4368c9c8a173424285466f8eaa233a286c43506820de20e6c16102ca05e403c81cc88fb0f2448f435f8b2a0d7a23cc3f314761dc4702869f19bd11de23b849a8867166c1afc6b114f90cae1a08aa685ff1d641a0871e85930fd4622411f8f3e047a154c53b0591033e367806c805335cc23e89ae802b005439a8029019e2f020e5c2dd0e9a10ca067c029002a072c21180ce8397005439986591b2d033e00a87330cb228dc32b80cf039624a44c48985131625a44bf41cb802a00a40becb291305) (ReplayFast.packedGroup 6 0x1e6452189c082d31c543ad875d029711dc28340c3888a1ddc0fe88510186052c2c089308297030c0fe8777088a21440a589b317a22c620a5c1fd0d32030c3bb844511761e544db8a0712be0cc42758ddb0b222b4c2e488510f32117458c8835139e2004463896b0e8e0eb41d5814b0d5a1c144eb414b88ba20dc16b8835139e088c198894917320be44ff827f06ae095c0b4814b034d23b61988591166227a4628809f17d1231e3a98bfd13ae0fac34d8b9918ba0d5c04f897a818707f43bb844510a216040fe80c3088a1ddc42888c6850b2f444c340c38f2a07f434c8777088a22ec42885e9140e1e644768935126e24945698591050a23f44eb87710d561ab434d849b07ee030c4bd48fd8b221c163a7875117562ca424d81171945140e38284d71ab50a162c882850ea6140c4eb81570cf61aac34d882d093627c42718d330c1923b62228d7f0bd21ddc45d885103fe192c47e8a5511da2b4c4c548ed8c9607fc2f4896912ca23b42c8896b1ab61d1c26b870491db25942c8875311d929564e0896315a625a614e88ff91aa117247ec40b14aa258c4b2875315a61644476c9d71ab61aac34d8bca8d3311143bb81fd002a22ec05588ed0f2a266447e865d0d3123f63bb88f184762bc2476c015015611143bb885111da256445d89930f2a266456988f11256347457848f188160054055829d104e27ec22e899517a22bc2476c777088a2c2445d48518a8e22ea0fec1fd11d6306c398865f17a51af627086bd1922351468448058cbe1cc20fecc1b0f2a240c4b487310c8e07f45218bd283fb005405588f70b222b4c0fe88ff17a22f4a0fec8fd048a2e9c5de83890bd2356c38a876d0cf630741ba88af11e22144418880505660fac1ab88e911da07f417c8bf30546307c0a7c14f089d306e00a80ab11ee15044b44bfb8182031c0044be99756275a5ebc5e91b822bba5dec77119ae1dd25cbc05b0b3a194e2c58652972b05b40458ddc8ac70054055409b8136158a236c46d09f92c3e05c83d313d12afe2358689157d23ee1f683eb12111c0626c87008cff005447d46698cfe19a2350c729161d14be29786a096c31d3454f47018e0231c25abc72b1b85026634f809890530f444144705802a1c12027c391009d2d0e1c58d1e8b8b14e42e2400d80e20032381c3e90e050dd61c483748cd31d243344a49802a292246dc01511b52cc61c48b9487070e0c5de4b0f8c962c3a36bc72b0dad28e600a8c5493fb00545fd48e18796238245fc6551a0d226e00a8a3891330fd4598465387d22d5a11cc653047121e61f88d68901b005443c43c5802a0f1225dc60311310b7e3a9880c819b03346594025897600920f0c2df03c12246078806c8f97066405781008e771c1c3e5426b84d61bea34cc3a30e75103635685b481572f045da80ab1602197c6488d211a3a103447a46659a2a261a206cad3081916061d1873489032f3448a440f866625aa206c9571302102c36b413d832604f21fcc33117cd0b96569833b15ce25ac1428502815702ac49442af8f3224d2142c75307d616d424086a317ae1dc2055cbc1176a1ddc27780ab04762c02055cbc1176a0abc3cc8989081e25ac0558911050a25041fa8b42850b2f0456982e5130a07fc5738827107a1d1c202833307560eb43cc8989106202d43af85c9105209fc0c981a10f6e1f6444d88910fee2f1c38285e9130e300c5e885810a762602055cbc1176a2b4c17282af130a07fc5738827107a103c4b58747080a0ccc1d583ad0f32262441689f1105e22043f780b50ebe0664095812d025210341a682f306061edc3ea88bf0cca2f4429683f9015615ec3d58285148d19960ff8987138617a41ba860b0cca1a62207cbc1176a0abc3cc89890ebe1d4c5e689110332103440189fc881b2f041728bb5055e26140ff8ad315ce1e644c4882d05ae20bc3f78827110a02d417c8829081a103c3be877b16c218945e8852d0a760e3c4c08c031a092d8620681ff016a0b944c389c30402097412c8b610066087426c8531193614525a1c75f13fa25043a787510902126a57ecbe9128112062ca8afc855f2f045da82e50eee13bc5808ad3047623d42a38b0917a2255c4c2898708162e5c46a829c84772b5c32d86a516ce20ac246861d0c3600ac240849709922d0c37d8b59055e08ec1094bfd8ede1dc4702869b17af161424d4b018f322622569c3c315a60f041e983d116012f4e3cc8900979b16641754bb58f2a262a2d6c49716851606445888309b214c42898c4b0b5a160464485b096af2d5c3ad849a85cb0e2c3cc8bc106f61114583890105ca360a55fcd6309f513ae1be895e89bb17a43258c18839b154c26e8136827b06843ea405b827a073455f809d00b61c542758b56959702cc5e644bf84fa0a7a0edcbb5097e2e9417181da8f97314c59e400d801a1f2a49ec7710ea624f2469c58d11a518be167862e90c31fcc3ea43218cb61aa430e871310c20c845654bcd8062041a5b6c75307da2db2414c38b05f207dc227882916652f1e26d84dd02692f063cd8982955f312c2a785808cb30f4c1e88aaf122d080e5f3820315cd09d623584fc846f196411b8274966316843b9c6b70ee50cde4e78b3083df004405a81ff006607bc62040a9866e02a2254c4a30952183a538ca7102ad2ef61118dc494af17a43e3497b89c6)) (q (ReplayFast.packedGroup 6 0x10244f380b506622d1c1fc882f113e22043e083a707fa1e342d388d307da260c3d181cd123927fe54086b1150d234e70388d293cf02d41988b4707f220bc44f88810f820e9c1fe878d0b4e1bcc36589e7133a27fc1f681cd122927fe7038d410ee1279e1fe83f9105e02d41988b47113e22043e083a70b4e16f44f383ed130624440e6c577181e11d42e681cd00ee21824f3c6f30d96381c24d49c39c0e1dbc5cd849a937f03ec29685350e6a1cc41d28d45130219fc4c140cf819e262a4bcc6ab0b4229f2276c399199d0de63c684ed06f119d63c5855f8ee2156c2af42e38cea0b8c36c49719bbe1dba2afce050f3513b665e824103cb001c0f2871f0abe13b2478c1e5000e363a469c78d0f161dbc2de866b198e2fac35d48898c9e07ec12c479b8ede19ac24d41ed83da08745fa4637923e165c4d744f98b7a234a23ac57702a50aa6365849a847b02ac4c640cf8156033c4c6416b8a921cc2067ca0d019e0ff400a838b016a1e7c225816b0e2e1cf43ac896b0802100c19d8333104e20bc44287ef11020aa426c85311912140c00c8c4b020215b406883790a62040406b8b3f130e08f423a84f90f1d11d62d385bb1a0a01b40378c02855305ac1fe89810e2a0aa20b5c0cf07fa112c3cf80b5071600542778ab50f1a1e2c2d3877909b214c43f580d108ea0b04200896b065614341cc84f90e4e090446681e502d513e6366898888eb0ff406783d50ef20e2c3c685a7002a02d4225853109b21fac06b80d10f3616ec05586370e8a0cec1998503104e20bc5a98019110a22042b6857918f2341427c8b3f08e918de1ac896b108e14340378cbd00d90aa62dc8c9105521e3c31b848e8f3705d435e4799919a05ae04d82fe80ff05ac03f4779956a26023adc65716b9033e067870587fe255a067ca0d0f3e033a35ec16b02e21faa067c96b07aa1d6406786bc8b0302d41fc85310423037451140cf87fa25ac3ac8ab50422033c29889808423101c4ab40cf87fa25ac3ac8ab50f161b34444878d0b4e112c22280fb13a602ac3828581016a033c26c87eb00de0842382c3fd156a1e2c36688890f1a169c22280fb13a6260426c80dd016a1faa35ec44501f6274c1fe8963156a02d46e789a313d2169c35ac827110a212233fc53b1a5d033e3c6878b0b76033a32cc5611499171633a8cb48b5b03443c685a71589160655a895a88db02cc236456399fa13ea19ec33d05022b0a282ccf70c39140e1998cd1142111e605c8478844f0d841b18227044a2ce227fc07510520bc401b440583fe2cca157c4e5001108ee1d28a4a839319fc4b540ab976a030c07d877701560abc0e48539047617141cc8d471a5108ee29c8b2f07321af20e4c2af015607245da80c3091a140c28288fd0b0213fc69089790eee1e6c4ae840501ba319411d859f122d141605585030cba33741574503815607245da80c30a0a23f41c5856312d616b42c0879b0cb20ccc2818635933a26a44ae88f9165a251c41a8205139e055a2d6c39913ca16022b1c8fd0b0234845b685038f3626744ae8503122d141615780ab0a822014580450381ba08ee0cc80ad149102ae055823b176a140c29c8a430b0214e464885911a06052c35a4503815608ec222850316ce25c2281c56315e108ee5da80ab088a08ec4b844ff8cb62f4462c8ad90a0a11dc3a88c64880b1c4c3a787510b5a126a11dc777047613fc3cc85410b22052c4eb869f0c06317427185070c2a1cc20a5c7150e9e1d440a5423b8476150452140ab83922ed4061840512d61d1c1c58015015624a44c2897f078607fc3cd8799130626242a085910e0a261c4e185028c2307fc56744ff8f322aec0558996880b0abc2028bc0881702b44ff44058ea615044eb8cc917460fac27184050d56377a202cbcd0f3224d448e894d033202b441442af802a02ac4bf41c9976a030c202840b12d607241578015015613fc68c89e70ea616446328a3a89ff34644ac42af81862ed4202896b0392102c07d844509fe0e94157895d0f462bac4b142af888a030c07d8bb5080a25ac27f83a50816072400a8635071615045698d2314a20abc4b044ff8392005431a8753068218442c08a4318ca166c2c484ff0eb6126a2c0c7990b0118462a089d70e621ac434f8611145e126a31ac0ab0eee111447889708393102c0e4801501561e6c3cc86ed0ef218d44ae47798a821cd41cc87310cbe258a376c9591a42265a31acd210b031e6c4d641c981f61ddc22281c9002a02ac4bf87530a7213845d18a4b0e620e941a08581137e18d424741c98ea603ec3bb84450f361e643bc80ab12fe260c4c482b30a8216444eb8731194a1bb427181c90bb6019c2e349ff964e0d5a4d9ca67119f1e8c48e46978a5628c42b246858d2e1a14438475b8eb6233a4bdc6a70c3523f64c18533130123b610787fe8c9b193449448cb8f4225723cac7950a11231e1d28b288a0717a428148bb8a8220123eec0250a1d1e5667780c100111c162a08bd08d3314e43ee45818a72138460844eb802a2d0c4658cd083fb009424184b90571069e015800881871ddc22281fd10a2030c5d080c303fa069c222877710a2290c222877710a229445af41a783fa1a640618777088a22ec42881a715a6281c6bf8a43055f0abc301879912c6102c22e8835139e23b20d3c1fd01861ddc22288510f2a) (ReplayFast.packedGroup 6 0x2622226c599179a0c8453e817b087504ee1758a7d12f21a6c24d86e509ce16f42b286cf0f1a04ec21f443b92c61b5c4d143218b3229f45e689790d3610ec24d81ad0b6e361421f86cf14a505ee55a85b9064205ec52982e9087d1126198833312a510ee2cc8a7d12f21a6c24d85b7144e294a190cab50b72276c52985e10dd20c8216ac27f05a90de64ed843f05b637aa19ac4e70b7a1a5a190c4b309a90c0e0bd843e80ef262c03b8a0c84af1d1428141d58b7e1e3203bc1d51c1a13bc0668d21080e107400a89810a6201dc425884d110a273c5f3833b065e25ac3ac84350b5a0de203bcd21019a101c20e8981016a24444c38929060601dc4e78ae7067610140f581f712d62614190894080ef11346908929019a10744c3853109b202d420388870fda203c03b810301a203f4417882d110227c457f8dff08d21d9460e89850cb60cd412e82570432189c28681c8866b07ac0fb8b49128103f65f389f9087501de0c9853109b202d400a85c9015603f40188ac50b4e01dc417882d110227c457f8dff189615343b285b3183a313c44a4077867601dc4b54303816a0064227882912820c0c3f689cf15ce0cec20281eb12d60c844c2430385e60c0c05a853109b2041c0808acb049e036c64d87b3066a17c45a9876309d510ee2778be706760cbc4b5875906f1107632b8a6c880f2cbc29d843a840706f45ba41d583aa080c200c01911960fe436b882702de27ec1e28219023e0eee5e886570d9a190c31f851d17c9080e22280fb0542080c195cb2f0a762a2c1d24327965e32c41d242a1819a34c432f86cd0eb60eec68783270e2608d455b8d4f087d080e4f180190dae1e7c4d141d5941a0736247801901f619fc0bfc9570dae260203bc75900ed033e39580ce80ef1e243c686cf156e273403b416f8f4226720a8cbd10cae1b346d78d2c827310d41b840cf8e8a14c426c80dd06720d8c6468b57106a20044f083ab019e0eb203bc0770b0e280a067c55102de199c0ea85b31126349c62640778f121b2c24d859718c101861998b52808b03443e54019815626341fe80ab09de03ec00a838b016a033c58586f30f1a1afc2d380770a22136429886bd027217240d28c1301ae011404a84ed12d60f0c200833b0666209c417882d16a600645a38d57110a220440e85670ae615a42898a630ee229f433d81cd00c200cc3d18c271245018629887b71936291c6018c690be205fa022c077071602ac1fe80cf16161e342d38015016a04e460980d701ba069429884d90d7a1bcc2af83c1008a25ac200833b066620bc4168b5300322d1c6ab8881103a159c2b9890b14c629f41fa867b039a24ea022c077071602ac1fe80cf16161e342d38015016a04e460980d701ba0694379804500c2054433581ef121614bc44187a30cea20c44b183eb0ed62b9c662893b040a257a0a8c38b01562c2c3c685a7002a02d460980dd034a172427785310ede1db42da83ed0ace156c2d1893b10de322424e889d11061e8c2e68831040621dc2634045874e14c41fe8b0b0f1a169c26c80b5002a1af40a8866b03de242c022893b07d619d20f7c9c905d505461d38b0b0ede16d41f6893b008a242a09cc44b027102563c686f302a219d404a818707d6233407a800716d104e607d84ef00ee14c405583fd019e2c2c3c685a709b20e2c05a80150d7a14443f580d101ae04e40a8896b0786100419d8333104e20bc4168b5300322d1c44287ef110220744f885670a26298c625877114fa19ec0e682a109da24bc4a381ef071e1ab43598c031b4a26b2150c6f30cd636144a08705093507361e18445052e0fdc0a4800d039a0a841518281040a33c20e6c07505f200da0a8c78d0de60d04195850d0cea0e640f283eb06f22da431d8798827301dc1c580b509b2005429880ab07fa033c585878d0b4e1fac06e8956808b02d420e8847108a210c02282030fe620bc3e0815080ef112c09c896b067620b440e882f113e1fbc199840308020f0c0e6835901560ff40678b0b0f1a169c1c584ef01f617142e4853519822c5c03b85670aee15cc3b88a7d0cf61e8c6138407134625142768cc5001a24b45be82f90545101e1fe86f30cd625ac2de849b080e2fba03bc0a90b9a01dc6ee4407880610041e18445052e0fdc2d08a7d18ba081422484068b8b02ac58585c50ef22672382c5950d6e29f22e2c0ab161613e655a8982880f052424e85a1001a2ae453e4139839a033c0558b0b016a0e2c1fe84ef01f60d0433a83c107da1de409c8d8b133a2454276857710de1fb43d18b171346034453f8378827313bc05583fd019e2c2c3bc867507da1e3437985bd080e127409c849a89031e8c4a6440789021e8c1fe80cf039a120427c853501562c2c33a83ed0782101c1ac878d0b4e02d41c5891d0aee02a443787ed113a01fc58b81070b9a039c03b87e910be131a27cc53501562c2c3c685c10b7a19d41f583ed07821bcc05a838b14fe348436786cb09361aac3b6856710de1fb458b80d10a1a171412088cd000e2b82240c0ab07fa033c58587791305111e10281f71352346449741cd888e0734382896a839b033c05583fd1616101c0e68956880f06640d28407182a267427c83ed1385101e55a8480839b0e2c2048407088a033c4df80ab16160ff43bc89e7039a252c4ce41cd8716033c0558b0b080e))))) (q (q (q (ReplayFast.packedGroup 6 0xe1441a81930342273c400833907fe28e40ab80b1014607cc12887f504fe0ea215ec9db09a90a66102815684d71d3463242638f4225920bfc10f02fd093e0ee834a84230a641d5417f8032111407d817f0032093c0ac8211130505664b2879f02b1093e4a7879f02d50846101854119ba2a2c32f865d1c1a27044de82b1136d080e00c897e839b265c59489ac82ff24ac463892e82d7250c4a688bb128d05664ac895d1176258a01cc21113d10066055803900320f444a883d3124211145a78b0b07820af45338b0d136105462df8d4c82770f4437f40ff97d62fbc34d894c807302ac01c8b0b00320f041e983d115a603fc48489b3122d03fe00c8ad307a202ac58583c10ede1dc4703858d154e02ac585801907821dc42c683d10ede2fac24d869b0901033606e8a4880ef197452f403993160f5400c402d807208340164019803208f2022c0d710ae122c5b84019871603344c180cd008a03ec27780190f4201dc2bb8d8d015e02ac4c58b0b1302025426c806112d503f632b841d17a20eec36687330a3a0da43c7401981fa01141ac80cd00ee02bc0cc80191a42322c4c1857701fe113c437884c81ff15dc057886f0a2202bc0cc87ed0f96041c03a8929049e0bcc5738b95105e1f0423a4045819a006427780fb008a03fc0bf813b0f4610ea09dc54917a103fe02280cd015610044c58b0b155a195c5e883bb0d9a2f8c0a882630dca03fc4604045808a03f60668aac808b0334277844501f6011407e83a5199d03f607d80cd09de197c0b54045888a03ec02283a515d6261c00c8957130a25a44944045891e03346458077015e066400c80fd002a01144c1898712ae26142bb833110de2d1c58e884d106a113c03a8226808b02ac585865f13ca03346458077015e05242778cc50276159c2de84e710de14ac3f68044827733142d186a5150212c4135862281fb0334506898a819b01dc057819900320334296873101fa2f445288bb113122614182844f109a273c20240fd819a14c40e680cd0a5a1cd43988531088a03ec1d28d450cfe2602066c0ab00ee02bc0cc801909de03ec09d80fd1a2a03340ac85111c261234585809512d6080c4c48929130a0c140ff83330699080e45f85f5146e19541af864106d2361424d415981fa04ec0ac8a791301056609d80fd1c260336066841c81fb04ec03b80af0332006405584ef01f6080c28884d901fa0564195838f161602544b584070676136428880af033200644988d0b12660b9403083330bd20c9a203c9bb126a26d403087d106e90e3e07e8e12865703f410184d90a2204ec03b80af029202ac277844501f6384c5858095065625aa19dc30515220cea195c0610ace33ac7018a7c82b303f410184d90a2204ec0558077015e066400c84ef01f634640ac898b161602544b58987131226144f585e900c20cec19983278ade15ec413882f13a21f1c3f7884f0e921f2c227885301b60c2417b87d482b3383407ec20309b2144409d80ab00ee02bc27780fb1a42056407e8b0b012a25ac4c38929130a0dd4542806081fb262c09d8d210406136428880fd00ed0566101813b09de196c19386a506be0562193c5111a42136403b898b01fb1fec17880d1110620c407e42f1815e35e2101c13b039b123c203898082f7250435b8afc8277111407d81cd065604ea0acc82b0a0904ee4c0895700321b5a03bc38b00ee04ec1018159122e305446780190a6a0d6405a80ab1616348448388291212299c35688fb0eda24342b3833b066621bc5a988270fda1c1c26d84d9107a21d458b4159840604ec055807716161d7c1bc815912d61e8c0bd894707ea22643b787710b1a2a9a0bdc0190676274442787a3105e2204413883d016a0c0422781930342322c0bd415980ee02ac585813b06f2080c3af84ef01f625ac19384ed02b20cec41788811b1a209c4e8884f0fde20f419980b500320e3c0d28b17198230d42278075089a136406b80db1896361c17882f3124511364a2882912590e3e19d882f11021fbc413883d016a00644a3892f071e20a40c9817a864f0cec41788810fde209c41e833306b202d43af80190a22322c193856716a62cf426d83ad10da2c5c08089ad11f2251c0c981a102f50de61f68ae2864f02ac585877107ea262405a80191a42260c0d28941105224a2101c2031221025621a809485d72dd404285da8407172409d80b5002a02ac03b8b0b0ebe00645e6896b06760ccc413882f107a220410182eb130105ee199817b07560eb413f87d90fee223c5e38aaf16a50bae26c853105d63222101c599156a080c5e142eb989605ec3e383ab075a199c2a787b082f71d243a5873a827701dc00c844501f604ec0bd890b0dae24543d18327122d05fe0bf895c82f705ec166417f8dae26720bdc0ab161600642228599179a29f40bd817e82772444055807716160064222844d027616842c682eb0876126c3658c7b1b5a1e2a175c445003202ac585844d131216342d082eb09361b2c34d8c7b0f1617041bc42eb8b1a16841f689708277111400c807701562c2c22680b50ee20bac1fa896b08920cec413882f13a220f43f78881109e04ec6c6843b198a18d40d28cc1162e30d42278075098e136436b80db195e13fc49d44c78032256c4a2899f01b203541788d8704eb15cc13a413b80ee02ac58584450276) (q (ReplayFast.packedGroup 6 0x642e485410e62201432e805700a60094056891f0f3e026202bc01902b100962c98149088a056c029809f0162028c522850f09ca138c0128057031a262c3cf805f1345015e0af8b1b0bbd014e51c80dd12e50086101805700421504031805300b5018e02b8203004215042968211005a016e4658964805b1b8400c802d015a247c3d0809880b30c6c32f820f11da1aa411c85f90df637f40408069048601da029c203088a350c6b985410032245c1508104805b30542228d43007205bc4d24021888a015c6a18211040600144028021005a35cc021c917015a010a016c0190b920564398865d165209c4136864704d22a2c2e48805088a350c00c80c900b22adc09d805b00a600b4056883508d2247c04c891b1232229c2f488de80b31d646c280630f1a1e2c02980590b76126c369806c819336ac0ab871d0e322d92010c805088a015c6a18211013e00846b98043982a25744ce88fd0071008602b82110406001407d80210192001c021402184061cc4594827104da2a2c22285c9013e201402b8d430422001400c802100c6056409dc9e911aa016a031c0030eb236143c6878b0cb2018c24d828f0cd60ae2031c4970b1e1b64677828b0e3a0efa02dc331001600541fe8ab7045a01bc11389a080871cc432e8b2904e209b407d84450b92027c6a187590032032427283490e3e018c33686710cee1e2c0fe82b907fa141c021856702b227a446d882f01ba1f0448a819902a9015e1018005007a05445fd805b1ae6080c002803d17f60fa418d8165041a015c28d8af9027621a20b2c005040605442a080fb088a00f45fd800907d20d245cb405b8a820fa422280fb135e016c02b813b023e083418d8af910d2146a09dc58b1b75016e1f4803d027600242ce834900b5055e1578daa82a3080c00288050052054440283e9007a1d6459485930e622a2c136827117f6143c012830d057e059415a8c1707621e2a0a8c65d0e6104ee1f4803d17f600241a4865300b5018e66e854115161974300402b80561fd202fc3ff045a20d44e7815706621d1440083ab03a21ebc40b87ab10460eb41c2879f05860a1c185849100be1fd2015c5530aa21452002c92900c605ac00283991a2a346459480fd027600ac15287a3135626a405684471c22364a07ecd21131102563a68a4b09c214e407e8a43091e329451a859b0b120dac24d86cb0de5018e00c816b12563454031894306b203ec68c82310e9a02540a8896a80c700640b5892b07320d6459780630dd908c600c8999000a05ac4958d15132a244c4a183d706b234644c980ad040a0d5c41689f11b3e1bb20f9c47712f505ae002844501f605ac4928907124606641eb81f3125a0e94128873483e70064495844501f608ea0d2c53914862f44247869882d700140b581a5040604ec0f9893b015a09ac2a0823084d71cc4545865d12c2257c6c982051c2107ce135894103e609dc150c19904a109de3988a8b0cba261c158898483e71b843d1899d03e6197466e426b803203ec0e687a3196226420d2c16b000a00643d181a482d7001400c891104ee04ec4a1893b129a05ac402853904d6251213bc95707ae08440d083d7130209ae0568331168a0ab20d0c26b04ee05fc66e81a1135909de32e88e484d7066400c8997131e2014128c331015a03742968cf4842303ec10181cd8a721cc432e8d450d31069648989091216245c2a08cdd1516197448d82b11231068605689e9105e1fbc0cc801901f6069422281a10542041440241a581ba040429688048343123c0d089910d3226720d0ccdd0cfe263a0bfc65f1311026648e865f013104164c88539133902664898cdd122d0016002809912521d341bc896b06b200641cc8d191a4204144a1894d165200aa082ccf30032054459489890f4626a408289aa82a3264c3768995020b08141b38d92813324a4002839913ca35cc0028099073227945948019135e1e7c0e64099800a0e6400c899913ca006456440638f462642002c149003205fc3a68005128624ec491859f05662a74198876d12d619ec1ff8099129206844a280dd045a28e441a8839013e02c405189cf1002229c3f7815703ea1ebc4128151128e06943d18533070a03fc08280750616152c03182c30fea0ea20a8ccdd15d211a457640998032250c3af865d09763374015c7a3128d00161e8895702fe052422280fb0406167c159896b07fe02640028931074a0a645258827125a27ec116400586720ffc2cf874d034200ac0d28005129608b41c288350602273c549400587fe0ce401581a50b921d342cf81a10eda0acc222865f12f21a6c47e849b09c605444c080dd045a0e14066883905da027c3f78adb020a120c017800480571d342cf81a1005607cc1168835139e0a644c241f3933a267c4d1854105622a2c4d0402b888a0c8431a400580060014015834b04ee333465e8601087e29fa0d0c53909c2329204cc74d0eda111407d843304d61a7c24d81a1034a02641d2893514960c041c2892c8133069400a84330e9a1db434f849b09c609ac19c83ff0cba1cc42968539129603741168385019a20d441c82ed013e273c40087ef0fc62b6c08286130c3200bc517827703c60d2c04c85a70a2a1c1c10881568343138c135874d0eda068432e86150fe224ba0d0c54b07fe1cc466e8539135a267418080dd045a) (ReplayFast.packedGroup 6 0x7fc2f4864b0ad229c22d9c8ab0b6517d632f8c28821b0104119810d14dd17166d0807a83ab1d5c0ea42cd9bee171416645dd84820dc20b7c33902dd17366f6845f03822a6a2e2cd53171d17061ce81b708c916fe05c857d16a516e6195871e8b671eec1aa45af870e2bd2130c24504c1109e21381af15a1075654d81d500d916b61c88808867b0cf411845a98082048a114c4f5157a08a406a8c488b430fc43568bff14ca1dba16dc33307920d3a043c78b0f121bd40438189156e0b6c5ba843e8b3b1df4424459781e606140bc8462884f161c22f842700810a2e1f3828a8b1b2e04232458b87b633622c3c39308c2119c1948b808ad311c403a417385fa05ca0e8c3fd03a10e0e0fb83d1076620441c1456586562e3418d83b11c120e6c1d184cd17ee10ea2afc269114a364a242c3c906a90d961bf8c98858f0e7c227407584460dfc198801506ca11740b88ac7090a0b1c03a85dc858b088c2f4837f0662005405a89fd166a18c45c580dd01b2209c416848911620b5c43282c5090a00cc3db4551855208e40d78b2a8303001c146803d0301153e14b86b884630f34118454d86fe27a22a0c32b0762187a29dc3db0bfd14ae1f9859f153e318c3ba451b815a332a28cc5390985144e05683df13d1130e26185268a1b1b3c216878e8a072cf43b344ff8e121c3c468410585fa0412161c625058513b63128c0885c7189417140cd8c4a0332113c227130d0eee1dd898689d727fc4c344e795b2261a11bc237130d09e613c8986899b33e44c344c796b2261a262ca8d130d12ee5f1898681db03b44c344b58d92261a16ec62505b912ae4e58986809f013c4c344a79762261a252c6250e4d125e5ea8986891f34b44c344838db6261a240c8bf130d11f653f8986889f33cc4c3444d9a9e261a223cd31130d10ee6498986883b327c4c3440b981a261a203cb5b130d101657b8986846b08d44c344018c72261a1f5c6d5130d0f5e3688986877f17f44c343b18caa261a1d4c625095509063128240871f189436c42438c4a090a1c2c645130d0de6321898686d718fc4c343698c82261a1b3c63d130d0d7e3668986869b1894300433b8bf6261a195c5f5130d0c9e312848e8643195c4c3431b946e261a18ac39f0e690c3621287590f190bb621282ec86170e1c69e4307873e2d42180c33107a602e45a942f587922b32179c4b509a90246048803685db1d643c542eb873a0f9c11c846106461082172c6930f7622ac50f42cd8eb21e2c3c682cd16d20edc1da83490cb10b3600383470cb20ee2161c2e90dbd0afe1ef857d10dd0ad61f888c2855b273c14742a988ce118418e8420854f07dc54742a58ea60f9c3b842a1852e0e9c1f5893c851f0ccc1e5834e84db0f9414781bb1aa61084136428f88c2119c194842085170e7411c407b953601ea13bc65b119109c617e81f8814b27ec4ef87b30f5e04ac052426d862a117a135c46708c210a45bb426184c20012123c6390cc101fe0cd840a806f158458d401181ba02d4198801510f6220c4fd88310f8608b41b283530206040403f82cf048e0044039803684d3005419987470f8d09460fb82fd06aa2964151423b885603a46eb423988ce117c0e0842084631d1c1d68ac3025204ac5ed4121964625fa00ec01d0241089e32b86cd1bb108461f88a66821304240478ca883fb11241a741e7973a11f20e8c2190789073617e8b8a8343191c39841998d2a0a8c253860e827b08ac239885b101504be17c801901fa20b44f882d7104e22c44e883c7040a0ccc00a85e90c960c646c9860b005231f41008259094a00cc110821d0f4e11cc42a883f10b2207c41086c70c5a12243de813d193616bc201812f02ed064e38a87510e9e231424d417383ee09620afc5e90446057a0b7c7450f8d05ae05682ac82cb1474246415f8e2220ec1b2415b87720a9c1df41598d3214e465941578cbe2c520a8c5f90ffd051e18382f5148d04ee2d48518823f27b43b8410583ee0cc41bf822317122b9207ec333040a0f1c1a740cd919a1c9c28640c98156266c00c8904813314e4246407786aa22a43868b8680c7125424c86ba80bf1d4c3b8405b8a72340a02cc2fd1111015e3a98751028d014e1ff8c76808705e407a402d89ca138c0a3402b82e62032014c1ff04b9009600381e70cb20efa010c4cd0d4e1bea002c777003203ec0028021004a24ac3478907033200a449a8a4107d625ac056802b098a1d342c885410e0a275c351849b0b6e36141758ca080570064495844501f624941d2873514960ffc29680cd125900a63a687770d5a29f44eb8cfb0b36126c3658c7b0de606242e18095034900961018029004a0e6459482cc804b0014010802904061ddc347844501f60734012890f00561e8c021402b8e9a150438289d70d661a8c5e58ba2804b1d3401240298042001407e877704061a3c222874d004a243c07d81cd0052258c48e89a3034206640568533007100a63bb86ad0cbe0c6c53e8cfb0dea166c154402587d628fc2da40219252080c0108399165227946e983991652279408f4021804a00a4012805b000a009402c821111fa2014222802102b611244b58297005a05244c583ff002a00643a287a1020a26a406e822d147220d441c80b10146273c40087e300be0d3c1d6819303ea00aa012c02112d608441018005052e))) (q (q (ReplayFast.packedGroup 6 0x26344b5855f131102f602785e909b20e5c1a280e9047629bc54b811d131a01044b580bd024609a4488854710f614ba013c04f172226040768397004e083408e894101d62ddc2fa89891b2608dc4568d910e6a2204488852f0a8d08de4a0898b009e17a41cb86491b261e44452898d116210ac2e0845f0c620fea08ec39714de010408e417f86661212086c0ed072e097c01d8b8106ed03b6086836d072e03b40918547046e0434135839704e62e04229803b02fe09ea139c27306db0dbc119836c86df043413583970b1a2ddc2298d5e86db03ac1b78adf00d908de11b879713190436189810c846f08dc54a842b15bd09ce11b8b0284cf155c2e14237872e03b411b8273021a0db42324265878e2c7a11bcd6104ce30a2076c0ed04ca3582076c3970871013e076823701da0e5c027803b04de12d420e404f94ba013a2c6c39704e610e6086803b0b1910de15787948363070c0d8806c87ef0a5c1fb430385d20c0a0dac75907d202f465b8ab7086e10e40da8702892b125426485e10312171a05fc5430b2202fa28ac4df01c21452189c3130081190e0e2846480e7040403981028c831eec14e411f856a047a31fc015168118f62c8876c8c77014c46a8ace866b1d5c5c183348c730c6c10783a48c6b2eb4291caa90a4518c66da8c5b179118963658c7b0b760c420dec1bd00d9172e32d885c8b0316543b6447f96ee1192208c12b025a2762202c65b14550c4618886f6880706cc0e3806c87330ddc1a182408267346c5e240718e8a285a009c5470e7100360ff838902ba17241998827105a20f416b881d13e200a414f82a31aaa0664009827f001a01c42018c2f02660eb21a9c3df00710aa61f182a908be071c210434f90c6225a12ec47310b221aa118cbf7069506a600a833306a2209c4fd8c670b962cb42c08a25082201ce03981a8841f101426341f98c36187423481eb08fe13f20a5c75f0e261cf43a9874f0ea22c2c0a5825d03d633a4055896b03f2083c446865d093625bc49f861b0e660ccc24e83c708d212dc1bd839907461cc43ba834f12aa23cc29683f7104e20bc20a889b016a052441e888101b20eac1d68aff09fa0a0c26d8bc717721ec20fcc1f9029625fa0fccb0b015625b40fc83f115ae33a45828b0b0ea21d3c11842a7874217fa118c98909361e5c2ca41f98e9e1d4412e849b0a9a33a43898231034e186c31883b10cb6191c585875312d633a412e81eb0e2e366c49481f907420e544c488f51282255c17e82a683f31cd40fc89890c4a23d20fcc333016a0e341a98827105e20b44fd883d0fde0b5c4a08911131205cc10c821d03f108c6494823112810d565c68aa9098d08c612e81d9039e2c2c3a9896b066600543a787510936127467481eb0e7a1c5c1e386311b36244405c8355104e20bc41689fb107a1fbc44082d70c7218d447a81f9072a255c57a841513be319c5c683ab1ace14b4141812d032e291a0fcc31b15d61cd43998af5131214b4323895705fa065c1b881f9046118d619983a106362bac57a86348c730dec1c6873511ea2c442a3852f130108c61fe82308c6b02ac58886390a8e28f46ab897c8c632c2c310c0ab12d9184e0ec82408a9b000c00382128817071c5c042a786721054111838717c1097612e87510e9e1c4c527849a84bb052c4bf87130ed2187432d86470c4211a420583c10c621d4c4b58333161602ac3a6871712da24a44c483f307e224444a080b9054e07dc17e88f506aa0e34413882d171620f416b8219044609740fc895700660e54589861288b7116c2f242a781720f0419982a70e6a18e41bd854d11aa2bd2153c0b9078221442a3863507e20a9c4f9463994d21cd41d089548c6b14b460585468c631d443a787130936197457d462d921602e44ac462792262f9c474458780d62f3a0a5c74f0ea211dc2c38b0b0cb6052c3cb89888297164445a814a8c4b1e5c2a345878ea21d3c3898c5f0c35109e21385868bb713242c785da810b177c04285da8c4716543ba46198b221dc2309c3cd06790b1632582c480230e04008415f8e52057a2dfc72917ad0b960fb82e480730e0401c412f871204ba1bec3df0b7d0c061be830083e712540f94257802a095a086c39d02190b3621282cc884f0e4c213461186fa2c3a0b5c38102d504ee391813a8b030e042c0426181f60982135c39104d508b61c0822c85330f4414c45c9871218421fcc38107f1079e1d381e68b4717242d145498b921522269c5c909a513462e484d08b8717242e145e38bc6260a2f0c5e11305177e2ef89828bb7176c4c145e58bca260a0e1c1c31305071e0e38982835b06b44c141b18362260a0d9c1b3130516162c289828b07160c4c145d78bae260a0e2c1c51305174e2e989828a6f14dc4c1453d8a7a260a2eac5d5130517662ec89828997132c4c144cf899e260a2e8c5d1130516ee2dd89828b6f16dc4c144c98992260a2c7c58f130516562ca89828b27164c4c141b98372260a0dec1bd130516662cc89828b9f173c4c145438a86260a2c8c5911305151e2a38982837f06fc4c14601971e37dc6a942b3856625aa2ffcb07130517f640881728bf70f6c50a409981321cc22fcc32f06661c7c3ae896a895704fc6e440839486331432d8a2880af015c036808302c5123e255848e8aa30f8c2a84569853a20b416b882713f6) (ReplayFast.packedGroup 6 0xfbe5aa894087d334d44a043e3852e32d21c7cc2d12810dbe64b894086c72cac4a0435b97fe250218fcbf112810c7614b8b68862f0a5c576430f8f8a2502186cb0512810bee3fe894080ab01544a042ef861e2502175c6a312810b9e14b86ba851b0a344a042d587ea2502168c31712810ae615c894085931adc4a04215852e085215bc2b712810a2e14b83fa84f31ab44a04275863a2502127c3ef128109361f48940849700cc17d41bd91620b441778221037a0b52124c82713f618fa095c2e9071d02863a88de2811b0cfc09580a109be023444585168397178c2ef84b109a905d60a581ca824b0bac145402b82ea00aa091cb2b191d023e1f882310bfa250203ac123011e0492007c2230d4207fc45b88311076204c59b800f00e908c61e083f1143e2502109c04108c9065e057819709ee312c2b78a4683b71adc1f8831f03b62ffa105c3f1023d0036345800c83430b9c12041959702117a09dc3390f8d041e1e38290820705cc40789cf076503963548940807324444c080ad033600e2059c0b3180e30d42368a468117166c53e40518b0a126a00dc31f07c6118a005c08b01ca0684111801b171a14b4301813b0016039412682490496087c59a882f0fde06545fc87bd11721e5c328401b827626141258249166a20b44f8882f11021fbc04580e5049a087c4bf8535186a041c0818275032a2fe40cd80d5148e1f5469d85eb0f9a11c4306801b0d06014209dc08b01ca092412581a102762cd20d0c0b512fd04ee41787ef01ca093412581a10a5a2aa451981028017002c4c6408b8016191c472898d0c8e3394277820b088a039411182490496191c10c848d06d21c4c38d832b1c1e1b84398852d13020374045813b0f2626dc164827906de134a09dc24d0446086c185848b0dba2192045c331049a092c06e813b11161f0c69f808a8417002c0d1c62113190396005864701ca25b405589050317214439840e58c8e232447a40a387fa10546db845e8017002c22282230432191c223832b06d20d6412280a28163082c4a040a3813218e2005c2230c8e0864223832b06d60fac1b486030492092c1ac8245046225b43998b8d01320e842968255098e0594290830d12d61d1414783cb104e20bc4fd883d0fde002c3c188f50662005441e89fb049a092412582230436087c03f8c671222354c045835b01aa0eb4093818b00da01bc3ea87f3026a12442a985f30f8d022e126824b0206068c05880a28017088c10c864706560da45c68165061a25ac12283590132131c28881190662005412a852d06d60fac12682490496086c10f871f00f61e3403783fd06c60eb41d5808b02da1f543ec8d3b0fe61ee43f4800b01ca125c03f81dd026a084c2488297050d08c64b682230c8e0864195836b07ae0d64122898b0e9a13ac24d832b0eae1ccc1b48099171a21e42ac851d18e61e3421284510ee208c4001854d092d08c612782308ab30264263424f8eae15642ad871f084a093a2f7c3db1aad111e12283590432088c4c2864f0777262422383bb0919175e1df800889a705ac0568ab284870ccc1e48d56810325fc2ba898a80d31be46fc84d3186601a40408a990485170624d85950c6d16e62f786688b5716ac4f745198672105456140e781ce1f943f485f1043a218c635420f9a4a0c6c1cd820e866b32ac19a84e1146a146434c841d012e19bc23b4399873231d2132c78f04ca1e2a2dac31f128102162db8583010a2dd43c645a987c625020d7c5670bbd061e03381af030e007211cc6ef0471163634e86248ac316d44a0452b87820fc4148894089070fc44a042d38bd211ac38042c992ea264c4db852b123106f6169862e83131b2c0c48c7a835b052c2cc82c8832706b40de4057890625fc4b6859f12820fcc152805719d61dd44b5867b078e0ccc4c2805b052228644c4405b92520c644c24057953e1d443a7859f07e61dd40c980c70182002402b849b091a12e402d448386f625fc53a8561048a120c6c0456191ea25b449483811b22255a241c37b149612341f98a9f0e66167c3ba8aa107e6064c06080c70b3e33ac656805700110a4e6bf8a071b05064e2cf877503262a7a02bc59f153e1c543ba874f0ea2126c25c85070d56130438b871319d60a945b082c70906085439785610526161c0f482d900ad1586233845f1ad6354a189c2050c1d0bae18982ea830715840c185c28abf138429b8508881310241b1425b8b321dc20c4c78b0312170a07fc6190eea1c543a78b930a0d005e07f8774801f003c00b825a8a1b037431f450b837e119a25ac14b0b711216230845f03662b42229c50d0806178221cc7810b762dea051c0a31a7510a6111863e883b292c29c84e1072a142a1cbc4bb06420264247436f87821dc21b6c4af0bc90cf645a8caa852b0e5413dcbc51a361cca139c58915a909be19c833c84d710ac539878f04cb1d5c2e1425f8806119211dc5d708c908de29886931b4d083629780b9151d08262c9879483b30a54297411d825a04a452341138a8e29a2086c7a1134903b63c3819e81d30f4c1e883d5122225044c5859f16f102f62148d5e809f0ccc1324027809e009c504404f81da09bc08681130e6d009e1cb802701de14fc53785a8804f009c68c8984804f260426c80ed009e0e5c2f48027017a00240ec82090fb62f244a085f50856)) (q (ReplayFast.packedGroup 6 0x23d2034c01101da25b2007c64b001d008607e8a43130a00840088069048a01e41d280d1019a10d44b5896d0eee01ec09788f480f700444b6806900f203440668021048a0e9421e843512d62dd426780fd01da0dd433d837b09620c4403d8787010a176c24d40fd802201e407e896c81a301a4122802106420a1412a848e819b033403c801112da034407ec8b501db080c47a40d194862612066cba900f201a4010837b002225b403d84f90f161e342db85bb01990096012834c819b1b3c03684cf00d2192c0ff85e9004200441228079074a0dec4b688f5093600644bf88b501d2163c39885e51ab61b9c0c984d709ca022c0a280f5131603340e4407b8c9607fc2f487150d5e1d5c47a849b003225fc45a858f1ab501e62a38285148600841cd80fb00d20dec008896d12ae26140ff864b0c76003c4b586bf0eb21e243c585b707fa2adc4b481c3099e0f441e983d50bca12c42e0406980420dec008896d000a18cc4944043822e1792010c73502fa00444b682030a8e23d2008c0110e9a11143bb8021008601e44c5404380221d5c3aa84450936255c61584c9072a10ac6558d1b04760592010c02106b200443ac896b0eae1d5450c874d1252126c4c5837f0796010c47a8069130a0b7441389fb116201ec1908223056a28cc31f407b80222864494874d13161d644b583cb0eaa1d5c24d806905ba0d641bf804311ea1cc442e88e50a5a26044bf84d9016a3012034c4c900221c4c32d86a70c3610e425b845280430d64008875912d61d5c3aa8a190e9a1c4c494849b13160dfc24e83cb008623d4010897f072e0694111898101ba18fc41a89cf05ba196c0f9404380221d644b5874d13160f2c1998a19074212ec1138aeb00b6084c4c286930b6900862ba83cb06fe005429a80b507f2330c4378071105e136c41a87ed0cf622044ef8c6717f237d452384690d02379c4c2401180d200443758329185217146d081d5064a16d41af86cb1252126c4c08957044600841bd845902160b34703883503ee25ac156898a804301a4220801194360914034835f0d7e00440108aeb130a01ec4c0804312ae088c35088b701a220ec47a83870a19034603480ed0425010e2158213008501ee575806906be0eec15c8956804301a41af8327048a1b2c6d0837b072a0e844ab88f5044603f419a807b077625fc32d811f104e27ec31f80d106ba008424d411f816a0fe459a83c103d607dc20240fd80d20d7c1ca895704460e8447a837b0022091435f8da10eee26040858835106e20e44e787df0fde1a840b589851222290c3008d530a9225ac041898b04f62bcc1b7401180d20d7c35f8da108060a544ab8baf044603f45758a430cb6172c1bd83a10a5a22d44c088f5066225fc08580dd016a20dc4fe8ce300221f7c0f58253141628b207ec06906be3684201829512ae088c12286bf130a0eec3508981116e20ec085825f07fa109407e896a82170dec1d0850d11e901a66d082ed14e61e2c4b583fd085e2a6c568895700d20ce426786f90dee196c32f83210cf6261449480fd06f62bbc5dd883481fb0c3c49440698f1610bc5688a7301fa24a41cf865f00d212ea07eca730f1610bc5688957048a03f408583bb04d503f61768a730f1610bc56883fd12d636844ab837f08ba20d44e7830f08a203f432d8ad70dea262c07281f7051d03f63c58da105da25ac1fe842f15a229cc4ab830f08a2117441a89cf06fe089c47a8245130a0eec16280fd04f625fc08f898a861f117441a89cf06fe2bac4c2829d01fa0f241878910844f10bc56883fd074212ec1a985cd12ae24a457583c104c9059622987850ba61192085ca43044e0d7c1cc816502161e22220c6eb0e650eee58888f508820dec4c28359034a25fc05a86e112522cdc1628827044e0d7c1dd89fb04320a141e2816518fd11061ac81a512fe261425d83a991ea24a4162c1ff05890e661af83211bf10d4e1d084bb0cbe0ea2132c8ff05b9084e1d082130c8601ac3678b1104c90b7614e898484270e84109427b8eee111403c835907fa10944b5826b079624a41bf896908ba20d44e783b303fa07ac4c28a9b15d61144202426b891a089a099c0ad06a503c624c84d480f325b43af8957072a13dc4c6807904d6010c3678c29008204ca03ccc29064210ac1ca807918ea0ddc1cc8717197501e6614839501e22b445e28d6505ba1b3c37388911aa601e413d42dd872a110428f873484f710ac1ca827b05730b7439a427b8e2e1d641b8828b094a184c15c404388560e54246826b044e1b3c0038399008609ea1ccc42b0731001e00383450bb913de4b685f512ad13563aa818884d710ac541826a890f1e744c443358a720cd2169c47105a50ad65d686a118021afc24387890e2a18d214bc74f056905d60ba89408247048c4a041db83b62502105c20b1281006e00d89408147028c4a040ff852e03fa031c29700c5015e14b8056835b06b44a0411f823e2502188c311128106d60da8940898f1dcc4a044b18b1a2502154c2a9128110362068940880b10144a044ab852e161a24bc55112810b3614b82cc830306044a0415b82b62502248c4ab1281122e3e9894088f716844a04447852e153215ac2b512810a86150894082a305444a04211842225021fdca8912810fd63158940807b00f44a043f188f625020a1c2970285) (ReplayFast.packedGroup 6 0x260402284d901290116022809582fa25fa022c0450bd2020404a801d12da09b44b5800f03be016c4c6873f000623d405a833319a237ca022c081012a00744b6826d12d6260400781df00b6263400188f506421ce4472852d12fe136405a83331b622d8c413882f0af215b44428269110217ac2f68a6310e221ac23880450f69025600e896d0b6a093c28540819222260400781df00b6263439f800311ea12ec04a88b512fe020402d82f110f613642f487c701360f8411b409b803a25b42da82a9081d025600e896d0976016c007898d000623d41838739195624a4323865b12ae0e1c4c280dd012a16d405182a9173a25a204ac5e90d26325450088a513f61dec196405b8e6a016c04a8957000612ec040801d12da22d44bf8a1907510256040805b131612ec2f4800f131a000c00e896d195634840be8aa9125225fc4c0821709b225ac04a809b122207fc134882702fd026e0df83f30b3202842428df1092a126a04ac05b02fa25fc00180b511e9016e02d808195d6261202dc05b13ca24a202dc00311ea09143018021003a25b404085111496262c25d8095122209b41f980a112d60e340458333078e016c33d8d9b19cd025625d8721003a25b44bf80af0aee066c325853503fe0e34162808b18620cdc2c583db08e222cc3f6882f0152146c3e080e702da11d2040c01d12da12ec00a80031316260404580811222015c2778ce112ae1524655408b881a084414b87510107076c24d4081815a2604299864b0bd20e340ff86030b160f6c413882f105a01fc03c87ef11020b5c4f880310066085c28d852f183a182c4b580db0d2a11cc0de88590f65000e00780810006196c0c5408184ee000e0ab800280d31a4423585791a96183201fc0e3081100463c98020800700945918985004a25fc58883a10976000c008800f066224a41bf898d1302136401f896b04da125c2f78910807f10543a385be8007000c012401d801e08f2001c54700220d6400783a1038a1ce419080690c86119c5918003099e110c2f185e504da0f9c2ab89d50b4a0b0c5d240038742151c39c80690c860714040801106b200740018b1101f1000e001803f00e900460088547004a0e84183873900d2190c04180110a8e00941d081c5060e1ce403486430102003c26785e30bca155c58885c681072e044ab408180ce061400e4069838a2b4437881870bc5009600781a2802300440128957004e24a2012c011001e25b4055896712720e6c4f24011802225ac01080ab12da0e8401282df07ce08e43994025804202ac4b6801112d637ec20f83a1152e03ac5688465022232aa010c00f13190046008800f024225b40558967140e266a008c333001e26344c28957015607fc52d896d1302109c00883c107e608344884011917a2632007c08b125200444b680690e9a025404089850106003c01280fb0ad200940108a6912ad02561e083d113e900860088069011635ec49480250e9a067c0418081130a003c27780fb004225b429f829b01e2026c4b5840d07a215a44ab839b0129026e1218375122219ec4bc8cdf14f902566da834102721b3c0f28240810700941428e09004a12ec19083a3091d0206034801112da0084007865b004a13bc1078d2515d60dec1cd8a430a7e02044b580830e9a0fd404a895b0486242a04ac021001e00946928aeb06f6290c29f808112d600444b6865b09de083c1cd80830e9a0fd404a809d00a502564968243120d020e07880950162020c3a6809a816307dc31d409b98ca2a8c1fb897919bd02564ad87a104862594485874d13923192040c021004a290c29f80f115d60e6c1bd8d25001e00444b68081124a256c04a81f70f4225940f7890b03b211e204ac02515d60e6c0408021002225b41fd8262810300945218aeb06f6003c277820f0cb60084008896d012a088c0748087010206d404d83c5013b20d44e786111221026e1a48003010e0094521853f15d6046c08a8021002225b41fe8dcf01361c6404e814110e6170a04dc0e50eb20094521853f0cb6003c277871f0c36141404d84af02b61bea043c0b102a10206008865b0eb225b40108025001e290c575837b01d2039404383fb0a7e03c429680cd0e3600241f8849b021a13643ac84ef033e02043c3830109222442074c3310f420a6c4c585ef154603461f68910819b196c0728a13034e186a04ac025148614fc575837b1a4a003c32d8021002225b44968095066217bc48387a1126e0fb4551409587f6020a045c1570049003e012897f0a8a290c4c2802512fe28141bd8545050a281c59080fb002225b44ab80e91252003c4b486bf07fa0ffc6e6878a81071e8449b407b844a0874492407992ae26144c080dd0446092414e4025804a01a60108011021e25b2012c8f5002225b403c896b16da01a43bb8083011633ec33d84e3093201ec1e0874d04c20e5c1c58095086a0d0417f80250f1902564ab833100b5022e034809517da022a04ac07912d601a43a680210d9606246da81a480f701a43a68aa50ede381c2c48dde80f300444b680ed00f2025403c8d21002225b447a838b004203c4045801112da0e5c3bb808300f5022e3bb8cfb0116126a03dc3c3066619ec02d4079874e1d34008896d0eee01a404181a5091a274c03c835f064211f4226839706f208d421f40798786255c1ff8265000a)))) (q (q (ReplayFast.packedGroup 6 0x2a9208dc15302aa011c208411580062aaa088c3ff06c1043e1268910821b127c250860e82172eb44c64109815a14ea006c3050786193c00641038a5e0a6a080c7b3148e1ebc141833f075d03f627185430b06142207cc167122103de27a88d505e903c6488824f02c103b60f0867881d7000c70740e9848a19344c440e7998e18f2072c39f08fd028e1d583ad050e04b405140e382f204242af80f681b717ac341860881b302bc62340cd8756359c13f811c81971c5c3b640c9924e006449540bb816a14c426c84ff16a502ce1f6825a8163262449b8d9f126102a63c88078814b02ac49340a389262062050c3a1092d02760dc891080eb121c4e04039852e00e40288770807700ec03a82aa8137088c0408102812b0b44241846681230dec2ff408b886e2442043c7310c2a09ca041c24f122102061e883db019901e6001898880e7164c488406b8122178202dc3df0afa02e42d9404b85fa07dc0254057835a244201ec1bf122100e62ca84c6805f25ac0ff82da804b0d8c23140218e92228a00ec2e90361006e001848680232e1c494400f8d6a0fe2001c025001e26340018011003600742cf835a8037006c3c98003002213bc222805713150076035898a8007244400e839512ae0044001803d003a286c00d837b00b600bc0108980805f000c02d8011007a00741cf848d0cb60e5400d832b171a10ec296808707b600e2001c0031221008606e816b106610a2001c01d072a255c0088003003a0e540ac89851436006c00188f5015a2cdc41787ef02d62602008c02f12220044010807305be262a039c011131600841f286ab0d36028424d40118022006a010c05b12d6006c00e8395143625fc017895700f200541bd80b50a6a01cc1fc8827105e27ec41e87ef1102277c6338bf9186a1f543db87f318d2008420a8abd075a035409a4073803a25ac1e383cb001e0e54001837b0036286c4bf802f00f2255c039808113160a5c05080828103003c001801d06f6006c1ca8a1b12fe00bc03c895712421d1c20a808103ce0f1c045408191d214d405a80150c4e236c413882f01aa03644fd883d0fde22044ef83ad17f230d4430813480e700541e0807311d2248431380b50a6a1054413882f11b627ec41e87ef1102035406c89df09ea2fe461a8d8717b215cc236407387820fcc127807315e6209c41e89fb0dfa274446e882f11021fbc00a80b50a6a319c5fc87b7010227145ef8519050602ca040cc350aea1a1428140798662255a017c01b001e25dc017898a80e73664482402f800623d400e80031ae225fc00d837b00e600bc4b5824300f100be039801b033625fc29a8003003a05240658d710aee286c1cf837b074e10341f3805f05be08545be83db0a7612f419b807f015220bc2d187ed005e00c43e088810a96050c0808c3f02a600240b68137039e1eb203cc01b033614d42bb8a1b003a00541cf839506f625ac22483c918ae01845a6886f104e20bc383870b006200cc3f687c10202054c6438079011620f45be82810756075c10d82cf172901e60528c4280e7006c0cd897f0a6a00740018d710aee286c1bd800f0c06196c0ba86a5154607dc1ed853b05be116419b807f03f2209c417896b0dea1fb4018803306562dac3e08881048604041608153190e31045ca8bd917e901ae3c9801a807b14e4521401b807a196c47280db010200740128395014600f432d809b10ba02744c585b501ca1bd437d805b06f6003c4bf83e9016a179c2fb8b6b14860b0c035852d0bb2006c091896b1222095c15f84d9106a269c2d7895a807b028c494898500e62aa402d8025007a25fc00e839512ae0b141424073814624a4007805b010200740128395007a25fc1bd8015016a26044c684d90a6211144c281ff12ae022c59a833101ba0c2c4c58827105e02ec4fe803306fa27ec3f7821f18da106c039403d814624a4001801d004a0e54058808108f605644c588b500b60dec0078985131a255c4c080790e7e0cc406e83cb07be057c4b5891109ae00f41044081801e068c064801d072a020402d8003064e025406d898512ae2604162869912fd036e0518928812b028c494801d072a032404a851113160204222805b06f601e44c2895707b60b14066c0571221032600782851552263404a8321091a139c4c080c913160f041e383db12d6017c2c285c0819302c44bf801d00b60dec051808116fa2b9c4178881104e27ec05a8321072a025426c8c890ace262c152896b04d2179c1b4821909ea255a04ac09507ba016c00e837b014602045be80b1001e000c064896d12fe2b9c4138885072a0c8442e898d07ba26044ab859d0dad02c645a8284812b0254051c01d0006003c32f839f12da23940644095803a003c04a83950345025604083dd00b600741bd8003012a25fc0ac8079125102565be83dd15ce20b449489f113ba2612040c01d0cb602044b68395073e026c04e898b07ba025204ec65b010225b400e814b15461a9463284590df61754521409b91ca0d5204ac01d010225b41cf809512510206001800f0102032204ac65b10ba016c00e837b072a26044ab80dd0766088c12440818cb6239202dc00311e9011605a838103510076007898d00b61e4c211800f131a000c47a805b003a25b44c0808104da25ac1e58045130a196c39c8c2b116a105436b897e808b) (q (ReplayFast.packedGroup 6 0xc144c2864f0dc20064119800d023a07fc07080ef1616186405f863d0cf6071440d80690292018c218821504fa04dc04f80c50126162c41682d713e209646c982190bae07a40044137823a0c14585863d0cf607fc32781c5103601a4151884f0b22150c28784691502355424d88af0cd620c40b3835707fa053a034cb0b0c7a19ec2a1806905d60b244b5849b066609cc234813e81df281c4b240e1930a07fc08e83050c9e150c14e8331105a0b5c40e89f104b2086407082150d160a7c60c813f04fa179c23480ef018a262c2c885070e3a07a415740ef8c9e047419880e10d1604fc23485430a1e16444c540e18662193c08e854313162c2c31e867b05d60b2409f81a7093501a60a088030c3100a605387d6803325b44bf8029003223d2014c96d071225fc4b68029025a25b4006898501d601e409b882d05ae14f408583051a22086403480ef0a4a1c745584069826e20b416b83051a2208644f8853d1316038400e8d930b2a16140d2849a805325b44bf8985001a01a4014413783fe11e2014c54712da00344c280eb130204dc08981ff08f220b416b82f90052096440e882713f6047400c807912ae1a2c198803f043e04fc5f98a6b0f6504de4b6800d130a03ac08981ff08f220b416b80e183fe04744c5807912ae2c2c182813704b208640d280870b0a048c150816d02d60c0c2ef406992fe000c3cf89a3047202e42be84d903fe11e4417888109f60f6441689f113a2237403487c1104e27ec4188015066200fc0e4805b11c2298400587430e820f1431f8871089603843fc8b6e839318143b08710803b2c2c08581c30bbe00740b5418b825a249a006c00d01a325b404ec00511e90036119809d0316000c0068937161626e42a381130bca1dc43b680d109660b9c33582bd02cd00364b682330316261411d80791316003458581c912d508ee4dc898a831708cc0c541a5828606920c5c98b161626e40c587708473044c4b1423781d624a2119c12d12d9009e0a88391004e06cc201823314de0dc45d983450376042c07a4213828216a41088213044908d61cf817c82f300f415d817908c1089e15d8179076d062604183950311015604181850742119c230815b06c500b60398055099600b465342258576045e0b5846302c20d8a021c4b90966010c2874051900615841508e0505d6014207ecb0b0b2218f417582c9093603f409181170bbd077e58581de81870d1c061421d95ba117a109c1550805084615d8166841f0d8c2334209837a118a101c22302e5080615d816a836326e40d841f9824606ea0edc48b081607ca0cac33917be31b40af81da830f061c2334189891606240c38363032907ce22f846105de100a0f7c1c719d907ae19181bc83cf018c0cc41e5806e058a0f0c16d0b9e1cd207fc0030b2203fa0efc76f0ee238141758d750935076e1fe816680bb283c15b802300b907660a8816683af042c0b540ed82be050c076838483ab054423241cf8fba03e20e4c0d10ee104e620a813908de03320e2c9d111522efa0e1c10b02d906fe1028b7e837b056c0ac806c837705440b541b987c60c741b541b7877e2e7a0dac39d030a119a0d8c72d0ee906b61a083e7077106ae2708537021614920d4c2a512d9015602a8162827f07fc5608d54821f07fc32040c3821e0a34061813f0779069e234827281ff22d407f41a58676057c0b68385021612320d1c3730a3e05aa095c16d025605aa0cfc10b0a4505260a483f6833305242d1419382920a2a02ec14900b9058e0b1891083170b5448841898356244202ac0551221031e0638910830f06ec4884185836e24420c0c59f122105e61f2891081830304488413f827e24420b6c789131905ae3c6898c82cf1e2c4c641658f1e26320b0c5bb1319057e1eb898c82b710bc4c64159885a26320abc5bd131905561f5898c82a310ac4c641458eae26320a1c755131905063ac898c819b0f34066413d8e161c0209cc3cd04dd026e1bf809a808b006402240ff99d603fa09bc0190ad1035e1c084d2811b035c0464071879601c209ac3dd05c904be2988da6823f078c47841078666041a088c3810a25042619c8110807f1cac01f404b87b6012a07dc38d0211039e1bf842881870d1c0c040bd8e561452059c393017901f603e82f2810f126c0bd8580810b0e8c2ff405782fa22d422d4053825e001447a800300a60dec55585fe80a7349449480850aca0454089807900ae209c4fd89570706014c1fd896a80af02144bf8005018626343a68057066211241fd89c7016618b202bc11d06a22cc405c8056810b0014061898d022a1d3431e88b5010e039a002c44501f600641c5897f015626340028245025e1d3408a863d023e10cc34f80850935047e4c2812f0156263408f838b000a00644bf8135105a04242e482b3122104d622280fb071602ac4c68005048a0454097801912fe05f41d28359116a1cc4323874d0c7a19ec08f82f903ee047416b881d13e2080412c8431033213746aa81f1059604f2097c12d131502163ab8084825b000c70641238b6e263208fc01912fe03ec3a6811f015633ec13c88f5071602ac4c68005023e11145558245010b22d40be80850749047e08f849b0592166c3b6411f85d6045431e411d9ade0f0c1e883c112d61d4c08e82eb0edd047611e83d3122235bc4e48d6f0782) (ReplayFast.packedGroup 6 0x120c3b8816b02c2174401240398cd60b9a009c985000a004400982bb12d6008401c83cd11ea2c2c228861902b20ff41bd8003089217ec3b788271c0a018c4fd82e70cd6070c0268291034a047c11f403988a22c2c01c403b9c0a126a009cb0b08a226e43b840119316004400289850076004a013c46108be06cc433401380060e7c0098151004e06ec332816508ca050c2764013873e108c03c8687046a000c009816502d61cf40a08143058e021439a896b09da14b41e58465031a00f447a8981025e04cc4ac4013837a004c339839f00b5004e15d839f037a07bc009819300f60e7c2118050802701ec1cf81bd03de108c0418013130101ee1cf81bd00b7071c211805a80770044002816116ee00ec1c8802703a900ee01d8011000a058403d403b807619cc0028093130a00ec008809d00270aec4b583fd046a027c4ac8013040a235459d409f879e033c4ab409d82162602049c005057625ac3a281bd0076042c008898501260dec0f783c1010636541c08079046a2564343812e8127001401d810b00222614028c981057625ac3a281bd038e0ff403c8235073e0f2c34381ef01061124028812f106a2cb44ac403b82c20044002803b00f703942e9831480770014008810b02c201ec0de88f5038e151c1ce803a80f7054401380e480b723d42a3803a80a30f2c3a289cf1002236450883ad0ece027c093814d0ace03c2026c963165a268a022c68b03f607140ae884110360eac0258283019900b60a1815f02cd004e1fe82bb1b462cb2008c98b130a001400988e50c8e05f41bd833d000600441ef802d015a011449288a1022220bc4e887c111ba01440df804c80a326140028013002200b419e8045124a044441689f1104e27ec41883310006228400a88e50c8e05f41bd88b5164613bc2b385710afe014449680dd0c7e129c2f480b100f6181c103825d0f4e1d0426f871080a3042c0d580e30bbd01361ef800300e21d9c4b5873d057616a400e8213042206341718153024e0ed2022c005005a02b41ef898511ca191c0be837b067a13bc22281ff06ae20b416b89f1008a1a4c18b813518fa128c2b88957009a09c412e4045800a0cf44ab8985000a00b40228078809b07fc1ef810f0c121e942b8857f0bd6214c473402d800a2c8c47a40138026262a010c2a70009004e0088013130a1a4c102802d125608dc02d40138022262c0018005130a0f7c028802112562494450857d01720544610839503e624b42d4896b06661d144708013025e2e9a010c3df000607fc026838d015a0d5c41788810042258c4cb8c210afa32244d1404d800601344c4806983fe193c343805a80a30f7c0018005130a0cc4016892b114215f405c801311d60e0405d8071125a25ac08581410401004e05c857d0006262400a83a10142004c4b586470e8a238453081f5040e235c46e88b110fe22a455f84a7027a295a022c37f07be0a7441389fb105a27c40ff80150c9e1a1c6cf8b7f186e12a4109857112d6214c4ef8c670faa051c0198cda805b000c4c48985004307fc327868700b625fa008c98500420814008800500060cf40be88e50a9e0dec3238045124a25944b183dd0d2600b417e81c5065e112440d8141097e089a022c005002223940be837b0042000c2a789850662011449b898907ba0a4425340458662262c016c03d00e622d42ef812302160584472864702fa0dec2f2833d07ba1a4c09f831908d2141c24687190e2a03b424d84cb037a01b400cc15502cd0046494897f003200844c5838d0006261410283dd15ce20b44f889850d2608144c4802d0e1a004200cc0190089013647b811312b1011647a811312ad00664c580190702000c1988021005b261411b898912fe081450e882d13e21a4c1ee81bf0952036c18982d7016a15b423889290f52092c0268250803300844c589850006001401e823711ea0e842a38b1102f2004c4b58cad12fe129c34983dd066200541bf83b3021e04fc41385670ada15e423884f109e622140b785df1302006463c40218042001401e808300e622d400e85df0bca05841b1802d0411008600280210312255a010c0210006262c4c48005007a020c1ac801d12d62edc4c28687008a042c1e58985046e01444958aa9035e043a028c0b500e2159c55485de808b001401e8083003a25ac1e58043930201144bf403f845a1b5c41a892b139e0a72010c8f500aa001200ec141044900662d380bc800b0014068400d810a23d2002c085130a0064493800d003a24dc5858003131200842c8863d000a23ac2a1817d02260a4c021892505ce0ac414c866b104e059c0d289fb03a1008600689850032032447580031312249c0898547124a1cc415884a6803b00640c5400d8032249c03c800511d6151c006897f02fa1e7c07e8936801b0064493800511d6151c08e8985002a01e400680b9025a24dc58581131afe249439889e90662191c413882f105a20c4458888113e201444b58a39003a06740c8803f0bd21b1433187e7170a1c44010874b148e15ec55f403f8a8e129c398401d800a23ac0898925017204744f4882713f60054585805112d604244e8884f105a27c441787c11162151c3988647066201e453d86e306120bdc25385e91b3a01ec303820708d60b4c3e780210ace15bc00e8a47007e24b200cc96d013a25b41c4807912da))) (q (q (ReplayFast.packedGroup 6 0x1dd2013c005015608d44b640258b22017a00cc07900271e44002400d80f200143c8800d000a02ac4b68013003222d46558956803326140068005015625b40098079004e0bf4345898b12fe255c00c8395022623d465580fb084614b4413882f042e22044b580d901a5003600684ef0026009c4c58025003100360098027131625fc00c80b90019009e00280790f220014055896d00f226140158b23002622d447a8cab131603fc00c83e7015a25ac02782c7124a2edc1988005015625b44c2807901fe14ac013402b8056004c4c58005015625b403c8985003224a44bf8957058e02e42d6806a805726141028005015625b403c868b002600aa00cc005015625b403c86e1007a26e439681b1054a1dc43a7801905cd00ae198892912fe021416388f51b3a0e0405a8a7680531e5c002401990fa0062012c3db130a01e432782fd03f61a2c1bf83b3066200340e2813f105a02dc053881b05ae012c63787a6801b261403c868b03f60f6c17e802510360a8c023829f17e6012c420864f000a0dfc1d983311716057409f8827105a087c10d89fb05ae27c45a58c7d001a0a2440b88190f721f243d780650926106401a80df0262063c0158176804b274403b400f930a17a400286c306721d1c392883d1162238c00783ad164a1dfc26d812909120d3c2d84019898200e2005c3950015004e00280118f2e01e2007c7470275003600281391309002e1cf8924800b0134002898b001a003c585820a800b262c012800d001e0044016897f001a003c2418b0b00520064007898503fe35c4006848316160014009867b05921dc40cc855702d60ff415d896b089205fc413882d13f620f44f88957079207fc00a837f078a277c005821b027e18240ae846b0bd6028a014c005001a003c2418b0b0006004c16482eb00521dc2016c02d004d00660a8838f037600641ca821c805300a40cc402d89062c2c03c86e100260bac3b8803b0053155c0954025801a003c2418b0b07420094009803f02f61dc42ab816d02d605540ad8041041d009604a83ef038206f2008c98b001a003c04181de801b001402d802d002200341c688f4801b2c2c02883db005a2614102800d000a01e434582fd0c9e071440d804b17e60a8c14f8047004a25ac017833305020a0c13f8827105a0b5c4f88059170e1c2c03680450822185c1158171100e00a43d540119616003c0018051005a09140068005130a0e845918b110e6a1ccc008823714420f9c4b5833300de0dfc03a895902a207640dd840101660dc42e1826700c6032a03ac3db040a08344c0406f86662c2c1ed8205002a08c4413882f105a2214440881d13e2040c4cb88150d160bf4036808f170e2fcc0f8829f0596185c38585ab00890096007800316160f9c012821080db1a2c10283db076620b44f88b870e160b5c02c821f0c9e31f417e8c6f104e0cc40e2881b0546011c0258bf310820574022841107fa104c0b581010b4e15ac2aa405180a2016c0024051805a0914006800f000a261458580030e5a004c3b880251c0a19ec0c081d9042205b40b382e712d6345c1fe815b037a099c0378b11046e01441c686c080a311240018205002a07f409f8827105a27ec16b805111ee265c4ac827118d9014623888f5032a255a026c01b000900b6007800d004f0b1c494400d804e003c0028985001a00b40268d9306ca22bc4098051071a041c02c896b04322f2400d896480a3006c481402d801a009c0078005130a2c2c01680511b2622bc41880fb11e9014600183db0c9617a448080fb033602b4413882f105a1f044f88c7d183219ec34a82df0eda25ac2b381ed023500b6585800f001a091401389850e5a000c00980250cf6076410881670892345c0168319176e23ba006c00500a200344c2805100f2364c4578831001e000c01388eb040a2c2c03a80250e5a0f9c036407583b208445db8d1703f90146002805100b7006c4c54051804e003c4c280510006262402d88f50b5a01b6056806b809e25aa02dcd93115e20c402bc8f512ae02b41c087be80a3003c585872d00060e7c012816702b606f45bb8186809b000c03a403f801e000c01f4027800a01e43ce898b00f21b84007803f001e01e40138985024a25ac02780b90242003a013c6e1000a009c3ce898a804f003c013803f995a2322016c3fd0576345c4b44027830a0e74396846103d606d2009cb0b0edd0046702876f03ce1dc2007c96d022a0012006c003045d001600280110026003c0068985004e1cb405683e712d6120c0018989009e113a006c00d001d009e0f781bd004d003e00280111616003c0dd816103b200fc0eb8013054e008400182470e6500861b88d1306ed003e0028011005a008447a8b0b007e120c007816a807f00140a883fd005a0f04009898502fa108c15388f5130200fc4ab402d80260044002802d004f2c2c0138166805b004c00281bd038e119c0168274807326e407c806b02c500b6009801100062c2c3b8802503c1004e002839f000a0e540094025805a1dba009c0111616004c012816a805b381401c4025824600940088b0b0026008447a8167009a003e4ab800500220f9c4c2872d12d60f045858167024605842d381d7000601440168155093601b42ca84cb00ae2604007897e80a302b40278988809b1dc42ca879a804b00440028b0b0026) (ReplayFast.packedGroup 6 0x25aa005c049001a06ec24d85cf00261db2004c00900060a9c0038045002a006447a898b176e02b402780170a76209c4ab898113f6002a00cc04500060a9c00a80071252002447a8957130200bc06e8019104d00560048003054e00441938aa90216067c294871509d2075c0ad80f2800700745918017002a004400181510036001c4c5898112fe012402781bb07b607dc0c1820d035a103a00ec009000632ac00a854909de005c2968c290c8e0e5400d8007008a01e447a898b1302365c056804f042e020429d81f712d6209c417882d00fe07b43f782d7006200cc28d802302e50056001801b002a01244c54015801200446558151072a01140dd81d90346147c0124003802a2c8c00b80030036001c4c58957130225fc027833106fe17ba00ac0170006006c003898b009e23d40fb83db12ae035c4c0400380362c4400a8017001201e400180e9000e35c402288f51316255c6cb804f0662088c00f4017808a24a2003c04500f2007400b8029000e00ac4c540078012005c1538027007a0074008804500060e540a881d50956008416c8007048203d41a18372805700243268929006a255a013c009002e00f40088003064e2c44554810b033e30840e5852909d2019c07940178036005c4c5401d809e262c015801100aa06240418027007a00b400e896b079623d402189568057009c00188b5005500b6004801100060c9c554810b033e072c29484e904ea165a013c04f00b500560048011064e14e465f84e1083a055c01380510059004600a83a1002217fa015c03d010601cc2ef85e500fa03e40b180c1018e00dc045802b018500664fd80e6802b0024008801500f223d401c803b12fe02d401f83951852006465586471b2e24a42968aa905fa07dc3c8898113161364014821707b603ec4b58827105a274419981ed0b72018413482d7171615bc2bd862904e202344ec403f8012004447a803900f2255c1c08791131600a402b882d05ae01143268203125100ee004807909de0cf445a8957062a193449487910136262a01cc079009e1e444c54035820a0022017c8f50222255a012c3770686068200bc0490e5a1dc43b78d75002d008e1108c9a803f07dc0e6400f801e05042d482fa8017037407340098002002c02c8047009200d4001803b008a01041bd83950e62013402780390a5a009401f84d10232126c029804b0bf201741ed8d710aee0d44417888109fa11a4017844703ba00241a581b90046007c15283e70aba0ed4210845708aa022202ec059006a012401c800b004a126c3968d750ee1016602c80351852000202cc00b0002016c163804c80a7002c4bf400d809200342c04029809226e43f0400f8806003a013c527012e130a007c141057616a408b400b8002002c02480350076011400787310132133421d8369005206da005c0010016003e01a8c288017000401a803b00a61cc404c82c7099a0d9c21d83690016003c014866b03c6009c0a2840680a700d445e88e4800300044b640518286009a000c0530001013e0ba8000809b0d54000404b896a0002024c14b0001011e2b28000808b223400040418636000201fc4c5000100ee1958000807313ac000403587620002017c541000100b64fb8000805705a400040298a020002013c477000100962408000803334640004017998e0002009c69f0001003e30f8000801b1ac4000400b8c3a0002002c14503f10006001898900520014000897e800b0014055896d001a002c007801916e6004c241898a801f0244005c005015625b415380050006002c3c889888017003400280ab12da002c4c58083137200940d8400b800a02a40068005015625b4005898b03521d4c16f858505d6021a005c98512d6002c007806900f1003e4b5800b130a23d40ff802f07920ccc413882f105a20f43f787c1110227c4007898b01d604fc30481f108d61c2c2f58017004e0014055896d001a120c1c78956804f2614238846b015e00143a380ab12da00340c684030582028c20b819709e610440a9400f801a0014055896d0cf6262c24187750c46161414b849a80172614005857d017201c43438078801700144c280ab12da003447a80af0792315c413882f105a27ec41e888113e2009c4c58003131200ac2b38c89001603dc28c82cb03a600b40078229040e11c42b1402d930a1a2433e80168017120c005838f012a249200bc333079200143a3800d082a03dc28c82cb002d00ae006800501560c7c4b64027801a0014055896d0792315c413883d0366100c0e383631316120c01385850b2a00ac0bd805c80570014055896d001a120c13e82e10a32002c0f94027800a02ac4b6800d063e262a012c2eb0592320a007c005082a003a000c0050c422c8c000401783a6028a009c39503b5000603c8013001a000c00b833d116a00040398083007a073c01585e50bbe031c0608715001201f406181e4802f27042418016800323d4056802701d62614006802d166e0cc4413882d106227ec41e89f1004a00044b5402d92ca120c2c8802c800326140ff8c37079200143a3838d002a003420a8abd09ea14644ef80d504360004051868908de12a40868049095900b64b2830d17ba05ea012c00d0b5200944c5402b8a0e0db465340178b222f7400b4027800a009c0528027001a00ac00c89368057120c2c88bdd02f6)) (q (ReplayFast.packedGroup 1 0x1c00880091956000c002800b1315001e00383df00220024655852d00060a9c19e8d711842011403c88f51302365c4bf84d90afa02ec030868d001e) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478545 : (runProg 6 (evenMask 217) (s2478545,get4 s2478545 0) p2478545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  intro h36 h58 h64 h90 h100 h122 h123 h124
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3915 u36 36) u100 100)
  have u67 := (R (R Z3916 u36 36) u100 100)
  have u26 := (R (R (R Z4022 u36 36) u90 90) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u39 := (R (R Z4103 u36 36) u100 100)
  have u103 := (R (R Z4104 u36 36) u100 100)
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3463,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z880,Z1555,(R Z2537 u97 97)⟩,⟨⟨(R u71 Z367 71),Z3713,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1028,(R (R Z1760 u97 97) u100 100),Z2758⟩,⟨⟨Z569,Z3956,Z569,Z569⟩,Z1197,Z2145,(R u57 Z2921 57)⟩,⟨⟨(R u71 Z745 71),(R (R Z4106 u36 36) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u26 Z1397 26),Z2353,Z3251⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3536,(R u65 Z66 65),(R u65 Z66 65)⟩,Z924,Z1581,(R Z2592 u122 122)⟩,⟨⟨Z441,Z3763,Z441,Z441⟩,Z1100,(R u37 Z1908 37),Z2786⟩,⟨⟨Z595,Z3979,Z595,Z595⟩,Z1224,Z2205,(R u57 Z3010 57)⟩,⟨⟨Z775,Z4142,Z775,Z775⟩,(R u124 Z1439 124),Z2375,(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z3593,(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,(R Z966 u67 67),Z1604,(R Z2644 u123 123)⟩,⟨⟨Z473,Z3818,Z473,Z473⟩,Z1129,(R u101 Z1941 101),Z2807⟩,⟨⟨Z637,(R (R Z4005 u36 36) u100 100),Z637,Z637⟩,(R u121 Z1274 121),(R u124 Z2261 124),(R u57 Z3110 57)⟩,⟨⟨Z801,Z4163,Z801,Z801⟩,Z1500,Z2427,Z3337⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3645,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1000,(R Z1655 u128 128),(R Z2696 u100 100)⟩,⟨⟨Z509,Z3878,Z509,Z509⟩,(R u71 Z1169 71),(R u121 Z2093 121),Z2859⟩,⟨⟨Z701,Z4045,Z701,Z701⟩,Z1363,(R u101 Z2317 101),(R u64 Z3160 64)⟩,⟨(R u65 Z849 65),Z1520,(R Z2485 u128 128),Z3408⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3501,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z891,Z1559,(R Z2563 u58 58)⟩,⟨⟨Z386,Z3722,Z386,Z386⟩,(R Z1049 u5 5),(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),Z2765⟩,⟨⟨Z573,Z3961,Z573,Z573⟩,Z1202,(R Z2166 u122 122),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z751 71),(R (R Z4110 u36 36) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u26 Z1405 26),Z2361,(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3564,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z940 u3 3),Z1585,Z2610⟩,⟨⟨(R u26 Z450 26),Z3778,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1106,(R u37 Z1913 37),Z2792⟩,⟨⟨Z602,(R (R Z3987 u36 36) u100 100),Z602,Z602⟩,Z1228,(R Z2221 u123 123),(R u57 Z3014 57)⟩,⟨⟨Z782,Z4147,Z782,Z782⟩,Z1468,Z2388,Z3318⟩⟩,⟨⟨⟨Z265,Z3613,Z265,Z265⟩,Z974,(R u64 Z1615 64),Z2648⟩,⟨⟨(R Z487 u90 90),Z3833,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u7 Z1139 7),Z2051,Z2833⟩,⟨⟨Z652,Z4011,Z652,Z652⟩,(R u121 Z1280 121),(R Z2271 u100 100),(R u57 Z3123 57)⟩,⟨Z805,(R u26 Z1506 26),Z2435,Z3353⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3663,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1005,Z1712,Z2722⟩,⟨⟨Z522,Z3939,Z522,Z522⟩,(R u71 Z1175 71),(R u121 Z2106 121),Z2888⟩,⟨⟨(R u7 Z707 7),Z4050,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1372,Z2330,Z3193⟩,⟨Z859,Z1534,(R u57 Z2490 57),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3512,(R u1 Z38 1),(R u1 Z38 1)⟩,Z909,Z1564,Z2568⟩,⟨⟨(R u65 Z418 65),Z3749,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1072 u69 69),(R u37 Z1885 37),Z2770⟩,⟨⟨Z579,(R (R Z3968 u36 36) u100 100),Z579,Z579⟩,Z1212,Z2170,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z761,Z4133,Z761,Z761⟩,Z1425,Z2367,(R u64 Z3266 64)⟩⟩,⟨⟨⟨Z155,Z3570,Z155,Z155⟩,Z947,Z1590,Z2618⟩,⟨⟨(R u26 Z454 26),Z3784,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1115,(R u101 Z1933 101),Z2796⟩,⟨⟨Z612,Z3993,Z612,Z612⟩,(R u57 (R u26 Z1239 26) 57),Z2227,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z791,Z4152,Z791,Z791⟩,Z1487,(R Z2404 u39 39),Z3324⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3619,(R Z271 u5 5),(R Z271 u5 5)⟩,Z983,Z1633,(R (R Z2668 u36 36) u60 60)⟩,⟨⟨Z493,Z3861,Z493,Z493⟩,(R u7 Z1148 7),(R (R Z2058 u100 100) u103 103),Z2843⟩,⟨⟨Z673,Z4016,Z673,Z673⟩,(R (R u26 Z1311 26) u58 58),(R u37 Z2291 37),(R u121 Z3137 121)⟩,⟨(R u1 Z817 1),(R u26 Z1511 26),Z2465,Z3380⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3670,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1014,Z1732,(R u101 Z2738 101)⟩,⟨⟨Z538,Z3944,Z538,Z538⟩,Z1184,Z2122,Z2904⟩,⟨⟨(R u7 Z722 7),Z4071,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1389 u123 123),Z2339,(R (R Z3207 u122 122) u128 128)⟩,⟨Z868,Z1541,(R u57 Z2503 57),Z3439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3524,(R u1 Z45 1),(R u1 Z45 1)⟩,Z917,Z1571,Z2586⟩,⟨⟨(R u65 Z430 65),Z3756,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1077,(R u101 Z1901 101),Z2777⟩,⟨⟨Z586,Z3974,Z586,Z586⟩,Z1220,Z2195,(R u121 Z2942 121)⟩,⟨⟨Z770,Z4138,Z770,Z770⟩,(R u124 Z1429 124),Z2371,(R u64 Z3273 64)⟩⟩,⟨⟨⟨Z179,Z3578,Z179,Z179⟩,Z956,Z1595,Z2627⟩,⟨⟨(R u26 Z459 26),Z3793,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1125,(R u101 Z1937 101),Z2801⟩,⟨⟨Z628,Z3998,Z628,Z628⟩,(R u57 Z1248 57),(R u124 Z2252 124),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨⟨Z797,Z4157,Z797,Z797⟩,Z1496,Z2414,Z3331⟩⟩,⟨⟨⟨Z292,Z3635,Z292,Z292⟩,Z992,Z1643,(R u124 Z2682 124)⟩,⟨⟨Z499,Z3874,Z499,Z499⟩,(R u71 Z1161 71),(R u57 Z2067 57),(R Z2855 u103 103)⟩,⟨⟨Z682,Z4041,Z682,Z682⟩,Z1341,(R u101 Z2307 101),(R u121 Z3144 121)⟩,⟨(R u65 Z840 65),Z1516,Z2479,Z3386⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3692,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1021,Z1756,Z2748⟩,⟨⟨(R Z545 u67 67),Z3952,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1193,(R Z2141 u58 58),(R Z2910 u128 128)⟩,⟨⟨(R u71 Z736 71),Z4075,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1393 u123 123),Z2346,(R u64 Z3218 64)⟩,⟨Z876,(R Z1549 u90 90),(R u121 Z2523 121),Z3449⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3469,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u26 Z881 26),Z1556,Z2541⟩,⟨⟨(R u71 Z368 71),Z3715,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1032,(R (R Z1761 u97 97) u100 100),Z2760⟩,⟨⟨Z570,Z3958,Z570,Z570⟩,Z1199,Z2148,(R u57 Z2922 57)⟩,⟨⟨(R u71 Z746 71),(R (R Z4107 u36 36) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1399,Z2356,Z3252⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3546,(R u65 Z67 65),(R u65 Z67 65)⟩,Z926,Z1582,(R Z2593 u122 122)⟩,⟨⟨(R u26 Z443 26),Z3767,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1102,(R u37 Z1910 37),Z2788⟩,⟨⟨Z597,Z3980,Z597,Z597⟩,Z1225,(R Z2217 u123 123),(R u57 Z3011 57)⟩,⟨⟨Z776,Z4143,Z776,Z776⟩,(R u124 Z1440 124),Z2377,(R u64 Z3284 64)⟩⟩,⟨⟨⟨Z247,Z3608,Z247,Z247⟩,(R Z969 u67 67),Z1605,(R Z2645 u123 123)⟩,⟨⟨Z479,Z3823,Z479,Z479⟩,(R u7 Z1132 7),Z1957,Z2811⟩,⟨⟨Z644,Z4008,Z644,Z644⟩,(R u121 Z1276 121),Z2262,(R u57 Z3111 57)⟩,⟨⟨Z802,Z4164,Z802,Z802⟩,(R u26 Z1501 26),(R Z2430 u103 103),Z3339⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3647,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1001,(R Z1656 u128 128),Z2700⟩,⟨⟨Z512,Z3880,Z512,Z512⟩,(R u71 Z1171 71),(R u121 Z2096 121),(R u64 Z2874 64)⟩,⟨⟨Z702,Z4046,Z702,Z702⟩,Z1364,(R u101 Z2320 101),(R u64 Z3161 64)⟩,⟨(R u65 Z851 65),Z1528,(R Z2486 u128 128),Z3410⟩⟩⟩,⟨⟨⟨⟨Z35,Z3505,Z35,Z35⟩,Z897,Z1560,(R Z2565 u58 58)⟩,⟨⟨(R u1 Z398 1),Z3724,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1051,(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),Z2766⟩,⟨⟨Z576,Z3963,Z576,Z576⟩,Z1205,(R Z2167 u122 122),(R u57 Z2926 57)⟩,⟨⟨Z754,(R (R Z4112 u36 36) u100 100),Z754,Z754⟩,(R u26 Z1406 26),Z2362,(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3566,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z943 u3 3),Z1586,Z2612⟩,⟨⟨Z451,Z3780,Z451,Z451⟩,Z1107,(R u37 Z1915 37),Z2793⟩,⟨⟨Z605,Z3990,Z605,Z605⟩,Z1231,(R Z2222 u123 123),(R u57 Z3015 57)⟩,⟨⟨Z787,Z4148,Z787,Z787⟩,Z1469,Z2389,Z3319⟩⟩,⟨⟨⟨Z267,Z3614,Z267,Z267⟩,Z979,(R u64 Z1616 64),Z2651⟩,⟨⟨(R Z489 u90 90),Z3841,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u7 Z1141 7),Z2052,Z2834⟩,⟨⟨Z653,Z4012,Z653,Z653⟩,(R Z1282 u90 90),Z2276,(R u57 Z3124 57)⟩,⟨Z806,(R u26 Z1507 26),Z2439,Z3372⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3665,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1007,Z1729,(R u101 Z2729 101)⟩,⟨⟨Z525,Z3940,Z525,Z525⟩,Z1177,(R u121 Z2109 121),Z2892⟩,⟨⟨(R u7 Z713 7),(R (R Z4053 u36 36) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1373,Z2333,Z3204⟩,⟨Z864,Z1535,(R u57 Z2493 57),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3515,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z911 u90 90),Z1565,Z2573⟩,⟨⟨(R u65 Z421 65),Z3752,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1073 u69 69),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2771⟩,⟨⟨Z581,Z3971,Z581,Z581⟩,Z1213,Z2191,(R u121 Z2939 121)⟩,⟨⟨Z764,Z4134,Z764,Z764⟩,Z1426,Z2368,(R u64 Z3267 64)⟩⟩,⟨⟨⟨Z158,Z3572,Z158,Z158⟩,Z948,Z1591,Z2621⟩,⟨⟨Z455,Z3786,Z455,Z455⟩,Z1121,(R u101 Z1934 101),Z2797⟩,⟨⟨Z615,Z3994,Z615,Z615⟩,(R u57 (R u26 Z1242 26) 57),Z2230,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z794,Z4153,Z794,Z794⟩,Z1489,(R Z2406 u39 39),Z3325⟩⟩,⟨⟨⟨Z285,Z3620,Z285,Z285⟩,Z986,Z1634,Z2674⟩,⟨⟨Z494,Z3866,Z494,Z494⟩,(R u7 Z1149 7),(R (R Z2059 u100 100) u103 103),Z2847⟩,⟨⟨Z675,Z4034,Z675,Z675⟩,(R (R u26 Z1312 26) u58 58),(R u37 Z2294 37),(R u121 Z3138 121)⟩,⟨(R u1 Z823 1),(R u26 Z1512 26),Z2468,Z3382⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3679,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1017,(R (R Z1734 u33 33) u36 36),(R u101 Z2740 101)⟩,⟨⟨(R Z540 u67 67),Z3945,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1187,Z2128,(R Z2906 u128 128)⟩,⟨⟨(R u7 Z723 7),Z4072,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1390 u123 123),Z2340,(R Z3209 u122 122)⟩,⟨(R u26 Z869 26),Z1542,(R Z2511 u33 33),Z3443⟩⟩⟩,⟨⟨⟨⟨Z61,Z3530,Z61,Z61⟩,Z919,Z1572,(R Z2588 u122 122)⟩,⟨⟨(R u65 Z431 65),Z3757,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1080,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2781⟩,⟨⟨Z588,Z3975,Z588,Z588⟩,Z1221,Z2198,(R u121 Z2943 121)⟩,⟨⟨Z771,Z4139,Z771,Z771⟩,(R u124 Z1430 124),Z2372,(R u64 Z3274 64)⟩⟩,⟨⟨⟨Z184,Z3579,Z184,Z184⟩,Z958,Z1597,Z2633⟩,⟨⟨(R u26 Z460 26),Z3801,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1126,(R u101 Z1938 101),Z2802⟩,⟨⟨Z629,Z4000,Z629,Z629⟩,(R u57 Z1251 57),(R u124 Z2255 124),(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨⟨Z798,Z4158,Z798,Z798⟩,Z1497,Z2418,Z3333⟩⟩,⟨⟨⟨Z293,Z3639,Z293,Z293⟩,Z994,Z1644,(R u124 Z2684 124)⟩,⟨⟨Z500,Z3875,Z500,Z500⟩,(R u71 Z1163 71),(R u57 Z2070 57),(R Z2856 u103 103)⟩,⟨⟨Z685,Z4042,Z685,Z685⟩,Z1358,(R u101 Z2310 101),(R u121 Z3149 121)⟩,⟨(R u65 Z843 65),(R u26 Z1517 26),(R Z2482 u128 128),Z3388⟩⟩,⟨⟨⟨(R u71 Z363 71),Z3707,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1022,Z1757,Z2753⟩,⟨⟨Z546,Z3953,Z546,Z546⟩,Z1194,(R Z2142 u58 58),(R Z2911 u128 128)⟩,⟨⟨(R u71 Z739 71),Z4077,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1394,Z2347,(R u64 Z3220 64)⟩,⟨Z877,(R Z1551 u90 90),(R u121 Z2525 121),Z3454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3477,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u26 Z882 26),Z1557,Z2547⟩,⟨⟨(R u71 Z369 71),Z3716,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1041,(R (R Z1762 u97 97) u100 100),Z2762⟩,⟨⟨Z571,Z3959,Z571,Z571⟩,Z1200,Z2154,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z748 71),(R (R Z4108 u36 36) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1400,Z2358,Z3253⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3547,(R u65 Z68 65),(R u65 Z68 65)⟩,Z932,Z1583,Z2594⟩,⟨⟨Z444,Z3775,Z444,Z444⟩,Z1103,(R u37 Z1911 37),Z2790⟩,⟨⟨Z598,Z3982,Z598,Z598⟩,Z1226,(R Z2219 u123 123),(R u57 Z3012 57)⟩,⟨⟨Z777,Z4145,Z777,Z777⟩,(R Z1441 u90 90),Z2380,(R u64 (R Z3289 u60 60) 64)⟩⟩,⟨⟨⟨Z261,Z3609,Z261,Z261⟩,Z970,Z1606,(R Z2646 u123 123)⟩,⟨⟨Z481,Z3829,Z481,Z481⟩,(R u7 Z1135 7),(R (R Z2033 u36 36) u39 39),Z2813⟩,⟨⟨(R Z647 u69 69),Z4009,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u121 Z1277 121),(R u124 Z2265 124),(R u57 Z3112 57)⟩,⟨⟨Z803,Z4167,Z803,Z803⟩,Z1504,(R Z2432 u103 103),Z3341⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3651,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1002,(R Z1657 u128 128),(R u37 Z2710 37)⟩,⟨⟨(R Z515 u3 3),Z3881,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u71 Z1172 71),(R u121 Z2100 121),Z2882⟩,⟨⟨Z703,Z4048,Z703,Z703⟩,Z1365,Z2325,(R u64 Z3172 64)⟩,⟨(R u65 Z853 65),Z1529,(R Z2487 u128 128),Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3508,(R u1 Z36 1),(R u1 Z36 1)⟩,Z902,Z1562,(R Z2566 u58 58)⟩,⟨⟨Z410,Z3733,Z410,Z410⟩,Z1054,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z2768⟩,⟨⟨Z577,Z3964,Z577,Z577⟩,Z1209,(R Z2168 u122 122),(R u57 Z2927 57)⟩,⟨⟨Z758,(R (R Z4113 u36 36) u100 100),Z758,Z758⟩,(R u26 Z1408 26),Z2365,(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨⟨Z87,Z3568,Z87,Z87⟩,Z944,Z1588,Z2615⟩,⟨⟨(R u26 Z452 26),Z3782,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1109,Z1931,Z2794⟩,⟨⟨Z609,Z3991,Z609,Z609⟩,Z1233,Z2223,(R Z3024 u60 60)⟩,⟨⟨Z788,Z4149,Z788,Z788⟩,Z1470,Z2394,Z3321⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3615,(R Z269 u5 5),(R Z269 u5 5)⟩,Z980,(R u64 Z1626 64),Z2654⟩,⟨⟨(R Z490 u90 90),Z3854,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u7 Z1143 7),Z2053,Z2837⟩,⟨⟨Z659,Z4013,Z659,Z659⟩,(R u26 Z1309 26),(R u37 Z2278 37),(R u121 Z3132 121)⟩,⟨Z809,Z1508,Z2457,Z3373⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3666,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1011,Z1730,(R u101 Z2732 101)⟩,⟨⟨Z526,Z3941,Z526,Z526⟩,Z1182,(R Z2112 u97 97),Z2897⟩,⟨⟨(R u7 Z716 7),(R (R Z4067 u36 36) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1378,Z2335,(R (R Z3205 u122 122) u128 128)⟩,⟨Z865,Z1536,(R u57 Z2497 57),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3519,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z912 u90 90),Z1566,Z2579⟩,⟨⟨(R u65 Z424 65),Z3753,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1075 u69 69),(R u101 Z1891 101),Z2772⟩,⟨⟨Z582,Z3972,Z582,Z582⟩,Z1217,Z2193,(R u121 Z2940 121)⟩,⟨⟨Z765,Z4135,Z765,Z765⟩,(R u124 Z1427 124),Z2369,(R u64 Z3268 64)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z3574,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,Z950,Z1592,Z2623⟩,⟨⟨(R u26 Z456 26),Z3789,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1123,(R u101 Z1935 101),Z2798⟩,⟨⟨(R Z621 u5 5),Z3995,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u57 (R u26 Z1244 26) 57),Z2236,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z795,Z4154,Z795,Z795⟩,Z1494,Z2409,Z3327⟩⟩,⟨⟨⟨Z287,Z3632,Z287,Z287⟩,Z989,Z1637,(R u124 Z2675 124)⟩,⟨⟨Z496,Z3868,Z496,Z496⟩,Z1151,(R (R Z2060 u100 100) u103 103),Z2850⟩,⟨⟨Z678,Z4035,Z678,Z678⟩,(R (R u26 Z1313 26) u58 58),Z2299,(R u121 Z3142 121)⟩,⟨(R u1 Z830 1),(R u26 Z1513 26),Z2472,Z3384⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3690,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1018,(R (R Z1735 u33 33) u36 36),(R u101 Z2742 101)⟩,⟨⟨(R Z541 u67 67),(R (R Z3948 u36 36) u100 100),(R Z541 u67 67),(R Z541 u67 67)⟩,Z1189,Z2135,(R Z2907 u128 128)⟩,⟨⟨(R u7 Z725 7),Z4073,(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1391 u123 123),Z2341,(R (R Z3210 u122 122) u128 128)⟩,⟨(R u26 Z873 26),Z1546,(R u121 Z2516 121),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3531,(R u65 Z63 65),(R u65 Z63 65)⟩,Z921,Z1579,(R Z2589 u122 122)⟩,⟨⟨Z436,Z3759,Z436,Z436⟩,Z1092,Z1905,Z2783⟩,⟨⟨Z593,Z3976,Z593,Z593⟩,Z1222,Z2201,(R u121 Z2944 121)⟩,⟨⟨Z772,Z4140,Z772,Z772⟩,Z1437,Z2373,(R u64 Z3278 64)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z3589,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,Z961,Z1598,(R Z2641 u123 123)⟩,⟨⟨Z467,Z3805,Z467,Z467⟩,Z1127,(R u101 Z1939 101),Z2805⟩,⟨⟨Z631,Z4001,Z631,Z631⟩,(R u57 Z1253 57),Z2256,Z3105⟩,⟨⟨Z799,Z4160,Z799,Z799⟩,Z1498,Z2420,Z3334⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3641,(R Z295 u69 69),(R Z295 u69 69)⟩,Z996,Z1653,(R u124 Z2688 124)⟩,⟨⟨Z503,Z3876,Z503,Z503⟩,(R u71 Z1165 71),(R u57 Z2074 57),(R Z2857 u103 103)⟩,⟨⟨Z699,Z4043,Z699,Z699⟩,Z1360,(R u101 Z2311 101),(R u121 Z3150 121)⟩,⟨(R u65 Z845 65),(R u26 Z1518 26),Z2483,Z3390⟩⟩,⟨⟨⟨(R u71 Z364 71),Z3708,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1023,Z1758,Z2754⟩,⟨⟨Z551,Z3954,Z551,Z551⟩,Z1195,(R Z2143 u58 58),(R u57 Z2919 57)⟩,⟨⟨(R u71 Z740 71),Z4078,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u26 Z1395 26),Z2348,(R u64 Z3221 64)⟩,⟨(R u26 Z878 26),Z1553,(R u121 Z2529 121),Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3500,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u26 Z884 26),Z1558,(R Z2562 u58 58)⟩,⟨⟨(R u71 Z370 71),Z3718,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1046 u5 5),Z1765,Z2764⟩,⟨⟨Z572,Z3960,Z572,Z572⟩,Z1201,(R Z2164 u122 122),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z749 71),(R (R Z4109 u36 36) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1402,Z2359,Z3257⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3563,(R u65 Z69 65),(R u65 Z69 65)⟩,Z935,Z1584,Z2598⟩,⟨⟨(R u26 Z446 26),Z3776,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1104,(R u37 Z1912 37),Z2791⟩,⟨⟨Z599,Z3984,Z599,Z599⟩,Z1227,(R Z2220 u123 123),(R u57 Z3013 57)⟩,⟨⟨Z780,Z4146,Z780,Z780⟩,Z1447,Z2382,Z3317⟩⟩,⟨⟨⟨Z264,Z3610,Z264,Z264⟩,Z973,(R u64 Z1610 64),Z2647⟩,⟨⟨Z484,Z3830,Z484,Z484⟩,(R u7 Z1137 7),(R (R Z2034 u36 36) u39 39),(R Z2830 u39 39)⟩,⟨⟨(R Z651 u69 69),Z4010,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u121 Z1279 121),(R u124 Z2268 124),(R u57 Z3118 57)⟩,⟨Z804,(R u26 Z1505 26),(R Z2434 u103 103),Z3351⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3661,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1003,(R Z1658 u128 128),(R u37 Z2719 37)⟩,⟨⟨(R Z519 u3 3),Z3888,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u71 Z1174 71),(R u121 Z2102 121),Z2886⟩,⟨⟨Z704,Z4049,Z704,Z704⟩,Z1366,Z2329,(R Z3183 u58 58)⟩,⟨(R u65 Z856 65),Z1530,Z2488,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3509,(R u1 Z37 1),(R u1 Z37 1)⟩,Z903,Z1563,(R Z2567 u58 58)⟩,⟨⟨(R u65 Z415 65),Z3746,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1058,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z2769⟩,⟨⟨Z578,Z3965,Z578,Z578⟩,Z1210,(R Z2169 u122 122),(R u57 Z2928 57)⟩,⟨⟨Z759,Z4132,Z759,Z759⟩,Z1411,Z2366,(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨Z141,Z3569,Z141,Z141⟩,Z945,Z1589,Z2616⟩,⟨⟨Z453,Z3783,Z453,Z453⟩,Z1113,(R u101 Z1932 101),Z2795⟩,⟨⟨Z611,Z3992,Z611,Z611⟩,Z1235,Z2224,(R u124 Z3098 124)⟩,⟨⟨Z790,Z4151,Z790,Z790⟩,Z1472,Z2395,Z3322⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3616,(R Z270 u5 5),(R Z270 u5 5)⟩,Z982,Z1627,Z2660⟩,⟨⟨(R Z492 u90 90),Z3857,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u7 Z1146 7),Z2057,Z2841⟩,⟨⟨Z663,Z4015,Z663,Z663⟩,(R (R u26 Z1310 26) u58 58),(R u37 Z2285 37),(R u121 Z3136 121)⟩,⟨Z811,Z1509,Z2462,Z3375⟩⟩,⟨⟨⟨Z334,Z3668,Z334,Z334⟩,Z1012,Z1731,(R u101 Z2736 101)⟩,⟨⟨Z529,Z3943,Z529,Z529⟩,Z1183,Z2117,Z2898⟩,⟨⟨(R u7 Z720 7),Z4070,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1384,Z2336,(R (R Z3206 u122 122) u128 128)⟩,⟨(R u26 Z866 26),Z1540,(R u57 Z2499 57),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3521,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z916 u90 90),Z1569,Z2580⟩,⟨⟨(R u65 Z427 65),Z3754,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1076,(R u101 Z1892 101),Z2773⟩,⟨⟨Z584,Z3973,Z584,Z584⟩,Z1219,Z2194,(R u121 Z2941 121)⟩,⟨⟨Z769,Z4136,Z769,Z769⟩,Z1428,Z2370,(R u64 Z3272 64)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z3577,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,Z952,Z1594,Z2626⟩,⟨⟨(R u26 Z457 26),Z3792,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1124,(R u101 Z1936 101),Z2799⟩,⟨⟨(R Z625 u5 5),Z3997,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u57 (R u26 Z1245 26) 57),Z2250,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨Z796,Z4156,Z796,Z796⟩,Z1495,Z2411,Z3328⟩⟩,⟨⟨⟨Z290,Z3633,Z290,Z290⟩,Z991,Z1638,(R u124 Z2678 124)⟩,⟨⟨Z497,Z3873,Z497,Z497⟩,(R u71 Z1158 71),Z2064,(R Z2853 u103 103)⟩,⟨⟨Z679,(R (R Z4038 u36 36) u100 100),Z679,Z679⟩,(R (R u26 Z1314 26) u58 58),(R u101 Z2304 101),(R u121 Z3143 121)⟩,⟨Z833,Z1514,Z2474,Z3385⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3691,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1019,Z1755,(R u101 Z2745 101)⟩,⟨⟨(R Z544 u67 67),Z3951,(R Z544 u67 67),(R Z544 u67 67)⟩,Z1191,(R Z2140 u58 58),(R Z2909 u128 128)⟩,⟨⟨Z728,Z4074,Z728,Z728⟩,(R Z1392 u123 123),Z2342,Z3211⟩,⟨(R u26 Z875 26),(R Z1547 u90 90),(R u121 Z2519 121),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3534,(R u65 Z64 65),(R u65 Z64 65)⟩,Z922,Z1580,(R Z2591 u122 122)⟩,⟨⟨Z440,Z3762,Z440,Z440⟩,Z1098,(R u37 Z1906 37),Z2784⟩,⟨⟨Z594,Z3978,Z594,Z594⟩,Z1223,Z2203,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z774,Z4141,Z774,Z774⟩,(R u124 Z1438 124),Z2374,(R u64 Z3279 64)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z3591,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,(R Z964 u67 67),Z1600,(R Z2642 u123 123)⟩,⟨⟨Z470,Z3817,Z470,Z470⟩,Z1128,(R u101 Z1940 101),Z2806⟩,⟨⟨Z635,Z4002,Z635,Z635⟩,(R u57 Z1254 57),(R u124 Z2259 124),(R u57 Z3106 57)⟩,⟨⟨Z800,Z4161,Z800,Z800⟩,Z1499,Z2424,Z3335⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3642,(R u7 Z304 7),(R u7 Z304 7)⟩,Z999,(R Z1654 u128 128),(R u124 Z2691 124)⟩,⟨⟨Z505,Z3877,Z505,Z505⟩,(R u71 Z1167 71),(R u57 Z2080 57),(R Z2858 u103 103)⟩,⟨⟨Z700,Z4044,Z700,Z700⟩,Z1362,(R u101 Z2313 101),Z3158⟩,⟨(R u65 Z847 65),(R u26 Z1519 26),(R Z2484 u128 128),Z3401⟩⟩,⟨⟨⟨(R u71 Z366 71),Z3710,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1025,(R (R Z1759 u97 97) u100 100),Z2757⟩,⟨⟨Z564,Z3955,Z564,Z564⟩,Z1196,Z2144,(R u57 Z2920 57)⟩,⟨⟨(R u71 Z742 71),(R (R Z4105 u36 36) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u26 Z1396 26),Z2349,Z3237⟩,⟨(R u26 Z879 26),Z1554,(R u121 Z2532 121),Z3458⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478545 ok2478545)
