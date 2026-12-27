import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2226918 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3408215) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127555161342088) (lf 16644833376) (lf 127555161342088) (lf 127555161342088)) (lf 1712335) (lf 68727060930661)) (node (node (lf 1812111379) (lf 3244417) (lf 1812111379) (lf 1812111379)) (lf 1499191) (lf 122609976631495) (lf 679987)) (node (node (lf 84626873552489231146975240) (lf 131951865233436) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 69823350956087) (lf 53332555767885) (lf 139104060407996)) (node (node (lf 12819095707) (lf 1597519) (lf 12819095707) (lf 12819095707)) (lf 127008023060679) (lf 1013430876934635680) (lf 3473689))) (node (node (node (lf 1368199) (lf 3514795) (lf 1368199) (lf 1368199)) (node (lf 11068532859376786292748) (lf 17047683198) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 132506252353737) (lf 69826572574823)) (node (node (lf 15944596496389) (lf 1695879) (lf 15944596496389) (lf 15944596496389)) (lf 1107989974220161174) (lf 48933972287513) (lf 2023543)) (node (node (lf 972865490711117960) (lf 2031660) (lf 972865490711117960) (lf 972865490711117960)) (lf 140200551866543) (lf 139103322218709) (lf 8523849841)) (node (node (lf 53328528744465) (lf 16913031292) (lf 53328528744465) (lf 53328528744465)) (lf 119311039013061) (lf 61029808136231) (lf 3375405))) (node (node (node (lf 112710479126669) (lf 3539307) (lf 112710479126669) (lf 112710479126669)) (lf 8781505959783715651750) (lf 14295916691) (lf 1974385)) (node (node (lf 1237015) (lf 17046757502) (lf 1237015) (lf 1237015)) (lf 9224227824150619963546) (lf 119311307448473) (lf 16577650871)) (node (node (lf 1286173) (lf 16644489270) (lf 1286173) (lf 1286173)) (lf 106115691421873) (lf 69825364451415) (lf 3285391)) (node (node (lf 123708011454617) (lf 14362992726) (lf 123708011454617) (lf 123708011454617)) (lf 1679555) (lf 1908841) (lf 3473723))) (node (node (node (lf 1187857) (lf 3449251) (lf 1187857) (lf 1187857)) (lf 1080969475564880016) (lf 121510599237781) (lf 1085498367919390896)) (node (node (lf 100615985488019) (lf 131951596797976) (lf 100615985488019) (lf 100615985488019)) (lf 139101174472891) (lf 6376087635) (lf 16980599019)) (node (node (lf 6936696433977169445004) (lf 12885450816) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1859779) (lf 6510338141) (lf 3162383)) (node (node (lf 56628540137507) (lf 14227898452) (lf 56628540137507) (lf 56628540137507)) (lf 100344827939109294114897932) (lf 7315742763) (lf 3490121)))) (node (node (node (node (lf 872488965) (lf 3539287) (lf 872488965) (lf 872488965)) (node (lf 58827831877675) (lf 16107044964) (lf 58827831877675) (lf 58827831877675)) (lf 1712209) (lf 68726792429645)) (node (node (lf 82814444134824463330082835) (lf 1105964) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 34638307680295) (lf 9076770979996205891734) (lf 2023635)) (node (node (lf 84628054252200188107210760) (lf 12214255660) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 69823216705583) (lf 68725987057693) (lf 8523735135)) (node (node (lf 14966841503) (lf 14362001475) (lf 14966841503) (lf 14966841503)) (lf 1646665) (lf 6778806307) (lf 3375389))) (node (node (node (lf 40133315338245) (lf 3457381) (lf 40133315338245) (lf 40133315338245)) (lf 7449468967) (lf 8265082710607389065360) (lf 110621361578709332567638062)) (node (node (lf 10182981046450943836164) (lf 14362402902) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 35737953558553) (lf 136903762043093) (lf 7986798679)) (node (node (lf 50031738724379) (lf 105565330604086) (lf 50031738724379) (lf 50031738724379)) (lf 7084410014100092207262) (lf 139103322218653) (lf 8523751489)) (node (node (lf 123705863954589) (lf 116561655005256) (lf 123705863954589) (lf 123705863954589)) (lf 119311039013001) (lf 108203214782563297027211302) (lf 3457327))) (node (node (node (lf 647199) (lf 3408241) (lf 647199) (lf 647199)) (lf 35737416605713) (lf 8043744303020015894674) (lf 7584210993)) (node (node (lf 47830836387863) (lf 102264782405656) (lf 47830836387863) (lf 47830836387863)) (lf 35738222026797) (lf 136904298930329) (lf 16712122600)) (node (node (lf 51129505521685) (lf 13087752250) (lf 51129505521685) (lf 51129505521685)) (lf 106115624304800) (lf 123710025195735) (lf 3416479)) (node (node (lf 8265006124671624773784) (lf 1695844) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1925327) (lf 62129454227529) (lf 3408193))) (node (node (node (lf 3288473609) (lf 3391869) (lf 3288473609) (lf 3288473609)) (lf 3691405331) (lf 972894631594852500) (lf 1007733)) (node (node (lf 6715326495144419672198) (lf 10469343260) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12953559197) (lf 14967087323) (lf 17114816731)) (node (node (lf 8117414155484147122316) (lf 13893107776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 46734143692805) (lf 123710025212065) (lf 3293455)) (node (node (lf 12282355879) (lf 138552693194836) (lf 12282355879) (lf 12282355879)) (lf 14027432077) (lf 15906726115) (lf 3260747)))) (node (node (node (node (lf 9592613174099549683717) (lf 3211615) (lf 9592613174099549683717) (lf 9592613174099549683717)) (node (lf 12483674283) (lf 131956831289446) (lf 12483674283) (lf 12483674283)) (lf 53331750363153) (lf 139104396091627)) (node (node (lf 10403111059) (lf 12885426183) (lf 10403111059) (lf 10403111059)) (lf 93696104730989123407855638) (lf 53332287348821) (lf 2056371)) (node (node (lf 119307280507017) (lf 13422362668) (lf 119307280507017) (lf 119307280507017)) (lf 140200686117051) (lf 105180088500219139439820828) (lf 140204310257855)) (node (node (lf 53328528793629) (lf 819267) (lf 53328528793629) (lf 53328528793629)) (lf 99135754527523827993837576) (lf 128658297348290) (lf 3522845))) (node (node (node (lf 10268844169) (lf 3408231) (lf 10268844169) (lf 10268844169)) (lf 12819243183) (lf 5839167571) (lf 132507192058031)) (node (node (lf 10537312403) (lf 1106020) (lf 10537312403) (lf 10537312403)) (lf 94905178124558541550665770) (lf 123709622509721) (lf 16712130791)) (node (node (lf 120409073885339) (lf 12214460470) (lf 120409073885339) (lf 120409073885339)) (lf 9371806279240076607646) (lf 139103053652125) (lf 8389402689)) (node (node (lf 88521223381137) (lf 126457259802696) (lf 88521223381137) (lf 88521223381137)) (lf 8560262138234951729288) (lf 135805726941351) (lf 3424567))) (node (node (node (lf 1302673) (lf 3539313) (lf 1302673) (lf 1302673)) (lf 11216124826914795126800) (lf 102762089264516544363790356) (lf 132507192107241)) (node (node (lf 84023517438318590189256710) (lf 109961363914776) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 68723570860077) (lf 9150593986187843240088) (lf 2056315)) (node (node (lf 103914654638235) (lf 117660227125306) (lf 103914654638235) (lf 103914654638235)) (lf 1597507) (lf 140202833862815) (lf 3490053)) (node (node (lf 2886000675) (lf 2031695) (lf 2886000675) (lf 2886000675)) (lf 1053962173398220994) (lf 16712016103) (lf 3547567))) (node (node (node (lf 11879456909) (lf 3506557) (lf 11879456909) (lf 11879456909)) (lf 1532083) (lf 103367511432038939215151174) (lf 974947)) (node (node (lf 1253401) (lf 13087506460) (lf 1253401) (lf 1253401)) (lf 1135012671898730652) (lf 14967070931) (lf 2072701)) (node (node (lf 6375596059) (lf 12885721152) (lf 6375596059) (lf 6375596059)) (lf 55531042021381) (lf 123709890961617) (lf 3522835)) (node (node (lf 1035927981531652230) (lf 126458199326806) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 15906611405) (lf 16846282987) (lf 3227987)))) (node (node (node (node (lf 319495) (lf 3375457) (lf 319495) (lf 319495)) (node (lf 59926672416811) (lf 16644964464) (lf 59926672416811) (lf 59926672416811)) (lf 132505178579145) (lf 138554371817676)) (node (node (lf 1220629) (lf 1597575) (lf 1220629) (lf 1220629)) (lf 105015642841239) (lf 53332287348761) (lf 1126035161941164210)) (node (node (lf 720660063086346376) (lf 15033172012) (lf 720660063086346376) (lf 720660063086346376)) (lf 140200686117039) (lf 139103053766869) (lf 1148555360443547838)) (node (node (lf 53328528777241) (lf 16107724912) (lf 53328528777241) (lf 53328528777241)) (lf 119311039013063) (lf 13134604255219359170628) (lf 3391779))) (node (node (node (lf 24740957921293) (lf 3539303) (lf 24740957921293) (lf 24740957921293)) (lf 16040452267) (lf 5839151123) (lf 140203773452463)) (node (node (lf 117108525703317) (lf 2031623) (lf 117108525703317) (lf 117108525703317)) (lf 105016045559963) (lf 123709622493385) (lf 17114783959)) (node (node (lf 837756402579759250) (lf 123157516910646) (lf 837756402579759250) (lf 837756402579759250)) (lf 4362592289) (lf 1826911) (lf 3195139)) (node (node (lf 123705863938193) (lf 139651399532616) (lf 123705863938193) (lf 123705863938193)) (lf 745551) (lf 8781695141208057757862) (lf 3178809))) (node (node (node (lf 1433759) (lf 3473779) (lf 1433759) (lf 1433759)) (lf 12953460881) (lf 102762974726248130400518164) (lf 132507057856689)) (node (node (lf 118207768879251) (lf 117657945423896) (lf 118207768879251) (lf 118207768879251)) (lf 68723839311901) (lf 1794139) (lf 8523833403)) (node (node (lf 121508719763613) (lf 131953878499386) (lf 121508719763613) (lf 121508719763613)) (lf 811075) (lf 9371954918371161129118) (lf 3178761)) (node (node (lf 10699552943005631823907) (lf 17046683727) (lf 10699552943005631823907) (lf 10699552943005631823907)) (lf 5436448781) (lf 16175145161) (lf 3375433))) (node (node (node (lf 14027071633) (lf 3408255) (lf 14027071633) (lf 14027071633)) (lf 12550824083) (lf 103367511432038939215052822) (lf 1007699)) (node (node (lf 31338296188949) (lf 117658213859356) (lf 31338296188949) (lf 31338296188949)) (lf 35738356244511) (lf 1810525) (lf 139105000063196)) (node (node (lf 10805829783) (lf 138551351017536) (lf 10805829783) (lf 10805829783)) (lf 1630279) (lf 1013431976714764496) (lf 3277079)) (node (node (lf 15637815463) (lf 139652339056726) (lf 15637815463) (lf 15637815463)) (lf 663631) (lf 1941613) (lf 3473749))))) (node (node (node (node (node (lf 1204359) (lf 3424599) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 138553498501216) (lf 1400875) (lf 1400875)) (lf 1695943) (lf 62129722662989)) (node (node (lf 1812127763) (lf 10200743943) (lf 1812127763) (lf 1812127763)) (lf 31339772796967) (lf 9076798002144061571270) (lf 111830139851395718072385586)) (node (node (lf 84628054144109948558278664) (lf 16644276252) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 34638576148527) (lf 68725987057749) (lf 2089087)) (node (node (lf 14966579355) (lf 1695939) (lf 14966579355) (lf 14966579355)) (lf 7896134315035445444742) (lf 1859683) (lf 3490073))) (node (node (node (lf 1630343) (lf 3375461) (lf 1630343) (lf 1630343)) (node (lf 11068532865974057410572) (lf 139654889193596) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 123709085524113) (lf 62129856897071)) (node (node (lf 46731190542357) (lf 14227767303) (lf 46731190542357) (lf 46731190542357)) (lf 1107986125593821334) (lf 53332287234073) (lf 8523800679)) (node (node (lf 1269787) (lf 16912449580) (lf 1269787) (lf 1269787)) (lf 140200551866527) (lf 123709890928797) (lf 8523849825)) (node (node (lf 53330676293657) (lf 17047249022) (lf 53330676293657) (lf 53330676293657)) (lf 128107668906181) (lf 108203214782563847118798918) (lf 3440941))) (node (node (node (lf 13691388045) (lf 3285391) (lf 13691388045) (lf 13691388045)) (lf 1450033) (lf 14698602707) (lf 7584211053)) (node (node (lf 30238247673875) (lf 85772107743256) (lf 30238247673875) (lf 30238247673875)) (lf 9224218816401005428890) (lf 136903762026649) (lf 9372063017957162926262)) (node (node (lf 18143888236557) (lf 138550679928886) (lf 18143888236557) (lf 18143888236557)) (lf 106115691421857) (lf 69825364418591) (lf 3293443)) (node (node (lf 123708011454609) (lf 15033172047) (lf 123708011454609) (lf 123708011454609)) (lf 1794253) (lf 62129454243941) (lf 3522875))) (node (node (node (lf 1140957193) (lf 3187075) (lf 1140957193) (lf 1140957193)) (lf 1466419) (lf 121510330671253) (lf 1085498367650955440)) (node (node (lf 118208171532435) (lf 16644243480) (lf 118208171532435) (lf 118208171532435)) (lf 12685107357) (lf 6376087579) (lf 16980599003)) (node (node (lf 8117288054694580748428) (lf 13087801408) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1613893) (lf 106389051217826615441096736) (lf 3211535)) (node (node (lf 56628540203047) (lf 126458065109076) (lf 56628540203047) (lf 56628540203047)) (lf 14027432133) (lf 7181459499) (lf 3162443)))) (node (node (node (node (lf 1409359877) (lf 3359067) (lf 1409359877) (lf 1409359877)) (node (lf 32438747488291) (lf 2031716) (lf 32438747488291) (lf 32438747488291)) (lf 53331750395977) (lf 68726792429613)) (node (node (lf 10134659219) (lf 12214255623) (lf 10134659219) (lf 10134659219)) (lf 30239992635415) (lf 9076798002144061472918) (lf 2023603)) (node (node (lf 84628054252200188107194376) (lf 12482723884) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 106115691405495) (lf 51132995575837) (lf 115457101795695841518534718)) (node (node (lf 1318945) (lf 14362894422) (lf 1318945) (lf 1318945)) (lf 44535120453701) (lf 7181492323) (lf 3391773))) (node (node (node (lf 40133852209157) (lf 3506533) (lf 40133852209157) (lf 40133852209157)) (lf 91277957943850287122169894) (lf 8855378520966094717072) (lf 132507192090855)) (node (node (lf 86321931657363) (lf 15033171975) (lf 86321931657363) (lf 86321931657363)) (lf 171527639580696) (lf 119311441764505) (lf 7986798647)) (node (node (lf 10404368998033204142098) (lf 12214362166) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9371810785588751548590) (lf 139103053717709) (lf 8523620417)) (node (node (lf 106113677910169) (lf 117661166649416) (lf 106113677910169) (lf 106113677910169)) (lf 8560262142083443769540) (lf 131407277777063) (lf 3178801))) (node (node (node (lf 647215) (lf 3441009) (lf 647215) (lf 647215)) (lf 62126769446957) (lf 1744981) (lf 7584194641)) (node (node (lf 47832447000599) (lf 105563317338136) (lf 47832447000599) (lf 47832447000599)) (lf 35738222026781) (lf 136903761928345) (lf 16712122584)) (node (node (lf 85835946946058649289785356) (lf 109963645616186) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 869299194305052832) (lf 140202833862875) (lf 3424517)) (node (node (lf 8265006124671624773776) (lf 15436734566) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1794243) (lf 136905372803303) (lf 3440961))) (node (node (node (lf 5435957257) (lf 3416479) (lf 5435957257) (lf 5435957257)) (lf 3959840803) (lf 990909030104334484) (lf 958563)) (node (node (lf 7895918115861830975622) (lf 100066027552796) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16980123837) (lf 14832853203) (lf 17114816699)) (node (node (lf 8117414157133615890572) (lf 116561118134336) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 55530236715013) (lf 123710025179345) (lf 3326223)) (node (node (lf 15503581351) (lf 139652204838996) (lf 15503581351) (lf 15503581351)) (lf 14832738501) (lf 16846266603) (lf 3342667)))) (node (node (node (node (lf 1105927) (lf 3277151) (lf 1105927) (lf 1105927)) (node (lf 15704899755) (lf 16644882534) (lf 15704899755) (lf 15704899755)) (lf 62127843385361) (lf 139104396091597)) (node (node (lf 12013723795) (lf 12886007872) (lf 12013723795) (lf 12013723795)) (lf 93696104703966975552176150) (lf 48934106603593) (lf 1859795)) (node (node (lf 88520954912905) (lf 1695788) (lf 88520954912905) (lf 88520954912905)) (lf 106115691372719) (lf 123709890978005) (lf 140203773386943)) (node (node (lf 35736342749209) (lf 1597540) (lf 35736342749209) (lf 35736342749209)) (lf 99135754527527676485877768) (lf 107598678076773038304280644) (lf 3440927))) (node (node (node (lf 13490069641) (lf 3424615) (lf 13490069641) (lf 13490069641)) (lf 16040468655) (lf 6107603027) (lf 140203907735727)) (node (node (lf 117108525670547) (lf 15436144742) (lf 117108525670547) (lf 117108525670547)) (lf 94905178124558541550665754) (lf 136903762043081) (lf 16712130775)) (node (node (lf 120407194820755) (lf 13893025846) (lf 120407194820755) (lf 120407194820755)) (lf 1581121) (lf 8265136760400524181660) (lf 7584096321)) (node (node (lf 106113677893785) (lf 131954818023496) (lf 106113677893785) (lf 106113677893785)) (lf 8560262142083443769480) (lf 131407143297191) (lf 3473719))) (node (node (node (lf 1433745) (lf 3359091) (lf 1433745) (lf 1433745)) (lf 12953460911) (lf 102762974726248130400632852) (lf 132507192107217)) (node (node (lf 84023517546408279781031942) (lf 10201194520) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 68723570860061) (lf 9150562459341049888920) (lf 8523849851)) (node (node (lf 121506572230805) (lf 123157785346106) (lf 121506572230805) (lf 121506572230805)) (lf 565315) (lf 140202699612375) (lf 3514795)) (node (node (lf 3422871587) (lf 2031823) (lf 3422871587) (lf 3422871587)) (lf 1679437) (lf 15638257865) (lf 3211591))) (node (node (node (lf 10805715081) (lf 3539325) (lf 10805715081) (lf 10805715081)) (lf 1466515) (lf 103366625961301253300994070) (lf 974931)) (node (node (lf 13745439023113) (lf 109961632350236) (lf 13745439023113) (lf 13745439023113)) (lf 1564735) (lf 16846151899) (lf 114852565098911132447113276)) (node (node (lf 6375596055) (lf 126456722931776) (lf 6375596055) (lf 6375596055)) (lf 117111747322053) (lf 123709890961569) (lf 3277077)) (node (node (lf 1450151) (lf 131955757547606) (lf 1450151) (lf 1450151)) (lf 14832738445) (lf 16040943787) (lf 3375445)))) (node (node (node (node (lf 581639) (lf 3408225) (lf 581639) (lf 581639)) (node (lf 59926672416781) (lf 138554572243056) (lf 59926672416781) (lf 59926672416781)) (lf 132506252353741) (lf 138554573168844)) (node (node (lf 15944596496403) (lf 13422362631) (lf 15944596496403) (lf 15944596496403)) (lf 105015642742935) (lf 48934106505241) (lf 8389566565)) (node (node (lf 972865490711134356) (lf 819244) (lf 972865490711134356) (lf 972865490711134356)) (lf 140200686117023) (lf 121510733455517) (lf 1148555359906676926)) (node (node (lf 35736342732817) (lf 2031683) (lf 35736342732817) (lf 35736342732817)) (lf 128107132035271) (lf 13134604257418382426180) (lf 3211559))) (node (node (node (lf 24740957888517) (lf 3359083) (lf 24740957888517) (lf 24740957888517)) (lf 12819226791) (lf 102157552558725185994768402) (lf 8855513644349823500462)) (node (node (lf 14295441557) (lf 2031751) (lf 14295441557) (lf 14295441557)) (lf 7010609527555859234970) (lf 136904298930389) (lf 17114783927)) (node (node (lf 981871590655615122) (lf 12214632502) (lf 981871590655615122) (lf 981871590655615122)) (lf 4362575929) (lf 53332690034775) (lf 3227907)) (node (node (lf 123708011454621) (lf 14227767375) (lf 123708011454621) (lf 123708011454621)) (lf 876623) (lf 9076843046387410583718) (lf 3359035))) (node (node (node (lf 1695903) (lf 3506547) (lf 1695903) (lf 1695903)) (lf 16174817457) (lf 121510599237843) (lf 132507057660081)) (node (node (lf 100615985504407) (lf 123155503644696) (lf 100615985504407) (lf 100615985504407)) (lf 68723570745373) (lf 6376104027) (lf 8255266875)) (node (node (lf 121506572181645) (lf 16644522042) (lf 121506572181645) (lf 121506572181645)) (lf 1614019) (lf 9371950412022486253726) (lf 3178765)) (node (node (lf 1368103) (lf 17047347326) (lf 1368103) (lf 1368103)) (lf 6241755205) (lf 16712016073) (lf 3408201))) (node (node (node (lf 14027202705) (lf 3441023) (lf 14027202705) (lf 14027202705)) (lf 1548467) (lf 122610110882003) (lf 1007667)) (node (node (lf 31337759285257) (lf 123155772080156) (lf 31337759285257) (lf 31337759285257)) (lf 69823350956091) (lf 53332555816989) (lf 139105000063164)) (node (node (lf 12819112095) (lf 139650862661696) (lf 12819112095) (lf 12819112095)) (lf 56630687899719) (lf 1013431976714764448) (lf 3375385)) (node (node (lf 1450121) (lf 15033204832) (lf 1450121) (lf 1450121)) (lf 647239) (lf 62129722712109) (lf 3490133))))) (node (node (node (node (node (lf 1597587) (lf 3473751) (lf 1597587) (lf 1597587)) (node (lf 32438747504683) (lf 139653010145376) (lf 32438747504683) (lf 32438747504683)) (lf 1827023) (lf 62129722662957)) (node (node (lf 5570224147) (lf 10201653272) (lf 5570224147) (lf 5570224147)) (lf 34638441930791) (lf 8191327264458147414166) (lf 2056439)) (node (node (lf 84628054252200188107210772) (lf 138548935098396) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 34638576148511) (lf 53332555767837) (lf 8523833455)) (node (node (lf 12819095703) (lf 14227767363) (lf 12819095703) (lf 12819095703)) (lf 8486430125394151096454) (lf 6913040483) (lf 3522841))) (node (node (node (lf 1122313) (lf 3391845) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 132505178546321) (lf 69826438324327)) (node (node (lf 46730922074117) (lf 14228185172) (lf 46730922074117) (lf 46730922074117)) (lf 1107989974220062870) (lf 123709622509781) (lf 8523800663)) (node (node (lf 32437673631771) (lf 17046683692) (lf 32437673631771) (lf 32437673631771)) (lf 140200551833775) (lf 139103322218701) (lf 8523849793)) (node (node (lf 88521357631641) (lf 13422420040) (lf 88521357631641) (lf 88521357631641)) (lf 119310502109321) (lf 108203214782563847118798886) (lf 3457325))) (node (node (node (lf 13691486349) (lf 3309935) (lf 13691486349) (lf 13691486349)) (lf 35737416622125) (lf 14430134419) (lf 62129856946257)) (node (node (lf 47830433718291) (lf 10200907800) (lf 47830433718291) (lf 47830433718291)) (lf 9224227823600260169882) (lf 136904298930377) (lf 136905775456473)) (node (node (lf 51129237069845) (lf 139650191573046) (lf 51129237069845) (lf 51129237069845)) (lf 869299194305052832) (lf 105784551419033653416149022) (lf 3326211)) (node (node (lf 7084274890716363292816) (lf 15034081376) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1925325) (lf 57731273498697) (lf 3350935))) (node (node (node (lf 5435957261) (lf 3219847) (lf 5435957261) (lf 5435957261)) (lf 3959873587) (lf 990910679573217476) (lf 1085497268139327664)) (node (node (lf 118209782145171) (lf 138548666662936) (lf 118209782145171) (lf 118209782145171)) (lf 16980091067) (lf 6107586587) (lf 16980598971)) (node (node (lf 8117414157133615939732) (lf 109964048269376) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 55530505183301) (lf 123710025212121) (lf 3244303)) (node (node (lf 10846928735012479320070) (lf 131955623329876) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 14832771277) (lf 109412288176133265261609002) (lf 3195211)))) (node (node (node (node (lf 4630585349) (lf 3391835) (lf 4630585349) (lf 4630585349)) (node (lf 58827831894059) (lf 16912449636) (lf 58827831894059) (lf 58827831894059)) (lf 62127843418185) (lf 59930162339885)) (node (node (lf 10403094675) (lf 12214919222) (lf 10403094675) (lf 10403094675)) (lf 93694038668630720082395158) (lf 9076798001593970114710) (lf 2056419)) (node (node (lf 88520954929301) (lf 12885426220) (lf 88520954929301) (lf 88520954929301)) (lf 106115691405487) (lf 68725718556701) (lf 140204578824383)) (node (node (lf 18144022470681) (lf 15033172035) (lf 18144022470681) (lf 18144022470681)) (lf 57729259986953) (lf 6913024035) (lf 3440925))) (node (node (node (lf 40133852274697) (lf 3539301) (lf 40133852274697) (lf 40133852274697)) (lf 11879702699) (lf 8855446076609906966672) (lf 140203907735787)) (node (node (lf 10268876947) (lf 15033491552) (lf 10268876947) (lf 10268876947)) (lf 1531963) (lf 123709622509769) (lf 7986667575)) (node (node (lf 87421711769747) (lf 13087719478) (lf 87421711769747) (lf 87421711769747)) (lf 9371810785588751548574) (lf 121510330736797) (lf 8389533793)) (node (node (lf 123705863954585) (lf 123158724870216) (lf 123705863954585) (lf 123705863954585)) (lf 7969930299079227113608) (lf 128108608413863) (lf 3359031))) (node (node (node (lf 9961593105864873607174) (lf 3457393) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62125695672337) (lf 46734814781461) (lf 7583965233)) (node (node (lf 47832446984211) (lf 10201096216) (lf 47832446984211) (lf 47832446984211)) (lf 68723839311931) (lf 9150593986187843240136) (lf 136905708339416)) (node (node (lf 85837127663781805736280084) (lf 13893058618) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115624206496) (lf 140202833862871) (lf 3449251)) (node (node (lf 8265006124671624741008) (lf 16107044943) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1925315) (lf 132506789404873) (lf 3473729))) (node (node (node (lf 82209907429036952849055752) (lf 3441021) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3959840787) (lf 990910679573102740) (lf 958547)) (node (node (lf 7896026205551489900678) (lf 102265050841116) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 139101174472861) (lf 16846135515) (lf 16846250171)) (node (node (lf 1302559) (lf 117660629778496) (lf 1302559) (lf 1302559)) (lf 55531042086981) (lf 123710025179297) (lf 3440913)) (node (node (lf 15503646887) (lf 123159664394326) (lf 15503646887) (lf 15503646887)) (lf 15906480325) (lf 15906726059) (lf 3440973)))) (node (node (node (node (lf 73735) (lf 3318163) (lf 73735) (lf 73735)) (node (lf 15704998059) (lf 138553901154406) (lf 15704998059) (lf 15704998059)) (lf 101553901350691461298487312) (lf 138554573168874)) (node (node (lf 14161207443) (lf 1597447) (lf 14161207443) (lf 14161207443)) (lf 93696104730989123407757334) (lf 48934106603545) (lf 1859763)) (node (node (lf 119307817394325) (lf 14227767340) (lf 119307817394325) (lf 119307817394325)) (lf 106115691372703) (lf 139103322218715) (lf 1148555360443678942)) (node (node (lf 18143888220177) (lf 15436636262) (lf 18143888220177) (lf 18143888220177)) (lf 99135754527527676485861384) (lf 13134604257418583777378) (lf 3490079))) (node (node (node (lf 13490135177) (lf 3457383) (lf 13490135177) (lf 13490135177)) (lf 11745452199) (lf 5704933395) (lf 140203773485287)) (node (node (lf 14295408787) (lf 16107044871) (lf 14295408787) (lf 14295408787)) (lf 94905178115550791936065562) (lf 119311441666201) (lf 16712130743)) (node (node (lf 120409073901723) (lf 116560447045686) (lf 120409073901723) (lf 120409073901723)) (lf 4362592317) (lf 9298167940976811278492) (lf 1729451534465237088)) (node (node (lf 123705863938201) (lf 16644636744) (lf 123705863938201) (lf 123705863938201)) (lf 8560262142083443753096) (lf 9076870068535266394310) (lf 3506487))) (node (node (node (lf 1302663) (lf 3391859) (lf 1302663) (lf 1302663)) (lf 16174686383) (lf 102762974708232082422267924) (lf 132507192107185)) (node (node (lf 87421443301523) (lf 13892780056) (lf 87421443301523) (lf 87421443301523)) (lf 35738221912093) (lf 9150593986187843141784) (lf 8389615707)) (node (node (lf 103914386186381) (lf 12483067962) (lf 103914386186381) (lf 103914386186381)) (lf 581699) (lf 140202699579551) (lf 3522821)) (node (node (lf 6644097059) (lf 16912449615) (lf 6644097059) (lf 6644097059)) (lf 6241787981) (lf 136905372803273) (lf 3260743))) (node (node (node (lf 14026940553) (lf 3359103) (lf 14026940553) (lf 14026940553)) (lf 12550856883) (lf 103367511432038939215151126) (lf 974899)) (node (node (lf 31337759301653) (lf 13892812828) (lf 31337759301653) (lf 31337759301653)) (lf 35738356244535) (lf 14967070875) (lf 139105067180221)) (node (node (lf 86441664369572614550798358) (lf 131954281152576) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 112163609419970) (lf 123709890896033) (lf 3211543)) (node (node (lf 1368201) (lf 16644751446) (lf 1368201) (lf 1368201)) (lf 15906480269) (lf 15772442795) (lf 3391829)))) (node (node (node (node (lf 1122439) (lf 3440993) (lf 1122439) (lf 1122439)) (node (lf 11068316686594672508940) (lf 139654083887216) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 123709085556881) (lf 1957999)) (node (node (lf 46730922074131) (lf 13422878792) (lf 46730922074131) (lf 46730922074131)) (lf 855784546461073558) (lf 53332287332425) (lf 8389566549)) (node (node (lf 972861642219094152) (lf 15435874348) (lf 972861642219094152) (lf 972861642219094152)) (lf 105015911309487) (lf 139103053766813) (lf 1148553160883421374)) (node (node (lf 53330676293661) (lf 2031811) (lf 53330676293661) (lf 53330676293661)) (lf 114912455614601) (lf 13134604257418583777348) (lf 3227943))) (node (node (node (lf 42334217805837) (lf 3441003) (lf 42334217805837) (lf 42334217805837)) (lf 16040452263) (lf 14430150867) (lf 9372026984762365821102)) (node (node (lf 14295474325) (lf 16912449543) (lf 14295474325) (lf 14295474325)) (lf 9224227824150620029098) (lf 123709622493337) (lf 16577781975)) (node (node (lf 981886983952629915) (lf 126456051843126) (lf 981886983952629915) (lf 981886983952629915)) (lf 4362477601) (lf 69825498701911) (lf 3252619)) (node (node (lf 106113677861009) (lf 14228774996) (lf 106113677861009) (lf 106113677861009)) (lf 12175328519692063703106) (lf 9076870068535266164902) (lf 3391803))) (node (node (node (lf 1695919) (lf 3539315) (lf 1695919) (lf 1695919)) (lf 16174686353) (lf 117112149942421) (lf 1085498367919587536)) (node (node (lf 118208171548823) (lf 10201366552) (lf 118208171548823) (lf 118208171548823)) (lf 12953559227) (lf 6241869907) (lf 8255135803)) (node (node (lf 121508719730837) (lf 138550948364346) (lf 121508719730837) (lf 121508719730837)) (lf 1630403) (lf 1843297) (lf 3195149)) (node (node (lf 30239724199971) (lf 117661971955796) (lf 30239724199971) (lf 30239724199971)) (lf 5167947789) (lf 1117024664621465800) (lf 3424585))) (node (node (node (lf 7674638256168252833928) (lf 3473791) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1548437) (lf 122610110881991) (lf 811091)) (node (node (lf 31338296188937) (lf 10469802012) (lf 31338296188937) (lf 31338296188937)) (lf 35738356211759) (lf 68725718605909) (lf 139104999932092)) (node (node (lf 14966595743) (lf 13422362691) (lf 14966595743) (lf 14966595743)) (lf 98530627489893313900199942) (lf 1013431976714698912) (lf 3408153)) (node (node (lf 1908913) (lf 126458870415456) (lf 1908913) (lf 1908913)) (lf 778319) (lf 59930565189677) (lf 3539285))))) (node (node (node (node (node (lf 13020315782) (lf 3490135) (lf 13020315782) (lf 13020315782)) (node (lf 32438613270563) (lf 15435874404) (lf 32438613270563) (lf 32438613270563)) (lf 1958095) (lf 68727060930605)) (node (node (lf 5570256915) (lf 10470088732) (lf 5570256915) (lf 5570256915)) (lf 31339772698647) (lf 9076798002144061571222) (lf 2023651)) (node (node (lf 84628054252196339615170568) (lf 139648446742556) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 69823216705591) (lf 53332555702301) (lf 8523833439)) (node (node (lf 14966579351) (lf 14228676692) (lf 14966579351) (lf 14966579351)) (lf 8486466157489704943750) (lf 7181475939) (lf 3195163))) (node (node (node (lf 13745036271621) (lf 3424613) (lf 13745036271621) (lf 13745036271621)) (lf 3288719403) (lf 132506252353681) (lf 69826438291503)) (node (node (lf 46731190509573) (lf 14362001415) (lf 46731190509573) (lf 46731190509573)) (lf 9076653868811560468630) (lf 119311441764553) (lf 8523800631)) (node (node (lf 32437539397651) (lf 102266795671606) (lf 32437539397651) (lf 32437539397651)) (lf 140200551833759) (lf 123709890863261) (lf 8523751521)) (node (node (lf 106113677910173) (lf 13893173320) (lf 106113677910173) (lf 106113677910173)) (lf 128106595131529) (lf 108203214755541699262988326) (lf 3522861))) (node (node (node (lf 647185) (lf 3375473) (lf 647185) (lf 647185)) (lf 62126769446959) (lf 14698569875) (lf 7584211025)) (node (node (lf 30238650343447) (lf 100065759117336) (lf 30238650343447) (lf 30238650343447)) (lf 1548349) (lf 123709622395033) (lf 136905708339416)) (node (node (lf 51129237069837) (lf 105565599039546) (lf 51129237069837) (lf 51129237069837)) (lf 106115624304816) (lf 105785658228184424664121374) (lf 3350935)) (node (node (lf 8264866511433774596240) (lf 819279) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1794255) (lf 62129454243913) (lf 3375425))) (node (node (node (lf 2214731785) (lf 3375485) (lf 2214731785) (lf 2214731785)) (lf 3691405347) (lf 990910679573217428) (lf 974965)) (node (node (lf 118209782210711) (lf 139648178307096) (lf 118209782210711) (lf 118209782210711)) (lf 139100906021021) (lf 104576584825608357357961242) (lf 17114816747)) (node (node (lf 8117414157133615939724) (lf 12885549120) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 55531042054213) (lf 123710025212113) (lf 3260687)) (node (node (lf 10847144907794593103878) (lf 16644735060) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 15906513101) (lf 16040960235) (lf 3244363)))) (node (node (node (node (lf 4630618117) (lf 3277149) (lf 4630618117) (lf 4630618117)) (node (lf 58827831861283) (lf 17046683748) (lf 58827831861283) (lf 58827831861283)) (lf 62128917192777) (lf 68726792233005)) (node (node (lf 14161191059) (lf 12483354682) (lf 14161191059) (lf 14161191059)) (lf 93696104730989123407855654) (lf 1777753) (lf 2056403)) (node (node (lf 119307817394327) (lf 1597484) (lf 119307817394327) (lf 119307817394327)) (lf 106115691405471) (lf 68725718491165) (lf 140204310388927)) (node (node (lf 35736342749213) (lf 15033983072) (lf 35736342749213) (lf 35736342749213)) (lf 99135754527527676485877828) (lf 15772475619) (lf 3473693))) (node (node (node (lf 9740205138888510980100) (lf 3359079) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11879702695) (lf 1728595) (lf 140203907735783)) (node (node (lf 117108257235091) (lf 819207) (lf 117108257235091) (lf 117108257235091)) (lf 94902964506261946789871642) (lf 136904298930391) (lf 17114800375)) (node (node (lf 102814874558611) (lf 109963377180726) (lf 102814874558611) (lf 102814874558611)) (lf 9371810785588751483038) (lf 139103053717661) (lf 8389533761)) (node (node (lf 123708011454623) (lf 13422592072) (lf 123708011454623) (lf 123708011454623)) (lf 8560226109437932765320) (lf 131407143526567) (lf 3408183))) (node (node (node (lf 1187975) (lf 3482023) (lf 1187975) (lf 1187975)) (lf 62126769446929) (lf 102762974726248130400632900) (lf 111225344864161882050265136)) (node (node (lf 47832447049751) (lf 13087473688) (lf 47832447049751) (lf 47832447049751)) (lf 33539064438813) (lf 8265118743802991411352) (lf 16712007896)) (node (node (lf 85837127663781805736230924) (lf 116560715481146) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115489988768) (lf 123710025162911) (lf 3482023)) (node (node (lf 8265006124671490523280) (lf 16107823216) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1925339) (lf 16175145191) (lf 3522881))) (node (node (node (lf 10805715085) (lf 3473789) (lf 10805715085) (lf 10805715085)) (lf 1499315) (lf 1761367) (lf 958515)) (node (node (lf 7896026205551422750854) (lf 105563585773596) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 16980091037) (lf 14832853147) (lf 16846119099)) (node (node (lf 2080595991) (lf 123158187999296) (lf 2080595991) (lf 2080595991)) (lf 46734412128261) (lf 123710025113761) (lf 3358995)) (node (node (lf 127005875364007) (lf 14362116182) (lf 127005875364007) (lf 127005875364007)) (lf 13758931085) (lf 16040943843) (lf 3178833)))) (node (node (node (node (lf 188423) (lf 3342687) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 139653412798566) (lf 26941055131661) (lf 26941055131661)) (lf 123709085556937) (lf 131957302051020)) (node (node (lf 7748434236364146507923) (lf 1105987) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 93696104730988573316399126) (lf 53332287348809) (lf 1728691)) (node (node (lf 119307817394313) (lf 14362001452) (lf 119307817394313) (lf 119307817394313)) (lf 140200686117047) (lf 123709890977949) (lf 1148555360443678910)) (node (node (lf 35736342732825) (lf 16107044931) (lf 35736342732825) (lf 35736342732825)) (lf 119310502125765) (lf 13134568226422340206660) (lf 3359011))) (node (node (node (lf 900803498022609030) (lf 3506535) (lf 900803498022609030) (lf 900803498022609030)) (lf 12819226795) (lf 6107619411) (lf 140203773485231)) (node (node (lf 10537345173) (lf 16107233392) (lf 10537345173) (lf 10537345173)) (lf 105016045559979) (lf 136903762043033) (lf 17114783975)) (node (node (lf 120409073868947) (lf 117659958689846) (lf 120409073868947) (lf 120409073868947)) (lf 4362592313) (lf 9298154428528259072156) (lf 3187075)) (node (node (lf 106113677893777) (lf 138551887888456) (lf 106113677893777) (lf 106113677893777)) (lf 647245) (lf 9076870068535266394278) (lf 3522871))) (node (node (node (lf 1433735) (lf 3424627) (lf 1433735) (lf 1433735)) (lf 132504104607919) (lf 102762974726246480931749908) (lf 132507057856721)) (node (node (lf 100615582834835) (lf 116558433779736) (lf 100615582834835) (lf 100615582834835)) (lf 68723839311917) (lf 9150593986187708924056) (lf 8389615675)) (node (node (lf 121508719730843) (lf 126456320278586) (lf 121508719730843) (lf 121508719730843)) (lf 680003) (lf 8265145767599913156766) (lf 3547567)) (node (node (lf 6644129827) (lf 16913129596) (lf 6644129827) (lf 6644129827)) (lf 7315529805) (lf 16712081641) (lf 3293511))) (node (node (node (lf 11879587985) (lf 3383707) (lf 11879587985) (lf 11879587985)) (lf 12282388627) (lf 103367511405016791359471638) (lf 1007715)) (node (node (lf 31337759301641) (lf 116558702215196) (lf 31337759301641) (lf 31337759301641)) (lf 35738356244527) (lf 9224371956933029675162) (lf 139104127525053)) (node (node (lf 10805829787) (lf 16644571200) (lf 10805829787) (lf 10805829787)) (lf 116561924366530) (lf 123709622460577) (lf 3227927)) (node (node (lf 1908903) (lf 138552827412566) (lf 1908903) (lf 1908903)) (lf 8707854109071898083468) (lf 9224444023324234498218) (lf 3424597)))) (node (node (node (node (lf 1237127) (lf 3490145) (lf 1237127) (lf 1237127)) (node (lf 11068532865974057410602) (lf 16913465468) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 132505178579089) (lf 62129856929895)) (node (node (lf 46731190509587) (lf 1105999) (lf 46731190509587) (lf 46731190509587)) (lf 1107989974220161190) (lf 53332287332377) (lf 7852564565)) (node (node (lf 972865490711134344) (lf 16107044908) (lf 972865490711134344) (lf 972865490711134344)) (lf 140200551866551) (lf 123709890928845) (lf 9408965512754617893054)) (node (node (lf 35736342700049) (lf 16912449603) (lf 35736342700049) (lf 35736342700049)) (lf 128107668906183) (lf 1892455) (lf 3309863))) (node (node (node (lf 9887797121270329483268) (lf 3506539) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040583343) (lf 14698586323) (lf 9372022478413690945710)) (node (node (lf 954848893111279762) (lf 16912539772) (lf 954848893111279762) (lf 954848893111279762)) (lf 9224227824150620029082) (lf 136903762026697) (lf 16577781943)) (node (node (lf 981886983952621714) (lf 131953610063926) (lf 981886983952621714) (lf 981886983952621714)) (lf 96716463925156082222497824) (lf 53332690001951) (lf 3260675)) (node (node (lf 123705863905425) (lf 14362001487) (lf 123705863905425) (lf 123705863905425)) (lf 1695949) (lf 9076870067985174806694) (lf 3440955))) (node (node (node (lf 927837191354318982) (lf 3252619) (lf 927837191354318982) (lf 927837191354318982)) (lf 132504104607889) (lf 121510599237829) (lf 1085498367919587504)) (node (node (lf 118209782161559) (lf 126454038577176) (lf 118209782161559) (lf 118209782161559)) (lf 106115557187741) (lf 6241869851) (lf 17114833147)) (node (node (lf 121508719730829) (lf 139650460008506) (lf 121508719730829) (lf 121508719730829)) (lf 1728707) (lf 53332690051153) (lf 3244301)) (node (node (lf 56628003266595) (lf 123159530176596) (lf 56628003266595) (lf 56628003266595)) (lf 7315496973) (lf 1925227) (lf 3457353))) (node (node (node (lf 1204243) (lf 3506559) (lf 1204243) (lf 1204243)) (lf 12617924756) (lf 122610110881943) (lf 811059)) (node (node (lf 48930482233353) (lf 126454307012636) (lf 48930482233353) (lf 48930482233353)) (lf 35738356211743) (lf 51133398294557) (lf 1139548160517701820)) (node (node (lf 10671579287) (lf 13423370312) (lf 10671579287) (lf 10671579287)) (lf 98531217785703672605851654) (lf 1013431976446263456) (lf 3424537)) (node (node (lf 1908873) (lf 131956428636256) (lf 1908873) (lf 1908873)) (lf 909391) (lf 68726792478765) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p2226918 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c0068009004a2b744c3889d0bb622ea4c3c98712fe26d45438a27058e2b0c48849878b8203042ec85d30bb6282c4ce898712412b760608029004a2b8456e4b1b94be1662589c6b10d660e1a578cb1315f12b8644c8023113a22ec55b84cb15f12b7601480c102462b744bf89b5150e289c003827d012e1a243644add804a0024006800b00ce0304091811515e20b545708ad9133a2b6c54380070d3e02b408e8097091e2b7258bc7f710c21e32570c99315c2282a08ac123018201a40338029004e0184005800d0012009408a8b16963312fc3674b178442238a530ca61151d2c56427886e94c3001c13e8ac48f1f1e3c46e4221910a233c54388d114c2235c11088c494c3176c25f8a8f0d9a1a24003827d012d088646885db110a233c54388cb11aa298402f822103e623743c788e505d62ae61a7817b068d088646885db11962374110878f0406239417586cf098a12cc36488db11b21a142828ab905860b3c4644a6184a6080411d88dd0f1e29844724b1387660ec41b9842c96230704264811e961f0c5c35d8716961b0d6c1ae83b096170c3c02f4b099052213c3fc4b0183d22c041898b078d160a92561c5d70ba226bc4d98ac313612a5e54b8562960b08c4581c17b00bd2c06189829c95ff100420183b295d309f408e47918eae1e423d2c84f0f490456060806900ce00a40058009004a04544bf889d12ca2444543889d12fe2ad451382eb136e1e3c4d74115822a2ba257ec25300bd2ba65738920957f0b1c5134115818201a40338061001600340048025022920964358824822b048c57e81150b8217642e985db133a261e50c8a1315b622ec3028ac30d3e1e3c5438abf058e0b3c50f820312b61b94161411595fa2adc0a08ae906b60d741e089830796261c4b183b1075e1e3c26389a10a6610b417586fd04b60d3c348811504fd2ba60918afd15fe2ba23c7c2db0c1614343c7822295ff2b6445d4ae9950e2ba434f8007144e02b4163811d012e123c2658add898e10bc22a8a010fee141456e4afd95ce282a57dc43f08cd2be61d983b107c60dda57bc43108a91e3e0a787a5109e1e3a57ac54d15e71ae42434af1921e222457089208f0f21943c34aef8bb6238a110c885119e0804003825b04e6238411088d715db02d456242218c0a08843d1874d104e1fdc471869f157e166c2e1867d11be1154358848f0d992bae175827e95d32b6c573c5db15b12b9645b89991436001c1758ae384e602b413f4ae1800e132c056811c957f167455f822095bf21843d14a97952e1fd2533ca6710492b763a6878d029d2b6e55b89e695b3132c3674ad7897e2b562ed86ce95a7261c0034ad188621a7c3414acf88420eca55acab513512b3626584c714012b2e26584c113cd2b2645289bd00bd2b1e2108580958b110404b4ac38b0a18142e18223157e165a560c2230b362afe3d18abd90c2209a4a4c949111e001a55cc14f0f1a1e3c3a6874f0fee1e9411185f915822ae43058605157e2af44bf889d12ca26a44db82eb151e1a4437d4abd956e25ac55e89e4958310c42288457091e124434f88dd023e25c40e089fa957f234446588e1157b176455d4ab99572237255dc25b04012ae64d789e1156f02ec260811c956b2ad426189b4956b02ec08e4ab3899612d44fa4ab184b6198a53ec6b50d9529ee53d8a7c955f060c09d4aad8d6612a436547ad8f5a21dc3bd4aab809a0ef43b18aa990ca1f92553c29f054606140754a7b94f62a9644e897f000d2a8e2918466954312ec54e4a9f8a5e1bf254dc6df0df529ee5498a7b12ca0bac54d4a7b94f626dc5508521135a2a8c3578a9e954729ec4db8aa10a4226b452c873313652a8605a844114f626dc4bf846b08ce12ec4d6837507da1be436f8a9f8e5626e254ec52108cd2a6e53d89b6903f208440f4a9989861b3254bc86b10352a5621e8488952709cc05a827e9067218441947b78eae1eda548c123056521d643b8874951f09fc546c0b5000d2a2e13782a095131b9434c4a8784e6001a542c17f012203a2541c277000d2a0621e84868f6321843d8487b90f6200e430880294ff10fc34c4a7d93521a7c4d74a7b8d3626ba53cc43d090529de435877c94eb29b44da4a73815e11042334a71837e017a51cc31714711dae1f980448eb3214c341402f809a00bc3b088630eb11d1e02687470ed529be0d781c300bd28e618d825b00be00c451c4a6d8d5e2962535c2430cc9291e52384528ff7097401882008ea71d4c3fd4a69886226aa533c86b0f9121a6435886894cb130c3654a63884e15f2530c2eb068d297e411882f90ee20ba52ec7c714b721dc3d64a598bae1b2252bc8610f9529560a7814d0076049c092875f8002013439c88650ec51cf60a7814d007e049c3af873b80021cf439d4a53909e20a2528c6af0d91293e221848c949b1ff4525c33f0f9f1d5c3e74a4981820a42523c7c9148b21ac3fa4a4380a2014c1944a4180020ef439d885f0fcd084615b8210947f148437c4a3d85d61bea51dc2eb069d28e60f88200946f109c12e86628f571d24412859484a30134128876110c61eaa51ac1b90352017a519c5cf03da0802518c94b12aa253c517c367089d28b610983cd879a001a22cc6ad0196126423b445188a219b422c4a2b83c6188c2d24a2992820aa4471868b144f09fc512c0ad000d) (ReplayFast.packedGroup 6 0xda5dfc5d70d9d2d2e4838b1f85aa24923f5c7eb07792a2e35a8a8a9347268c4608b1f05c62d2a5dec5e70cc52eee2ed86c697731a242324a839182268c5414bb78a3213da5dac41107252c0e15182a104762c0a5d9c1f505392ec6342829e975f10c4249836708aa2c242c943b18996176c01a83b0975b162c2c68a4097571a74281845294bb0aa417a8265067e29745cb4ba98baa2e9e26286ce974b19e42294ba3818e030c3af4ba183b60a8a5c2c36717092e7e34084528fef1a7437987f708a52e7646089a3000d2e6e25786ca97331a1452c4b958bae2e5450e4b9781961ab41484b958c02283a58ac60b141d2a361bd85a690532c54414477f90c21dfa3c2c8c113462a323abc7570f092a3e36f8a8f140a1d3c4f58a2117271a145c7c4bb0d952a3e36f874f13d623044d1869114422e3c2eb8a1d151e0bac5c8c73312f51d8e3b1804c971f1b7c5688a20971b0dec5c4c5850b45060e05e827e827f060c09f474f8dbe1d3c4dc8b8914412e2e0f6829e9713176c5684b8787ce0f94380474f8dbe1d3c5074b8394422dd652c8a1c8e9f1b7c510874f15a31a143644a7781ca0a8a3a7c6df0e9e28823f3c7e707791fd653b87f48e9f170436f86910d0a1b2c3a786f504fe0264568474f8d0a1b2c24783670d3e1b7c3488b8310521d3c3fc8b75013209fc17789070146239c26484b7140a27e42828431089d2dd6247869f08a22dd427c8a050e0214141778906970b16142c94b838dbe17041b3869f0b3216142e88a1695a3123c1b3869f1182268c2fc859d10521d3c3fc845116ea28142828b4b120d214e2c284310d52115456888530fe52e061c7844f0abe11c2429c87710a52dfe06f848896fb0d9c2e4859c96f7127c0d1810496d702445b54b798a0a2dc25bac48f16e92dc624e8b7096ef14e42b14b75898a12bc4dc89f916e70d9c57b4b7186ce11425b7c0df05412db625b86ca901f132436547e984b619923a0c80f077a1d043f44b6b82fe04fa3c1c8210f05295e151829f01820bcc082833f14ae1dfa5b4c26f054529c60d68a7096cf037c1514b5f8a322d7a3ffc8770ffd2d9613a830b057d04ee04684ef02752d8e0de825906992d860be807700bd2d7e21f846a96bb0bac54d4b5b8a9215e25acc62d0c2219725abc62b0b1e16d25aac5490886120a478c0db00bd221e4788887000d2d4e12a805e96871a3438b4b3d862e1c5a590c6df16412cde2ec866496670bac37e425784be095c02f4b27884a017a3f1c0770466017a39bc7370fc60ef2592c291051e03340f181e10ebd2c66432873896170e1c2e98382839f060409c41c9839201440e74aef886211d2570c39100d60e3a56dc1db03da284c2c286a30b492a1e36c82b0919f18cc12a8662903708f411982008fef21b4110c8610fed045635383070521019e27c846a805308ec1004027811a09fa006c027022a0094004800d00160184014806700d201ac0608adb0442238a3c7c6c105411d261c0848c8443232c46885db1632235c3a488e504420ba4461878f1189088644288cf150e23442ed8b19169609fc46180bf011a08823a4c5db05d61d2434f88dc8e931b3c364848f098a12cc59986850d5e236c46c87f50dfa239c29e874909f2206c2b14adb804e0454012802911a22b6c47147e58fca0ef256fc26505ea0aca56dc5db15b62cdc46b4adb8bb6112c5934abf8592257255bc6bb054124b64968006956b0c84191805e94d3153435c8718944f1a3c2434a258dca1bac511497f861a2c2a3a6c177057e0b0c0bd8aee822b0454060806900ce00a4005800d0012009456f874c904f22ec4ce8a8704fd1d360608b43144a25fc44e89b5156a29ec5438a27058e052c3c6874d0fee209c55b848f096e29a422a4ab794f61b3c2e08b3c944b03045a18ab71176267456d8a87157e052c3c6874d0fee289424784c708a214145004abf933a22ec55f4ab7956e132c2ed8b0d15fe2b845924b5185ce1bf25a3c31f0541298636f86fc822b009c5a380250182048c01488d1022a230c53088e2969f233c4428a8716922d36058827e96932214467800694c322144678a8711aa29845a488db16960bbc17488e50e62232a5a5c27f0162001a5a4c5db098a2c925a3c115018201a4014800b001a00240128b4315bf02dc08c811d036606d456f84cb117626744bb8a01150e289c1778b458e62287a56fc0b7023a123c4bf889d136a2ad453d8a87096e289c4d582c705de26bc21889b71222182c22a822315be1fda5a1c8f1110e23d447989030996176c55b8b24968314bc17686fc967f0c6418d805e967b17444d789b10b0a166259dc30b05412ce60f4805e9663130c5984b37897e1b1c59b88e111aa221446786af1626239c1d9872b0842236a59bc72911ce2cd635786c69667123c259845508622362598c0b902392cbe12a8200963f09e40034aef846e017a4c3c023163d1e2e435878a822b00a4013898711a22bbc0138987022a238a596c5790b0205f40e24b2b8d760c9c1504b2987da0fac37c4115804e261c44288cf0052234408a8123018200945438a61164f235444288cf164a131446d872b0d921abc4734b258d9a2c4c57c4b238dbe1be2590c62f0e2d2c7e58986cc8fab210c3ea4a25944a047258ec6eb05892b761c086bd09112b0e52f85a6930f048c03480670052)) (q (ReplayFast.packedGroup 6 0x20943ed4c318ff2294c2cc4c2f905a1662616c5e70c7530ae04580ea9853068c0cb88fa984f24cc002884e984b29145f24b7b8862127c5bd847517e71ffc3bd4be5893e028c2828452976f025434c487b90f611c25a6c2330c752c962c285a683b3081c2c681d88ec310d40618760963b001440a4b19886a114a589c00510752c2e10382b095a702c441e4a398c0a2df23c0c7df0f0128a642089a184e62d324cec005101926664fb84b3136d26560028b48932700144a4498f800a221a4c5c0051079261e35986ca930708143af436986d211424b1c96311d20b2447649818d621acc4f8496385960b54485492d8b961b1a487c6a7051d22860bf809101dd227e3478466913326344e188ab0ebd225e21385808f8b109c332435186a21f143af48958dde13da444c485090e1af41c2487784ea0c7c58e486b87e20fb423548618dde218415f48658dd60af2431c5870eb116e62dc86870b79218609b83ca90bf0014426485d86b611aa42dc31914711d3602a874c90b322ec51448578d5a2c6242ac403130d001e45b8006908322b4420483f917e20fa41ec8bb1079213e446892c9077224c41d484d914a2b4a41ac8a9106920864598820902b22c440a480d91122032421c6e3176d1f962018b0a87a322841e847c5913e1f92009c0130f890d76011835c86a3225c1a8480b88062c4a1c3c403070d0e0e2018382870b100c1c2437f9142202a1aac3fb06a90df61fd837c86ab0d541bf437d86aa0df21e8c89907a1001600283d0800f26640034841931e001a41fc9a1000d20f64ce80069077258c00348359316001a410c995000d20564c98006901b243c003480b9306001a3f2c981000d1f1644a800687970f2c003435d86ba001a1a8c351000d0d7e1af800687830f04003435b86b6001a1b0c361000d1d163e28744809b20540264001902a00023ebc8150fad1cfe421873e8877217c21d479d90be1e723bbc85f0eed1f4643287e48e73219439c475d90ca1d723aac8630ea902263e8808880231f4400847a78fa21e9a3cbc8610f2d1d2e430874a8fbb21843ee479590d61e523b6c86b0ed91da643587688f7b21ac3de476590421d923a1c8210e85201e41088068fc320843f0422b909e08aa3f8c84f10991fb642788348fbf213c3ef477190ee1dc2273c87709cd076643b81d88ec321dc3b0468390b21a0a3d4c85b0d051e6642e86828f2f215c341479590aa1a0a2f2c83d0bc91e4e41f85e48ee320ec2f2476f90821792273c80b09cd1db640684e688771fc421d43e18fda0f82115c7a9045507663cb81d88ed31e640ec41758f2605d23b2c79502e902263b880888ec31dbc044406d8eda01b2026c76900991d563b0804c8ea31d9402640118eaa00423a5c74b00211d0e3a8801080031d0c000473f8e7e00023a2c74500012c363548b2494ab0b3c52a4af1961a2bc25f0cbed17e52f4e3548bd29747005c5d148538d3e214a5d6c35917592ebe34f8bae8e9b016c3a64af9961a2be2514c99d145100be00a802e9633125458c444d8cda11325bec69f16f9261e1ae898694571aac5154bdf8bb22f7a5e0c6b717c92ede21f8bb696170d74585411584ca04520f2c01903c9079e00c81e688770d5c21d462987fe18a22a2c3fd0a89151e1fe854686ff006c1bf437d80360df220ac3f90829034e00b80d281a3005c06847e3880e1f8a5b0c40516c12c4e1ae8b12806f007401b442b880210aa214c401085110b6200842c81d7007c07540ef803e03ba074c01f01d103b600f80ec8c77101c31d41f1804207c22acc4050ab111261af844886eb0d6c1ba463d880e18f22c8c3610b21156e202855a8aaf10142ab438786ba0e1a1c1c35d070518fe203863e870b0d741c2423984722f820a9c01d178104ee0a9813a950b007c5424c23862e0d32610c6bd070216d258cc431019611d23b3c76700992aa60008b190ee90ef62a283bd1552204239cc73900011f0e3e887c28f7721dc3dd4b0580ee2c1260fc68d0b6d307607282a09837153460cc421095a15e23acc8770eb10cb637682bc86570cb402c832a8ed71dac38e4c178d82039c1504c158d221c62276c4ed09d21c62609c01f0042230435d82a69823037c2424c0f806a0482606c6930d1e17da605c62d0e2d30261f283f10cc1301e2a185411555301630e865e9807014c0288330968703742a7848489171014200857e890b1214344848a8a6f0efc1e385368ecf210c3b342c18c5e2d0c5ea42bb85821a4415d4c0189da13bc15f4bf792a6257c29e895097e72fcc5fb437786b60dda5ffc5cd0c5e198a5fec1410a6d289e35c854d095a289c38c444d8cfa11342cc4bfb81b2121a5fcc43108a52ce6150829f01b62ce25fbc6630cca0fc42f383d097eb0fac1f283aa86270c54189805e97e70d6c1ae83aa95fb096457e45f18d761c6c38c84070d2217c414f81ed0c752fc6192832700bd2fbe06f811e8e3b00c403e471b8e3a1a1438d4bed880e10043314beb84b2017a5f4c43108ed2f9e305860714112f960f586390b6d2f8e317871497c317cc1094bdf84ba2f76019820097b710dc29d847097b300d41004bd7818211da5eac6b70c5e16d25e9c5c706f62f461c78bcf88e22f363ff87d897971a145e4c6130df12f1e244848b088615625e2ca170d5625125e1c9f90d5a25125e0c0730226) (ReplayFast.packedGroup 6 0x1abc395895e99ef19f42cd4cf590461614679c82f0b4508ce332865d046618fa671cae7129533462ed86c8998b31dc4a9888f0e66251a65dc6b10ba21b225fbc5390e292f4e37185190df9223e44782eb17a6334467a895919c631dc4a98bf70d8a1c9c4af8a8f0dfa146465d85e70e2a1c5c18d855697ef254c36586af19892f4e67a8959111e254463b895319e6232424c8ce3129e10c42ed85d112aa252c26789570d96103c1b386af17ee2f4a67ac5d719c533ce447895119e6130c4a784310996252c67186c5091e170463b89530bae17444aa895912ae16141b3840f0d520dec1c78bd30fb214e45fb882f0dbe3282679cce318ee254c36586af12be175c3938958911f1acc4478b6d1191223e671888f19e325542eb89590c0a242a447c88f19c631dc4a985d712b20bac3938cf0911f1acc36584b312962ab44a78ce30b8232fc4aa85d70ba225644ab888f157a2e12447c81d129631dc4a9840f0c821b2c247859f0e4e257c3a7888f11da066428285630a721c6438a83191859223e4a6888f05da1bf428e853119de264c59f85e70e2d33c654d895e99df06dc676c259069d33ae37086fa99d310c42298cdf08e1338e61e892718ee32fc17586cf15a22944364848f0dfa1a2c35086b10d6613e413f895712a22fdc04c8461129e10c422987f30ffe215c23888c906f6132c4a54cdf948a200266ac94b19c2338a63bccd518ee253c25d86ce98ef335463b89570d621b2263bccd5193a254463b85f919be13144a5895519c317146704cdf8d9e335663b85f90b82314c4a88cdf129e25542e8895719aa33862c28431197e124c670836709f2339e2c98ce59612113a671c5d112ad3386249837b0d5210c465f858506ce2ebc2c9882310561ffc3f0847708e20e3c1c88539081203cc2bc84c91191337e63b84bb0a421b2c344846507da176c1ba4c7798ee253c66ec4bb0a421be466dc6850d9533662eb895887af0f5c5554cd7832e114c669c7f5020931de6698c770df21a1436489550d96123c26484c51192252c1b38cd705de23b266bcc5312a210c465f8cd70146115263bc44b12aa13e46298951086231dc66b85db146310c42258cbf1296124c5184cd78ba2255c3fc8a530b8232fc2c2859906ce33562ed894a98ef314c4a88cbf0d921b3c35086b50d62123c26484c5124e255c464894b1462032c1bd8c770fe5334e4a686fb0e021b8c37085251325334637d87010dc232ea667c47517e60412666c4c50d8d32fe65f89550d3e253c05a89489977253428c8cba99971abc36f8698999306640824cbf997e253c34f8954998f201c41b4cc38bce1bea65fccbf0882252265fc9550d3625744a6888f197e2d7c235852b1326330c4a38aeb04e60f32661c95b12aa330c34d895d1542254c52c873312b13316393895e9987256c4aa869b12ba2a844a9868b0d5e330a65fc95b15ae256c4aa869b12ba2a844a98cbf0d221b7c661caeb12be1cac4a34cc188ce0fac1ba4cbf92aa1a6c4ae8cbd96520dd2650cca10e2932ee295899299731e5c4364cb794b60a3a65ac6b3095229e2659c23b047a1c5a11ac235042532c613c812f057d32be5cb8c9910ad2d4e12e8b52930f170405189870bae286c2ed85d1136e2854506864518a627da3afc02b0ebd19161b3869f0b0a1284354837b175e2bdc3f987f9105e1f7c2d18645071d32b616a8922967709bc14f499984ea2cea4c3c0a3140614144cc849f0b82175c2ed85d1143626dc50a8a0d081e2dc41b387f90fbe0e3c1bd898713ed26665018505014617046568a1b0bb617444db8a15141a161434f899906ce1fe452985930c0a248a656c6c514b132ae0bc80e893331a7c5fc8b71133132a621083b491e31fb43d94093812603ba0f7c313053e0a840f788f0994f10dc21c8a40994b099c134873898171bb418f86bb1815328e31b8716994318742d14c9f85d209fa64ec6b3095e1b1a64dc5930cfa113a64cc8070f69325e4fe8b9b13e1325647489a11019324e35a86cc95bb03942228adc95ef125457b4c918fbe1fe2647c27310792fe624a8bf8831b04940c6814c991b2af42ce4c8b893e2eaa182c30506061d42644c86d04421142643c86d0442113a642c8ff01622082638c265018e31c2641c62d0dce1c522c4c7e70b121cea63ec54d18f91d0645a8997155514463a0851099030c5c55b4c5785d223a200ac01518ae2aaa63fc9c7132222bc5554c7d895a15ea63dc4430d311d2635e874898f3187c2d14c778ffe11da626c34f189a0d2263ac19f0ea131ce135875898e30c141484c6f8d7609bc636c317053d31ae4eb8005107d217e4de885e98d32c4c309897498cf106c2be4c6581822e8258eca091392184c58e4c63884215f2630c0c10541265646a86e10dc6265262fc2eb05de23ba62ec26f04fd316e1af83610d3131663e88c5588a60f6c22a44e7886604a427f8c5509cd315e1ab835308a9315621984db08a52aa621884351552034a629c6b31735314643e87ed0b45313e07b8476989b0c5412b4c4b84fe02c441f4c4985e62a2a623c9d30e021bf430886130dc6262a622c6a513e9310e30e871698830bbc37e42b5824e0ad261cc9fd187227c261fc909187b1ad43644b1392d22c4a61dc96f095e25b261cc43117c930de35786b51289005600b8015020d30d61c885991867))) (q (q (ReplayFast.packedGroup 6 0x1b2435786cf098a32ec61e8da09b4b176c36784c50e4627fa6d1c5db0d921abc36784c5197630f44bd8a1d1b43096c6d1820117be0ea433186650bce18fc02c823f1b41368e6b981f1084a016411d8da1869a0d1c17481c69b3f08e443b4c4b85c6312a6cec8e11752236a6cdc3ed06ed36664b6824b122d365e4b5824b122936564b9824b1239364e4b8824b123536464148d7c9b1f119c23280b506b536364bd82a91289362e11b82129b13182c3fb4d87803a00841004d8590321ffc5774d838e4627aa6c0c0b1109d35fe18c86330e2d35f634d86011af716142e185949af307c41004d77948a2fe26b4c277062635a402f4d75880e101438a4d738cca198c11e85e70c7d35c60e3834c9adf099418382969adb16142e185a49ad7127c24a89ec9ad30384150495b85ca0bac4ad82fb12ed359e35d86c1144214f44fa417f82fe03aa106c7e7041a1d4254ec4a5153935962a586e90e31358e2868bf89ac32814501872113fd2c1e3988733143529de13b8a76931f23d44c7429d960e0a726afc9d30c2618444c54d5d92be0b4c4834c7b8dd21ae463d4a4f859e0aca1e5c3cb106a0d7400f86b9149d356e1e8800506be0d7441a854d0d72123424184b101d1111e223808d09ed2b1e25c8ac69ab311542c4c67d0b25161e2c385889aa70964129831300be036c15241ef8d7e07ba6a7c12102f204726a6c54d0d72120a590c6b7164134a629886130dfd2ffe0db8bfe984318ac2c78c209a4f18ac2c785b69a3f035408c4bff834e017a593cbff19c22c9a68cc3170d760d241a38c150fc533c62a6871499c318bc35b871503121c5a66cc6610e36109c2a8805e99ab0a4c4ad4c8b83d22cea518c4090cc5252e2ec866291db17645f0488f80660eba149c88f12ba0a4c4af8a6d14a232ec4ac8cf10bb6255c4aa894b1a521cb44a7895319c2349c4a842939a32249c51882930552251c447895d19b21c843918d1f1976123c4ac895312ae175c64e84bb098a25444a7894b11da337c6a0494989521b32149c949111e25741498725128d0a4e4a4888f12ba347c14987f319161b2436786b312a223b44a787230976254a645c88f19162572149c88f12ba25241498c8b8bae322a149c7ff14b6252468f8cbb12ae346449386a719aa009451880f10d921b3c10086b3091e076c0f8895100a6016411d80cb069a0d1c14982e90d02071c23b84c506f6252a68fc88f12ba096c645c72112b125264af86af146235344a38d2d0d92176c4aa894b1a52253c4a48c8b06ce347a694c6af111e257453686cb1a522562693c88f12ba29b46298d2712b13536357888f12ba1cc44a98d5b18a6354c4a84cd5911e257466a89470e5e1c946a64cd5911e257466a8d4f12a53356447895d1ab2175c678895912aa1c844af86af18a6254466a8d5b971e253a6acca311a32249c367848f095e12ec2628951129e252c06589491976041c4ab877b0ffe35026abc6b314b1355635986c89a970964129825b0d5e2cfc1a48b610e321c6c3738cbb0c7532fe0dd834e991732fc2e085d119e2176c4ab8b85129523b64a484311462223c4ae8cbf17f2322c286895311da06ec6a549499462026405188ed05d2252413f4d538d5e1b246788cd512a9354602980369a9f1c8c3968d4d92be29b44ac4d4b85d20d3a6a4c31914dd351e1b1846491e31aac065849b06f6351c23b86810cfa0a4c47885a69a8f1aac40488050f6e1fb4149867f0b4d35162a68483090a1a3c22280e9030a1c624a4c2731291350e34084769a831aac065837b17d134fe41285929a7b0274052873899c7026c39d4a31919228c46714d158d663452699c7ff17d1344635984b70d9928c651888c89867164c619838e946334cc3578389197e29b44ac8a511a5e34442e085d1129e28c44ab895516122e1269dc6af101d34ce4af8d3319b3223c4ae872119b21b3a699c88f12ba1324699895294631b2c447895d096e1324261895112a628c44a74d398d1211a269bca45089d34d6358892c9a671c8c4af4d3186ce2f42697c6af14c934b635786ca8a7714fc29d8aaa9a571fb43fc4d198d6a296468c4ca18a72328268ccd1912b1347e5848d1e9a3330f42e086b50d96223c4ae8cbf0bb632ec4a5895712aa1804695894f170a20ac3a98d19119212dc264895112a628c62818a309a3332fc65d8957187a176c4a58955111e257430085c11a56253c5c2882b0ea60d9c35a86cb1a3e346439789469a571ad4365888f12ba34a625d8d278e5a254a692c6b514c9348e35a8a589a431ad434886e70dd20a7c2ab871b0b56175c31d4c1582f205f460a4d1f891e223c4ae8cbf15ee11444a88503095e254a68ec47f054133562ed8cd49a371ad45dd4d198132028c4768c9f84de327a68bc5db097e1b325e6cbcd072116f62e885bc992332441ca4d1589662eea689c5c706f60e4a688c88f1a2225725c4c5c30d4618845c44b8d8d4a18845c64d118c022552666c5d51999305660a82a09a1f331c23c4d0d8912120c0c3808b01d10fae1f58376978f12142448bc70d2e062460b4d0b823e3426090808b01dd2e861318ba09a0f10c42384d05871e168c41787d89a0710f42324d0186ca164a67fc87919fb20942cc4cfb8cfa168a67cc58f0d31331613b835c98ef1464233488f911e251c63b8cf9198a29644ac4cf992a6) (ReplayFast.packedGroup 6 0x2a5e4b9837b0d52161436f848f0c8215742678de3152e1c5430e85a3106220dc412897317ee243254bc5390aae2fac0c48c42872b32ec07c80fd0d5e1b242e086cb055224f46d38a25126a12ec3998df081fb25b4154893681f31b7c35786cb091e1b242e08641095e12a46f585391bde37c407c8da1055236da07cc40f01f203ec07e8a9716e103e6207836719220e5407c87dd103a158a6f8c939055225ba648c367081e32445b84def926a0aa44b54deb8dbe1c6438a823f1bd537b636f8cbb0d5e1b2c3208d7704de35c46e784af095237a438a8deb8c760f141e785e70df21bec17785329bd31abc365826f0d9211fc6eec1f7054536e61e28db89aeb03dc23c4d718d5e1b7c6ba8cbb0d961b241378d7104fe0bbc0fb81fd03fe0a7c1518327003e03ac5f880950d3216441e283cf0bde011438a8de70aad35c6357826f0dbe32ec3658d71064e30ac15180211bba316a6f3c56d0ad601f26eec6df016a023c26786990b2217bc2f487150aca1be26b8c6af04de373c54585f1030e30aa60ac2a50d5e1b2465d86cb0c8635dc4db8a1512f230546e94d2183ee0a7a60ac6af182a27dc13781f705463476072883e982b09bc2e081f70546248c0608c14998702d441f4c1586f61aa424786050e66280c25d89e91bc22fa453fc80710550a9635786c9197619043218d7703f20a9418c831b0622305445f89d7167e330c482898713d22ab468e80ed0d5e09f413d883f158a04f41e786e90b2229fa68eca93107d330e1748cee982b1abc365848f0d92170465d86410dbe35d41758ddd0dfa1bec027889d116613e42fc83f10c2e0f3c2f387150a7215942ab88ad0952103c564869f06ce3784646882b103a1f842b180fd07292fde1bd8605100e11643368d7a9727168c23c8b3d8c3a2fda512c0a30c890a9632081f90d5e1b2c3218d77054a094c1a3834d144a1b7c17687190ada3052512c253068e1abc36586c90c860ba460a89050976261c4f442a58d5e190465d82a50d96123c36485c10e062cf43688a8f144a1b9c37488bd13aa267c4db8a1512860a4c31d8c6b0b0a1aac132871b07a614e44918605198627dc1bd80cb17d611e430f86231012200440287ff0f8620943ef87ed103237842d389e9050a2e4c5018557081e05b40be8393069200b407e82c71556158c26f82b29987275c35786cb19861b2259ec6af0c8232ec15286cb091e1b242e08d750e321c5c29c861d167a26dc50a89430b0a2fac4fb8cc3895215544f4805f130e09644828bff06992fae355837b0196343c2d14b3d8d5e35d46ef42a580ae22fc36f871705d6330c31d41f98d5e0c5c0fc801f00420a920fcc3170d5e1b2c68e85f1080a1b245f58b3d17fe07e41a64d1d862e01645808dcf0d2209dc38c847f01d52fae35786cb18a62fac02c8b011b9e09dc0754beb862e17c4202856d0aa22fac6114b3d862e30542f8840516793056029805904a635c259ec3170d5e1b242f88b3d03f309640fc805f030e0a7259ec3170be21abc36586c9069a305459e86911a3a348259ec6af062e0d3460a85f119761b2c59e863b079e155c23f8a8a99371bcc4368221157a326a23ecbd50c5e0e0c23e87149bcb145c27b4d499a960d1c6a4834e9bb72a4c5a446439aee23446ed864311c9378e1e183cf0a32185c37c4de18d3e2e126efc2eb1bbb1b7c35786cb14b2352c54d86fd069e0d1c1f885731bb9190e36f8cbb11be1abc3658a5911c21b242e088dd11aa221432188db0e66232c1758d4b15361bf41a7834707e237760bd8b3f19de185c1f886af079e179c2998715155a155a325c7170e2a06242ab46438b0a123c25d8c5311ae23641b386a906f63764321864b1a0937661b3869f0b0a37645c24ddb8d5e237465d88df0b0a1b2c2478a5911c21b242e08d7711a21a6c300872d11b612ec62988d711b20d9c5c286a906f637664118c33105e191c2d14cc7998e168a6ebc44106bd330666084689bab007c01082a29ba7250c15489789ba32594154892e9b9f07a4192829e9b9b2af42cc4dcb8bde1a626e4c441011611aa6e3c1ed054505fe048817e9b8b03845954dc387da19926bbc5db1aee36bc36786c9098a1abc46d8db38e4e239a6d7c5db187a36bc6bb86411a2a176c36786c9197612fc262868b0d0a1abc6e1872713da25bc4ef89fd1b6635826e1c641140a36343968a2316660bac37d83f10c2e0f3c5ce89a10a6537065498b9c9b7f176c5d34dbd85d228a26ddcdb90c2d36ce59982eb15d613e437d809913f617e434f8db316122fe26dcc3cf0a6536de27c850518be1bf26dac69b13c136be2ed8a511b5d36ce6bd89fa9b5f0aa46bb8daf0e5230dc5028db1898a2eea6d7c7331aed36b640a80b111f936ae372827105ca0afa6d3c8eb05de36964758d9d9342213a6bbc5db0d9235dc35786cf098a30f46d28d9d0e56239a6d2c3330552363439589389b4313e42828c4111d535de2ed86c90d0a1a2c36784c5097e30f468a8da31b4e36946bb896d12de25e44b58929086214f442b8801148a25c434f8be51b42317c6d4c4f90df936862188bf917ca026462f827e9aef176c36486850d161b3c26284bf187a34546d089f3143627fc49f89e50a7a2ccc575885709f2026450488010d3e35da6d3c8e11b42232a6d2cda30bb61b3c2628da51b421c8c4b74da18bb6)) (q (ReplayFast.packedGroup 6 0x1b2c07b86891a8d31e629087211ba503de1bd849b0b0a171c6828391081203dc23c84770a7219b42bc85930a4218046e940f589361a7c1b380f4989f028c5bc4b7d96122df25e7c93f055225d24a4c6b312912c962e28b24951b164434c4a6f83020cba3eec44501ca12323d1c5c50b0a2a321ebc2870b4d006663c85d701f235dc367848f14de090c69186c919761a843598d591ae22d4c0b68d3f0032234447388d911be232c46388dd06f60a1c2e2858507ae0a0c25d88d70d3e35cc5f443d786ce235c142c4bb05071cac46d40198bae1b2435986a119761b3c6e880fd1b1a229469982831252242400c83671bde12ec5e740198bae1b2449487dd1976229469985850b8a1acc07e837b0d421b3c24782850b46189400c860d0b2e20b441587a70fc2088c1ec838e850b20c441b88250fc2201c2cc83910cda313a00cc5d70d9224a43ee892b126232ec4528d330b8a1acc07e837b00321a8434286cf091e1874313828503ca0f5c0e887a3043e17e4305865d12861be42b88bcf8e5637c23eec2c705aa36921ebc7dd10062b841c88c071ae90a163cd879f0fa201342a08437179e2b82141c5850b8a0dec00c848f0552032c0f181e105060a144b08967107601fc6bc8def09762a4c6f882c70a7a11e45f588091002201431287c3104a1f7c391897905ca317c14986d9056604a46c8859715c20f5c1c74d9186ca0dac5204d798b0a17141b3869f1a8235ce53f85989ae3224c44682a9110935664b488d5055224ca69fc5d718f2348c36486b30d4232ec36780f91aee34fc46e88d111ce236446f88cb0b8a16141bd85a71062209439588db0976235c6a4c3670d3e166269fc48f1ba203f46c688a506f634cc2e285851922169c6f788370976201c6f8853d08f2032c395892899230dec1b3869f0b8a161407a85a6990b0a8c0c2829e81eb20c441b8a45100e2bdc07a8be894df29bc602c6b114b129be2eb80f91aee29bc2048c0494df19945378662980b175c3678c85095e12ec2478c7901f235dc3648c3d0d4232446e880fd1bde22946028d3392e20aa449d4c0586ce1a7c1bd85c50b0a30cc68285f91809324646888d711ba236446f8c910d3e0d9c1bd85c50b0a187461985f90cbd329e2e285851865324646888e711ae237446c88df06ce1a941bd85c50b0a3412642c5d701f235dc61e864298f3175c07c8d7704b61b3c65d8d2303f2190e321865f0cc60f9c214805318f1190e53786650c8618fc1e2842918f301d46bc4a6f8bce18fc321c053006e206a152c65f0cc60f9c03c842883f3096c0fc8201006e014c51b84270c7e179c33241f984b635cc2bb834d01f708ec0f840f994da07e407c88b7139e286c6ef80f903f2286c65d86af0d96190c6bb8975055203ec49f41f981f20a940fc8a6d12ea1cc44ff41f9854a03e432186af1aee29b43648d2d03f227fc45b89cf136628242e0848f14de1a6c149891f0dae182c1688c7913e612a44f2850306ce326a63cca6d116e273c5378293123e0b443578a090c1624fc36b8cbb14221aac2c2869b1a5a123c36485c106f6032c2ca856190462af43ff886d08f2158437942a581f2190c3578d77054a29b43648d2d1976314c0fc89b31412170424784bb142227cc49f869b13ca16146a0891f06ce20043058d3e854b03e4152869b0d5e190c07c82a51aee29b436486cb1976314c4ba89b3091e12ec50889f3055227942c286a906f624fc1b3826f0b8207dc5b8c5990546208c0608d32854b29b450440f981f20a945b8872f12e12dc615280f90d5e1b2c5b884af17992dc607c82a50d5e1b2c5b884bb179b1cb4397896e96e303e41528d7716e21cbc4b24b718c860a9407c8b710e5e25aa5b8cb710e5e25b25b8c6010d5e1b2c24786c90b8232ec5e6872f12e522b6642827e914b25cc154893c854b03e435786cb091e1b242e08cbb0c82190c6bb81f9054a180445684bb18a62dc463c88a51a92272c4de8bcd1381229645988a5179a22a263cc9a7113a35225e6cde10d5219141bd882301ea34ca5b8c2c70c021a6c17482dd05261b5c5b8864d11f223ac47f88f701960dec21886a904ca1614621464d8dae180434d8bcd0de6143449a89dd122a278c4c288a3137619325e6c6010d3621b45e68d9113c52f3655e822106ce028c6ac4b71935226ac54b88f2915b1abc36582a5115a1cb44d648ad8d5e1b242e08cbb0d961cb44e2893913fa22b448c8a6f05262f3447d82e919de2dc2537c2dd062229ba5e6c2db1156270c4c686010d36123c36b864d13da12a44ef83670a1a326a326c2650dae0b6c2c286ab0c021a6c065837b1b221bcc2878c430ed219345e68bf7194d19361b5803b18661934560476984ca161435581e1040e169c3b48830988711dc60ac8070f512fde30f82090bc92f36419879718f2329a5b8cb3f14df352c1a34395869e0d1c18c8bfe854b22c44e4891b0c0e0e546a5834f068e0c6453782a4872b123c16382e905ba23f414986d7072a27bc39689fb0976278454bc4310a1a028c3fb4395895e0a9639689fa81f303e445889c9141a377c35780f9141a32ec36586410c8635dc4b882a9127603ee6b884af095237a46f540f98d5e1b2c24786c90b8232ec3218d77054a30546f68dd101f203f41ca897312521aa41bd80cb152e25bc25d8def06ce19145f480fb1799) (ReplayFast.packedGroup 6 0x1acc5b6461b8b9e186a6fcc1bb0a5215f2677c5290df90b7e0598407080a1c544ed40f785be33bc4bf80f69b6b1a746da46759bf228743928974852b159438a428d852a19d41464dcf9b9e2874378872d1ac137e6397872112f537de33f8671051d37d635a8b669be7282c50c8601143d37be4b789750e4e25ea6e7c7231ac136de25b84cb0705360636f8b198df60fc437e490f860e243a04ec09d16312196188886487d314a43a786fc808722344998043037606dc49c83e9167e25146c08723128536066e78db687d3010c499888d034e095c1a343958cc60f9c32f4345870a1232021c88d12660e540218dcf1b02059412f8703068a0fa46014de38c5a19826dbc7011bc6184c61386e31b6d37b628184508087360402143e9825e213a021cdcf02d6010c1f483f502ca37b4096884e9bdb2234499825700be0d2c6f4c23f0cc1010e6e7804302d5378e30887009bc318b438d4dcf911a24cc6c08dcf0a4e06ec6f1825704be37841a44de3997e373e44689331b9e0e564a283951bc6069c12b4dcf92721c8c6e74de3869e0d2412f8b3e9bc3060402181609bbf13243674dd98c16374e1b38c9a9b9f373c4a14dd184b60d3a6e7c51d0a6236dc3708c26865b17b4196430d861a0afa6dbcb330df634a428e8611184d36be30886fa97f711145fd4da58ece1de40694da3897629f23d6c7ad052136864d0883e9b230bcc17a87191af31bac66a4d758bae35d2686c43d1a1a33026bac6b30d9935c62648bbe9adf02cc3634d69951e359e28c86f8980f00c408c4b8581462e120d0c02d03412aa63548c0686af0d5c55446ef813a1bba09bc003026d2a7621e8a9c9a831bac37386e91325186e20184070b71185630a83c50c352e1634e8b8488fb1adc23e4c9b8d3a326a648c5c71bb1323634f8c8c95471aa455141a189460682603c49b19212fae5738da286a70d4c6c84aff89362faa29dc3fd0a75139e1fe8c0686a31b74273401380260d42578caff15e133ee3548cfa9a6f126c6bc4a258b862892695c0031ad1325e4c08c968c8b171c3224aa9802e2aa23a0c9cd0e812c0e6ea8b02971b170c5c6476189263502160c6b70581076613581d88ddf09a43b041378dde04da678c5c51bc132a63538d6e986f1aec6e740f581e203d2612c6b919e12dfe3608b7e8b7b1ac42de474d80a21d32610c6b51acd29de3608a768fbb1b043ee4ba78b9a30824cec9131339264e4a689929317274c4c547e580461f92405c02310150e1e0118386870b008c1c242378d0a1a1c11b823f0bed1e162638ca88167309435780b313d61acc4fc8785092a03c43588a17186e2e9c6d789b91af2283a5d3c6af174e25ec05989eb0d6627e43c28c370d62285c24a843119ae241c507869f1af226e46df8a0515aa1fd45f24cd785d235c2612c6af174e25ec3c280b313d61a2c04c80a304fe0ba44834ba7986e1e1415486af016627ac35989f9092a032c21886b1142e1a84507869f0b0a35e44dc85db19ae241c0518197020a2e9c3be8c251409335e1548d7105de0b8c511895f04ca0bd436b8799972e1edc3cc4b858a1a335a58ac4f9089d268e1b386850df61bf42fc84f919ca2e123c2c6af11ce02cc4f586b313f21ac450b86a10f0a268c2ed8b149993161434f843106f6124c1b385a7170334ac22a49a397021abc47387850166230440589a297031abc47387850d6627e405989eb0d62285c3508b159372283c551c49306f610c434f85850b8a0d9c2cc882310561ffc3f0875308ee0e4422a80c1004a026408e47858d5e1ac450b86b313f2239c26589b906f61324502848f016627ac21886a10f0a283c2c285c506ce1664411882b0ffe1f843a98b80934700d457c47858d5e02cc4f587818d3e283a208c8230b310e4e69b87da834310440d083930c871e0408445619a9e03ba059c7850d5e268c357895f0d5e1e142b083891546239c3448b9d0166330425d8a051ae20b1c174892512f6068c3214aa38d12130c05c8cc08ac31e1405e86af141e1e1434489b9097e119c2978a231546281427c8d71058e2494305856095ab032c24c8cc88f0b369435789071b4235d450286b313f230dc3c28a2305d60b94492897b12be06743218bbf143a092c52e88e7105302ec41446438d5e1acc4fc8c370d621ad436284bf0986239c52e82430496190c50e48298d122b523c2c6af124a2c5435789071aea28146d08da50f0a142450785618d5e1acc4fc86b1142e30dc35086890d3620a41b18469091e12fc26189b911ce0dec13c80cb104615843ff867908b120a641486d705260b74398897a9053161434d859b10521bca6d2c6af1b81368635782c71b81363617286fc9b17014401880ef023d35d63578b9d09761a2405a8ad595aa33026b9c9db000a2e726b8c9a1173935661f1842a90c3279c21e89f484f316142e28594826f04dc13c83cf10c2362c161430d85860c341094d478b8e0dec67dc7ff105e33ec23b4d3f84ee20f2699c36708a933fe360817e873f12341cf848698f303dc6778312954f3754553438380460e0a5e7c313182e017a18ec27503d20c7414f48a585da14c438040fd8b0a33fa07bc3470692094c5ff40f5803203e46bb8dd11b1a2f3c65d88a51a6603d43938df081eb171c31086a318a603f45c6837b106220dc41287e1100e03d46f78c790976)))) (q (q (q (ReplayFast.packedGroup 6 0x288258dce771d0212dc35a84cb09863a1c4fe89ed135a277c7418b6903b627ec34f85850b8a0d9c58d87a2970310c41b38b8117191a0e5c687ed0d053a1e74086b50e5629646f74e858e4e2792741c0d710813a065008e7f8e5625da725c95b143d21761af885c836300c40d88118834b06947254e1d9c02387414e4e7d8b0a0d9c67285989cf71a7c5054e7991fe0dec4794e778d7e09bc6ea81ed16d20a7c64280df01ae044472383610fca08fc1e6863c9ceb1afc0f68b6901ae037c1378c85053e375462e82e5065e0d8411f87e49ce702b441d4e71831e066c3a847d78fae1e7a737c53d1a0d006e00b801b17d2229a736c0d7107939ae056883c9cd31b9437d4e6783622722732c6e119f1398e4dc86a51355398605a8c5a988b31145104e5f8a56393a595c0db16552f1e0f68bc69cbb0e544c54e5b837a06ac02f4e5980e2058a72bca1d0d4a27ca72aca050d4a27b2729c6e90aa61c5203dc07b0851394671189029c9f00145a44e4d8236048406e803100bd392e0d8805e908b001440a400180022112724c6df0e2d083e1ee800f041a1cec105820f1555391e54c8a329c8b147c4c54c1780be276c60b49cb9baa276c4e54e4385e6390630e85390e3538fe71f8491093a26aa71fc9dd092e26a2339c6730cce0d9c24e844e978b2f1435186a7127938f64bd86a712512f0e5e186a70d4a24da71dc8e70d4e231a6fac5d10bb60e122d6cdf50b5a2dfa71cc97b0d4a25b271bc6051865356e6ad86a30d4a27c271ac8e70d46237a60ecd3f183a20f2719c5df155538c66b2898a9c5f28dc4ed4c1f8c5e173c60f47e58b7e1f942db4e2d8b9e18bc2dc4e2b8e5e286260fcc1f184938a631a898a9c4f18d42c785be9c4b14742988c269c471474298898a9c4327d43548a1288071a540f68cc50b750e5e233839708d50a9e18f8275054d100622584010805387e373862d0e3d38760f4805e9c37147437e4e19888a1a6270bc4ad0afd385600288349c2700144204e1187a200141ad4e0f800a2082706c6fd163214644c54e0b8c5e30925a3c275168d382629285151315381e37582750d3131a64ba861118d138164ed87190e2e155468cc63300bd2c3e68c8b0e9c03007c010829c9bff176c4dc4df993f633c44fe4d4b89f2352a6adca170d5227e26a9c72f13fd352e2fc8b229a831b7c38a4d2b93c6313635489dc979f2f3c6264cdd91f21aa447f4cd993621aa44d54cbf942232f635489f298f31aa44f64c6b93de1aa45034bcf8d562f3a626c93d0d5a27c25ffc93f0d5a27ca5f8c93f0d56284207bc0f713ed2f3e354893681ef1aa450a4027804e03da57ec02715f92f1e0138d5296a7009c6ad4b3f804e34aa59cc027179d2c9e0138c78960b009c6a54b03804e2c9a56ec027178d2b0e0138cd8956b009c5ff41ef804e07ba54cc02716a529c60138c4c800b009c0024313804e0c4a51ac0271609276e0138bf093af009c55a49d3804e2cfa4e5c027167127260138b0284af009c12b49c5804e29c24bfc02712fd216e013885a80bf009c02f49c1804e28d24dec9430d5a27da4d3c027180200141e88c5a93272b7441e49698a3214ac4c54913997a119247ac49f094226b246ac07500f608023b9c5d1192519362ea86ce8a6f287c50184af13ed101e25089b4880b1ddc069440393d22414296851b18d5100629785190a56263a1dfc27505450b7e50985d71421009e01389d280b717443588a98804f0b7c0138407077e016c32689c080b70b7c013805b080614da02dc05b13ae32ec4e582df004e100420288d513921dcc2ed89a70e4e27146fc88f5144a33744de477380b6275c5688a3c8c9b009c16f8c530a6f1c9c4e244078e5225a216fc05b13ae276c36f82de87930bbc56143bf804e19041e483bf0c2d0f1e6eb8cc086ff07fc090405b93a6009c390805a86832e3452f8cf080b7016c3b98969078e0b44489405b80b632ec4e5405b86fe27243b98969004e167c2e1872113b60f1c6968a5100b6123c2ed81fd134e1cb41a089c5197e2b8c5498c5311ea193446a43418ee625a401384071a5a0d0c1a0872d138a12ec29b4407880a101c38d43c793b602cc1e347738e5e009a39fc37b08e10f1e1e483c7077e264c20284071a820c4438f40a98e7e1dcc0544cff853e33fc14e4ac3816e317229bc401080a15f41a782eb05d214da201c4c90805273e06b82a2804f101c2008027139e2b0c32e4b6f8d822dba6fec2e50df53516172827e993f21b45f6cabd04f12b0e01389cf0802101c0fe8660929b11ac23383a306e9243e132890e926702f464f461b85d602fc62e448b8d72351202dc405080e016a201c1c1091501762c2837b158633c202dc3170e35009e4e7802703ee07cc5f6402792260f241df8619139e186c4e58dfd078e017402d83c9080a101c58e8027129a38047028dff12660ca41328e070d161a1437e871b13a6276c2eb86b30db22fb44e085d7080610045df848f04fe07ec04c8461137a366c42983af06ce269a703ca5913a537fe7028e0704de37fc13f4e078d6a274a702c94d1c0225a416486f513a60efc1e383c905de263c16f85d71a4629645f689330d66090c4e08e0311aa35c439589c49c07065c52e4e018802101c55885d713a537fe151808b06fd009e17286e504e20b0c013837e9bfb01741e482129bf7) (ReplayFast.packedGroup 6 0x1ee62c186930f2e025c3df8a908b63044406a8e8c8b5f18c44e285cf03e607d42d885af0232025406a869900be1bd43e243d785061e143948a1911c61c0c22583d7046626d21ebc7b90f0a284c15589410e4a287c471882705ca33541328ea705061ca450c8edd08960e241c28a0b15ba0f5c77289f5168620f413d84450b3a03642a4813d012d39d61b3858519f91ee63c28e6b11c51cde6af898b0793149437c42ab8e521e143928a1f05060ccc1408a1911c61c0c67582e519aa0aac3dc83c90bcb39ac73a43c99cee27d421889210792240c50c8edd13a2266c2258a131daa3b642498a0b15ba16141b38e7d0b32142c27f8abd0e6e08242fe86250bc933ae62385250a2a262c6af8cea8f0b1ca43c2828309921b3c394880f18a61ac46b88ae705be3b864f98ee113651e1600c88e0848300d426381eb138a1e1210acee703d618c412a82410cbe184410a4ee7938a048408d803101aa017a68fc5cf146e16e40f581f5138a347c02f47859cd604822c4c58908ad08ce01a85d908421e146cd8377078a08ca07ec36701f90f5e218849307ad3b9624784b113ea10c41eb4ee386a22902770caa314113b6650985c514152e864178585164a2e843ac4e8384de12c44e48e831db13b7e285836d089d3b7636886d919aa0b9462386fb0a2a357a76dc6870bed3b6613784b10d8227245bf83bf1daf02b41af4e7784de12c473b4acf8bb22b3a76ac9b5098e00d4748883c9da710c4249873e9da30efc14f8c8515323b3e02f823f0cc53b3604580be95132a246a2808f06bd3b2e2e58c3c999317146644b8b8d7e2e2a141c72b0e060ccc392828314053b260cf87629d8f0914124876314aa1ce43c6822101392b4e56989029be30c044a14c4b84e2312a6d2c0171b490b6616382d705b2325268ec44501ca121a5f9c0e51079226613786c11a3a0a822a1c78b0ef90a0e141872b1d322fcc76385431d9237c22a1c0a3032e3b2449c891905aa1ca465d89ff13fa29645df86b3091e27b44fd843101961a7c2c28105199e1dec3be877f0f061c1c2a18a5b148a1f2c3d4828d08aa0cfc134826703c60dc412488989d931ad452c8b0c9d8f0bcc18082fb12723b161498ec184de1b941728ec11b552fce39588fb05de28a2083cbe917e6041a761c27d14df09bc41e8c1d01ca111453b8097047629ba760cc5d011a3b025d2ca59174a001a760c6b5077e316a5d2c0b1120119a63348ba49d7f04bc41e4e6785de399c4ca8531169f184c38048c985de2d3a141c42d050513be179830105f6231c46482750dca0b946d586fb0dfa2c64277832d1c9d2d463728b509d7b1bf475dcb19180214ca75bc36d08a1399e69486fd0df614743088e4e945f1d1440b442d885a25ec5028a2f150702cc7334a2f885a28824a9cae3173910b6517842d14061c944b7442d945e2a0c4a98a01098610b273fc2731081254e517896f12a63adc5df8b0d8e5227fa4a9ca2f13be25bc5418939060222ac4c689c3091e3adc25b84cb13da26b42188e7f12a61b641328def05de23ec4fd869f06ce32ec4fe837b0b8a16144298b0d07af0dec2e285850f2a310c41883d69d73214c586c7951886029c3d787db019e2b845864eb7945e280273fc2e51bdf2b8c4204a2f945e1cac75b8e7f177e37ba75bc4c31cfd31de21f8c7690ab375c233442d80b62efc42a842d1d2f02ec74d8e97088233022cec0030b393ad60be8558885b130c1d8c0350bb60ec41d9837308593ace42a86b31a2a32d454a81870ab20f0c28c83751a0528be517872b1cf5202e2ed803509962eec4058af89d632b8c4434eaf957a088467b844e9d53036441e4a2f945e1cac4b548559bea2152517ce7f0e5628bc5df872712e928be754872b1cfe123c25b84cb12da317c2828cbb086225944b9837b1cde20044b88a450d3e28ba754c72b1d5110b6216805303e22352756c201153209f46a74485870a1212755cae310993aa6571883a904f39ac4134ea785de3a964d0883c8d9b1acc22280d90d9a37d4244459d815a111406c811d006a22222cbc5970cd61672751c3ed0c2d01ee03d865e859b248c166890a9d430b9466a43938b920d9c1c9838e9d3f10c421a80d09cf71c8c4bc4d4584e23512544c271151138de48d83671221249e18082fb124d2b7673d89e695072a0c74e87739d02281454189eb1d3e1ad43b98a0f142e1a7c2c28bbb192626e41c285c10bae12741b38add143a27e4207837b1c6e249274fca211d032a0c53e8e809d3b3a6c7488e969d3700d400e80bb078d3a663958a009d2f02ec08e801f06be0d6c2344e958b8a26d2749c1cb023d2dce34f8b729d2302b406b811c848f091c5554e8f8bae3a32745caef1d150b9e17386fd0df60cb47114e8d95320802745c47906f626a2744c5d91d110efe00f802100aa015c70083bf065d343e3d1849706f6343a744c42507652b7635a80df15b93a1e393891e9d0702b41ae4e779cd6272636080df023a046c03989c8998b1e5c3df4b1b8d2e33145bf4a839cee2c6c5028a171d0627e47438e89098627ac21884cb1372123c507869f0b8a39f45418505120d399e3998b749507132c4dc837b098627ac2478a8301822fa44008825141e16142e283670b312a0e35a8a83173a09dc0fa82a295071ad408c8a831ccd3a260568b9c9d0f2c6c5104e83896e)) (q (ReplayFast.packedGroup 6 0x1f240ec8a870566049410c833f03360dba10cc585049208643b38cf10ef2208c74f875899fb167c0e982830e06112c1998e831daa27d476c8add1416124c1bd858506ce33f4560c8311002168c3848d0686df161454382b3040a081c10481270252050c3b1873915560dbc3068ac095b70c0471d81d311c6250456d832a9c770c043948703125a0bec66a827505e61ca43818e48925b1a8471d8941178a2f0c49f84b7125939267248e4b16de31147658e569c97238476588e29c9338d45b78d5a9c0305bc0418da49b8f1afc6e3478f8f1e1b0470080e518b5389e2fa85908f5b0aa43d688829c3b1ccc49c4e07895a0e12702c73313f9380e381833305e60bec762492785e60c044938dab1a8a0234427460394ee20f22d6c9c91dae16b20e8c2650db20744487458986da180c2c44da7904e238a6cec69f1b4d268e2e289a2952307dc5484011814200425c0c69f17012fde2e28d9c95071cac541405d8d5201722fdc5fb17ed34762488d1c93971aec4e54dcf8dbe2d026d3c5c51ce9268e34f89a28f331ab43cc4a9183da2a42008c36b00210e4e34f83929703124c5c04d9d8d3e39f2173c6e505cd363634f8eae9aeb12a47594d518d523a2a2c3c3590b0d343e3548d0e8b5b12dc2d64d478d76381202ec5c500b9347e3548d4697ef1b6c5fb4d1d8d4a39ba5e3c6bf178d100e3458402983f1ae460f4cd38596380a664c6a9199104b613b812c8d9b12dc3664ccd8d523b4a663c0331d111e8e35487a299631aec7034c9985d23672603c1bd180d31d63608d1c985f1ae47294c1d8d5e3922153c6bb054d2d1e35d8b4696e71adc7134b678de2373a594c3ef06e92b6e4ad8e6b18b9220e0cb80a3020913be125892086771b045b342ab972e32643b041d383b20a0c225833b03a632ec5038729141235c42eb8d2311ba327449d89ef070e032c15589af0ec220243db811505261b941728b288557175c56d41d385060cec0ec81d309de220c155470589421c12441cd231ae22efc52c8cbb091e1a144c088df127a233406588ff0e0b065c0518cd316e513be65d8dbf13610aae65d87291421074e34f82830676076415584ef0bae32740e988830e092b6e2628421199a0eac34287b8910712546918bbf14b21314342892f119a032c4798197014604143bd877d14b6291408a8bf9052613e46c641d389de0d9c2e284a11a46161434f81d914b21a14441843113460b1c1728293124e1b6456d8931111624ac6d38909032e028c0088baf19922dcc42985f90ffa074c37c87cf0f2213e419f818d1d8d2b6e132879891070a0c52c8685119a0d9c2e284a10bae327469185850d3e07644df8989126e245c18088830526099473a87af0efa0a4414781e103c623e40cb80a30022042c0168ba2919b0bbc677488385ca1bec37e8b19106a184428a800489df0a0c629828309de1ca46df89b28e0f17a42c847059b7e26aa277c70509de34dc250869f127e369c0518b808e0b0a0c5b887050e5226ca382c6b50d96123c36485c10b0a13bc1bd84110e0e1c146638ed2882310c41b386b50b0a1a7c5d0841089df1ca44f942ab8b0a1a7c141833b03b20aac6df8c53183a35c45df8883119a234c46388d911a2123c56d84ef119210c42e2836706f60a4c46186d904ca3ae260ec2831b7e1ca447089b313e6132455142ab9a460aac5ebc72911c10cee19d872514190cee14182410e4a35c4472833b0bae32ec61e8ba9142a250c69b89b697430dec3ff8bd717412dc62628d1a96a3064c7644b4389262dca0f2c79d03c9263e37086e3131d2ca637d86fd1632184428a884495b71b9417286fb0dfa2c6430885151c9d1d1628a898e8a6f14a45a8433b8aba14dc6ba89f685571ad44074215832631d2068c54101a1074615881d103cd076614187030666085415482ab128209bc19d81d9136a1d142ec842119d60bbc48181970207040c35f81ed17be3b42081cceb05de240c05186f11c9610842ec8edd04de03c4381844b107a2a445ef8ed114ee1a144fa83870f7212541d7802503f6198c33287850c3a1bdc02c823f1c3a07140608c63020614e43bd88750e152a460f481f30f09271613e8cea8f732ca41bb47858cc61994308863e8e8b0aac2d8c7291431076610a82ab0552250419d892104de22ec07882830e06112c19983890e5228646758a0b15ba0bbc172890319aa20f40ec86bf03da0a7c6428e471aa20cba0ecc0a306ce12845098ed90b0a00442cc81d9105629dc3a98b7313e9004601d802b002230ba0ecc3670b0a30c41b381db03b2274445c899b08a2115428584ff086a39d43a288310fd6189456d41d98b0a076420843d784de0f5c151412d81c204b404b45af996220f2263c6c118390f5e045883c86770aac195c725143d0aae199821501ea1ad407882830d9630f4629848f098a170400c8cbb0e5209bc35a8a11136627cc504837b0d3e0d9c2c28aa903b62dc2120c7250e52286a10ac2830e521e1447188bb1432209c1eb85cf042a26d4263803504823ab210ac78505561ca450c83d70b9e0a0c3928a1f11c6209c172870306660cac76e88bb066e0cec1c48e6b0b5e085441e45af8b9e112c4a08add104e0b9466a8265117612c44fa8383086220f413d8d1f0c6218ac4e285af0b620464018805f0f7216ec3448685012e04cc6af83c90009) (ReplayFast.packedGroup 6 0x248210ec731140107561b98e1083a7003468a872b03aa1c0c10e8bc303a600344ef84bf177e24b210ec00d03aa346c25f872b0e062a820ecc421198e2cb20eac1d5150a07620eac00d098a2ea453e87c103a907660068ba9048103f66d280d3040a1dd4158826b0e71003610e8e99065608743b9832b03b2003413e8a9c801b087402689b50656256c1728cd512420bbc481819714160bec3948a190db20b1c0ec89d11172266c078833313ce2b742508367014600341228249065e03f427c84510fe61ff43dd879114aa09ac585432f8e061a8435186a7142625040f683d714dd003605183670942065c36c833f0f8e1f243e587bb148a1dfc22a888302161a0401582b31b3a0ac4092800d040e0d5a07eca0b13ce0d9c56e82e519aa1b644ad82c70e06090c07e86f90bf2357c30884430a9213dc091832f1282099415987bf04422af467b8454865f09bc3608a6f0d320f5c0f6859081fb0b9466a86d905de256c38186e10dc61bd44c5841b0cca19842e085cf0c3a284c31f805300b207142be853901fa1c2a17dc32b05ca076410e804d0e060ccc15489410d823b0a0ecc21d1d320cac10e89b5009a27d424d89d11172266c38183330f3a335417d86d903b216c467582c705de24844818197065e25041548265019629745cb824504921ec43da87bf0f062a1c1598109020a081c09280810ebd0cbe29088bb04de27146eb846b06ea184c5e5841b15220a7c6428a991bd20cba2d8c21d0b610766195821d141626d402689f509361c0c62289e70e52076450c8ceb05de240c0518705168603040658a45128209bc6e38a131db216141bd8ac08f3b0cac10e82e50ee733ac2d84709817a3afc0b245fd8d621744363421d8bfa0cac3818a851aea013419585fd150a1dcc10e80f117e62efc00c8d2314b230143428cfd19aa1e743818bc30e5627b44fd893913fa099406585850b8a0dec5cb87b30f6a1fb440385a30e1211e267ec2e51a8a118437e4bf3865617f44968a85897607722feca850bfa1acc52c892c97af0bbc5e2c9a1109917f602680f1099e2efc39485fc950b0874195804d0e06314c65d8a851ab6074c4ee89e113c6126c2c285c506f62c3466a87290fd60aa413280cb172e1ecc3da87ed100e168c3848d50961b1b9417282711a8a1bf458c86fb109a1454046800515b717b41614aa19caa074c4ef4a858e06398c0e989a88bfb17f40e989e4925b1cac586421d843a0caa3f5c9351a46279210ec6f11c060872307c48d150a13da2ffc60f0bfe1faa493ca9310791fbe05a883c8e4b2fcc6e3432b8e4a0caa20ac7550fde10523b9c773135a1dcc24c89aa921f162c2d14879946e017a42ac6b315291e960658a5b0ffe1e92414c33301e91f0639481d30d4e24fa3a5c0c103b6343a392c7250e961f0425d8bbf04811f063958a028e7f1ffc39f47a59a862e5a3cfca93110d1e7639589ac8f3703c400c4779895229f23bbc4a90d6634323b9c4a3093627b21eac69b06ca18241ea8c3289b7136c21b84708e971d2c3518725197628523a5c1d30e4a27a2352c6a5178a2f0c2578d348d4b3b2c6298d5a8bfb1c0c3948e568bcb144c72240af815e20f22d6c43f1abd0efe31085c70b4507762908dbf0d961a24342891283a331dc2908d5f113e28fa0cdc6131329013602687030666066c0e881dd13ce22ec4a080bb0d4e10b425e8725143e148442a41dd83a207741b7c4c3067b0cf468b8e96867b130c4144285806a3302119c80f0d122a8210ec9271be108665c78ba90d1233020eec04d03a2066c3818333126a1a9c2168d7103ab1ca44f241d1809a235c4718285177e2f5a0cdc04d0e060ccc0cd81d113ce3a7425584bd188a3a020e8c19b009a0ccc69286b50e0632ec40789e30d461dca0cdc04d11ae238c35a8a591b46238439388da816f02dc056888681a3035c41a404d8e06013435186a701a2238c6228a131282037c0c7c26f1b8d034602686a70d4a1a8c35087290e060ccc49683bf01a23b2c3508e3516da356a068c26f11c227cc50884b70b5a324a026cadb03a608645098725143e0a0c3948a1919d624841728cd505de240c1638edd13a2266c45d88b911c60764381844b0666173c56e85e512820994068824304920cf4122818f0f7e1ec408a890f0182076c100827d107a00c4026816d019e017c4fa86310d7a12c43318bfb0ade046a026c767009a1de43cf819a831f099454382b3040e082410b8127024a04a4026875115561e7c39d850b03a2029c3d7878b029d03460e982830e52286467582e519aa0ccc38188e3142617944a082651416112c56e892105de240c1638edd13a2266c45c81d9001a1efc3e087bb0f7a1ec43d287c710f20454487833f031e075410281dd04521c2c068807f1079034616389d1133622e410e821f007a00ec2fe873b0e721f9c3ba80d083ab063c73887770f3a066e74f81e703aa1e5a006c265150e0acc1028209024e0494094800d067e066c738814315561e7430681d104461e943d9400d84ca2a1c10382050f8e1f2c52d811503a21e6c3cf8739009a029c01d8371001a1d2a10cc59f03a61c9450f82830e522864675892105ca33541778903058e3b744e8899b1172238c0ec8703089633f44a0826504662b7450589b50b0a17141b38d9d0f5e045448781e3043237343df42199b3a))) (q (q (ReplayFast.packedGroup 6 0x264e2d586f90bce264c61349a7934e179c59185651a59269e006874f0b560ccc61385250df2264e49d83e7197623ac051864101e224f431d864500a624bc2628b2c854f36ac17282bd054e2c642f980048b570bbc62086fb0bce3892197c2f3065e1d7c06085ab18b628622d5c26f001a304c35d874f092a10c4237844b01e22c842d58b5b0e323884481853919ed1d7e1378ab6865f00343a782f30896269c197868b0d5e250450c82f519aa0b941738ceb1d762982197c2f308de3184006874f065e264c614875f13fe240438c80a30a722dea3afc00d0e9e125421882f30e3214e466780a30ebd264e3a782f305de346449f82f519aa09c44c94d1985de298437d851d14da357a197c2f308de3184006874f092a10c438c8b170a720cbc67bc1970146333a630cbcf16422ffa197c8eb12020bd466a82e5065d2c5e17783e8934f032c4d3479d832e028c13786bb0e3214e46308cce8e5308e444c8a1f0e5208e450f82f3001a09bc059879c8e5300340598239128608e417a895d04e22c5c065849505e61c6429c885710121d5c4418729120911fe534893908fe28024a8c9f7143e314c501489992a20bd41798899126e27d462dc26f0d761e725adc2ef18b516ae35d87170e3216ac53e8c3d0aca194437c489991322d6c4a84cdf8866114a5adc2f305ea2d6a62dcd2914c21c5c276862d188b001462d4b5b801a1d3c5348b5b188a11fc63ac73314013116006874f14d238725adc00d0e9e269c263847f8d7211fa4d3caa1128122664a882f505e608e44fb88991285254666a895116b6269c39989ec934f254462282f304722c5c35c827105ca269a622cb5b0c8208e45f9cb0714052d6e11c8b1705e629a413889f705ca2c6437d86fd057a17b45ad4ba38a0a05324d3c2bd0e2e2c644d3495185e608e458b8951143627cc4ac82e504e21ae415e8a19183a36044d3c6fd0be6269a4a8c2f3047225445d186b914b12e8e17982391746254658b89f712a20b941388a6116321bec60086111c292e8e11c8b1719aa08e41798b838d721c5c31687190aa6287c4c582e516312d6e28a8e14962f1b7c375895c95b700240174a9d8dce1ba450c89f512062b6c4c545a59686337c666438d8b5216941c6837c938b26fc4e24a6f933622e44e8898b07a62aaa352c431199d08e6006823914de1b4458b895f05ea2514510800d0d4a1cc450246a5801a0ccc33a8ba90d4a3b2c4dc8a17187a314c50784a10b822a7256dc54d0e362b6c317801f06892c5e537823905e6335417a872f162e1a143488b5a95b7106c2938ada96df12bc2454b5b8f3a2a8258bc3370e6208e466a82f514de0bcc4a08a0116171b9c37486850d22131c61b82a113ea12540204adb8e3615f431989c0944f27042938a62868b1534342868f144e0d12020c98b13ea10c402080e110792b0662984c6957f2e2c7104aaf8e321c5c2a88d1894df08e4006833319aa1b5c17a8a6f144225143988675187a29f45028ba90d4a3b2c2e0848f095e283c4dc8a17153b10444fc4a6f8472335417a82f3001a1cc43978337153a02cc5378aa194da24fa54ec9411402286413786bb14d2359439587190e2e10c424a85510c6618b44c582a1008322ec02f80f1018205fc6158b8512062704293804102c52a462f785908b5709bc14f8a8b0e321c5c61e8a7d1966061c2d584cf0aae17541e7863a88ff2a2c38c847f14f929be137879d9a4230f222aca9908a91d1612184548e530b8c4c94239801a1cbc394800d066608e433a8a21057f02cc52c423986720cd419b872f0e6209c434e82f3001a2a4415f823501661c5c11c82c502461e74051850d029a1e341108bf90e8a29b44ff474594d21d12153c4f5155d08d64818a0114322a743958123086212541628b850182032c4a082a7181608d215fc271057e0af40918a6f153b1a744818a0101461434395814d162e2fe2548c2f3001a16ba537c0b312b516be0a085ae938b26244538aaa93271bac38b82390579256e11c8716925b0aa441489408f831c6429c8aee8e5729a44fa45af84e21e7439482bd04721cac2d789028f3b0b8c483877392021d7e53689028e8b1bd44f9472b81661c5a394c6850dd62e0a37aca6d13e916c649280f9124114de1358207150d0cbe37286fb0dfa2c6429b832e88ab00cc03e43d78dda2b6a166c2cd05ae2afa1abc6e11089066e0cd8700865f18443a2432b80062d22180c26f16dd0a0e147829103c607845d142418482240a081c2ef124d003600681d31d31013663a883c801b074c195804d001a12e43948a19138a0742026c1d313ce1ca450c832b15ba040c4a086a70506013448182ef19d501360e98941009a065c0e9872914320034353828308420cac18082a91dba33ac16382e519aa248413282fb065e32bc4fa8357077a0cfc3e388750e1618742ec865c86af357c37b8b5a85f7123c25687ad019627d2081c2fb03a6279c006810306ae0a0a081c00d03a6279c17d835702050cbe1638421032e14e419785790f921bdc19f83bd84862cda1abc7030d4631144c98a12865f29143c5855d014627444cd85390af213e4292851517f206340a6814f131604a401e85df07790bee0e989e7001a1c0c3958a01095a3114081c1d30e522864006842106560134381833304de33ac1778903032e1764081424185aa) (ReplayFast.packedGroup 6 0x87402080f101f20104496844b01e2240c7528e2b120622ec1378c371382225c22a85270a2e057c4c582ab0c5a109c12e84e3146d225e45d86bb0a9a16ac60b445591762dec2a5855100be2a64213889709a630042ec84550c5a1f141fa898a94930c9c2ab49a7863e269a280c5011d6d1bd635c8a690a9a1bd40bd8d41047e0ca237ac6b914d2153463e8a431a8215f432986f48ee710a4330460f8886154c30746f587ce10aa020c6f5008223ec399877292bb2c743088a0880831bd402049518d5a1e92427c17b06510106020800d0e9e34641778a2913421ccc00348118e66286237ac00d00822c5c4818a6d120223a44088c5314fa1314479848f11f232ec47e88ff19ba39e437a4811801a2c5c05988eb19762e6c6df88fd11fe23e469b88f28f3310842a68e1685571aec45d898b13b61b9c557417199c20ca207bc02d00560a0a020c171008229b45f98171055601044918a6d143615746298cbb16e2254407b8a15136e1254506837b0deb181464842ab82e2010448282ab1406190e5368b06855704c44a18c4b18a636fc65d895d13ee26dc1558a1480371ab434e801a8bc71cc46a945318c860e420b8c04102e229b4397890083af0c7c14f401b8dae006a0b8c04102e21cc45368d5303ae12542988a6d14fa131461e85c105c6335436b8cbb0e5e10462378a091366284465f84108a632684536872f000d075e39881d706b329b46a941d798a61bd42984171808205c42f182e319aa04c436b873108de1a740068cbb179e006c3978aa080371254218846f019609941488caf0f321ebc3da83fd06b21ef4522880705620acc00d81d68bc700340598cbb0d92176c4d08821109e205469b8aa485570994155417180821cc45368d5302e214c639789f282e3314c020cb5b02e2010450f44e383fe01f2020c731140209bc2f1846f092a38ac13786bb01e2240c45d8c371382112c020832713b62a642d584270e26198c60081ff09a601f40af858080831aec1378c371616359438b82a10c5a01020b8ca1f0d3a04c400689d1133622e4481894105c6335449086d704ca1cc42988431092a32bc5cb87af0f7a291415882b30412081c2718171102114c60988cd50e6228044a0872f1432099448188bb066627d435c854d153a2aa434786e90dce262c2938531183227044da823b1416307c50983850d56367424687af14912aa62a688bb15512a763988a01153a0a9a58fcda11209289e1378dd48bc71cbc50c87311402240c45d86bb13ea15342f183250b56276a2f1cb1f14d116ae45d89c114c6289c28b898b0dce16aa0ebc4e302e2178c0eb88118a8e204469e8c589827182c5054c018bb228da5bdcc6309a615ea5adcea512052c7e3978a9c956f0a9c199872f1176240c4fa8a190a9a2aa6612862d047e0ca44e081810a62262c2218de4919b0fc42be4781893e28022d5c7150c5a0b9c298c52718cd0a9e4fa8a690473087450f4131847200341538b1f026108e62d5800d054e0bcc0788b5b016608e4496826f197635dc14f8a171372076c5548a0e847304c40068b5b0b5608e41538a2305e61e0429882e50a0a257c50282f5128a2a2c53e80c1098a26e43828a0e8f0304c40a08b5b001a08e41538a230e9e0bcc22580f10f02281455b88cc8f0304c40a08b5b054e0bcc006844b01e21e04466c95f05ea25145458ecd18b91e060988b5b0b5612540068239054e288c17983331b563b04091894501960bda298c131014600345ad85ab092a0a9c11c8a2305e60b944af82f5128a2a2c06088830efa29143c08bf882630a9c00689070a622d6c2d5846f0472288c3a7844b01660bcc17788cd18822c64098851d12be35cc17a85e9128a09bc34c89a1089114c600682a70472288c3a788c105de1bfc298851d1ae626841e64b5b854e00345104abf8e662872523c42f148d2a460cb80a302991e3e05187571522042a2d5c2a7001a08e451182f30e9e16ac3c789f89523028c0cb87570f22220c0a6814f00c638022d5c00d054e251417a895f0472288c3a782f308962afc098c2711b560b942d5813116322a4437d4abf801a0a9c4a282f512be08e4511874f05e62ade13882e50dfa2c6437d851515230cb46b949a7983a2d1c0bf8d9e932701a40174337893e27d45348a00854f0cdc153447f88fe280438c87170aa203ac04a8a910d3124ae07c8a1e913328046758a18866b311c37d851d1abd0a9e19a82a68f1f09bc3c74729995a2412153c899054e1ca2445ca511a5a199e2ed84ce89e313c434c45f396321bec2f382e68b570b9475e432f8a4a2f2a153c2a705e611bc006874f18b609bc35d849508621c6438b8539065e240c0cb80a30ebe030455f8cce8a872c6437d85e713150cbe1778c410df6179c71142f78346028c441854317450a9e006874f05e60a9c34586af12820bd466a82e5057a2c6437e86fb180217b44c542a7934e0cbc006874f092a10c417983330e321c5c29c82a70be6335417b82f905ea24ac44585ab11d6065c0518883199e1df43338a4517ca24e46b289928be709c46d582e5057a13d458c85f305cf0f4462242a785e6250417a8cd504e236ac17384f5054d269e19780cb1c3a032c006874f12820bcc60e80b30e320cbc6b289a6932724242d588eb014624c43c5899309f214940a7814d184e00e401e81291c65)) (q (ReplayFast.packedGroup 6 0x1d3c04e854b17c6039a04ec041028200bc006874f013a27d415380a3032e04c42258d5f0e6e0aac37c862d084e13e4330824302bf0cfc3e48a4515ba2fe2073c09d070e22ec35d844b01e214542a58d6516462dec38a89db0ca2194c039857909a61ee41d7409d854e057c35d854d14d2320c19387370a2a0e7a034ca191336274445c80410146065c0988a1f0d3a143404e89f5086212545fc8b850fe61ff406487bb0f9e1d5c3c8833f0216053c034800901ce1b4437587f719aa086c1ef873d007e09ac3ad82b1044e1d52073c1310082065c50f850d01461a7450c809d13ea2fe43fe87cf067e090c24a8431117600bc35d80e70c5e1c5c18f89db19aa109c36b86610bf21fda073c041032e287c28680a30d3a286404e89f517f21ff43c8814f092a1d5c085800902621f3c19f8069152210c45c280c50fe6266c4e888b9005e388450980e702be335436b81290fee086c1ef873d175a31ca0afc6bb18160c7c71840e79426286404e8e210082065c50f850d01461a744fa8bf90ffa1e440a784950eae042c00481310f9e0cfc0348a9108622e1406287f31336274445c83d301ce335436b81290fee2eb410d875904d61cf2073c041143e00bc2ae819702820c7c13a8234818f164463d409d805e1aec2a68c830082050419980f1018e1a3c374898b0836027424784a10afe15e457989b501ce071403b815e813b00bc35d854d19061ba44c588bb09c600bc3758cd508de010450f850d0d3a266c4e888bb11720a04051819702620d144ed8061049e0cfc3e4809d148a2e7a127c041005e0d143868a130d76153464186e91316106c368850d04860bec604824f183626d21a2c6eb19aa1ba436886bb0a9a320c237850d0d3a266c4e888bb11720a04051819702620d1438d80c101ce18cc5c2888300be1a04219877b0efa018404e87bb0f1621a419f82b1031a1bcc11385e114dd031e01786bb0a9a320c45d8a691a8e109c063848f094215fc2bc89b5146a057c4c5844315e60a6c5ef415f878623b2063c8bb005e351c2138a69063e382c35d854d1906287c02080c71316110c1fb8681170a03040af848c87ef287c66a86d700c211bc286869d1336274445c8281032e04c404e833f05f617e4379886710e61eec3c782270561027636b850d0d3a028c0cb87c9013a1e2c434814f07be1bca1cfc4431c16153460d84f7070a1f7409c40c7805e29a418f8cd51176351c030846f0082287c286869d1336274445c82810146065c09883d3018e1a0413584530ffa1f3c3ab87910f1e0cfc085814f048a002439e40c787a6287c0178a69063e335445d8d47084e0184705854d08de01044cd89d111720a040cb8131018e0fc404e82fb067d0836246839f0709027636b850d0d3a028c09887c70f921f2c3dd878b0efe0ac40c68883148a114c04e8433080a083217dc3bd070a1f7441e40c7943e29a418f8cd50dae22ec6a384271c16284c2a6846f0a1a0a0460d8a63136a01bc063824f8bf2282c1b385c51935031e4e880a3032e04c41fb8363124211443fe87cf0f1e091419f402f8082031c28b802f048f00343a780a3026225044fa849501961ab43d688830cde09943be8cd501ef29141728da917f100be0068041018e145c3a78a690d7215346a0823f0666250417d8cd507920ca427c85250a2a05b40c2898b0bbe18d450986ab14262504132899b13a222e435c854d0a2e350430e80a3032e04c422580f1005e123c2458af306f210bc56e8a0b0b8616142d1883910621f3c52288250f2a0cfc2c486dd049e091a017ca1304ca266c4e880a3032e04c4490824b067e1f1c3e487cb14b61e2c522877f051e053c228810b03c6018c00780f7005d0bee006874f05f60b942a145178e5e287a1e4c6f516450e36534854d0d72350411f8c831c160a9c1c6884f06521e640c28385091a1a5c22182e6871b0a9c35c854d190629a4237832316a60bee28a844309ee0ae437e42a78c260f22128ca5b0eae09420afce07090d031e2ae80410262003407889411432031c3a7889902be27d4172849501961ab466a82650f59057e35c854d1c16320c39b851518360e1430740c7943e286445d89410aba0104098800d066603c40638cd5003627d435c854d02be123c250848b136a0e04210879918361764467884f054e35941a2871b17c205e43f1415f93ea1ae450c854d1906250466a8265117604c41c6868f0dd2262c2718a1302be1aac5c280c1091a2bcc17d838489c7106c31785cf072a1c6c32e8a3511990e364fa894119aa0994286869d1432266c4e880a3032e04c4199872b184a382c3198a1302be0ca4355845302f61fcc3fe879914b61d5c4da825181ee042a063ca1911762504020844b0dd6031c24784a1092a26d44fa872b08421e642ec89d7146a01cc3328d9b0769031e06389f50862032c5c240c78dd6143434e8a191336274445d88b90146065c098846f14d2309470589d70c3a284c03086ab02be2e1422980c70fe61ff452d882f0f9e1d5c3c8833f0216053c27182510012078c1418df7071a32943e944e38a1a028c34e84530fe6296c35580611336274460987f70cf600ec141415f94261aac2a686b9026210bc340815f0f5a0e1406082fb15e5057e098842f0d02123406087ac80830104078815f125603e422acea71205057e02080f101f2) (q (ReplayFast.packedGroup 6 0x290431181de813b1454292898b09f22fe422989f5085e153434c85ef1a81020e13786bb08fe0a82017c009125a09bc45d802f0c5e2e2c2e78e2e805f002445d892d008205040068a13005e1d3c04e80e7084e09746af8de30e6d00be004899b13a222ec45c892d0082028c0cb813101e224ac34e850d005e17e4041831f13b6335403086d70de61fdc433887310da1a0421984350f761e4411082b1029e0634107845081071a7413786bb0542030404184310d522fe43fb87f30da21ffc3e04083958227d2017c04101e20024495850d0d3a22ec49680a3005e0c9c4ed8a990f8a17042ec89b51416161401fc36718621142017c26f0d760a7c0f9826f186e1aec45d8d65053e2b0c316898b083607dc332400f8e2613a46048532801300bc500873300121aec0068041005e08e43a78a0111761e040cb8a19001e2c843178ce1064a1c5429c8a990c5e141445d8b03136a282c6278221103a173c5188562801f01040178a010a0a028c0cb81310896003c4fa815f1432284c00789f5007e002435d800d008200bc11c874f140222ec199814101e207243c0808319061c6438a831f13b6187466a818f131609bc2758a8c810713a42ab8327030e1d7a01fc041005e08e4500850513a21e04051819708962c8c2fc8add141624845fc824504921ff43fc87570f22294c441810b029e33c40648ada801f28640048281001a010401782390e9e2804282899b13a222ec45c87810146065c098846f1a8e0184099833f0f8e1f243e587bb0f1629143bf8ba3029e19a42288883024605bc04183dd001e034c3ba875d007e03f466a831f1b5504ce0068041028200bc11c874f0012286403188bb1a8e11bc35d8281140214144e8833301e207243c0819702661c5409b86130ca6248450582450f1e1ff4627822b136904de00486bb001a010401782390e9e1c6418f8cd50e2a187464182430282018c45d8d4700c2284c50085051336274445c833301e207243c080a3032e112c0c7898b09b2110c0e780c10532220c17b8c7b0efa1e0c09285830f1629140a7866908a20f7409b41cf95e6123410684d7073219920c7c24300c214144cd89d11172028c0cb83d307ca0fcc03e802502161df43c1878b148a2e8c0a7818d0cd211440948127001e2eb409bc921048a086c10b8793155504ce1218041005e286400481410896154c2998c090e26131a031c6bb0dfa2c8c3088d5f0886154c27b87190572073c13b80c6801300bc5008811008200bc11c8247001a1d3c45d814108960ccc03480090c5e3384617853315323022004c941008200bc5008505133627443c080a3032e04c450986ab02660cfc3e387c90f96296c3c58a450efe053c085800900c60a0c337868117c904ce020802f0472091c35c8a13031e320c099898b088600343a787150c66187438c89410d562804282899b13a222e43c080a3032e04c41998243026e33541948185091a08342438379070a0e6433285f91242282c12282490b0a082c3d787b30f161fb452a81e10b51082e13286ab01460a3c14181e106e229546c6878c826f01040178239048e1ae4509818f190604cc4c58443001a1d3c38a87190666050403488bb01e207244eb832304161bdc329813701d212341c2822b808a1d12105c02f047200343a78dfc8267284c0c789410d560ccc0208141005e08e4006874f048e01a45008505133627443c080a3032e04c458c861307ca082c19f87c70f921f2c52d878b0efe053c085800900c60b94099420b8d72003411c874f0e2a18cc38c833301e2112c1728329030a0ef426b8484831f0ccc0208141005e08e4006874f048e01a445d844b0aa615546af853307ca0fcc0c78713153219820c7c9410d561ae400682390e9e1bc450085051336274445d87810146065c09887170c66017c030818f0f8e1f243e58a5b0f161dfc0a7810b00122e0c099418f80c21aac00682390e9e1bc4500850513362744199814101e207243c080a3032e04c419f824300fa0094085877b0efa296c3c58a45029e11445c1800f02673354132828280d31ae437e8b231abe30bc22185530c6613dc38c82b9039e04cc194402f801a00bc03485170e9e1aec45d820b031e123c2508495066e26d44fa89db0702108c2a68b550af21c542928e28831f010401780690262065c105892104960cfc3e5877f031e220a105c99b13a222ec45c800d008200bc03485170e9e190435d80a3032e04c4509820b091e128424a8337136a27d4192831f13b6108c2a68cd500c21c542bc861d0c7613e42ef84ef067e1f243e6878b031a2a440a781270252248401e803b155629040efc20503be08aa105c99b13a222ec45c8041005e01a428b80a3032e04c412789f504d60c7c4ed8cd500c20bec27c85250a2a262c2ef84ef067e1f1c3e487bb0f1629140c68a91029e2fe43348451024e04a4007866f07ba2904158820b15550bee0348517164617e4509804100d2065c098844b15ba282c490824b067e0aae3e488251af509ae12789f5086238840068041005e01a428b874f0f39093e0068041005e01a428b874f0c821aec05181970262112c2a68a690e2a0c9431d85e70bde1be427c8add0d762484125826f067e291c34c42358bce185a0c7c0c1031d089e51a80730401027635d89db155d01a601786bb008205040068a1900d2) (ReplayFast.packedGroup 6 0x287c7158009140201bc66a816f13ce148c16b8141017a282c0c1868f113e1ba4373846b094a262c4fa841b07da29ac52e4183943e1a6c30589411c560024500806f19aa05bc36b826505ea0b5c4cd89d111762adc5cb87af0f7a209443482b105661bcc10484df0a220f6c2cd85830b0a284c3178ce1178221e20b7c26505ea17042e78a1314161aac2c2860b0d360a443d587ae809b002450f872f009904de1668cd5001229b4099813702bf051c3978a02828f1c0c0598b8e826f0024199893513be365c6298a5d13b904ce38180b313ca2e3c4ff40e78012039a098c2f31b221c5c085c5390c3a2bfa073c2e304e226840c1884c80df279c06080cb13ea21842528af4809b279c3818a010a4622ec17180bd0b5e20f44eb812f00dd00260268009001a039c5a540f7848a264a037c16900de0592041ca2f0a8d0136026808301ce03dc00680b319a20034059874f0012112c07882c70df61bf46c08a6d1a5a185c26785e7052903de0048963001a1d3c00482c70df61bf46c0844b197609c4629870718f614ca073c04d00120b1c006874f010633bc0a080b301ce32541648cd481cf0504514827104fe1ccc5d2408380120904006804d00120b1c1f48a010e9e0cd4408404d809a0024166800918961ca2026c2d9001300340048083140a013455f40838012003404189f9009a287451080e714462c5c6df8cbb120e283c4dc8a25142d039e004804d066619d2041c009001a314c510404d801a00240178a20808313cc2ad402f801a0afa007c31f098d0026078800901f20024007802f089603c4445402f801232ec020800f009a178c004802f001a09bc0598141089629f461e89870e9e37ac2a9847b19961c1c2c886f9078a14ca026c02f1a460022017c02f19760022017c041001e01340418d6b0bc600240738b070e6624fc01789f281cf35ac49c89ed005e280a041c04d001e020c7028a1081070134007800d001202cc02081970262345447a86c90bc6261c0418733127e26cc355800d0e9e02cc051819702621ccc4cb89cd116e28240638b7919aa1fcc3fe826504a1020e4d689fb13fe246412580e6801f0024007848f14fa0024007848f166a125425080f10bb637d45b789aa802b028c34e8d62801f002465d800f001a0024059826f1baa30f42e08a7d098a314c02080f1010603dc099898718b6269c4ed8cd500c210c4137800d0166028c0cb8131026e042c53d89b1134a244466c89af04960cfc52b87c70f921f2c0ed882f148a1dfc6b68c5506a2220c30f862301920052085c0a3032e04c4199810b0c8a2d0c6ca8a4c821710c4051819702620ccc45789911b2631ac50389c7067e295c1bd87c70f921f2c0ed87ff105e29143bf85a717d2042c335858d0b1603140158c551dc504de05189b3142228243828c65199104ce2188009187a1704020872f170a03045a38cd50dae104207bc0830012003c53e84c518a601040cb813113e626ac4f8833313de245c6cc80e78c0a0cfc5338cf081070024691800f801232ec007402f801a1d3c051813101961ab43d68883005e19bc3be80f70525003e0068009016636c4078833300120034059800f0e9e01340418bcf0082028c0738133127a2a844978645127504ce006874f0166032c017888305261dec06387ff11661d8444e40e7801a002405986c90b822f3c3a780410146065c0988937137e22a44c489f3135627c44f7869f0b0a0d9c0638cd504ca039c27c84510fe609443fe40e786662c8c2fc85931b32292c41640c785ca2a2438386fa810715342578b6f193a29a46a08385047e30b41cd86fb0afe0b94427404d94da0022017c13104ca032c3d6400f80120104536800d01661b244c385db18a61cbc49f8a09136627cc065870480130024496800f091e12543c089f50a9a0132007c009125a09bc35d88bb005e280400781ed171632144ed88110c5e173c54c88d50cc5003e0208009005e2804496800d01061d3c4088a1304de22ec051844b01e2003c2fc86111abe282c2c280e713b6031c26889f5070e331c4da85c5175d031e13780c681cf1aec38c870709e1003e5098a010d7622ec0a0844b01e21be404e832713b62a6400787150c3a282c2c280fd136a039c2e28c4f13ea38843f9837b19e503f62128b3681cf135c026409d84de1aec27682a10e32061c2638556810700240178a0101e21cc4495402f801224b413786bb1176010405181970262003422580f1005e286404181ed1716371c18f89db018233540308e2b12561d3c27785b1013a382459185f901a627d455380950d32282c30b85830786107407e822715ba15f4389843101461c542dc853906f211cc4008a4517f213fc07340fd8b82174c5d789b481cf202440187a70446087c0a38209040a05d453740d383da180a04ec6350b1e39945b9871509021f92041c009005e28642ae892d04de30dc35d88bb05520104051800d089603c45098e2b12561d3c04189db013a30b438a854d0a9627d41c38a0b0e0e191434c89b50892108c01980950f720a8c0fb83ae813b002449688bb01e20aa42ae804104de00bc715892b001a1d3c04189db00c20c7c66a85b1143213bc50986bb1336274445c80a308961be427c85250a2a262c2ef80d315ba0272069c0a3032e04c43fe87f90f222a440a7818d024e04a401d803d1556)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e404e800f0bc6239204ec97912de1cb44ba407b8d7609bc0b18b6b05420a8c6ea89db03e607d403e406f95262032034c4a91a2a17f4037404d86d600ac298400f80f6003c02680691976027436f86bb0d92051c381826f144e375c0fb8699190a1c1c2c88d690bde02862ab8714813b003c02680691a4602746918b0702bd0276007800914361cc4099407b801e01343bc8068809b0024026800f00d232ec03d8d2b13ba278c47b8197122a0b5435d828101e227842c2809d111634b452887eb16e2123c2e0824b13520dec1378c5b05e60cfc3e387ff105e1e8c2d181db0c3a0a8c6a080c10a7211e204ec00900d2003c4f482810e5e1faa03dc00f00d20a0400481310fd5003e034800f00f600244f386df11761aec078826f1cc2375c04e8a1918ea148451f8d8f08d621ac050409d84de1b7c35d88bb1cc2375c34c80c701a6135407385190139039e591839700c61c1a069c6df04de1aec45d8e611bae031c2338c77013b25a404e8a491905031e29082a703a211ac050c4b906e901ee007804d0012279c034833301e222ec35d892705e20c745a3817f10ee375c10985f51961018e0f68e2c801f0134034800913ce003c0318a1918ea09bc61b86df0d76153451f80d3185a3502031c6df1176351c12e816f04de1c9403189690dee18b432f883d03ee29da007c00913ce0ccc493800f05e101be1c2877680d30134073806900de048c0cb807b150a031c6968e1d01421ccc48c40a18012092c0508733020501ee03d819700120ccc07889351b2e2774050870301661b246968b0d0ccd01ee078807b02630024629873313bd048e03780e700d2013400480f111ee23a447581710496068c03d88f90142031e36f8cfd1a59028666a896314b901ee68a807a80df039c037806880f712a459a8df50eed01be38180b30dbe00245508a6d19761b2469689e5116e2fc416f85c10bb6123c2548a09018e16144d989f319aa04c4065837b04ca2e5c3d987b50fda201c5c9406981ce0134490890300d231d4125800913ce1b7c29086fd05ca00244f3852112821b7c1998cd50792334c4fa40698dbe00244f38a1902de240c037855d1282274419980f102460b940348cd513ea01ec1c480a082df36bc70640a18932032c356819719a60bd4132824505221ed43c18ad5021202844c9816d8a7e04943b2407b8dbe05b4295851912d2357c5ac862d00f505b637c85ad030501a645d86df0d7201a428c89691abe18b4641865f0aaa2a62091c55d1206065c00489e71282266c45c86df066603c42e085cf0bb2282c50989b50b0a128c09189f509aa032c478837b03c606840b68689030613e428c89691abe177c31686fb05ca335466982f50486254433087d9103210242b1838f06ca14ea0b6c9f501960dec0d088f103c2078c251855d0012279c4cd89d111721b7c09889510ef62b5404c80a1013631dc39d8d5f0ea22c8c0b689690aae320a091c8bb0dbe1ae4034852b0a3225a46af862d19061bec38b855505ca290c54c877280df286400489e71282266c45c86df0de21c0c1998a01113201bc51f8521071a357c4fa843f0a9613dc0918ea10d5a065c16a8cd305ea099414887af0f161ef41578207042e1cd40a588810142338a073c0e702de1ccc004872f13d2051c501417191ee051c47d416f81ce05bc5368a1a82df039c39880090e0602cc36485d70265040e4ef84a913d9039e50f872f143e282c490804d0e62286448189410012279c45d833301e228040b780e7142618bc51b810302e20e0c21084b9119e2cb402f85e50dce33820b8c62f0d6e0b045ea85b913ae1a346598170820718bc35b88bb0a9a30bc64184e31315039e481816f1402286400489e7066603c42cf80e7136a108425c8103070e0764567851303f62f82081c6b90a9a306c64185e481cf16142cf800914021a6c30583890b8a0e140088103031e0bd46bc80e6831f0dec24d86ab031d05be0048a0100de28640b785cf0bb2335450989b5070a040c24d85c106f61a6c37585850022039c355860b031f1e944118278826f1c5c08587188207279c4fa8861094a3532073c6ab001228040378703032e266c4e888b905e60bf417f872b09360dec478828903c2039c01681090ef61ffc67d8e4108f1039e3b3875110261cec04d84391886333c36a8546809b002409b804d14da2c1c026810314da051c00480e71405040e026800913d229b4004872f13c9013602680090206279a0c1c4d5122501360268a1f0012279c45d826f017a30dc6eb883d025a00244f386bb0306148c10e41839176017c233846b0e6238ac5008a990b5612e41ba8b2910d6379c0ff87c4809b002402681378dbe31042978bd6809b04dc321804c826f2d14026c04d0306002409b814713d104de004870301662964073c72f0265013602689211402287c19c8e2b01ce335436b894104ca00244f3852303162b1c4da806f05ae274445d88b9017a282c09b80871426063c3d787bd0566048c0b18b2908d611b4349868f08f9063e5cb828d13ea076c60f40878d36182c36b82650d56171404341378d36182c36b826513a222e42e085cf14261aac043c58505221ebc3de882510d21e5415882b30b261bcc04384dd0412081c1a940e78012279c291818b05c61c22026c04d01ce04da0c1c35914050136490804d1282) (ReplayFast.packedGroup 6 0x28541938a11072e1a143598b330df62c643088e0f0a3a146447f89e300320da21cbc32714222964509438d8c22383a1b4c69f06d10c9e48e860514260bec078831d127a0cd44f1869f067223fc19389b11a2a35dc1b4432796fa313a187ca130e460c9c50b430d84e23514187813b07ae0c321bcc195029d0dce19a89e286d315744f88c390fea058a1acc6b90e2d0d4609282b2868b17246ec43399342208217dc2fb11bd084e1168212811b0b7462e808d14590cde1a78349062a2bf218eca13066e09bc18e827f0d6a1b2417d8339028202fc0458ddc86730c7413788ac866f0c7419aca9310410c7618e89fd066a368c4f14335863a27f435a880f0d96237c19a800911fe0ba44b94335863a27f4163848f099212bc46f89f10012028c218897305ba0bac4ab8a15123a1b5c28683370fee181c508431d8d6a0c741758334866f30f450385c10baa37644d84335942a1cb452c8a10864f29b4192c72d14210c764b9800d142e0b7e528873305bd0bee571882085ef035c13b81b113950b66059871883f307e436742cd9426003405942c991be0a9607c800e83a7190445980b30d5e1ad40e9812304b607e44fe82a5059200c408b834d12fe1c8c1278a15047e1e1431f83c508510b2632081d30246096c01b805300ea1c8c3c28a14854b096c10081f1103608ec152834c83f3377c0fc42c18d3618042e48592855f048c4bb413f89ea04fa153c5cf08062e2a14cc44501b2122214ac31701ae0a820b7cc4702de1b844b441bd869e0d1c0de897e848f091c385867d10f50a2636c82b3150e0494093898284d7175456c4251837a0d3a120c24106de094202dc05b0986346c1d8425193d22794573825b0bae35c44d486cf1a2236dc4ee8251072a198c32f84290bf223540ed8db513c2186413089e30d622d5a130c7a314be09e2128cd7113be09442eb825b1b0e2e643578d7f0c5e396c42d834c84a3360c4f4424195ce0dbc4f2825b0bae35c46c382eb0481093e1ca82a50cc60d346018428848f31443854241868e0d3c72d823f054908e605a8cc084671b9c6e58716821b04340458caa84571b9c651422787a200141ad835f08c90876306822307ba165a10dc00901e2003c4f589f900d228820efc46b10d60dd20e4c6d70eb1048e4ba85d71aaa25b40ef896512ea175c367848f024605c452c8c3d1976232c00c86a1016625c4494897301960dec69b896b097625bc0e488090f6e04544a38d451cf5077e4ba85d70d9e048c5d48ad9097e25bc465801912d629645f58c3d0d1614f4494827f0e46077c42b42198a7e049423c880302e902960528368842f12fc2628db883bf20244bc875702c6317a091c97503be25942ea86cf12e2077c4b284b312da132c46589750baa30f449484bf12d613144b7848f01321a7c09187f30ffe215c29e8bea824710c45f28bab17f225e427c8c5f0245083e0b880f51195082e06587ff12a233ec721847883bf25d40ef8d5712d9077e08e896b12e202644ba8d2302e2232c4948b430fe61ffc3b08cbb12e5075e2eb8c9283a332e4379417182e225ac05d84c303ae074410c897483a3075c69d897b03a21c844bc41d782e225ac05d81d70d5e05c4532896a83a305c44b580bb1a5e08cc0eb41718896202c4b889651ce605c4264880f18a61ac44b68aa312e505c64b2896f03ae1abc0b8897903be25cc0e8860112ea172c52841df83be2db44b641df8a0612740ecc43117ed05c60eb896512de12741b3869f0dbe34b425b896d086207642278cbb02e21fca0ecc4f90a0a31044774171889605c20ebc42d1c7238f425b826f139107460eb81d10e061c8c33a8d7112dd07464bd80b31a7607420ebc69b12e107464b78bcd0d921b2c53289750baa123c25b896b0b9625944b6850312e225cc6788367086233920e7c4250cc5073621e8d8e839314f423c41a58d76075a0d1c2e11cd1063e28c8e5e80d31de403441838c3e243a0bfc6bb053e2f7c4ed41718ffe1abc4b58973199a14e452c8dea82c7028c56a415f801a27ac00488e682b30f0c1e7861682af1b9437e41558952340a099c3c302630f3c30c41238e021bf43718c68823b02d441d40e781aa02b408c40e596122d0a063c4c31a2e3302050c5610239027602782611b0d01ee05e826f0d7602846ea807b1bae11aa03dc0bd04de09fc35d8dd5014201ec1b9835b186e02746eb812d08ce253402f84a709820e9425c83a101ca07b40f980c700fa055456280d30536001470f85f081cb0a8c100817f1cb101ee05e826f04fe0b8c0508b2906ea0f0c1f1809d00f5028635d826f014237546eb40a18262055c296851b0a461aec499826f017a0504099812d000a2b1437380e701ca1a6406385ef0e3e048c05041338d7609bc09986e70d3209bc6ea83608267100470987311625048e22f80bd08d204c40ab852d0a36148c35d826f1baa048c1ad8005158a1b9c0728699018e17bc38a40a184de02f4220846b01420394562815718b90286296851b000a1aec220826f0dce1a642f78523064e0282098c0bd18b9048e02a812d06b5039e3738cf8813b02f449986bb04de317461b8a2705de05440ac81a51382375c233846b10ba2b14096809d01ca073426a807700e60e8c1b98201053607b406385f101a6387c00240d38dd213da063c55709e60f3c546409d94da)) (q (ReplayFast.packedGroup 6 0x3ea166c59f059915562cf8b4c854f167c71341d3854e074a2a9c59f185908362cf820c80c7018c0e945438bfa074a29dcb5703a514c62cf87848a5b167c38345279b8e074a28dcb8b03a5146660281d28a2f2f1c0e945118b3e388227ec59f1bf113ce72381d289e3167c66e44ef8b3e356a276c7e503a5138e3a481d289b3167c6f544d7974e074a259cd2703a512ae2de81d2892f32ec0e941ef83de074a0f5c1eb03a512362d981d287030e040e9448b8c62074a244c63903a5121e31a81d2890b18ac0e941ed83da074a240c6b703a511fe35e81d288fb1ac40e9447b8b9e074a239c5d103a5117e2e981d288a71afc0e944498b9a074a221c59f0c7507c62cf81f0882316fc0e944058b72074a201c5b703a510062dd81d287ef16d40e943e98c5e074a1efc59f0b210f762c781d2870f167c1c343cb8b3e17721c2c59f07090f2651981d28657172c0e9409d8b3e1b0a00ec01d013a22ec00183c9099212ec257832b109a0f6c45443c9813a055445483df07ad055662988ba803b02741e483e707da22ec011801d098a0eb204ec00310820f241f683f1078a0f0c45d805700aa013c04e8ac902aa155c1d383cb19760fa431d86af1a810f2e1d3861507910ef645885c9094603c445d80030e4e0dec5ce80f907ed027604e83af874e22da04ec09d0012224c001884107920fc41d788bf0e4e0e621d7c6410de2185204ec8851176015c02a804f074e22dc04e8ac9098610141e583ae813b0e9c45b809d075e22ec1d388b7000621041e283c300ae1c0c35783cb080212dc31d83c70c950276001884111760e9c45b83c50786015c41d809d001a17445ce80b30c76100c1de43c980060e9c45b83dd10820f24399883a880b22ec02a804f003a007c2618b311d25100e36f8d2d096e192a04ec05701390f8e001800d173a22ec1c682811052003a1e4c00307ba21041d388b711760f2444e85db07c60fce52888ba87930f741e1805507e6155c45488bb000621041d388b7078a015c24b83c906560fa435780f9080222c40e9863b06f61c5436f88bf0b920fde458840103a60e34356820b104635f21e4c3a7116e0f241d743f391760f741d383f30802100c44e83f7110a12dc1e544039176013c011801d0bb612cc5784401997622ea1fbc3a7116e22ec45885c900062ab442683670d3e074c2c28599000622ec1d388b711622ab442683dd108220ac3a98c4f110e22941de43f380060f7442083a707d322dc1f1c72711810f7645d8c5311520f741efc8bb0976147c1e18055028e1b2c2ad8bb907c615e21eec8bb000621341eb84c509920cac1edc38d113a22ec65d83da87af000c42688bb071a007400f83d711262c446df86cf065622742e883db83a634dc45843d78006213445d800d00122e7469d8884879734b445d43c99176007c00e8b11000621041d388b70e5a2d7445f43c78e9e0ef639688be87630c443758358875f230445d801d003e000c58883a98e4e21021d3c3a9118200341d38892875329b445d43a79176175c010801d15750e9637083a38c2228f21d0c6df16650e7e27e8cde873722a4011801f00062e743a786b90796123438a86970be50e663a78b3286ab1ae430741e786aa1f5c0f342c981760b221cbcbd1167a34121c6c88d144e223435a88ba86e70b840de834904b225fa1b4c23f0c7d0cbe01a80df065e2c0472d433988be118c0904335861609d415e410f9cb6043c580432f896a2fba193c6e505c21bf216fc349069e097c4bf40fb8bb2096c1a3834f05be03ec10042df82f601cc1d48ece859b096c2eb86cf1ba20d1c166817b13a625fc02f823b047e3a3c33183a9049d0b36029805100e607c474742c9887a12ac23341d383a625cc50982cd05be2994164405b898602ec02d83c68593074c4b9800d142e0b2450942df93c6284c0e98973001a285c00488df1a760b7c4fe432584e62bb217dc27110c907e609386ee83a7074c17d8a1703f234ec50941f985f6285c0e981f905ba255c1758a150dae247417488ff058e27f4284832f064a284c52884cb1a5e17044d8832713c50c9617d8325142d0cbe17d8a17091e0c966968a12863b0e9c66041d383a628440fc82eb142a237c18e8721142d0c760fc82c705d6285416e89570dae074c508891d0c0e0c7450982e911fe1c0c19289fd016634b45c7848f152e278a192c1f905d628540e98324863b074c50881f905d62854509872d192d0bee0fc82eb142a074c3908a1083a70bec4fe81d311be19040fc82dd12ae0bac50a86d7123a0ba447f82c7142609ac64b8ddf140e26c42e082410a1a124c6ec42fb83a6237c0fc82dd12ae0bac50a86d7123a0ba447f82c70a12284c13589b105f60c7426189e30e46285c52885c1064f3764503431d8d960c3e39180b285f7123c24b89810d95074e50981f905d223fc18e893d0f36175c52c86cf0d66074c6df84bf13fa278c1b48a0683f3281c17d8a13123a0c3c4fe8c9703f228441938b8f0d96278c26289b1067223fc05180e4864f07e45088a13061e325c4fe891d0d1609fc04c833513c636fc4d880e581ca28e20fcc37314260c3c4fe8ba91362325c48e831d06ce0c9c50a860b14b21a2c357827f01322d0c3fc8a530b2e17040fc432794260c3c4fe8a590d0a0cbc59986fb0a2a0e32187ca1305f603c418e893d061e) (ReplayFast.packedGroup 6 0x27fc28c8dfb18f209ac1408a6d0bae10b416e825b049d075e18882fb0dd6256a081c6d10dae335416e831112b60bea043c49713f6021c4ef800912de36f447d80a3007e14342c28103140a1b4c10584d9041a26b447a836708a21fe452982c113fe075c166420d810e277c004896f1b7a23ec01f8d150bb627b400a8b090419136604389df001225bc6de88fb014600fc286869d058e246430586f310da088455e8bf919e227b468a89ac8417281401f86d3010e277c004896f1b7a23ec247820b1a2a176c4f680150ff2294c10682c7152e09863058918841b25bc01f8d7d13fe30f4166420b807e03c426786b314b22d9a081c08713be00fc6968a5114da123c2e085db13fe26b4300836709fa20ac3a98919020628a447d850d01461142081c08713be00244b7803f058e0b74174829311f61b5c05fc50d1bb1021e078803f0de2112c4fd869b092e083424784a9097e040c63c89ad017e141c4b782c705ba0ba414988fb1232182c26c808712721ad41378a5904c235840ed8c6c810f00fc34d85850b8a004436b837b115626344e180cb04ca1da462184390e76021c1838305140a00b40ca820b0ef6042226cc01901f227fc26c8a04841b34b4502820d09b31c8401f420d977e27fa05fc0f1001a0a94502403f940200fc4b7800d01662964500803f12de00340598a05017e299415288da817f27ec4ff89190c0a280401f896f001a02cc5028a0313be002446d8dfb0d9627b424784cb086226b424b8c7909b213f429c873f104500fe50182eb1bde02fc2cc8a0114060bac01f86cb0d0a1bec58c8bbf0a0e36ea01fc0bf0b322804501820d1b7200fc2c7c2eb092e176c61e8ad101f6145e37d8b190c2d00fe2cc88fb11b608344ef80a3091e02fc27c8a01135a133c35986c90b8211cc4fd85850d3e00fa230c1890691083605f84610a2d02fe2cc8a0114060bac53086fd0d221a3c34286e315a22bac2c785070d9602fc04584730bb607f42678a3b1d6a08322c7ca0305d6280437e869113f61b8c3708e130b1e246457580990d0a1b2c2618dfb0996277c4f680e51359166650182eb145116460d5805e8b1f2d3c4ff458d87d21c522c4c47b0809145e50182eb1cfe09fa283ca931081121623d825b0c22121432f44fb8a6e010a074c0e9030a05e41a544f385c206f2255c1d30062095a19ec25706990c260658114848f10f425480078472001a117c37b0d522fa453f8cf08193112c060833d0956123c26184bf097627cc47089b3070627fc06480cb09e624fc2e086c508e6282465e8933120208bc28b8a1c845f16144cc895906f608bc123882f0b4e076c5b4424786f60c2436c81990fb220642b084fb0c4a312412343098db20c24313824689f713ec2b1840b0e8210dc5ed81290eda200227dc4fb0a0e1d022b0c02d1769145e18b8a8a89e7030425589f3019630f449f433d93ca030425589f30d961ad449f80cb067a2382255c6b3095225246fa8a9487e72684003422f8a7214f465a89f280ef0d24117817900ee013a19bca93000d000e001833686e7000c1b9432f80060cba087c003021d0b7e00182de81f7000c07d42cd80060b3202dc00300b50236001808c839b000c0e6417f800605fa0dec00303790f8e0018dd687b7000c74743d78006145a1e8c0031cb50f360018e4c878f000c27943c180062c3a013c003004d0ef60018afc8763000c6c743af80062ce21d4c003164d0e9e0018b048737000c55a41ef800607ba1cbc00315310e360018a7086b7000c1ad436180060d821afc00307990d66001835e8627000c1e042898006222212bc003062507760018a3482af000c4ed41558006275a0a3c00313a504de00187e280bf000c12b405780062d8202ac00312fd013e001805e80870b3c1444023925223ac021893e8043129c241400f81e220f40068b9d01f200340078b9c803f0b940ab401d8bb2109444740039176000c0aa401381661b2a001c003028e21041d78727004622ec362800303ba2d241f1883b028e21042ed8aa509460ebc2078021102a16142e0838d0d562e7407c801d009e007c41a80cb11e20dec1de81370342078c0f0820b107e0bcc188877b0fb2373c66a8d13110e00ac0cc8ad50432026c009401d803a1b9c37483d0809f000c40a83af072e000c5ce83591176008c2ed814703ba133c237804f00ae01545648b4907c620ec4208aa509460ebc20788150b820084678872d10562af441f8753103e212c627864f110e090c176834f0dfa0e6c0c584f916ed0d6600188bb0046176c5528815009e015c02a8ac906ce1a7c0a381dd099e03e45a483e31076210425183af081e00842c285c1071a1aac00e861d185e0ec41e88cd50dce09941ac82f3074e33c461988230b4232da1d3c003102a0ebc1cbc60510190776001814710820ebc45d80230bb62a942078021102a16142e0838d0d56015c02a804f03ba123c25b84c30d8a20d4564872706f60d9c1e38431072e2e720eec8bb02ab000c0aa8d2d1739055600183af028e0ea2011c003028e21041d783f30e4e2e72010c3a71176015c011802108e611f425584010bde0fcc31e401f9176008c00f84a910a9051e45d8003028e13245a4804f00ae015425d8ac9098a12bc1ed8834828f0ebc45d800302aa20d41eb814703ba2e74390883e86d3167c1b440fb8b3e))) (q (q (ReplayFast.packedGroup 6 0x169e36486b313ba169c367848f187a24d453689eb0c82096c1a3834d05d60b740c589e9129e090446b8019019604543da878302121c8c01281af0386206c02745a78c3a1b2435989dd187a24d43678a6d13d61464351864106d209042f388d70196096c00c86650b4e26a4267837b13c2109c2c285c500aa168c4a788390f6e04522d3c25b187a1b3c28c8a6d13d6156407d82eb0aff1c8c4f445598bb2169a23fc3970cc510b627a855882bf108422484ad070210b40af858117ea0dda216c1c3035e15fa010c43d08fe0e04010844908590536093809b029916ae0598b7501661cb42d4c4bb0d95168617489a08b1b1f5440945878902163229fc37b081e1f844038d1308ee11e401584390a7e1cec1fd41e589921b2a023c04703c913ee02384fa8087011c02140f7808e03da2a9c0470bfd15260238a40882b011c20a4219808e0862281c04716a10856023821489fb011c2c34353808e0d4a182c047060913660238aaa89af011c3e844ab808e1d1a22bc0470ec50fee023875087f3011c52a43bb8386095a1dcc25b068d0ede1758b5d068e0d2412d825300ae154c38d40dd895a00d40e0811f069a03741de43af875e095c645432b8846070c01f415f870212b41d5404988420eaa023c9d102be275402380b30e421c8c4e68049134a012e262864c8093011c35989bf0d42135c4dd84930955011e26b89bb02be27541dd83b9076e012c024804707f60fe436586c9091e17044e384d9134a0d9c27e838f138a1f6c2578a450a061cb433989cd08ae0caa26cc6c90d96057c4ea84c50baa136227ec15f13aa135c4dd869d07f60fe427e83670ce21aa461985190c022732255c4d7137612ac24b44d782be275426b89d10e461cb44ec8a6d1399135e4e884bb177e2734365815f13aa124639080b2885b108425c85490702135c0ea83aa85ef15ec03c857882bf0bdc0af89d107ff1acc1fec4af0d950f06292870085ef27442d082f702be1acc52c8d150d962ab44e689a5138e123c4dd872708ae276454786ab07810bde0af89d1001a27641528dfb11a5057e4df85a10d5210b40af89c70b0a0bdc41b8807092226ec2d585a9139a27441fe83ff0bb6269439389d90dbe34bc469873315fe0f064b3893105d60f022d5c42d0b5227342d589d08b5b13e459945ab94a21c9c4ec45a993a2175c4e88c3d0b52123c36745a9926226fc2d086a9085a057c4e3858505ee20dc4038491137627441fe83fb08e211e421780cb11a6130c05d864d198112461fe83fb0922341a0afc9d1085a16844df86a907fa0fec2e085a9137610c42488471100229142d589cd187a271c2e2869f134a2b9c5368bbf11a6057c5f2896718be03ea2d5c5a107760ee41db804b0092011c2e18c7e8b5327442d089c70b8a2b5c4d2442d93a226fc216896705d616a446984c903821b3c0fe834e8b53168435483bb07720edc0258049008e16a424784c5097626944dd845718fd16a62d0896705d61aa41fe83fb0d961a2c342827f1666026427c8521138e26ec34f849519d110b64e8800d01661b2c26484bb0859118629085790842194c48986890e2901062d486fd008205f423045a98a2a15a4230855a8b4f108433244fd87fa0fec1fc84fc8b43125c4e8459f8a9a1c522ccc5210df915fe027805f0916198a27dc2cf09f50a0e3548ba084331aac1414191832208622b0c4a30ac10efe35183be85f7176417d42a581e20a9216cc70305b115763518a20899b157426644d18aba13420e3c55d038d072e2ae81ca8a6b157429a45338aba14ca26ac55d09a9133e2ae84ce8853157421445598aba15622abc55d0aad00fe2bf803e8afb15f401f457b8af600fa2bcc579007d16062c0803e837f06fc01f41c3838600fa0d4c1a9007d06b60d6803e835f06bc01f45498a9200fa28ac515007d144e289803e8ae715cc01f41c1838200fa2b6c56d007d1296252803e896312c401f44ad895a00fa2b5c56b007d15d62ba803e8ae315c401f45778aee00fa20ec41d007d109e213803e8adf15bc01f4423884600fa210c421007d15a62b4803e8acf159c01f454f8a9e00fa2a8c551007d152e2a5803e8a9b153401f441b883600fa28fc51f007d1496292803e882f105c01f45238a4600fa0dac1b5007d06e60dc803e8a5314a401f45658aca00fa25ec4bd007d1486290803e8993132401f44af895e00fa25dc4bb007d06ee0dd803e897312e401f450785c2093a200c47f07021002216c42d11a51316262803e89fb10c469844d98e5a2732255c457138d009e0138cd488af0ffc1fd83f90b0a17141b38d04885b00244dd42fb84b62f6217bc3fb07fe168a166c49b1a250b0625583c883cb16142e38183164a168c3f3822903c90a561b384570cfa0b0213ac0d7168d098613b89ce839309940e441bd85ba06f2127c25b037900fe01f8a00841709bc5808c0707a2095c5d9811883a709d40d2408783da2f7c12b81d280b712041f48716807f021c46d8def092e00fc1058721140a02cc02d893904f609f404388db007e1bc442080d7052a0bdc5a382f080b700fc4fd86010c82021c46d86ab10821b344f6838700b6277c40589ad06f608362498c90841727ec01f8261010e236c6fd89ed13fe146413589ad06f6171463c8585007e1a6c2ca8823105e168c30e820b1a4624e2105c08711b6) (ReplayFast.packedGroup 6 0x46425b8e6a81a3174406b883d0ba2036c2e9810f02220f6c0f783bd184613bc26484c3091e030406885e30bba17c61bd8be914fe17921edc3bd07b60a6c1a645e58b0a17146a440d181a217422e9ca7d0ba5178e507872714111786022871c8ba739b42e8cb0107a20a7408f8b0107a20a7408c8e6b053a130c2e884c8853b07d401882570539174658083d10d6a046452c8b0107a2174c35a8b6903b617422eece8513d5174e61181fd1879174604681ef071202642e887270b9d17460968834808714dc02145cf936627946648a088b9700d4566811e87af13a42ab42c1815e279a0f7c3d7058207b422981ef00a609bc28d812d06760c5c2e545cd94421c8450f45cb86be0d8431e84ec83df09bc0f745bb94321c9c51045b5837e06b402745b18e2a1c640ab8155047e213a211c1bf084600fa2d6c4230b0116ae124824507f5134e2be857b0842134a2d3c4b9084216022cbc3c3083615f40c4855a8a9f12f42908a7289cf0bac75844c1959a303a23ac439019a11d2129c25307a1063e308818e889b0b94175894687ab00d42608120862702d418943c1993223aa1d4c4c90d9d0e66218837b07250cd603e866507ea0112063c2731c31023606388e7011a00244f5839914422a0c25d8a7c861702d41d8846b09720dd2046c97b07320234047c2e9075102364bd8399011e288c1ea82dd011a1a1462e899901162e72046c39904de0c2c16e80c716ca0cd467f81e90119023e483897b073209bc06388e7089a0bac4f5861b141e31743a7808f0116149c26d83c113f21b0434c852d07be1bfc1e285b08783141424a843117ee0f0226dc2eb096716ec2db43d592be241c4bd8399018e239c6ae86d707aa28840598a7d07fe1b242598047091e27e45ca8a96875f1b041d744d78cca198423d861d06f633d413c41cd894a07321ccca21073227ac05986cb14b212ec50e8b91096716ac511844d85d637021ccc399091e004c5104399941e0e641b383c1944202cc6ff86c88733031c473800912f60f0451182eb0e9e0e643fc8a530df617e451080b30d92125c6788dfe87b3300c0e343c187820f5651080b314b21cb450e43c18782200406388e7128a28840eb83ff092e26e43b089f8878f16b422843c1948a0e6606388e707320f044834399801225ec051845109f214341cc8a228783031c473800919ae25ea063c0c714410ed62ec842107690d160f58b2e845309bc0f68c85078d082e23d81ed096506c634f8a45104a113c226845082e705cc1148414813f164c053809f09f9031e4a982c7018e202c4dc80b313d6283c5ce89250d9a27e424981b112f60bac16e82e914b2288c4af8907143a1b5c2868344836302cc3658a59157e1322063c0bb07c6288405980c6825b02b406b820a8157035c05581b1025a013a1ddc5210df106e60dc804e81c30c54070829c874f152c2c343a185d60f021c6c5150a4a217a1c5c1af0a9e00fa116c26f165508ae118822d1db608aa1b5cacd084207042c0803f09d2176412d8be0808f011c4f3421980c2086210ec57b07ca00fa032c38d077616da023c047048225ac0068a6d13d5011e2e6896b008e27a41758065129e172c1094065843a17344b580470b4e27a417589e713ca01944f0421d8b9a25ac02389e905d6279c5e289eb0b6a34b41d083a70ae60d3a032c72700ca090c1a382f3122a09345e288f7092e170c30288a3130a0ffc2dd89dd126a099410e88230b2e075c4d4836b171a13ec3e18838843b235c52d882f172e2e346bb89a880cb1b6424b8621122a2f1447b82cf0b861814032864f108e214442488750f4e209410f8223043a0824102803907a9019624b85c3122a1814032882d1072165c5c4838b0e4e26a40ebc5db098a1b3a032c6d9092e188448a8bc511ee0b3c30288a3130a1f0c3d3821f0446082410283d900ca00ec0eb887507ab1c9c24b86a3114626141ff85b713ba0bcc273870a83af18144118d7b0cde1c9c27d810385e616da023c9e5008e1c844f540478b9a25ac4f386af008e253c16e81d6808f279c52885db13ca1cb44d4891513ce29442e08db513c2279430283ff13ba011c24b8585189a0dec13c88230c9233ca023c5cd12d6279c1ff89dd1a5a132446b89a914a2170424786af020636d44f289e1122a228c4c2849701f231341bd858505a2181413c8823105a20ac55e8a5b0ffe20bc3d387e110da17ec2d1821f0de6191c311820707aa136c166804709ae00b463884568b9b279c00689eb0b9a0a9446b45cd93ce003405989e50d961ccc26445cb93d21b940d1830d1665084e138834706920ef43a681770dda084c15d45bf877a0d322dec31b028e0ef40e1834e8b77095c0e180028b73049c09485488b6f0d1c1a481af077916d64f589e9151e0e845ae8b190b67185c2d8c3cf0a6516be0d781c3009d169e4f482eb1d5515fe21083b2867b109c01f425f884e15dc19e42418bae169c2bf8241129e0b7402a82df04be01e433142418d921acc4ee8c3d126a19042bf82f30482235c06585a70d9e146453689eb04ca096c00c865f0cc604542fc84090f5e1ef42d78dd101f6133c2bb45af8db2123c45182c705d60ba415982b1122a27a447b81270252081c1048723098a26a41bd89e11b6a16142e28353186515fe2d386cf14da27ac12d8347069a198c175857f0aed)) (q (ReplayFast.packedGroup 6 0x7362648e96834b148448940af812a24840d280af14a2249400686a315ce1b3c6888c3f121a244426189171d0e141c1bd89150862242c68e891b04ca1b6440385850d3e1ea2057c921034a248c05781cc83a302bc49241cd8e4624920d2c3a9124102be05780e188e62942057c6af12362b9c48885c50b0a299448a869f1c6e29b46fd86cb123e245c24784c90e5a0dec218840f12460e4c055cd4b186502160428920812b125c4904085801a0a94492407b810a032c21d4043807600e4132804280e701cc15984df09ca0742039c7bf0f761e5c43384dd0de5018e31282090ede1f0c543400380e601ec07081e9012a288403185af03ea07dc0578721069a000c50c825705d2109c19a40798b8a02fa031c0951442038403d8063015601e40d28723143d06961c389f503b60bac50581f503ee249c62e89e709a2026457c8cc9136901e604a826f01c207a403d807300c60ebc0d28a1f03ee16ec03c8a3a834b02543918a20812b01ec18b84c7012a074c29c805100f609bc64080c100e603840f48317034a018c1db81db13ea155c0e68a19141604cc68780fd1369025603d80e103d21aec04a41d380f6018c18b83b7143e01cc07081e9034a09bc64086bb03b602ac471805103a6308c1dc8de10e320e6c163868f0da21ba4481892113161424505860b0d361bcc433882f03da27d46158499152e1e8c4f389b510d603f20f6c07b062e131a0e9ca19039b01ec0318317076e287c03980e103d21cb40d2407980f214c20d2c5af0699056e1bd86210e1621fc43e88070fda11c433e83be822315cc1a6410f8cc619942f3836881c301ec039806318de28842ae883d1242282c53b858513ea03844f389270fde110416382dd05d6335450f86d90d36182c3908a19021e1bcc4368abd0b3609e41b189b508d21c8c25c410f9416249c1758a1f0d3624cc481844109f21424233846b061612e412f83ed136a171426b40e180f620f453b89f501c2282c490806318de288405588e3092a10c408885a11206028c0ad8c5d01162c0402784b31842169408789b482ff12543058a9682b70b1c16e82eb19aa287c28686d91b11044605588e300f620f453b89f5092a282c0318c6f0aba28841378b3b0546095c06085f1136a2f7c0888a190e4202be26d8a1e8123128405f407b812202bc4bb800d144202ac47181d30012279c493807b04de1aec031883d04fa0bc453b844119821b7c26a80d78d3214b41dd40918156238c4bb826f001a28840078dc50156238c4bb800913ce249c0068a2100f6018c41e827d0882035c1788b4719620244153887681af110403d826f0d761b7c6a2869907be0f3c09e8325053608ca057c0ab11c625dc0068a2104de30dc00489e7124e01ec35d807300c6074c642804f0066080441e827d05e229dc22086df0d320f7c1e283cf0bde253429085570e29025659f883c80e701cc1de81f301c220f2039c977001a288435d826f03e632140398397143101ce4bb800d144202ac471826f034a00244f3807b124e0bc436f86bb05461ccc41e827d0a4202541dd886b0615018e055806300e6238c4bb800913ce249c0068a2104de07b40d2807b05e2238c4bb800913ce003451086410dbe1ccc29083bb039a035a039c0af00e626d206bc45303da035c2f385e909d9035e30a89690c2e0fb469f82a31b922a9a057c45303da117c59d831504ae0ef45ee407388a607b459d8a0b00e6018c18b892705d61732039c0ab11c6279c031892103da09bc28d831700e6028c22a85cc80e728e441587531686180c4fa4063943207b41378527107a022c53b807312ee0034510806302fe0e0a039c1ed08f6114c1378c85072e146c114820b04ae0c5c03988d5011a31741758a1f0cca1c8c30c83f10b2d02ae14c8a19015607b423d830081570a6450c80d7136a176418081e904ea02ac237838701a225dc0068a21045a02bc1cb804f084a00746cd866481af0a640ad8275015611bc5058389015e279c2668aa2815f09bc0688977001a288411686bb015e01ec49383e3107a0bc406b8ac50dbe04f434c83cf07bd056e50c80ab08de0e1c505851101a225dc0068a210d76044c4da829d1a7e272c151825d084e03040ad848f097a17c44f3430181a225dc0068a210ff634fc4e541138bb2044a14ec1db141602ac0688977001a28843d18831104a09bc4e5825d084e056c25e85e513cd0a6613780d112ee003451089cb006220f406b8e6b02321ccc0df427581a225dc0068a2104ea20f2130c54b0a2a15f20adc1bf006201f4090829d02b61602089c035159a15fa06fc129024a1362055c26101be1b0408984b501560e140f68b6881570984180829904ee29dc0f480ad01550a661308113096e20f2089c2610d82044c5bf829906b1044e130833b065e27240898e9106b90cee58d8260865f0c0413080df023e00d40188b1b067607a40f6804f03120e14608430186020982055c9c90962037c22280ab012e1f740c084f5085a2d1c09e426186ca07dc19786bb04c10d961978a5113e909861308834865f03444b6800d13f10a763b5858083df0d943068c32825b1b7421b8c4281b7070425e812081a3036c0f780d1025a2a920f7c6b503de00d419785db1a2e132c1c38af88223095c18b829b021f2f7c2dd40db825a20f2068c0d101be2c0414e83d1023e) (ReplayFast.packedGroup 6 0x1c0598a1d0b52345c36486cb14ca125c07c8a091366170424788e106f623c40cc81a103c6078402681910e76049c04d84390112202422c4191860a06441fd4007898e13c439185a90976075c344800689e3286c1f9c2eb066d091e68a824687cb132401f83d98af60f9421543b785d20fca129c25309e5022e08f808b0241074e1e8834c8337238c27883b70d961b240cd81d311c1066e27782eb0df62ccc0728e670cb21754328819b068e0d3c267817b061a30bc1ec41d385d6039432088c903a636ca277c68509dd066e5998b190a65063e175819b031e1bea278c2eb1bb513be27884ef11c113c652c88e289df1b7c27788e68817003446541ef881607ba238cc1508e10ede07288e314b2238427888e7092e0edc39988ca876f0c5c1db44f191c6296447084ef8e4e0392273c05300b2071a1d1c5bd0b6d039607288e286b309943ac40e5810a0394465800d01660d642d488d686b30394465800d06b2234426285db1add0d661d188e101ca232c00680b3151e239c46e85c90c0a0d6446c849709bb1614277435981ca232c00688e7095e34b2072c8dd010a0d6426e84bb11ae12bc46c84c511a20e8c4708b330d222bac04c80e486b3137425d88d7098a23441b3869f095e2364218848f0746238427c844f06b21fe45298cf1092d13762a182eb09ba336c37e44dd91ba0e8c470852111ae0ffc69688d90d96239c3458aeb01322e040eb88d087471394473800d11960e8c0cdcb3305d6066a1d1c4e511ce0034465852509ba26541d144e589ca139c26e8b590ae22cd447144e78dbe237459186130c22393c2a585870b0a17e4272870309ce15e447180b3098a0ebc25d88d111b2235c2e284ef99e20ea441144e78c261844727854b0dbe1c0c32987150166238a272c5d711c5137628a85251c9d136e3058084823b047413f43bf88420efa26bc52b1645132e183870a898f09044f244b5943a0034091449188fa1b22232c69b0da6182c37944558a2a114e292898a86bb00141ae44458012237208ac6b3016600344b6408f889614f401389b7011e250c23780f110ae133c4028bbf0d9e1fb45068a1b171a11ca013c46f011e26f44a185db15ce1b3c4728d77091e12fc06589e9088a14f457788090eae1edc0b18115004e2412222c5db039b02cc364408f987a176c4db85d71436283406888e5011e24144c389e9092e1ad42d487271446073429c826f062e32043a5829e8877187421bc663072a10b621488d500a607c21f6c17111950f6e2c585fa87ab10842bc43bf8b6a00fa1d8c265060e2a1a1d7c6b3095e1b1a1d4c6a906f61ffc4178ca119990e6e204857c87270dec3f085610d5223c406581e103c614fa1b2c1570e3108c62958bc8841b0d241a78c03030a08c402741d191fa240c0e889050c020d940eb83ff092e23cc47c84f106f60dcc10688f686e712442d4436583a21cb448241d192060ccc62f879f008e07445ae87010df6241c4c787270a49074627388c3092e0ccc62f88fd0bf207440eb83ff096623cc47c88eb0942032c11741d18666317c32081d114c21c9c48341d18666317c3cf81d086b3181404240ab86f6170c2c2836701560e6219dc2d101090cd637282e50b310cbe2528a7884bf0b3c36c8a4f0a6e16e20dcc43309fe113a0d4c1a9037107b6139835e83bf0bbc12f81df065e07b44b2432f84be14bc54f80bd0d1e1b8437181d508d5077e0ef825f92d60bb45e241df85de077a0f6c52f04be07b2187c6e512a90c06001894085b309cc41d41df953e14bc1c4868f017a077c38042a784b20152151c68d07ba145a129c25306e50a7616e821285371b541a940498972012214cc43d094a119a0f6c0bd03d909d605d83d484bf16841ad42578b321c0434786e11d461192119c1bb069d08b61758c5c84530d24114834680ef01dc1a34229835e017a10bc4a51a05016e375805a83db0f8c23540d784de1aec06b40af87c60ec204ac3e319810216042891f00df01bc491809512420c3c52c4085812a01bc396892280df02bc0428921012a02bc48d82eb03da23a424b806f122a07cc48885db0d9e2b442c782170df907ce62787f914a617920f6c14105d6325204ac09503e6248c0f68229147a07cc49181ed04521b8437183a1133908a62fc8921045a12bc48b84bb122a131448881ed015e08cc4848c3f0b82246c2c28229175d08ce2fc8921045a12ec48a84c5122212bc48b848f015e032c117891a845b24840578a7d121208b434286b3122e032c11985f91236095c48a8495045e075c488425783e6248c0f68521166508ce0f98923147a07b2116c6cb124107ce490822d03e61244365422d924212bc48b84bb122a1314488848f03e602bc48d8601045a2424065822f092d08b649084af122e12ec48a84c5122207b405784970c8a08a604c80a318ae31720f9c921123e07cc48b820b895e2efa0f9c91f1242175c0eb891103e6125c49086cf097624540578761187d07ce49085d703da1b3c25d8915015e2004522801511d206ec62b8dd083db02bc042c0851219074e5308d810b662a6a0e8c3f10b65073618b82d90e361a443738443047a0a7a057c8c51242074404a8921015e246c2ed89110bae247c006890d1d0e07040e6891503a61c8449141d38d3e034448486a30b0a0dcc6fd890b122e099436c84310d05)))) (q (q (q (ReplayFast.packedGroup 6 0x13a020c019000e036c046800d01e2074c264817307da0bac0f283ff14fa0704020820d0b9601d20b9c08d001a03c40b983ec83a71c9c04640db83a6036c114808c846306d40254229810a181439381e507fe11f439089f715ce0d044db41d383a6132400c85e283a7036c0e9844b1015074e00c8007011a1c840e9420b8062022c6c5407583821acc35a801907ca00fc02880751a15074e00c85e3011a00340b88a0d01b6006404681c114fa37ec3658bc308fa001c1298cd5135e24ec4f786d9060e124c0ad853907ca300c5b141d191420b0c15d81850125036e023808d09860064003800d01e20fb439386cf008e299405d868901b60c7469c41cf8032001a0e6c019062502e605c804a8377148c025418f8376012a0bfc1c30679045e2ec81ce81f703ec114410f81760a9a025c04b1205038636d886281571abc0f2408f847e16d2025c04b11de003448380e1009623bc0068907054a230c0598a6511fa012c477808f001a241c15288c311ee02ac40588f281571a7c00c8901081e1cb424e89051bf602ac47c408f809623bc0068907054a230c05981e4809700640e88900805f031404d8104804f12ac2a94019822e006415f80270c8200bc091825b0e46012c0bf88c280f31a741b3860b194d012e320802f024600640138117057e1c8c5df84bb098e043c24786d30096021424b807911b9006615f80270e46190401781230032090425d8bbe8033009c15f86d30096190401781230bae1b3c2578019010a182c61e85190b8a33c4048882307821ffc3b0808f11f105fe1748232806f00dc1004019803219040178123011e23f2087c0270c8200bc09182c7067608a414980fb80aa070c16f409185b60242025c0fb0baa073407d804b0e46009a07dc02714da26e4391820b0c8200bc091808f11e626ac536802713721b4c08b88d10c8200bc0918bbf0976131c4d78027010a022616d817e804f2efc0448027009626dc320802f0246096c5cc8a3b0ae62cca044cbbf0112009c320802f0246045c24784bb095e131c07d8d23020e0394051851906ce19040178123173217944158753078d041e47289f71286028c5a187f30ffe1d8424b40fb8a3219040178123004e03ec0138641005e048c25d84c7095e123c044825b14b2041c47c82ed0465041e21882eb134503ee482808f83760ba46e840898c8200bc0918027141a022447e80198c8200bc091851914da283c351811711ba175c00c8bbf04b6348c0eb83af091e12ec49d89af13de131c065876106f6028c40481070eae009408282010746062c11d834c804f19040178123022e0afc01385190d46023c26380fb11ba127c04488fd0332028c00c8a591a461acc49d89ef019614f4352408985da02244ae86fb114a0d5a07dc0271419023e01380fb1419009e04780270c8200bc091824101f7190401781230a32045c53685d7177e096c5cc8d23097e2d04118842d021e139c29840278c8200bc091808f048214642c28aad031e0afc4fb85d704b6348c013853d128626dc2e2843b15fd023e0c782bf0c8200bc09180fb0bae023c6aa89f681f7112c320802f0246045c28c82eb177e296469180fb0d66133a0c7c641005e048c08b88e50a322efc52c8d230d66063c22584cf05d603ea0c7c11711ae13bc0c7411794da19041d482810bae0234006812304d62efc12d8117092e13240e983d104b60e8c087803108520f141b48394822f2efc264825b04d6175c1d4828107d60d3408b8345103610da1f5cbbf0992096c13585d707520a0411f843709210ea628c864107d609ac068893b125e17145df84c3096e131c1d4893687d729b43208123001a0232127c2dd049d0ede3818d6909ae0a0a1d4c5e510561f8441187ff06ce0dec551849308623334264838f0abe2fda1d1c1f104010cde07e8d9b00390c4e3968006821f043c1a6430588c60faa109c21313c10a9e05a800e85170c4c4354283800a003e0078b48848f0dec21883670b0a113c3f987ff105e0a0c3ac8be90f460a2c4634213888a25c20ecc6b90b3d06f62da81a184fa13020b9c2dd037a0a9c1094163885600fa093c2f30432015207ccc890de5032617583a2800f2864064800712ea12d415288e10d5e1b2c39884c88193001c4ba84b5054a23843578a1b0d9234b436f8d2f092e2b9c6fd85c1091e27944d989f3141210c426e869f06ce16142fc83a916461fcc58a40078192238457280070192238407c84c907fe075c770854281f3001c06483b712021434470844b092e2b9c6fd89b313e638fc0ec8a088193282400383b71202125c051844b116a1a7c2c280c91436143407c83ff03ae27cc65e89b3092a10c45fc85cf0b4a0dec1b385c50fe61fe45d787ff105e1f7c30484770b462b840b9838e81f3032450d8007076e240424b80f903e626ca07cc3330e462faa064c00701e20edc480849701921fcc3fe87ff0eae03e40f989b30bb634546bb8c3d13e6058c49f40f985d6001c24b83ff03ae12cc4f989b30ec224fa064c007076e240424b80a301920ffc0eb89f3168626ca064c69f014614140f98bf9136634544f940898dc6386a003c4c7000e335416e8336800f131c003893f0d6a30f42d483f3143607dc6378723143901361368127013610e4044880908ed001e263824713e603244cb88b5050209941db8bff1202) (ReplayFast.packedGroup 6 0x3cc415896d0ea60b641c8845116f21cb427c897918be2a3c37e42d987da028c04c812307221cb44bc8c5f05b209fa1c8c0b307f903ce3028cf110561f841b385c709420dec32283a101e60e4208ac96507da021409183a7125225c43028cf1074a208c3ff8761022a1b2a1d3c965010a29f44b883a5824618146788823105e2e343938c3a87431814117439f872e252a1ccc47b07ed0e3e18e8354871b0c4c33042f18842169c2ec857902fa09841cb8bbd03a905060a082f0838f05040e341cb8282072a1bcc1410a6505860a08534808b0504022413d828204f209cc1410271012e0b0804a82cf059c025416982d2012a0b2c16500950da6294804a834f069c025415d82ba012a0dbc1b7009506ce0d9804a85df0bbc02542ed85da012a174c2e9009502c6058804a825f04bc02543318e060cc204ec70301390d96381855a811b1c5404643578e3202321aac71701190d4638d808c868b15440464341890e023219bc63701190c86190808c86470c8c046431b8636023218cc31901190cb6244808c86230c440464317862e023218fc71101190c76319808c862718b4046430d87d20232185c70f01190be618f808c85c7120404642e18dd2023216fc6e701190b2e35c808c85871aec04642bf8dd6023215dc4a71501091e354824681930b3c064402785a2009a0c8c6ad0321097612e833680e71b540394043859e010a031c6db00c50ae6170830c852b1a7c673415b8d46056a05fc2db017d031634e8294809b031402642b789260e62136c495152d08ce165826c829f14140a7415f84ca08ca010c02102bd0ad634f8ede854f2b341df42a588820c2a150c69f1a6508be249822e8473110411c421b801a086a14cc019188d045e12e811685271ab423a4237959a108a111c47b0689087e34e839e814b1284052416f803205ba07ec25d01f902ae28a8236808302ac02040f58032357a077c92d01ea25da03cc019141626d41bd849300f20212049c0ef01262eda070c45f17b100f600b80068077005c50c86050d4225dc12588591d4e0b1c172804b19aa099417a883d0a9e279c56e84311af6208c41687bb01c21e9c45c899b107a088c10f807f007200f401d820701921b742a4428f936a00644d9426d85f20d42135c8b9003222d2130c54b0119094e471801911c1052e4cd8019132d04a60a58223024a04a203bc26f167601dc15042418836370a024c58504f216542cd89b50b820d8c024406b84ca0c1c43687bf058e021417484650762012c287806a846f1b8c599414f814606640a7423385ea0a3a115c2e3009508a62a6808c844f2b8c40a421184b6035a0efc1cd141507663488bb0838b0994021837909f506d61fd84d90e76082413682b482d705ac02541b18d5a09943cb41a985ba0cb20c0c2d119a905fe28e804a82af0d6c1f1846881f70b7407d41558af2105c113885e828f0b741a4405b8032074c046897705e60bd402d8cd4802f005c37185151666051a0a8ca0b13ea26d41bd8150821b081c1048548819f05e4086829901d9005e00c80cf002e074c0464147802e023400c81d281bf16d425883cc819f0e9406740d783820d3a069c25b0ab1033e00c8d5f0742262a064c2b1149e081406f406b8412097a00bc0c9002e01ac2928b2280d7051c00c898b002e14545914017802e1b7c00c8d5f0a96145423083d50af215ec17b80d713ce26d420486530b6207642498154802f051c00c80170a9601ac309898a80d7005c2b28b22802f123c36f80170812109c2108571019e01ac25e8a7501ae011c0aa80d30e29055636f858700321c3c59181d90bf20dec50581518b0a171434f83671865035e38d80d38ca62c8a067c6bb06c901ae00c89770dbe161c00b8421070a15c420d814705060d5400b841b028e0a0c36f85710aee006426983bb108610fc329871b03021664620806a802f051c36f80170e321c6c344863302fe034c02780cf0ae616d40bb8bcb09ee0a0a067c019028e033a069c17f028e034c2be82610a521494141825d0bc1034e02886df002e1c6438d817f0c661a240a38573035216d45e58a6109ca0a0c00480d3008e01ae172830b0271005e0bf8017028e0064035800901ca06fc067c57d04c2114a035c017028e01ac25e81bf071a15f2035c14700d60edc023406b802e1b7c2c381470c260a0c03580470b320ae4421406b8dbe290c023843f01ad005e0a386df002e011c2cc8521077612f42be861302f607140a881df10860a0a00bc1470032115436f8587003205fc00480e5159a29d40ab8155091e15f42d881dd109e06d43878661044a012c0ec86630bf21704505837b08620064320869f0b0a0d9c1178bf7186a30cc00b850b00d62504067841482ff00644bb41478c5a18441148b23028e15c410841478c5a08a438d81b102fe051a0d8c6df0452161c31680190c220eec38d86fb0e2a1a1c2fb82b7008e076411b86bb109e00fc2108a7506f6124c2048b2309f2282c1b385c5071e06c43ed42298c2218b411442118dbe1844330822b0e2a1c6c37d8687042217da0ecc6df03b200644fa4229964618442a88567072e1982106c48b0d161a540f5847b0805074e0068976817b02f402541738afa0f9c30b4129849a136206dc7b90755009e36b87bf10da0ac415986f3040a04a4092802680eb0e9c046401d803a)) (q (ReplayFast.packedGroup 6 0x287c037806512ee0b5c50585ed0bbe22e402285f909f2190417182cb0b8a16144fa811f05e60c8c190831f009e109c09389e706ce10c42498294824f0dec2c285c50d3613e40dd8131091e12f41298197024d04c61bd85850b8a1a6c01f8e970316094c24d812791e225440f0877b1046219c017859305361bca08fc68904e20d4416282bd0aca0d1409d822b19822ff208ac01907e202d44c585e701b201ec210811f022a0d4208fc323073d04561a2839e82230b0c08a407b99aa044421085f909f2005c00c8a1f016a282c34d806f00ca25dc16b86d70de621cc3e7886714b603641f8898b0bce17ac45c80450c82000c2ec82fb073e2504331858500b20d14355826505ea057c12181c9054e01cc14881e3067e094c04e807b042904462fc84f9002e006450f80b514161a6c037806512ee0b5c36b86f310da2af406c83f11316179c2f589b504f20bea032c0d9003202d41f8898b00de005c061808700c9030e13883110351019603e80d9003202d4505806f07e2005c12d80fb02ba33545fe8065124e0d0c06140d98032074c03e8022816b0f3c17c4065802e006450f86d7016a26d44cd80450bf213e4320869b0b0a1714379800310ce096c032894114b60d34129826505e60ddc0088218818715a412e85ae8047008c032c3f10726005c0994023816a1a8c02283f10bf213e400c86410046011c28981bb00ca1b4c45c8253141626d44c5800300de249c34d85850b8a177c4a082db05ba1bcc66a886710da0c1c1328a5b0f762af4148853700e6164c061835280cb005c00c8a1e804702d400c80231d2a282a011c0d9016a0ccc02285f909f2005c00c8641143e266c1298a0b136a1b4c2c28cf106ce0a54411882b19361a0452d8753058e029422880650146008c0378087024e0a7206cc0190c82101c129407d80fa0d7205ac0b507e2005c12d815d02622ff205ac07d01b202d423d825b06ba02542b8866281b30d7c17c40058a2612f405d800502ad027600c864104a600244bb407d8bce0be2022c3f1002e01142f38618808b011417c40798a26262a022c0d904460fc400b8019079e17ac2f4807901de096c0ae804517fa047c2b985710222129422d866306be09cc34c81ff013a01f41bb415d831e0ba41a7411f84460c1411c835e80f30fc41118305079e005c03c82310ae6047a03cc3f1079e088c1828079072617ac00b801902ba061c2b284bd03a62ff404680b70d1609fa0c3ce9717fa02dc1bf415d87e20f3c111830501b201e432b8393002e00640ae803f07e217e40e989b5141608a40c38e9713ea046c02380c1045d05761f885f9097a12c40238bfd02ba07fc08c80c1136a282c11789f48727005c10882e9061212f45fe437786360c64027407984460c141e783f1002e01e412d82110cc615c4184c2e9023f3a5c5fe407984460c1406c80170032047c20485670ae20d7c11c859d008e287c03c89f4830f3a5c5fe80b6823f0c241e783f1002e00643318397023e159425e81d317fa0d440c281fb016e046208fc03f030e07ec08f4305803217641ae80ef06120c121aec5d908422ac2182cacd006a130418283b481df03bc4714309835a15d423f40d985f217ac1e7847b04460fc400b82fb0612196c2ba84270ae2108406c834f06be0ba411c8bfc81b303bc205835f015a046c06a80d9009e0e0c0f58404861311ec00c866304b6074a17dc47b05c602341aa8567031211fa17cc01707e2186215dc0e30119097618e835084470064001418187be1a620a9c2c3062e0d5a074ca1f13ea094c369826c81c70b8c34682e105be0d741fb40878302287a00ec01d05c62a3c1868355011a0c6c18c805f009e021c5998a3d09d218441ae800506c20e62043c613083e198200ec2eb05761b8c51e801d02a6096c1a7834702f6112406d8663073a088c04340db891612345ef804e810f109432d8ab9009d007600e816f02a607ac043825d009d021e12d83b902f628ea00ec2bb0dc61bf427484eb0df60f0c0b781530892005c00c84050916195432980db010e0bec26884e301d2038c1bb801c85770aec0a982f9000a1064309826e85f31b846d742bb803220f2144c2eb02dd08361758da682a70a24371825b05d62ccc51e8a3b041a0d1c0a9817b05720f241118330845b06cc1a7420d84b60bac1168d4514762bac1a3820d02f60cc2144c4850032262c1758613170e09be23d87e884c70bb4380410b821625da107c30d0b1105c621e84a5059608a415d8288817312f405c81bb08cd048e2898afa822b0be41aa410b82e20454023810b177608e441d410b8166042c4bc8721024505c608a80470976042c0e68978821705c44b2810b02461c9c0eb417192e20fb40b8810b022a011c0918389092e0e14131896d0e4e2e3425d8335107229f44a387b71252083c18442638d6612a453e8d0c823b14e4046410b81661b2408a8047002612ec1b78069151e02cc239810b07c609bc34c852d07be07dc6b485ef190a155c046410b88e625c42c280130b82045402384bb06de232c034896d0166345c4b2849b151e048c4b08891125203bc085839305e61ed45cb826304ca113408e410b86ae042c1aa42d987ba0d04046841104520e0a08ac49705b202cc668811485b30b64393812285b3075c08ac11507da25942508085024625c4302836719e2) (ReplayFast.packedGroup 6 0x1bc40e882d504960054049809f014e0cfc0c581a0814f181434f82aa813f010454782e301b602340fe81ad0431024e0858047001202dc0728031006a2b3402080031282005c003808513ea369c1728cd505ea099437881d105aa1ab4125834502ca062c19f87c714b60a440608ae8806302dc08580470012039402080031282005c003808513ea369c1728cd505ea099437881d105aa22e412580150c0a2a3c4da80b50926024c053805d05c6027c40088490062023430e832d0682193c2da8455073500c6001894113ea1ab40238539068a0984577813d018200c41b080ad019900c61a280030062059c08940cd8d261a5404b8360813f124c1b384310d3e29144128b4303720ad404f40a7814e0cfa049c0b7002e042c023800901ca010405a89b5000e02144fa8da705ca1bc40e880150c0a2a3c0c580cd0b0616141718031011a0d0422a815e80630b8c001834502260cb4049804f006239ac08c40cd89260d9c218829502922eba053c49306ce1ab4218869f0f8e1f2452d8a45104a0a445a181b9056a164c06680a709f9036e1718a8f06ae0d541a281fc816f042c05b8047001207643978252816f011c04280b7059612c41148bfb008220f205bc0b70082000a05bc0b70082287a05bc10b002a0b5c0df8007039e250405b850d022a036c147411593ea0e240f48115070617042e2834504c20b8c186853b072e397205bc9f508620054305869f046202dc26089b50706124c0f1812f022a13e42be840908360544171830d08f60aea08ac49306ce10c4305869f03d208942e286d1022904be3568539068a15ac2b28397025e335413286d7044e16141bd8470844f0c3423d8662844b321c37941e38242046c060822f061a07d42c441bf8e5e042a0b2c035159a34242e5412f84560594097883c82e706fc19e4169884205a42ac41638ad20c8419b835082bf05cc37c411385c60d54276823b0651023e00b8a8f059608a4258808f00ca0d5c292823f109e290c0b140db8842044c1c3815f01b60e7a05fc50d05b602fc33c81e280bb08bc143805c84470b2c114806506ae08fc4278329043306142e5421585c20b7c14142138972048c14181d50a3e11b2002c51f000907f6566832d068216d402784550b5907a6218849303c7182c1b38dd90cee0a520efc3870759057e02c815e811f2a3c11480650af6023c1ab41d981ca239208ac2e3022907460208a1f038b2a3c1b481a985de1bf20d1c2e305be0b620c3c2bf06420e3a075c31701a20b0c0d785af03d22c0414f81d904ee054c11480ea82d300042bc4167865a16d20afc345054d056e161818f062e0d3412d83bd068a0d5c1a8869105be155428d4159816616a20abc36904c504fe3718d66803f1b9400f82b9034504ee02f8250802b0054505412984b60572081c2e903660d241a7831b00bd01de18b82c300ed02ae0e18cec809709641bb40158032012c5068a09015600540e68372802b012c506813b12e20b744aa86d705d20b1c00c808517ce27846da850d0de621b411081df009628341ff804113de005446e40ab902a006409d8971044e2374042804b141a2f9c1398a9304fe278405882db039a0ffc4f7826d0da616dc36b831119a902960ac837880e30bac2db404b827625c4175804b015601c437e801f0e021a443708aeb108a0f9c1fa812902060292094c18f018702c42be813f02cd0296025813b12e20bac03886fd0d0a1b2c26289af01561b8442283d30d222bac04c87010bf22b441878a8f0da20ffc4f78157008e010446e8495003228240428991115e0b3c24b84b303fa18840ad893b069e15040658761031616bc68f8809100608943c487a10f860f6c021812880e304ec4b8804b07fe27bc0ab80470082237424a80ab05d600645048085132222bc27c852506d2211405186e10df6179c03880c30d961b3c53e847d1276188406585db0b6e26bc17982b90ec2347c4aa88090f121fcc16787c30149030e09d8971009602ac29288450dc20bac37d85e700e2010446e8157008e0da405184f907fe27bc0428991115e13142b989af06920d3c17982b912aa0b3c1de8315092e24ec3b0880910021f0c3c88a45014b02940e24071816602342b286ca8097055c09d897105d60064504872701662a3c59986fb163205644228379018617a42f3808d06aa0ddc18d81b707ae0d3c0638071027e36b40254157827625c4175801914122f4c55681570e4e02cc5478b330df62c6442285e7011a0d5418d83d682af006429084bb04ad04ee199800d141600640598a090e6607942d4821282631a641aa831307bd049e23582a5025e0fbc0b4411f85c60c341bb80e3014102be25380ae822b0c34046400f81e209cc0074111800e086c1258cd281b3006450f84d5002d02d60038a0b0b9226d2050c30d06a9026e18b834c80f712e405d80350a9e0282037c3070191019611482cb0119011611482cb065d000602283f1002e00643208a1f133622e405a806f1316177c2f585e70bd217b4505869b01b201944bb807b04e204444a08115136a047c04685390ad2159411489f50d5a049c0dd8699085e0bec74b85c50b0a094c0cb80110936032c4788aff199e07840f1862901360002093c01913ce2ff404e822b016e074408d411f803204544da83f1016a262c2f585e701b201ec0888941002e))) (q (q (ReplayFast.packedGroup 6 0x4c00d830111c607041a485bf058e0214305802f13ea0ba40078cd50012279c25e80bb04ea08742bd81230611002636b86ad0d3610c428686f310ce07242c282e300620d5c170898b043a123c5668009044900be0e0834d04b62d8c258838b01ba0f62013c0150002004c00d83011172266c34d82f306220c6c1bb8cd5077a01840e186d704ca015c01789f501961ab405582c702ba0214305808913ce00ec14b81db008a13e428f80270de601e455e88670bbe1eec064805d09720caa02ec9b5034616142e28d00808b15f420e82a5107900ee36b87af0f621ef401382b10a1e00ea017c0f100c2335400d8003060222e44cd80ab058e0574042805b13ce1294022832b070a00ba02dc60b04ca1b5c34d80a30a1a009c379822110ce21cc43887bb03f21e4415882b3031a081c104820507f2032422b814306da1ce422880ff0e85015e000831119aa1b5c1bb81c306360ef400a80130036000c34d88e301ae08dc16389b500ae27d402d820b097a279c218836700ba143426d822480bb01ec0004057802a0004009801b06ee08dc4da831b077a035c163831119aa1b5c18c869b0962037c0b982f70132001c6f984f90de621b41108abd018a0b0200dc01900360c5c0758153092e0d441a682df0aa9006e1c881cf0c02075c0ac80b30032006c1a883570da20afc16f849700821b2c66a85550b86110c247833b069a01640c7805700ba09b4023405d93ba26ac2868dd280af1a6c02b88d711a21434123401b87220c4418d837719aa0ef405586d700360174042806700c901761c8807503ae073c300815911b2235c46888c700ba125a03ac1c30992082a00dc31119aa1b5c1c881d702b201d403d8085003627744d584970b8a024203dc31b077a057203ac31119aa0cec36b837706360ef41c881d702b2073c02d815d008e021402084970a1a23442e18dd8802700041a283bd002603ac04d4013802a0004009807500f608a41a2808501021b5c4fa80830112279c13082ad027a03c40768072810700041a283bd031e0ba41a54081853a335203dc345016616fc2b686ca80eb004c0788345045203b400083bd04c20054188837719aa1b5c04280ab00ca019c0ae813d0112279c039c3251079019e0ac804701120ba2032c9f5039e05640eb849702ba011c4d585c30121006e1888cd505e6056402382d10dae022400d83c080270d1400080650b7e07042b6801311c501960008229068a01941bb805b0622335436b808505a20ef400a806711c6094c0ac81d711ae23442e480bf02b9019e0e180150c160ef434d80d702ca082c25e84c913ce27d44da843106ce089428682e880b7070c247820b00b62362032c31701d616fa02dc1c3091e082c471815903ae235c24988d080af23640e085be8093147c0aa403b84120322018c2e305be0d041aa402f894a009428f851313160b7c1a08064804b08a40b880cf0af5003e188814680130d9c4da4005892a126c4d440018012001408580090002021400b800f01ca07141548111066a3352007c2810012000429084bd01760b2403d809480030024000800582b20c02000c0050012042c140815911c603bc000846f043500060858009010a0054002815911c6287c14080ef13ea1cbc0038031001e12e42ec8421005e0e1c01283ab05ea3354000865d0ab20c4c1cb821303aa0d1422e8463026a2252000c4b9000100be2108227005e090c6698cd4804b10842ec84b911c6065c4fa80cb05ae182c34d83870766009401d882d0091000600082f0807710842ec87cf0eae0cfc08082430132156433185e7042500be15f842105c60c34113818705f6023402b85a6801f05644fa86ad05ae182c34d828101de22e44cd88e3136a0e0c017800f0da20afc10a8cd507a6106c6698265048609141248b97044e1ebc2c2837b0b8a1ef40398769002208cc0da402f8936065c06586ad00b60bf417f858506f61714478801103c200ec4048757005e042439c802d08ad00ee23b847909c210e4041400f8936065c06586ad05ae182c34d800f172e0a3433d867f0d02099c13481db041e0dec2e2895108ee00443bd87c71046219c40288030e760414087833f0b261bcc3f685ab06c613e40a285a308d605d430e86890239003e24d869b001e1ebc3da8a5b104a21a43c188070f8e041419f8099048600ec2c2837b0b8a11dc2c9842f0cf20d8c03386f2807701d4171830d08f614ec1ca82e68063042c0048085002a00140ac88e3143e0a04077872f000e0b5c305869b1172266c22581bb017a00c466a82650dae0bd45cb87af0f6a1ef44348783100e0ac456f86f30406081410384df007626d425c821308da119c18982f1181900ee065849b0076064c281819f09561e1c40b812b0a8e0a4a01dc1050212020401580a8806308ac0dd80bd107a0f8c0934005801212f402080bb104e0f8c233846901720a1400283390282058c2da4009816e042c023800901ca010454780030062369c1728223011d00c605b810b008e0024072804100060214547801513ea369c01887b9014e027c056803b012502b60858047001202dc0de80e480772504547803b011a08fc1ab40a7806a2b340208003068a05942b781df0b6a00d4020845f01b607ac0ee8200812700c405b810b008e002407280410006250400b8007010a369c1728cd505ea) (ReplayFast.packedGroup 6 0x287a004c009001e002c171800100320c3423d825b0cbe0e5409980e30c32047c04683dd00a2155c063883c801f002c171800900022a3c51e8b3305d600741f882a3001e185c1aa808d06360f5c063835e8017009400d8009000200540198007006a00a401b802f01661b24365848f0056002c0e680b312860c5c0fb8b3a80571cb44cf400b8166334401c804700d21cb413286ab0b86161445e89b713ee103c065837b009a1da401d800b0cda116440287df0fda0b342b08a2b00561cec0c8400b809a00440f7800a80770f6c4198182807307344c3403791c60734472402985d200a412c83bd06ee069c1a44033801200cc01accd506220a72019c0250032287c000800904b600a4284801b0c82094c16d83010d560054305869b0b0a1b5c379886710da072455e842f0072279c01982e105be262c01b85d908320a2c33240338032005400080090b0a006c3208253004a287c180825b005200e44f382db0a12182c34d86d70de61aac43381c9085e21c440f886d157a00d401b80010012096c01481990032000c2ec803b063a0e8c0198377009e0d340bc817700e500e616d85090332182c34d86d70de621cc3c8814d10e2207c436822110ce1904135814b093e028c02b821f1bda053c280818d051e0dc401c803b021a016c30e87710606136201dc25b0bb2045c331837708122ddc1a8403784f226d201ac00904b600a400c86410002128c24c828f13ea0b2c647869907be0f141e78161015d00a61748347069e06dc1bb4025951e00241758b19147a0004018802500122a3c018801b00520bac03b8001002a0064144825b008e0d1c1bb831903e22f7c0f989b480630bac58c8a3d004e185c01881ed15d500c6058835e8053238c059819a804f1bec14c817f01e9006e00a80010012006c0138029000e00c401a872d081e287c1b78dfb008e27dc28282b6806b06cc174834900960d3a018c72d136d00a632080190206093c1478a1f05b6142466a869b0c161b5c64f86f2804f002417580310052009a018c031068e16441a44031863604ec1bb4029801200045478a3d16660bac1f88025804a2a4c1af86168037006c003800100122b9c078820d005d006e0008009006a034412d85d9003600a41d181ab068e0c7432f839506a214b417581330c32155c16f835f0596031a017c72d143d009e0d982ed0692012c116401b84b61764014834c80130024085400b825a1522004c037000200fc00d80850002002439986f105aa067400381cf04a602741808003008e0aa40b7821b05ca11bc24c80cb19aa297413282f504862e5c3da878302122b54005809902da03dc1c480d9005e31dc07a400980021ccc00381cf0076002402380bb07c601141cb81fb104e20f413d80e701aa05dc04b400980760a3c0008a8f000e073c001882705ca002400d85051cd601240008015004e10bc2188031151e09ec0984049851e073c0038059072e07ec024405980360004282844b151e000c41382e50012005402c8c8f03fe009c21b842f06260c2c0c040598006290c02481cb0232048475484cc809306140bd81188077001c00d8001006a00ec0238acb017609d463b8d4f01ea03f40e5403b800e000454781cf0006209c172800900360674024805904aa0e5c0f8803b01aa20f202cc5050bb200d418086ab00060e8c13e883d00a6016418e81cb073e0d440458119081214e42478ab3018236142b140498bb200d4001802904aa0e5c0c281f10075011605d8001000e073c001882705ca00bc30980f506ea2d7a017ca8f0df204fc022896900a2290c189802e808b2a3c37c852b12d210a41c6402980520e8a004c2e308f60c34004808d148606241cb804f044e0e540f580e1085100ee01a85d904020e5c13e883d04f6039c0bb817d02f6025c3448356803700ec000810b0e66006a01dc001021600ec01fc1cf168900ee08580378e660002018c2cb13e900be1aa83510596155a013c49d17ed009658c86fb014a1bf200dc2ef151e06a437d817f01ea001a004c2e301410006000800905d602ac1bb8a8f069201141a885690df9004e1b480c302d5003e37d8b190469002600a80010012287c0e7815903ae27a41c889b713ee003c0ad80d1092e2894472400f801e287c1c881d7136e05644f480b3005e0794083400f943e0e440eb89b702b227a418b831b06ee01d41de810702b9002600080150026006c0138351001200ec022802513ea021416e860b19aa1b5c04489e7006e12e40078007006206bc2d78337007e01244c5403f85c2144c21f8123088e04e427b403186a20114163861d0d360d3410e857b007e090c27c851308121bcc4c5886f00621fc42e1864e806f005400080850c160c044fa80cb01e20d4434d89b5093601740d785af038604dc196823d063a0f2c01b405d86a2011416e8cd50dae0b1c1a6825b04b2001c02e83c50a3e15542be82e31ab20d5c34787ef08d501764da83510c3a10ac2be84f90a261bcc4c588671a3e00c2012c03b001203c401380150002004c00d80030d360b2c1ab868f0da20afc17082df19aa262c16980850c1600944f3850d00ae1bcc4da886d095a2af4241800f070235ec0034025894a147c01240578d36028c28684a106ce03e2022c349068e06bc09b403b804e0004017c18f05d20d22007c25b02d1002601380150002)) (q (ReplayFast.packedGroup 5 0x6c442987bf07b60082004c001001a042c0018641031e0da41768157064e1bf437080090c2d001e00180010e42001c50f8001001a005c0854009970e004a003c003000e1c840004007943e005400789b513ce0d9c0018641016a22e44cd8001001a042c3028301003a00241758007015616dc02a82f3191a33543df86d904ca0b3c02182b10412006c0378195049a00b4209806c8037142c20683e08033005434f8046801f003c00e81d6801f006450f8001001a042c007801785d6249a007c00106021a9c50f88b91336005c1c4800d0216000c320801513ce2b741758007014600742db82f3003e335436c8265059e003c151801b13ea10c424a80cb00461fcc5fc8af718aa13fc1b8883d00fe13f4662800a80471a9c52d87bb0ffe32a41d8853708ee08140f3400f802e0b3c180826500021b6405188b91336005400186050b0a018c00789f5086212540d888530f7e00861b8836d04bd003e00a82cf000618141c4846f001e208c6bd400f802a1614000862104ca1b6435387bb105e21d400782b317121c2c219812506fa16342a2401d80021c9c001401b88be12b41c0840103ea2be200cc0010e42000a00bc00100061c8400b401387ea004a00bc0170002003408582e90bb62c7c000800d02162b440184017800200340858009943e2b4c6478aea800f083450f4003800e005c001801d003200844f380090032000412d847b0fde025400d80230ae209ba00dc0190fde0f8c2358241054a0d6a004c025002a002434d8017051e161400d85c50022000400c802113ce09ac0a5801d0c16000c180892701f633545f6806a804b006401089e7003a0ba44934021802e0a3c00d800100121b4c00a860b004a0b6c02b4017803a0064010801713cd00860018421003a006c07880190002002436980150c161a6c378802505b6143407486f3004212b41c588670d46017c43a830102d20d7429c80fb0c3a132c66a4025800604a400e401b803a0064471800303820064012801b13cd0096001836b051e0844174801900121bc412780870382000436980150c161a6c1b3850d004e27d42498024804f39ac2588ea9023500962188224803b00640e98000802f000c00b800108420d74069807d097204cc2f385a70af207540d7821706c9006e25e80bb1d360482004c003007a0022007c6d906b1002e167810d0761000e00380010e46002c0008009001a0abc175800f0032000c12d8a3b068e007c0bd833100a6071a007c2990032009c3708e508017001c007800b0011003e00c80f10002003410682ae80171c8c000c0010109002650f801914350006007800b00020024003872d092e) (q (ReplayFast.packedGroup 2 0xffc3028019008e00141b38cf1094203cc411882b13ee229c4c487bb0ea6002417581b900e2028c00884b3003e0a84228893719aa10d4285800a800b001c0238019002a0004006810b003a125c2c2804103b20ffc0078003136e226c4be89ab00120bac002843100e2028c25982f3003e24bc66a86d904ca) (ReplayFast.packedGroup 1 0x21400080030e42001c007801d000a12ec2d486890d0a02540d28cc2800b0054001800700020034085801d092e170c2c2804103b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2226918 : (runProg 6 (evenMask 217) (s2226918,get4 s2226918 0) p2226918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h60 h64 h82 h84 h90 h92 h122
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u81 := (R u90 (R u84 (R u82 Z892 82) 84) 90)
  have u86 := (R u90 (R u84 (R u82 Z901 82) 84) 90)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2226918 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3718,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z4150 u60 60),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,(R u101 (R u71 Z1988 71) 101),Z2764⟩,⟨⟨(R u1 Z392 1),Z3889,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1341,Z2207,(R u57 Z2928 57)⟩,⟨⟨Z567,Z3976,Z567,Z567⟩,Z1560,Z2340,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u71 Z745 71),Z4083,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1799,(R Z2487 u128 128),Z3436⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3763,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1099 u18 18),(R Z4166 u60 60),(R Z1099 u18 18),(R Z1099 u18 18)⟩,Z2054,Z2811⟩,⟨⟨Z451,Z3920,Z451,Z451⟩,(R Z1390 u92 92),Z2238,Z2999⟩,⟨⟨(R Z598 u92 92),(R (R Z4014 u60 60) u86 86),(R Z598 u92 92),(R Z598 u92 92)⟩,Z1594,Z2367,(R u64 Z3266 64)⟩,⟨⟨Z776,Z4100,Z776,Z776⟩,Z1855,Z2613,Z3527⟩⟩,⟨⟨⟨Z288,Z3809,Z288,Z288⟩,Z1177,(R u121 Z2100 121),Z2859⟩,⟨⟨Z493,Z3938,Z493,Z493⟩,Z1497,Z2264,(R u121 Z3041 121)⟩,⟨⟨Z652,(R Z4047 u60 60),Z652,Z652⟩,Z1634,Z2394,Z3324⟩,⟨⟨Z803,Z4117,Z803,Z803⟩,(R u101 Z1890 101),Z2647,Z3594⟩⟩,⟨⟨⟨Z334,Z3861,Z334,Z334⟩,(R Z1232 u86 86),Z2156,(R Z2909 u128 128)⟩,⟨⟨Z531,Z3956,Z531,Z531⟩,Z1530,(R u37 Z2287 37),(R u121 Z3136 121)⟩,⟨⟨Z699,Z4065,Z699,Z699⟩,(R u101 (R u65 Z1704 65) 101),(R u64 Z2438 64),Z3382⟩,⟨⟨Z932,(R Z4134 u114 114),Z932,Z932⟩,Z1931,(R u37 Z2710 37),Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3724,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1032,(R Z4154 u114 114),Z1032,Z1032⟩,Z2011,Z2770⟩,⟨⟨Z410,(R Z3902 u86 86),Z410,Z410⟩,Z1352,Z2220,(R u121 Z2937 121)⟩,⟨⟨Z571,(R Z4000 u86 86),Z571,Z571⟩,Z1568,Z2345,(R u64 Z3219 64)⟩,⟨⟨(R u71 Z751 71),Z4087,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1818,(R u57 Z2497 57),Z3451⟩⟩,⟨⟨⟨Z154,Z3780,Z154,Z154⟩,(R u7 Z1148 7),Z2059,Z2830⟩,⟨⟨(R Z465 u26 26),Z3924,(R Z465 u26 26),(R Z465 u26 26)⟩,Z1400,Z2252,(R u57 Z3013 57)⟩,⟨⟨Z609,Z4035,Z609,Z609⟩,Z1600,Z2371,(R u64 Z3273 64)⟩,⟨⟨Z788,Z4105,Z788,Z788⟩,Z1862,Z2620,Z3540⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3827,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1196,Z2112,(R u64 Z2868 64)⟩,⟨⟨Z500,Z3944,Z500,Z500⟩,Z1502,Z2268,(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨Z665,Z4052,Z665,Z665⟩,(R (R Z1655 u92 92) u128 128),Z2409,Z3331⟩,⟨⟨Z807,(R Z4121 u114 114),Z807,Z807⟩,(R u101 Z1896 101),Z2659,Z3615⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3874,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1251 57),(R Z2167 u122 122),(R u57 Z2915 57)⟩,⟨⟨Z540,(R Z3961 u86 86),Z540,Z540⟩,(R u90 Z1538 90),(R u101 Z2304 101),(R u121 Z3143 121)⟩,⟨⟨Z703,Z4069,Z703,Z703⟩,Z1727,Z2465,Z3388⟩,⟨⟨(R u84 Z948 84),Z4138,(R u84 Z948 84),(R u84 Z948 84)⟩,(R u101 Z1935 101),(R u101 Z2732 101),Z3666⟩⟩⟩,⟨⟨⟨⟨(R Z61 u18 18),Z3752,(R Z61 u18 18),(R Z61 u18 18)⟩,⟨(R (R (R Z1070 u69 69) u81 81) u86 86),Z4158,(R (R (R Z1070 u69 69) u81 81) u86 86),(R (R (R Z1070 u69 69) u81 81) u86 86)⟩,Z2029,Z2781⟩,⟨⟨(R u65 Z424 65),Z3909,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1364,Z2224,(R u121 Z2941 121)⟩,⟨⟨Z581,(R Z4005 u86 86),Z581,Z581⟩,Z1583,Z2351,Z3256⟩,⟨⟨Z762,(R Z4091 u114 114),Z762,Z762⟩,Z1842,(R (R Z2537 u81 81) u114 114),Z3458⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3786,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u71 Z1163 71),(R u57 Z2067 57),Z2839⟩,⟨⟨(R u90 Z472 90),(R Z3928 u114 114),(R u90 Z472 90),(R u90 Z472 90)⟩,Z1469,Z2256,(R u121 Z3027 121)⟩,⟨⟨Z635,Z4039,Z635,Z635⟩,Z1605,Z2375,(R u64 Z3280 64)⟩,⟨⟨Z795,Z4109,Z795,Z795⟩,Z1868,Z2638,Z3575⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3832,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1205 u20 20),Z2139,Z2886⟩,⟨⟨Z515,Z3948,Z515,Z515⟩,Z1509,Z2272,Z3105⟩,⟨⟨Z681,Z4057,Z681,Z681⟩,Z1659,Z2418,Z3336⟩,⟨⟨(R u1 Z823 1),(R Z4126 u60 60),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u101 (R Z1904 u69 69) 101),(R u84 Z2682 84),Z3620⟩⟩,⟨⟨⟨(R u71 Z363 71),Z3878,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u121 (R u90 Z1268 90) 121),Z2191,(R u57 Z2920 57)⟩,⟨⟨Z546,Z3967,Z546,Z546⟩,(R Z1550 u86 86),(R u101 Z2313 101),Z3158⟩,⟨⟨(R u7 Z720 7),(R Z4073 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1732,Z2472,Z3410⟩,⟨⟨(R Z969 u81 81),Z4142,(R Z969 u81 81),(R Z969 u81 81)⟩,(R u101 Z1939 101),(R u101 Z2740 101),Z3701⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3758,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1080,(R Z4162 u60 60),Z1080,Z1080⟩,Z2049,(R (R Z2804 u86 86) u114 114)⟩,⟨⟨Z440,Z3914,Z440,Z440⟩,Z1379,Z2230,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z593 u92 92),(R Z4010 u86 86),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1588,Z2361,(R Z3260 u128 128)⟩,⟨⟨Z771,Z4096,Z771,Z771⟩,Z1849,(R Z2565 u18 18),Z3479⟩⟩,⟨⟨⟨Z261,Z3792,Z261,Z261⟩,(R u71 Z1171 71),(R u57 Z2080 57),Z2850⟩,⟨⟨Z479,(R Z3933 u60 60),Z479,Z479⟩,Z1476,Z2260,(R u121 Z3037 121)⟩,⟨⟨(R Z646 u69 69),Z4043,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u64 Z1616 64),Z2382,Z3319⟩,⟨⟨Z799,Z4113,Z799,Z799⟩,(R u37 Z1879 37),Z2643,Z3581⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3839,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z1225 84),Z2143,Z2898⟩,⟨⟨Z523,Z3952,Z523,Z523⟩,Z1516,Z2276,(R u57 Z3118 57)⟩,⟨⟨Z694,Z4061,Z694,Z694⟩,(R u37 (R u1 Z1678 1) 37),Z2432,Z3351⟩,⟨⟨(R Z833 u18 18),Z4130,(R Z833 u18 18),(R Z833 u18 18)⟩,(R u37 Z1909 37),(R u84 Z2692 84),Z3652⟩⟩,⟨⟨⟨(R u71 Z369 71),Z3882,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u121 Z1280 121),Z2195,(R u57 Z2924 57)⟩,⟨⟨Z558,Z3972,Z558,Z558⟩,Z1556,Z2329,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u71 Z736 71),Z4077,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1765,(R Z2482 u128 128),Z3427⟩,⟨⟨(R u84 Z1003 84),Z4146,(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R u37 (R u7 Z1962 7) 37),Z2753,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,Z4151,Z1023,Z1023⟩,(R u101 (R u71 Z1997 71) 101),Z2765⟩,⟨⟨(R u1 Z398 1),Z3895,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1343,Z2217,(R u57 Z2929 57)⟩,⟨⟨Z568,(R Z3977 u60 60),Z568,Z568⟩,Z1564,Z2341,Z3211⟩,⟨⟨(R u71 Z746 71),Z4084,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1813,Z2488,Z3437⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3775,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1102 u18 18),Z4167,(R Z1102 u18 18),(R Z1102 u18 18)⟩,Z2055,Z2813⟩,⟨⟨Z453,Z3921,Z453,Z453⟩,(R Z1391 u92 92),Z2241,(R u57 Z3010 57)⟩,⟨⟨Z599,(R Z4015 u86 86),Z599,Z599⟩,Z1595,Z2368,(R u64 Z3267 64)⟩,⟨⟨Z777,Z4102,Z777,Z777⟩,Z1858,Z2615,Z3530⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z3823,(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,Z1182,(R u121 Z2102 121),(R u64 Z2861 64)⟩,⟨⟨Z496,Z3939,Z496,Z496⟩,Z1498,Z2265,Z3050⟩,⟨⟨Z654,Z4048,Z654,Z654⟩,Z1635,Z2401,Z3325⟩,⟨⟨Z804,Z4118,Z804,Z804⟩,(R u101 Z1891 101),Z2648,Z3596⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3866,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1235,Z2161,(R Z2910 u128 128)⟩,⟨⟨Z532,(R Z3957 u60 60),Z532,Z532⟩,(R u90 Z1532 90),(R u37 Z2291 37),(R u121 Z3137 121)⟩,⟨⟨Z700,Z4066,Z700,Z700⟩,Z1712,Z2457,Z3384⟩,⟨⟨Z935,Z4135,Z935,Z935⟩,(R u101 Z1932 101),(R u37 Z2719 37),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3733,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1034,(R (R Z4155 u60 60) u114 114),Z1034,Z1034⟩,Z2022,Z2771⟩,⟨⟨(R u65 Z415 65),Z3905,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1355,Z2221,(R u121 Z2938 121)⟩,⟨⟨Z572,(R Z4001 u86 86),Z572,Z572⟩,Z1580,Z2347,Z3237⟩,⟨⟨Z758,Z4088,Z758,Z758⟩,Z1819,(R u57 Z2499 57),Z3452⟩⟩,⟨⟨⟨Z156,Z3782,Z156,Z156⟩,Z1151,Z2060,Z2833⟩,⟨⟨Z467,Z3925,Z467,Z467⟩,(R (R (R Z1418 u20 20) u26 26) u60 60),Z2253,(R u57 Z3014 57)⟩,⟨⟨(R Z621 u5 5),Z4036,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1601,Z2372,(R u64 Z3274 64)⟩,⟨⟨Z790,Z4106,Z790,Z790⟩,Z1865,Z2627,Z3545⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3828,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1197,Z2117,(R u64 Z2873 64)⟩,⟨⟨Z503,Z3945,Z503,Z503⟩,Z1503,Z2269,(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨Z673,Z4053,Z673,Z673⟩,(R Z1656 u128 128),Z2411,Z3332⟩,⟨⟨Z808,Z4123,Z808,Z808⟩,(R u101 Z1898 101),Z2678,Z3616⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3875,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1253 57),(R Z2168 u122 122),(R u57 Z2916 57)⟩,⟨⟨Z541,Z3963,Z541,Z541⟩,(R u90 Z1539 90),(R u101 Z2307 101),(R u121 Z3144 121)⟩,⟨⟨Z704,Z4070,Z704,Z704⟩,Z1728,Z2466,Z3390⟩,⟨⟨(R u84 Z950 84),Z4139,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u101 Z1936 101),(R u101 Z2734 101),Z3670⟩⟩⟩,⟨⟨⟨⟨Z88,Z3754,Z88,Z88⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),(R Z4159 u60 60),(R (R (R Z1072 u69 69) u81 81) u86 86),(R (R (R Z1072 u69 69) u81 81) u86 86)⟩,Z2030,Z2793⟩,⟨⟨(R u65 Z427 65),Z3910,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1365,Z2225,(R u121 Z2942 121)⟩,⟨⟨Z583,(R Z4007 u86 86),Z583,Z583⟩,Z1584,Z2356,Z3257⟩,⟨⟨Z764,(R Z4092 u114 114),Z764,Z764⟩,Z1843,Z2562,Z3463⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3787,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u71 Z1165 71),(R u57 Z2070 57),Z2841⟩,⟨⟨Z473,Z3930,Z473,Z473⟩,Z1470,Z2257,(R u121 Z3028 121)⟩,⟨⟨Z638,Z4040,Z638,Z638⟩,Z1606,Z2377,(R u64 Z3284 64)⟩,⟨⟨Z796,Z4110,Z796,Z796⟩,Z1869,Z2639,Z3577⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3833,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u84 Z1213 84),Z2140,Z2888⟩,⟨⟨Z519,Z3949,Z519,Z519⟩,Z1510,Z2273,(R u57 Z3106 57)⟩,⟨⟨Z685,Z4058,Z685,Z685⟩,(R u37 (R u1 Z1666 1) 37),Z2420,Z3337⟩,⟨⟨(R u1 Z825 1),(R Z4127 u60 60),(R u1 Z825 1),(R u1 Z825 1)⟩,Z1905,(R u84 Z2683 84),Z3644⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3879,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u121 (R u90 Z1271 90) 121),Z2192,(R u57 Z2921 57)⟩,⟨⟨Z548,Z3968,Z548,Z548⟩,Z1553,(R u101 Z2316 101),Z3183⟩,⟨⟨(R u7 Z723 7),Z4074,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1749,Z2474,Z3417⟩,⟨⟨(R u84 (R u82 Z997 82) 84),Z4143,(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,(R u101 Z1940 101),(R u101 Z2742 101),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3759,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1092,Z4163,Z1092,Z1092⟩,Z2051,(R (R Z2805 u86 86) u114 114)⟩,⟨⟨Z441,Z3915,Z441,Z441⟩,Z1384,Z2232,(R u57 Z2951 57)⟩,⟨⟨(R Z595 u92 92),(R (R Z4011 u86 86) u114 114),(R Z595 u92 92),(R Z595 u92 92)⟩,Z1589,Z2362,(R Z3261 u128 128)⟩,⟨⟨Z772,(R Z4097 u60 60),Z772,Z772⟩,Z1850,(R Z2566 u18 18),Z3500⟩⟩,⟨⟨⟨Z264,Z3801,Z264,Z264⟩,(R u71 Z1172 71),Z2086,Z2855⟩,⟨⟨(R u90 Z482 90),(R Z3934 u60 60),(R u90 Z482 90),(R u90 Z482 90)⟩,Z1494,Z2261,(R u121 Z3038 121)⟩,⟨⟨(R Z647 u69 69),(R Z4044 u114 114),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u64 Z1619 64),Z2383,Z3321⟩,⟨⟨Z800,Z4114,Z800,Z800⟩,(R u37 Z1880 37),Z2644,Z3589⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3840,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u84 Z1226 84),Z2144,Z2901⟩,⟨⟨Z525,Z3953,Z525,Z525⟩,Z1520,(R u37 Z2278 37),(R u57 Z3123 57)⟩,⟨⟨Z696,(R Z4062 u60 60),Z696,Z696⟩,(R u101 (R u65 Z1692 65) 101),Z2434,Z3372⟩,⟨⟨Z917,Z4131,Z917,Z917⟩,(R u37 Z1910 37),(R u84 Z2693 84),Z3653⟩⟩,⟨⟨⟨(R u71 Z370 71),Z3883,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u90 (R u82 Z1319 82) 90),Z2197,(R u57 Z2925 57)⟩,⟨⟨Z560,Z3973,Z560,Z560⟩,Z1557,Z2333,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u71 Z739 71),Z4078,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1773,(R Z2484 u128 128),Z3432⟩,⟨⟨(R u84 (R u82 Z1008 82) 84),(R Z4147 u114 114),(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,(R u37 (R u7 Z1971 7) 37),Z2757,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3721,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1025,Z4152,Z1025,Z1025⟩,(R u101 (R u71 Z1999 71) 101),Z2766⟩,⟨⟨(R u1 Z402 1),Z3896,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1346,Z2218,(R u121 Z2935 121)⟩,⟨⟨Z569,Z3978,Z569,Z569⟩,Z1565,Z2342,(R u64 Z3213 64)⟩,⟨⟨(R u71 Z748 71),Z4085,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1814,(R u57 Z2490 57),Z3439⟩⟩,⟨⟨⟨Z141,Z3776,Z141,Z141⟩,Z1129,Z2056,Z2817⟩,⟨⟨Z455,Z3922,Z455,Z455⟩,(R Z1392 u92 92),Z2250,(R u57 Z3011 57)⟩,⟨⟨Z602,(R Z4016 u86 86),Z602,Z602⟩,Z1597,Z2369,(R u64 Z3268 64)⟩,⟨⟨Z785,Z4103,Z785,Z785⟩,Z1859,Z2616,Z3531⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z3824,(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,Z1184,(R u121 Z2106 121),Z2862⟩,⟨⟨Z497,(R Z3941 u86 86),Z497,Z497⟩,Z1499,Z2266,Z3086⟩,⟨⟨Z659,Z4049,Z659,Z659⟩,(R Z1653 u92 92),Z2404,Z3327⟩,⟨⟨Z805,Z4119,Z805,Z805⟩,(R u101 Z1892 101),Z2650,Z3613⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3868,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u57 Z1248 57),(R Z2164 u122 122),(R Z2911 u128 128)⟩,⟨⟨Z535,Z3958,Z535,Z535⟩,(R u90 Z1533 90),(R u37 Z2294 37),(R u121 Z3138 121)⟩,⟨⟨Z701,Z4067,Z701,Z701⟩,Z1724,Z2462,Z3385⟩,⟨⟨(R Z938 u20 20),Z4136,(R Z938 u20 20),(R Z938 u20 20)⟩,(R u101 Z1933 101),Z2722,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3735,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1038,(R Z4156 u114 114),Z1038,Z1038⟩,Z2023,Z2772⟩,⟨⟨(R u65 Z418 65),Z3906,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1362,Z2222,(R u121 Z2939 121)⟩,⟨⟨Z573,(R Z4002 u86 86),Z573,Z573⟩,Z1581,Z2348,Z3252⟩,⟨⟨Z759,Z4089,Z759,Z759⟩,Z1828,(R u57 Z2503 57),Z3454⟩⟩,⟨⟨⟨Z159,Z3783,Z159,Z159⟩,(R u71 Z1158 71),Z2061,Z2834⟩,⟨⟨(R u90 Z469 90),Z3926,(R u90 Z469 90),(R u90 Z469 90)⟩,Z1447,Z2254,(R u57 Z3015 57)⟩,⟨⟨Z626,Z4037,Z626,Z626⟩,Z1602,Z2373,(R u64 Z3278 64)⟩,⟨⟨Z791,Z4107,Z791,Z791⟩,Z1866,Z2630,Z3572⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3829,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1198,Z2126,(R u64 Z2879 64)⟩,⟨⟨Z509,Z3946,Z509,Z509⟩,Z1504,Z2270,(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z675,Z4055,Z675,Z675⟩,(R (R Z1657 u92 92) u128 128),Z2414,Z3333⟩,⟨⟨Z809,Z4124,Z809,Z809⟩,(R u101 Z1899 101),Z2679,Z3617⟩⟩,⟨⟨⟨Z360,Z3876,Z360,Z360⟩,(R u57 Z1254 57),(R Z2169 u122 122),(R u57 Z2917 57)⟩,⟨⟨Z544,Z3964,Z544,Z544⟩,Z1542,(R u101 Z2310 101),(R u121 Z3149 121)⟩,⟨⟨Z705,Z4071,Z705,Z705⟩,Z1729,Z2468,Z3394⟩,⟨⟨(R u84 Z952 84),Z4140,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u101 Z1937 101),(R u101 Z2736 101),Z3674⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3756,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1074 u69 69) u81 81) u86 86),Z4160,(R (R (R Z1074 u69 69) u81 81) u86 86),(R (R (R Z1074 u69 69) u81 81) u86 86)⟩,Z2035,(R (R Z2801 u86 86) u114 114)⟩,⟨⟨(R u65 Z428 65),Z3912,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1366,Z2227,(R u121 Z2943 121)⟩,⟨⟨Z585,(R Z4008 u86 86),Z585,Z585⟩,Z1585,Z2358,(R Z3258 u128 128)⟩,⟨⟨Z769,Z4094,Z769,Z769⟩,Z1844,(R Z2563 u18 18),Z3465⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3789,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u71 Z1167 71),(R u57 Z2074 57),Z2843⟩,⟨⟨(R u90 Z476 90),Z3931,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1472,Z2258,(R u121 Z3029 121)⟩,⟨⟨Z641,Z4041,Z641,Z641⟩,(R u64 Z1610 64),Z2379,(R u64 (R Z3285 u60 60) 64)⟩,⟨⟨Z797,(R Z4111 u60 60),Z797,Z797⟩,Z1870,Z2641,Z3578⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3835,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u84 Z1215 84),Z2141,Z2889⟩,⟨⟨Z520,Z3950,Z520,Z520⟩,Z1514,Z2274,(R u57 Z3111 57)⟩,⟨⟨Z686,(R Z4059 u114 114),Z686,Z686⟩,(R u37 (R u1 Z1672 1) 37),Z2427,Z3338⟩,⟨⟨(R u1 Z827 1),Z4128,(R u1 Z827 1),(R u1 Z827 1)⟩,(R u37 Z1907 37),Z2690,Z3647⟩⟩,⟨⟨⟨(R u71 Z367 71),Z3880,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u121 Z1274 121),Z2193,(R u57 Z2922 57)⟩,⟨⟨Z549,Z3970,Z549,Z549⟩,Z1554,(R u101 Z2317 101),Z3193⟩,⟨⟨Z728,Z4075,Z728,Z728⟩,(R (R Z1761 u66 66) u114 114),Z2476,Z3424⟩,⟨⟨(R u84 (R u82 Z999 82) 84),(R Z4144 u60 60),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,(R u101 Z1941 101),(R u101 Z2745 101),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3760,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1097 u18 18),Z4164,(R Z1097 u18 18),(R Z1097 u18 18)⟩,Z2052,Z2806⟩,⟨⟨Z444,Z3916,Z444,Z444⟩,(R Z1388 u92 92),Z2234,(R u57 Z2952 57)⟩,⟨⟨(R Z596 u92 92),(R Z4012 u86 86),(R Z596 u92 92),(R Z596 u92 92)⟩,Z1590,Z2365,(R Z3262 u128 128)⟩,⟨⟨Z774,(R Z4098 u60 60),Z774,Z774⟩,Z1851,(R Z2567 u18 18),Z3501⟩⟩,⟨⟨⟨Z267,Z3805,Z267,Z267⟩,(R u71 Z1174 71),(R u121 Z2093 121),Z2856⟩,⟨⟨(R u90 Z485 90),Z3935,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1495,Z2262,(R u121 Z3039 121)⟩,⟨⟨(R Z649 u69 69),Z4045,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u64 Z1626 64),Z2388,Z3322⟩,⟨⟨Z801,Z4115,Z801,Z801⟩,(R u37 (R Z1888 u5 5) 37),Z2645,Z3591⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3841,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u84 Z1227 84),Z2152,(R Z2906 u128 128)⟩,⟨⟨Z526,(R Z3954 u114 114),Z526,Z526⟩,(R u90 Z1527 90),(R u37 Z2281 37),(R u57 Z3124 57)⟩,⟨⟨Z697,Z4063,Z697,Z697⟩,(R u101 (R u65 Z1698 65) 101),Z2435,Z3373⟩,⟨⟨Z928,Z4132,Z928,Z928⟩,(R u37 Z1912 37),(R Z2694 u114 114),Z3654⟩⟩,⟨⟨⟨Z386,Z3884,Z386,Z386⟩,(R u90 (R u82 Z1331 82) 90),Z2201,(R u57 Z2926 57)⟩,⟨⟨Z563,(R Z3974 u114 114),Z563,Z563⟩,Z1558,Z2335,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u71 Z740 71),Z4079,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1787,(R Z2485 u128 128),Z3433⟩,⟨⟨(R u84 (R u82 Z1009 82) 84),Z4148,(R u84 (R u82 Z1009 82) 84),(R u84 (R u82 Z1009 82) 84)⟩,(R u37 (R u7 Z1973 7) 37),Z2760,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3722,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨Z1028,(R Z4153 u114 114),Z1028,Z1028⟩,(R u101 (R u71 Z2000 71) 101),Z2768⟩,⟨⟨(R u1 Z405 1),Z3898,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1349,Z2219,(R u121 Z2936 121)⟩,⟨⟨Z570,Z3979,Z570,Z570⟩,Z1566,Z2344,(R u64 Z3214 64)⟩,⟨⟨(R u71 Z749 71),Z4086,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1817,(R u57 Z2493 57),Z3443⟩⟩,⟨⟨⟨Z152,Z3778,Z152,Z152⟩,(R u7 Z1132 7),Z2057,Z2824⟩,⟨⟨Z458,Z3923,Z458,Z458⟩,Z1393,Z2251,(R u57 Z3012 57)⟩,⟨⟨Z605,Z4034,Z605,Z605⟩,Z1598,Z2370,(R u64 Z3272 64)⟩,⟨⟨Z787,Z4104,Z787,Z787⟩,Z1860,Z2618,Z3534⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3826,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1191,(R u121 Z2109 121),(R u64 Z2867 64)⟩,⟨⟨Z499,Z3943,Z499,Z499⟩,Z1500,Z2267,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z661,Z4050,Z661,Z661⟩,(R (R Z1654 u92 92) u128 128),Z2406,Z3328⟩,⟨⟨Z806,(R Z4120 u114 114),Z806,Z806⟩,(R u101 Z1895 101),Z2653,Z3614⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3873,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u57 Z1250 57),(R Z2166 u122 122),(R u57 Z2914 57)⟩,⟨⟨Z538,Z3959,Z538,Z538⟩,Z1536,Z2299,(R u121 Z3142 121)⟩,⟨⟨Z702,Z4068,Z702,Z702⟩,Z1726,Z2463,Z3386⟩,⟨⟨(R Z940 u20 20),(R Z4137 u60 60),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u101 Z1934 101),(R u101 Z2729 101),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3746,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1041,(R Z4157 u114 114),Z1041,Z1041⟩,Z2028,Z2773⟩,⟨⟨(R u65 Z422 65),Z3908,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1363,Z2223,(R u121 Z2940 121)⟩,⟨⟨Z579,(R Z4004 u86 86),Z579,Z579⟩,Z1582,Z2349,Z3255⟩,⟨⟨Z761,Z4090,Z761,Z761⟩,Z1839,(R u121 Z2525 121),Z3455⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3784,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u71 Z1161 71),Z2064,Z2837⟩,⟨⟨Z470,(R Z3927 u114 114),Z470,Z470⟩,Z1468,Z2255,(R u121 Z3026 121)⟩,⟨⟨Z631,Z4038,Z631,Z631⟩,Z1603,Z2374,(R u64 Z3279 64)⟩,⟨⟨Z794,(R Z4108 u114 114),Z794,Z794⟩,Z1867,Z2633,Z3574⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3830,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1202,Z2138,Z2882⟩,⟨⟨Z512,Z3947,Z512,Z512⟩,Z1508,Z2271,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z678,Z4056,Z678,Z678⟩,(R (R Z1658 u92 92) u128 128),Z2415,Z3335⟩,⟨⟨Z810,Z4125,Z810,Z810⟩,(R u101 Z1901 101),(R u84 Z2680 84),Z3619⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3877,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u121 (R u90 Z1265 90) 121),Z2170,(R u57 Z2918 57)⟩,⟨⟨Z545,Z3965,Z545,Z545⟩,(R u90 Z1545 90),(R u101 Z2311 101),(R u121 Z3150 121)⟩,⟨⟨(R u7 Z716 7),Z4072,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1730,Z2470,Z3401⟩,⟨⟨Z961,(R Z4141 u114 114),Z961,Z961⟩,(R u101 Z1938 101),(R u101 Z2738 101),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3757,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,Z4161,Z1079,Z1079⟩,Z2048,(R (R Z2802 u86 86) u114 114)⟩,⟨⟨Z436,Z3913,Z436,Z436⟩,Z1367,Z2228,(R u121 Z2944 121)⟩,⟨⟨Z590,(R Z4009 u86 86),Z590,Z590⟩,Z1586,Z2359,(R Z3259 u128 128)⟩,⟨⟨Z770,Z4095,Z770,Z770⟩,Z1846,(R Z2564 u18 18),Z3477⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3791,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u71 Z1169 71),(R u57 Z2076 57),Z2847⟩,⟨⟨(R u90 Z478 90),Z3932,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1475,Z2259,(R u121 Z3036 121)⟩,⟨⟨Z644,Z4042,Z644,Z644⟩,(R u64 Z1613 64),Z2380,Z3318⟩,⟨⟨Z798,Z4112,Z798,Z798⟩,(R u37 Z1873 37),Z2642,Z3579⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3837,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1217,Z2142,Z2897⟩,⟨⟨Z522,Z3951,Z522,Z522⟩,Z1515,Z2275,(R u57 Z3112 57)⟩,⟨⟨Z688,Z4060,Z688,Z688⟩,(R u37 (R u1 Z1677 1) 37),Z2430,Z3339⟩,⟨⟨(R u1 Z830 1),Z4129,(R u1 Z830 1),(R u1 Z830 1)⟩,(R u37 Z1908 37),(R u84 Z2691 84),Z3649⟩⟩,⟨⟨⟨(R u71 Z368 71),Z3881,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 Z1277 121),Z2194,(R u57 Z2923 57)⟩,⟨⟨Z554,Z3971,Z554,Z554⟩,Z1555,Z2325,Z3204⟩,⟨⟨(R u71 Z733 71),(R Z4076 u60 60),(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R Z1763 u66 66) u114 114),Z2479,Z3425⟩,⟨⟨(R u84 (R u82 Z1000 82) 84),Z4145,(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,Z1957,Z2748,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3762,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1098 u18 18),(R Z4165 u60 60),(R Z1098 u18 18),(R Z1098 u18 18)⟩,Z2053,Z2807⟩,⟨⟨Z447,Z3919,Z447,Z447⟩,(R Z1389 u92 92),Z2236,(R u57 Z2954 57)⟩,⟨⟨(R Z597 u92 92),(R Z4013 u86 86),(R Z597 u92 92),(R Z597 u92 92)⟩,Z1592,Z2366,Z3263⟩,⟨⟨Z775,Z4099,Z775,Z775⟩,Z1852,Z2594,Z3505⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3808,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u71 Z1175 71),(R u121 Z2096 121),Z2858⟩,⟨⟨(R Z488 u66 66),Z3936,(R Z488 u66 66),(R Z488 u66 66)⟩,Z1496,Z2263,(R u121 Z3040 121)⟩,⟨⟨(R Z651 u69 69),Z4046,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1627,Z2389,Z3323⟩,⟨⟨Z802,Z4116,Z802,Z802⟩,(R u101 Z1889 101),Z2646,Z3593⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3854,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1228,Z2154,(R Z2907 u128 128)⟩,⟨⟨Z529,Z3955,Z529,Z529⟩,Z1529,(R u37 Z2285 37),(R u121 Z3132 121)⟩,⟨⟨Z698,Z4064,Z698,Z698⟩,(R u101 (R u65 Z1703 65) 101),Z2437,Z3375⟩,⟨⟨Z930,Z4133,Z930,Z930⟩,(R u37 Z1915 37),Z2700,Z3656⟩⟩,⟨⟨⟨Z387,Z3885,Z387,Z387⟩,(R (R (R u90 Z1337 90) u92 92) u122 122),Z2203,(R u57 Z2927 57)⟩,⟨⟨Z564,Z3975,Z564,Z564⟩,Z1559,Z2336,(R Z3209 u122 122)⟩,⟨⟨(R u71 Z742 71),Z4080,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1788,(R Z2486 u128 128),Z3434⟩,⟨⟨(R u84 (R u82 Z1012 82) 84),Z4149,(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,(R u37 (R u7 Z1974 7) 37),Z2762,Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2226918 ok2226918)
