import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2446945 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 117659824472116) (lf 1204357) (lf 1204357)) (lf 11879702699) (lf 12544308438262711230484) (lf 1085497268139327664)) (node (node (lf 46731190542357) (lf 125358687682646) (lf 46731190542357) (lf 46731190542357)) (lf 31339772698647) (lf 14967087323) (lf 139104664395965)) (node (lf 981886983818403986) (lf 68723570860085) (lf 1603345246266916965) (lf 3359031)) (node (lf 8412490009117514285188) (lf 954875284611965060) (lf 15906726115) (lf 85772107743256))) (node (node (node (lf 40134926082057) (lf 131953610063926) (lf 40134926082057) (lf 40134926082057)) (lf 132503030849705) (lf 1540295949653041174) (lf 1728691)) (node (node (lf 117110136283269) (lf 139653412798566) (lf 117110136283269) (lf 117110136283269)) (lf 31339772813353) (lf 139103053766813) (lf 140204243271902)) (node (lf 1302559) (lf 106115557187741) (lf 13208400242012188368934) (lf 3342673)) (node (lf 1035927981531660455) (lf 114912455598217) (lf 139104127639725) (lf 92369446043676))) (node (node (node (lf 24740957921293) (lf 117660629778496) (lf 24740957921293) (lf 24740957921293)) (lf 3959857203) (lf 48934106603593) (lf 16443547861)) (node (lf 118209782145171) (lf 4362543129) (lf 1826911) (lf 3449251)) (node (lf 87046201075363972919820304) (lf 139100905971869) (lf 57731273498697) (lf 3391845)) (node (lf 128104984289445) (lf 14832738501) (lf 1957999) (lf 94569274638376))) (node (node (node (lf 2214731785) (lf 116561655005256) (lf 2214731785) (lf 2214731785)) (lf 93091568007182266614972436) (lf 6510288921) (lf 17114783927)) (node (lf 972861642219094152) (lf 1531963) (lf 123710025212121) (lf 3522841)) (node (lf 125905424130211) (lf 4362592289) (lf 7047028777) (lf 3252619)) (node (lf 129205167022243) (lf 132505178546321) (lf 1974385) (lf 100067101294636)))) (node (node (node (node (lf 9463472261) (lf 131953475846196) (lf 9463472261) (lf 9463472261)) (lf 16040452267) (lf 121510599237781) (lf 974899)) (node (node (lf 99516071190675) (lf 139652339056726) (lf 99516071190675) (lf 99516071190675)) (lf 93696104730989123407855638) (lf 14967070875) (lf 139104060407996)) (node (lf 85837127663781805736280084) (lf 35738221977645) (lf 1603345246266892324) (lf 3506487)) (node (lf 30239724216359) (lf 14362935495) (lf 15772442795) (lf 102264782405656))) (node (node (node (lf 84122371432581) (lf 1523770) (lf 84122371432581) (lf 84122371432581)) (lf 132503030833321) (lf 122609976631495) (lf 958565)) (node (lf 1237015) (lf 35737953558553) (lf 139103322218701) (lf 1040481)) (node (lf 6375596055) (lf 139100906021045) (lf 128108608413863) (lf 3473749)) (node (lf 89464347826477860678582308) (lf 7969930299079227113608) (lf 139104396091597) (lf 102265050841116))) (node (node (node (lf 95118293049477) (lf 131954281152576) (lf 95118293049477) (lf 95118293049477)) (lf 12148170915) (lf 53332287348761) (lf 1040503)) (node (lf 963870386017198226) (lf 101717107974297) (lf 140202833862875) (lf 3383707)) (node (lf 12013854883) (lf 35738356244535) (lf 7047274569) (lf 3359079)) (node (lf 8560118009301034123428) (lf 14832738445) (lf 140203907735787) (lf 105564391079976))) (node (node (node (lf 11879456905) (lf 126457259802696) (lf 11879456905) (lf 11879456905)) (lf 103915996995749) (lf 119311441764505) (lf 974953)) (node (lf 972878684850651272) (lf 103366643826858) (lf 1013431976714764496) (lf 3178785)) (node (lf 99517413531813) (lf 12953551032) (lf 132506789404873) (lf 3449251)) (node (lf 59927477755949) (lf 14430150867) (lf 132507192107217) (lf 117659287601196)))) (node (node (node (node (lf 10000375941) (lf 105565330604086) (lf 10000375941) (lf 10000375941)) (lf 35737416605737) (lf 8117540287063797563540) (lf 2007267)) (node (node (lf 86321931657349) (lf 138553498501216) (lf 86321931657349) (lf 86321931657349)) (lf 828762948696850582) (lf 68725987057749) (lf 8523735103)) (node (lf 121508719730837) (lf 68723839311917) (lf 9003074085041039229124) (lf 3277119)) (node (lf 100617059377319) (lf 1477237858288402505) (lf 62129722662957) (lf 116558433779736))) (node (node (node (lf 110512261111941) (lf 123157785346106) (lf 110512261111941) (lf 110512261111941)) (lf 106114751733905) (lf 9076798002144061571270) (lf 8389566549)) (node (lf 1252047979033116695) (lf 3825655833) (lf 139103053717661) (lf 1024065)) (node (lf 14966579355) (lf 106115557138605) (lf 9076870068535266394278) (lf 3408215)) (node (lf 97318121824421) (lf 8560262142083443753096) (lf 139104127590573) (lf 116558702215196))) (node (node (node (lf 918828891648401540) (lf 1736788) (lf 918828891648401540) (lf 918828891648401540)) (lf 12282388627) (lf 53332287332425) (lf 8523800679)) (node (lf 48929945346057) (lf 106115288703145) (lf 140202833862815) (lf 3162383)) (node (lf 8338730055520019054755) (lf 69823350956087) (lf 62129454227529) (lf 3539303)) (node (lf 8560118009301034107016) (lf 1513271053890756624) (lf 140203907735727) (lf 117659019165736))) (node (node (node (lf 10134659219) (lf 117661971955796) (lf 10134659219) (lf 10134659219)) (lf 103915996881045) (lf 123709622493385) (lf 13872483031964266987576)) (node (lf 102815008792731) (lf 102816283967642) (lf 123709823844560) (lf 3522857)) (node (lf 125906229469349) (lf 117111747322053) (lf 132506789388457) (lf 3187075)) (node (lf 130304812884109) (lf 14430134419) (lf 132507057856721) (lf 138550008840236)))) (node (node (node (node (lf 13221666949) (lf 117659958689846) (lf 13221666949) (lf 13221666949)) (lf 91882494649641645491191824) (lf 9003002018649834291348) (lf 2023635)) (node (node (lf 117108257235077) (lf 138553766936676) (lf 117108257235077) (lf 117108257235077)) (lf 1107986675685179542) (lf 123709890978005) (lf 17114775790)) (node (lf 990895282651873428) (lf 68723570810909) (lf 9003074083391570215076) (lf 3375433)) (node (lf 127005875364007) (lf 119310502125765) (lf 139104396091627) (lf 126454038577176))) (node (node (node (lf 110512261243017) (lf 139650460008506) (lf 110512261243017) (lf 110512261243017)) (lf 7084346957107568115856) (lf 9076798002144061472918) (lf 7852433461)) (node (lf 100615985504407) (lf 31339638497305) (lf 9298167940976811344028) (lf 794689)) (node (lf 53328528793629) (lf 139101174472877) (lf 9076870067985174806694) (lf 3277151)) (node (lf 101716168335497) (lf 15705260236) (lf 8855504637150434525356) (lf 126454307012636))) (node (node (node (lf 1433745) (lf 1884262) (lf 1433745) (lf 1433745)) (lf 1482805) (lf 48933972287513) (lf 7986798647)) (node (lf 119307280507017) (lf 864792845495992488) (lf 1008928926708973726) (lf 3277079)) (node (lf 55528894308389) (lf 96114251527134608856825886) (lf 57731139051561) (lf 3359091)) (node (lf 102815948431523) (lf 123709085556881) (lf 140203773452463) (lf 131952670539816))) (node (node (node (lf 14161240211) (lf 131955623329876) (lf 14161240211) (lf 14161240211)) (lf 9002839869819446395028) (lf 1008925627905638600) (lf 8389615677)) (node (lf 120407194820755) (lf 35738222026781) (lf 15772475619) (lf 3424565)) (node (lf 125905692565637) (lf 117111478853765) (lf 1049465172316979368) (lf 3441021)) (node (lf 4228259887) (lf 1531287651155116117) (lf 1085498367919587536) (lf 105565196386356))))) (node (node (node (node (node (lf 1335429) (lf 123157382692916) (lf 1335429) (lf 1335429)) (lf 11879702695) (lf 121510599237843) (lf 974965)) (node (node (lf 46732801155093) (lf 126458199326806) (lf 46732801155093) (lf 46732801155093)) (lf 34638307680279) (lf 14832853203) (lf 139104597410012)) (node (lf 981886983952621714) (lf 33539064438813) (lf 13134604257418583777316) (lf 3408183)) (node (lf 8412526037914533249156) (lf 1026932878649892996) (lf 15906726059) (lf 92369177608216))) (node (node (node (lf 1188972293469110281) (lf 138550679928886) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 132504104607919) (lf 12618104422856315822102) (lf 1108019663920054450)) (node (node (lf 6641530511650192507012) (lf 138554572243056) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 31339772813337) (lf 123709890928845) (lf 1040509)) (node (lf 4228128799) (lf 139101174472891) (lf 1612353544764842022) (lf 3375445)) (node (lf 1035927981531652258) (lf 119310502109321) (lf 139104396091621) (lf 94568469331996))) (node (node (node (lf 95118293082253) (lf 123158187999296) (lf 95118293082253) (lf 95118293082253)) (lf 3959873587) (lf 5973401685) (lf 16443547829)) (node (lf 118209782210711) (lf 3825541145) (lf 53332690001951) (lf 3482023)) (node (lf 11208532131) (lf 139100905906333) (lf 57731273498665) (lf 3457381)) (node (lf 128104447385737) (lf 15906480325) (lf 69826572574823) (lf 98967321215016))) (node (node (node (lf 3288473609) (lf 117661166649416) (lf 3288473609) (lf 3288473609)) (lf 93091568025196665124454420) (lf 5973286937) (lf 16577781975)) (node (lf 972878684850667668) (lf 94905178124558541550665770) (lf 123710025212113) (lf 3391773)) (node (lf 99517413499043) (lf 96716463925156082222497824) (lf 132506789404901) (lf 3375481)) (node (lf 837765199746654370) (lf 132506252353681) (lf 62129856946257) (lf 102266124582956)))) (node (node (node (node (lf 10000343173) (lf 138550545711156) (lf 10000343173) (lf 10000343173)) (lf 16040452263) (lf 119311307415701) (lf 1007667)) (node (node (lf 117108257235091) (lf 125359358771296) (lf 117108257235091) (lf 117108257235091)) (lf 93696104703966975552176150) (lf 14698569883) (lf 1139544861982818492)) (node (lf 121506572230805) (lf 35738221977629) (lf 13134604257418583777316) (lf 3522871)) (node (lf 56628540153895) (lf 15436677319) (lf 1071986469458690218) (lf 105563317338136))) (node (node (node (lf 92918464454789) (lf 109963645616186) (lf 92918464454789) (lf 92918464454789)) (lf 106114751766673) (lf 118211661586583) (lf 958549)) (node (lf 30238650343447) (lf 4362543159) (lf 123709890863261) (lf 1040449)) (node (lf 6375858207) (lf 103916399599773) (lf 131407143297191) (lf 3490133)) (node (lf 89464347826474012186542088) (lf 8560226109437932765320) (lf 139104396091565) (lf 105563585773596))) (node (node (node (lf 112710479093893) (lf 138551351017536) (lf 112710479093893) (lf 112710479093893)) (lf 12148170899) (lf 5973401673) (lf 974951)) (node (lf 963870386419859607) (lf 106115288719529) (lf 123710025195679) (lf 3178761)) (node (lf 15235080355) (lf 35738356244527) (lf 7047274537) (lf 3408231)) (node (lf 8560081976655523119240) (lf 15906480269) (lf 132507192090799) (lf 1376296))) (node (node (node (lf 14026940553) (lf 131954818023496) (lf 14026940553) (lf 14026940553)) (lf 103916265447589) (lf 123709622509769) (lf 974937)) (node (lf 1269787) (lf 103366643826842) (lf 123709958095064) (lf 3375401)) (node (lf 95119098552453) (lf 12953551024) (lf 132506789404841) (lf 3473785)) (node (lf 103915460059277) (lf 14698586323) (lf 132507192107185) (lf 123156845821996)))) (node (node (node (node (lf 11074117765) (lf 1490998) (lf 11074117765) (lf 11074117765)) (lf 26941055115281) (lf 9003002018649834406036) (lf 2007251)) (node (node (lf 99516339658901) (lf 139653010145376) (lf 99516339658901) (lf 99516339658901)) (lf 1107986675685277862) (lf 53332555767837) (lf 8523604031)) (node (lf 121508719730829) (lf 68723839311901) (lf 9003074085041039229092) (lf 3350935)) (node (lf 127005338443943) (lf 1477237858288345096) (lf 68727060930605) (lf 117657945423896))) (node (node (node (lf 92919001391241) (lf 125356808634426) (lf 92919001391241) (lf 92919001391241)) (lf 132504104607913) (lf 8191327264458147414166) (lf 8389566517)) (node (lf 87421443301523) (lf 35737953542185) (lf 139103053652125) (lf 8389533761)) (node (lf 14966579351) (lf 106115557138589) (lf 8781695141208057757862) (lf 3473751)) (node (lf 101716705222823) (lf 1794253) (lf 130307497500845) (lf 117658213859356))) (node (node (node (lf 918828892453707908) (lf 1753174) (lf 918828892453707908) (lf 918828892453707908)) (lf 12550824099) (lf 6510288981) (lf 8523800663)) (node (lf 84628054252200188107210772) (lf 106115288703129) (lf 140202699612375) (lf 3244303)) (node (lf 1351717) (lf 34638576148527) (lf 62129454227497) (lf 3285391)) (node (lf 1400875) (lf 123709085556937) (lf 140203773485287) (lf 123156577386536))) (node (node (node (lf 10403094675) (lf 123159530176596) (lf 10403094675) (lf 10403094675)) (lf 6936804533563976614036) (lf 123709622493337) (lf 8389615675)) (node (lf 120407194837147) (lf 1548349) (lf 15504023779) (lf 3309873)) (node (lf 125905424130181) (lf 125907840344261) (lf 128108474212521) (lf 3375485)) (node (lf 8707709976289488486564) (lf 14698569875) (lf 132507057856689) (lf 139649520484396)))) (node (node (node (node (lf 13221798021) (lf 123157516910646) (lf 13221798021) (lf 13221798021)) (lf 106114751783085) (lf 1761367) (lf 2023603)) (node (node (lf 117110136316053) (lf 139653278580836) (lf 117110136316053) (lf 117110136316053)) (lf 1107986125593821334) (lf 139103322218715) (lf 17114775774)) (node (lf 990895282651873420) (lf 68723570745373) (lf 9003074085041038983332) (lf 3408201)) (node (lf 819750800968704162) (lf 110514274869385) (lf 132507057873069) (lf 131951596797976))) (node (node (node (lf 756688309946753156) (lf 1572928) (lf 756688309946753156) (lf 756688309946753156)) (lf 8855234388183685070992) (lf 9076798001593970114710) (lf 16980549861)) (node (lf 118208171548823) (lf 3825639465) (lf 9298167940976811278492) (lf 7584096321)) (node (lf 35736342732825) (lf 139101174472861) (lf 1908841) (lf 3318163)) (node (lf 128105521160359) (lf 14027432133) (lf 9298240007368015970476) (lf 131951865233436))) (node (node (node (lf 1433759) (lf 1966192) (lf 1433759) (lf 1433759)) (lf 93089501971846011145191444) (lf 5973385241) (lf 7986667575)) (node (lf 119307280490633) (lf 833265998702641304) (lf 1144036915530088606) (lf 3375385)) (node (lf 55528894341157) (lf 96114251522628260181950494) (lf 7584161865) (lf 3391859)) (node (lf 129204227498147) (lf 132505178579089) (lf 1080995317913796782) (lf 138549740404776))) (node (node (node (lf 7748434236364146507923) (lf 138552693194836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9002857884217955877012) (lf 1008925627905638552) (lf 8389501021)) (node (lf 837756402579759250) (lf 68723839311931) (lf 15504007331) (lf 3473717)) (node (lf 125906229436549) (lf 125907571875973) (lf 1080992019110232232) (lf 3473789)) (node (lf 7449485359) (lf 1531274456747122708) (lf 1085498367919587504) (lf 1474612))))) (node (node (node (node (node (lf 1335443) (lf 125356405981236) (lf 1335443) (lf 1335443)) (lf 16040468655) (lf 121510330785989) (lf 1007733)) (node (node (lf 46732801187861) (lf 131955757547606) (lf 46732801187861) (lf 46732801187861)) (lf 34638307581975) (lf 14832853147) (lf 139104597409980)) (node (lf 1286173) (lf 68723570860077) (lf 1603340847951945764) (lf 3424567)) (node (lf 8412526040113757855876) (lf 1026937276964839556) (lf 16040943843) (lf 98966247473176))) (node (node (node (lf 1188989885655154697) (lf 139650191573046) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 106114751766697) (lf 122610110881943) (lf 2007157)) (node (node (lf 7822122132367603810436) (lf 139654083887216) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3825655861) (lf 139103322218709) (lf 8523849825)) (node (lf 2080595991) (lf 103916399665325) (lf 13208400242012188368934) (lf 3391829)) (node (lf 1384489) (lf 128107132035209) (lf 132507057823949) (lf 98966515908636))) (node (node (node (lf 112710479126669) (lf 125357211287616) (lf 112710479126669) (lf 112710479126669)) (lf 12282405043) (lf 48934106603545) (lf 16443416757)) (node (lf 819742003801809042) (lf 106115288719541) (lf 1576329145255452702) (lf 3514795)) (node (lf 11476967587) (lf 9298023808194401632412) (lf 7584161895) (lf 3506533)) (node (lf 128104984289417) (lf 13758931085) (lf 1648386740367253550) (lf 100066832859176))) (node (node (node (lf 5435957257) (lf 123158724870216) (lf 5435957257) (lf 5435957257)) (lf 93091568025198314593222676) (lf 123709622509781) (lf 16577781943)) (node (lf 7969822186296669536392) (lf 94905178124558541550665754) (lf 123710025179345) (lf 3522845)) (node (lf 125905692565667) (lf 106115557171377) (lf 128108608659657) (lf 3408249)) (node (lf 1053937981860438178) (lf 1008921229187940496) (lf 7584194609) (lf 105564659515436)))) (node (node (node (node (lf 11074084997) (lf 139650057355316) (lf 11074084997) (lf 11074084997)) (lf 1071953480082866342) (lf 121510330671253) (lf 1666398940256174130)) (node (node (lf 99516339626131) (lf 126458870415456) (lf 99516339626131) (lf 99516339626131)) (lf 93696104730989123407757334) (lf 999920078253867162) (lf 2089087)) (node (lf 121508719730843) (lf 68723839311925) (lf 128108474179749) (lf 3359035)) (node (lf 100616656707747) (lf 15436792007) (lf 1941613) (lf 1245208))) (node (node (node (lf 92919001325701) (lf 116560715481146) (lf 92919001325701) (lf 92919001325701)) (lf 132504104607917) (lf 135804653068487) (lf 958517)) (node (lf 47832447000599) (lf 31339772715033) (lf 139103322218653) (lf 1024113)) (node (lf 86441664369572614550798358) (lf 139100906021037) (lf 135805189808295) (lf 3539285)) (node (lf 89464347826477860678582280) (lf 8560262138234951729288) (lf 132507057627309) (lf 1277980))) (node (node (node (lf 112711552966797) (lf 139650862661696) (lf 112711552966797) (lf 112711552966797)) (lf 12550856883) (lf 48934106505241) (lf 974935)) (node (lf 963870386419851410) (lf 106115288719513) (lf 140202833862871) (lf 3227913)) (node (lf 12013887651) (lf 35738356211759) (lf 57731273269289) (lf 3457383)) (node (lf 8560118005452542083208) (lf 8707854109071898083468) (lf 140203907735783) (lf 109962437656616))) (node (node (node (lf 14027202705) (lf 138551887888456) (lf 14027202705) (lf 14027202705)) (lf 134702859493557) (lf 123709622509721) (lf 958553)) (node (lf 32437673631771) (lf 103366643761306) (lf 123709958095056) (lf 3408169)) (node (lf 125905692598437) (lf 12953518256) (lf 128108608430249) (lf 3506553)) (node (lf 103915728511141) (lf 14295916691) (lf 132507192074417) (lf 125355869110316)))) (node (node (node (node (lf 13221601413) (lf 109963377180726) (lf 13221601413) (lf 13221601413)) (lf 62125695672361) (lf 9002984002601856041108) (lf 2007219)) (node (node (lf 117108525703317) (lf 126459138850916) (lf 117108525703317) (lf 117108525703317)) (lf 1107986675685277846) (lf 68725987057693) (lf 115457101795695841518534718)) (node (lf 846763051944411276) (lf 33538661785629) (lf 8707908163813707907236) (lf 3440961)) (node (lf 127005875314855) (lf 12101532535098593320968) (lf 68726792429613) (lf 123155503644696))) (node (node (node (lf 110511187435657) (lf 131953878499386) (lf 110511187435657) (lf 110511187435657)) (lf 132503030800529) (lf 9076798002144061571222) (lf 7852564565)) (node (lf 100615582834835) (lf 35737953542169) (lf 9298167940976811344076) (lf 925793)) (node (lf 122056462254230) (lf 139101174472885) (lf 9076843046387410583718) (lf 3490135)) (node (lf 97318121824393) (lf 1925325) (lf 139104127393965) (lf 123155772080156))) (node (node (node (lf 148437157003280) (lf 1835104) (lf 148437157003280) (lf 148437157003280)) (lf 12550824083) (lf 53332287332377) (lf 8523800631)) (node (lf 84628054252196339615170568) (lf 101716973658265) (lf 140202699612319) (lf 3260687)) (node (lf 29140078370853) (lf 34638576148511) (lf 7047258185) (lf 3309935)) (node (lf 102816082665643) (lf 132505178579145) (lf 131407411994799) (lf 125355600674856))) (node (node (node (lf 12013707411) (lf 125358553464916) (lf 12013707411) (lf 12013707411)) (lf 9002857885867424759972) (lf 119311307448473) (lf 8523833403)) (node (lf 102814874558611) (lf 35738222026805) (lf 15772459235) (lf 3375413)) (node (lf 99517413499013) (lf 112713432342661) (lf 132506789159081) (lf 3391869)) (node (lf 8707655931444491223180) (lf 981902380739747986) (lf 132507057660081) (lf 100067638165556)))) (node (node (node (node (lf 7231862348606289805445) (lf 125356540198966) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 132503030849709) (lf 1540295950055702615) (lf 1859795)) (node (node (lf 99516339626117) (lf 131956831289446) (lf 99516339626117) (lf 99516339626117)) (lf 1515577) (lf 123709890977949) (lf 17114710238)) (node (lf 8117414155484147122316) (lf 106115557187765) (lf 1892455) (lf 3457353)) (node (lf 1035923583082487970) (lf 119311039013063) (lf 139104127639781) (lf 138548666662936))) (node (node (node (lf 900803498022609028) (lf 109964048269376) (lf 900803498022609028) (lf 900803498022609028)) (lf 1466419) (lf 1777753) (lf 16980549845)) (node (lf 118209782161559) (lf 3825639449) (lf 9298154428528259072156) (lf 3187075)) (node (lf 53328528777241) (lf 103915996946589) (lf 62129454243941) (lf 3514795)) (node (lf 128104447402121) (lf 14832771277) (lf 9298226494919463764140) (lf 138548935098396))) (node (node (node (lf 11678236816) (lf 2064508) (lf 11678236816) (lf 11678236816)) (lf 93091568025198314593337380) (lf 6510288969) (lf 17114783975)) (node (lf 119309428007061) (lf 864792845495894168) (lf 1843297) (lf 3408153)) (node (lf 95119098552483) (lf 1581121) (lf 7584161833) (lf 3473779)) (node (lf 129205167038635) (lf 132506252353737) (lf 1144046262788374702) (lf 139649252048936))) (node (node (node (lf 1220629) (lf 139652204838996) (lf 1220629) (lf 1220629)) (lf 9002857885867424645268) (lf 977398781112287384) (lf 8389500989)) (node (lf 981871590655615122) (lf 33539064504365) (lf 15772442787) (lf 3506485)) (node (lf 6641602578041397330052) (lf 125908377247941) (lf 1080992018976014504) (lf 3383707)) (node (lf 4228243495) (lf 12544308438262711230484) (lf 1085498367919390896) (lf 109963242962996))))) (node (node (node (node (node (lf 10872832132) (lf 126455917625396) (lf 10872832132) (lf 10872832132)) (lf 11745452199) (lf 121510330785941) (lf 958515)) (node (node (lf 86321931657363) (lf 138552827412566) (lf 86321931657363) (lf 86321931657363)) (lf 93696104730989123407855654) (lf 14967070931) (lf 139104597278908)) (node (lf 85835946946058649289785356) (lf 68723570860061) (lf 1603345245998456868) (lf 3473719)) (node (lf 1368103) (lf 127008023060679) (lf 16040943787) (lf 100065759117336))) (node (node (node (lf 1188989886728896521) (lf 105565599039546) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 97318390276241) (lf 119311441649815) (lf 1024117)) (node (node (lf 7822230220957683957892) (lf 139654889193596) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 35737953558569) (lf 123709890928797) (lf 1040497)) (node (lf 4228112407) (lf 103916399665309) (lf 131407277777063) (lf 3424597)) (node (lf 22542605918217) (lf 8560262142083443769540) (lf 132507057823917) (lf 100066027552796))) (node (node (node (lf 112711552868493) (lf 126456722931776) (lf 112711552868493) (lf 112711552868493)) (lf 12550840499) (lf 6510288983) (lf 2023543)) (node (lf 963857191877664914) (lf 101717107974313) (lf 123710025195735) (lf 3547567)) (node (lf 11476983971) (lf 9298010295745849426076) (lf 62129454243881) (lf 3539301)) (node (lf 128105521160329) (lf 15906611405) (lf 132507192090855) (lf 102265856147496))) (node (node (node (lf 11879456909) (lf 125357748158536) (lf 11879456909) (lf 11879456909)) (lf 103916265447603) (lf 119311441764553) (lf 16577650871)) (node (lf 972878684850667656) (lf 103916399583387) (lf 123709890961617) (lf 3490079)) (node (lf 125906229436579) (lf 106115490054320) (lf 128108608659625) (lf 3424633)) (node (lf 1417261) (lf 1080978823225868432) (lf 132507192107241) (lf 1409068)))) (node (node (node (node (lf 13221568645) (lf 102266795671606) (lf 13221568645) (lf 13221568645)) (lf 1450033) (lf 9003002018649834406084) (lf 2023669)) (node (node (lf 117110136283283) (lf 131956428636256) (lf 117110136283283) (lf 117110136283283)) (lf 100617327796375) (lf 1810525) (lf 8523833407)) (node (lf 121506572181645) (lf 35738221912093) (lf 130307497435301) (lf 3522875)) (node (lf 127004935774371) (lf 1646665) (lf 68727060930661) (lf 109961363914776))) (node (node (node (lf 110511187370117) (lf 117660227125306) (lf 110511187370117) (lf 110511187370117)) (lf 132503030833297) (lf 122609976533143) (lf 8389566565)) (node (lf 47832447049751) (lf 3825655849) (lf 139103053717709) (lf 1024097)) (node (lf 10671579287) (lf 139100906021021) (lf 9076870068535266394310) (lf 3359063)) (node (lf 89464347826477860678565896) (lf 8560262142083443769480) (lf 139104127590605) (lf 109961632350236))) (node (node (node (lf 918820095555379332) (lf 1638472) (lf 918820095555379332) (lf 918820095555379332)) (lf 12282388643) (lf 5973401625) (lf 974903)) (node (lf 1253401) (lf 101717107875993) (lf 123710025162911) (lf 3326217)) (node (lf 15235113123) (lf 35738356211743) (lf 7584161893) (lf 3506535)) (node (lf 8560118009301034123400) (lf 1712209) (lf 132507192058031) (lf 116559507521576))) (node (node (node (lf 936845489248239752) (lf 139651399532616) (lf 936845489248239752) (lf 936845489248239752)) (lf 101716973625493) (lf 119311441666201) (lf 860249)) (node (lf 87421711769747) (lf 846779546229620890) (lf 123709958062288) (lf 3457321)) (node (lf 99517145063557) (lf 106115490054320) (lf 132506789388489) (lf 3539321)) (node (lf 130304812884133) (lf 14698602707) (lf 132507191877809) (lf 131952938975276)))) (node (node (node (node (lf 11074183301) (lf 116560447045686) (lf 11074183301) (lf 11074183301)) (lf 62126769446953) (lf 9003002017000365523092) (lf 2023651)) (node (node (lf 99516071190661) (lf 131956697071716) (lf 99516071190661) (lf 99516071190661)) (lf 9076626847213796245654) (lf 68725718556701) (lf 140204243271902)) (node (lf 990878240020267148) (lf 68723570810925) (lf 9003056068993060733092) (lf 3547567)) (node (lf 127005875298467) (lf 114912455614661) (lf 132507057873125) (lf 125354526933016))) (node (node (node (lf 110512261177481) (lf 138550948364346) (lf 110512261177481) (lf 110512261177481)) (lf 132504104607889) (lf 9076770979996205891734) (lf 7852564533)) (node (lf 118207768879251) (lf 4362543157) (lf 8265136760400524181660) (lf 925761)) (node (lf 18144022470681) (lf 106115557073053) (lf 9076870068535266164902) (lf 3539287)) (node (lf 128104984289447) (lf 1925339) (lf 9298240007368016167084) (lf 125354795368476))) (node (node (node (lf 1302673) (lf 1867876) (lf 1302673) (lf 1302673)) (lf 6863008549520194945170) (lf 5973385289) (lf 7986798679)) (node (lf 84628054252200188107194376) (lf 106115288604825) (lf 140202699579551) (lf 3293455)) (node (lf 55528357437477) (lf 69823216705591) (lf 7047258153) (lf 3482023)) (node (lf 129204361732267) (lf 132506252353741) (lf 140203773485231) (lf 126455112319016))) (node (node (node (lf 10403111059) (lf 126458065109076) (lf 10403111059) (lf 10403111059)) (lf 9002857885867424759956) (lf 123709622395033) (lf 2072701)) (node (lf 120409073885339) (lf 35738222026797) (lf 15369789603) (lf 3391797)) (node (lf 125906229502117) (lf 125908377215173) (lf 1080992019110461608) (lf 3416479)) (node (lf 8707709974640019669132) (lf 1744981) (lf 132506789224625) (lf 102266661453876)))) (node (node (node (node (lf 1122313) (lf 126456051843126) (lf 1122313) (lf 1122313)) (lf 106114751783081) (lf 12618104422856315822102) (lf 1859763)) (node (node (lf 117108525670533) (lf 138553901154406) (lf 117108525670533) (lf 117108525670533)) (lf 35737953558581) (lf 139103053766869) (lf 140204243271902)) (node (lf 990895282651824268) (lf 106115557187757) (lf 1612353545167503463) (lf 3490121)) (node (lf 1035927981128999074) (lf 128107668906183) (lf 130307900350637) (lf 139648178307096))) (node (node (node (lf 900812294115631236) (lf 116561118134336) (lf 900812294115631236) (lf 900812294115631236)) (lf 3691421747) (lf 53332287348821) (lf 16980549813)) (node (lf 100615985488019) (lf 4362543145) (lf 9298167940976408625308) (lf 3416479)) (node (lf 53330676293657) (lf 139100905971885) (lf 7047274597) (lf 3375461)) (node (lf 97318121808009) (lf 15906513101) (lf 9298240007367613317292) (lf 139648446742556))) (node (node (node (lf 1187857) (lf 2080894) (lf 1187857) (lf 1187857)) (lf 93091568025198314593337364) (lf 53332287234073) (lf 17114783959)) (node (lf 828746454143238280) (lf 864792845361676440) (lf 53332690051105) (lf 3490073)) (node (lf 99517145063587) (lf 4362592317) (lf 62129453998121) (lf 3506547)) (node (lf 102816082649251) (lf 123709085524113) (lf 1144045712696983726) (lf 98967589650476))) (node (node (node (lf 29139004497941) (lf 123159664394326) (lf 29139004497941) (lf 29139004497941)) (lf 1499191) (lf 1008925627905540248) (lf 114852565098911132447113276)) (node (lf 981886983952629915) (lf 33539064504349) (lf 1876069) (lf 3522869)) (node (lf 8412526040113757855906) (lf 125908377182341) (lf 16040960235) (lf 3441023)) (node (lf 7449468967) (lf 1531287650886656020) (lf 1085498367650955440) (lf 116560312827956))))))
set_option maxRecDepth 524288 in
private def p2446945 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x252635c87aa8d8b026420a41f383e61abc3de41f3830607cc35487be83e714ec0f985cd0b921ee42a5853f0f421edc119890d0b4618ec3c086830d0a180446982f306460cd41de87b10f521e941dc80830482120412f869b0dfa197c36287b30e56260a0f9c53b0d3219743dc854b0a7e1e844ac87b68307060c32386490c961efc3dc81f30f6a1ad44d887ba83e7060c32687b30c961ee432487bf0c8e286426687bb0b9a1a5a0c1c67112921efc35586a90d4e1a8c3d587b50f761ef44ef81830f02116c2278a208307288c3d783dd13be10f427884a5119612a43d8859908861ecc2678a250bfa18042c385cb0ade15d402e803500de289c029838506720ea434281f3085e18fc0c180e1145300140534a2780220054070842f0751288e4ef8457089628863d887b3098e28824efc43d13be1ec450ac4a509d5277e21e8457142a1eba4a4c671087a277c3d984470896110c3da87af0f62252427584a50f7a1ab43dd8a1587ba13ba4a4c67113be1ecc22387b508861ec422587af089e1e0421e8a230f761adc3568a150f561ef44a484a50f461a0c34389570b1a0bcc19183350f6e1ea43d2824102b62372511c4d109920f7451087bd0d621eac27884a311e228942e48a230bf9289611b822300b9288e2cd858314460174111836b06da17fc34c820d05a60b3416b85690c36067c1a3800501fa0bc2511c237006a17fc037856900a60e3400a83a8944318f42528683143b166450d49df887a197c4f087b508a61ad435787b10f761ef41f489df09a6287450fc5c90d31287631e88d3077226d42074a1b8b520ee250cc6a70f7e191c32687b3142f133434d4a158c9a19c435684430f7a18f43d84a138c52140a508c38d0ada0e22032c39300ca0e42507c08308b20ffa506c67505c5282e30a804313f528262838a0791b20972502c5d1044217fa393c7790ed21c9a4a4c3391291280e32a83570511280623b80e093ff08fc3e249fd899e01724fdc9f700ba27e607882ea93ef075417449f5846607424f9c3770a2127c61ab82e493df199c14a49ed89ee144a4f5c32505d527a6268869a93cf05c413c49e58d7e1c941ff49e3908a168c42449e1899a277e32f869a93bb0d5c426477f849e1dfa4edc0f100b9276604a84b10c7a0fa420949d7852a1f824eac6ab0f7d274e197868693a318f44e7c4b106761a1a4e6c6b90d6e223a4e5c30905ea1f8a4e4c1cf028607424e3c19100b9271648a83fe938718e4319887a93830c2418687f0937f08a40b681d0937b09541298006935b26b43ff8635100926ee26684388dc71ddc37149b9845216ac30049b782d208a40e849b587860f0434149b38ba201724d8c5cd0d3126be32e869a935b18dc31c887493571b0c3b549a9870e198c21b49a7831a001a4d2c8e70a451dee3ab877a9347248413049a18a7e141a4cfc6610d312676130899b91b2141a4ccc7430eae1ca2148c2910c360a624cbc18d049e0a424cac6c30df51b9636386e4917f22fc3a04993843e01724c8c7770e81263e0b08006931b0c0c41b498b849209d24c4c5ab0d09261e1f58412929318f44a449858c82187427b89690829260e22183fe9303169c11683dd0c0125fe32f843492fb0e1c29a44018926114c200497b811e259a4bcc24b12ef022413b497592ea0894114884892eb1f9411987ee92e71afc4b8c7650ce125be31d85b10d0925b6466876492d70f7427849698116001a4b3c3ed00f5259623b80e692c708cc2fd4961900a15bc404495f813611d4072495d85a60b543e4495b846617fa4acc2330b4617ea4abc4c90d0625562ce892892a7238c3754951826203f24a7c0d3129b1c043be86da9297129c20949498d0a1a1c2d088d2928f12c4343494586ae20524a1c3e9086d250612580068e171b1c385493f8e92148249ec3ed000d24ee46984f50a320dfc20289350c4524e629088e50ec524de1bf8935849609240034933825e01dc0624931886a10cc331838a8d931b24397841e925f059c0bd8006925b023c495c0a1000d1dfe12880068e0b1dfc3b48704925316bc1dc49278c0622c2492c4ab093a0ee2491c44f10c5248636386fe923f0fa4218491d8bd213b248dc0d512331bdc48bc7770db9245647a86fc9227022c1f684129223145c28983c30701243e2a58868921b08cc365c2d706d917b610785ed0bd606a40a985128d7b08cc1b6402780aa1b4435e86cb004d242e32c85209213055412e4907862e24160ad825c9207051c0d149018ce21d8c47fc6c911fb1d6430648fb887a23e637f86710d8e1dba47bc15904b923d6362872a91e7090412f48f18932128c1dc47758eee1dd2477c3e309d923b60ba8163000d23ae471876291d319640ab818b0a061484473c73f11cb1df43a448e38efa1c020c0c001000a0602470c7650d7e237e39283fc8e2b1d9c3b4871491bb097446dc50311b31bec46bc7570e85235611f825e91a7127c468c4af0771233e37e86c50e560ff2466c7770e49232e24d84a9077123263b288c78d7e1d0428048c5894a1a0a461c3350d091be61db84bc8d831b0437c48c18eea22fe3bb8764917b126c1dc48bb8eca22e63bb86f6916f0cdc1b548b582be05bc00348b38ad606540e748b183161482457c4a109660ee2456c377081d22ae45588950a8a225a455c54f0a7e2272454c15f000d) (q (ReplayFast.packedGroup 6 0x19844f44abd891e0c5c22d8083057a1abc3198843157a097c132860b047e056c0aa8727102221143e4858d0b2621242b886a3109a198434d869909c613442e88601046a017255ec45b091e020c31988ce9577161c0f24ab983b2054255bc60f0c22064c2e78530956b183c30885cd0ad214c2559c2a510212ac60738aaf81d201c40664aad8072073a3b0c0a908411b363b086cc92db25b41fc4aab8cba17342974aa98c1e2a9e2d48682954b233c12f447f810a0ff220bc63d0962105c20883e908fd2a8e168827295430c344264a9f80fe2a7a192c247064a09ea285c5430a1628ea54fc0d71232097a54ec24105ea097a529c63914a52a6e11f828a953318642074a97893e123220cc64504f2188420a44118822184c20c40878122021c0034a958c5e182c33f877b0a052a4e1c38a210a5e13e41dc4a698c8629a2548c23f13a92a3e0ac8a8d847e0982545c30111e5265615a82648ddf265437747278c6219fc39383fc9513056444d4a87815a196c1444a858456086c02e4a578a021dee3bd87428dc30cc413a445f88be295a363c6c70dc12a0e48c80d68d871b0c3a1850695030cd453fc09b04ed29f653c8a7b91b2098a53cc62d0a0d29de15d8670946718b45198670820701cc08149ab93561bba53ac6c30ddd29ce475867094e31d8c3384741832a0a4a35fc6bf0e82284a537c8bf142529b63268a6b91c219c2534c17105a209d2533c5630a2529960408a5692a7254c0d64a6381820a5a530c64f1049245e48b87248a17142c52fc9910dd9297605e843689bf137c0694a5b8aa2142a52cc0bd0529295e09e802101ad295632588a094a7020c1ff4a518c96115c527c5490ce129362ba860094970634149418983120d4c1434a4989260ff236fc73d0dbd291e2368a458d5e224a521c2fd148507de19681dd03ed290e12089088787060c0b981cd0a26145c1e1800f0701263e0b9898e948302f414b8a3f81c6039c005877e84fb19640c5828684e709cc30a827c947b1d042814a3b8a8628e60c581a8946b13445124a3391760972516c63901060992515c77d0e5d061612682ea82ff05fc001818493ab18cc18b825c92af0f1c2c183b8929301cc24280fc927708c436549358c36197417482eb03ba04c42ed869c86b701541ad87118daa1d4c38847b182e607320b2c17902ca001a009c0130c4a18b431386290c561e943de87b70f6224d425288d30f6a167435c8a2b0d0924d6009862b0f6218b43d286290f6e24d4497808f07da189420b850f13a924d600986290f6e189c3de862d0f4a189449a89d50b46255c3dd4935802618a43db862b0f6224ec31687a506fe24d431387bd0c4a129420687b504f60cd44a449d58026189c3de86250d0524ee009862b0f6218a43db86270f7a18b43d2862513aa146430b861d09ee24ec496841693ab004c31587b10c521edc31387bd0c5a1e9431285a313a928ae19a87aa93ab16743dd88d312af1adc3d587af866a1a1a2adc4f306ee159428b41f386fa0ee20c1c64102e60dfc28b4013830614ec0f987b500261ebc2ad87bb0a921ee42aa87b709e61a7c3df85610f421aac3d586a304661ef431d85a30bf6171c46586828d3f173432e852f071217762668696873302ec21a401383e61ed40c1853b0bba11ac23b80130f7a1ab435186b10f761efc3d583dd07320e743dc838d0a9614fc3d087b7046628144c086010b4a0ee4064805d006e01bc1d5837b00a5032626484ed0d360db41b584850c3619841688347026a0bc4064800503c90e762e6865d0bfe2894268869e873307cc3da85dd08d6004c3de86ad0f761a8c3df89d50b9228ac1c64013830607cc3da85dd08d614ec00989d5073a0e641c684f9145a28bc3dd854f0f6e18ec2ce85108027060c0f987b51196255c3df86a70d561eec3d580130f6e26e631d85a30d05004e1ee88cb0a76155c29f87a10f7226e411985ff0c02173c2d483b909da132c02e803700de014c00a8013075614ac0e549578306255c3db854f0a7e1eec3dc8a318b9a28ae32e869892af060c0f987b50c761a0c4ab85a30f7615143dc8a2b0d3517760c181f30f6a17743dd854f0a8a1edc3dc8a2b0d5a1a9c3de87bf0c7628c44efc5d30d3117762ee818303e61ed429d83dd13be28d43d586b10d561ef43df8a33146f17245174a358a7608cc51287a10a9613bc27887b909a21efc35187bd119616642e385f893bf14ec2ff86010afe28dc3dc838d0a7e1edc2d283b9098e13ba2eec18303e61ed429d89d50bba1ee42a2854b0a7e1eec3d087b707ba0e9c1b983b913be08cc30085a30f7a1a8c3df84c909dd277e3d584f10d62232c3de45dd93aa060c0f987b50a7617741ee83a7146e17e41e183b9146a1efc32e89de946f17343df8a358d461ef4519c8cb09e117760f987b5030614ec3dd854f0f6e13cc515852f0a6a082c2ee86ad0f7a18ec518c8cb12ae13aa4eac18303e61ed429d89d507ba1eec2a785450f6e1ee42798a2d0a5e28ae32e8a2a93ab060c29d8a310f7215142a5853f0f761e843db85970c0217e411985c913aa1eaa518c1830a7613e4516852f0cba1efc35386a30f761ef4517c5990bf128b62e385d30f7628ae35387be9447171c27c852e9443131c1f78430943302e402e49df89921a5a4d8c22100b925662cb84f50a2107ce35a87bb03e6) (ReplayFast.packedGroup 6 0x11dc3cc84e30d3a1a6c2e0865d113a241e2a589ba8f3313bc26084cd110a110c20e469f854a0aec3e245939596255c4a480c9157a123c3198ad30b260f743cc869f047e09043c3880f08ee13bc26684d1103228942218a6d06d6021419087a68f330f740aa87690f0615bc23b89af09de17fc3008481159d1a7e5658957157a03244a485930d3e0f74319831715a6096412e86f70eee1bb43b287990ade241c3cb889508ee13bc32584cd0ce2110c44049bb8c9e22c23ccc3dd0f3217fc57182db06d91e661ee820f135e1e0c3c38a390f311a7e2b487668b2718cc18b8ad3091e164c34f876913762074576c59515bf2a5446e49bb862e18cc327823f152228cc22b8867120f165446d476982b605543ea47678b9a2b541ce469f8ac613cc34f45938c660c5c56989bb15be1d9c3b787690e2e1de437f8aed08ae164c04289070af22bc411f8aee95e30c5c319890915ce165c34e84e309a228942fe4aef862e18cc3e287a714862424407823d06420bac1b580f11449241e18b848f0c66241c305867f0b1a2bba483c3170c6624244838ae70faa165c577cad50bf12bb63e6881515d708fc4844adf95d6205432786710886218c4ffc65f0bb926ee31985c913fe1bd437b877d0eee1c043b28adf15d62054434864f047e062c1c58671051610f422180a910c6197c4dd4aeb88ae2944338864f103d2b7e56f87cc93ff0c5c3198aeb010a099412f815513fd2bae18b863315ce055452189091522203c11e87a706420bac07b8ae989560ee2573c9250f412b4e29d8ae515a61734571890f921e15842a487d695c717245714ae58a761e0c2b0854b0f1e1e641ee839c95c70f7423b89af09de18042408ae1878e0ee256fca510fad243e48787cc95a72b4c56ac4e30d392b4e29d85ff159b289451ac4d10d3926be23b8a3509dd255e4a480c915960c5c3e4881102aa0aec327823f0d5a21245698a330aae15842a58845107a211c1ee865d0b9a255c34b83c70b2e259624083b892af14ec2a585f90b9a211a4a4cacb019225944a487c90cc218cc34d8699099a1204420874308860aec24785c90b9a0ee442384ab0a961eac0428a6c9293079c1fb867704b20b341b4836d0cc21a6c34c84e309c21344102895700d203a4073811100e20d1c37c8949014e0934178800303c9259633080c915962af43c1869b0576123c31984cd09021e4c22186ad0f361a642e685c90f320ee42a584ab14da02143c040c995962af431980c90cc225943c582cb0d3613444d3c36d132708c44c94965859e259449d836d043e2b3427184e112ad2596167866112ca19343258841108e11b426680bd032a10d4310829692cb25944d382cf091e26bc2708acd8cc21a6a4d3c2cf0cc200b43bf8295052602d44d349af8cc203a4073807d015202f442083fd0e461df4397841f09821a6a4b2c2cf087a115c221883d108200e405e80e6819303245658abd07ee2b3456a874309c6139c4b286770e860b5c4d78ab180ae00cc55849af85ae0ef436583e7043e00e41b489af01d12b763568884935f04444d7496592760b5c1de86cb07ce087c01c896515b302ec02e4acd81922af45668ad58d5a1e6a566c0c915961d0c16b86cb0462087c566895708ee138423683f70cee01741b489af095612740868ad50d36191c56c80a902692b663198ad9054a2b6e356882095b31ab44358885113a29442108ad794561d8a56ac69d15a3174c1dc49af8d3a1be44d785da959b10f44abc4ef09a201723a1c6ad109103265658abd0e8608cc36580c882c300cc03740c9959a08cc18b83f70cee1e1c32782a5047e2b443c3823f054a193c11981e704b2032402c836b0d3a13bc2e685c9087a255c30083c7077216f434d849d090a186c32f834708fa0bc401b81e5120605840e54ad1899a12043c9844312ae18042ff8acf878e28162e483b892af14ec2b88a3302b61e5a064c23301921204268836d00ba174450285fd0376255c10640c98d3a17442e4805d09de08cc34d865f08fa15d430083c7077212740644acd8466123c31983dd07ae138c36587870f1e0a9434e869b0b9a172432f879907721e4c2a4849d0f02021422b8a6c8e872b2c18b848f0c662044152823f0e861eac042825f0dfa1cf43958acd07ba20f422b83fc959b0ff421e844315a2210237cc3b50df11d0e152864f159618cc255849d07722b3437b86fb0eee1d5c3b28743159e19c4569c43d08ae110c41e884107ba2b4626684ee959f18cc567884502b616542844acf8a7617242cb84f50bf20f7441e869f0a92211a566c4ab093a0ee42e4823f0c662a444838153108a15c42cb84f50bf2144c271860f0d2d2b2e35788549593093419082ea8a371ddc39283f88a2b146c30885149587007c0d544bf8ade144225cc4bf076612e23d8c0310f612af622d8083057a2af45618633062e1abc356888f1592097c132823f02aa206c56287d29593123c4674ac78c122a92561c2bd0106116c2478633119e164a560c4f31555164e18b848f0c66097c132823d0c12182c11f815302b6055439383fd0b1a164c39187250efa1ddc39787650ce21a8c29d8ac110421f64452866105961a6c14a84c1099a02a420f888495832b042718ac3104a1f74562c2cb0d792b0e34d86170c1e1984289881c95831804119823704461f743e2805d157f))) (q (q (ReplayFast.packedGroup 6 0x86c1158924946b0af415d8782924b1ab402e86a3157e2292388c0270cf2249435687111091284601c80e893d3284429849578c3a162a47ec24d06561d9a412c24d0ecf077417447118d4621343308a1e8cf31ab441d8679116e20ea37fc5d10d3119e611686af111d10e60ac8896804f032401387e685db155433840278e22009c31986ad0d4623f44ab8439102a208441287a7045a0c6404286bf101e090417686788def0524311467988ae123c563825f0dee1ddc3b28a510ce2207c29d8766887310e4427897308ae08fc152848f0c661bfc33c80128dff08fc15286330ede1c5c37f825f010a1eb24b9c31906021ea221cc4390d7d2306460867e92af25cc4ab866f10d525ce337882092af115c4b983370c9e0a9411f88b7045a08941158835114a1f645778301124a13444ab872f0d361a740a988970c2e183c32e857f0af6144a4b9c8b7087308b410d822b0872229247ec6a30d5a1c44013848f0c66204441e884d054a08fc22b897311fa1eaa4b9c849124a17244b9822f043a28d402e49738b922b544ed493585b60dba3b8c7650ea71ddc51e4439863e10e457747118e2203243f3471187ee19dc41d86af0d5a25cc44746e98b9a17ea368c0550da21dc43744439926a27a2219c4330c3210e21acc3590e22015236ac7530da929863248a6095e7114c22d879495db05643f64ae7847e09f2566c48505d52806326864f10311c9615282bd0f0d1afe18f836a873b15a42e685fe804f20ec064848f07ee18cc33b86af0d5a1a8c01387e11042209440d822d13020f744ed881d13c2249440c87a70c9a110c04283fd0e4a1ddc3b286bf0ad20e7235fc81f0a7e19c4176c29d06d9009e35186ad0d5e20ec064848f0c66193c152823f004e1fcc3f587ef13c21fa422182ed11fa1e8a176c3dd093a24942e48acd159e17f429d85750ade163433887c10fda1d940ac86be804f20ec17680270cee0fdc4b9c66f09712286116836a874b120434d4027804e0a9432786a3091e0fdc1ee83a51136228424e8a010f7e10f44b948a187ba08b4567853b1141280624084ee91430f74116823f0c6619dc56785750ad21f744508159031619bc3df84bd063216b412e85fd0dea170449fc77d127d19be11688b6874b0a9432783a5087a110c3378a0095b7041425e4a01845a0f744ed8925047e18cc4f084ef0f66120418c8085159e0ee412f85750ad216b437a87d1110617f43be818b0b8224fa1d2c22d07ba276c013823f054a123c31983a5124a1edc47ec3190cf3021455243a5845a0f744ed848f12e60f741d280830cf2120424e84ef08ee1e0233cc3dd047e0a943278633159e14ec2ba867115ce1d8c397877d0cf223f24edc5c90b3617f24b9c319010a08fc152863315490bb601386a30d5a1abc24788a5111e225c4b983a50d5a1abc44780c9010a020c3dd879b0956127419b83b905da20d4180872f0fb225d43acc2d706dd1cbe11f82a50c9e1c062ab815914650bb619b81dd116e0bb410d822b13b50e9611f82a50c9e18cc1fe87230e561df439e87590dfa097c33c860c804f1a8c35686af091e0fdc3198677130222944478973004e138c1de83a50b1a167c34d869d0772186c32e8485093a176c3dd82090632021417887270ce620d2013c6770d5a0fdc35786a3130222944478973047e0a94327838f091e18cc500888515b611dc3cd8083015a0ff439187250e561df43bb873d0e021cbc36e86fd150e0a2c20f80d301aa09840fe812b034e01840134adb8cee0fdc35786a313021ab45008885114a223c4b9848f0c662b6c3cd84ef0982134457680850f760cdc577803500862bc6115806e95df017410d836a95db18cc3278ae387fa27f43914adb8c9e020c05683fd15b328e43914a018d5a1abc44786a313c222924b9c44313c222121d2c23f054a193c24784e313c2221434d84430c2e183c32e889d12e614ec2b983a514da19c43ec807d01061d8c0c5879b0efa280438080a9051525ce289816d07f21f64392854b12e52606116856f130222dc25c4abd84c2291e37781a8944302dc21a48df81060ff225ac7770e4a123c1fc40c9957a032451084b51075233e15d87ca8bab0a5414980b9138d12d625a848f0d461e7c43785d5121a1f722eac4570d460c5c3198155057615842ea89570ce208fc1208765104a20e43bb82cd11be0da404283210f7d175635186330c9a193c5638889104a01f452382cd017a038a25ac317091e0fdc3198677096a1abc35188930f3e11dc1ee84ef098212044678acf046628942ea87dd099e0a741668155111220942218a9114831bd44fec77d0e5e1072467c3170c6614ec2ba856f0fba226c3b482bb15d917561198a250fba133c099815505762224071844300fa233c13244b58c8e1924326864f0f321e7c44488250ad211bc25a8387017a17541668a41087200d40cc89fc95a70aec4844acf8bfe1804565c3c7152715fc1dc4a55802e029a51cc77d0e5e1082510c0c9135f1ab435188a4896b11bc33183870b2612d44a4c483090210c23ccc64914a9175623b8663070e28842c983af15260ee427183df0baa2b6421c459387820ef41d340c9957a2b2c06489490d3e164c56d87990d5a1f623ccc23f0c9e0c5c31981550d5a1e6c4ab879910d5255e2b0845714651e6611f89090dea1df43a4872f0c9e) (ReplayFast.packedGroup 6 0x2f9e1e0838497cb05540d74bd797ae14425f1c3e9081d2f8627c862297bf026420a800f01c92f7624f841297b70de43624bd98c0217e410285de967b056459e49bd937a1a625ebc01b0701069e2a081a691ef08fc47b47338d0a16644698686834f1cc439989910e3a1d342838393034e148a5eac4a107712f4e39a86fc8abf08542af4bd195ca0a2a384c8f50e112f3e2cc83b8979b020c57b49998a0226641fc4bcb8e8e1bc42af4969813225a25e4c76f0d8e117a597c41f165e034a5e3c33514d12f1609e80d29787168c3424b9f973e1a5a584c6070c06062c584493784f224dc20c4aa382e22a8a5e0c8e50a452efe17882e9064203f21e6c3d50799079610381e48cf319e45cbc25501ea0baa4d8ca87172e1c4a0f2c14703c908d611a89b0977b093414a472b8c6a05643954bbb831609f42928bb98e9a1c1a5dbc40f176b104c5d9c01907052ec625183d709e12ebe0a4819a975b01fc17f862d04bd2eae1668293052a066450c4ba982ae08542c8850a851b02b4227828d0e121cd420f4ba78c820ddc5d18516974b133448f4ba38c22187420a4ba18bae1a625cfc5c10a3d2e76116833106dd2e6e2ca8b0e97330cc41b44b0996120a2a5cbc7350e112e565ac87a6972703041f889a8972311141ff4b8f867a023413d4b8d888a0ff25c5c5a51713165c1dc43f387e6092c3114b8785ba09ca0c4c24303112dbe12180ab16dd2e1632788129707172434b4b818ad21b8633284fb032e14c20bbc64302ee1b82180c2fb06021fe2379c24304f9086602a86f304312dfe010839296fb118c4304b7b89e615942894b7987de188a5bbc63f0f5d2dd6162836896e715bc1c0401d809200725b8c64311312dbe1aa828896d7055c2ae8502925324a45b54b6d877216a44244b6b9436225a5b4c8090b4620125a9c5ab16a52d9e326841e96cb0f7427647ed8fde168c3f64b638f76168c3db4b6184822c6a5afc64f0fe92d7612282c504e92d6e0468b59813a001a5abc5ab0fcd2d5612282c504ed2d4e2d8889696a316c431d868a8da3020c54e41418da205025a7c17504e52d3619c8368969713dc00344bf86e612fa5a4c3730aca14425a3c3410d0d1cae283872b0e892d160c380a905352d0e09d87ba95db05545764b41922a115259fc74d0df52cf62a185029677264438d46c38d861ca259cc59d07712cde05480d4966b15fc2ed4b3380e2031a598c13f02761ed2597ca2b0db52cb646683fa965701c4003445588aa02045244b299102055c3f44b27840a176a592c6590316150c29144df815a115437a86fd14561b7c47a871309be0ff2591c339164316ac344455f8042157c0d74b1f94361fba58ec5b50b420ee258dc6390106097a0b1c24902c609d258cc007162f092c0468276962b10d41f783b8962718742184b118b6a0ee2587c1570a052c360ab850a961703544a68a0296131c2439a8420960f2c1c3d182f70f512c1e17c830f0fc52c1602b823a960719541434b018cba174c2974aff9116155c3e94afd825e01dc0664afb87c6180257cc0e10372038a3b3c2550ece0ee257bc23f0e7a097c572c8b90e051e7e3cf846310dd248e57289230f1d2b9622584630f252b26536879508c62192536c46108ba1e3a513c4f50c4527ee12682f0915b00d41f0806e8eef1904456475f81ee2b223aec24d05d100ae015806e8eb7190428c475784a60bba39ec23f051114de11f82868a6714cc30b853688df166c1dc400988de002239dc32b13f51c5e3158a6c8e27196c57246cf8e261b3a02ac73b00a91bc638b86f08daf1ddc36b412d8e7a04b239ac73d0e691c7e39e871e8e9b1d5c3a6471d8eae1c72306c75d0c191b9e3af860c8daf1d6c306412d8dce04b202ac6d700a91b4e36980548bab0b3c2ea40098012289a57ac6350a0d277e32e89de941f18e450749fb849a27ea470c63911c12b1e3018ac694cb11445324a6d888629b246dc62f11b5282e1958a0a91d3150c4744ae5888a2b9252dc63514b510063158400952f0fac54b41f78b4207da509c53f142529463158a5093ef09344fb49838c56260a501c243140526fe2b889be934318a44d04ab78ad62ada2adc6410ab5240e10389029577082455d4aef8cc60e1c2974ae5815a107a36ac6d500a92b5630b860f0a312afe056882e947b062c0d549d78aae157444b49bd8b821482387c7170e1d1df647f86f48e1b1df438649818dfa1cae39e872b14a52496264869a8e031584338421d845e087402e4679800e26f40ec82e880f702cc1f9807a8b67076c0a840c98b66167c1dc40278192009c3f344b9849a1f94166827f0cce02f44eb43c98066058407483c90022014a013c02707ee19dc33c84b90e0220ea45bc44308b61e4a380c9250e011e06166831f06d11c0633b83f715161afc4b986ad0972123c319836d053a0b2c3808661074a12f41de88b70f0220d43cd824101062a923c0c67707ee12f41de84b9091e2b3c29d8780916f10f4221845b09de13343c9478192e618cc3c08083158e29aa3c0c9730c661e043c48ae5010a22da380c9730d4619dc1fb848f0c661e7c4d788390fba28f422d808304822604563870111352a2e166836c947b25cc31987dd10721efc43782bb010a115c2b088b795162b1c47c47498ba217f2388c77d0e92147a33cc0270cf21c4445b8925845a)) (q (ReplayFast.packedGroup 6 0x23345294bc7848a2f1a54ec085153933d61588a8699e70c5446a4a91854a2a425d6c0ad175932f60ac8cbc99e3059c0bd893c99df051c0cd4ced827a2a7a675c245059209e252cc15504b51b4e3338a588d9b12b41978688804b009436686d29607090c5814ce984b6123c17986888ee3115c3b84ce793223192672c159054206aa573c2a115cd338e04d87b0996f32dc37d4aeb85422baa503c159140e2cf2670c8050aae1f0a66fc2030341337644a8159100d336e1ff885099b3009c41f4cd78f9e009c3e14cd58f9e155c43a4cd39232034a329c65310010ace15987f9054e1fd2668c9911679333e034803a999b1ac442244ed89da2152665c30d102105760c7815c99931ac43e444398fb210e44044cc78d6a228a662c63d128d094e35b88a283b3094c0ec832b05d1330e11f8a868a8f330c66288950a8e225a662c5430aa62272661c7d50fb214f43eb4c15982a1bb2660c685078e1a1a581c357160532fe48c825a997b18b46068260997712b43434cb98bfe0efc2fd4cb791ae284a3abc1e10ead32d62cb85c90bf932ce22b8c949347268c3b74cb18b321a223aac5c90d39015602a8754995f0b0c3e24a578b2a295a64bc8cd192d2dce28c851307822dca656c5970a2532ae1e38ca2995303dc1754ca78b060ba2652c6850d16328e2508bce9443166434246d987e22882058c6d50db202c2650c65d0a6614bc27d899f1836066a64fc629117f22fc5874ab9859a0a524a6c4cd08da13aa144c94d0511057612984fb02ba2ae2237c5ad08dd04560988114993b124c042843f15492e8e07b848c8a2319045d18510993727cc1bb84751745326631e849f0d052f362c685ab0a06056c3f9428d85620a325d6c2a317992cae3088b2a967b18dc59e48f7854223da547c637151d1b4615e8bac8b7f0ad436845b78b6e0ed42df4a578c62295a64bc63907f9325631a83fe8e7b0a8c39e428d8cb60a325e6c63917992eee32c8bba9927195c51c44178596105a606c60718192cae30e8b2a932b0b2c1b449378616265233cc32b0cf11ec6320893687871ec41e14c2b854a30aa63ec63b0d0d246e151891a91ef18dc47b4b9b8c5e2e6a547c2a1151d2eb61208bac8da318e43684c658a82319262dc57318b531662b98c5894cf13cc5334b8f84962e3a5a4c4f3169112fe2d284be96cf110c5b34b1f963a2c7a531c66714c531be3338c6e98170b0c63e4c058ad230125a9c5a318151fb65a987ec960313e45804049823e046402480f5000d324624084da991f1bbc12e47298c6a1104291872907fd323630786171221322e04b8c8982de09e2643c1dd05dd32161bb8414978b16843424449815a11245e2477b8ef619fa641c0cd01cd32062a0850298ff0d0c2d0868884cb0bc40978bbe84b7096c303826498ef185c307851292fb0af43fd44178cca105a1cfc43b073e10d220bc1950ada105c4be47b18ae61ec220bc61f0c2e1d0204fc09f082d163e2c7859118ee202a63ec2bd0f8531ee2ce8684986f30dc01e81cc9657103c2098019165531e619d84b30d1131de19c87de928318dc0ad8591128131d615e82b10fe931ce001800b17de00640e88517040613cc0d14c7189f6063c2984c6f87e2030421d411d865603d408e4c6d8a82148a140c2810a4531ae00c8380989b180462685fe8dcf108439a86e698d30fd43114a7b8b22056c53d894098cf09440634a5794ae19fa632c6350a01318e1f688b50c4209e2630c41508260f041c14c5f839200340e74c5d8b0a188a525c24f1495316e018837b0755311603b8c4498b300c462bc17303a1315655d86a098a7091c19482ea98a3123c3434c4f870e0eb24a0c53d0a0502fe12880be829305244a040bf817e0172626c57f0bbd312e29e8520817f02fc14a4c4980720742623c03703a1311609780c69887025423a8410988313e42e38538987f00fc0734c3d81c6002c073429f85661f2414f87c485670acc15088109877003c1c24c39892e2e32395c4590ab21caa61bc1c900d2073261ac08500fe1e42619c3190616212a531c25114c527ae12389ea98632f0c4dc82f3091e2a92617c6b50d4e224a5a3c63f168d262e3218167131525de12582d312ed30b60aa87c4985708fc3278a32954b18e45524c29810a1c5a4b5c47112d5303630487718ee219c214cc64f054a08fc18a8c0c84630b5c118821f00ba02e414c4c27817a199c23489429837197460d4c258b1a308e2478688935706a44d58670975719945d54c218ce2307e3b28c1d9322268260dc5d90d312e961c38ba498330b3c05c80e69337104c03e899b04c9305e3b28c159322141a462c63d1189304e016800698230a5c310897e981f132450d4c0d82b628ca605c563181313cc603c63b0a211a2e25985a90d1530162e384f915dd300e11982d1039130062e384f90a611cce31e873297ff18ec5e14ac18ac62b024f9c64113e52ff6338818b12712fee50988bf917e19c25fcc7110ec52fd65fa867097ef24e45284bf58eca26445cd491b888a02b411f808312362c6a59dc50116760e425f9c4f309ee068a5cfc61908291ca63a68728950713045cf4995856a01fc09d8a8313292fc62a9815903512fbe005801703992fb61f4877694bb187430b8a5c97d7026c20c494f849e19940cb829a8e7b253c39e4be9886e10c409980710189) (ReplayFast.packedGroup 6 0x1ad433489cf0cd6225c21c8bcd84c21bf437d88f511ae237c6128502974b027c5e68ba511212f3606b8bcd17ab116c041864b113e2fb435a889c979b2de404f8869174b0cec31d86850d0e33042ce8bd496f3035c22d8083013e19243048603114e0cec3ee889b02b2155c1308c2f0dfa1bec45288f511ae2f3461188de8fbb035c32483f70c762de4437868712de123c3ee4b798f321924326888914c2191c5bc8c2f114921ce2b0855710cd035e691864b01ae21cc43b8a310d6a21e24e7c64d146222121cec6af139d035e06b8d230c960e744e7c88d14622316356888e873b1abc06bcd230c960e7406b8891113e21a65188cc681af192c04f86090c0618f44e780d7111a1ed44458aff00fe05645188261111e1bec46b8b6b0a06163468c40d7813e18f44e7864b04b218243018461118a1ad422f886919ba1ee4010807f027a035a22fc9a9146201fc12c86090c0621ac21c845e935328c43dd48c58c7a193c326864b04b2191c462881f112a3374441899f0aae0fa4233869b133a134c25786b5140a2272462c461013e18f44e782590c12180c2b283e908ce19ac4d480a90d6a10e43dd807f027a334c13045658c9a28c435a8884873b348c326864b013e191c3208ba5118a193c326864b0c8e323c23085650739323e618888d10fe206c4cf869b0ba61f5e26983b8873b1904327864d0c961ad41ce83e90fae21a444e87b90042168c67682f30d091f5e32384f30fae188c43588210f760934010883505fe33b2618c641095e303e2d78682975f174c4cf45658c9e19343258baf0d6a159440f889d133e168c4dc85c9193223422b2c37709e615945a989f3110a25541f4849f1a112ebe446887f07d2342424f8d28974b1904326864b0c8e273c462c891113e221c1f487d7198d13de27b86228faf1bfc27985cd0ac6188c298899f175d19ae1c385cd0ad23282051c23707c22b3a04fc0a3013e348c32687d1099a192c3eb87c90c8e1a5c2e686b70fb1028e335809f1a46028c3268841099a191c34d40a38c12028c462830d1301231604f80a30d6e348c4628ba497db182431d8c30974b192c32683f713c20e7468348c59a46027c35b89e1118925ae51888a2918b19343258647110e220c44285690b9a0f745178697181e344a051c6b10d6e1934325809f1a46033c12c8647014625ac462889f110e228c5b6c5cd13fd2316325864716da19344318d07110a158401084a50c7a231434385ab05e6323c3f4496b8c9a192c323896b10f6227c4438471174925ae325864716da19344388885094a25aa051c0a3073a13345b6889f1146173434e4b6d899a1a5c50a88770b9a21e250ac4cd08ca28521cec38911062b0444240a3873a11ac5b680a317da228a5b6cb6d10ed2fb623584a517d90e76438888508e2028e320837707ba15bc1d883a7073a0e341f484cd1a2210544bf800b00e2028a1cec55b073a00346674d138b9a15a42fc409f9a46027c421864b111a1cae51889cc813f027c69186b9107e1f243958cf98d5e212a395c0830c9a2104325884708c218243018cf9108a05642ab872b04c220f435a86fd0df6212447a88d70b9a15a446f850315de123c2c686110d0533e6230860919f20bcc4c04cf98c7613fc35a89e30d092db64388879070e2b0204fc09f16da212c357884296db027c564c6b90d622242555c5691555251e3b6871f072524de1268622813f027c3e5428f97460ee204fc09f0c9633e204fc28f0c7a033c3018ac9013e2db4445884310ca2bfc0ac8021126e1ed44a38d1305e6323c3f54b6d8d7220ea54fc8490b322db204fc0cf1592193c326863d0c8e13cc696884310ca206c43f802107d2188c126824f04a220c400382f506fe2a7c04f87b49a5b13cc327864d0c7a191c35c884110220fa4311824f04a2001c1bf8b531a571ad44244d278ac21574435428f851e1f2435c87d2851f192c1478cf9908e12c635c888c851f193c6918d2708ce0fa431e86090c8e180c1c389a9123e134c6948d2b051e1ae44458159133a12c43da807f04c21bec46b8cf8851f18f43238845102205644ce84af0772174c27c8539051e188a695ca3113ad34a61c383e91a1215942578b010771349e3268d2590821ae443f437186e20ee2691c64910bd2de6602863b16a613cc25f837b07721dfc5bc4d218d361a6426b89b29a0b182443d845910d933b6304860319d91f7632487dd10fa1fcc0aa8d049a3f180c0ac86091411347644984ad0f7d323e0aa8211191d346e2e68530953f18243018a9e9a3322443f58d1786721a1268ac0a91285344e1a189468f831da457687c09a23129c627c3e91a1100c60188375189d332e66588229383270442583170fc930ce61987bd061a1eaa550caa1114d343e56683b89a1b20941dc445988b226064c08b1a986f003c1c143c38ace0f0a5d9c40f0032104a4c7c40f082626d45d943c389e6263c1e18c369a0b182430180831a0a180c22c88de9a1701ac03681ce92330de41d3445f9232117a4cec6090c06104c03e899c9a13119c3bb4d0790c621c439588809a0b24541304d03912e340c4354b6b8c0616445b54a9f82762a7a681c72b10f1323e3048603191e06ba680c41319ff00643bf47ed8fda1fc42d388a299fb0ddc2084cfb910216c43f440d781ae246648c826099f3180c2834cf78eca)))) (q (q (q (ReplayFast.packedGroup 6 0x31822b6c0bd1779156626986968a0f13cc2b18b5315de17e42fd89b500da0f9200ec091003912c623489d888b30cb4342441780da17ea180cac10b462d4c1c483971a25060e048800682d718243018a0881af00d402e409f8c0611441fc40318c061564283402b857a191c0c180d70056285c1e1402b819e027c0c1802b01ae278432380311401035e326802b0306027c32480cf0c8e29843cc8889032a05ac43e846507d2035c45386ad114a15ac60083011762131c1dc4301882e15ac16581951262030c4c988b318be00f403584ee81af19240b5887d14c2035c3cc416b8c92027c0158a610f321934444841711a221bc304845880630654165869b05220a4c2688c668057182401580310c9605ac018864b0c9e207c0c187990786133404f864708ca0fa448f84350716030c180857507ba08d42748499159d0c0601881830f320f0c3258a15113e211c359889c82d705ac43b40318056182401883010c9e05ac40b4301806229840c1864f1402204450a82278d62208a018c02b0306027c3048647032a089c691864d00620c0441f88411636133437e84b111ea283c41e4301813e065418042538d62094a180c647013e060c18084cd09621ac4682449188b62df2180c64d019e182443888b7130100c63268d23044e060c04f80310c261244420884b099a119418044919a46089c24886b10b9a094a248c647013e348c0ca82270062184424885dd03051246326809f0c8e221c24885cd0d662212248c9e90a7100c63268d23044e00ac0c1809f0062210442584cd08ca0fa4180c97f060217343a143018c9a21040ca8647092215ac3a14031813e191c18080310d62060c266846507d225fc05486090c0621b4231856d04be1bf436f80d302761ef425384ea8adb0fa4232807d00fe252c3de449188ca14c437084f911e22caa180c64d0d62221a113c02b03061824323822709220c0426686970b9a05ac41f86b710f112c6235856d070e2c4c29a43018c9a0c02248c64d03062854180c84114620a3e35b8884844f19240158609044e035e324864d1112060c04f8647094a18f423283e901ae2ecc4d484fb000e2e4c4c7422790fa05ae22d8980805700ac3cc83c313c2060a015c02b02d6193c665416b805629841798183013e033c323864f02d62044266830b06120bd434b87a70fc2203c2e984ad19761b3430985b5051d00ae0c1809f0c92033c0158aa113c205aa0fbc25903ee0c04186882683ef2314425416b8c9a210418687d68057060c04f8649019e19dc01589e10fad05763ee830b05ea1ea2015c2f309ba2134185830905ea1efc68e87f31072057439d82270086046c07b80f5000e05ac01581f707b20ee20c1c09f0306192c32784b1134e21dc40f888d0106116c16588d1158e1244249889f0f720cec1b449a78c9e204c323809f032a348c25882cb05221a6c09989a691a30bcc4ca48c585ea20da3eec82705fe1eaa3ebc64d0fba21020c1c1830dd3192c42c44258b3a14621e1c64b0c9a220a0c1c4b11a46027c0678647148a193c0c1881b032a00c41658a630786109451888c51121060e357864f148a12c4691809f0c8e060c41186b5104208cc2b585cd0dd232e42cc87d70d2d060e323809f1a4612c4522864f03062174212c2cb032a0a44149861500620fa45d7869b09a61094468898e8acf065462f877e8307159c27981831512208c4ef8c3115a30ee4269869a95130654165877f052529162588d23013e033c3238a01032a0b2c149829104a2031c099869a806306541f4846717260e1c2b684310a6a2c0426984fb000e00c41dc44b1896220ea4d4c56709e6060c4d444b18c96273452284b08a1323642844a658d72206a522ca311a451f76326864b0c8e28044418887032a1f724d4c77f0c4525ae126829a912b0dc41d347dd86160bd43d9882f049a1f74434489383e6145a434c32f05d51f76622829a878719041e1409f813e1f2a2b2c6d11051027e04f8d2313c2117e326885288731ab443c439d85fe1ef2130c26113c2193432586471402220c4cf892515a1098631d84a9181d035e25283e908ca188c6808be2813f182406b808308b60e7404f86af0f6a125c18c8aa4813f035c22d80830c96027c30486030fba21a421c888d1122222c57f81591462098444786fd0df623d446b88df16d6140c24787eb0b1a0ce434444398c96035c1ce88690aca1f7421c86b508bd159604182590c12180c66e88930f7110e643487dd073a035c04182590c12180c2b2866b0d6a10e44d4889396820982434c7dd01ae116c041864f0c9a192c3238869111a21fc40d88910c76267c34d85d309a60ee466085af05e61a0c2478ac690d31f741ce80d710d22f5422d86b512d6020c3018bed135221ac22a891714c921a606b8bd509fe1f741ce80d708b6020c304860319ee004c2498455154a1cb418a892104c2054c35a89cf0fda19ac5bd863b11451f761ce80d708b6020c32486090c06224c45387bf09261154552872d05e624843ee8a8904c10e7643488950c960e7244ac649148921a65e6809f01ae2de45d2889507ee21a435a8a311a052f365d280d708b6020c04f86090c0622444458aff067605645e6489588b6020c32582590c12180c44f889519ba0cec3348bcc90d32de44348ba516f2035c22d8083013e096430486030676) (ReplayFast.packedGroup 6 0x2c424fcc24d13f12e9623a8bda9747195c6364795820a1e522b6c2cd0ad924de33089368a6f00a429b44598c761162550c4dd154127b632189ec884b18ec212496b8cc225aa56ec66117791fb627f87ec840f081c677499f8652267a412c13b0102034a0b4c1690fcd01263de8327048e07644128add19522ba40244b9b893a2e8a5c2c23f16352df62208c948b6b12a42da8688867b0ca4137c6850d0e330412ac599117905d61088157182a28ea08ec4ad06861a2207bc4ad13a501363f0833d03b22df4026826f01ee127408c404d8f4e0c9c3f081d916fa05d41378007170a0474026825495bb1ef40468adc972707645c9404983b201225cac02103592e4e5ad832502ea001c5c7c0f502322e1624e84ab04a92df63d38b8f172a0c925bdc4ab023d2de64da838496d715d411a8b6b032207225b5c575046a311c02e4b5989521a0a5a7c38507512d06155882285670aac3c3429f853e0acc3e14b2b856e1fea58ac6170b152c4e15f87ca9623110420e4b018e9a147a394c5410e512bfe2a18b0e95e7110c1fe47418cca1d024f6c16713d92b765ac87bc958f208c16387da95830b043ce4abd8b4e18020d7c0210ac206ba555c1d916b51c862c481e48c0b18141fe46e38d5620ea367c6cf0e41194e4dc865316a5041e3438cc1155501063718041020d2aae56684b694a72144529878c954311845798790953f026c4bc827304ee188412489c117b6001a544c3771296156a373c15306490a062a086d70dce1d2c1404a7f8496022413c442589ea1092533c63d07d62f72531c64518c522a604d88a907da00c613c8171006129865da8be294bb14fc28f493182da31da072c2d501120fc405b80e5007224c200dc01b000d07ce24f81f2948b0d0c5904a15812e2d3a507c0bb08652826652868684ab095407a8c87077127a60c58b0293b305d413d401d805e00724e7c08511a911662d884589397268442249c7983e29424e0cc61003610520bcc15b04b500761bd817900391c7638e876a935318ac31488749153026c3228279191622a24d3c03906ee15cc1d6499f865a1f7a4cec3e1075d26060e981508917122c1fa494d8c5618b43ff494b82f6059c49e84148f2b0be43ca48f38a862e6a478c3770ade0e9a46ec82702ba23ca468c56f1935232e3208c848e770cb4126873a918b189c3148898913f025c13c48778c4e18b44054847938e0a42421c8cd1305069e31a81a68f73191453f47998d0a1a1c6608ca3111d1cee39d81478536051c174479582ba1fda3a2c30b0f451cee14d82e9040e067223fc49308fd1ba660980de861b0c3442e466b8d46202a329c3c108bd1826357880a86b707f41ad4603830e26aa17bc9cb0fee0bdc3ef45598d5e217222fcb530b460e0400d8a668727003401f4261922a096a0fbc30b04b500c6322827902de3182015c0290ca62032014c6e9170a00a469186470062065422f84cd108e02f4167846d182100a632780291025008e1c98065004500a66918029005615643a28a31017a1f5c3ec86b50fa500c63e580299a4619340188029146227840c1cadd110d00a669180310c9e00ac3238029140207dc3c34029805200c469182610576193401586090c0628c44f088850f262204166830102b22d34179825d0f721fa2018c64f0062060c40d86698d5e208a0c1c64d006219ac01586690052348c12c8647059a02f42b68ab9129e0a44128819906d20db43cc869b01be135c5428183068d19ae43f86af110d19a63ca86af0f39149e3f883370f7900c601481a51a46193c01586690ab21cec3a2852710361ad441085cd0cd6205442180311039210e31d88768a4f348c0148c1b0576069412c86090c8e180c1668a31133e0c0419c833b06da083c11d8069017a2ae414880df01ce187c30a8251030e149c03e8469157a029c0a98aed0fbb006428b47458c9a273c35a887e8e770bcc395c301102515663ca8a310d6a1e6a283c33912dd12e6179863b12de1a14343859d0fc222bc18a87a686030b341b4409f808a047a014c02b0052117c04f846d0f19027e41d872b1a4500c62b082bb1a3d00a6691864f0c9a191c42380290062210440880bd16da212404f86ad1095027e26686970ba6027a018c0310052348c22f8b6d04a500c601488471a46191c01881f7899a1a5c2e988cb1299027e266894d09522c52018c02900620aec326809f0fba22020b5c15911b9027e691864d06020a3a018cd2306160c2417a89e10c9a191c3d987e9105e12b463f86cd124a2c42014c8470576193c32681f7012221044088845017a155c0ac803102d600a4408403183ee024442281590aae0aec0b581f7012221140ac85571086193442088470576348c32382f3097220fc283883d00621d1447a809f0d6a123c42486890b9a156454f45078122210c423864d1082193c4088d23070e29745558d2a89730bcc32688410c9e204405e864707d218f44ec8435133a1eac0ae84d3095e0c5468684b883ef02444218cf908be02444218d2309fe18ec35a884913c6173428340918d722152014c1f71866270433c873b012200a407048778b46141a362c6410d89211e015878c8fbb155c68f47d7859e065414846c586fe1b123dfc19504611ee646c8b6a8f330db434d806909ae01723a1c2370c011b861bf81790eb51ace20a85dd801e)) (q (ReplayFast.packedGroup 6 0x17e2228bcf0082020c15a881b104228c440f805f0c1e21fc45e849b18261a0c40e858d0b5614fc3f082a982b6048e6068a3280bf2f3c4108a31103e010404182b5088a00a409186ab0c721a6449281170b820aa402f863b103a14fc33887630ede239449085210b7e0d6a0ddc295053606ec16f46d5875613941d646c790a61a2e35c834e898b1bf447a8a5287b70a5414d82df037606cc300434f93c2215217cc9e115910106160804084ab02042498716829702044c1413f85f21eb2020c35f00810126411810505d6311414a829b158e061c2ab89ab02ae0122058c2450cc20ba417580b1188a01e414d8721126d02c61238254808302c45e780410ff504262d484b30d0503de22280f70f4a020441286dd0dbe23343b68af30ce21adc247853f16d21a0a083c0ad088a1a6c26087130e6e1b1c41287a501ee185435b81088083010408386b70cc2193431f844508360fdc09f8b310d361a6426089cd146217440a580a9165e1ae404087b48297091414a829b058e052a1a6c6990d0e0e941fa413f8cc2193422283f70d36130409f841f06c228ac59787630102004a09fc63f0cc209144928699083602a414a829b058e082c1ed819d1462216a083c0410cc218fc1a08cbb027e2732020c041069a186c5328349020e1adc1a7410787ee0cf431f8329020d0d3e31f8341168e1a141a78cab10690d3e5a3863f06821a1465388ae869b1a6c34c86e514ca0d2419ec6b91061010635b80408413161c10485da80831f4c30c86ab0cf2137431f8445123a0d241a6834f015a0cf424d84c9091a1a1c0758329067e1ef43d487e3098a04ec04088250e721b7402086d4867b0d2430d863f067a20d419482e919821a142c1868a867b19e443f833d0f7a0ee42608754923b18fc3d38821010221fc45e849b09921a0c48e869c917b2084154869d07721664341848f09c61c5c29d8a3690ff12a455447d38cf218fc34d8699124a130437287bd0d6e0aa23dec445069202b438987a90e6e1b1c41242a99042172415446e58c7e091c629832905d21224660858707711aee19f896e87eb330435d414b833a00140a58623090e0fd233cc63f068232ea1edc14b000a31a2147c8cd172109563f886788163116c12a8349179e02c44008819051e198431f835d0d321724692834b924a0aa61dc816f8b522d6209fc63f06820f6a058cbcf04aa1fec35b863f13c202c409f8b3106820aa2058c34906961ef4315863f13c2197c0b789cd0d721a6c34c8a31171e17243e982a909a6223402f83b90682192c2a585a90f6a19c434180810ede123c36386e501622092345c955163a16e21edc68b0d0e1a641d28a048553278432f83db111d05be122863f13c2197c15489ef058e292c05480c30182001c0b7827900fa034c36f876d139a1ae45b5888d14a221923dec9e114c9154e2a9815703511aee54986848b5b1ef4255889084ab09542d6880113c21aec40145ad9052095445e85ad0d7621fa2d6c2470cbe2f3c31f83290b592f3e358885c917b1ac44f08247110e18fc1948cc10d0a1a1c1748583117916b6174869919821a1c2c38d0e84ab216c3588255110e2004417863f0652091c3438cc10d0a2b345e742558d62095441486b10b5a317e35c88028b5b1ae42d64b2d965a1d922d6c65f112218fc19483db8d361a6466084d3140909564f088871002221419e882e845f0954342412b87b608bc2d64125849a049416f8adc824704ac0918127165d311e0418b85088a308e0568cd293671bd45158712843b08742fe4917922e2e3208bc69b0d3213444d94045808a045a4ecc235184525462448950813f077c0f083b900ba12ac04f47f1813a27620a3c24705e60bac3f8841b188a091c17481470fc12ba6574811e96f7001c1dc809d16f5051e3308147188d0c9e19387ac988f2aec34c4c338c862442617cca9172e1a6417483f51576053c3114c258b0e07923f8c7f30fd627843f44049904601243f84c23806e01ba17dc2fb10513046608880897af2f5c2894c1f843a1f9a60dc02d0efd3056221845710c5304e24d89b88a2b0dcc28a4c118f4a04743ef41f7810a07da12ac2550d0d303e2ba85fe8213202408487a4964332c450d499f8fbe267c5904109865e1b3465485a9077212b465840b1816204221b8c371081d2e9e1bb83ad074e01ac01d800d00162e9a28ac5a50a292fb60568a3895ef01fc57b45ad8b5a18025dbc619176d2f7627a8cac823b16ac08e4bdb91ee2b945734bd5812e05ec13c4bcd8a9214fc43341258cca065414d40b1824a02c24f7c2c70e8101ce039800685530b1c4f7428985520a244124bb588d60e2a245c13b0f5901e603c848a9767035c1d44baf8c7618fc402415d82ba1e923d1c32f065a1e8a026c04d0f4d1dc62aa87709163192c5d7433d8c7e0cf2454c645115111fe32c88b0887f10fc23f45d58cc217523cac35d0f2915b6333856c97630ef41df8688933718dc4cd42818cae0a02018c64500612a7e3228a9e8ee318a43b8498f8c7a263a5d7c543193d2a263208a8891530b544544147849e051a5c7c6611a41281e31b8a0682e705cc639473d80521cf257bc02915ed28ce0148a3286570cac5c748b18a8622c223fc63908fd117e31d845e8f7f19943df4bad8cb62eb2394c6570e51237e31c88de95e718ac5794b118cae) (ReplayFast.packedGroup 6 0x2c61798a08813f010c00982f30c7e32ec35c86b70f31010e021885d00260c4c3d6404d815202b43d98b6d013d010e021804d10b9027633888eb19e9013617d80128087004c18680430ff501262648b9a80872b24026861500260bcc021804903b20cac04e88fd1952282c5bd409d80260bcc19581d906ba033c5ad88ed170d012602184dd009a190c30786150c56116c00982f30d56033c04e827f028e02c418884cd0fb6226419e82110c9a0122058c60f0d35027e26681088087013404f8aab00260bcc30a89eb05d232a407881d503ba004c179805d00862ba204fc04d0c1e004c17980cf013a0b1c56e89f9172e292c06384cd0c1e185462a82e8813b013435882f9020d01363fd8ac900260bcc07a8b93048e041400982f307ee0d74067809f0c8e197c330813b05ba013458b827704ea01f404e8341000e13040a282ef021606ca04fc01307ee033c092824705e60d7413b82dd0eba27e4654809f15761a8426680b0824b004c12382f307ee0274046800713c20ba4654814f18d103d6123801305e604940ef80f509561274117827b172e22d2117c2f3013a023408580070eae0ee20efc01305e62e4a07ac013020a1984026824705e6077c13d88b501ea04620efc0130cbe04ec323824705e60fdc067807d013a02341a08007098206ce32e865f05d21a740f081df05be176a026c2f3009a0c44411413b910e0c443f441258026285c12382f307ee2e4c1798c2e80f32c7458f85990fdd01163b288cd1965004e355885f05821ae442a80130d1608bc1b1802901061b1c022825304b2116c30786150d361a6426086b7024a13041ae80cf00f202a46228b2f10d22d0a022c045022f28c442c404580260d8c02286c7005208bc22d86250a7e19c41478762808b1ac435c8013008a222c31d8890808b2f3c009822f0c76045c1f180570bc21b1c1b186b904b21a2c307861506ba033c492869903661b542e4813b07b60ee43db8c45166612a4022422f80820d8c1178bad102508be009868b06c61ac4500845b0c4a010440c8887170a18ec37a88b9045e238c3b286b70a6e19c444281870a7e15544418ab510c50d8e00986b106c3217431f87fa820f0cf4307885d0c7e1fd4020869b020e13043fb824313610d2e5d78b7110150d06056845b083e210c398433d900218fc443428f8c1e1a6c34c84c10b82183c30a8a2b11ca107c5a28520845f22045d6881c8213184c307810882df245c22440f7810218c461c409184860d82009c2c101221adc42d8a31002603dc5e789e102de18ac22d813b00820f0c08b83e3045e0ee424d86e4822f198408b4109821210ea144c43b073e0e2a07bc6b700260204020845b13c228041a080f710421c844428809015a0a2441282430dba20d4466832918a22bca07bc01314020d0407b833d10320a3c518881e851f05bc315845b0026020409d804106960ee4609828f10390d2e3158599045e1a0c1ee848f102a152438b433d9402116c009834b04860cf4417422f8b92166451b85fd0a76083c338871506c503de0098a01068218ac22d808101ee2064117849b18261a1c40e832d06521f843fa815b138a28b2117c16f117903de518816f069608fc07b8329045d03de3158801100e02b407b434b88b6004c0208289015a214a1a0c6b108b6221c411833d815a209433c86da856b23944dd4109976a10d2009c2c10f5a1adc00981090cc22f3c19e84a10d72223c15a8698867b004c22d8341179e0fdc06789d3067a13142df40138d6e0d2c1a08083179e116c009876f11c224842478a2d0b7e1a1c34187a90f46056c5b1434b8d6e2f3c084885b095a1a0c2cc866106951b9626488ee82131adc1a08083179e010439c873708b62734084848f09421b9419783ab15490426020835d02121ae46928bad1035042632f86830212166456847398f4e2e1445d80128e6f0fdc06784ad0d06278439081090b320ee426482de8e4320845d68884875708fc120880e86831fec1d583410d721ed21a0c3ab179e0d045a384a10d6e1b9666086850d720ee42cc888e8dab25544948599112d19e632d8bec87572f3c33c87ac806f00dc1d5436184fa2ee4592432b811a0caa1afc5a50ade17e21adc9db07710b7e5b2847d09d501363f087a7048e01340ec87f116310a3e29f8671051e1d92020c6ab0082217a15ac5c902120ee20dcc9b50b5e3022020c3610081017e11f881280830d7c3638445179e010404182b5005209641ae80cf188e1ae435b805f0cc21a6c34c84c1165e02a40d989cd00f2049641a8a410b7d01e62688661124a106c1fb824d024a2b744b581bb071a227416f81b9030e06442ed83b50b0a161c2bf89fb0d9a01e407e8937000218ec1c288970daa1ca443541b3856a020c01484450cc21a6c2608b2f0152106c31c825906ba033c518835b036613242408831111a26e42df888b117214fc4b841b3819e0d7412c841b056a020c01484450cc21a6c2608b2f01520d6c51886990b921b940d98831111a0ee42df85a90dea0f6c51583d516222192372c445005208f45208b1a8367198412c8295053606ec08b82df0366286c57d435b8cc21a6434d824d12d60d6c244872105d50d6e56e82df12d606cc330824d03761a642e4869b06b60f6c37284d9077204c45d8872193f60cb461246e595f6045a1adc5c91435))) (q (q (ReplayFast.packedGroup 6 0x16d616582330b691bfe37f805c925b0c5c2ca831292530b5c556492589e6188a418c0b90af9102e2058278823b04740478830923b2f2c52d4917859209145ea490f8b9a1a5a482c56b0a650dc631e88d306e1240e27c85c70b1523f62b582330b32171c2fd47a384820bfc12e45678152324a14bc76f12421d946748c96832b065433285670f460a5c00f8b3691df2b5c4474179862a05e2476c58d05bd239e31d859d0d05236e31d8c7a868308541a048d981720a42464c2ff04c507e60568a02804b062c150823f00520a2c5738127147633940fc80630049230e04b8977000d16de0f385b6917b18f41698a80916b0fa433186229167080c0cd48af8896293a455c2af02ae1dc244ec77f017a0b3461e489185422352447c62b08b619c2446c31514b1222e0c78532829f0bf412081550ac2053a441c467086121fe1948686806f15d41f0803690b301fc18c88d48ef30cd4168836e8d83125c318808506321c9c13186fd0d8223d43bc86058c0a19fa393c60b0e4d147628e8b2685f7147417d42098a3a0822096c12d10b116d62da8858823b047442c439f8a3a0e7a117c22f10b121a628e8b348513147414441b983722162432ca2310b1210e638885890632a2442c46538ca6216239dc51d0e75117e22f8858904b2f8442c47bf8f7e21621e1c51d0785159e2b388588faf1f5c42c481f93be216240dcd1310b1201e28e8cde8a8f14742a34803988221623f8c51d17b11fbe57788588fd7253c42c47e9980a21623f2cc0110b11f8e5a988588fc32eac42c47df969221623e9cb8110b11ef655b88588f6f14744874199833221620c9c19310b114ae29588588a5314a442c418f831e21620cbc19710b10e1e1c388588b9f173c42c45d98bb221622e9c5d310b1171e2e3885889f713ec42c4195832a2162296c52d10b1197632e88588cc7198c42c456b8ad621622bcc51d0af1199633288588ad315a442c47b58a3a240a0d0c51d0341067628e819c8bb714742ed41a38a3a068a29cc53910b114ce29988588a6314c442c452f8a5e21623d2c51d115517362e6885889f313e442c44f389e621621c6c51d0719177e28e85de833f14740cf45778a3a15da1c5c51d07151e8e45988588ac7158c42c457b8a3a15ea3ccc247063a0baa189c23f054a0c4c0ad8cb68f2b0c4c46c89408ef718fc46147678b2e17e23aec15514651d5e11985710c011d160aa854b18551d061b58369044a0b6a39ec02114791ce622b87008e6f0b5c390c32306d11c562ca863311b62a54484470f86722f12379c475134d1b9619c8b508dbb0c8c63e4079893e01e236dc02d18ad1b362b789f28d8f092c4bd41378c52155c14740d3926610ca055c0ab026e034a361c6170d351a8602b806919051a2e32f869884df18a413745c5949624b21e2c2c9048a02d414a4385802a0f141c245bf815a00a456c45b58ad6159c3a043f187e202dc21b455b8c5e156c479457d987a30fa2adc5950ef5154e57288d48a6b2e8c4738c808a47000c0b38b72898b092c04780308987317434c448b8c1e2a621cec48b12e60e72245c80b060e1e92228cc75015a2bda224c62d0c52201221ac0290c9a20021edc9410c5a236416e42a98a9e0aa21cfc8810fa2220c40c862902e90d8e4648670868305540d4432b8ce623fa192c07f08910c4e31b89048623155c338430d8a9a2e52185c67314ad0bee034805907c2313217cc6c316f90bde31b8a7c85eb054c192813a85df055411f82a10316291c4ea42ed84861c3c385828705c6061c4c042df86461a1216ec24102b60bf412e42c7848a0b1c4f3428f88c219c2137c46305d9094e6188c99077108be32e8d1a83bf1a8c42541dd8d0e1a14660849f167107661d983b70b7107561d983b70b7906ee2258670836708542a9415d8aaa053e15e84631465051e2b88abc827f108c56b8670821300a422886350aaa0422096c65d025904ee42287e502ae1f22096c5350a7217342be412b86921bca092ca5f0a090476497855a8213305c33841078ade267207ac64d0a92148a076c245058a0a4a02ac0550b8902c60098850813f1694300407799a62352024c07f11a9010e26180ed0259010661188d480271aac42f82c100260d74020804900861e540ae4043802601040248b0700860bcc31f8989002604fc35b883480931adc024404d848633d2024c09f0082010c00980490d7220c417a880280930bdc0f381051822047417a8834808302c4020801305e60d740678049021201dc35b804c80ef27dc12682eb0cc21a6c244813112a201743b38077037604aa020c04909160104009804901621eb41858c5e809b202418587ba80831adc0218013009202c408480f508b60bcc0208125020e0c2c02687a6820f004c17980430092042409285b501ea19dc4048107133e27fc24d8a04824b1a1c342849b163901363dd8c11009a020c39e410981ea1d143ef40f5861e0c243d240b18162010c31f804900260bcc07a8989139903d600986b90f6a0c3c3f540b1808618fc024801305e61a1c342849b0d6e0bcc03c830f04de1eea024c0430026027c35c86b701ea02c430886130092223c2d58a45096612841dc81dd0b92162a024c6cd00922c72058c2f3197602c444740f581ea02c430981090fd60c24401410985e612b43668049164103d640483090fdd) (ReplayFast.packedGroup 6 0x33fc28b864b089201f44c982330f4a194440447a5932608cc1ae8651106a25d444b82fd02b61e9413186f511ca26f2328c69b0d6a13422e1c99318360b3c05c80df00fa186c11881b7044a08cc12682450c2a08f430f87bf0efe026400c8517135a1fcc32885c28fe72294406883911361fcc3bec2fd14f5170e1228233145e09144d6861b0462061c1128233049a08f41ae85c3106a25d444b867505fa056c3be82628b87215c3df85c318961d2c4c889410fcd2d9645286a311452d8e35389af114d2d6e353889a8f7f1efc5a94b598d6a1aa44524b53859e0db25a8c6270c5218b44518897178e2022582c46507d2197c58249d98c7a27625a4c3df00b92d1e4718ae6959b18b401482610a7629aa533c1550ac228ca50ac4ed09d60f7423e4a1188e20f7427849c588e6299a4bdc473094a244a450c47714211f661ee85f88f830c8c34382df159a1b52008c1190022046a379c32317fe22843e0442392ba1e2c1688782850b0a14211441f848e22f2141c283083d02ae3c287c301561fe21acc7c90fb22afc3ea41fd86520cd441340d58ffe1e143e187fd0de62012055c9c5101101de4e4897a80c30a140fe807f11aa1bf436f80ab01aa01dc030835882c725e450a8163000d2a6e0148a9a8bc70f744d3451f91c2223a210c3350d0a2ddc660859d153107fe10181a282531d8c3b2876d145623944c8871f162210845d1851f18ca01941c8812903fe178c02a4b458aea0f741d84a4b8c7e292a110c24904f107360b8864305aa000c01686db122e073411081a2912b190c16a889494f3264453c4b438c7a12943414b3f82b630aa59cc54917f222ba59bcabd0f212c9e2d18b26963f11ac58f4b35891e13b2598c31d16e92cbe1ee8b2110e12c9e32183290d09243e264890e9643133c2774b1f87ba13342774b1584022c545d04b1d8aea08cc5674b1b93ce0ee258cc4eb077a13ba58bc4a90d052c1e1688368897b0f0425e4a4d84522932582c4cd08612bee19f868495ef11ac2744aef888e21c2574c4c709d12b7643c86850d0e33042cc8a9895af1a1c6608a9895932b2439f4ad187ba0eba564c8e516492afe3218abe958f0f8c2774abf866a2f0a4efc57513bd2af62278870956f126c55ac4a907712ab631d86529557273454cc49b07712a564b284ee95270ddc2538c429063015c4184a89859a22743694a8781360b4c07145dd8ce6156a20cc09b0c8a0b4c4e080e90bba10621c3c3dd0ad211ac1c389fb09e20ebc2c98c3a95031a8c42f48938c822f74449477787d612643bb4a7d8ade220e1bb8c4f12b227523f4c3e90cc60e1c44185690fd129ce14b867094cb091433286228ecf171c3b34a6189322e22487c65d121d289e32f8a268e1f1a1c38788d294bf02cc077813493ab128c48dc4990771239e3b2858d118d144e26483b889bf30c4252835391ce0ee20a0c0290c72090412f86f511c62dbc26f8a8713aa246c1a9806102810ff622083fc84c318ec289815304c20fea4d1c0831346223a52dc443100129660a1819c94af0d5c3fa82cd0525294e1eb84f08f53097412d82410f51293e158871694970cd45ae4a478c920abc53989e9855e27a23d3c7a7148b021440b47a9905a02143d44a3d96060a2c55f87889463016c5824a2f8d4e2022511c3ab142f1a7c5194a0b81020b0c5e4888e94130f7c1d44a0580261e32176c67105da1dba4ffc8e50ec6223a4fdc38708d60e9a4fcc4ef09a2289244ac17114fd1fa61ee8471098e0e1c3f4889493ef0f7404d82d301c613c40998499090f2894567440f8902121c20749ef87d2298208ec471023927ae32f84cd17050dc61b885990d05279e254868893c3129427483dd0b4617a44c786190d2d277e1ee860093b7133434b49d9894a1a1a4d3c47709e106562b5819488a30964228471582aa1c52153c44d0cf10106151804080ef0a8c03b4175854e05d239ec657134d15362a6873c8ea718bc3a942a98b220aa21b8c47106e122be32b88ae864b0a8c19249d58546311a4e9c05713b124a62ba892885bb18dc16e43d58546330a1afc3d506bd21561518b84873b0b841ce44dd8cee21da23cc4dd08f111ee26e847a8977137425d44b789ba12da1f2c4dd07c9136626e84d889df13bc42a44eb89d62152274c4e910a913c62788854898f131c42a449d893a215224dc49b10a9126624c885488cb119442a446d88da2152235c46b10a911de23b885489cb139442a44e789ce21521ecc3d910a90f8e1f1885487bf0f7c42a43dd87ba2152271c4e310a9133e267885489a3134442a44cb89962152264c4c910a91336266885487af0f5c42a44a389462152255c4ab10a912a6254885487a70f4c42a44a7894e2152256c4ad10a91386270885488e711cc42a44a5894a2152238c47110a927362e38a2e938b0c8c4ddc2330eb126d6119836a8e3b1c7433849b191ee2cfc23f49a78a222b5c457499f8dde0d02494c233125126762318a4e931315bc4c289f28a23112c20e43ad857a0adc3c5400b8ade0ddc36683ad174e1444005898586ee11d44c249818c1e2e7a171c9210da10a1e38688e304860a1c171818703a608324bdc20b034525ce2ba8c488c0b1dd4466831b092e18124b8c245058a09e24b5c19d0525063e0af818f0ad6300a4a8c2430655253e2b48388926f1b0c34e85ed06d9)) (q (ReplayFast.packedGroup 6 0xc343bb84de861b0e2c4318b050ca1085e0c582af061a085410b87e70dca20ea069c33f09fe1e3415781a504fe17b43b587af0c8216141c7854d0716054c42e84a5137222142bd83e908ca263c5f48c770daa131c0698a968f5f1e3419f85ed11fe18ac428476b8a960abc32786eb14ea23943b589270ce117b6231845b10a216162f684a5137216122f6c64110da221c53e88a28b0b2214627886a872f168c2b783dd0c7626e430085f9156e16142f6433f8f1a152c157864f17061d8c4478851055e152c3278b830ec62e243c687af1122223c1cb843d08c6113c4a086290e7e1bd419f8885110e2d0c2c685ab020d0cfe42e86290a96129431e898f00fa26842808a8f02ae16343fd87e7067e1a224a0c897113221d4433888106e3129431e83e906e10e5e0c5854b055e193c44786710c0e189446286290892249c43a8751171e1294385888110fe09f4232882906ae25041cb889a91231ebc2a582af0c9e2e14147888f026e231422488750d72127e4228b770ef6127c36a47af8d6a1adc0c5854b055e1ebc314847f175223fc5c787e70d4e217422d8463087a2244420884d107a0e5c41f489188b60ce44ec8871069e21f23d7c18b0a960abc3278899108a241c3a888e512421d8c4478875094a18f45c78881131e01f43d788050892224417986868f5f18f43d74b8f91ca1d8c3a8870b0c9e02b4227828b0c0e19c25c4c78d0c4e1ab435788ff08c6113c540885b109e2c7c4294b878ade2e9a5c2c7631707239448348ff855e23fa5c0c33f0fcd2df627a86cc95f7123c38b4ad78c7e2bec19f85a115ad2dee26384ea96e3236c55b4b6f8ae22f5a5b6c5c114b92dae31f8afa96b3191445a4b5391b6234a5a8c6010b4f169c3f34b499102200440c872f0fa1094e314844910ee25345b4825294bb192c52e4ae98c7a12bc34149318ae224c2568c46d07d210623e0c899100a0d2c12387c08b0f15fc2c386850c2a0ba2555c4a915552a9e354885e8d7f08b435f48c38c760cd41698977131624bc46182728b5b12742d64a8387ba11dc2f18653890213ba0f9c7e30c7626e40f9865294f7155c42b4a558c0213b42658a2487d7232c67e83eb15c1196618a8c9c8c67004c3cb432b8c6600a419543e58f26004c4384325864a01fc65f416d8cb22f02035c16d0fcd01661f28d0b00b201ac4e4c9c9034516b61dc84a90b5927e61ee89f892db25b433844e987ba13a2506c8050aaa1ff248fc24306ae28321b8c3dd15d20dc21cbc63d094a2f8c32f84cd123e0e5c27447058646276234ac7050d291ca625284df099213aa216c657145623945418b10885308b43f3431f895e2a9a17dc31f0fcd08e602b81330af907b647987e6820f23a43f340758ade18ec23b8bff07ba2d0c34186010bf212b424d84a9040a0ee45ee85c9139a13d427781ed00ea08e402e8729099e0e3203ac56f00ae0bec26d8107085a10bc21480e701c2188c135807514a927ee1ee856913f5291e19a88dd85a60da23cac2f306721e543f3470f86721f9a367c63d0e1d0f4618f8339106d02ae40580ab0fed008e1e886cf00451f4e232891e8f431f6c3e887830f4212c43e747398a96291a22cc6390b6218ec45287ab0d061164042848f11ba1bf447a8af3069e210220bc2bb005218ac39c43c9882e0f920cbc4fb032e19943e983c894f3205404387cc8e4b1c943fd4a3f947e2142525c24114cd28fe662833b1075251e010894685db0d5c1764a2f8d6a216a146c60717750a0e14688e314560a0c14549e185a6026c4ebc03501d10de63228379014210524e9c4eb09e213445a449bd894a28424c7c3e908ca104a3bbc4710eed25d61ee84ee92d314fc610496794f21d924a0c3e908ca263a153c2a70ec516ee27985170a32158c2dd48ff8c9e152c5fe42778c1e09da464c63d06460d32452c63b095a1a0a423c46517c501e634380790d0904761ee8471023a0e34478483983162a6a3f9c49f07d6263a3eec47301c51efe1f089d28f7711944a147a5899613b221fc637087d1df6264849b09d90f261c48538845f14ec2a5822f13ad043e019806f01d20f2408784f08e5300e423b8ad081eb03d43b146a58d56217a2eac853017a0b3c36985d508da28fa2eac6b9010e20ea2e1c08b12cd06c65a185a90b32144c4f040878fe6021c0d88b52887f09043be43c9879213c2118c47301d1064612088c8810f170c118808703221a9c44241918b860644167843f01ce1aa423645c38baa217a118c2cf0d7906de3b288cd19b5021e0c882cf087e037c07387f30baa08c43df8087031a11cc0db44798d4e217a07ac8e501e906de03e818706da0a5411981b708f2170c5ad85c310a21ca4328c6a710dd170e43588790e52225a23cc60f0c2e194221fc7f3059e06d41b6418d807211dc07340878f7e195c0c887f3031a175416787a508f200e407380df08ea0db411988a516a221e435288a3010e292c39b87bb101220d42e1843e88f3106c3ee81910fe60b3c49d836d108e06d423c8c188fbb20e40c8c7f303221f7241cc7f3031a0b3c1b681b512d2037a3f9c2cf16a623644c947dd817224ec02e47a58baa17845ac45d5846224ec2ea46518fba32322e1c675048223fc39144d989021362118c2cf06da306c12682450c36185411e861f0f7e0b3c4c982310172061c0db80df0b86) (ReplayFast.packedGroup 6 0x18a42a5817513421b9c3f340d381a2026c322800b08e6152c1a88349114e20dc069849909460ee42e486990d3a185c4c084d109c6041c462889902ea1f9c237821c820f091c068809b0c8a221c005818b0a960abc327811d06fe2e2c436858b0bf2112c20781e10a1a2c24003827b01520b9c2e140d388e6104c4c386190d32172452983b880f3216c005818b055e06943278079020e18b4355813103ba2c0c17f80d31082218c41782df0de618ec31e8881072f271c43842ff8c5a152c0d2840f107a20ac19186f313b20dac430820f088626aa0eec62d047e002c0c5854b055e193c381870711c622e43a6876308fe19c417f840f0886219c41e81dd10c10bfe316884110c622041ba84570c76077456e413180160f7406884770c5a1a34157839701a621042f184ef094a12b424d84db10e21ecc0988085073620bc4f482ff0aa50e5e005862d047e152c157864f074a0e5c3838ae70d1e18321cbc18b14ea1d341cb847f10890e9600583dd01a211dc346854b055e193c2f184ef091e1294256849b0982136c3d68131185228741cd882d13d20d5c33a869487370c8c175861505bd041e03c800b03160abc083839b08fe23fc3a8870b16061aac1d288010ff21fdc221870510a10e961d2800b0c7e26f44288443083d0e96068818b0a960abc32784370c7e0e9420fc0d310820b7c41743a5881e110c41e882b083e21421cdc0d10316152c157864f06960e6c2d186850d560e9421b8abf1082103c41e44379002103c3fe43a58016168c5a1885101a2062c2a582af072e01d43b5833514b50e6e40286ab148e2112083c00b0316152c15786070c5618a449388510ea2129438589b904fa2c0c1a883a480f3002c03c88890736002c0c5854b055e193c207886f020e2d0c43e833f0886226c3b58396820f16342d185ab020e226a1cdc62b0c52214444d85a3168501e600580d100f20e6c2d184370c5618a422488510daa026c4e244378b561f9c2d1858d001603440c5854b055e193c20788e910ce1b5423b849b099213a2207c939115d0e6e0058b4310a20d4e315834d888623fa19fc629036323fc221885080f3002c068807910e218ac06981b10d0a1a2431d833d095a22043d9847f010a1d444908a8e83630344005807910e218ac069818b0a960abc17981b1110226e4452848f0952126c3d983b909ea080440089cf010a1bec5668a7508ae0e5c431420189ea17242c5863b164e1aec29181e304021a742718cb483630bcc23f89b10ea22004385877b06522104095882e81a716342d185ab020e220203cc4730361002e06881a501a610f4229845d088e1ae4357866d0d6a0cfc1c6884110e2218c4438885148e200403c82f3136222042d1800a80f318f4442868517fe01e42c688e911010cfe35a86af0d72034c22e8453087a03441a684ff067e21441f486c506a6202c3fe880916d226221a9c09b06a6232c436433f869a1aa435a80d30cda1abc35c845d08a610f4068818b055e193c19f8751120d0cfe11f84ff12421c2c14580a907360fa4362833f03ba20f442489e313110cfe1f486c50c8221b445388a306ee26144bf833f0d990776320837503b90e6e41f887b10f20dd45ff434d81a6114c42886a901a61abc35c845d087a03442a582af0c9e0e6c05480bb016e062c29287510e161bc41458a9b081e08f4121865f086e1fe4425864503fa0d3221bc65f0d36134c34c8437177e2324104886d101627846904437906e22f43fb43a5908a1f04419439b87d21aa435a80d30cda1abc35c845d087a03440c5854b0c9e14943a8874b0e161bc44c8840f0cbe25fc26b84d3086e0e2c1cd88451132225c36a863d096234845128ae90d0a2e94456833900a50e6e067854b07360e943fd439b8716152c322809b082a0e6c4d0850112be055c2c682d30fce2dac425440f819e226c42688a7074a20341698335153d0e960ac802481a72e14069437585e60ce448487e684a70dd45bc40d38ed603440c5854b055e193c35786710c0e18ac31489270d721ad435487510e9e1c2c39a828b0152034c44c8449093e21d2069c6290c5618b40c582af0c9e034c1a987ff101a20241298b6909ea17243aa86cd0d1613043fe851110010d4e1a988c31091034e31586250a96228c425887b10ee229c169809b01a6221c49b84c10a2221b423a837711a20cfe2078b8a81a711a41f4865f1286232c1c540d18a960abc327878d067e034c0688461170a0a3c357830d124e1ae435a86a90e9e1c7c5bf8479110e228c43b88a710da0fa4627865f08ce15bc46583a5011e2e2c4f6892a88f318b427f847910121ff41298b6916f911e61a98885109221ac627833516a50d4e55f883a842f20ec3fd885b157e2172069c18b0a960abc5c7890a81a30cfc3c6854b055e069432780d10c4e1ab45c28a81111e19c4069849110f22c7c43840d381a60d3c1c640d3887a2c144918b87110903463c6821708b6034c19f80d110a2129423c89230eee30c41a94479894a313c1c58b050d4e1e7a068c78d042e116c23180d3067e062c2a582af0c9e221c436887b06ee1ddc627864107d2128c1dc847901a21d4429240d189ea1c2c378828b01a206b40d5821502a61f9c2cf851888f308f45138478842f034c42e82af0a961e343b5833f0c9e085c5c2830d911e214210bc4a5042e))))) (q (q (q (ReplayFast.packedGroup 6 0x152c0b283410fce18b411f801d001620ec017834f114d00be08e896f069e226a00ec00b01a2062c2a582af005e01e435b8131003a0454083884105a6200411f862d023a034c37588e508fe220431d81ac81a70d045f880d2823b0ce41ba899f0fcd041e08a802f0d4e007400580d1023a0b4c0f081b113b20ce43f3810703da1ca440641b181a2045408e82d3129a06c20f6c16503160abc08381b3100906b663e8cc111b62a6208ec02f0d6e20ea08ac11d005e1a9c00e81310d6e178400580d10316152c15781a50c9e09fc0f68165035a06a400f8153022a213411680e708e611dc41f8bf7107908b6066805b09a20684361869d0d360824434861b0c1e05443418b43000e123c256883f113e1eac61487f8822b04c42a5818b055e07b40b281ad003e047400e802f0bc2002c06881a504fe045406680e701be11cc0f0807d10a22bec5bb41ed823a0074098802f0d6e178400580d10316152c15781a504fe21040b281ad003e045406680e7087a11cc47f862b10e104565a68114823b214c2a582af026203440c5811d02ca06b400f807103c3059400e854b055e193c01786b700160344067818b08e611dc4a68437081e0d04095883d0fce141c433407181ce01c407441658316152c32781e0823b0074098802f0d6e002c068818b0a960abc31f897914fe25ec19a8153107e05940d4401d826200bc35b80790bc2002c068818b0a960abc0d2864f04fe212c00e87e7020e202c1698115023a07b40548afd019a1e64044883701d2090c00f8953051507b632782af0a96062c068800b00f2221c08e802f0d6e212c00e87e7020e202c169813101c6039c04d801f10f606b40b2c4430ed50476239847710f62fdc436411594620db2083c18b0a960abc32781e106810076068800b005e1adc03c884b0d4e229c443854b055e193c2f080cf031606940f3822d10ee202c2078115025621b408e889906d611dc116880b04fe201c10d8a8513a61344361869d0412176c34d861b05d220dc08386f9003a297c00381650b65041e23b823f15260e740834131805e1adc03c800b01a2062c2a582af0c9e083c10a87e7026207b4443884b081e21dc116c2d3173107b61c787e70a9607b41168ad70ff108b619c89d906de2144169862b086d07b63f3854b0c5a103c42080d3067227640ac8396826300bc10a87e70d4e1adc03c800b01a2033c2a582af0262212c4268ad70ff204ac42285b108b22d0c41f4131805e0854107836b023b1f9c03c800b01a2033c2a582af05e60ce419883d110da149c43b880b048611dc0958899022a273c43d8131020d04560c5854b0c9e05d2083c37704ba23540a9807d0eb6167c1f540d38fce221c440884119f618ec68b40798d5a00be03c8107045a00bc069864f0c4e03440d286b1108a1fe419f847f0c8a026c3a58991022a209c17a89ca822b090c33986d681a7216c1168079051a04541168079001604740698850822b041c3fd402f845a041c03c8627001603440c5854b055e193c0f684ff05fe00bc21b896108ee0f742f184ef09022b3c35189f9101900be03c8627005e10f447f402f83da190c06882d3001601e4083822d05fe189c33b838d034a00bc47f844310a2026c3d8823102ce05ec49e803f082a08dc1f1850d0a1e1802017c2d3173a0f742b785e3023a13bc1d783a709022b3c2c9802f006a12f451280510666024c08a42ff81a2002c32782af0a96062c313840f10d6202423b82d305fe0d3443c42ff81361ec467888ca83db0344083807905fe202444b82d308fe1d2c4c88b9903d90bfe068800b045a041c03c86270316152c157864f05fe10dc402847707ba178c23f84ef09021d2c3518991101a0cfc47989f909460d6c3f342ff80f208b4483800b01a20b4c5ce87e70c9e0abc2a5818b0c4e103c3a588e513221d8c47986710d46217c433843d13f20db2116c10700f203444428801045a220423f874b0d62264442088f305cf0b4c15acb9d0fcd08b62a5818b01a2002c15a8643055e1bac35886a310be2104169836d144a134449b410780f20e34083885283bb0f742b78600820f08fc313818b0a960abc32781070fce0c5c0ee4107820e216c32782af0a96062c313840f045a213a146c64f055e152c0c58627081e213a116c00b01a2152c327847707ba23c4388800b01a21cfc35886a310be08b44d8867d167908b61ee88450bc608b424c84a306b5041e42d864f055e152c0c58627081e0344067812b020e078649f86ea83bb24240bac93f0de904c6320861d174a2612083c10710ea034e22180d2820f193c157854b0316189c207800b01a610f4221886107ba15bc1d7801f035606b40aa820f16a1034e31388fe80f30e3400580d1019e062c2a582af0c9e01e444388a301a621dc405840f10da11dc1ee812b113223c4083887a825711fc0ac87510e161bc401240d3910e002c068818b0a960abc069884b05a62e743f3812b118a226423f815711fe1d4422186f110a206ac04d801f046104ae00580d31096034416988870316152c157864f020e2144239809b023a1ec4118886d02a6007c225876b0355041e3158443081e19c44368765096a178a069c88701a60d4c43d40d3910e002c0c5854b055e193c069810711320474436828d081d041e068809b0c8a0abc23f87510e961c2c4c8812b106e) (q (ReplayFast.packedGroup 6 0x17403481f709c2162432e89eb071a05140f18329053e253425687ad091e14ec3c683d1040221c40688860857f287c33084d10b9216640ba85fd144a08d43078685162a08741da8b43146e017403481f709c2162432e89eb071a05140f1832905b212b43d6848f0a7615bc1d4840d057d0516001814516e62d3c2bc42bf81d21e341e888510403047409641f78b92166418741758b32138c187412d82ea07dc431812d0d3907de0ba862b07ee0f741008599146e206c2fe853b0ade15d4325838d162a22043e8869d09a20874512805d0672210403483e5057e11dc27883a9182e1034338839f01d207dc164880084030f7455b84ed07ba05d426884c9077216a42c285fd08ee28941f28840825b132426881750c5619dc1c784570712080455b83b9137216a41eb88810d0617e42fe821d0aaa184431f833d041e08d4512815b086a1f442bc8841057e180c09642018b320804187c6830c1e1a62100c59902ea134427184ad0bf217f410e87ad046a28943e88841057e0c3c25687ad091e166422b838f07ee207c2bc84f5040220040428acc83ef1aac42f817500261e3415b843d08ae110c43185110f5a07dc37d88d70d3a05d426485850ada0ee22c2c4a914a515b61ee8599146e206c2b789a11101154e04184450e4e2a922a8c1050b591536351887a8a87202c5f287da8a4f1fe466c884a8a4b00a45af4253874e0ebc1298c3a8a47243c42f4401848208fc41487c506460c0217cc31502b618dc131802f0dfa23d417c8a49010e11dc2f18a89091e2bcc3e842f98c6e098c37e88f507ee13fc12c82f90a7e10042f183dd070e2a0c2478b1d15e62d2217cc63704c61bec46b8af485ef021c18087cd05e6155417b402f82b60c5448687cd0aaa12d417b87c504820be4017451988ae213c229843d0bc60f742778481163a1f2a288c4ad0bc50c4631b802905760c42287c6e310bd143604281788a0f01c435045018afa039c034836c89fb0894387836e89ef13c464884ee812b02543d644e9939e06ce0d987ac8963126c5bd4309861212c225ac555167d12c618a8a3f0f59129e25387ac893f03a40718033143111fe03f87ac88f320a40ac87a288df0d7416b895d0f8511a63168a4288cf092427b44618c82252c4b84459812e00b407444418c2a0baa21bc5510f9910ce5ab8b810c7e1a12216c9b310a9065611982cb0329108627884ed098e11f204fc3d7013d107e23883dd0c8215bc1bb88f10eee107c4ac83b9071a16943ef441f8c82220a205c40b0a2d050604182a3028108e651285f7047213ba20ac83101a504ae3ce801310f501962a1812a80471504220842d0e320194011839088271dcc33f41cf9392073a128c00504a225aa0edc4fd03b6162a207c57117b91036206801917cd0fae31d85af162d027632782b101390f46408881700261e1a1d2c8750c662112156c2ad015a2c2a17cc63505f10e760c08a7e8737141c3f3439792621f9a1bfc6bf0fcd079e57887e683b3079c0ec410f83ce043a1bac3d10fcd0d6e0f385ba86a71b3c3f3421d843a1f9a1a8ca4d0fcd0d3e37087e6869b079c51843498e821f9a0eac1e703a906060f38180828f051c3f3413b83ce04ea1a3c1e718490d1639d87e6868711bc3f340c981921f9a0f2c1e703c90cfe33787e682ef05dc3f3433983ce2ca219bc1e715d90cc654287e6865b2c8c3f342ff8f021f9a17ac1e715750a9e4df87e6851b26dc3f341eb83d61f9a0ebc1d70fcd086e10d87e680a7079c02941db83b61f9a0f8c1f10fcd0a2e2d087e684fb167c3f3425d83ce16f211dc1e70b7108b61a187e6844b08943f3417d83ce05f2028c1e700a108ae0f3823a83c7079c0f141f583ea1f9a023c0470fcd05fe0f3817e8453079c1a2421583ce0d1a109c59b0fcd07be0f787e683fb0cb43f341ed84521f9a0f0c22b0fcd06ce19b87e683630cc43f341ad863a0da20bac65f13b50596531841882c705c43d8411d8102293a08ac029057a1b44083c8bb111d034615388ae80ab13bc27583bd07cd00be2ea87d10ada1f1a00ec21504260152005c00b003a0d3c03a800b005e034442f86a70d561a8c4248827109618fc0fe887f14422ada068c02f055e090c068827d0e0e1d3448340d186922772017c54b0c9e041c03a802f003a002c0688115023a26bc0b1834b16c610845ad4163912e230c5b2411d85a611b40d2811d026208dc51280bb0af904c6169836c823b0b4c23683dd1642034a08ac0d100ea002c00e84ff023a0454568411d81a201d431488ff05a60d744288457022a21bc35189e910da07f41b44115855e062c068807508fe1d44378811d00160074236811509de0f745238b64823b0b4c2f081b316c61f9c31f833502c50456005801d099e034403a82d3148e2d94069ca2506d901d63fd802f8016007403a802f0d5601e61a7885e80eb11fc0ac8c1d0e9500be01780d10016007403c8849108a01d442586a3069e213203ac5a3137212942568075091e20fc3d5883d010a105c22b88e080f3152c327807910be034c083cb010e0d034e35180d1001600bc11f801d08da062c157864f051627a4054885b01a60dac51284cf12ea0e2c21940d38c5a062c2a5864f05e60f443f3817515d501e6005834f003900be35b816503160abc017847f17e21d2c2f28cd0805f1ab4353818b055e) (ReplayFast.packedGroup 6 0xcf64a687fb0323021415288d511762942055c667059a02f41f880e3187a029a03ac1a7004a1c3c19182f30b321dec5a18075010e0b34055833d082a0644430843d0ffe20b415d8a4a8323069c2cc8b430ef6253418787ad004a1c3c03a8323010e0b3405581910ff50cf61668087061e16643bd8b4300460f7423b84f700b602e446c80e3187a28a40ce4191859a021c011885f0c92021415d8155111a1bec45c8a750eca19c421e841507ba13dc05c88d901ce061c56140ab8046217c324830f0f5a16645a1877b129a1f0c3e787c70fa20214120844305f21f544dc84f50c76123c57987230e5a28ac490819102a610945b9800f00321d8406f4075819e0094387832305e60c3c3d6859916861dec4a6802310be01d405587f50f8a205c40c808507560afc221828185ee0be440e40ab8046217c2cc8b430ef6253418787ad004a0bcc191870f00ea19241ae86770bc20cf41a587c30156200415f86750486110c17b87fd100a0a04480434b810a0eac152825f11721d943388a5108861f4415f8862867b16643bd8b430ffe1f3c43882bf05ee218443a844b096901d619480750ffe20b45758ae513d101d603a833d0fee20042218738867b0abc042888d0dea1a445a34329834a1fd440b881905760eac616844314650096012836a835f166448182071005045e3fa8c291031009619e83290b321a143078689091e236c011885f0c920c3c3d68b430ef625341078a250852045c3c68301035e009440287f502ae0d2c236833686970abc40084431356061c0c58803129e1f92012c78d0046217c3248085057630a444686f50df622e44718a750eca19c420b843d066e218c40c802511010cde309860f099e0e620d7c5991686214208bca250852083c0678c0b022e1ffc43a8c35066e223437d88b914ea1d940d7831110c210f42278b2e822f116c08b87fa867b0ca446d802310be192418787ad0b321dec5a187d50f861f3c1b584290ed20cf4180878d146a0ab219ec02310be19243e2869f05320ab428c878c865316645a1885104661664344877b132a008c42f87590f1a31d42478649061e1eb45a1894d06520204535432988b61e3416b8368861f12b419d8cb085ef16641da84f50c762dba012c159071e009416cc3dd0ad2273215fc23313bd0ab622d888f01060a5a0d3c1a7143a008c42f8649077212a44f38c79137208b41798323066a1eb422482ad0f1a0b0c15b856511721d94338843d14a50ade19a87fa855b12a44dc832d15520f5c0118a5309da10f423684db02662ae43fd829f834a0cdc51141a7943a069c19a8b1a834f069c3fd422d8c2a1a0a0fec46f06d9069e1dc84a91372112450e8c790f5a279c19182f3065a0f5c0d387d50f8e1da41208585087a285c5198a350bc611cc3e7808505ed069e19689b90046217c11989df0c0217f42b585df00b6058436581758c921e342b288b90eca19c44ce843d0922248c433863d07d2056c4cd4161853a034a096c2f3067611fc46a40d180420ab2011c0d1004616a4289812c828b056c326844f057a048c60689a3061104b60fe817509d9045e04082bd0a3d008e068816101a22adc0118117025a26e427685e309a2289402e85fd0c02173449d8578825b008c3bd8b430f1a04b40d381fd09da1a240a284d106460cec51287ad0c02277c29d87cf0f86080608a87c683fb034455b41a781a20582096c0d1025a05861f18ab70d0605d430784d10dfd04b60968b4301a22adc0a2c4ed09e2133423e412d8f1a008c3bd81a518162d0c4a680d107ba2c7c40d83c30efa04b41dc8ab70ffe21c41f589e718f20cb4227854b0ce20c243b483230ede24843d4412d87ba008c08b881b163e0f0c3c6877b034a302c09682370bfa18042e0853b17f2223a096c77d01a201742688ab509d9045e11187488047008c2c2802301a20ee4264849b09d502c629f864b0c522fea011c0d1028a132450d814509c226e427284cd087a2d0c341863f00461e3423e83a510360f0c05887f9107e14fc04183ad061a0a5c0ac815b06a21f22011c11708ee051427086830c7e18943448b43137213342608677025a07f40b0822d028a133427089b916861a0c31f84770d1204b40fe81610c4a1304011883f0ffe08044304023828a133427089b916861a0c31f84770d1204b40fe8161065e1eb41e180cf0c4a130421e85e1004620f43fe853f056e056c0428a7282c321044408863100221c415b815b138d04b623b814509c21a2417986830c7e2d0c4dc84e509921344266843d01a221440d388411102218c1dc812d105e20042a482b70ba20904519805d02b2056c02387d1183e05820d3c477028a138434186251372130433b81a7045b2114433834b04030adc39e41a7968621440a284cd078611dc06784e10d120bcc341863f0c4a130421e85e1004620ac41e87fd0a7e0adc1208a330ce2056c3b7822d12422a743d640238c1e2c440d38022828b0514273817483ef150431a8b3a82eb1a6c34e860f0bd21a0a0a2c0d1156e13b2068c5c90d3a16642e480d10b16255c30886170c3e130a068c1f709c217242cc81750bfa134458a805d00d208d4512821d146e2d0c4f583b50b12287c30786610cba1a141c6814503c60ca416c8507057e287c33084d10b9216640ba85fd144a08d43078685162a08741da8b43146e))) (q (q (ReplayFast.packedGroup 6 0x1eb40d78649129a0cb44dc80fb0ffe21d44388817061206ec0bc84510dea1a4c36440fb804a0f74004849b16ee05fc011885f00221e3401587ad035e19244a6832d137207e410087f5103a143437a8a2b09da130407d8b66840313b4260871313ca1cc20fcc0250012126c5bb817f00561eb44a6832d1372200440c8881062a273c0ad850881f702b43fa80fb103906ee43880ad102d06be040807f0ffd0616008817f0012126c0c28a14820f041c51641858046217c008878d0012126c4dc8025065a2ddc0bf858d032a0a74324894d098206141918118832b25343ff8875035e21c20c2c009093616344dc88570046217c008878d0012126c244802516ee0b6c0c284c1053a05fc324894d065a26e4079402b8012126c012833b00560f7427684cb00a1046642b80f388b603cc4008ce111de1072079c45b02b603cc2ab8c0d134503ce3e387d105fa29045b0402b8012126c012833b0d1200440bf84210bea0daa008c00909360094008802b0676058406e811901e60146512836a80571eb4008843d02fe002424d8025065a26e4015829d005e065415282bb0376021c1d5881d00a2205a0ddc7ad0faa1f3c2008050832b002424d802516ee1fea0b0c0250012126c344836f144a17d43d2402f8e420092015c009093600945bb87fb002210f4004849b004a178c0bf832d13720c54015815b005e20a41208a3310e615544308051810a0be2017c15b062a0c8c39b86890b1a0534091402b8012126c4dc88568023002424d802509d6132c512836b0012126c4dc8025065a2ddc0bf85e3096213ac26583b309e20f8c244801100ba13041c4802300562534179832300a21fec017887510ce20cc44084570482299c39e87d50b9e064c482402f8f5a056c3d488b90eca00bc43088710aaa06ea017cc15010a0c4401740518012126c01284eb09960582008c33b02360044028417f8012126c4dc817f0bc611cc3f9417f82fe18f4004849b13720ecc232837113dd05fe004849b004a2ddc3c6897d0012126c0128b770f1a080421e847102fe1fea026c357009905fe004849b137200945bb84490046217c32489d9064627443d6856500fe1bd437e88b911c61b7c3b28671179a05fc0ca81f91052155440a886306ae0f520fcc833110207e440e42018012126c4dc8a110fe5074e004849b004a2ddc14e86bd181503ee520850c8187199c21d8c6f018603ea0dcc3dd0bfd06be66a8144834f210c44586630711002600480258046143a004c0090a760d7401185e1004a05fc0d3853f0a961edc07086d506b21f3c3e183dd17fe07744dc863b129a1fc41798323067628942478bdd0f8e1eb40a98241010a098c37e88f513060fec3e8843d1641069e004802502fe14ec0d3863b03722ab416c83b8834f009400481a7095206bc2ab855507720b643e641af8a762aac3ea83dd10e5069e012800902fe335429d80230bc2069c36a87d50d1208b443982f3066a0f7416c83870bc620142768601077222043c684c109b604cc1b28aa9085a0a5440e41a7804a00240bf8cd50a76008c2ab855516ee1f3467083dd05b20e1c2f184ed07721f443c684c109b604cc2d489e71552180411682f306ca0a5421687c482ff12944dc89bd029b21cc3e685550fa9038629f854b0fa9009600485e1004a12944dc80e10a9214fc36a82bf10cd038611980090a7623f450d80e0804b287401288fd0466002429d80e18c020f5c1dc40258466002429d85e10a9214fc36a82bf0c02219c1eb82f707710026011885f034e16645a1877b129a0c3c3d68649004a0c8c004878d01c20afc248814d057a23e42b2414d8ef61fea070c78d004a1c3c191830f0f5a16645a1877b18161fec011885f0f1a19240558155055a2142055c2010f9d00fe0ab89c68013069c18780250e1e0c8c179802310be19242cc8b430ef625341da8009120623f42e381d305b2117c11c83e3007e11b433180e1040e06bc3f285f7029a05fc34184eb066e10bc02e8501053a02aa0bfc46d01c2198c387832305e6217c324868109c6209436c842b0202140414e813500ba02ae0f1817f10a21fdc3fe8a570cea115c05541e38fea205c40a87c50756115c533414d88da0534116825709c61b62070c89d0fc100fe11c83e305b223f41c4828109ce00fc1668414807f08e41f182d907120a0427383b50b322d0c22f890303a613e42e388fd004a1c3c19182f3061e1dec4a6802310be081c03a81af0a66186c2fb803f03c60db414e80e102ff1da43d486f50e1a247c41440e18c9221443fb88010cea0d5c22180ab850e29c201fc17f000a000c053803f01c203a4054829d05da21443fe845701550bb63b487a90dea238c5018828850323f42cc822d0d061f8430781ae847323f4012870f0b321dec1da8b4305b2117c0bf84f90b8e240c19182f3129a008c42f89cd0bfa0d94111823903c610f4236814d032e01d405583ab0ed2285a055c6490f861fdc157867505d901d619487c48013069c18780250e1e0c8c179859916860ed4011885f00ea11b405583dd164213bc51285fd0b960174456800900a502ae3d685990ef60e2c0558851067a1fd440a87a70756115c140834b8576299a140c81508ae16643bd87f505021f1219ec6490b321dec4a6833d0ffa20ac04282a506ae235437a88b911c61d9457385190ce1) (ReplayFast.packedGroup 6 0x10be34d885e88571a6442f44278d3a217a212c4d110bd10862e9885e883b135442f44158bae217a205c4d310bd100626b885e87f7176442f43f18ba2217a1f5c5c910bd0f962e6885e87c3197442f43d58cbe217a1e6c66110bd04a632b8128879311d44fb42838cb60a0a0a2c62902890ece31a8998875b190c2054141802605021d4c2bb19790e7e32a8a3c864b09fc22840c38576030a04ec44f013907ee1518324803b07ec00e439d8c5225a21ccc65716710e5e3188604872315845054387862e1c521bec64f11550dce22285be8063298c0184371854621621acc7e9070d0b3e167849e86a718dc23c435188ee25d21a7c70f06a507362b881cc867f192c4ce433d8c5a2b4a09bc2c3026d0cde1f684c4857318e44e741f9857207e2196c2bb08d10cae3218466863f18f418f4329854220e2117c2d508b1012e117804a861f0c7458342f988ee2a2217bc5630ecd051e0f6814682fb13d40be42ed89362dda172c5a7072d0b6616688d8858f18f44bd42c18c86245a156c643058d0a6e16082b1102107de4258841108a20f45e6844303ee0e4438d867b0a350a0e22780ad05050a2e004885a85131a1c342828b156d0a06420877b100109f6264885e804b0d7435b86b910b600945e742638c7a1a1212bc8b50711049609281a884730904195422d899a217a103c45d0695080619a827283f301fc44641f385e608fc157864f04fe06943388a170ede055449084e883af0f242fc41d388ee275a08fc11f0f5906b623584c709dd06661f08742830b1914169839c82ff0c74653417d84fa0d3a025c53b0ac2152c2ab855d14f6012c540817d1a4e21b40a687e30b4607cc1be85c707921d9a0bec4f313e605f4553877682fb1b545c588a282eb026c23982d30f61012e352883b02ea1fec2ae804b10b5015e1918b710db9012e29d885f0ac2152c2ae8a7b02ea2a9c0bf86a5030a213c00482bb10be19240d283dd0bc613c43b384ed087a11ac26081990f5a012c52a85a70d46221c02b875f106e2904234404b8982217c26d8133067e1a8c02b83b917161fac1b98515079a012c0be419987ba13b426084f108d610f400482bb0c9202140cc86010852223437a8a2b0d4610744434199810a0aec2c685a702aa223436086f513fa221a0c2c009057615742a5853b091e009c0a683dd0ece15443d68085030a1204277846b110e2bcc3968921111a10a43f681dc830b0f743b385510f5a0214247800905762e2c25e860113f610a4443888d122a2bca0bfc879001215320bac55d10b629ec55f8a8110b905861ee876709e6190c25f8a830771057625087ac829b1584693812f801221b208cc31715d503ee15282bb14f103ae231884e818f04ac42540c38aba1d7202bc9c310f61f6c443879d1046020c0aa871317a62a32017c2d3035900ae00280c70fd5008e1ab82868023075c2c540098022002424d802502fe030c01183230d0e11042448a148047002424d805701d61a1c30786110d12163401780c3071205fc008847d00561eb4011885f004a2ddc4a6832d137213c40b085f10bd20a7429787fb062a053202bc17f005e0044061847d0046015c1f184f681d7030c075801102fe0094004849b144a132c50a40eb818605fc011885f00221e34017802b0f5a1924004849b004a2ddc4dc80eb142a0db4265829d00ba1fec2b288b90eca0c3429d8bcd0b9e17ea075c2f30b1a00bc061838902fe004423e802b0f5a002424d802516ee253419689b90046217c2788a1506da17c42f484cb053a01740a685330326066416d40c3805e00ac3d6802310be1924008878d0012126c0128b7702fe26e426383ef091a03ac07d83cf018617d408c8c75025e0dac17981f8829b1e343248bcd061a05d43b2880510a2339c3fe412f86460daa08cc0fb004a030c2fa8009093605fc011885f00221e34017802b0f5a19245bb832d13720db40e982cb029a0382061c0fb079e002424d83ef098e1234017802b0f5a008c42f864900221e340bf802516ee0cb44dc86830d1208b430782f30646030c1c58119025e2dec213829b052a14ac29483650bf504be605818519c221cc3b483ab0faa05743e64119805e00440158009098e0fbc24d848d0d06183c01286890646030c1c582f3045a03ec1f183cf01d61eb4011885f0c921e345bb817f137208cc08c89630a561ef402e812f06da0a6c14e81f9830a28342b283ab0dea1c340fc8833103a19d44f841f99052155433a894505c90616248830d0ede1db4490871f0aca0e443fe40c3818610ea08cc56b07160a24061c0c3126503ee0178009093605fc008842081c306bc186876f0eca248446680e10ffe22343e740e181c20c543b48a2c81c3201465987fc805f002424d83dd005e131c57b402f8012126c0128b7702fe008c42f80110f1a00ac3d68649137203ec01782bf0d120c8c08c80e1061a1dbc49085650ff504661ee80250012126c2b48a5481f700440e9878c805f16340bf80110f1a06ec017820101f500be2c681f907ba008c42f864900221e34004849b004a2ddc0bf894d065a26e40c2802f09da130408c4201958a00920fcc17f00221e340dd8009093600945bb894d065a26e43ff887510e206540a2853f0b6a03ea0ddc45b157905e63ff88170612235207dc009093600945bb817f0046217c008878d0056)) (q (ReplayFast.packedGroup 6 0xcc10585cf07e202643518088806717ac2bf85e7078e00240198093013303a40e4409385ce169c2f4857f002e0f1c2c68a95001223142e0843d08e611b423b8851140203bc1f287b70ce21d944c8809300162054632881c81271f543e881290f9902263ed800b104500ce17380090066068407783e4806717a42bf85e7078e0024074828d006601740448273012613840998af8812700242f483c709de036408640898136024c06d80738ca62b6a00bc017053a179c2f5811100120f1c2bf808901d2072410580730bd2026412e82b50892039204cc29d03a207240048643005a02cc4ea80e315b612042778bf30a2e003c3218517074630ca016c64303a225cc53f802d02be043a044c0170bd615fc14e83c700120db42444017802e044400483c7011206f4244401780120f1c088808901d2026414e801712e60594173825d0ae205d436d8895021d059600483c7011203bc4b28426802f00241e38111011203a404c8017053a07b42f9825d0c86073444a8b4b0a2e057c1c083b909020d420afc47319c5043e5a58c3281d305c412e8168813301cc04c811081c70ccc1b74089822201cc0448099837a02ca044c3c7053a04441db859700e6043c04485f301c602dc04c83830012057c07484e108e603bc56d843b0126186c13b40e9834e2b6c04980e9038609ca0afc3c7053a04441db859700e6043c10980890a7617cc07180b701320e0c004816502be069e04d864514c627045f5415f85e60f1c247815e82cb0bcc29d83c7091e11cc0afc85115b60c9c07286b110520c2c42240e59682212a05bc00913760ccc05b847315b5038e039829d06da069a044c111053a1af404440b786662b6c04d8164811301cc2cb81a7078e0264088810f076e005c14e800901120f3c27184e7016e001c19b80e5135221440fb82ab044d02de124815f016e09e430786e3087502de4548adb0125022608880990b06160403980090bfe08d405b829d09de04cc07180e7011206d40df800702a209240d3cb2b15661fea087c29d0326043c05941938aea0f744ad410f88ee00e4450840d16890266088829d0d7a01cc0888009013202de27080ef084d02ce14d82b30f15026614d80090f1a00b414e822f01d202640874017822215ac039829d0012133427485f507c6139c1ee836d034e0a7414d878d0166001c01680e9002e0742059c29d0112038c05980b700ba0e240c9853281130224045810e89d315ac00485ff046603ba26dc823054a202a244c91b021d0b3e22c83b88523148c1dc403d8bfe07441f1803c80e700240398291059e1126358883a859f2b044254291822206f614e86bc821f2cac293410b958e0172039c11100e6021c00484e501df1aac0ef4073853a044403982350baa106c24084e309c211141e68343021e122402e407382221754326829d091e016c05c818d132e213c2258073094e214431580ef026a13042708ae300fa0b3a077c29d021603bc374407381720f1c004807309c211cc274813480e7044414e80b9132e1f5c148805b059e306461e81bd036a01cc09a805b09c610942ff857f089104463e5829d09b613ec15782bb10260024088847306da034c2fa80b909de2a1c335842482230c041e380090a1212042708adb0222038c09980d28a130c041e3800906da034c2fa80b90219140632184f314c913ee589883a86570f34004848303aa0b0419583c5000d13de1998368821b13bc09a8473021a13a62428ada89b7136c3c644e5879a10ba1d8c3dd0ad20ec226dc2c30f950ac61588caf0f0d135e26a836885630abc158878289ab214426a831d048e329c23344d585a60b44162829d091e002426a804d8d461e744118837110e0204026870915e513561e3800908b2204c1dc85970caa1a8c42b879d0fb620dc4438557009a23ac4474467878e0c741238d0e84db0c74174411d8cc6191c30b838509861f2c18e8333023a2b6c1b6829d04d60b4c4498873118a248c35186710f3a208c41b88870ec6238c026414d8d46208a068c9230d461e74436883701a2221a08ec3330f96123c24c885106da0b4c351879d1046221c0a6811c84af17ec261825709060dac1b681b104da099c49281d484af17fc26184d30c8a0dac199846707ba0db413383b909f2095c43244d395b60ccc1b544d18dda06a2266c3e10855130e261838587c203e61f2842a80f70ee407c807a806f00dc1c287be89931a7c3fd43a7874e30ec1d744c788a62bba262c4fb0ded057619d815d0d11130e354800888a30cec2288688897f0cec34444bd849a0c8c17544bb8ad21f6225bc4971851104604a84a7082112ce27c8421087614e41168388896305741dc44ad80060292255c42500b9117e22f83b8894308d4607449f8426087224ec5950765123610983b889130fc4215447f8b820e641f244798c1e08a61f5842a820b04141144469820a12da233c105097508560828214814b041405240a7820a029a029c10500a5013e082804e81fb041407e40ff820a03fa080c1050201046e08d87ac88c712b43d6445f89561eb222cc49d0f59044e08987ac8217042c3d6411182221eb2197c32f0f590c8619087ac86770cec3d6433386661eb2046c08d0f59024e04987ac88a312cc3d6410d821a1eb2078c0f10f5903be07787ac88931a342ef44458d1a136a21dc69710bd) (ReplayFast.packedGroup 6 0x91c0bf40238b2e2b8200cc0130326003400b8009083e008c2f98033058a00b40188019045900c62388974805b004c0068023006617cc238841f094e12640c983dd002e0f1c247800909de13040168445058a0b4c065858d06d60bcc135826703621f2c18e825d01fe16042c186c7085618641bc800702a2061c462803100761e5c4198881103a19cc14184128077156c339882880631e7444c8887089e22c2016c2c50012109400cc36b0f960c743518018804711c40c983dd0bfe2894590838d123200ea00cc899106e208c1ab8090801f0b9c16983c7001208cc071800f15b6298405b400f80120edc0ea80e90ae200b2006c3c70b1a002400688510032003c2b1856b006200f41db821315b60ccc5ba8022807b0f1c1dc800d10a20064007856300120f1c12e82e70062036c00b814d0caa14ec22c86a30f3a2264436830d01020112018c3e1002610aa00cc00d00260f1c00483dd0ad217fc214801906b2075456d833309ae0e1200cc5690026003442883c7091e00242cb84f305221fbc23381610772120c22c85010099003e007800d00260f1c00c82c50062165c32184f30522135433185310772120c26280b2806300c401e81b106d5012e24884570f1d00f600980310bfe138c00683c70012075456d84270666135c33182568063004c26680090b1a0034428800f0852006416280238062204a00cc00d00260f1c00480230bfe10a400c81d515b613da018c6a30fb622641be886c8033004c01185ff0852003c00683c70012165c32184f300620d6c4888019000625c413c88b30c3614c2018c3c70026165c01185ff144a00340bd816700620da4003826904e201ea018c597078e002416784f30c862b6c052848107e613bc331847c804717d41b6400f801a004c1e3800905a208cc0c980e315b60edc15a80e904ba00b40e8864306b6003c01e400d8026008c125808f001a012c1688233032600c427385fe8097003408680230496160432283ed0c462d6404782130b2e004c0c0805b04f209ec299836503720e22006c10d0046092c2c0864507da188c1f08b59001a160c10985970a7615a42b581850139008e006810d0b06084c2cb80230c36186433183e10142012c29d8569013a11cc20c409d801209b40a680a30012005c2c686a30f3a226441b888701d623140ab8c0d06ae0272050c64505a2063c00380a11911012e01183e10cc6186430d800d021a160c2c085970026002402d853307120f7423884ef06f20f24003815102a6028c004814d00121634351879d1132221c0258505089e19e439f405b801a004c1e3805b116617fc1ee811d06d5016e29683e10cc6186c006810d0b06165c32280130006050c01d805b09ce10242ff827b06ca09e202dc6190c3619140048c61083201f4136805b0299028e35187da80b703443e5403b89320f7423880a309de00ec1d74023801a04342c085970c8a126400983c70046016c29880c507ba064c23884ef0166028c00184c5080a0ec401dc3c900750316322838908ca0fa4262800701421acc4e080b305a227d2059c8b304ad016e011800d021a084c2cb80170b1a002429d85690ad614a41c484b315a2053432a86a30f3a1f6c44c886d02ae29bc1374023801a04342c185810426165c322801700122194401853b0be617c42b4856b030e0e14011819b049213145ac8403026213bc0a684c10caa026435187630f3a0a0c4434023830e016c09880c50f76191400980170012053432a80230c4608f4123839f11c61d8c04cc8c5124619c2011c49900b6129c00b80090c422efc01186a31319008e32a88c50d46248c33888370ec619d4011400d821a16043228013058a09143328a6516b2101c20283ed0806065c13c8007001a0ec41c48865006717cc1b640138afe27542bf83c70772214422c8089002600cc16982d1058a0d742e08017091e02cc325809908b6020406387c50a962cb444740c780161f2a04cc42300161e1a044c00910b900ce00985c1001200cc16482d50132212c04486ab07c90266019801305aa0b2435880e5102100ce2bf83c700120ee424c8449018d004e00480d9021e0444063801701b2043c4288111078e15fc1dc8459090a00cc009845b0131004e004812b00260266358878a80270f94325857f0012097432185eb0bce16340098081072e1d944478a510a9620f43e480e9013231640f2814905e2041413a412b8f1a004c0ef41298d462172088c5eb06d9029632180a5000e059c110410f8afe04361e3891a81b315fc1e380d901df246c42840d98bd60db41e3857f059e0fdc1e3857f001200cc12e80d915b60394077832b10461ac440840e5801203bc13f80090b820f94044800b199103662f5857f0bce0024074802c806700cc06c80db83622dd206cc033048a036406d809b0c8a1ee40f78cea81b720ec2d3803301b2002446285e90afe005c1e3858d10a21aac1f2864b01b61ac444c83430a7e120433883510eca339c43640db887a2a5206cc0090afe0f1c1dc848109322144502884b0d461392019c5a70bd615fc2f38017078e002401980d90132061c15a83b9093221441e883a50c9e28142e0878b10961a8c1f2853f13fe148206cc0330afe17041e38009056a0ee424c83d101261f24425800b01671a8c1f240938d6204aa019c5eb0afe179c2e083c70012)))) (q (q (q (ReplayFast.packedGroup 6 0x18a411f816a8123009442b859501222144169837d06da1ab4427885b026628920c4c0350f1a009442b81570aae165431480d10a0a1d1c49081190ff5024642b8595004a0624428837d0ffa1ab440480c702660f7451285e3012217f20c4c557055e1654314823f062e05aa01ac03510b905fe1f08421085500d601280350362052435680e90f3505260d888dc806b052401a87830d5a11cc42d806302fe109c27583eb123505fe031827d0772057c1f58479085628445db40638946294a01ac149037e009442b87fb06321cbc21e8035066210940a1403590ae06fc01281490d5a09fc26487fb06da0b6c1b582fb0aae193c1ae815906a620a437a86fb11c629d40c48035018e018c0c584cc80c714dc0d481ab06aa018a01ac4730286109401a4143884e13ac2e084a30932002c21083b8806b23941b582f30e5e08b413e8183089621ac592836b07c2069c1ef8035134e01bc25181eb03e2050c1dc414984fe13240df802506ba215c0a487cf0f861e0c24b8085004e1ab40bf885b0bc61f320a4c1bf004a215c356813b04fe13241b5836d05b621443fd85570c520d7425b802703e6052421e884f09d6178c1168182838b0f7c4d341c384fa0ee20dfc02503661ab41b5813b8852216a062c2cd06da0da41e6813b042a0d341268bbd018a036405a80fc80f70f8403d4135884a04d20dec36d03730cc40dac42509c9018e0318218835b129c2398095059a1044278823107760e8461b41a780ba0fec21541a187ca004a034c0690a0d067e214893483371d9431a88c6832f09f4276418d807211dc557818c831f0fac2fc4181892e12720bfc0290c52155422b8a6a82d30d4c3fd416585162172062c3cd0062031417841618c5211fa0afc3eb084a138c24f415188b605642ab83110ede0a5c490858d0751053620a8030804b009441d414982b2155c3148c17082d050e27c84210b1504fe42b8873086e216a088c2fb022104ee166830101a6085405c8bbc80270f7425d801309e104ce212835082570f34165836d024b264c08ec425085d044e19089b4822308941658366821f10bc086c36b084a0cc2083c463065e1a1c30a8689001211dc2788bb1194e08ea082c3bf09e103be041863901dd03fe014810681ef062c1a040ef86e62e3203bc0770bf503a6214836a81cb118c25f40d984fa139206ac069072502ee23684cf01760d442be40d185a613da065c427084a034a063c5c100160f92062c3470525008e2368022816f1fd43c28725016702b409f40a58896110c06a40a386da08cc4c9821f038a06fc212842710d231dc21740a1803a26aa04ec46d084a283a04cc6ad10b5024e2128992812300542db408f8a5e00b41c44089846e0db203dc0f908560db41fd822a80b700a453b404580062fbc0ff86da807b153c42d4023845a13ba00cc593074d005e16682d901a50056004885d00271a8c006c009001a005c240849906a2024c00a800d002e12041a884590932002400983e507ba13940d684ef087a21442478019110e208c405879d06e6237a00cc64b004e20043fa8785015a2b6407b401795960056016805b001200544438045078e00541dc8213004622040048887001a005c24781930fa2155c1c38801007a006201dc42514490056011800d07ba2b8400a85ff007600f603d8a248077084c00488c5002e163401e80890892226442580310075022600683dd0bfe083c2c0800907c214c40c380890aae333444c40898426005c2c68009011222640ab81248113084c00b858d034a1ac4422813b0ea6134201ec00d00120f7401e84a100f71094213403d99921f6a00ac015001a15a42ba853b15c2084c0048023002e16343e58031118a215c587873f11ca00ec59288108077055c35882110a16208a00ac00d0ad20e342ba85f30a762b842c182130012008c46283dd002e0f1c2478019007611dc01e842506da0dac21582cd0c360054106819f000a2efc10a84a710a2110c007401580ba2ecc456801500a6044a01dc36d08560f3416d4019801a0f1c004801909a500360068597078e0ee401d805b8902109a01dc00d0b2e0f1c07783e50b82213c32580170a922fe4528400d90ae00345e68384801b213c006803b08ae214201ec4ef0bd2109a01dc58d091e0ecc428400f8c9a25b2006c009118a005c1e3858d0932003c439800d10da0ee41a188990afe00b4443864d089622fa016c22d07aa10ea006c00f10e6129c00488c5002e0f1c2c6848f0076097418d803d001a0e2c019833911021ac456f855b10822004339802d1051003600483c704ba15fc46280170b1a123c1f0843b045a0ce44408adf10020034022c6b1108100f600483c7007609742bf848f002e003c253831b099a21cc462858d007a219c22588af0eca1ac43ba88450cfe182c339834b105200b4402403d8b1a0e1c2ad88b10d6219cc225803d105100ee24c83c70919003e24c83430012231400b83c704ba15fc0078867099a0e2c01988810e7a1304213400f80120f1c12e857f094e231400b858d091e00ec044831b008a13341c5864b179a00cc42087d1009a2004016800f105e026433988c0809b056c56f404580120f1c12e857f00761334326841b0012231400b8bcd11ce22bc04c883d121a1f3201ec83d005a1ff201dc009179d00ce11683d50fa500c61e6842a805b) (ReplayFast.packedGroup 6 0x2400280190d12163442b89ad098210d407981948033003400c817f156d006600684e509c6138401e80790012151c2bb83c3071a0064070402b8012118c072868706d615fc30a851d047600ac1e582f5023e046c1748102802f0034004802500f2005c0338047084e10bc30782db066a1dec660804c808f019c006802500f2005c3c6829d0012215c023860f07c20b6c2bb838d066a1dec5bb89d90b1a138427189a910a2094c1b5885b041e1f2c0ab8ba9123a2052023c067001a009403c80170856002402384a905b601343bd4067801a009403c80170e1e011c24d810d084e10bc30783f4808f2ddc16d4017801a00240128013007a215c00b8047085d005e169829d0012186c30783e100ce0c8c414801710420f6c3fa406785a627643438685156e329c00b8036808f09f4212802505a60a74292800d0012004c01e88570856019c02387c5006e208440b87f502b20c8c00285910ee2041c40a4067801211cc5a184a5020a01362bf823a808f215c00680250856011c19182d3067609f4212829d0a4a00240098629007a005c0bf83fb156e017442883b907b213c421e82990ce20a2c2c7819a808f09f4212802505a600340048013007a215c4ec836b040a08ac0368067008e001400b817f156e071434484f110a2163421e884f05320df43e140058b0e013430a844105d203f400282f4809b0b7c660823a808f118c08f80dd09e100f600680250e1e0dac1988425085e183c144403780ea203c17e87f4802f18a414e8009002e0a2c14e8ba907b611ba00bc83517521f1a009c03d10ad003642e8013004a0034165836d04660262006c013004a1ab442d823306da215c01280130d5a216c006859505a20a741c280d30162056c3fd400d804a08cc08b8857009a20a41838673053a0e1432580170c5e034c338876311ca00341168122801b00941c2864b10ae08cc00b829d0ce21dbc490811705ae0b4401b842701f2277c1ee800d09d900de01283850c96215c1198017053a19c43b789210ec60b4416b8349022e20a4260803707e202440238565016d011e4728a2b0f261e1c3c78287050a2e8a01bc425004a0e141c682d705a20a74119805d07c6011c03780f908e200da07cc85701f215943fe8161100103e63c981610f1d01be10e85ff03e2071c037404787c609f411984f1002a057c30081c703ce011c1dc40d385ae0b441c2835d0ff602ec00a8027057e0e2c49180eb00661e42026c23306da08cc059830f002e0a7416b80d30636013418782d701a60a741c2864b002e18bc338876311ca03e4091cb6d084d03e62ca80b102b618bc32584c1045a02de05b8800809b1654317804d0ff5034e17d834881670c841b5409187e2064a01ac2d71561004e42e80130f95005e29f8384802700d400b801309ca005c01a8013079a215c35682c30b2a08b404880b3116203e2059c017019e00d4161885700261ab41168091016610f422780eb105e0c1433981a101a6156a06dc3f1006102ce1e688570aae16543148025166203e43fd88b1062e0136069804c81230b0c2ab8629110a113c3268bf48027215c16185950026109c04c83e5116210f44ba80ea8027215c35682c30b2a13041168a01012202cc06d82c30b2a031c00988b10999004e314843d089e03ac417801311e6254439f40b390ae1ab4260822d01220b0c2ca80b301b7206422788b1070902ce0128425144a215c063842b07c224b43fd831d06d5024650082c30aae18a44108885089e02ca01ac7cb002e1ab404884e50069024642b8025002e1ab401a84250662045c06d822d086a0b0c2ab862906d60bec04886710ede24840b4409184fa08b421e844f01d606ec4428143142100d6067802502760db41b581b105b5005e42e8091006a009442b80170f061e1c356879b02461e141628b7516620bcc3c4867306da2894212842707ca17bc59a855a82471e0c356879b02ae155c2ca8629146a0c5c56f812301a7123c05dc43d09e213ac1ee822d1245005e3e58025012200d442b8557002e1ab405d8131079a0b340628245157202e4069885a82631fd4410818105a604c406980cb084a17bc27740bb8636055c2ab85950c52096415d80c515be048c247843d09d608b40d3401790ae02440ab80250b2a00d431486ad0306062416683690666202400b80d30112032c0c3813301760f943fe85351001060e42b81570aae00942ca8629062e0aec56f8123091e10f42758425045a069c16681ad01a621e42218182834f208440c85e3089620520c4c0d10fe9060621e847303022142048c035004a0524048885c82d702e416c819d049e2ae20a4c7c50f060b340de4091806a02443c6414380c6057c1dc411783660daa048c02510ae052404886ad02860aec08b41438fea05ac40441178d5a155c31481590632045c2398143084e13ac272818590420fac4ea414388e61094116827d06620dac1b682fb059a0eac4108a171032018c22583b9102a057c508411786ba045c0a1881710f205ae2148a8a82870c640148085004e096c47d84ea822f0524212822d06620db41668817092e045a048c02503661caa01ac85d0f96215c01a818901221ab43cd8385159223ca048c857004a0244356816b0286031c06582d30ff5050e239802504fe20240a18185150e109411680cc82d70abc18d85570b2a)) (q (ReplayFast.packedGroup 6 0x26b442b85250e4a028426180130ce21d9446680af08aa1e12057cc3511c10286392852509262a8429f896c81271204217408980f61fec42b80890aae26b4002800d10a1022600b801d0f960b5c27e408383660c0203dc005145e005c00e806880eb12c43434069836603a2023c33316e900f62618a2e803b00f400e84c3008d019e3e78087102d019615e878c806b0a7401a401d800a00742ac4047945e001200ec017008e215c002801d145e192c314833516ea1dec2c68b770b32019457f89910eca04dc3c388d3055e2a8445840658f9608cc3bc404790ae007400287fb0c9614fc314815b0f1a0af44b3828e80870c841b4403f8f1e205403f82a319e5007600e803d8ab2001200ec01d148e005a00ec01d002e001442b803d0d6a182401f81570c960aec357886d08ba0e7201fc85b007e1abc3ed403f8c12213c22e808713760bcc25a8668807b001435a8017003a001442b803d034a15e402187fd1012117402684c90fea00fc45880c70ffe163418f81d68087215c0d280170a7e18a400e838b019e001415d8043001a011c018804d0b8221ac43c8399184e2212023c00510ae18a415d853f001a0c5400b806510a2117431e88b111da0a7a021c85b002e0cec15d81a5019e0c04033403d8ff6001442b8017003a216c29f803d109e117414c8043009a1f12021c017010e215c002801d0a7e00f4427845d0532204a01ec33b007a0c043e687c30992017c22e815b02120c2450b402f84460db200ec0050d6a01a40238017000a215c03a8089148e024c017801d009a208c041880e803b055c325853f0c52002c0c580c700f6165441b801d110e0f54215401d855e111c33889ab0eda007409c8355015e010a03dc18b0a7e18a403d8afe8113011c3e54083860612542ee407581a2005a034c0050d6a215c0028017008e01a406780750106022402688088113055c29f8629001a022402680938d5e228a044c2cd0a7e00c4044887912ce11d431e8311088e221436980bd07d22f7c3bf408987e201ba041c857071e0014264806510121fd4304818b0016031c0ab864b0a7e18a4041858d0856109c30783d50d06200426c844702420282041c53f0c52140c03dc16d0e7d019618a881300ca215a03ac017008e01a442d804d10b61f0c18a88570a7e00143e2892d05320c4c3ed8453088e163442887d119320c7c1ea8229077101be16683cd011205ac02e406582b623dc150806517b61bd437d88e314ea0ca451d806d824e0072034c0050d6a216c00b8047019e01a4026c3cd059a0132034c00510ae132403486090a7e18a40ad8813125a1f6c0c5816d0dd61bd439f8a3b11ee07a458740698992005c32588570a7e18a4002833b1026019c3e1873302ae062c42884531356083c1b54067802e0cec33b800510ae017c0338453088e0c243d08a0710a21634131406782b60cec058858d08a205743428479077101361b68a25044605aa023c005145e215c00b803905ae021c1198575125225cc0e7818702a60fc42fd858d0a7e192c4d28a12807b0b5c01ac33b06d100ae200842e8047107423440198106054200bc83b0d720012006c453010a124c470805a800b005c002800d0012009400c8b4306da264c10f8425084e10bc43483e0803300940068005002e00ac00c802310ad00ae272809306d9008e1b48335067606bc19188290e1e002442d835d00f20db44c9821f084a109c217860f07c231d429e8869087e1a0c1408afb10a1006600b8005001a0024012878d010e00642398b43094a13c41df84eb084a08b40c6803507cd00660128017001a1e34043800506d20cd442b800900261cdc19d882910b613f42c882f300f20db44c9821f084a109c217860f07c221a4341848f003221444008443076500662c88313148a10fa00bc025001a006419a87fb119e215c006802500320c8c41482410e1e056c002801706da13942128031040a017403680090026170417982dd14661bd421e88e509e22adc52e817e802f0094006885700320c8c19a88290e1e0bcc00480130992005c0118b43094a0764015800d004a0adc00c402b8b1a01e40048047028a2212011c017004a003400c83350992002403c8323105200ac3874017804a003403c80190e1e0014004878d06da0d3400b847316861294163806909e2033402e83bf07ce039c10283a1091610aa00bc025000a00341b6820f00320cd426480090026215c314807906460cec3878017006e01ec01187c31012163c5864023864620a4121879510b5006600283690049005e036878d004600343c68009002600940f08857000a00dc034843d05321fea002c00d0012009442b829d000a216c168801700320bcc1918829007a2d0c25281d90ff6011e1ed82a902fe10f408283b8807b0094006801900f2001419d82d70f1a0b2c1688009053a26b401e4019801a009400282d70f1a0b2c1688009053a27644d68079003200f60d780130a4a06ec0db86708033118c343836b0c1e049200bc00d004a001438782d705960b441a44005853a0034004802510ae005c1668031058a01e43c6803d000a0cec1918829003200ac5a1858d0afe08ec1df84f1087a11c409f8629086a0d8a015c857135a004c21a81bb0ce21dbc49082dd0ff5006600684a50031001600680250f1a276406c803100f21394212803d0056) (ReplayFast.packedGroup 6 0x217200ac83706ea04441a4400f801e1a8c00a4027810e0b3406283cd01b20db417f821b03c20cc405f80b8802b02243568014800b030416b8004802b00f404a8014803300f414e847709920304002c039114200140384015871a216c2ac84770032178c1ee80fd0b2601ca007c089004e1a8c356803d0ab2216c04a838d002a003c15883cd01b203b409f803d01fa064c0ab82230339003e01e885b012a0e3400a808d0032214424b863100761e4c3c1854b001d00ee01e80950032214424b80810076152c38b8852807700f442d8095071a1f2c00ac559057e005402940278d5a216c35184dd0112009c14e86bd02d1009e01e80190ab2042418d80a1092e0254046838d0c960d7407f8c35004e2384338854b00a61f443c180ef0aa61f142c683cd032600ec21740538ab20f74084801901220afc09b80f300a613b43df84aa81ff00f407e855907ba00643c28801035e1c5c2a587c3057e08cc00a819702a1028601e864b0ab200643c887ff10f20af4084817f0f9e152c0fc88bb061902562ac8078811b22dc59b40898ab2071a015c1990056004a00cc01901a2217401e8559003211dc1ae8089011a0254351816501421fec18b86ad004e269c0e284eb07a608b421283b9110a0174221814d0e8a2082050c5e307ba03f40998486812b025421c85e307ba03f43518015031e04ba04ac477012a129c0b3408d8ab2047a044c09906ba06c42f183dd08b22c7466b40198ab2006442e833301ba02340448099007a0f7407e8813001617042fc85ff002a289427684cb027d022602381050fb6022404c40198032217203ec1b9022d006601e88770ab202840d2854b02d2047c3fd86ad062e055400c879b01fe10e405e80cd08e2129c0b3884700fa221412d844f017722e43b2805a803300f40c08155062e152c00c88290d46090406c80bb1465060601e8155062e1ab42a581a500be285c21e86a302ca216c05dc43d07ba03f405d8acf007613ba0a8c193013e076200cc24d003102862ac87fb01421f2c351812a823f0264084c0fd023d02861ae8151062e028401386ad10b60f7408484ed09e21e0c3e284c108d610b43e8410986ba009c15f83dd021102860c087cf014202620c0c09902ff0afc1ee80150213042407984ed07721a8c13e4151836602640cf80e7057d01be01e82cd010e00bc0374013944a004c02e41058182041209ac0e9077104062bf81588173040405c813480330c8400c406780ce030c43c408d96ba2d54046815082d3302c51a878482cb09f422c84ea82730cd417680f1011f06341dc403d807a023c0df813901e3034c0788b1682730f84217817f038504c618a82b880e301c4053412981a6118c19d8686820b0ccc082408f807a04a442e809907ca059404783dd02b60604148412f88b2117a08fc3dd0852039c300408f87c205a41f2808e820b0b4406e811f025e04e4098403d807a156203ac0d306763304069833b031a01d204bc9770272001c1698105012e0802098c24b0262001a0ecc109077106de23981d5036d00a601482a517a22a420ebc2391051075613e849909d5043e17d810e8393213c07581c883a307e436887c6837f06fc42e86a90169073e16d8368839b041c1dc40b5801202d20dfc6a3037d07263808561128d0396072885a838f06c404c41bf870a0262022c1550abd001602280048147028c00240b796960012052c0b7014906f6619800482eb05d400241b789be00120bec17d000906c620f800480af015c00241ad8eae00120d5c40f0009027e04f800483530eb400241a788c200120b1c163000901ae03580048343085c002419b873600120cac2e50009064e0ee800482ef05dc002418d91b600120c4cabf0009061e0e6800483071ddc002418185ee00120bdc895000905ce566800482e30984002416d858200120b5cbff000905a6279800482cf33f400241658ac600120b0cc07000905761568004819303240024147828e00120adc35f000905665eb800482af27b40024151925e00120a2c9110009050e25c8004827f2e2c002413b98ee001209cc98b000904de62d8004826305cc002412f95460012093c9b9000904964aa8004824702dc5b4412195aa001208fca690009046e1538004821b02dc4b041098b2e0012083c59d000904160bd80048207059c00240fd8ade001207cc37b000903ce2d2800481e316bc00240e989ea0012073c5a7000903962b8800481c7168c00240e182e2001206ec6430009034e31d8004819b0ddc00240c18ae6001205ec641000902de27f8004811302243e540b58d4e216a059c28b101502c616182af0f0d02be097886a8117022c05a87dc80a31a8c0b2404985e601240d94005800a1a9c02840ab869a0db2050c4a714210226168823301c501ee19a885c80a301440b286a9000901463518004803b083c059401986d60bac0788a24802f0f54205842e80270fc42fd4005800a1abc009885d003a00142198a2e8027004c42e801d069e005a009c85d00f626b4002885701122a84050855700261ffc02d8159182d004e42b807b011202842ab8005003a005c38780130f1a1394161801904aa200435a840100a22022050c851000a007400b870f10ae004c3c6899518161f0c01e84e50e1e26541e6853f04aa02ac3e884bd068a0304205840101f9004e00284931542))) (q (q (ReplayFast.packedGroup 6 0x8b421280c9005621ac00e888480570874008c3e307ae01741dc80e90021008601e8019019e001442d87cd0292039c0c887cf017a11cc0ea806307720fac0be81db084e001c0af8912803f01a442d401985ae0062009c6ad007a1fd400287fd1012004c3e184c90316031c00e802d1001007601e80f5115d004e0d2823303f9000e01e80170c960034002801f00261e3400180150c5a0af400e85450ce21dbc49086f1025600ac010812900ae0742010c0210fb500ae1e6819b00fa1b440878836803b000c009800d003a216c0048ac50fb5005601e800d01b200144058361001203c4092812b026a2d0c2bd8158800700f400680130f1a001400b801f0c961c9401580030a8a00543fd862d00fe19c43b789210da233cc40780571045005601e802b0e4a004c3c68005033621dc405886d10460cfc3b789210da2012400a81ce800700f40158725001a004c3c68005002e007c32580af016600742a4862d00fe216c001867100121dbc411892119e500ae006801302522172009c6ad09ba001400981a502d2008a009c7cb10b62b14392885b001a005c07280130ff61374002801f005600dc409803d0c961524338876f12420dc43c64037807a001400f864b0a9200dc338401f807a0e2c4918033003d00de3b1885b0226075a015c7250466003400b84dd000a1e3c40a80eb005600fc37a88e3006e01e44314037862e137433b835d015a0dac1928a9b042a0b84030402b800a08cc04f8113105600f407583170c9601e443180ad0282218405e84a7006e1bd45488153005500de03c8a3910c500ae0d583b904fa109c21784ed0bd204ea009c03d0ff6216c26e800d002e001421480130f9a1e0c0b4833f0ede045c49086d106fe1f1a009c0e701ca051c0ca83e3023a004a010c80b008a21b200ec03d000a00343c680eb0a9600ac00e80b30c5a02ec0fc401d807a0034015878d000a02bc01080eb034a05a42a5812910ee202c02d814f0ede20dc378801d0a8500ae0cd88a30852045c01e854b0336202c002878d01d621dc02d876f12421b441bf8836804700f432581c90f19005e3538016803f03ac0258790802f00340284003807a216c004862d0c960014436879d0fb6152415e871d007a10a407380e5028e01ac2fd809f079e0f8c1ca801f0236072c16587b50416068c0fa8003009d003e3ed832d106d003635a803d0d52005c00680870055003642d8559002e00e400786a900ea066c069800501c60b7c34282f30ff60eac0068815040e1f12006c0d301c60b7c1d5868505e600140cd800d040e1f2a006c03d0c5a1edc1c587cd0e8a2424006843d088e1bd4430886311c60f5468a8328802f00f432585590d5201d40cd80d3000a216c071812705be005c3c6803109ca0fac24080410c5a019401187b7051e1dbc4908036808300f409380e30c9600143fe83b9095e0ef43ff81ad07221f0a00bc03d0ab21aa4069819b10b6038c34282f305be0014536864b0e4a1fec31683ab002e1edc50b867102aa30b43b78783124204b200bc03d01a6038c34282df024e01d400280e5046606b42fd83bd07d6005c40a8787101e234c2a48115102d005e01e862d05e6001400b878f11a606443c84017807a18b4179800500fe04f4096804111721d9419f83b9002e218a026c0d302b20f040b0400f853a003c264403985ae003a01bc6d10121008e16580198d7a216a007c03d000a216c07280e3024e08cc30083bd00b10016007802301e20224011800f000a0a2c353803d00e2008c17c838d059a021c23b8081001e04a40cd8009079a00c41b680ab040a094411580d703a6282407c80a6800b00f4325802301022534038800f0252066c00c803900f20a2c2a287fb062a001402b803b006e04c437d88b914ea1d94338844301ee1f4201dc03d0a8a205c11f87cf031600ea002c03d00e2008c23b8081001e00140944039801e02d4011c0710046291c00740238d6a00f40388023010e1aa4015c04d10b5008e0388053129a1ad401e800f0d52066c325807500721324011807308a6124c04288e10ce2152c42d87c5005608fc32c87d080e700f4007807503360c5443c88170f9e00ac26387448047003c03a88090fea1f0c091810d024e0664063801302b6008c213403990b600f407e800f01c60b5c01c823300ee24a2038c00f00e203c40398089866a0bb40474073807a003c038878d025202040d780f100e60a2c2a2808901b201e4046812b02d200f409580d90c9604a40cd80d3111e1dbc490805701220454092880115f61a0a048c7f703f21f1a046c03d0c96034c3ff83b900ca041c18682df0ede0b8c4164089801e01c405a4073807a192c00780710f1a04a404081af129a066c0048725016a216c2a2808900e60c32044c08100f206ea040c00f01e2060c0e68b4280e3003c0388189145d01c63c6803d00a6003c354807500e2139435a885b024e03f4015848108d20e3423d859280e300f400786a900ea014c0d78aa1129a0d7439286b510b6038c09380fd00e200ac24782f3071a11ec2c98469090210bc30b813b02a60204044817303f6205a044c1af0ffe05bc3fa408190e205c414040738ede1d9449088cd07fe05e2015c3d5001e038c07e802a80a7014c517407182d6003a029c0cd001e03f4071831f02c2326409a403b86821bbc19e400f801e) (ReplayFast.packedGroup 5 0x37400882d300160054000801105a60374006803d000e0abc0048013000200440d2801710a218ac0058005071603440018018801700240098011000e204c356803d0002002c2e082d30196216a00bc00105a6001404d8175046203541b64015801a208a009c0010022291c2ac4007800e00043e5807b0029001e00380118026000406e8011066a063466082ed07710046008885c802b2c1c000401380221ad41ae800104b20682008c6ad0c4e001400880b10045004642d87cb001f000416886bc801b0cd404b40098d4e216c351800103122172003c6ad007a000416987cb02f6038406e800510b603940c380b7028a001c04d8163049206a2001c22d07aa11b42758b1912922b6a000c03d001a001400b80030002021c037857b0012005400887db0576003a008c03d059a0db403780d9000a034c07881b7006204d4080851c801f00f43168009000a01e4166808710da009c4438083008622bc45d800e801301bc04c4001807a00340018017000a0e2c00880090bc20004264857b0026007c00e8033045a0f5423684311632187430983ef077205642bf802c803f001400680170006004400080130992208c0cd814300ae06dc0f1401d807a18b4002823f0032066c0948315036e00ec0c888630f9a110c0614019807a21b43ed888703160072009c03d09921ff440587f50f86062c00585c1005a200400c801c8003003400b80030022004c01e862d05ae028c00485e1000a0e2c49d836d06d208944c9821f05e6109404e842700aa082428e8869087a11cc07483b5076e0f9c21784ed0c36183c2478159038204841c08c6b0002037c05482650756007c26d803501f60a9440c80671926021439183fc803f00f431685450c9619c43b1876f1242097c00f8129010a00f46498870803f00f464988868027003400b8003002200244058013003306dc4a64013807a03c400282d7014606942f080cf071624ec03c836d07ce20044c9821f014a1094213842f00aa13b4434861708e6123c02687ff0382048463583f901be159c3914009800a02bc05980190c5a1324009801f10460024410401f807a062c00585c1003a00b444380091109004e42d80090fb500460068003002e13743568013000a00642648011062e007c40a87c500f22064225805f0695007e01e80130032132400880050f6e1f2c01e823f02320bbc0c5800b02aa1bd401488e300da2b9a008c03d003e0c6400280190f6e0e2c010802b102a20842148011006e1304116873d103100de41083f1006e206425b881708e60614275403788da0274085401181ce109c2fe827d084a0042015c03d0316002c2e0842704fa)) (q (ReplayFast.packedGroup 3 0xf14101857b016e29640de4015801a000400182c5013605d4239808b034e040c00d400f8d46003c04c4013807a0034002838b0066003c00183cd00020914162829502ee004c0558b32802700f40008003058a09141e6829301ba25c452c820306d900462e2815c801f00f40008003079a2dd419982c5048a0a4c06e800f0022004c52c819d04a212b44b8401381b6000a008c03d001a003c00183cd000209141628295000a0e2c0198011036a2cca008c03d0002000c1628245079a0a4c06e8971005e2962006c6af0006000403d8b748017000c0238000800f000406e800510da0cd45bb818d1982024c1dc40038002) (ReplayFast.packedGroup 2 0x25000200140018a4710b9000e01e8005001a00040018245058a1e3400483cd00160a540078007015201e4443844d19261c8c008814b10a100460048003079a000416280110025003e00681390001001601e8001000609141628005001e05b404380150d460f341b6806f0526))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446945 : (runProg 6 (evenMask 217) (s2446945,get4 s2446945 0) p2446945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h33 h64 h80 h95 h124 h125
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u33 Z3911 33)
  have u67 := (R u33 Z3913 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u60 := (R (R u33 Z4097 33) u124 124)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have good : Claims4 f s2446945 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z4026,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1158 71),(R Z2143 u34 34),(R Z2911 u128 128)⟩,⟨⟨Z453,Z4141,Z453,Z453⟩,Z1349,(R u101 Z2304 101),Z3203⟩,⟨(R Z650 u69 69),Z1507,(R (R Z2562 u34 34) u49 49),Z3572⟩,⟨Z913,(R Z1760 u97 97),(R u101 Z2732 101),Z3939⟩⟩,⟨⟨⟨Z161,Z4046,Z161,Z161⟩,Z1215,(R (R Z2194 u35 35) u41 41),(R u121 Z2944 121)⟩,⟨⟨Z486,Z4161,Z486,Z486⟩,Z1396,Z2365,(R (R Z3263 u95 95) u125 125)⟩,⟨Z705,Z1529,(R Z2616 u49 49),Z3696⟩,⟨(R Z968 u67 67),Z1857,Z2788,Z3960⟩⟩,⟨⟨⟨Z261,Z4071,Z261,Z261⟩,(R u57 Z1242 57),Z2225,(R u121 Z2980 121)⟩,⟨Z535,(R u60 Z1413 60),Z2382,Z3333⟩,⟨Z782,Z1545,Z2650,Z3776⟩,⟨Z1009,(R u101 Z1936 101),Z2806,Z3980⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4105,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1312,(R u60 Z2242 60),(R u121 Z3038 121)⟩,⟨(R Z594 u80 80),Z1447,Z2462,Z3439⟩,⟨Z894,(R u64 Z1616 64),(R u60 Z2667 60),Z3854⟩,⟨Z1067,Z2056,Z2859,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4030,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u71 Z1171 71),Z2156,(R u57 Z2922 57)⟩,⟨⟨Z469,Z4146,Z469,Z469⟩,Z1364,(R u101 Z2317 101),(R (R Z3208 u125 125) u128 128)⟩,⟨Z675,Z1511,(R (R Z2566 u34 34) u49 49),Z3578⟩,⟨Z922,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u101 Z2745 101),Z3944⟩⟩,⟨⟨⟨Z178,(R u33 Z4051 33),Z178,Z178⟩,Z1221,Z2207,(R u60 (R u57 Z2948 57) 60)⟩,⟨Z493,Z1400,Z2369,(R u64 (R u60 Z3270 60) 64)⟩,⟨(R u7 Z723 7),Z1533,Z2630,Z3712⟩,⟨Z992,Z1866,Z2793,Z3964⟩⟩,⟨⟨⟨Z290,Z4075,Z290,Z290⟩,(R u121 Z1270 121),Z2230,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R Z543 u67 67),Z1423,Z2411,Z3341⟩,⟨(R u65 Z851 65),Z1554,(R u60 Z2655 60),Z3784⟩,⟨Z1018,(R u101 Z1940 101),Z2834,Z3984⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4109,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1319,Z2253,(R u64 (R u60 Z3057 60) 64)⟩,⟨(R Z598 u80 80),(R (R Z1495 u95 95) u125 125),(R Z2482 u128 128),Z3469⟩,⟨Z901,(R (R (R Z1655 u80 80) u95 95) u128 128),Z2679,Z3861⟩,⟨Z1091,(R u121 Z2093 121),Z2888,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4035,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1193,Z2165,(R u121 Z2932 121)⟩,⟨⟨Z477,Z4151,Z477,Z477⟩,(R Z1388 u95 95),Z2341,(R u64 Z3220 64)⟩,⟨Z697,Z1515,Z2588,Z3610⟩,⟨Z948,(R (R Z1839 u34 34) u35 35),Z2766,Z3951⟩⟩,⟨⟨⟨Z183,Z4058,Z183,Z183⟩,Z1225,Z2217,(R u57 Z2952 57)⟩,⟨(R (R Z519 u3 3) u9 9),(R u60 Z1404 60),Z2374,(R u64 (R u60 Z3277 60) 64)⟩,⟨(R u71 Z746 71),Z1537,Z2642,Z3718⟩,⟨Z997,Z1870,Z2797,Z3971⟩⟩,⟨⟨⟨(R Z296 u69 69),(R u33 Z4085 33),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1277 121),Z2234,(R u57 Z3010 57)⟩,⟨Z555,Z1431,Z2418,Z3382⟩,⟨Z859,Z1560,Z2659,Z3792⟩,⟨Z1022,(R (R Z2035 u38 38) u39 39),Z2841,Z3991⟩⟩,⟨⟨⟨(R u65 Z415 65),Z4132,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1331,Z2260,(R u60 Z3076 60)⟩,⟨Z628,(R (R Z1499 u95 95) u125 125),(R (R Z2487 u80 80) u128 128),Z3515⟩,⟨Z905,Z1749,Z2686,Z3866⟩,⟨Z1122,(R u121 Z2106 121),Z2897,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4042,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1206,Z2169,(R u121 Z2937 121)⟩,⟨⟨Z481,Z4156,Z481,Z481⟩,(R Z1392 u95 95),Z2356,(R (R (R Z3259 u95 95) u125 125) u128 128)⟩,⟨(R Z701 u80 80),Z1519,Z2592,Z3652⟩,⟨Z961,Z1846,Z2781,Z3955⟩⟩,⟨⟨⟨Z187,Z4064,Z187,Z187⟩,Z1229,Z2221,(R u57 Z2956 57)⟩,⟨Z525,Z1408,Z2378,(R u64 (R u60 Z3283 60) 64)⟩,⟨Z762,Z1541,Z2646,Z3754⟩,⟨Z1004,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2802,Z3975⟩⟩,⟨⟨⟨(R u71 Z321 71),(R u33 Z4093 33),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1288,Z2238,(R u57 Z3014 57)⟩,⟨Z581,(R Z1442 u124 124),(R Z2430 u103 103),Z3427⟩,⟨Z879,Z1577,Z2663,Z3833⟩,⟨Z1054,Z2052,Z2850,Z3995⟩⟩,⟨⟨⟨(R u65 Z431 65),Z4136,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1338,(R Z2270 u124 124),(R u64 Z3162 64)⟩,⟨Z638,Z1503,(R u121 Z2525 121),Z3566⟩,⟨Z909,Z1753,(R Z2697 u124 124),Z3876⟩,⟨(R u7 Z1137 7),(R (R Z2138 u34 34) u41 41),(R Z2906 u128 128),Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4027,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1161 71),Z2144,(R u57 Z2914 57)⟩,⟨⟨Z456,Z4142,Z456,Z456⟩,Z1353,(R u101 Z2307 101),(R (R Z3205 u125 125) u128 128)⟩,⟨(R Z651 u69 69),Z1508,(R Z2563 u49 49),Z3574⟩,⟨Z914,(R Z1761 u97 97),(R u101 Z2736 101),Z3940⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4048,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,Z1217,(R Z2195 u35 35),(R (R u121 Z2945 121) u125 125)⟩,⟨⟨Z487,Z4163,Z487,Z487⟩,Z1397,Z2366,(R u64 (R u60 Z3265 60) 64)⟩,⟨(R u7 Z713 7),Z1530,(R (R Z2618 u35 35) u49 49),Z3707⟩,⟨(R Z969 u67 67),Z1859,Z2790,Z3961⟩⟩,⟨⟨⟨Z287,Z4072,Z287,Z287⟩,(R u57 Z1248 57),(R u60 Z2226 60),(R u121 Z2981 121)⟩,⟨Z538,(R u60 Z1414 60),Z2389,Z3335⟩,⟨(R u65 Z840 65),Z1546,Z2651,Z3780⟩,⟨Z1012,(R u101 Z1937 101),Z2811,Z3981⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4106,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1313,(R u60 Z2243 60),(R u121 Z3039 121)⟩,⟨(R Z595 u80 80),Z1469,Z2463,Z3452⟩,⟨Z895,Z1627,Z2674,Z3858⟩,⟨(R Z1070 u69 69),Z2057,Z2862,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4032,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1174 71),Z2158,(R u57 Z2925 57)⟩,⟨⟨Z470,Z4147,Z470,Z470⟩,Z1365,(R u101 Z2320 101),(R Z3209 u125 125)⟩,⟨Z685,Z1512,(R Z2567 u34 34),Z3579⟩,⟨Z926,(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z2748 u125 125),Z3945⟩⟩,⟨⟨⟨Z179,Z4053,Z179,Z179⟩,Z1222,Z2211,(R u60 (R u57 Z2949 57) 60)⟩,⟨Z499,(R u60 Z1401 60),Z2370,(R u64 (R u60 Z3271 60) 64)⟩,⟨(R u7 Z725 7),Z1534,Z2639,Z3713⟩,⟨Z994,Z1867,Z2794,Z3965⟩⟩,⟨⟨⟨Z291,Z4077,Z291,Z291⟩,(R u121 Z1271 121),(R u60 Z2231 60),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R Z544 u67 67),Z1425,Z2412,Z3351⟩,⟨(R u65 Z853 65),Z1555,(R u60 Z2656 60),Z3786⟩,⟨Z1019,(R u101 Z1941 101),Z2836,(R u33 Z3985 33)⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4110,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1325,Z2254,(R u64 (R u60 Z3058 60) 64)⟩,⟨Z599,(R (R Z1496 u95 95) u125 125),(R (R Z2484 u80 80) u128 128),Z3508⟩,⟨Z902,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2680,Z3862⟩,⟨Z1110,(R u121 Z2096 121),Z2889,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R u33 Z4036 33),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1194,Z2166,(R u121 Z2933 121)⟩,⟨⟨Z478,Z4152,Z478,Z478⟩,(R Z1389 u95 95),Z2342,(R u64 Z3221 64)⟩,⟨Z698,Z1516,Z2589,Z3613⟩,⟨Z950,(R (R Z1842 u34 34) u35 35),Z2768,Z3952⟩⟩,⟨⟨⟨Z184,Z4059,Z184,Z184⟩,Z1226,Z2218,(R u57 Z2953 57)⟩,⟨Z520,Z1405,Z2375,(R u64 Z3279 64)⟩,⟨(R u71 Z749 71),Z1538,Z2643,Z3721⟩,⟨Z1001,(R u101 Z1891 101),Z2798,Z3972⟩⟩,⟨⟨⟨(R Z298 u69 69),(R u33 Z4087 33),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1279 121),(R u60 Z2235 60),(R u57 Z3011 57)⟩,⟨Z569,Z1432,Z2420,Z3385⟩,⟨Z864,Z1564,Z2660,Z3823⟩,⟨Z1023,Z2048,Z2843,Z3992⟩⟩,⟨⟨⟨(R u65 Z418 65),Z4133,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1335,Z2262,(R u57 Z3112 57)⟩,⟨Z629,Z1500,(R u121 Z2516 121),Z3550⟩,⟨Z906,Z1750,Z2689,Z3873⟩,⟨Z1124,(R u121 Z2109 121),Z2898,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4043,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1210,Z2170,(R u121 Z2938 121)⟩,⟨⟨Z482,Z4157,Z482,Z482⟩,(R Z1393 u95 95),Z2358,(R (R (R Z3260 u95 95) u125 125) u128 128)⟩,⟨(R Z702 u80 80),Z1520,Z2593,Z3653⟩,⟨(R Z964 u67 67),Z1848,Z2783,Z3956⟩⟩,⟨⟨⟨(R Z188 u67 67),(R u33 Z4065 33),(R Z188 u67 67),(R Z188 u67 67)⟩,Z1231,Z2222,(R u121 Z2977 121)⟩,⟨Z526,(R u60 Z1409 60),Z2379,(R u64 Z3284 64)⟩,⟨Z770,Z1542,Z2647,Z3756⟩,⟨Z1005,(R u101 Z1932 101),Z2803,Z3976⟩⟩,⟨⟨⟨(R u71 Z330 71),(R u33 Z4095 33),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1309,(R u60 Z2239 60),(R u57 Z3015 57)⟩,⟨Z587,(R Z1444 u124 124),(R Z2434 u103 103),Z3432⟩,⟨Z882,Z1579,(R u60 Z2664 60),Z3835⟩,⟨Z1056,Z2053,(R Z2855 u103 103),Z3997⟩⟩,⟨⟨⟨Z436,Z4138,Z436,Z436⟩,Z1339,(R Z2272 u124 124),(R u64 Z3172 64)⟩,⟨(R Z646 u69 69),Z1504,(R u121 Z2529 121),Z3568⟩,⟨Z910,Z1754,(R Z2698 u124 124),Z3877⟩,⟨(R u7 Z1139 7),(R (R Z2139 u34 34) u41 41),(R Z2907 u128 128),(R u33 Z4020 33)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4028,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1165 71),Z2148,(R u57 Z2915 57)⟩,⟨⟨Z459,Z4143,Z459,Z459⟩,Z1358,(R u101 Z2311 101),(R (R Z3206 u125 125) u128 128)⟩,⟨Z652,Z1509,(R (R Z2564 u34 34) u49 49),Z3575⟩,⟨Z916,(R Z1763 u97 97),(R u101 Z2738 101),Z3942⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4049,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,Z1219,Z2203,Z2946⟩,⟨⟨Z488,Z4164,Z488,Z488⟩,(R u60 Z1398 60),Z2367,(R u64 Z3267 64)⟩,⟨(R u7 Z716 7),Z1531,(R Z2619 u35 35),Z3708⟩,⟨Z970,Z1863,Z2791,Z3962⟩⟩,⟨⟨⟨Z288,Z4073,Z288,Z288⟩,(R u121 Z1265 121),Z2227,(R u121 Z2982 121)⟩,⟨(R Z540 u67 67),Z1421,(R (R Z2406 u39 39) u45 45),Z3337⟩,⟨(R u65 Z843 65),Z1550,(R u60 Z2652 60),Z3782⟩,⟨Z1015,(R u101 Z1938 101),(R (R Z2830 u39 39) u53 53),Z3982⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4107,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1314,Z2250,(R u121 Z3040 121)⟩,⟨Z596,Z1470,Z2466,Z3458⟩,⟨Z897,Z1643,Z2676,Z3859⟩,⟨(R Z1072 u69 69),(R Z2059 u103 103),(R u64 Z2874 64),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4033,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1177 u95 95),Z2161,(R u57 (R (R Z2929 u41 41) u49 49) 57)⟩,⟨⟨Z472,Z4148,Z472,Z472⟩,Z1366,(R Z2325 u125 125),Z3211⟩,⟨Z688,Z1513,Z2583,Z3589⟩,⟨Z945,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2753,(R u33 Z3946 33)⟩⟩,⟨⟨⟨Z181,Z4056,Z181,Z181⟩,Z1223,Z2213,(R u60 (R u57 Z2950 57) 60)⟩,⟨Z503,Z1402,Z2371,(R u64 (R u60 Z3275 60) 64)⟩,⟨Z728,Z1535,Z2640,Z3715⟩,⟨Z995,Z1868,Z2795,(R u33 Z3966 33)⟩⟩,⟨⟨⟨Z293,Z4078,Z293,Z293⟩,(R u121 Z1274 121),Z2232,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R Z545 u67 67),Z1426,Z2414,Z3353⟩,⟨(R u65 Z854 65),Z1558,Z2657,Z3789⟩,⟨Z1020,Z1957,Z2837,Z3987⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4112,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1327,Z2256,(R u64 (R u60 Z3064 60) 64)⟩,⟨Z602,(R (R Z1497 u95 95) u125 125),(R (R Z2485 u80 80) u128 128),Z3509⟩,⟨Z903,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2683,Z3863⟩,⟨Z1113,(R u121 Z2100 121),Z2892,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4038,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1195,Z2167,(R u121 Z2934 121)⟩,⟨⟨Z479,Z4153,Z479,Z479⟩,(R Z1390 u95 95),Z2345,Z3237⟩,⟨(R Z699 u80 80),Z1517,Z2590,Z3616⟩,⟨Z952,(R Z1844 u34 34),Z2771,Z3953⟩⟩,⟨⟨⟨Z185,Z4061,Z185,Z185⟩,Z1227,Z2219,(R u57 Z2954 57)⟩,⟨Z522,Z1406,Z2376,(R u64 (R u60 Z3281 60) 64)⟩,⟨(R (R Z754 u80 80) u95 95),Z1539,Z2644,Z3722⟩,⟨Z1002,(R u101 Z1892 101),Z2799,Z3973⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u33 Z4089 33),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u121 Z1280 121),Z2236,(R u57 Z3012 57)⟩,⟨Z570,Z1434,Z2424,Z3386⟩,⟨Z875,Z1565,(R u60 Z2661 60),Z3824⟩,⟨Z1051,Z2049,Z2845,Z3993⟩⟩,⟨⟨⟨(R u65 Z421 65),Z4134,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1336,Z2264,(R u57 Z3118 57)⟩,⟨Z631,Z1501,(R u121 Z2519 121),Z3563⟩,⟨Z907,Z1751,Z2692,Z3874⟩,⟨Z1125,(R Z2112 u97 97),Z2901,Z4017⟩⟩⟩,⟨⟨⟨⟨Z87,Z4044,Z87,Z87⟩,Z1212,(R (R Z2191 u35 35) u41 41),(R u121 Z2942 121)⟩,⟨⟨Z483,Z4158,Z483,Z483⟩,Z1394,Z2359,(R (R (R Z3261 u95 95) u125 125) u128 128)⟩,⟨Z703,Z1527,Z2594,Z3656⟩,⟨(R Z966 u67 67),Z1849,Z2784,Z3958⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4067,(R Z189 u67 67),(R Z189 u67 67)⟩,Z1235,Z2223,(R u121 Z2978 121)⟩,⟨Z529,(R u60 Z1410 60),Z2380,Z3318⟩,⟨Z771,Z1543,Z2648,Z3763⟩,⟨Z1006,(R u101 Z1933 101),Z2804,Z3978⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u33 Z4099 33),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1310,(R u60 Z2240 60),(R u121 Z3036 121)⟩,⟨Z588,(R Z1445 u124 124),Z2435,Z3433⟩,⟨Z891,Z1606,(R u60 Z2665 60),Z3839⟩,⟨Z1058,Z2054,(R Z2856 u103 103),Z3998⟩⟩,⟨⟨⟨Z440,Z4139,Z440,Z440⟩,Z1340,(R Z2273 u124 124),(R u64 Z3173 64)⟩,⟨(R Z647 u69 69),Z1505,(R u121 Z2532 121),Z3569⟩,⟨Z911,Z1755,(R Z2699 u124 124),Z3881⟩,⟨(R u7 Z1146 7),(R Z2140 u41 41),(R Z2909 u128 128),Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4029,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u71 Z1167 71),Z2150,(R u57 Z2918 57)⟩,⟨⟨Z467,Z4145,Z467,Z467⟩,Z1363,(R u101 Z2313 101),(R (R Z3207 u125 125) u128 128)⟩,⟨Z673,Z1510,(R (R Z2565 u34 34) u49 49),Z3577⟩,⟨Z917,Z1799,(R u101 Z2742 101),Z3943⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4050,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,Z1220,Z2205,(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z491,Z4167,Z491,Z491⟩,Z1399,Z2368,(R u64 (R u60 Z3269 60) 64)⟩,⟨(R u7 Z722 7),Z1532,Z2627,Z3710⟩,⟨Z973,Z1865,Z2792,Z3963⟩⟩,⟨⟨⟨Z289,Z4074,Z289,Z289⟩,(R u121 Z1268 121),(R u60 Z2229 60),Z2999⟩,⟨(R Z541 u67 67),Z1422,Z2409,Z3339⟩,⟨(R u65 Z849 65),Z1551,Z2654,Z3783⟩,⟨Z1016,(R u101 Z1939 101),Z2833,Z3983⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4108,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1315,Z2251,(R u121 Z3041 121)⟩,⟨(R Z597 u80 80),Z1481,Z2472,Z3465⟩,⟨Z899,(R (R Z1653 u80 80) u95 95),Z2677,Z3860⟩,⟨Z1076,(R Z2060 u103 103),Z2886,(R u33 Z4003 33)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4034,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1182,Z2164,(R u121 Z2930 121)⟩,⟨⟨Z476,Z4149,Z476,Z476⟩,Z1381,Z2329,(R u64 Z3215 64)⟩,⟨Z696,Z1514,Z2586,Z3596⟩,⟨Z947,Z1818,Z2764,Z3948⟩⟩,⟨⟨⟨Z182,Z4057,Z182,Z182⟩,Z1224,Z2214,(R u57 Z2951 57)⟩,⟨Z512,(R u60 Z1403 60),Z2372,(R u64 (R u60 Z3276 60) 64)⟩,⟨(R u71 Z742 71),Z1536,Z2641,Z3716⟩,⟨Z996,Z1869,Z2796,Z3968⟩⟩,⟨⟨⟨(R Z295 u69 69),(R u33 Z4079 33),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u121 Z1276 121),(R u60 Z2233 60),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z546,Z1428,Z2415,Z3359⟩,⟨(R u65 Z856 65),Z1559,(R u60 Z2658 60),Z3791⟩,⟨Z1021,Z2011,Z2839,Z3990⟩⟩,⟨⟨⟨(R Z386 u80 80),Z4113,(R Z386 u80 80),(R Z386 u80 80)⟩,Z1328,Z2258,(R u64 (R u60 Z3069 60) 64)⟩,⟨Z626,(R Z1498 u125 125),(R (R Z2486 u80 80) u128 128),Z3512⟩,⟨Z904,(R (R Z1658 u80 80) u128 128),Z2685,Z3864⟩,⟨Z1120,(R u121 Z2102 121),Z2895,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4041,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1200,Z2168,(R u121 Z2936 121)⟩,⟨⟨Z480,Z4154,Z480,Z480⟩,Z1391,Z2348,(R (R Z3258 u125 125) u128 128)⟩,⟨(R Z700 u80 80),Z1518,Z2591,Z3620⟩,⟨Z958,Z1845,Z2780,Z3954⟩⟩,⟨⟨⟨Z186,Z4063,Z186,Z186⟩,Z1228,Z2220,(R u57 Z2955 57)⟩,⟨Z523,(R u60 Z1407 60),Z2377,(R u64 (R u60 Z3282 60) 64)⟩,⟨Z759,Z1540,Z2645,Z3724⟩,⟨Z1003,(R u101 Z1901 101),Z2801,Z3974⟩⟩,⟨⟨⟨(R u71 Z320 71),(R u33 Z4091 33),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1282,(R u60 Z2237 60),(R u57 Z3013 57)⟩,⟨Z572,Z1437,Z2427,Z3388⟩,⟨Z877,Z1566,(R u60 Z2662 60),Z3830⟩,⟨Z1053,Z2051,Z2847,Z3994⟩⟩,⟨⟨⟨(R u65 Z424 65),Z4135,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1337,Z2267,Z3158⟩,⟨Z635,Z1502,(R u121 Z2523 121),Z3564⟩,⟨Z908,Z1752,(R Z2695 u124 124),Z3875⟩,⟨Z1127,Z2117,Z2904,Z4018⟩⟩⟩,⟨⟨⟨⟨Z141,Z4045,Z141,Z141⟩,Z1213,(R Z2193 u41 41),(R u121 Z2943 121)⟩,⟨⟨Z484,Z4160,Z484,Z484⟩,Z1395,Z2361,(R (R Z3262 u95 95) u128 128)⟩,⟨(R Z704 u80 80),Z1528,(R (R Z2615 u35 35) u49 49),Z3658⟩,⟨(R Z967 u67 67),Z1852,Z2786,Z3959⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4070,(R Z190 u67 67),(R Z190 u67 67)⟩,(R u57 Z1239 57),Z2224,(R u121 Z2979 121)⟩,⟨Z531,(R u60 Z1412 60),Z2381,Z3331⟩,⟨Z777,Z1544,(R u60 Z2649 60),Z3775⟩,⟨Z1008,(R u101 Z1934 101),Z2805,Z3979⟩⟩,⟨⟨⟨Z334,(R u33 Z4101 33),Z334,Z334⟩,Z1311,Z2241,(R u121 Z3037 121)⟩,⟨(R Z593 u80 80),(R Z1446 u124 124),Z2439,Z3437⟩,⟨Z892,(R u64 Z1610 64),Z2666,Z3840⟩,⟨Z1060,Z2055,(R Z2858 u103 103),Z3999⟩⟩,⟨⟨⟨Z452,Z4140,Z452,Z452⟩,Z1341,(R Z2274 u124 124),Z3183⟩,⟨(R Z649 u69 69),Z1506,Z2541,Z3570⟩,⟨Z912,Z1758,(R u101 Z2729 101),Z3883⟩,⟨(R u7 Z1148 7),(R (R Z2141 u34 34) u41 41),(R Z2910 u128 128),Z4025⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446945 ok2446945)
