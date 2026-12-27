import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2320383 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 109961632350236) (lf 286739) (lf 286739)) (lf 1107989974220161190) (lf 123709622509721) (lf 141304224653501)) (node (node (lf 117108525703317) (lf 116560447045686) (lf 117108525703317) (lf 117108525703317)) (lf 139100905906333) (lf 1843297) (lf 3277077)) (node (node (lf 12819095703) (lf 14362001487) (lf 12819095703) (lf 12819095703)) (lf 44535120453701) (lf 8255299691) (lf 3424599)) (node (lf 59926672416805) (lf 8265082710607389065360) (lf 1007667) (lf 3441023))) (node (node (node (lf 40134926016521) (lf 13087604776) (lf 40134926016521) (lf 40134926016521)) (lf 4362510361) (lf 6376104027) (lf 141304358985967)) (node (node (lf 963870386419851398) (lf 126456320278586) (lf 963870386419851398) (lf 963870386419851398)) (lf 69823216672799) (lf 6913040483) (lf 3211559)) (node (node (lf 123705863954585) (lf 131955757547606) (lf 123705863954585) (lf 123705863954585)) (lf 972888033719779464) (lf 68727060930637) (lf 3391845)) (node (lf 11745452199) (lf 12544200349672429731908) (lf 8523800679) (lf 1597575))) (node (node (node (lf 1302673) (lf 13087637548) (lf 1302673) (lf 1302673)) (lf 94905178124558541550600218) (lf 51133398294557) (lf 141304358904033)) (node (node (lf 32437673631771) (lf 17046683712) (lf 32437673631771) (lf 32437673631771)) (lf 11806208975238779502624) (lf 1876164) (lf 3440961)) (node (node (lf 55528088969221) (lf 136354877866086) (lf 55528088969221) (lf 55528088969221)) (lf 6241755205) (lf 69826438324327) (lf 3342703)) (node (lf 62126769446929) (lf 103367511405016791359471638) (lf 2039929) (lf 16912449543))) (node (node (node (lf 11879587985) (lf 109963242962996) (lf 11879587985) (lf 11879587985)) (lf 35738221977629) (lf 9298167940976811278492) (lf 3514795)) (node (node (lf 85837127663781805736230924) (lf 16643981379) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 97926681079912863791333380) (lf 66528037642343) (lf 3260747)) (node (lf 11812544678) (lf 1958095) (lf 13577312605488242360368) (lf 3449251)) (node (lf 12550840499) (lf 53332287348761) (lf 8523833403) (lf 117657945423896)))) (node (node (node (node (lf 1409392645) (lf 125354795368476) (lf 1409392645) (lf 1409392645)) (lf 9076653868811560468630) (lf 123709622493385) (lf 1153060609606779068)) (node (node (lf 1237015) (lf 126456051843126) (lf 1237015) (lf 1237015)) (lf 1564735) (lf 12986944728738600517664) (lf 3424537)) (node (node (lf 53330676293663) (lf 17046683727) (lf 53330676293663) (lf 53330676293663)) (lf 44535120437257) (lf 16040960235) (lf 3195229)) (node (lf 90671650296583557193433100) (lf 6107603027) (lf 2056439) (lf 10200743943))) (node (node (node (lf 110511187435657) (lf 117659019165736) (lf 110511187435657) (lf 110511187435657)) (lf 8120606745) (lf 8255168603) (lf 140203773386943)) (node (node (lf 2214797333) (lf 1597504) (lf 2214797333) (lf 2214797333)) (lf 140200551866527) (lf 6913024035) (lf 3195179)) (node (node (lf 1008894837821505680) (lf 125359358771296) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 12175328519692063703106) (lf 59930162339885) (lf 3539301)) (node (lf 16040583343) (lf 12544200349672429617172) (lf 7986798647) (lf 1695879))) (node (node (node (lf 1433759) (lf 123156845821996) (lf 1433759) (lf 1433759)) (lf 9224227823600260169882) (lf 53332555767837) (lf 1157564759124410592)) (node (node (lf 10404368998033204142098) (lf 1695939) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 811075) (lf 108203214782563847118798886) (lf 3547567)) (node (node (lf 1368103) (lf 138554572243056) (lf 1368103) (lf 1368103)) (lf 14832771277) (lf 110621361578709332567638062) (lf 3457393)) (node (lf 97318390276241) (lf 8191327264458147414166) (lf 140754200477912) (lf 85772107743256))) (node (node (node (lf 3422724115) (lf 125356405981236) (lf 3422724115) (lf 3422724115)) (lf 68723839311901) (lf 69825498701915) (lf 3293449)) (node (node (lf 2214846491) (lf 17046683715) (lf 2214846491) (lf 2214846491)) (lf 1026932878649893058) (lf 66527500754985) (lf 3211601)) (node (lf 1400875) (lf 62128917192781) (lf 141303419347153) (lf 3187075)) (node (lf 11363464594523139899412) (lf 53332287332377) (lf 16980598971) (lf 131951596797976)))) (node (node (node (node (lf 188423) (lf 138548935098396) (lf 188423) (lf 188423)) (lf 8120623157) (lf 119311307448473) (lf 69827243663423)) (node (node (lf 47832447049751) (lf 139650191573046) (lf 47832447049751) (lf 47832447049751)) (lf 69823350956091) (lf 123710025212113) (lf 3277083)) (node (node (lf 53328528777233) (lf 126458065109076) (lf 53328528777233) (lf 53328528777233)) (lf 99135754527527676485877768) (lf 68727060930667) (lf 3375457)) (node (lf 130304812916909) (lf 6107586579) (lf 2056371) (lf 11275395112))) (node (node (node (lf 24740957921293) (lf 131952670539816) (lf 24740957921293) (lf 24740957921293)) (lf 8120508441) (lf 14967087323) (lf 9445881521099197104318)) (node (node (lf 119307817394327) (lf 14227767360) (lf 119307817394327) (lf 119307817394327)) (lf 1144019321196232862) (lf 59930162274341) (lf 3473717)) (node (node (lf 3422871587) (lf 138553498501216) (lf 3422871587) (lf 3422871587)) (lf 1794243) (lf 132507057823917) (lf 3457383)) (node (lf 35737416605737) (lf 990910679573217476) (lf 16712130775) (lf 14362402902))) (node (node (node (lf 3288473609) (lf 136350985551916) (lf 3288473609) (lf 3288473609)) (lf 35738222026781) (lf 68725718556701) (lf 3227907)) (node (node (lf 1286173) (lf 14362894422) (lf 1286173) (lf 1286173)) (lf 1613893) (lf 135255904018630) (lf 3375433)) (node (node (lf 127005338443943) (lf 139654889193596) (lf 127005338443943) (lf 127005338443943)) (lf 15906611405) (lf 9372026984762365821102) (lf 3359091)) (node (lf 1466419) (lf 9076798001593970114710) (lf 17181909208) (lf 100065759117336))) (node (node (node (lf 46731190509587) (lf 138550545711156) (lf 46731190509587) (lf 46731190509587)) (lf 103916399665325) (lf 69825498701855) (lf 3162383)) (node (node (lf 6375596059) (lf 123158724870216) (lf 6375596059) (lf 6375596059)) (lf 98530627489893313900199942) (lf 62129454227497) (lf 3375445)) (node (lf 58827831877675) (lf 62128917192721) (lf 1153054011731607728) (lf 3416479)) (node (lf 103366241173652) (lf 66526963769417) (lf 2072701) (lf 92369446043676)))) (node (node (node (node (lf 1237127) (lf 100066832859176) (lf 1237127) (lf 1237127)) (lf 3691323417) (lf 136904298930329) (lf 14093884496544902529086)) (node (node (lf 118208171548823) (lf 109963645616186) (lf 118208171548823) (lf 118208171548823)) (lf 69823350956079) (lf 9445746397716005191888) (lf 3522845)) (node (node (lf 53330676293649) (lf 139652204838996) (lf 53330676293649) (lf 53330676293649)) (lf 119311039013001) (lf 68726792478765) (lf 3490145)) (node (lf 7449468967) (lf 14698602707) (lf 8523817079) (lf 12214919222))) (node (node (node (lf 9887797121270329483268) (lf 98967589650476) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 67624193450011) (lf 53332555817045) (lf 141304359002353)) (node (node (lf 972861642219094152) (lf 15435874368) (lf 972861642219094152) (lf 972861642219094152)) (lf 4362592289) (lf 13134568224772871192612) (lf 3522875)) (node (node (lf 55528894275619) (lf 136354743648356) (lf 55528894275619) (lf 55528894275619)) (lf 5436448837) (lf 69826572574827) (lf 3211631)) (node (lf 62125695672337) (lf 990910679573102740) (lf 17114783927) (lf 15436144742))) (node (node (node (lf 82209907429036952849055752) (lf 102266661453876) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 33539064438813) (lf 139103053766869) (lf 3326211)) (node (node (lf 51131384602653) (lf 15435874371) (lf 51131384602653) (lf 51131384602653)) (lf 55530236715013) (lf 62129454243941) (lf 3490121)) (node (lf 1384489) (lf 909391) (lf 62129856913457) (lf 3252619)) (node (lf 3691405331) (lf 66526426882133) (lf 8389615707) (lf 13087473688))) (node (node (node (lf 46732801187861) (lf 12214362166) (lf 46732801187861) (lf 46732801187861)) (lf 139100906021021) (lf 140202833862871) (lf 3293455)) (node (node (lf 10805829783) (lf 136352864600136) (lf 10805829783) (lf 10805829783)) (lf 7896134315035445444742) (lf 66528037642313) (lf 3490133)) (node (lf 26941055131685) (lf 132506252353737) (lf 974931) (lf 3539325)) (node (lf 4228309015) (lf 119311441764553) (lf 14020088513050138345532) (lf 102265050841116))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 116558702215196) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1107989974220161174) (lf 136903762043081) (lf 141304224522429)) (node (node (lf 117110136316053) (lf 117659958689846) (lf 117110136316053) (lf 117110136316053)) (lf 1135011022429913260) (lf 53332690018337) (lf 3211543)) (node (node (lf 14966841503) (lf 15435874383) (lf 14966841503) (lf 14966841503)) (lf 48933166964805) (lf 7449960491) (lf 3490135)) (node (lf 59926672416781) (lf 8855446076609906966672) (lf 811091) (lf 3473791))) (node (node (node (lf 79790579942186610048679940) (lf 109962437656616) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8120705077) (lf 6241869907) (lf 141304358985919)) (node (node (lf 1253401) (lf 136351925076026) (lf 1253401) (lf 1253401)) (lf 105015911309487) (lf 7181475939) (lf 3227943)) (node (node (lf 88521223381137) (lf 136353804124246) (lf 88521223381137) (lf 88521223381137)) (lf 972891882211819656) (lf 68727060930605) (lf 3424613)) (node (lf 16040452267) (lf 12544200349672429731860) (lf 8523800663) (lf 13422362631))) (node (node (node (lf 1433745) (lf 109962706092076) (lf 1433745) (lf 1433745)) (lf 94905178115550791936065562) (lf 68725718605853) (lf 141304224751857)) (node (node (lf 32437539397651) (lf 13422362691) (lf 32437539397651) (lf 32437539397651)) (lf 565315) (lf 15839568068) (lf 3473729)) (node (node (lf 55528894341157) (lf 138553901154406) (lf 55528894341157) (lf 55528894341157)) (lf 5167947789) (lf 69826438324271) (lf 3375473)) (node (lf 91882494582086001678942224) (lf 103367511432038939215052822) (lf 8121032793) (lf 16912539772))) (node (node (node (lf 14027202705) (lf 116560312827956) (lf 14027202705) (lf 14027202705)) (lf 68723839311925) (lf 9298154428528259072156) (lf 3547567)) (node (node (lf 121506572230805) (lf 16644595832) (lf 121506572230805) (lf 121506572230805)) (lf 117111747322053) (lf 62129454243913) (lf 3342667)) (node (lf 11342758024) (lf 1712209) (lf 13577312604388730732592) (lf 3473785)) (node (lf 12550856883) (lf 66526426882121) (lf 8255135803) (lf 123155503644696)))) (node (node (node (node (lf 2483200005) (lf 126454307012636) (lf 2483200005) (lf 2483200005)) (lf 4362526773) (lf 136904298930389) (lf 1139548160517701820)) (node (node (lf 47830836387863) (lf 131953610063926) (lf 47830836387863) (lf 47830836387863)) (lf 35738356244535) (lf 12986944728738332016672) (lf 3473689)) (node (node (lf 35736342732825) (lf 117661971955796) (lf 35736342732825) (lf 35736342732825)) (lf 48933703852041) (lf 16040943787) (lf 3277149)) (node (lf 90673421238059478307651620) (lf 5704933395) (lf 2023635) (lf 10201653272))) (node (node (node (lf 110512261177481) (lf 123156577386536) (lf 110512261177481) (lf 110512261177481)) (lf 4362412057) (lf 6376087579) (lf 9445881521099734106334)) (node (node (lf 1677893641) (lf 13422362688) (lf 1677893641) (lf 1677893641)) (lf 140200551833775) (lf 1876069) (lf 3522861)) (node (node (lf 2617548835) (lf 126458870415456) (lf 2617548835) (lf 2617548835)) (lf 1679555) (lf 68726792233005) (lf 3359079)) (node (lf 1450033) (lf 121510599237781) (lf 7986667575) (lf 14227767303))) (node (node (node (lf 927837191354318982) (lf 125355869110316) (lf 927837191354318982) (lf 927837191354318982)) (lf 1548349) (lf 68725987057741) (lf 1157564759124345056)) (node (node (lf 10404369013426501148690) (lf 14227767363) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1614019) (lf 108203214755541699262988326) (lf 3227973)) (node (node (lf 56628003282983) (lf 139654083887216) (lf 56628003282983) (lf 56628003282983)) (lf 15906513101) (lf 110621361574202983892762670) (lf 3482023)) (node (lf 132503030833321) (lf 9076798002144061571222) (lf 17181909238) (lf 92369177608216))) (node (node (node (lf 5570207763) (lf 126455917625396) (lf 5570207763) (lf 5570207763)) (lf 68723570810925) (lf 53332690034719) (lf 3326217)) (node (node (lf 2214846487) (lf 17047249022) (lf 2214846487) (lf 2214846487)) (lf 1026937276964839618) (lf 57731273269289) (lf 3244369)) (node (lf 32438747504683) (lf 62128917192777) (lf 141303419347121) (lf 3219847)) (node (lf 12617949362) (lf 66526426865737) (lf 17114816699) (lf 136349643374616)))) (node (node (node (node (lf 319495) (lf 139648446742556) (lf 319495) (lf 319495)) (lf 4362526761) (lf 136903762026649) (lf 69826975227967)) (node (node (lf 84022336846697872777953286) (lf 12482773050) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35738356211759) (lf 141302345490653) (lf 3326235)) (node (node (lf 53330676293661) (lf 131955623329876) (lf 53330676293661) (lf 53330676293661)) (lf 99135754527527676485861384) (lf 62129722712109) (lf 3408225)) (node (lf 7449485359) (lf 102157552558725185994768402) (lf 1728691) (lf 11543830572))) (node (node (node (lf 24740957888517) (lf 136350717116456) (lf 24740957888517) (lf 24740957888517)) (lf 11511308763640348606488) (lf 14832853147) (lf 9445881518900173848766)) (node (node (lf 119307280507017) (lf 14362001472) (lf 119307280507017) (lf 119307280507017)) (lf 4362592317) (lf 13134568226422340206660) (lf 3211577)) (node (node (lf 87650737709102135901454371) (lf 139653010145376) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1925315) (lf 9298226494919463764140) (lf 3506535)) (node (lf 62125695672361) (lf 990910679573217428) (lf 16712130743) (lf 15033491552))) (node (node (node (lf 5435957257) (lf 138550008840236) (lf 5435957257) (lf 5435957257)) (lf 68723839311931) (lf 68725718491165) (lf 3252619)) (node (node (lf 18143888236565) (lf 15033983072) (lf 18143888236565) (lf 18143888236565)) (lf 46734412161093) (lf 135255904018598) (lf 3408201)) (node (lf 127005875314855) (lf 663631) (lf 9372022478413690945710) (lf 3391859)) (node (lf 3959857203) (lf 1777753) (lf 2056315) (lf 102264782405656))) (node (node (node (lf 46731190542357) (lf 139650057355316) (lf 46731190542357) (lf 46731190542357)) (lf 103916399665309) (lf 69825364451415) (lf 3211535)) (node (node (lf 4228112407) (lf 125357748158536) (lf 4228112407) (lf 4228112407)) (lf 98531217785703672605851654) (lf 66527500738633) (lf 3391829)) (node (lf 10994736881380318601250) (lf 101553310987325458780586000) (lf 1153054011597390000) (lf 3441021)) (node (lf 12617949332) (lf 53332287234073) (lf 1711436586065690716) (lf 94568469331996)))) (node (node (node (node (lf 1368199) (lf 102265856147496) (lf 1368199) (lf 1368199)) (lf 8120623145) (lf 136903761928345) (lf 14093884496544902398014)) (node (node (lf 118209782161559) (lf 13893058618) (lf 118209782161559) (lf 118209782161559)) (lf 69823350956063) (lf 8302034753247350751392) (lf 3178785)) (node (node (lf 87045020344130017658339344) (lf 123159664394326) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 972891882211819716) (lf 68727060930661) (lf 3514795)) (node (lf 7449600047) (lf 981902380739748034) (lf 8121147495) (lf 12483354682))) (node (node (node (lf 253969) (lf 100067101294636) (lf 253969) (lf 253969)) (lf 94902964506261946789871642) (lf 68725987057755) (lf 141304359002337)) (node (node (lf 972865490711134344) (lf 16107044928) (lf 972865490711134344) (lf 972865490711134344)) (lf 4362575921) (lf 13134568226422339960868) (lf 3350935)) (node (node (lf 29140078370853) (lf 138553766936676) (lf 29140078370853) (lf 29140078370853)) (lf 6241787981) (lf 69826572574823) (lf 3244399)) (node (lf 35737416572945) (lf 1761367) (lf 16577781975) (lf 16107233392))) (node (node (node (lf 10805715081) (lf 12080119860) (lf 10805715081) (lf 10805715081)) (lf 68723570860077) (lf 139103322218709) (lf 3350935)) (node (node (lf 85835946946058649289785356) (lf 15436636262) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 55531042086981) (lf 66527500755045) (lf 3162443)) (node (lf 57727649128487) (lf 1712335) (lf 62129856716849) (lf 3375481)) (node (lf 3959840803) (lf 48934106603545) (lf 8389615675) (lf 109961363914776))) (node (node (node (lf 83417800140907063963435012) (lf 13087719478) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 103915996946589) (lf 140202833862815) (lf 3326223)) (node (node (lf 12819112095) (lf 138551887888456) (lf 12819112095) (lf 12819112095)) (lf 8486430125394151096454) (lf 62129453998121) (lf 3539285)) (node (lf 33538124898341) (lf 123709085524113) (lf 974899) (lf 3359103)) (node (lf 3691307031) (lf 136903762043093) (lf 14020088513050138345532) (lf 10469507100))))) (node (node (node (node (node (lf 1589382) (lf 117658213859356) (lf 1589382) (lf 1589382)) (lf 1107986125593821334) (lf 119311441666201) (lf 1153060609606910172)) (node (node (lf 117110136348821) (lf 123157516910646) (lf 117110136348821) (lf 117110136348821)) (lf 1135011022429847708) (lf 53332555735073) (lf 3277079)) (node (node (lf 8191210140627843104918) (lf 16643981391) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 40136939708425) (lf 7181459499) (lf 3359067)) (node (lf 59927477723173) (lf 1728595) (lf 679987) (lf 3506559))) (node (node (node (lf 79791760605864921497911300) (lf 11274936360) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3557105689) (lf 8255152219) (lf 141304358887615)) (node (node (lf 1677910037) (lf 138550948364346) (lf 1677910037) (lf 1677910037)) (lf 105015911309471) (lf 6778806307) (lf 3309863)) (node (node (lf 123705863938201) (lf 138552827412566) (lf 123705863938201) (lf 123705863938201)) (lf 972891882211803272) (lf 68726792429645) (lf 3457381)) (node (lf 12819226791) (lf 12544182333624451366932) (lf 8523800631) (lf 13422878792))) (node (node (node (lf 1302663) (lf 116559775957036) (lf 1302663) (lf 1302663)) (lf 9224227824150620029098) (lf 53332555767885) (lf 141304224751841)) (node (node (lf 50031738724379) (lf 13423370312) (lf 50031738724379) (lf 50031738724379)) (lf 581699) (lf 1892455) (lf 3506497)) (node (node (lf 55528357404677) (lf 139653412798566) (lf 55528357404677) (lf 55528357404677)) (lf 100344827939109294114897932) (lf 69826438291503) (lf 3408241)) (node (lf 97318524526761) (lf 119311441748167) (lf 1693419988264484952) (lf 17046683655))) (node (node (node (lf 1543675923) (lf 117659824472116) (lf 1543675923) (lf 1543675923)) (lf 35738221912093) (lf 1826911) (lf 3178761)) (node (node (lf 121508719730843) (lf 16912449603) (lf 121508719730843) (lf 121508719730843)) (lf 125908377215173) (lf 62129454243881) (lf 3457357)) (node (lf 96768366002312) (lf 53331750395977) (lf 141303419363565) (lf 3506553)) (node (lf 1482805) (lf 53332287332425) (lf 17114833147) (lf 125354526933016)))) (node (node (node (node (lf 4630814725) (lf 131951865233436) (lf 4630814725) (lf 4630814725)) (lf 3691421737) (lf 123709622493337) (lf 2089087)) (node (node (lf 47832447000599) (lf 136351656640566) (lf 47832447000599) (lf 47832447000599)) (lf 35738356244527) (lf 12986944727638820388896) (lf 3522841)) (node (node (lf 53328528777241) (lf 123159530176596) (lf 53328528777241) (lf 53328528777241)) (lf 99135754527527676485877828) (lf 1941613) (lf 3318163)) (node (lf 90673421238059478307651596) (lf 6107619411) (lf 2023603) (lf 10470088732))) (node (node (node (lf 110512261243017) (lf 125355600674856) (lf 110512261243017) (lf 110512261243017)) (lf 8120705065) (lf 6107586587) (lf 9445881521099734106302)) (node (node (lf 84628054144109948558278664) (lf 647232) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 140200551833759) (lf 57731139264581) (lf 3309873)) (node (node (lf 2885984291) (lf 131956428636256) (lf 2885984291) (lf 2885984291)) (lf 1794253) (lf 139104127639725) (lf 3408231)) (node (lf 35737416622125) (lf 119311307415701) (lf 17114800375) (lf 14228185172))) (node (node (node (lf 1187857) (lf 126455380754476) (lf 1187857) (lf 1187857)) (lf 35738222026805) (lf 68725987057693) (lf 3187075)) (node (node (lf 102815008792731) (lf 14228676692) (lf 102815008792731) (lf 102815008792731)) (lf 1630403) (lf 108203214782563847118569510) (lf 3227975)) (node (node (lf 88858040197222780681601030) (lf 138555109113976) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14832738501) (lf 140203907735783) (lf 3506545)) (node (lf 132503030800529) (lf 9076770979996205891734) (lf 140754200477912) (lf 94568200896536))) (node (node (node (lf 1220629) (lf 131953475846196) (lf 1220629) (lf 1220629)) (lf 68723570810909) (lf 69825498701911) (lf 3178765)) (node (node (lf 4228128799) (lf 116561655005256) (lf 4228128799) (lf 4228128799)) (lf 1630279) (lf 66528037642341) (lf 3342673)) (node (lf 32438613270563) (lf 53331750363153) (lf 1153054011731837104) (lf 3375485)) (node (lf 103366241173652) (lf 48933972287513) (lf 16846250171) (lf 138548666662936)))) (node (node (node (node (lf 581639) (lf 94569274638376) (lf 581639) (lf 581639)) (lf 4362526745) (lf 136904298930377) (lf 69826438225983)) (node (node (lf 84023517546408279781031942) (lf 12482797626) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35738356211743) (lf 123710025113761) (lf 3391773)) (node (node (lf 53328528744465) (lf 136353669906516) (lf 53328528744465) (lf 53328528744465)) (lf 119310502125705) (lf 68726792478821) (lf 3440993)) (node (lf 7449468971) (lf 14430150867) (lf 137455463973042) (lf 12080701492))) (node (node (node (lf 42334217805837) (lf 138549740404776) (lf 42334217805837) (lf 42334217805837)) (lf 1531963) (lf 14967070875) (lf 9408965512754617893054)) (node (node (lf 720660063086346376) (lf 15033172032) (lf 720660063086346376) (lf 720660063086346376)) (lf 35738356260897) (lf 13134568226422340206628) (lf 3359035)) (node (node (lf 55528088969251) (lf 126459138850916) (lf 55528088969251) (lf 55528088969251)) (lf 1925339) (lf 1957999) (lf 3441003)) (node (lf 35737416605713) (lf 972894631594852500) (lf 17114783975) (lf 15301927012))) (node (node (node (lf 5436088337) (lf 139649520484396) (lf 5436088337) (lf 5436088337)) (lf 33539064504365) (lf 105181121531399715726917660) (lf 3260675)) (node (node (lf 33537319477269) (lf 15301640259) (lf 33537319477269) (lf 33537319477269)) (lf 55530505183301) (lf 135255433986214) (lf 3424585)) (node (lf 1035923583082487942) (lf 647239) (lf 1974385) (lf 3424627)) (node (lf 3959873587) (lf 53332287348821) (lf 8523849851) (lf 10201071640))) (node (node (node (lf 46730922074117) (lf 102266795671606) (lf 46730922074117) (lf 46730922074117)) (lf 139100906021045) (lf 69825364418591) (lf 3244303)) (node (node (lf 6375596055) (lf 126457259802696) (lf 6375596055) (lf 6375596055)) (lf 98531217821735768159698950) (lf 66527500738601) (lf 3424597)) (node (lf 128654538801323) (lf 101553901283135817486237712) (lf 1007735) (lf 3473789)) (node (lf 1499191) (lf 66526963769369) (lf 1711436586065690684) (lf 98966515908636)))) (node (node (node (node (lf 1630343) (lf 11274813480) (lf 1630343) (lf 1630343)) (lf 8120623129) (lf 9150593986187843240136) (lf 14093884496544365527102)) (node (node (lf 118209782210711) (lf 116560715481146) (lf 118209782210711) (lf 118209782210711)) (lf 69823216705583) (lf 9445746397715736690848) (lf 3211553)) (node (node (lf 87046200935750735069642768) (lf 125358687682646) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 7969930299079227113608) (lf 62129722662989) (lf 3539297)) (node (lf 11879702695) (lf 1744981) (lf 8121147479) (lf 524295))) (node (node (node (lf 9961593105864873607174) (lf 102266124582956) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 94905178124558541550665770) (lf 53332555816989) (lf 141304358969585)) (node (node (lf 972865490711117960) (lf 16643981376) (lf 972865490711117960) (lf 972865490711117960)) (lf 4362575905) (lf 15839568068) (lf 3375425)) (node (node (lf 55528357437477) (lf 139653278580836) (lf 55528357437477) (lf 55528357437477)) (lf 7315529805) (lf 62129856897071) (lf 3285391)) (node (lf 62126769446953) (lf 103367511432038939215151174) (lf 16577781943) (lf 16643981319))) (node (node (node (lf 11879456905) (lf 12080144436) (lf 11879456905) (lf 11879456905)) (lf 68723570860061) (lf 123709890928797) (lf 3416479)) (node (node (lf 85837127663781805736280084) (lf 16107044931) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 55531042021381) (lf 57731273498697) (lf 3195211)) (node (lf 97318121824393) (lf 1695943) (lf 13577312605488510992464) (lf 3408249)) (node (lf 3959840787) (lf 53332287348809) (lf 8523833451) (lf 10201194520))) (node (node (node (lf 83418980840614172431630340) (lf 109963377180726) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 139100905971885) (lf 8265145767599913156766) (lf 3490065)) (node (node (lf 10671579287) (lf 139651399532616) (lf 10671579287) (lf 10671579287)) (lf 8486466157489704943750) (lf 66527500509225) (lf 3359063)) (node (lf 59926403964965) (lf 132505178546321) (lf 1007715) (lf 3383707)) (node (lf 135802505322663) (lf 119311441764505) (lf 1711436585126035516) (lf 10469531676))))) (node (node (node (node (node (lf 4630585349) (lf 123155772080156) (lf 4630585349) (lf 4630585349)) (lf 1107989974220062870) (lf 136903762043033) (lf 1153060609606910140)) (node (node (lf 116558702772373) (lf 125356540198966) (lf 116558702772373) (lf 116558702772373)) (lf 1135011022027194524) (lf 12986944728738600517712) (lf 3408153)) (node (node (lf 1318945) (lf 16912449615) (lf 1318945) (lf 1318945)) (lf 57729796874309) (lf 109412288176133265261609002) (lf 3490139)) (node (lf 59926403915789) (lf 5839167571) (lf 13651140118577370775602) (lf 3539327))) (node (node (node (lf 92919001391241) (lf 116559507521576) (lf 92919001391241) (lf 92919001391241)) (lf 8120606761) (lf 6376087635) (lf 141304358756543)) (node (node (lf 2214797335) (lf 548928) (lf 2214797335) (lf 2214797335)) (lf 140200551866551) (lf 7181492323) (lf 3326247)) (node (node (lf 123705863905425) (lf 139652339056726) (lf 123705863905425) (lf 123705863905425)) (lf 876635) (lf 68726792429613) (lf 3506533)) (node (lf 16040452263) (lf 12544200348022960848916) (lf 7986798679) (lf 1105999))) (node (node (node (lf 1433735) (lf 117659287601196) (lf 1433735) (lf 1433735)) (lf 9224227824150620029082) (lf 68725987057749) (lf 141303956250849)) (node (node (lf 50031738707987) (lf 1597519) (lf 50031738707987) (lf 50031738707987)) (lf 680003) (lf 108203214782563847118798918) (lf 3522881)) (node (node (lf 55528894275589) (lf 136355548954736) (lf 55528894275589) (lf 55528894275589)) (lf 14027432133) (lf 110620845065368920025317422) (lf 3441009)) (node (lf 132503030849705) (lf 9076798002144061571270) (lf 141303956299993) (lf 17046757502))) (node (node (node (lf 1812111379) (lf 123157382692916) (lf 1812111379) (lf 1812111379)) (lf 68723839311917) (lf 53332690034775) (lf 3211529)) (node (node (lf 121508719763613) (lf 16913031292) (lf 121508719763613) (lf 121508719763613)) (lf 954875284611965122) (lf 66527500755017) (lf 3178833)) (node (lf 11812544648) (lf 62127843418185) (lf 132507192107217) (lf 3539321)) (node (lf 3557072917) (lf 66526963769429) (lf 16980599019) (lf 126454038577176)))) (node (node (node (node (lf 73735) (lf 136349911810076) (lf 73735) (lf 73735)) (lf 3691421721) (lf 136903762026697) (lf 69827243663455)) (node (node (lf 47832446984211) (lf 138550679928886) (lf 47832446984211) (lf 47832446984211)) (lf 35738356244511) (lf 123710025212121) (lf 3195163)) (node (node (lf 35736342732817) (lf 125358553464916) (lf 35736342732817) (lf 35736342732817)) (lf 99135754527523827993837576) (lf 62129722712165) (lf 3342687)) (node (lf 90673421238059478307602444) (lf 5839151123) (lf 2056403) (lf 11274616839))) (node (node (node (lf 900803498022609030) (lf 126455112319016) (lf 900803498022609030) (lf 900803498022609030)) (lf 8120705049) (lf 104576584825608357357961242) (lf 9445881521099733975230)) (node (node (lf 119307280507029) (lf 1695808) (lf 119307280507029) (lf 119307280507029)) (lf 860289795624386718) (lf 57731139018789) (lf 3424565)) (node (node (lf 2886000675) (lf 136354475212896) (lf 2886000675) (lf 2886000675)) (lf 1925325) (lf 139104396091621) (lf 3424615)) (node (lf 62126769446959) (lf 121510330671253) (lf 16712130791) (lf 14362001415))) (node (node (node (lf 5435957261) (lf 131952938975276) (lf 5435957261) (lf 5435957261)) (lf 35738222026797) (lf 51132995575837) (lf 3195139)) (node (node (lf 120409073885339) (lf 14362001475) (lf 120409073885339) (lf 120409073885339)) (lf 1728707) (lf 131407143297191) (lf 3342663)) (node (node (lf 100617059377319) (lf 139654620758136) (lf 100617059377319) (lf 100617059377319)) (lf 15906480325) (lf 8855513644349823500462) (lf 3539313)) (node (lf 1080961229026328720) (lf 9076798002144061472918) (lf 16712122584) (lf 98966247473176))) (node (node (node (lf 46730922074131) (lf 136351522422836) (lf 46730922074131) (lf 46730922074131)) (lf 68723570745373) (lf 53332690001951) (lf 3244301)) (node (node (lf 6375612447) (lf 117661166649416) (lf 6375612447) (lf 6375612447)) (lf 56630687899719) (lf 62129454227529) (lf 3195219)) (node (lf 58826892337187) (lf 62127843385361) (lf 1085498367919390896) (lf 3391869)) (node (lf 12148162708) (lf 66526426865689) (lf 9372081034554964132026) (lf 139648178307096)))) (node (node (node (node (lf 1122439) (lf 98967321215016) (lf 1122439) (lf 1122439)) (lf 8120705079) (lf 123709622395033) (lf 14093884496544902529118)) (node (node (lf 100615985504407) (lf 13087752250) (lf 100615985504407) (lf 100615985504407)) (lf 69823350956087) (lf 141302345375905) (lf 3440925)) (node (node (lf 53330676293657) (lf 138552693194836) (lf 53330676293657) (lf 53330676293657)) (lf 119310502109321) (lf 59930565189677) (lf 3473761)) (node (lf 4228243495) (lf 14698586323) (lf 2023543) (lf 12214255623))) (node (node (node (lf 9887797112474236461060) (lf 139649252048936) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 34638576050203) (lf 1810525) (lf 141304359002361)) (node (node (lf 972865490711134356) (lf 15301640256) (lf 972865490711134356) (lf 972865490711134356)) (lf 4362592305) (lf 13134550210374361710628) (lf 3440955)) (node (node (lf 55528357404707) (lf 131956697071716) (lf 55528357404707) (lf 55528357404707)) (lf 1053962173398220994) (lf 62129856929895) (lf 3457387)) (node (lf 62126769446957) (lf 990909030104334484) (lf 17114783959) (lf 15435874311))) (node (node (node (lf 5436219409) (lf 100067638165556) (lf 5436219409) (lf 5436219409)) (lf 68723570860085) (lf 105181121517887267174711324) (lf 3285391)) (node (node (lf 51129505521685) (lf 15302418532) (lf 51129505521685) (lf 51129505521685)) (lf 55531042054213) (lf 1108016365720617126) (lf 3457353)) (node (lf 1035927981531652230) (lf 778319) (lf 62129856946257) (lf 3506547)) (node (lf 3691405347) (lf 48934106603593) (lf 8389615723) (lf 10201096216))) (node (node (node (lf 46731190509573) (lf 12214337590) (lf 46731190509573) (lf 46731190509573)) (lf 103916399599773) (lf 105785658223678075989245982) (lf 3260687)) (node (node (lf 6375858207) (lf 131954818023496) (lf 6375858207) (lf 6375858207)) (lf 127008023060679) (lf 57731139051561) (lf 3473749)) (node (lf 1417261) (lf 132506252353741) (lf 974947) (lf 3506557)) (node (lf 4228309043) (lf 66526426767385) (lf 1711436586065559612) (lf 100066027552796)))) (node (node (node (node (lf 1122313) (lf 11274838056) (lf 1122313) (lf 1122313)) (lf 4362510377) (lf 8265118743802991411352) (lf 14093884494345342271550)) (node (node (lf 963857191877664902) (lf 117660227125306) (lf 963857191877664902) (lf 963857191877664902)) (lf 69823216672815) (lf 9445746396616225063072) (lf 3359011)) (node (node (lf 88521357631641) (lf 126458199326806) (lf 88521357631641) (lf 88521357631641)) (lf 936859236700815496) (lf 62129722662957) (lf 3375461)) (node (lf 12819243183) (lf 46734814781461) (lf 8121147447) (lf 1105984))) (node (node (node (lf 1187975) (lf 11543248940) (lf 1187975) (lf 1187975)) (lf 94905178124558541550665754) (lf 68725718605909) (lf 141304358969569)) (node (node (lf 17044376608787) (lf 16912449600) (lf 17044376608787) (lf 17044376608787)) (lf 4362477601) (lf 1933541) (lf 3408193)) (node (node (lf 55528894308389) (lf 131956831289446) (lf 55528894308389) (lf 55528894308389)) (lf 5436448781) (lf 69826572574767) (lf 3309935)) (node (lf 62125695639569) (lf 103367511432038939215151126) (lf 16577650871) (lf 16644104312))) (node (node (node (lf 14026940553) (lf 13087703092) (lf 14026940553) (lf 14026940553)) (lf 35738221977645) (lf 139103053717661) (lf 3449251)) (node (node (lf 85837127663781805736280076) (lf 16107724912) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 97926090784102505085681668) (lf 57731273498665) (lf 3244363)) (node (lf 96768366002312) (lf 1827023) (lf 13577312605488510992432) (lf 3424633)) (node (lf 12282405043) (lf 66526963769431) (lf 8523833435) (lf 116558433779736))) (node (node (node (lf 99516339658901) (lf 12214460470) (lf 99516339658901) (lf 99516339658901)) (lf 139100905971869) (lf 9371954918371161129118) (lf 3227925)) (node (node (lf 14966579355) (lf 14227767375) (lf 14966579355) (lf 14966579355)) (lf 1646665) (lf 7449960547) (lf 3408215)) (node (lf 26941055082509) (lf 132506252353681) (lf 1007699) (lf 3408255)) (node (lf 855784546461073558) (lf 136904298930391) (lf 141304224768189) (lf 13087506460))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x254e10582150f9d 0x2556105821710dd 0x22124abc58d03d5 0x24324acc88307be) (w 0x1f824adc90b07be 0x5924aec3df07ea 0x1dc43ae495f82a6 0x19624b1c76f12c3)) (q (w 0x17d232cc0030cb6 0x197c35749658bb6 0x259e28684be8d5f 0xca432887590dbd) (w 0x10c15749698006 0x14bc25f42af8082 0x25b63b886f292d7 0x1c92363c6630d8d))) (q (q (w 0x25c6358896f8e96 0x194600186530ca1 0xf4327876b0ce5 0x30c06086538006) (w 0x30607080dd0066 0x1e963d288c50009 0x59a395c77d0e55 0x20c0f748c5804e)) (q (w 0x7ba4bac1df12e7 0x104c2e6497780fe 0x25ee3b8876e92f3 0x198437c497d8d7e) (w 0x25fe1c385868cc3 0xe924c0c5ad0b95 0x1134244498385a2 0xf432d867a930b)))) (q (q (q (w 0x7ca33dc6cf0cb7 0x2140f849878106 0x19c43b486649313 0x161a012c03d004a) (w 0x11442fb46658ea2 0x1d443be876c9317 0x1af24c6c5870bee 0x1d84380498f8efa)) (q (w 0x13524c9c7811323 0x1d843af499582a6 0x26660ef8202932f 0x1e024cdc1df03d5) (w 0x1dea4cec72f0ec2 0x104c2e7499f8efa 0xecc30181f29343 0x112408984888c07))) (q (q (w 0x173a4d2c8011347 0x26a620389a78b62 0xecc4d5c59303dd 0x1cbe3b0872e935b) (w 0x1dea4d7c5b30b9d 0x9d40f5477b931e 0x7aa4d8c1df131f 0x267c3a145ff8bfe)) (q (w 0x26d64bd87449367 0xf324dbc50909a1 0x1dc438949b9872a 0x12244dec76f1377) (w 0x1c6638d8718937f 0x16bc2e549c18d8a 0x27162c681ee9387 0x8041028101013d))))) (q (q (q (q (w 0x27260ef81ee938f 0x272e0f7858d0b95 0xca4339876b0db9 0x14f429b89cd807a) (w 0x27464cf8710939f 0x248a4e9c77b0581 0x1e944eac41b080a 0x225c3cd800493af)) (q (w 0x1c8e3b08722912f 0x276620d84111229 0x17424edc6450ba1 0x106c2e849dd8c86) (w 0x27860f081ea93bf 0x1f4a4f1c2e50641 0x1e4400249e193c2 0x164430548219042))) (q (q (w 0xb9617284c08b23 0x1bca354c76b0d51 0x238c00249bb9376 0x237c00248e38f7e) (w 0x1dac34747bb8f76 0x11241f383a88d1f 0x1e7c454800491bf 0x279613485fc9153)) (q (w 0xf644f3c3870749 0x9b422680e093d3 0x197e32f871493d7 0xc8c190834705d5) (w 0x19743a2856293db 0x27c625d89ef8e42 0x1d144f9c7710e41 0x1e4c420800493eb)))) (q (q (q (w 0x21064b087208f27 0x58a34cc6630d31 0x3ec02549618036 0x27de38d877681f7) (w 0x1bda103c58d040d 0xc824fcc7250e96 0x144fdc2cb059a 0x27fe00f816693fb)) (q (w 0x7ba500c9db117d 0x1f640024a03810e 0x1d2c3ba478b8f16 0x80c2c482468fb3) (w 0x16bc2d882fc940b 0x17da504c5cf140f 0x176c2fb4a0b8afe 0x175429385f4941b))) (q (q (w 0x217e42f8004941f 0x1712508c5eb0491 0x197632e8a138eba 0x276a50ac5e50c09) (w 0x9f40f54a178832 0x286e0a981629433 0x28761a7834d0c09 0x7aa50fc1cb02cd)) (q (w 0x1dc434a4a218496 0x282600e8a088d2b 0x97e12f826310a5 0x12511c1c702c9) (w 0x98c3f647ad8f5a 0x16b431b85c8944b 0x289e0a7804a8b93 0x1db2514c4470919)))))) (q (q (q (q (q (w 0x1e340024a2b933e 0x217e3ca885e8f1b 0x1eb23c6c7ff0f19 0x234c00247ad919a) (w 0xa2416047b38f66 0x233609287b28fff 0x7fa469ca011169 0x80a500c14f0546)) (q (w 0x11b430d4a2d854e 0x3341528a04945f 0xe541d94a0583c6 0x12518c08108be) (w 0x2324002487b90f6 0x28ce12788a49193 0xca251ac27f03d5 0x14ec2ae4a378dba))) (q (q (w 0x1bd63b086f49473 0x25f41604a3b8ee6 0x28f62ed828b0bee 0x187251fc5e10479) (w 0xc3230ec61f0aea 0xefa30fc30f00a6 0x17542fa4a41870e 0x7041b885629487)) (q (w 0x291e25084b4948b 0x292629d846d0c39 0x193632686db0651 0x1342525c02d02cd) (w 0x71c0254a4d85ee 0x17144b185f4949f 0x1bf2528c4ed0a36 0x1da433646fd8efa)))) (q (q (q (w 0xdc419480370db6 0x15f42fa46db86d2 0x1c843b78a53896a 0x186c51585f68e43) (w 0x168c2ea846d088e 0x295e04d820494ab 0x23ae47587c70009 0x195e19486570dc1)) (q (w 0x1542370c5e511d5 0x26c1014a59834e 0x2976144820094b7 0x279a52fc2d70751) (w 0xf9452f4a6185ae 0x173a531c44914bf 0x13bc25d4a65880e 0x106c2e74a6785ae))) (q (q (w 0x29ae04d83cc94d3 0x29623a8c77d0ea1 0x172c26884d50c86 0x179e2f385e50b12) (w 0xe944bf87510de1 0x1d4625083870b4e 0xca24bfc4a10965 0xdac24646df8dbe)) (q (w 0x29b632185ca94b3 0x291a537c07f03e1 0x802538c5c51082 0x28d45014a7382a6) (w 0x29d636382c0946b 0x7b24b8c97103d1 0x12842634a778106 0xf253dc2ef14f3))))) (q (q (q (q (w 0x198c34646738ce6 0x1a263b086888cc7 0x1c92346c51b0be9 0xeb426047258fb2) (w 0x29f639284b28fb3 0x158a53fc2ef0995 0x2a0e2fa8a81936a 0x1732542c7230965)) (q (w 0x28ec1d14a8787fe 0x2a2e13d81ea9513 0xe8a4bfc2d712fd 0x10542e84a8d8afe) (w 0x2a4622383a2951f 0x12a625384a912d1 0x106c549c02d0641 0xe944fc84b2952b))) (q (q (w 0x2a5e1c383d705ae 0x58254cc7250969 0x164c1da4a9b829e 0x94c4b24a9d83de) (w 0x2a862c981f0953f 0x2a44551ca3b0bed 0x80c0d280fa954b 0xdb418840fb840a)) (q (w 0x1c863b88720954f 0x2aa60f0827103e1 0x17da371c6e30651 0x16bc2e74aab889a) (w 0x2abe395876c955b 0x2242558c5b30b95 0x2242559c9270b56 0x11fa55ac9450b52)))) (q (q (q (w 0xe661e683cf0732 0x197e244865f0e01 0x1c062da854d09a1 0x1d1a55bc02d0649) (w 0x171255cc75f0ec2 0x21da55dc59d09da 0x1d643654abd8422 0x2afe2ce85c48d97)) (q (w 0xef2560c5d50c35 0x5d2561c38d08ce 0x12fc4434ac58a16 0x1e6e3cd804a958f) (w 0x158a564c2d10979 0x23440024acb86d6 0x2b3600c809b11a3 0xf02567c59b0b89))) (q (q (w 0xb40b14ad1870e 0x17dc2bf83a095a7 0x1d843b887730de6 0x17f2379c75f0eba) (w 0x58237cc6f913ee 0x2b241d0475f834e 0xd841ad857093ef 0x18cc2c4863095ab)) (q (w 0xaac156804a8c63 0x208c27488f48c67 0xb2c166831a95af 0x13f4273882e95b3) (w 0x4ec4164ad795ae 0x16ec526413b8286 0x2b6e29a84d0949b 0x15cc1a88509066d))))))) (q (q (q (q (q (q (w 0x25c5134add8ae2 0x1dba513c2030402 0x236c002465d8cba 0x236e0a981608edf) (w 0xe8a43dc79910f5 0xb442604adf870e 0x160c1cf84b695c3 0x118e0688462873f)) (q (w 0xbaa198c3310009 0x2b6456e42eb8596 0x16742cf888295b3 0xf9c1ec891a95bb) (w 0xf9c1f787e295c7 0x19de39e867695cb 0x17da573c2d1063d 0x162c1e74ae98baa))) (q (q (w 0x14d42b643c98792 0x19c43b4869a879f 0x46e01e811b0d37 0x2bae24383010779) (w 0x59234dc69b0079 0xe7c1d04aed8292 0x2bc616b84b295df 0x2bce23a84731399)) (q (w 0x287a57ac21110f5 0x13842e24af7805a 0x258c2f94af98b36 0x2bf601680bc95f7) (w 0x7fa3cdc89b0f35 0x12c0f180190036 0x26c1e4489b8f36 0x2c0654485f695ff)))) (q (q (q (w 0x80a581c2290f15 0x1f8204ec5bf013a 0xf1a1f7c3d907de 0xde424d4b0588ca) (w 0x1dac39c449b882e 0xca619485470dba 0x19922a3c2d10741 0x1df435a46658efa)) (q (w 0x1ae636486b88d6b 0x273236ec4650c69 0x15742b18539037e 0x2c1e286856c837f) (w 0x18d2327c64f0005 0xf2584c5b90bd6 0xbdc54946778cee 0xe1c04683be9527))) (q (q (w 0x235e46b80049617 0x2c3629d84a10991 0xbea562c1a31589 0xd842a942fb859a) (w 0xbe616682f88aa7 0x11f217ec2cd05f9 0xd842a8447d86be 0xba616582e88aa3)) (q (w 0x11fa1cdc2cf0735 0x2b8c4ad435f86be 0x55e00d815688ff 0x5521b0c3610a9d) (w 0x6405041558036 0x27e00c809e8143 0xe021c1c35b0705 0x5c017435b86b6))))) (q (q (q (q (w 0xb9e16582e6805f 0x26621c0c2cd140d 0x191c547454f8b66 0x26661538b0892b7) (w 0xdca04ac0110129 0x54178437386a6 0xbce00a82f285e3 0x8a17ac01505e9)) (q (w 0xb0c16f4023801e 0x11de1ab847685bf 0xb822a5c3590a95 0xd4c1ba42e18586) (w 0x15261ac854886eb 0x24a1c9c2c70725 0x4c0a640938022 0x28060f18a00829b))) (q (q (w 0x2822503c4db148d 0xf7c55f4a09859a 0x2a3e1ed8b0a948f 0x27b2007c00f0049) (w 0xb24254402593f6 0xca61ac83288953 0x1b6a4f6c2531479 0x2b5456c46db86a6)) (q (w 0x28f61ee8aea93f7 0xa060c2590181 0x19d401e40038caa 0x1956338803c84b3) (w 0x16201ec6790079 0x1a7c09940598cfa 0xd1637283448267 0x10ba1c9c6ef0725)))) (q (q (q (w 0x1c1421746718e0e 0x19d639b8506885f 0x161a283c7350a0d 0x1d542c346798ea6) (w 0x161e3ab85868cfb 0x10ba099c77d0265 0x1d2c36b442f8efa 0x1b5e3a587308d3f)) (q (w 0xd12372c74b0e91 0x1d2c33a43458e96 0x1b6638d86d88ceb 0x162377c71b0e05) (w 0x1c6c33840598e36 0x19e63b886788ce3 0x19f236ac7610da9 0x1b24355467d8ec2))) (q (q (w 0x19563b486548d57 0x193a364c76b0e11 0x1dac51b464f8ed6 0xe4e3b583928e07) (w 0x19fa366c7590d99 0x1d64351467f8eb2 0xe39e80028d47 0xf2334c70d0cd1)) (q (w 0x1aec335403d8e1a 0x1a4e35d86928cd7 0x12353c6bb0d4d 0xcac00242cb8596) (w 0xb3e16780048657 0x12199c3330009 0x231c00242cd859a 0x1647380048d77)))))) (q (q (q (q (q (w 0xbc219bc7a1066d 0xb1417942f1858a 0xbd616282f485e7 0xbca178c35505e1) (w 0xd5417a42f386aa 0x1c163d488c885eb 0xbe217dc35d05f5 0xd7417e42f986ba)) (q (w 0xe061ae838085fb 0x1aea166c01d0599 0x1ea419b46bb8f4e 0x1c1e3da88d6866f) (w 0x2342384c7b90edd 0x1f0c002470d8f62 0xd761ae8a08800b 0x265238dc5ab151d))) (q (q (w 0x1c1402547318b7a 0x1cd616583b68097 0x1b7a1dbc593076d 0x17d422184530bae) (w 0x146c41844438bfa 0xa9c5084453905a 0xfd43c5473783c6 0x6bc28889cc8e7b)) (q (w 0x113408980dc8e93 0xc41b680588e97 0xd3e1a782e680b3 0x247a3a9c4c1097e) (w 0x1f2a3aac5af0b62 0x158a3abc213042a 0x19ec17a4759836e 0xd8c19242f586aa)))) (q (q (q (w 0x19ee1d4848d05a2 0x18623b0c6451169 0x29b44364769933e 0xf2c00e82ce8ed7) (w 0xda44e6476f8792 0x1df628f8a668ee3 0x7ca3d0c6450b95 0x18dc46047a780da)) (q (w 0x1ec61c583a28f53 0x27323dac2190f15 0x2a1a3dcc46908e2 0x128426547c38b62) (w 0x232636a8746918f 0x234612c86cd05e5 0x235e2d0853b0c31 0x1232473c4030b9d))) (q (q (w 0x28ba504c4490226 0xb3c2ca4a118b46 0x77c2d985e7145f 0xf142ff8594946f) (w 0x12321e2c5cf146e 0x1ee22ffc74d0e32 0x235a51bc36d06ca 0x1114371477b8ef6)) (q (w 0xdac4f84a878872 0xef24f8c1b30a3e 0x1542547c6171326 0x2afe26884d5034e) (w 0x235a56aca111105 0x17845084ad98bc2 0x5560d2815495c7 0xf12575c22b0f15))))) (q (q (q (q (w 0x16cc0ef879f115e 0x1cc22483a2878b 0x9fc4cd48af87d2 0x25b445787fb1613) (w 0x1d841c3877f1617 0xefc58586fe961f 0x2844144854f0112 0xe1c2d1846d161e)) (q (w 0xfa43d483c51166 0x1c643a643c58ec2 0x11242ff85609617 0x20fc3fd81b3021a) (w 0xdac4cd8a1904fe 0xfa42d988e71156 0x14ec27281df0ec2 0x8122ffc7a91172))) (q (q (w 0x2904044820302aa 0x11b430b87850dde 0x168429d85ff1166 0x17840ef83c51172) (w 0x1ea442d85b307d2 0x1e2c57588770ec2 0x92c4cd43c58f6a 0x1ea64b688ae8bff)) (q (w 0x1e2c1e2822b1125 0x201a1e2c6430f76 0x12d2575c1170216 0xa445084b0f827a) (w 0x2ac443d4b118bc2 0x1b4a1e2c3c50f6a 0x193437346d393e6 0xa6c12c464d86ea)))) (q (q (q (w 0x16cc44847b58532 0x8941e24b138b5a 0x9fc30443c58f16 0xf161e287ac962b) (w 0x248a58bc9b30abd 0x10e41d14b198b46 0x128c25a4b1b8712 0x168430b4b1d8a1e)) (q (w 0xf144714b1f8a76 0x2c8620a85ce878b 0xe92591c06d03dd 0xf140024b2595c2) (w 0x2c9e1488ad8878b 0x1e02594c2910c35 0xf144104b2b8cfa 0x12ec16d8702878b))) (q (q (w 0x14fc30c4b2d963a 0xa762f0829d165f 0x4d4252839f0cc9 0xd641ab86169663) (w 0x3b4077861a9667 0x10e4234842e81db 0x10841d140ef8712 0xb0c1d2442f8712)) (q (w 0x3641d14b35858e 0x195c385845481b3 0xe8c1a083a488ab 0xda422284868683) (w 0xd4c1ab848a966f 0x9f413f87f29673 0xcec19c83a89677 0xd4c1ac85608677)))))))) (q (q (q (q (q (q (q (w 0x2cfe2358488967b 0x1fea5a0c1df03d9 0x10e42444b4384fe 0xf1611883c4968b) (w 0x10bc1d1834108a9 0x1156088848c885f 0x12d21e2c3c50f15 0xa7c3394135826a)) (q (w 0x14bc404429f8542 0x167452042a1901a 0x2d1e39c854a8a5f 0x2c74596851d0e05) (w 0x2cb629b84c6963b 0x4d24c1c06d1305 0xd642ae4135894a 0xb0c1d04b4986a6))) (q (q (w 0x9ec4274b4b858e 0x23a44e64b4d901a 0x150c30c4b4f8f8a 0x2d4634780c88a87) (w 0x95e129825710b5 0x2732118c2310f15 0x2cbe381829f165e 0x12ca5a9c5830995)) (q (w 0x9744c54b558946 0x12fc3f24b578bb6 0x3ac07a848896b3 0x2d762518b0e96b7) (w 0x632320c6410f65 0x1bd41d04b5f82e2 0x1bd41d44b618ee6 0x25ec2fb4b638ee6)))) (q (q (q (w 0x2d9e1f48a9096cb 0x160c0f9806d0749 0x2da637a87230966 0x157c1b88369139d) (w 0x13fc33249cf8ac6 0xdc408a8a2889ff 0xf6c56f411587d2 0x2db613d899a96d7)) (q (w 0x239a4f3c3db13cd 0x26cc2b04b6f8b62 0x2dc620a89ae9367 0x2dce29181b31505) (w 0xe2421f8b610bed 0x12cc2c183a096eb 0x2de616b84f716ef 0x2d5a5bdc527161d))) (q (q (w 0x2d8e039845116c6 0x1b8c59881410cb1 0x16142bc838b073e 0x2dd41d085250a2a) (w 0xb5c27b8a5f16f2 0x1dcc39186f50eda 0x14961f284470bee 0xea458d82d31399)) (q (w 0x1b44e44b1b87ca 0x17d44da855c9663 0x168c236861696eb 0x25bc3ba85f496f3) (w 0x2dfe5bd852716fb 0x290c4dac9b50abd 0x2aa60418aa89703 0x75e0eb81d90c9d))))) (q (q (q (q (w 0x2d725c1c1df0409 0x2041d94b5d8a2e 0x52452e4b8588ba 0x2e1e13881ea94bb) (w 0x155c1864b8983c2 0x1bdc395869f098e 0xbbc54b89e70de2 0xb5c25083ed0b4e)) (q (w 0x293e0e68a4e952f 0x20fa0bac1a102e9 0x95c12d87fb16da 0x17d20d0c89304ba) (w 0x6dc29182c112fa 0x11445448b5692fb 0x1b943614a8980e6 0x2f2361c2c10ac6))) (q (q (w 0x94c44b4b8b820e 0x98c1298858971b 0x19f633e8772971f 0x2e4643a85db111d) (w 0x2a725c9c72b0995 0x26dc25f4a9d8596 0x2e5650e82e8936f 0xba61d9834d05d1)) (q (w 0x2c2e2468b0b0ac5 0x16525cbc6ef0e65 0x2c2a5ccc5ad0bca 0x11241b583e50226) (w 0x27e64fc83a09617 0x25b437f4b9b8966 0xe1c1d183bd173b 0x2e862bf8b78973f)))) (q (q (q (w 0x1cbc3778781077a 0xe8a5d1c4c70e66 0x147c2af4ba592da 0x2ea62c184b8974f) (w 0xeca3b8c3710ee1 0x177c4e6445988b2 0x2eb604480ba9757 0xc34263872b0da1)) (q (w 0x2ebe0d581668da3 0x2eaa5d8c3870779 0x26ec1d04bab8bba 0x11141698b371377) (w 0x6bc4d9861c966f 0x7b24d9c2990a7e 0x28405d4bb384fe 0x19543368036976b))) (q (q (w 0x164c081809c806f 0xe661e483cd0732 0x156c3b885dd0c31 0x235c2be84c6879b) (w 0x2ede1a682ea8cdb 0xf0a5dcc36b0915 0x41c3ff4bbb972e 0x2bee57d85c48fff)) (q (w 0x26ba5dec5770afa 0x14ec53d4bbf87a6 0x20c54e4a7b8b46 0x2c3626c8b0c953b) (w 0x13642d0853b14f1 0x164c313820294f3 0xf2604d8a6b0792 0x189e38c8a3d0741)))))) (q (q (q (q (q (w 0x290a032c0650125 0x26742664093955e 0xa640a5899d91ae 0x10642e7414b8a76) (w 0x2f06169830c955f 0x2f0e28d84ef1505 0x173a5d2cba50e25 0x2ac1d44bc587f6)) (q (w 0x6a415840ab8612 0x4344c243098c4a 0xdac2718a38978f 0x26fe4df85f69473) (w 0x2a961c384471549 0x2f2629f85391399 0x17d25e5c40f0b9d 0x6bc3a489cd0bae))) (q (q (w 0xa6414d89cc979b 0x14ec1778a8e979f 0xe361c684730b46 0x17f25e8c06d0179) (w 0x16cc4bc4a819502 0x2f562268a8097a7 0x27325ebc57d0965 0x17425ecc46f08ce)) (q (w 0x18fc2e64bdb8c8e 0x267629d899c97bb 0x16b45eec41917b9 0x2f864b683a097bf) (w 0x172a570cae10741 0xc325f1c5ad0c7a 0x2c5a369c4b30da6 0xc4a5f2c8d70a76)))) (q (q (q (w 0x1862464c5631192 0x27442444b17962e 0x111c2444be78c36 0x239a5f4c11707d2) (w 0x14843a44beb8b5e 0x2fb62d88bc48e93 0x25b42238a0b16cd 0x1c945214a0b92f6)) (q (w 0x175c28c85f497df 0x2fce0e5856c97e3 0x17d25fac3630ae1 0x3e405c4bd797ae) (w 0x25c05d40f9817a 0x2fe642084b497ef 0x26e254cca99141d 0x26e604d85bf07fa))) (q (q (w 0x12ca5fdc36b090d 0x17d25fec3a50b06 0x17ca28ac5d70a2a 0x160c5474bff951a) (w 0xf742368ba30afa 0x185a5d1c2ef0b46 0x1bbc2d183bd0afe 0x300639787810e66)) (q (w 0x186a0ffc20703fd 0xd9c1b7899f15e6 0x14fc2fa8bc30eda 0x146c2778b170a72) (w 0x2afa103c5d50b46 0x121a29cc5af136e 0x179c30549b79376 0x2f0e18a82f88bcf))))) (q (q (q (q (w 0x2652601c0b31435 0x17545554995859a 0x9b413088be980b 0x301e22689be84db) (w 0x1760b0805d02c5 0x3026411821f1155 0x83610f820d10ed 0x89610f82250fa9)) (q (w 0x89440e82210f95 0x302e22385f6844b 0x2e043b682b70ed1 0x17542d0853b1486) (w 0x27e07e809e8ed3 0x16fc4a7846d1245 0xa4445e40fd8b72 0x59a451c2751146))) (q (q (w 0xb0c1d34c0d8056 0x8543f042c7858e 0x303e2d985b11106 0x1d22608c95310ad) (w 0x70406e85f9018a 0x1d2610a887a8bf3 0xf4c2e785b30f16 0x216c10787d49827)) (q (w 0x1f8c1ea87e0841f 0xf6c48d4c158fbe 0xf844854c1787d2 0x305660a8c17121a) (w 0x22c43ea83db1165 0x13642644c1796de 0xf844594c198942 0x1d861e985d10ec2)))) (q (q (q (w 0x7ac60c824b0125 0x22e4107851b0a76 0x165c2c68093917e 0x173c2d887610b5e) (w 0x191c45a476187a6 0x306e45988bb07c2 0x230460d8761116d 0x16b42d882e50faa)) (q (w 0x2efc43b8c170b9e 0x5241e985d11826 0xefa3b0c1ab02c2 0x1cbc37787811742) (w 0x11b429d8c190e66 0x290c51d83a48e5f 0x1744300864a9743 0x22dc26084bf062e))) (q (q (w 0x16b42cb88b50e5e 0x22cc2d788b90aaa 0xe1c5d046018b62 0xb94168850d1162) (w 0x24c45b84c1097e 0x120420a88d313b6 0x234125806d0c02 0x83c45981eb03de)) (q (w 0x5840a4816710ee 0x165c2c687610356 0x24e2d885af0b66 0x1fec226810d137d) (w 0x175455288b1010a 0x7ac12589dd117e 0x11b42c681ef00da 0x16c4459895b116a))))))) (q (q (q (q (q (q (w 0x69c28485528c03 0x171c0d3c5730ae2 0x83c45d86010632 0x16b40b3816110ee) (w 0x6ac04985af0b66 0x2143fb40938ec2 0x29545f38881089a 0x2214447846d0baa)) (q (w 0x16cc2cb895b0c86 0xb9422888808b8f 0x306404588870bf2 0x1a644bd86d7015a) (w 0x1e1c3bf87830cc6 0x2e4444787f7164e 0x2e2413e827b112e 0x165c0db853b1076))) (q (q (w 0x222443c879710fe 0x69a045c5af0b66 0x222c2e385d10632 0x7ac0f7806d0116) (w 0x88410a8c0f1822 0x24c15b82bb057e 0x59c00f81610292 0x16b42c687610356)) (q (w 0x2302045c5af0b66 0x16b40458b13042a 0x24e110885e8117 0x88460843199152) (w 0x171c10788768b8f 0x171e13d8792841f 0x17e64e4899b010e 0x1b443fc27b03e5)))) (q (q (q (w 0x2e445448aa50fee 0xe1c5c4889711a7 0x2204442888f1076 0x8540db85f91106) (w 0x239c5e588a90576 0x1d8431f86370632 0x105432545f98116 0x172c2fc88ea9513)) (q (w 0x1cbc38445f98116 0x21ec55f85a3011a 0x1ecc199870d0e0e 0x6c0a481df0982) (w 0x2192046c60d0aaa 0x192c2e5472f8442 0x1cbe39788b2964f 0x2a262e78a890b95))) (q (q (w 0x21a5d0c44917cd 0x23451a4bbf84fe 0x105418c88e7062a 0x18342e78a89062e) (w 0x59c0b085550bf2 0x22c5e587610356 0xc5632187ba811b 0x1eb43d98a550009)) (q (w 0xc5e15b82bb0e1a 0x17e6125806d1549 0x2f2c18a83171151 0x173c20a88e7011a) (w 0x23aa18ac08b0b96 0x172c18a87bb0c7a 0x22e3c5808d0116 0x592046c9530fa1))))) (q (q (q (q (w 0x2e94244431582ae 0x128426c84b4862f 0x19cc238861a8ec3 0x1d8214fc5a5053e) (w 0x18dc2e549538a36 0x2e9611088b0946b 0x304638886fd1481 0x304e46082151121)) (q (w 0xec260bc643111d 0x1c944a94c198596 0x2e765ce8a40983b 0x22ea60fc6471175) (w 0x22fa610c8c10c7a 0x254a611c8bb0c86 0x21325f7c51b17de 0x2112612c8b9036e))) (q (q (w 0x244a613c8b1036e 0x2daa614c9170c86 0x1bf44b68a41014a 0x29624487110e26) (w 0x30ae4a486371295 0x30ac3218be312a1 0x303c47388829857 0x14c00748e7842a)) (q (w 0x153c04480ad00a7 0xea4144829905ba 0x1c4c37a82c1091a 0x1dcc23886bf0d0e) (w 0x1b42fb89bf1416 0x5640f581ef0496 0x45c0ef890105fe 0x2f8c49385d51166)))) (q (q (q (w 0x24944ad891b088e 0x30b65b789210c86 0x2242b589ff0159 0xa24168854f0986) (w 0x1a1c37a82c10752 0x17dc50587730d7e 0x7ac0f7824b00da 0x17542238c2d123a)) (q (w 0x2494493890b022e 0x2f2c0ef8c151236 0x239c4ad864317c6 0x1f844598921181e) (w 0x1eb2261cb6f0116 0x1ecc03685d5154a 0x2f2c1e984150496 0x16cc4d789c91336))) (q (q (w 0xf8422380a48ad7 0x27242fc899a91cf 0xaf45f345f987aa 0x17e43e8829714aa) (w 0x17542d1844707aa 0x11343e449ff88da 0x7bc12580850bee 0x99c5074a5583d6)) (q (w 0x1dfc4bd8a54982b 0x16343e882971422 0x1f7c2078bcb135e 0x11343fb4a558baa) (w 0x7bc1258085137e 0x22045e5858d03d6 0x85408b83e10ad6 0x295623685d514aa)))))) (q (q (q (q (q (w 0x26fa616c11711cd 0x30b44ff49bf8572 0x29562d1846d14aa 0x30be3f4895b0fc5) (w 0x1054618c9af1115 0x15ac4424c338c8e 0x295461782151866 0x190c496456b8986)) (q (w 0x9cc4cd4a559262 0x17841488ba0986b 0x9d413f8897101a 0x14321888b1336) (w 0x168c1e9840f1852 0x295408b84c308da 0x29562b582151866 0x29544d78c171115))) (q (q (w 0x1fb252ac56b042a 0x15ac52a87e90c86 0xcfc027864c8ad7 0x204c246869901c2) (w 0x2a4413987130df6 0x1b412588971416 0x266c2ed85d70bb2 0xe1c22385f91392)) (q (w 0x45c1f08bcb1232 0x242447489330b66 0x256c5f187ef1826 0x15ac61584c305fe) (w 0x27c5628736867f 0xa9c4cc8b890a9e 0x176c616889708ca 0x244c04fc5f90aea)))) (q (q (q (w 0x18fc4458bcb125a 0x1fa44a582150b5a 0x2dbc2b58c2b067e 0x1834325433f8986) (w 0x307c6108c230be2 0x2e74548456b867e 0xe1c47380a9014e 0x103c3008bca8153)) (q (w 0x1f5460d80a91162 0x168c45a846d0ad6 0xcfc6108c23183e 0x230219fcb6f0986) (w 0x17441e980a908da 0x130e2e585ad0b2e 0x15ae2e585ad1181 0x22cc45a84c31161))) (q (q (w 0x174420a840f16de 0x2d0c0f644c3867e 0xe1c5b588af00da 0x2d0c21b86088c03) (w 0x1bfc4b688af0c02 0x21dc1c3846d0e36 0x22cc45a88bf1162 0x2dbc2b587d50986)) (q (w 0x174420a840f1562 0xcfc2e585890b1a 0x112458a87f68987 0x11b408b80a5086e) (w 0x304c4428881111e 0x75459540a5842a 0x225a2b5c5e11622 0x1f94250856b131e))))) (q (q (q (q (w 0x1f9c3ef838712d6 0x30bc3f687ef0fa2 0x270c55880a50fd2 0x174420a840f07a6) (w 0x16b42cb85890b1a 0xcfc2e584c3181e 0x1fbc4ff87de814b 0x16b42e8840f185e)) (q (w 0xcfc2e584c3181e 0x11b46164601814a 0x85460988851102 0x130c60780a50c02) (w 0x103c20a85970b5a 0xcfc2e885cb1562 0x2c4414889d2814b 0xcfe1258275112e))) (q (q (w 0x1d242d98a891336 0x29408b85550116 0xb043d486be8987 0x2b2300c117070e) (w 0x14dc28986750d16 0xcc5a7800f0952 0x8dc11c8031006a 0x37407080c3018a)) (q (w 0x14a061c7c51212 0x2b41d4848d000e 0x1a5434486f50e26 0x80c04480c30d2e) (w 0x1804144828f051a 0x21540398449128a 0x9f444b8813132a 0x564125827504fe)))) (q (q (q (w 0x77c484811707b6 0x2c4c6098a891336 0x155404582ff0986 0x24ca003c215014a) (w 0x2212029cb131642 0x255c2e784151336 0x1b416889e68187 0x1bd444381ef0982)) (q (w 0x17d43b4877309b2 0x2b1a062c5d5042a 0x223c062850d0a36 0x2214444841513b6) (w 0x8542c685b30b5e 0x24ac3bd82c0818b 0x265457585e10522 0x9d413f8885112e))) (q (q (w 0x3142e78a89082a 0x1c02980c30496 0x85405285550116 0x1cc2288b00800f) (w 0x114437c83a280a7 0x18fc3d940c380e6 0x8de2d685cb018b 0x2d7c3b84239800e)) (q (w 0xa342fc8797006e 0x17f43bc86ab0bb6 0xde22382670a46 0x7ba254c27303d9) (w 0xdc44b84c383c2 0x1d419c846f08ce 0x2ce45148be900da 0x2d2c5b383a1022a))))))))) (q (q (q (q (q (q (q (q (w 0x1b1c37a87190582 0x17f43bc87730eee 0xf6c29182670186 0xde2238117070e) (w 0x1d610a809f1075 0x27c44b8b8d11a5 0x22c01b80751712 0xf6c10a80a516de)) (q (w 0x16b42e58637070e 0x1201bc239000e 0x16b403ac5cb0c6e 0x1c32003c007006e) (w 0x242a003c00716de 0x1eb201bcc0f1796 0x146c5c0409f9796 0x191419f88848187))) (q (q (w 0x1fdc08580c3111e 0x221c125808509b2 0x174417281eb03de 0x2204444853b081e) (w 0x16342d985af1626 0x8540038037013e 0x22a40528b6f0116 0xde23680a8800f)) (q (w 0x28d2045c4d90185 0x168c01b409f8b5a 0x1e003878a806f 0x17cc243855716f1) (w 0x17543b987150f02 0x2961ea844708da 0xc5a054c41513b5 0x1862085c1130892)))) (q (q (q (w 0x4562d082990a8a 0x81411cc1010611 0xc260a984d30402 0x218a18bc2211171) (w 0x148c52143db974a 0x155e0a982048a27 0x1c2fcc3190f15 0xde1f08036800f)) (q (w 0x254a300cb530781 0xf02326c51b16fa 0x25ec37785f50afe 0x1284265872d0e66) (w 0x297a33ac5a70a36 0x1eea345c6f51646 0x77c50146f98c7a 0x53c15582008e37))) (q (q (w 0x58402e81ce8e67 0x6dc2918a828e6f 0x142e984e306d6 0x1c243d987a50f26) (w 0x1cdc00d88a9145e 0x18f431b871b04f6 0x77c0f5824b0e66 0x58a399c5ad0c7e)) (q (w 0x19d239bc9c7002e 0x138c2a787070112 0x1c3431184c105de 0x28bc38487a5000a) (w 0xeb439b81490036 0x92c4ca873307f6 0xf4c31b81eb03de 0xfee2d681df0b9e))))) (q (q (q (q (w 0x188e455821510f9 0x19d64478215117d 0x1cce24689bd0bf9 0x22a239bc25d0ff5) (w 0x1be41fd87718e92 0x8121fdc0070632 0xed237cc0190036 0x1c942fe42e985d2)) (q (w 0xecc16884370966 0xfec3c5477b876a 0x1ddc38c8a2887f7 0x111c54085fd057e) (w 0x143428d8b588f53 0xdac1f287a8915f 0x113408987328f53 0xfee1fd89808e67))) (q (q (w 0x1dcc37a872316ed 0x25c43b048d38bf6 0x1b0a473c51f0286 0x1652361c11706d6) (w 0x854458492d8736 0x85444149579102 0x1bbc2c349719166 0x85444445878782)) (q (w 0x25b453149819172 0x26f62ea86169333 0x159c0d3c1a702c1 0xc5602f83148acf) (w 0x1d7c2a9832f06b6 0xc52197c5670ae6 0x15c41a5835b0086 0x1c558832f0ada)))) (q (q (q (w 0x1284368431587f6 0xb5c2d182ef09ba 0x1f7c3f287e10fce 0x1b4a197c7db0fde) (w 0x13742508535160e 0x1f9c19782d705de 0x1f6c3ef87e50fc2 0x1b4428683ce865f)) (q (w 0xbbc26e84a10da6 0x85444343cf85ae 0x255c4c083cf116e 0x165c197862312e2) (w 0xfec00385cb1562 0xc541ff840b07a6 0xb9c260432f8ba2 0x83c04687d485cf))) (q (q (w 0xddc173832e811b 0xc5420581a706c6 0x270c2e883fb000e 0x83e08183d0834f) (w 0x40610281010401 0x270c0d381c702ad 0xbc0b141c79562 0x28442bf83bc805f)) (q (w 0x71c01742e788da 0x69e0d381cd000e 0x290a0e3c1fb0995 0x128453f431592ce) (w 0x464246432f89ba 0x16cc269437786da 0x78c53943cf82a6 0xbe02e802e8acf)))))) (q (q (q (q (q (w 0x1a2c02ec4c10e0d 0x1e4c13385f70ee6 0xb2c19885ef1712 0x1be42238333145e) (w 0xc6445485b303be 0x69c1fd85d50c86 0x69c32387b30f16 0xfec47580070f4a)) (q (w 0x1eb40d38643000a 0x301a311c5b3178a 0x175423686d184d2 0x22a43d98aeb0f1a) (w 0x272404288eb0e1a 0x144d783d30c8e 0x1c4d7841f0c86 0x1e2c0d3864707f6))) (q (q (w 0x231a0d3c5f90c46 0x78444b45f989ba 0x69c3b8462383d6 0x28ac56c41a78f16) (w 0x255e0398a628ebf 0x130425f83ad069d 0x2e8a1a7c5d11396 0x1d821d6c4e30a76)) (q (w 0xf1a4b8c1430a3e 0x28c11249818b26 0x272e2d98994938f 0x78c0a782a30401) (w 0xbe600e82f88547 0x2c924ffc96716e9 0x25ec2f94a038b06 0x29562de84d49453)))) (q (q (q (w 0x29fe25084dd0969 0x2a0e47983ad1239 0x2a2643083ad10c9 0x23aa562c58b1709) (w 0x9c5da45ad8b5a 0x3e405040418082 0x2bae03680b88143 0x25fa583c02d0049)) (q (w 0x1824286843713f2 0x181e16b85890c0e 0x2cb24fcc65b150d 0x196436786e305e2) (w 0xbea367c3890716 0x7417e42fb803a 0xe0600e838085fb 0x1e2a00ec01d1785))) (q (q (w 0x2143d64b1380fe 0x3f62d980fc962b 0xbd2562c40d1589 0xf6429742f5802a) (w 0x2c862d78b208a5f 0x682077c5df01dd 0x16fc53541a1971a 0x25fe26e897e94d7)) (q (w 0x29ea3a5c2690e95 0x1be407d4a7b89b2 0x166088805881f7 0x2a5a1e2c1590789) (w 0x177c1c64a9789c6 0x2ae18580aa871b 0x1cca185c3d51549 0xd5c3dc45df84d2))))) (q (q (q (q (w 0x1ee62d18a8e8e67 0x2cda547c35715e5 0xd5c5ec4aa587ca 0x2c961ac8bc895e7) (w 0x28da173c5a305cd 0x168c2b54a3786ae 0x27c627d89f08ad7 0x10ba0a5c5a10295)) (q (w 0x2cf44e7442f86ae 0xb1e1638b1a939f 0x2cba0dfcb49037d 0x7045e64b1b9666) (w 0x1b9c29d83749657 0x1b3417983390caa 0x1224243805504b2 0x290407983590022))) (q (q (w 0x1c6451e8a110336 0x1dcc37a83a10eee 0xe1c2d1846d077a 0x267c5bc83d50dfa) (w 0x111c2ea85f70eda 0xbce2de899481e7 0x27c24bec26712f9 0x2cd421749f1827a)) (q (w 0x28f62d28b1a885f 0x21ea1e6c3530799 0x10645ed4b1b83be 0x1a6e34d811c965b) (w 0x17ba254c07f0951 0x17be51783330662 0x2c02597c5b3155d 0x2cde228838707ae)))) (q (q (q (w 0x25633b86850129 0x262259cc29710f5 0x2ffa59ec27303c2 0x234a5a1c96d12f6) (w 0x7c25a4c52705ae 0xf439f4b4f83c2 0x186c0cd86168e7f 0xb5c1f58bfc8c2f)) (q (w 0x111c1f38afa96a7 0x2d664b18a0e95f7 0xd2e2b8834b0ad9 0xe8a2b6c2d713e1) (w 0x1bc3d849f1870a 0x20c41d6883680df 0x860108aa68f63 0x2246448863f1109))) (q (q (w 0x7c2553c5750be9 0x106c17c41f18b22 0x146c25d4591880e 0x24dc27b88f696bf) (w 0x13c427d88f296cf 0x13644174b6796ce 0x24fa5b5c82d1062 0x24da5bcc4df09e2)) (q (w 0x2dac5bc893509ca 0x221656a888496d7 0x208c41487b1105d 0xeb445c47b19056) (w 0x22d445d88ab1182 0x2d9c277882c95ab 0x17545084b798aaa 0x21b40de881696fb))))))) (q (q (q (q (q (q (w 0x2e761318876970b 0x2e96116822710b5 0x17b62f685eb0aa1 0x29e458f82ed1609) (w 0x215a53cc72b133e 0x2c16106885b0426 0x3ca58fc5a310c9 0x1dcc5294bb584c6)) (q (w 0x1abe35886af12de 0x13c40a082dd16bd 0x1ac603f81f28283 0x2d7e40c82171065) (w 0x1c8c3a3836b0ab9 0xbe22aeca6709de 0xbe25e1c41507fe 0x24a25e2cbed1796))) (q (q (w 0x27ba541c9351506 0x55a4f7c4ef06d6 0x6ec1604bc9898a 0x2f3608c865a8377) (w 0x296a5ecc27503d9 0x12a43c64be98b7e 0x2043c64bff83c2 0xaf41598be6981f)) (q (w 0x2dfe1338b7e9827 0xf0a60bc2711335 0x28ec2f943c38112 0x306e16b851b0742) (w 0x2d0256cc9d315b1 0x35406c4c1f80fe 0x36629185f481ab 0x194a610c2ef0779)))) (q (q (q (w 0x148c5c0465380ce 0xe1c2a34c29836e 0x11561b884548a8f 0x296e2df81e314b5) (w 0x307a615c6a30f69 0x14743994c2d84fe 0x143e0e081af0a1e 0x106428ec6450b99)) (q (w 0x30ce16983a0985f 0x81261bc5af1341 0x16644714c3983c6 0x24c41ff89249877) (w 0xffc5564c3d929a 0x31062b284be987f 0x21ea621c5a510f5 0x592622c5a5135e))) (q (q (w 0xba02fc05f00c6 0x79439740638806 0x271c0a980630b46 0x28ba031c0a3188a) (w 0xc5a397c5e90df2 0x12ca031c5a100c6 0x18c43d431792de 0x2e541d840638b4a)) (q (w 0x166403188e28763 0x2e5631b88ea80c7 0x1fea031c06311d5 0x3116136881104c6) (w 0x22fa623c2630009 0x68644b81a1049a 0x97c45f826b107d 0x223c2d589249893))))) (q (q (q (q (w 0x31362d5870c9897 0x22ca627c5eb11d5 0x223a628c8770b56 0x111c60d4b9d973a) (w 0x22fa629c5790aea 0x315644b824d04ae 0x226a07dc70501f5 0x1c14513489b8e0a)) (q (w 0x18ce3828632944f 0xe62527c705149d 0x1c142f343998e0a 0x1c162ba8aaa8bcf) (w 0x250a555c70f08ed 0x169c4414c578b4e 0x315e62b892498b3 0x316e44485ab123d))) (q (q (w 0x24d262cc5a918b1 0x246a62ec91d0b4e 0x20a262fc92b0b4e 0x2482630c82f0b4e) (w 0x2472631c93f0b4e 0x23ba632c8870b56 0x23ba633c87d0b56 0x22e2634c8f50b4e)) (q (w 0x316a635c8b30b4e 0x13ec4ff4c5998b2 0x169c48549ff86d6 0x169c4934c5b9222) (w 0x52414481fe98db 0x31c620585ce98df 0xfea636cc6d1289 0x18c4e38c738146)))) (q (q (q (w 0x271e00d82ca80c7 0x7fa63acc531155 0x220263bc0190036 0x238a63cc90b0b56) (w 0x78c2ca406380c6 0x78c51645958bd6 0x27ee1be89fa8bd7 0x13d627e84f511e5)) (q (w 0x23ca27ec14f0095 0x822516c4f909da 0x2652104c2a703c6 0x13cc47b49958b2e) (w 0x1c22516ca2d126e 0x79462a4c7b8b36 0x18e114806298ab 0x8a63f785a10fcd))) (q (q (w 0x31b42d085a3123d 0x31f6031878a98db 0x22ca63fc5970b9d 0x20da640c829043e) (w 0x32164608c83843e 0x29946404c878b46 0x32062cb8c7d190e 0x1342512ca250fa9)) (q (w 0x168c3f04c419882 0x10645564c878fde 0x320664088e29913 0x26bc26ac59109a9) (w 0x165c6368153190e 0x18c17982289917 0x323e20389ae991b 0x238c0318c8b191a)))))) (q (q (q (q (q (w 0x16943e84c819902 0x168c4414c8b8fde 0x23aa559cab30b4a 0x16944444c8d9886) (w 0xe8255acab50b42 0x32462bc82d707ca 0x28d2640cc811919 0x1bd45704c8d8b2e)) (q (w 0x324e2fb8ae18ee6 0x89264ac41b1559 0x1f6a64bc59714d2 0x1fb451287e913fe) (w 0x18c2ba87cb0fc6 0xbe42cb84d10a6a 0x26d64da85f493ff 0x165c4ff89a10ea5))) (q (q (w 0x209a4ffcc8d192e 0x20d4418882d18a6 0xf4c604821f1056 0x27fc11285cf1342) (w 0x32046468597192e 0x289609180bc93ff 0x2892604c0290095 0xf744764a258052)) (q (w 0xf944774c979216 0x27fa64bcc9707aa 0xe6a4ffcc8117c6 0x78c2ca8247019e) (w 0x68612581a1188a 0x1dcc28686f513ed 0x18940d085f716ea 0x13ec1b585350c42)))) (q (q (q (w 0x22fc45584d1088e 0x2ab431b841b0b22 0xf542bc85751386 0x18c3ea89a11162) (w 0x22fa0d0c8b30b2e 0x173c31b841b18ea 0x165c4d088b10b96 0xf5445d81a1116e)) (q (w 0x18c3ea89a11162 0x2f8c45a88b30b2e 0x68664089ff103a 0x165c1cdca650449) (w 0xf9462941a18342 0x18862038aac8b2b 0x18963f085a70fcd 0x27de630821f18d5))) (q (q (w 0x27da4ffc2cd1371 0x17321cdc5970736 0xe6a1e4c4070792 0x165c5ee41a18342) (w 0x68664081a1044a 0x58c52a801d135d 0x324c62e401d82a6 0x31a462d8595088e)) (q (w 0x31fc1e9841b0826 0x18dc6318c5704c6 0x31ac2bc85750c7a 0x7462f80630c4a) (w 0x111c5518c908737 0x2ac22cac57504c6 0x743128bdf0736 0x2dbc3ed401d80c6))))) (q (q (q (q (w 0x7464783fa8737 0x764718c810342 0x59a0d0ca4f12bd 0x16ac48d45cd949e) (w 0x313443d46259122 0x257e2ba8c0a9123 0x22446468a650fd9 0x3204031859704c6)) (q (w 0x16ac3f04891803a 0x18c53485ab8fa2 0x111c57049f78b2e 0x325c632857912be) (w 0x183431f86250b2a 0x27dc6338a351896 0x18c2d589a118f2 0x31f22cac9c30b2e))) (q (q (w 0x22442ca859714ca 0x31422cacc81003a 0x165c2ca87d514ca 0x1f9a2cac01d00c6) (w 0x31622d5c7d10b52 0x18c2d5859714ca 0x76471801d0b2a 0x2482031c3fd1461)) (q (w 0x7fa2cac94b0b46 0xb341cc45ab82a6 0x18fe113801c8c4b 0x20823eac0790215) (w 0x187c011463f8c7e 0x265431f461f861e 0x31ec00e859f10f6 0x2c7c439401d803a)))) (q (q (q (w 0x2c644a7459f803a 0x23ac2d1870c8c7f 0x26563218ab09123 0x27de40985a31009) (w 0x28c647e85a311dd 0x28d648c85a31215 0x238a52ac12301f5 0xe1c3ea4aa3880e)) (q (w 0x2b862ea8c068fab 0x16f458cc5e9145d 0x2c452a4b1f83c6 0x2f7629c8b788163) (w 0x16f40f186f9163d 0x3a408c89f8963f 0x8fc2828bb9090e 0x1ae433c8719047a))) (q (q (w 0x2c443c3877f0f0a 0x17840e9824d0522 0x2f744d98b1f112e 0x16f4536883106d6) (w 0x208c3c7881f104a 0x20a4413838708da 0x1e3c5da88348f1f 0xf4c10f8829104e)) (q (w 0x1e3e20985910836 0x29045dc80eb037d 0x1c8c37e87190e8e 0x299c29f871f0e4e) (w 0x10e42f3850d0aba 0x4fc16b89b7086e 0x13ec5528539116e 0xf4c53688bb06d6)))))))) (q (q (q (q (q (q (q (w 0x11b4455879d114e 0x189a075c8b1070e 0x1dfc3c2896d0dde 0xb5c5f0413f870e) (w 0x4fc56d89bc837f 0x11b407588bf088e 0x22cc40e88b11156 0x106c2de83d30f1e)) (q (w 0x2afa075c4130b22 0x20e421b85e70a5a 0x21a416b856d136e 0x29b4436853906d6) (w 0x218440b83d310e2 0x224608452d90c6 0xa2415a82030912 0x2e3c09f81e316fa))) (q (q (w 0xe1c29680f3088e 0x2194430886308da 0x16f41e980eb10b6 0x1ecc20985910836) (w 0x3ac642887281d7 0x1dfc4f9877c81d7 0x14e409d8b11105a 0x29b440a88971062)) (q (w 0x209c41a828104f2 0x16f410f88291046 0x20a407988268277 0x92c09d821f0abb) (w 0x179e10f882a8277 0x22da09dcc830276 0x20fc45d85390ada 0x3cc45f828114da)))) (q (q (q (w 0x207445a88b11156 0x189e12588c11166 0x21b429c856d10d1 0x21c41408a6d1072) (w 0x2194430886301e6 0x4ec4338873102e 0x16f4075824b0c4e 0x3ae20985910836)) (q (w 0x1fc409dc46d0fa9 0x104c10f8829104e 0x44c570462787a6 0x1f562ea8b368f1f) (w 0x179e64186270bcd 0x29b462280f3117d 0x1bd438a8bfb1176 0xe1c03c84490746))) (q (q (w 0x22c445587fb08da 0x179c46088b3116a 0x104c20d85bd07a6 0x2e1416045e781d6) (w 0x21c42968a6d0496 0x78c101828916fa 0x2904588808910b2 0x1c7437e899f0d8e)) (q (w 0x44c22484890e22 0x218c3fa846d070e 0x219c42d887310ca 0x164420980eb0bce) (w 0xf4c55188e30836 0x16f426a40eb8b7a 0x3ac47184d582a6 0x14b603f89c881d7))))) (q (q (q (q (w 0x1124236813f1421 0x28bc3c6870d0ba6 0xf4c057854f0512 0x101c2de81df0df2) (w 0x2b8c4c98a408bcf 0x1754292462788da 0x272240fc925123a 0x286448b48258bce)) (q (w 0x158c28f851b108a 0x44c5dc87170dca 0x11b45b381bd06d6 0x209c489890f1006) (w 0x77c1e988251216 0x16442098539080e 0x1c5e20d87a50836 0x112416b89bb14b1))) (q (q (w 0x24f44a583870226 0x249c47e89191026 0x14e420383d30e2e 0x1ecc20d85910826) (w 0xdac4db47178a5a 0x11b41c3844905ae 0x22ac3fd88b71176 0x230445988b51162)) (q (w 0x101c1e985390e2e 0x14b420985910836 0x2ac42de8c408e2f 0x106c2f387a4904b) (w 0xb5c4dd84888bcf 0x23ec49d81130892 0x11b41c380f31022 0x20a440f88ee90cf)))) (q (q (q (w 0x219c3d78901119e 0xf4c2f381ed0496 0x179e20d840703be 0x207e08985d50da1) (w 0x200c48b886788da 0xf4c41285e71216 0x16444ca8413080e 0x2dec60b88548bcf)) (q (w 0x176c37b889712de 0xb5c29283a10afa 0x9a4412893d09ee 0x204c4a883870892) (w 0x20dc49388fd1232 0x179c3e288e91212 0x164420d840707a6 0x13422f3c9950826))) (q (q (w 0xb5c49484bd0aca 0x1dcc37a83a105a2 0x175422882690bee 0x24344038931070e) (w 0x179c499891b11e2 0x106c20385bd07a6 0x2ac44ca84130b22 0x2d04057854e897b)) (q (w 0x4fc30d824b0512 0x11b422485d501e6 0x22c445587fb117e 0x12f446088b3116a) (w 0x104c2968717132a 0x12f61e984070836 0x179e03f824b1681 0x225c0d889d31621)))))) (q (q (q (q (q (w 0x228c13e827510a2 0x12f447147178496 0x300c5c144bd81d6 0x3ac25e87c582a6) (w 0x88c42f40eb8b7a 0x2e3c62a8870897b 0x204e0848488900f 0x27cc4b68aef14bd)) (q (w 0x98c41a482585ae 0x99c41c4855902e 0x205a12fc25f10e2 0x1eb2451c223045a) (w 0x2c4445240818102 0x2c443fc48bb924a 0x2b443d748e9900a 0x2342484c011002a))) (q (q (w 0x11b45d8435586aa 0x22a445180ea91a3 0x1c6452c493185e6 0x112403c8ade927b) (w 0x175423689249297 0x12a24b7c6190c3a 0x157441a499383be 0x1cbe0ef872e9367)) (q (w 0x2fd24dbc22d1041 0x123429a89bb8356 0x1b1c38c86190582 0x26dc07549bd933e) (w 0x274e05781ee81d7 0x22a2368c1130da1 0x6a426940eb81d6 0x3ac2de87c493f3)))) (q (q (q (w 0x55410140eb9262 0x1f1600b8c0882ab 0x24c640582ef1001 0x2eaa508c8a31151) (w 0x187408483650a8a 0x267c24484870c36 0x1d9438c83770eb6 0x297e236870c86cb)) (q (w 0xad656082b50911 0x121c07680550235 0x242a076c6170912 0x200a08dc9230826) (w 0x1ec2533c80f0826 0x101c2d9841b14da 0x2844075821f1066 0x20d4203855c8f63))) (q (q (w 0xe7410f883310aa 0x238c20987ac90ab 0x28443d888eb10aa 0x3cc22382b48f63) (w 0x172c3218871056b 0x1bf44c887110f02 0xe1c177886d077a 0x2184544886308da)) (q (w 0x16cc20d841310ca 0x21bc439886b080e 0x284407583d30f62 0x9b407647b18f66) (w 0x308c2ea80f3088e 0x1c443c085cb0c86 0xeb41de86fd1322 0x11b41c38ad505de))))) (q (q (q (q (w 0x104c45988ab1162 0x22e420385b30836 0x22b43ce88c1116a 0x28443d8885b117a) (w 0x9b607583d30146 0x55604d81551705 0x16fc0aa47b183be 0x7aa0aac1df1246)) (q (w 0x203c08981550e2e 0x77c0758c2d045a 0x16fc3d8485584da 0x3ac11681548f63) (w 0x179c407415584da 0x8b44a680f304d2 0x556136885502aa 0x8b449183fd1229))) (q (q (w 0x44c38b8b4090ab 0x8b448a8a670106 0x1ec238bcc2d10aa 0x21523d8c26d01d6) (w 0x307c401485582aa 0x29dc125891704d2 0x2ba2508c1df0496 0x2b0c08489cd0896)) (q (w 0x1b6437782c10042 0x1dfc3c286c712f6 0xa4458881b10f0e 0x9ec44b88510043) (w 0x1ef4470890504e6 0x44c6034aa58496 0x92c5528a67157f 0xbbc5a085410a8a)))) (q (q (q (w 0x23e404184eb1746 0x25344ec89150baa 0x2154236822d1282 0x3ac1e981550e2e) (w 0x150451b415584da 0x1c6408a8619091a 0xb0435e86c5133e 0x266c13e88470362)) (q (w 0x2014089844917ce 0x1ebc467891f11de 0x106c20383d30bfe 0x225c14885e1185a) (w 0x44c5d047179362 0x1bbc468893110ab 0x1c5c2368b110f0a 0x26c444b85e10522))) (q (q (w 0x1c5e20d83d3185a 0x15044b78a5d0991 0x26142468a37094e 0x45429688050226) (w 0x1ddc395899f0e32 0x13ac1258ae90eda 0x23bc4cd85d5088e 0x24943d788cf123e)) (q (w 0x16cc20381df07a6 0x23424b7c7170836 0x250c47d86ef05de 0x92c58880f30f0a) (w 0x77c2548c1f112e 0x112432f88d0930b 0x204432fc2ef0226 0x17fc079894311f6))))))) (q (q (q (q (q (q (w 0x1c5c4b7846d130a 0xcfa38bc41b07a6 0x200c42281130362 0x21124b7cc2d04fa) (w 0x12a45b688970042 0x232c3d588ff03be 0x8455f88028043 0x15144b789170baa)) (q (w 0x13ac5d182ef0a82 0x23b4488846d0496 0x104c38b811b1336 0x5542e084070836) (w 0x8613680eb07a6 0x2d0458882751035 0x42c388806d133e 0x20a423683870912))) (q (q (w 0x1fc408984490f62 0x8413683d3185a 0x206c25487f08237 0x1ec42ae825304d2) (w 0x77c1ce811b106a 0x171208dc02104da 0x1fc20aac781132e 0x9d413988350f1e)) (q (w 0x92c0aa8b111036 0x20a456b8b4108da 0x209c1fe84110106 0x8413683d30236) (w 0x17fc4d9411b81d6 0x1e0458888971362 0xe1c17783bd1322 0x20a4411882708da)))) (q (q (q (w 0x20cc203841b0826 0xf4c010882f0236 0x863d9826d01d6 0x40c03689f107a1) (w 0xbec0d282b103de 0x10144d88b830406 0x77c1e985bf0136 0x19dc2ee86168237)) (q (w 0x1a0c34280ef0e06 0x19408880d30672 0x121c1d183a116b6 0x11b41c3852f0912) (w 0x1fec224811b1166 0x22b40fa80a3185a 0x267c37e879d114e 0x1c643ae896d0eb6))) (q (q (w 0x207427485c50eca 0x3b2069c3d31172 0xe1c06ac48901aa 0x1ec42fb88b308da) (w 0x34c45f85d5088e 0x267c4b6897b0e32 0x17143ad875d0eca 0x22b413683d30146)) (q (w 0x207427488b50f3a 0x34e07580211172 0x77c06989731161 0x3ca069c02104da) (w 0x308c2ea844701aa 0x25b438887810b96 0xef437f86fd1322 0x3561c382ef075a))))) (q (q (q (q (w 0x22cc45588b108da 0x101c2d9841b0826 0x22d445c80d3117a 0x28c01088ad0f3a) (w 0x7ca010c0eb07a6 0x8b446040d384e6 0x3b60108837129e 0x1b843e381df145d)) (q (w 0x5245c940ef8b66 0x2a445c1857d0de2 0x272403680af1602 0x3bc2ff8951088e) (w 0x24641c384eb05de 0x106c209892711fa 0x251407684070b66 0x9b40108933106e))) (q (q (w 0x12a010c0eb07a6 0x2d401382cf041e 0x80c10280b1034a 0x2c604d85bf0df2) (w 0x238a076c5e11651 0x150439940ef897a 0xf42088c619022a 0x59208dc465059e)) (q (w 0x7fa0aac2b1033e 0x3ca0cfcc7709fa 0x267c07641a584d2 0x9c09180b481db) (w 0x83e1678734840b 0x92413b833302e9 0x80c0668a050b12 0x81463b81ff033e)))) (q (q (q (w 0x3bc454417583c6 0x186c63784ca84db 0x1cac1de857f0b06 0x1fc05843bd8dfa) (w 0xd942e240b183be 0x23ec40884e70892 0xd6456088e50f82 0x26c444b44e98c3a)) (q (w 0x186c2f084e909d7 0x139c4d244e987a6 0x1e0438c89970b8a 0x13a61e984e90f0a) (w 0x17844a189b11141 0x44c2248be70baa 0x13a61e984e91016 0x245c2f089b11139))) (q (q (w 0xd944cf844d0c36 0x1eac47f83d30eb6 0x200c27385c51196 0xf4c274891111da) (w 0xbec058811b0512 0xff420286f90406 0x77c01080eb0b7e 0x77c4b9841c8163)) (q (w 0x201208dc26d0162 0x42a1b2c90b1346 0x1b43c687ad070e 0x204220ec2751682) (w 0x1d6c4cf89a3056a 0x301215ac7650e32 0xad448b88031422 0xf4c4c98365083a)))))) (q (q (q (q (q (w 0x1d9438c875d12f6 0x2b04144819e856b 0x81405a88bb023e 0x2272274c07f185a) (w 0xd944748b111346 0x267c38c82b509d2 0xad61e9875b0eca 0x99413a8ae91249)) (q (w 0x287c4bd884703d6 0xd9449084490e26 0x42a274c90b100a 0x151640884fd9646) (w 0x17542238c1301e5 0x200a2aec3870a8a 0x15762ae8917103e 0xf4c4c984e9083a))) (q (q (w 0x7f40aa44e983be 0x2d408f8a55033e 0x2d60ef807f040a 0xd9444f80ed0e21) (w 0xe1c27e88e881db 0xa8425f880882ab 0x7f64e889a2833f 0x25ac487415582aa)) (q (w 0x77c0cf81551226 0x13a405a80ed0aba 0xad42e28af909b6 0xb420881df07a6) (w 0x5565d782c081db 0x840588a5f01d9 0x202c0d2894281db 0x24441e98993083a)))) (q (q (q (w 0x7f4405419f88da 0x67c45080b51622 0x3b4488891f08da 0x2c408d8411005a) (w 0x9b401080eb07a6 0x179c079894c8163 0x2c447140b5985a 0x3b638c87648163)) (q (w 0x2c208dc4db0cb9 0x22a413681df13a6 0x67e4cf83bc8163 0x7f632786a10299) (w 0x12a058c0b10f65 0x28040ba82a50df2 0x1eea0bac20503c6 0x1bbc46842a1875a))) (q (q (w 0x1e9458882ef0f0a 0x101c1e9870d0f5a 0x5d444b84130836 0x1c2405880210b66) (w 0x4ec3c6417581d6 0x5d442f870d0f5a 0x2c4209840707a6 0x5d6544886c8277)) (q (w 0x218c3fa846d0cbd 0x22a2152c86510c2 0x101c386413b8276 0xeb42e687ba856b) (w 0x25c00c841b0f4a 0x2c401082b50166 0x8607587090276 0x2e7c53684470009))))) (q (q (q (q (w 0x1e941d682ef0f76 0xad4236806d0f5a 0x1c24209841b07a6 0x2c42d980eb0042) (w 0x1e342e988548043 0x153c14487ad145e 0x104c1e9807f015e 0x27242d981df0df2)) (q (w 0x35445840af88da 0x22b43ce88b91156 0x8415a846d015e 0x16cc07583d30146) (w 0x1ecc05884130836 0x1ce42a4402191d6 0x2c632e85f6815f 0x2ce2c982cd14d5))) (q (q (w 0x2e405b805b01f5 0x189202dc5bf0136 0x2dea06ac5bf0136 0x214a075c4a109be) (w 0x2c44432413b84e2 0x26dc47142b590b2 0x2d402d892286cb 0x22a205ac1df00fe)) (q (w 0xeb442743bd86ca 0xe6220ec8471086 0x842e743998136 0xc8a1dec3bd0b66) (w 0xbbc5dd44e986fa 0x67a27ec32f07ba 0x1cba0cfc6fd0786 0x24c446843c38b66)))) (q (q (q (w 0xf544d1455d9006 0x107620e884c8b9b 0x1d6a0bac17510d5 0x30e415845e7833e) (w 0x6c022804718ee 0xb44fe46178032 0x197e11188e28c4b 0x1a1604d80b30405)) (q (w 0x11b42f3c5e70b89 0x185c31246f985de 0x1be627386f88dff 0x1c3238bc01913f9) (w 0x5c05c472f8b7e 0x24c4273819e8e6b 0xb44f1478f9002 0x1ec64fc804a8f3b))) (q (q (w 0x3b624480ed0b89 0x179e27382ef0bcd 0x22aa3fdc0170595 0x9b240fc5e70c4a) (w 0x1c22136c021135e 0xa8638687a50542 0x24e448e86f911e5 0x2c8c53146f9992e)) (q (w 0x1d744b6852d100a 0x248c48588ef0b8a 0x13f241bcc9703be 0x2e4527808915da) (w 0x22457544fd81f2 0x1bf44b6852f13d2 0xb5c2e2875b0eba 0x25c07d8bf690ab)))))))))) (q (q (q (w 0x77c0b38a4f039a 0x247c26d8836839b 0x30b44a148379246 0x734150489d9016) (w 0xbec1cc861704da 0x7363d98021077a 0x16fc41b87531239 0x29842f389148543)) (q (w 0x13f40cf806d0de2 0x1e3a0cfc46d05de 0x2c442e688990952 0x1d6c3b2899f0e32) (w 0x77c47c88ed0b8a 0x4a405d44a988da 0x6401f804500fe 0x77c254819f03de))) (w 0x33f 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372529668),(2,2064508),(3,136902687924376),(7,193140408490553001469529890820),(14,974901),(16,9371954915070277001334),(17,9740061028098951421956),(18,8412688191692790612104),(23,109962505535640),(27,4686035998007800537113),(30,14942214005766452543494),(32,65289890285401574774874257),(37,95668115996806),(41,309521885305853122939820679193),(44,1062181872851422762905601449992),(45,7969961814379671527572),(46,1605732),(47,114910307860625),(49,1139528917520195737),(50,10256632915856673923093),(55,12544200349672429264915),(58,140204444663932),(64,86321931657300),(69,314474553079809160235083857968),(70,12215287960),(73,12080128025),(74,1744480360882367976155257424183302),(78,968378385771675807),(79,17114833145),(80,65289890285392778077831304),(82,126941897095542867908812885),(84,139104932864201),(85,102762089251003545854091273),(87,14462814868921438257198),(88,309521886523486862689130184764),(89,972895729294401689),(90,41210449322947544885583093773032497237),(96,25942680003081725013854013281011702741382419578886),(97,314474553079809160784839671856),(98,141304358969440),(105,102816485187732),(106,9371954914522668916889),(108,14020088513050473627693),(117,13134644787066249257001),(118,299617156656100326264904810528),(119,16644472897),(121,4686035998007800537148),(124,972864940955304072),(125,9076622340864248823952),(126,1112489721328312415),(128,1107986125593821343),(133,240188780625134525141582323732),(136,34894767854672817126366638836999545505940800405510),(138,14093884496543895527471),(141,14056963984599689240664),(153,124825206662251983023669283),(154,13134568226422339739683),(157,9298010296295671955500),(159,7768455061367780650036838387064905),(160,107599010140682712871411717),(165,2576168111189339567418230960414761),(166,10846928735012546469922),(170,96720301181192535416471584),(171,126456052433063),(186,594280739987717655566857543732),(207,459517520142286553462420842451730777817589385273823852818349310181270872220426305),(208,72846303851795112734556294),(210,38388006895679902000357405),(211,136905372278936),(221,96716463925156081215733777),(223,126034243351507530727178313),(227,886400735277397600362400505879),(230,42207978908453702572315383212494807158),(235,14499438109751106387972),(248,9335115471767989559444),(254,1338772745269375909803418336673796),(255,104465886920854),(258,6235706646178032681105),(259,1416267480067549217976298903756539765817999366),(260,9408947465916823945366),(262,12214247465),(263,120960574455942),(274,11275534389),(276,1144040759390822424),(280,10201538601),(283,17114800224),(284,1157556508693053591),(299,98964435607611),(300,14610172612439680614406),(303,1135006073687121981),(310,9371954896378378002550),(334,14093884494345543311407),(335,65139919988403118505392991128179048454),(336,337601152565419970902828018657814790283350),(337,1107988324952694953),(338,2386468328924276746588572925818899566940397620),(343,105015844192401),(346,945850874408379425862156034100),(355,3791270979592536053018604915250385118984011782),(357,1613958),(358,199),(359,1728646),(367,11953868503918762827780),(368,11953940561512800755716),(370,15369674953),(371,945889557857517473087800000574),(372,8412688192243150422164),(373,125358554316997),(376,179226167279687),(377,15503646889),(378,3763523139640452431888),(380,14362935495),(381,15436677319),(382,15436792007),(388,77682560748757970360615081),(389,37783433305408145155653652),(394,1711493761006018620),(395,15680218908594258329668),(396,1474585),(404,277332120402588647808542720046),(405,1679494),(407,108203214751036999385817126),(408,1794182),(409,1925254),(411,128657491853447),(413,12544182333624384331796),(415,5131917625767301738456255799099424),(416,12544182333624451440660),(418,128452353245149422426816524),(421,1153054011731583152),(423,1153058409174073525),(426,30830265051100522454581254),(429,1008921229187940496),(430,16711876807),(431,1144037465621479582),(432,1080995317913796782),(434,16644374593),(441,12396644407632368042000),(442,12396716465226405969936),(443,106389051208817216156344337),(448,16712130759),(449,1080987069898653840),(454,38387564200845929960104009),(457,14499546213186808733714),(460,628947897159993720095179727001),(461,1121514514916376600),(463,107598235323379625314517013),(470,4685981958111478079561),(472,5192923331760982463072209833967816),(475,990909029164671124),(478,9371954896377572696182),(481,1139547607473250485),(482,954865385785491497),(484,77078208586985036366405785),(486,34894767849227468366422464835095647484215759716358),(487,1121527164602605737),(493,116560312827929),(503,963853891261898837),(509,140204444033176),(526,594280739987717651168811032620),(535,56494705102122083458993476406652141588),(545,980563363679057017564230549533),(553,8855464068462991482920),(554,106389641527147773028442129),(556,9335038908376978964628),(561,9298154428528259072029),(571,12913288357382577635358),(574,1008928926708973726),(575,1008923978503233625),(589,72846082666534654119772313),(596,12455179897560275786876634058151655486291859783247268355309633),(606,12080586817),(609,12550840468),(618,9187518999530573209753),(628,8892303531561723240584),(629,139100503318586),(634,1026930674324283433),(639,124826092412250233525387314),(643,126941712560545388294848554),(647,21103786615272209641360240988515606534),(649,14020097521898995810349),(650,1711436585059000380),(654,1139547611433017560),(658,170161456236168507727740851050985552158726),(662,100617461932185),(663,12618117933655130808342),(668,9372067517708566831302),(673,115457101795695841316945967),(674,343034703250365789115239926824893713891393),(675,12544673229832528257109),(676,13503584177088541573166),(677,13503584176538450182190),(679,1121500773102297238),(680,1144046262788374702),(681,1144045712696983726),(683,9076838516396282683542),(686,465544497553088693491903698849767185113116),(691,9076838520245177475241),(693,314466392240127356790731399223),(694,34155881083312061513310249),(707,2474746155116704740840080767598614),(712,136903761911961),(714,1144046261109710960),(719,139652339499127),(725,1040435979809530006),(726,16712130686),(739,103915996815404),(740,140204713124056),(742,106389051217823866460577821),(751,37782916796574630708518941),(755,3711995430812594113038543923896393),(757,1148553157460549782),(758,1130535463905878190),(759,9372081031802963509382),(764,108203214751036998446268454),(767,12282404925),(768,59489889687644719326815724927050891286),(769,77682818935635853102719124),(771,348491185572628353543581872778234443743305),(779,139654487007367),(782,1720444884026638398),(783,54503702640835042062978554688285376516),(784,136904701567129),(785,12617949242),(786,972888031773270150),(787,2576158202832731638057808460996630),(792,1153061708313116862),(793,1148522920622030982),(799,1144050659156230263),(800,141304358903904),(806,37783433377474536360345636),(807,14499438098204019703812),(808,14647012050793696116740),(809,12961311711837531361708062153480650756),(810,14351918195407746891782),(811,14794766178158820032578),(812,15089733908562725355524),(813,15089787958356128956422),(814,1715937986401337432),(815,16643530805),(816,3514709),(817,3547417),(818,15237560108916392214578),(820,3318025),(821,3350793),(822,63477898215840277688793395428265082942),(824,129661795582611912733114394),(825,14462598659850004201478),(826,138550679928857),(827,14794640053176776130566),(828,15385134061506068627506),(829,479174069196000382872640343134348809338900),(830,14056968488198980911154),(831,3252501),(834,9076770979994863591577),(836,3449113),(837,1042400223539123560570671505481),(838,14020088513050473963580),(839,3219739),(841,3350811),(842,3416349),(844,3547421),(845,1947304454500553425822304321011718),(847,3481929),(849,3252519),(851,3350823),(852,3219755),(853,3547437),(855,93394131737694472273100836),(856,103366241001625),(858,3383611),(860,3547451),(861,79),(865,18777536198219978401174215792364224537),(867,3547457),(868,3219805),(869,3252549),(870,3252551),(871,17978342792608882045847998855509549887244278937122912692387844),(872,37783433305411993647718429),(873,2190757759251544668352068463411268),(874,3449161),(875,3481959),(876,3514697),(877,2292174757820739162940198795452420),(878,9408965512754617630815),(879,14610298737421724516418),(880,16980598910),(881,15053020595190753755202),(882,3481969),(887,3514711),(889,113945870599076777038479420),(890,3449173),(892,337597995324411428069202902119268265787489),(894,3383639),(895,76775866316501250406162585),(896,140203907670214),(897,14499618272979467206722),(898,14020088511400132444189),(899,1867876),(900,1884262),(902,1753174),(907,118760745918600),(908,3514721),(909,954863738464469144),(912,126035128867289459990167588),(913,3449189),(914,3121509),(917,3383655),(919,16577388630),(920,127006882062505),(921,2576128492272046993798200480104454),(922,972861642219094151),(923,702630265642000443),(926,83571004678233),(927,13540261456164526620678),(932,12214345753),(933,85838345315541998721253396),(936,2474709017822220544144454808125460),(937,15369666760),(938,136905774383190),(939,92369177813047),(940,111225344855152482161532973),(943,14056991003448674074683),(944,13134590746619634556964),(948,314474553079800153585719189564),(949,9335174032856259100724),(951,1108007568621101206),(952,1490969),(957,35893476559417857741561012497716887612),(958,107598567364772951415431204),(965,1245208),(966,1277980),(969,1409068),(973,837765198806908986),(974,69218973125754597615673497),(976,139104933036257),(978,1638472),(979,12617949205),(980,2535581007550171788193750915227708),(982,1736788),(984,74357461162340546954526854),(985,1835104),(986,119688341966159519812812806),(988,314473646274691918979631038534),(989,1966192),(993,140754200305879),(994,905319193217540233),(1002,314474552120465861916076777492),(1004,125908645748885),(1021,1613961),(1023,11806776483217989402672),(1027,1135009372758876221),(1033,106389051217826615440973855),(1039,19732312852209159189898343810864550289464669954112),(1040,1376296),(1042,8458022326779873953882419053010980),(1056,3088741),(1066,2408688756849193305716393919517203800351481929),(1071,1474612),(1075,38388006895680451890389021),(1085,1490998),(1087,99517413433492),(1090,945853897755955137763760128054),(1096,17047404663),(1099,1523770),(1101,7010587002409554411578),(1102,69519986951407808757415964),(1105,98967321780289),(1108,64),(1111,684615870421245976),(1117,945862360236710454566627057729),(1122,96768365895825),(1123,108203214755541699464314918),(1124,2292179711696442697310855957446664),(1126,88521223381088),(1128,846789374619841371450957799494),(1129,20771662155537440301522509057554415676),(1131,14093884496544566927422),(1133,127005875372201),(1135,102763159216205215224274964),(1137,2031736),(1139,279805582444863566835836362772),(1140,945850874408271339471099142172),(1141,2080894),(1156,12618536781614682906631),(1174,9224480042224239411378),(1182,129661463554729384641896480),(1189,102762273731958381172138013),(1193,13134644792563942072356),(1194,136351521972279),(1195,102762421346442267177754649),(1196,8265105215405815439414),(1197,136905372737737),(1198,963853891261964377),(1199,14020088511400132649020),(1200,11342512263),(1201,3121529),(1202,1711436585125773371),(1203,1876077),(1204,2150158270771006118228631549427716),(1205,16980517093),(1206,3416405),(1208,13134590743870720876589),(1209,117110136520857),(1210,117110270763161),(1211,99517748977817),(1212,1153058410315030681),(1213,3416445),(1214,37783433377453643022049312),(1215,13134568225872584286281),(1216,9076798002144061472947),(1217,12544673261168609632338),(1219,117110606307481),(1220,959370086871089309),(1221,14020088513048594579485),(1222,309521886412716319656584380466),(1223,139100771754162),(1226,139104932995255),(1227,3449209),(1228,126034243374023878790848532),(1229,12617965749),(1230,2576168112700828887851586105622566),(1231,3383679),(1232,136905708183705),(1235,16711876823),(1236,16711868569),(1237,14161453204),(1238,990910679572979860),(1239,16711876791),(1240,139100771770549),(1242,309521886228302930912586727472),(1243,11275280449),(1244,968391031162069145),(1245,1153054011730567217),(1246,2654603330419221797883483830849122421384645865607621214240),(1247,2535603287145963963700645271691324),(1248,2892097),(1249,17181909223),(1250,16577372308),(1251,1613991),(1252,12282405012),(1253,136904701305001),(1254,2150158270771006118235229424582662),(1255,500914421643819640010762882085025894088710),(1256,3137889),(1258,977391630326628438),(1259,977365239832690760),(1261,139104932864216),(1262,139104932995288),(1263,140754200109209),(1264,846776245948989464),(1266,14020088505352482988061),(1267,12544177830023884120084),(1269,703187724824866011978448142348),(1270,37782326356633139330547744),(1271,107900798851210603804565552),(1272,12544736280227311427604),(1273,3416421),(1274,3023205),(1275,1144031963566235676),(1277,633898146049189266215262355601),(1278,118760745795718),(1279,118211795673241),(1281,12544817348868894793748),(1283,13134626775416653520932),(1284,106389051190801168849182749),(1285,126035128817739415976878100),(1286,1711436584052031547),(1287,14020097521898190503981),(1289,1873563973359304792),(1290,1153061709319864540),(1291,139104932864153),(1292,139100369076397),(1293,127005875314824),(1294,1153060609606656197),(1295,132502762365064),(1296,12148162621),(1297,1085463728806477960),(1298,7969898749689559416977),(1299,609123930057148854766536884358),(1300,1878069772278399068),(1301,3137917),(1302,1080989268317249641),(1303,137455463710854),(1304,1144031966519025736),(1305,9297996750854388424749),(1306,1144031967324332116),(1307,2576128492272047016320048250077190),(1308,111225861386506744732852297),(1309,3121493),(1310,4259615216634763967248433248561690547450937350),(1311,94905362591999278646181930),(1312,103367511432038939215175702),(1313,1711437685778645052),(1314,111225344855152483302383633),(1315,1693419987324903511),(1316,115457101755155197662519358),(1317,110512731136153),(1318,130857387614409),(1319,1085464828318040198),(1320,309521886523486867637536489532),(1321,940942028867007175288410308644),(1323,9076766458802244731033),(1324,106389641527147773028802592),(1325,968378386040152217),(1328,102762421305910970848714772),(1330,136905708200089),(1331,8006589573652508475420),(1332,136905708085401),(1333,7969961829224420925593),(1334,139104933036273),(1335,846776247694631065),(1336,299617156803705809000379121700),(1337,9076838520244908998825),(1338,15975173135897138167840),(1339,959370086871089305),(1340,68626385290013864731876430773832441957),(1341,108203546837467422882717769),(1342,14056905430107817787460),(1343,13134568225872584187940),(1344,309519165960714326864380264496),(1345,569521335108098185618378334308),(1346,15532644956004581916740),(1347,123314344747336099095494722),(1349,99517749108893),(1350,12544339963460102823956),(1351,2576128491667288936085706539925510),(1352,102763306790159455309414420),(1353,69823436044569111323549849),(1354,9187383881097264046233),(1355,279805582444985181619504750612),(1356,2576175537318417996189787459264548),(1357,100617126535337),(1358,972894629648343174),(1359,1711436585125814331),(1360,116011094679700),(1361,119311441272952),(1363,1711436585864364092),(1364,959369537115234457),(1365,15053110669932885622814),(1366,16711999704),(1367,136905708282009),(1368,17181909175),(1369,139652339515511),(1370,139653413257335),(1371,7969930299079092674713),(1372,3088753),(1373,13872496541113680330839),(1374,100063678824501),(1376,14093884498194169839678),(1377,103367511445551387431854150),(1378,1112512817314111641),(1379,129754586710070),(1380,15839567941),(1381,111225344855152483302449200),(1382,100615582834774),(1383,1693419987324952664),(1384,103367511405016791560798230),(1385,110512261349529),(1387,1035937876733272169),(1388,2576145825244878850845877811413024),(1390,117659958976631),(1394,1008889887535603797),(1395,936859236700323909),(1396,1711437685778513980),(1400,107598382910851810973098057),(1401,2150175607069896720337866078683142),(1402,12214804533),(1403,1085478022726099097),(1404,1693419987928932440),(1405,309521886523486864888958820437),(1406,7969898756287098986644),(1407,8191327264457341984921),(1408,309521885453440587979123294228),(1409,10201538613),(1410,12215287849),(1411,68916741666347340694626457),(1412,139100503318685),(1413,2292179711696774761222180664901661),(1414,108203546859990918712041510),(1415,107598382910851810972770345),(1416,14093884482798926438459),(1417,99516339626008),(1418,99516339626068),(1419,2576168112700828914875934930616368),(1420,1139545958205767814),(1421,12148170806),(1422,65305546110558776927524043133746167844),(1424,136904701649097),(1425,12148162581),(1426,2576145827663652890332513010057222),(1427,9372081033456257990880),(1429,4237311747681449916591401668566320081977720838),(1430,136905372737689),(1431,136904298651801),(1432,12282404885),(1433,1720444884832141391),(1434,1531272257522393108),(1435,309521885268959629844599250964),(1436,100064081485887),(1437,1139514621720625180),(1438,117110539198621),(1439,106389051208818866430148639),(1440,103366375415956),(1441,126035128867282862048190484),(1442,106389051217826065685323808),(1443,14462814868371346866222),(1444,20771662145633012960815346511126167597),(1445,1531274456747122755),(1446,8855288435223476666396),(1447,103366643851412),(1448,14499546182396724600850),(1449,7221379654700699738004498948890644),(1450,13134568228071808999492),(1451,1711436583582261277),(1452,13909417057455933194285),(1453,12986944727638819987479),(1454,13134563722822712401961),(1455,1116992774420832296),(1456,14056833363716612964420),(1457,37782178872757490272149529),(1458,1878069772278267964),(1459,1080989268317118505),(1460,8539359963300002854176938770735172),(1461,1080990369708310633),(1462,100617462063261),(1463,16711868617),(1464,136904298799287),(1465,309521886228275893918706802729),(1466,309521886228302930912586891324),(1467,7221379650771543236788617971671108),(1468,8412616109903590531145),(1470,14093884498192760496190),(1471,309521885896220999688992956457),(1472,314474553079809162984064254000),(1473,1107986125795147926),(1475,102816485359789),(1476,12550840493),(1477,972861642084778017),(1478,102262970523709),(1480,1135009372893569078),(1482,141304224751742),(1483,2941271),(1484,1148557009912217778),(1485,2190757759251544686370865824809028),(1486,1135007165749575733),(1487,292182262422707962826025648148),(1490,12080586793),(1491,111225344864159682825420845),(1492,13134568224771864559652),(1494,972865490711019543),(1495,11342512177),(1496,103367511432038939215175750),(1497,1139510223473713300),(1498,38388006895679902000357429),(1499,125359158362309),(1500,106389641527148872540430368),(1502,37783396461468940426248280),(1503,9335007368334032437397),(1504,812120101089529247619208519750),(1505,136904298930375),(1506,136905708183751),(1507,106390084249006641569308697),(1508,100067236438119),(1509,136905708183753),(1510,1012664271464551554390421651462),(1511,21103644591356310488466182758950109190),(1512,972865490711019541),(1513,1153058408100192409),(1514,2535581007550171788191001263603741),(1515,940942028867007175288410374204),(1516,1139513522210095252),(1517,136905372737752),(1521,17114800369),(1522,314473646385435442613838135344),(1523,2576168112700238546999185020272672),(1524,968378385771675801),(1525,136904701567177),(1526,16711868629),(1527,38388006967746293205008420),(1528,1711436585058664493),(1529,9445818464107209531561),(1531,7969817686545936883848),(1532,13909331477518141374500),(1534,7221379650771543236786418746949652),(1535,102816485154844),(1536,108505778278855332619542598),(1538,14020097521897922068509),(1539,309521885637935051961773850653),(1542,110512731136145),(1543,117108257234972),(1546,14020097521898190544941),(1548,990910679573217414),(1549,2535603291981925496576195246571593),(1550,14056981996249419653156),(1552,846786653983331405525146026057),(1554,1035922479879340081),(1555,954857686586523697),(1556,314474553079809160782423752749),(1557,89162965020890133151481862),(1558,1139511323186667673),(1559,1139547611433017497),(1560,1121528263107018806),(1561,102762089264516544363864137),(1562,102816619602077),(1563,136904701550745),(1564,1107988324952621206),(1565,16644038775),(1566,9298136362446528184406),(1567,136904701649111),(1569,12214853751),(1570,138548934582325),(1571,138542827675701),(1572,138550008324149),(1575,16845856894),(1587,963880283634851912),(1590,139653413519479),(1592,136905708282069),(1593,140204444033049),(1595,12752183431),(1603,1144031963297800216),(1604,136904701649049),(1605,1144014371111755800),(1607,136903627563161),(1608,102763085447249917576388681),(1610,136904701452441),(1611,963886881912397913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2320383,get4 s2320383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2320383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x67c26d84dd11f1 0x21520cfcc970df2 0x24d448888f509e6 0x11b43a9819f1282) (w 0x67e2df8c970542 0x1d9440287191411 0x248457c836b0a5a 0x248c48f890b11de)) (q (w 0x179c4a342a1992e 0x200227ec46d075a 0x7bc036807f0216 0x77c27e88ed070e) (w 0x173444e44fd88da 0x1d944cb8719014a 0x23d449f84f90b8a 0x11b427e89411222))) (q (q (w 0x16fc64b819f0542 0xef413681cd0f66 0xf5448a40a58042 0x1bfc1de419f87be) (w 0x2b4a0e6c0a50042 0x42a150c321138e 0x203c0f7838700da 0x11b40ef8915016a)) (q (w 0xbf415040b5833e 0xef405281cd0b7e 0xef44b98a1b0042 0x1d4a052c26d03be) (w 0x1be449a41cd805a 0x325c2f387a48643 0x1c34471870908da 0x1a7c3b144fd805a)))) (q (q (q (w 0xbbc16b85c5061e 0x246c494847f09b6 0x24bc495890d11e2 0x7c0e684fd061f) (w 0x29401682fb0732 0x20121ccc021077a 0x1b403f875d1332 0x23bc26d81ef0b8a)) (q (w 0x11fe64b891f1216 0x11b426d85e70951 0x325c0ef847f0e12 0x2d449143218642) (w 0x7c0e6830f0642 0x841cc85bf005a 0x7e1de80a504da 0x54c51381010f61))) (q (q (w 0x9c4b9801f0b7a 0x77c1de80a5002e 0x11b440f401f84da 0xf9c3cf80d51166) (w 0x22e445e88b51162 0xbcc01083bd003e 0x9b44ba89af077a 0x27c200fc8eb0042)) (q (w 0x26c02d83cb00da 0xa4443a40218b7e 0x15f418b405b852e 0x4fc5be40a58dee) (w 0x1a6a05ac46d088e 0x1a0403d40d580aa 0x9fc0f940038006 0x34e03f80d280f7))))) (q (q (q (q (w 0x22320e6c1e117b1 0x22f2136c213045a 0xc3e13688770436 0xc5e2d78a6d0a71) (w 0x2e3203dc07f00f5 0x29b2190c24b169e 0x2c1441043998b5e 0xf2e1878b5e877b)) (q (w 0x2f3223fc01f10f5 0xa5c05a44a98212 0x299c40888051002 0x220a27ec3d30fee) (w 0x732296c88f10ce 0x1784085889700da 0x1a060f0898e8217 0x1fc234dc1e11631))) (q (q (w 0x260234fc7f70426 0x11b42e646f98b1a 0xf3435681c28dff 0x2d920e1c057007a) (w 0x2b045f3877f057a 0xacc4df42bd8baa 0x20e215ec5d5057a 0x11fa140c27f0502)) (q (w 0x1fc5d943cd8426 0x1e3e1f28a588d5b 0x42a1e6c3cd1041 0x11240898be70afe) (w 0x28f417a8bc08217 0xa7416085030382 0x1b5451f88d70c32 0x1c5435a899f0d8e)))) (q (q (q (w 0xdac3c787110e3a 0x17840ea829707ca 0xf361e688a885eb 0x1b5642982531079) (w 0x1ec623683df0911 0x147c0db89ef0ef9 0x10609180408efb 0x18761ac83570c39)) (q (w 0x6dc52c89c10581 0x207e0b88a369023 0x70a41bc21711c5 0x204a41cc48d0326) (w 0x1ec3c6481388e2 0x214e41b847e80f7 0x82c42f48559152 0xd1c020838290cf))) (q (q (w 0x1060168a950646 0x11fa44ec20b08fd 0x6fc43448a190ce 0xe1c37f83170e26) (w 0xa94432886110d6 0x344203841b0b22 0x274437f41bf8892 0x1be40f542a59492)) (q (w 0x1194236870d080e 0xb34358878d0216 0x11fc14b88551142 0x325c17e80408dff) (w 0xf4c4ee89a707a6 0x20045b788048083 0x1061f283d50082 0x229e4328b6f10c1)))))) (q (q (q (q (q (w 0xf943868b6f0f49 0x1bfe42a86ff07aa 0x13bc28f836b0eb1 0xe64434886d0eb3) (w 0x2344177886b062e 0x1e143c186ef0dca 0x21841408279056a 0x2032140c7f510ca)) (q (w 0xc5c1cc88090eb2 0x1e0c37786e50aba 0x200440288e90f0a 0xa0413f82751676) (w 0x101c20d85910416 0x11fc37f89a7056b 0x48c05d431790aa 0xc8c04483470706))) (q (q (w 0x225c0168a950c4e 0x9fc13c828110ca 0xb45d6412393ba 0xcfc4008627020e) (w 0x2cec0db83ad112e 0x1fd4406880b04ea 0xbf41058123100a 0xad44ee8aad062e)) (q (w 0x11fc14b83cd10aa 0x45440f41238dfe 0x1c543c08a3f091a 0xd3c48e868b0d6e) (w 0x29b4321858d0eaa 0x17840ea88111242 0x211c3d788cf11de 0x9d413e846d112e)))) (q (q (q (w 0x101c20d81bf0216 0x44c10584490496 0x147c5f241bf852e 0x21b4152886a84f3) (w 0x6dc56c428190ca 0xa964238921123e 0x9d413e846d112e 0x2ab44d382810216)) (q (w 0x44c10581bf13ba 0x11fc14b88550246 0xa92085c6ff0496 0x9d413e8897134e) (w 0x104089820b114e 0xf541f289dd155a 0x1bfc125810b07a6 0xf3423f801f052e))) (q (q (w 0x17a020c8a910aa 0x17e1c1804302ae 0x215a020c0410f59 0x1e32085c2230d62) (w 0x55e0f9812380fe 0x6fe454865f10be 0x123418387a711bd 0x1bd44cb87190b8a)) (q (w 0x301443e87730eee 0x88c134840510ae 0x223c44681130a5a 0xa0622483d310ee) (w 0x6fc14088371151 0x42e085888c837f 0xb441838ab710f9 0x7cc1b1806d0752))))) (q (q (q (q (w 0x265c38c85c5091a 0x30143b987770dea 0x42c3fb811304d2 0x111c11183e710ae) (w 0x42e43b888f111a 0x1b1c560848302a9 0x2ba43b68779133e 0x6fc41b810a8503)) (q (w 0x1041e6801f1152 0x215c0698b8c8217 0x223c4418bb501e6 0x2d41338842837f) (w 0x101c1e9870d01e6 0x2182152c2970836 0x3cc05a8b8d1712 0x14152820b0e1a))) (q (q (w 0x170427e81bf052e 0x6fe20d840707a6 0x6fc00281a50e19 0x2ea41d041a5880e) (w 0x21f20dfc7230dea 0x34c12f42a596de 0xb3437c42b5971a 0xa7c0338b50860f)) (q (w 0x6944d34317858e 0xcfe00f80410216 0x2184548802d17a1 0x1dfc0838b8912da) (w 0x2df45f38b8d056a 0x11b41c380f3016a 0xa5c3c6833f0e1a 0x175400f81a508fe)))) (q (q (q (w 0x42c44e8005088e 0x1c3205ac3cd0082 0x9a40798107934e 0x7c0d28005016a) (w 0x41a05ac0410216 0x7c0d280b507aa 0x1dca05ac10b0082 0x2d44544107837e)) (q (w 0x88c105888c816b 0x69610b888e8217 0x1d4c44342b5929a 0x223443e85c509e6) (w 0x111c5748773132e 0xc5a19fc2b50496 0x28fc11f816b02e2 0xddc139889703aa))) (q (q (w 0x1ef447c8851101e 0x1dcc37a86b5042e 0x1c6440985d51666 0xa5c56084690eee) (w 0x111c574876d133e 0x15c44a343478496 0x21440d581b706c6 0x44c10b82c1091a)) (q (w 0x1de43638955068e 0x186429a87770e32 0x1db44cf85d5052e 0xd1e125844715d2) (w 0x85c4aa827b101d 0x64c3de81c28707 0x44c160848d042e 0x11a41a381770706))))))) (q (q (q (q (q (q (w 0xcfc14b8ac10c32 0x267c59987790d8e 0x1bd45a585d50eda 0x1ddc38c88130ee6) (w 0xad4223824b15d2 0x85c44141c382b2 0x70c20289d5067f 0xd1e12582b501e6)) (q (w 0x1fc51280f90095 0x3e403081288707 0x44c33d806d017a 0x58c0ce83830fee) (w 0x1bd43cc885702ce 0x2ba43bb87190ee6 0xb02030c02d088e 0x203c5d7807f1716))) (q (q (w 0x1de4363821712aa 0xb4125844715d2 0x44c0aa4383852e 0xb43bc86c70706) (w 0x92c2238ae9052e 0xad41a381c300c2 0xa02030c10b0496 0x23e414b8447005a)) (q (w 0xf9c1f2888d129a 0x22da030c24b00c2 0x42e45584f30ea6 0x171408584050c49) (w 0x2ba44598773132e 0x22fc1f3844701e6 0x1924030879f117a 0x92c02083cd003e)))) (q (q (q (w 0x26a44414061816a 0x42e00f888f01e6 0x2d412580610416 0x7842a241558082) (w 0x70e1c3846d01a6 0x14140648693150d 0x112421c8a3f047e 0x4fc04780910d72)) (q (w 0x754313856b0f0e 0x70c44b88bb0bc2 0x23ec48388e5052e 0x21c4492838708da) (w 0xc5a047c10b1352 0x28fc11f81950a06 0x13f4139889703aa 0xa5c30c85c10496))) (q (q (w 0x247c3aa84d08123 0x12340c98a370a82 0x233c3d781130582 0x1c643bc86c701e6) (w 0x267c30c85350eee 0x92c2238ae90eda 0x2432740c98baa 0xb4c1a2816d00ce)) (q (w 0xa7c51b82c70a56 0x4542a08111147e 0x225c48f81d5047e 0x9ec1398aad108e) (w 0xddc06488050122 0x267c37a87190c32 0x1ddc23484710d6a 0xaf43b687730eea))))) (q (q (q (q (w 0x233c48088ef10ca 0x111c0798ae90f5e 0x325c17c808f0baa 0x42c14b81551352) (w 0x2d41258041003e 0x82c447408f80c2 0x32610588828123 0xc8c0128569097d)) (q (w 0x106c4ef85cf0702 0x23c4ef864b005a 0x23e1e680610082 0x22fc07989a91165) (w 0x2d41258061011e 0x17a020c7ad0082 0xb454a832305c6 0x1fec05e405f8826))) (q (q (w 0x20dc43d40618106 0x164c3018978811f 0x5d404189730b1a 0x27741ae89a700be) (w 0x22744298413186e 0x17e02083cd003e 0x1184218830712e5 0x1841a681f301ce)) (q (w 0xff41ca83b50766 0x13cc56340618106 0x265c5218a470a1a 0x22143bf878112f6) (w 0x1fdc19080d300b6 0x21f42ea846d0da2 0x2d6447888d1106 0x10441d984370579)))) (q (q (q (w 0x256405a89ab08da 0x20c447888d1106 0x27144d040b5906e 0x20c03080b501a7) (w 0x10400f805f1142 0xe5c22c401f9152 0x7e00f87b28083 0x19e42c3872d038d)) (q (w 0x17e17784dd0942 0x14ec395899f0cd9 0x7e00f88ea80c3 0x1e2a05ac07f10fd) (w 0x16040f4410b803e 0x5562388b24827f 0x5d622283690919 0x36a0e1c2210215))) (q (q (w 0x70c45441838306 0x18640aa861a8387 0x71e0cb84c882ab 0xa5c14884eb0fa1) (w 0x9fc58981f283d3 0x27245df899a8503 0x7342f883c4853f 0xf9440887cc856b)) (q (w 0x92c13e81130892 0x7cc3f487c90fb6 0x1f2c0d38281000e 0xa060f487e3056a) (w 0x217a15ac4c10fc9 0x17742a142c78386 0x1ba437387030caa 0x12e446a42e386ea)))))) (q (q (q (q (q (w 0x238a183c2c90586 0x8bc0854317845e 0xd1e0ef8a18868b 0x2f9c389896d1519) (w 0x1c221aec4711026 0x44056438382a6 0xc41618155001e 0x3841d481750066)) (q (w 0x25b43448719053a 0x1b04362899f0d2a 0x204416086bd0d7e 0x45c224835d036e) (w 0x5d612885e107d2 0x42c163899b0ee1 0xe5e117880e853b 0xa7413f871b0ee1))) (q (q (w 0xa76163810b003e 0x21ba1e6c681112d 0x17ca222c7cf045e 0x116616b8107820e) (w 0xb0223fca2b0be5 0x1b1c38c86191072 0x1db43bc8777133e 0x1f4c241c25315d2)) (q (w 0x1e243eb87dd1712 0x12e622385d50f9a 0x44c26eca8b0f91 0x11a423881df0972) (w 0x8b410b82bd0fa2 0x1fac3e6844715ca 0x214225cc01f0fda 0x120c44b44fd9712)))) (q (q (q (w 0x2f9c234847109fa 0x1ef44a685d5088e 0x8bc115890511c2 0x120e25c83e9022e) (w 0xb0424689bb0fd1 0x272225cc26712fa 0x13f608987c91626 0x1c6430c85350972)) (q (w 0x1de43bb899f0d8e 0x85c57487d10eda 0x1754223826715ca 0x192400f87ed0fd6) (w 0x26f43bb44b98906 0x2ba44a3876d0ef2 0x1754223826712fa 0xfa408b822f129a))) (q (q (w 0x120e32484830972 0x1bb4036833b06e9 0x196c0f784e109ce 0x12340a9804d0fce) (w 0x804151889b0b8a 0x27437a89970e32 0x1f2c3b987770b7e 0x8b40ef8ae90fc2)) (q (w 0x1f4c22380f315ca 0x1e243f687eb0fa2 0xae415983170fba 0xa5c148829b0532) (w 0x7c22284830512 0xc82151c29d0386 0xcee13487c91626 0x14d4286847f0c31))))) (q (q (q (q (w 0x11162ea85710ae6 0x11fe44b8b890f25 0x120e4148b6f1045 0x120c00381a711ed) (w 0x1fc40d3880c8907 0x1b403981ed04e6 0x1ce24180ab015a 0x15540f6c64b1561)) (q (w 0x1bd438c848d00e6 0x1de43b987770cc6 0x80c44b85f70112 0x183414482910566) (w 0xfa408b84470baa 0x1dc42d981df006e 0x4404a40738456 0x4459180ac8023))) (q (q (w 0x15c2ad84830156 0xb04037848d0326 0x198c37a87190c32 0x1dcc3bb899f0d8e) (w 0x28842fb876d0ef2 0x77c1ab847100e6 0xfa401b8771057a 0x4610a822b022e)) (q (w 0x70c14e885f003e 0x1754306839d0546 0xe2c5804073888e 0xcc0b7865100e2) (w 0x1f3428c818f0316 0x30d451b87c9170e 0xa643da8897091a 0x1aac15b82910572)))) (q (q (q (w 0x1ddc38c83770ef2 0x1f741f284470bee 0x1f5c2ea833b0f12 0x25610987d103be) (w 0xd8c3e685310add 0x12340d581b10fd2 0x13f41f282c10f1e 0x1f9404a86190a6a)) (q (w 0x1e2410985250fa2 0x1db44cf87dd0fae 0xf9415e87790d8e 0x17dc3bb87190fb6) (w 0x25622385d50676 0x1f2c0c9c1a7164d 0x1f842d88b6f012a 0x7c039833b01e6))) (q (q (w 0xa8c0e1829d10be 0x20d2039c60d073a 0x19d411585b30326 0xa740398004812b) (w 0xb02039c60d073a 0x1a440bf86770532 0x44c3a580cb01c2 0x2a443e687c90716)) (q (w 0x7ac036827104e6 0x1e2411a81e103de 0x1de434c86c70fba 0x1c6440987730dea) (w 0x111c19d8ae90eee 0x65428183288327 0xb4c51f81550222 0x1ad454883a90b0a)))))))) (q (q (q (q (q (q (q (w 0x1c641bb87730dea 0x186423483e50eee 0x1db44cf85d50522 0x194a088c44715d2) (w 0x28fc11f8195025a 0x1b400581ef03a2 0x225c14886190222 0xaf440984690326)) (q (w 0x1c643ed83e506ee 0x1ddc5b786b5133e 0x3cc57487e10eda 0x1e243eb87dd0676) (w 0x1754039860d003e 0x183400f8011088e 0x4622385d50be2 0x171416884af0569))) (q (q (w 0x1dcc37a89970752 0xcec0f78ae900da 0xea2088c1df088e 0x4b64b6824b0f4e) (w 0x85c57281110fa1 0x1cc306801f0fd6 0x2ac00741118022 0x22444d80ad009a)) (q (w 0x804101809d029e 0x8ac14482910532 0x6ac2228946801f 0x3c30c82c10ab6) (w 0x12341d48363001a 0x1a1c389877f0dea 0x2ba450587730d7e 0x17540f78a2100da)))) (q (q (q (w 0x8ac4198905022e 0x77c23880371246 0xaf410a888d01fa 0x444117844707d2) (w 0x17c4008864900e6 0xc643e7400d8c1a 0x70c006885e801f 0x69c41a400d8c1a)) (q (w 0x1faa008c7ed0456 0x253201bc22b045a 0xf34026c7ed045e 0x225c34080048157) (w 0x7b2056c00d0522 0x2543f640fd8022 0x34306801f0d02 0x7c1ce83c4812b))) (q (q (w 0x44604a800d0c1a 0xbd2085c60d0215 0x1f4430c82c10ab2 0x11a41a3899f0d8e) (w 0x1f34388871d08da 0x204452c8be706ba 0x944089844907ca 0x69c3e487db0fd2)) (q (w 0x1f2c0368b13000e 0x1e243f687d70502 0x34306801f073a 0x25444b85e1015a) (w 0x183407e40958222 0xa7c3b840fd8ee2 0x7c04a80fd073a 0xda04ac00d0c1a))))) (q (q (q (q (w 0x3f604a860d003e 0x193c34b86f500dd 0x6b40da86730182 0xd402782e280df) (w 0x1c640708957091a 0x1b144cf869512da 0x1bc16086bd0d7e 0x25ac49c8145026e)) (q (w 0x2f9c2348175128e 0x9fc1cb844906ba 0x7ac428806d0496 0x17840ef834703de) (w 0x23843de8905111a 0x13411782150156 0x42c07e83e9022e 0x183400f80ad012a))) (q (q (w 0xb1a006c00d00e6 0x363d9800d0c1a 0x266c02d8b891075 0x9c43e6404f852e) (w 0x2c8c580406f8fa6 0x296c423838707b2 0x1fcc2288b2f10a2 0xa24006827104e6)) (q (w 0x225c0ef85d50566 0x9c441d40738522 0x13c037807300b6 0x223a027c2970522) (w 0xa5c02dc05b0d02 0x25613a813a80e7 0x254452827d1079 0xa4402780731336)))) (q (q (q (w 0x1ce14889e0809f 0x1f84056c3ff135d 0x1b45b887db0faa 0xa5c3e882b31392) (w 0x10b41c580ca8183 0x54c46387e68197 0xb8417882010292 0xf641f783eb0b7e)) (q (w 0x32c1d183a70b86 0x19cc36586cd0d1e 0xcc01a80310f6a 0xa4414480e101ba) (w 0xacc15c829b0532 0xa5c3e887dd0f12 0x2c8c01b87cb0fd6 0x1cac0f0800d0182))) (q (q (w 0x1bd43bc86990eda 0x1f2422885f70ee6 0x1f4c027807304e6 0xce15985d50522) (w 0x247a01ac5bd14e5 0x3201bc9210ed2 0x1ce019804f965e 0xe8a060c22d11c5)) (q (w 0x80a065c38707b2 0x238c065872f159a 0x1bd40ef828900da 0x175422885f70ee6) (w 0x77c01982b303de 0x225c13980730f1a 0x137c58740338522 0x1c9450340738942)))))) (q (q (q (q (q (w 0x188a06eca0f0a4e 0xce59c82910066 0xbbc5688b970999 0x9d400240fd87ae) (w 0xcc0f58291112e 0xa5c019805b03be 0x173c1ff87e08067 0x1f9c29d84e301fa)) (q (w 0x1f6c044814902a6 0x1c3f482030402 0x78c3f581a70b66 0x1f3c3e98223044a) (w 0xcc1488289001a 0x42e10f885e80b7 0x44610f822d10dd 0x44608888a31065))) (q (q (w 0xcc02d804f01dd 0x16e29d808a8067 0x3f2019c0331671 0x2732045c53b09c6) (w 0x131c19e836f094e 0x138c1c685610abe 0x172a07ec2ef0a76 0x148c3e6413b8c8e)) (q (w 0xcec2728769170e 0x2d5c26e87cc82ab 0x1dfc3e9852312f6 0x139429d81551702) (w 0x4ec3f481bd11ae 0x77c2d98033001a 0x30ca0aac33b0baa 0x5d61c38a8f07ae)))) (q (q (q (w 0x1f920c9c6471561 0x1f8417c82070a72 0x1f743eb87890c1a 0x6f461f87e90fb6) (w 0x1f9c59081930fd2 0xcc006833b02aa 0x6ae3228ab082ab 0x1f2c0aa87ed001a)) (q (w 0x1c0c21f85f682ab 0x1dfc290851112f6 0x175427188d70ed2 0x26bc5e1873083db) (w 0x1f5c19d81ec8503 0x6ac3f642998fba 0x1acc14087e70532 0x1c11987e90fb6))) (q (q (w 0x7940aa8159034e 0x17040fa8033001a 0x138c457876882ab 0x1c3ed81a70fd2) (w 0x8cc4e587e68467 0x1fb2119c22504c6 0x5543e782330f42 0x21a0aac00d0b66)) (q (w 0x77c1ce81ef1626 0x5543f582230f9e 0x55612587a6810f 0x8ce1c383d71841) (w 0xa6616282c9098d 0x8cc23a814b01f9 0x3f60de83d705de 0x2f92027c04f010d))))) (q (q (q (q (w 0x52e2ea87690576 0x262a14dc3eb0b89 0x99c289429d84d2 0x202405a884a8547) (w 0x136428d814a8567 0xa7409181ee856b 0x77c46b877f12f6 0x100457f42b98baa)) (q (w 0x5d408781ba8577 0x203a0bac26908a2 0x248c0ba81bb92ee 0x23843de88330576) (w 0x45414d84650a82 0x1bd44cb8ac10c32 0x1de43b9899f0d8e 0x17540ef800d0eda))) (q (q (w 0xbec0198087009e 0x6ea0bac4c505fe 0x25dc3f841bb83be 0xa740dd822d0577) (w 0x13c2ea81df02ea 0x26c3b74175810e 0x11941ec88290b7e 0x267c4cb8ac10b8a)) (q (w 0x208c20b876d0ee6 0xaee14e82ba8377 0x5d4471822d0376 0x13c2ea81df001a) (w 0xc6a0bac033010e 0x8417e88290a8e 0x126c09287f08043 0x1194010843708a2)))) (q (q (q (w 0x1dcc4cf86f51582 0xaec1bc84170eda 0x8b456b85c31062 0x77c006817511c6) (w 0x13c15c85d5098a 0x1e32010c033010e 0xa6c3ae897b053a 0x7bc03f88e309ce)) (q (w 0x21c02785d503be 0x5d630b82ce824b 0xb4569801b13f9 0x4943d284170377) (w 0x86043800d0042 0xb02092c04f11c5 0x183c26342b9836a 0x5d453542bb8afa))) (q (q (w 0xc420bac4010b7e 0x43c160805700a2 0x4542a089cd085e 0x187400684810c32) (w 0x11d415d8341166a 0xe1c2f382ef08e6 0x7bc125806d0e1a 0x1b640ba890903d6)) (q (w 0x1cac4cf86c712da 0x1d9c3ae87650dfa 0x139c14d83eb0eb6 0x183417f82fb024a) (w 0x77c0438033001a 0xae2010c021098a 0x5d2028c265021e 0xb41504057859a))))))) (q (q (q (q (q (q (w 0x15c17e87a5082e 0x34262860d06ca 0x86043804f0042 0xa72087c269166d) (w 0xb5c08ac45116c2 0x202a0bac937101a 0xa86036807f021e 0xb041d280d70741)) (q (w 0x1ca439386c70cc2 0xae6398870881af 0x1d9a092c9b70249 0xcd449642bb94ea) (w 0x9c0d085510bda 0x134c0d482b10096 0x54c30b82010202 0x49402b87090b7a))) (q (q (w 0x18341ce81df0042 0x32010c087001a 0x15408e4057955e 0xa7459582c10ac2) (w 0x1af43a1876d08ea 0x1843dc85210d3a 0x138c0a5838d03da 0xcc00684810a76)) (q (w 0x15617783870baa 0x86027802101dd 0x1f42027c1b7174d 0x84c41440878eae) (w 0x84c418411d9106 0x84c44741259116 0x3f440c414b906a 0xd5c568829903f6)))) (q (q (q (w 0x1d0c00986ef0dae 0x26743c287830f72 0xbbc46b853b00c2 0x20ba07ec3d7070e) (w 0x3f20f6c8890426 0x2f6c09240fd89c6 0x3f6006841901fa 0xaf62ea8a170295)) (q (w 0x205207ec00d01fa 0xb1e13d883b0426 0x7b407e89a70239 0x208a07ec00d0832) (w 0x29ba08ec87d0426 0xa74151869f058e 0x1dfc4bd89db0296 0x16344ad812511ae))) (q (q (w 0x106407e811d0b9e 0x3415e800d03da 0xcc04383bd0796 0x1bbc56840fd8042) (w 0x235c4ce878503f6 0x1fb434087d2823b 0xbbc08e85d50bc2 0x138c1e983ff0fc2)) (q (w 0x1c3ed81a70fd2 0xd3c30387e4824b 0x1fb43e9864504ea 0xbbc08e85d50bc2) (w 0x16c43f0838707ae 0x1f6c27181250b9e 0x1fac0d380070fd2 0x1f4404687e7042e))))) (q (q (q (q (w 0x3f40108033001a 0xa7415182b2824b 0x235c3bf897b056a 0x1dcc391897e8297) (w 0x269a0f6cc150a4e 0x52a0fdc00d0832 0x1b5c53d414b8baa 0x235c08e8783110e)) (q (w 0xace27182ef07ae 0x138c027809503d5 0xacc2f088970e0e 0x16343a187530296) (w 0x138c29d805700c2 0x15e17782ff073a 0x5d45a681d114dd 0x175408a81ed00be))) (q (q (w 0x24dc16b83d7070e 0x17840ea875080bf 0x1a044e2889700da 0xb5c02f89490a3a) (w 0x345968419126e 0x2cb402b888b07ae 0xe7400682ff0ea6 0x81c43f8c2480af)) (q (w 0x454150880b0642 0x1edc1eb83870baa 0x17e16b88d91206 0x1442b18367151d) (w 0x267c36386e50c36 0x298437886fb0dee 0x2c5c0f7853f00da 0x35c2598b550afa)))) (q (q (q (w 0x2134612851f04ca 0x16343568a191016 0xb5c02f89430a3a 0x236449f893509de) (w 0xf5c3a980570f6e 0xbfc0fd870d070e 0x345968419073a 0xbf458387a480a3)) (q (w 0x173c2d88419073a 0x146028800d0832 0xc8c0c8837b039d 0xb4569819d03d6) (w 0x292c25f858d0702 0x2cb420c85cf0ea6 0xb41c0802480af 0x15c02840258b9e))) (q (q (w 0x2192028c00d073a 0x24443840578192 0x21a4105888680bf 0x21f410588608123) (w 0x215c5ce8054812b 0xa64484811d06ae 0x138c1eb82ef0466 0x1e1437780570a76)) (q (w 0x175446b87830dae 0x156019802100be 0xc8c24b87170175 0xe0402a8095005a) (w 0x173c4ed85d10b62 0x494028800d0832 0x156019802101fa 0x15e436820b1115)))))) (q (q (q (q (q (w 0x21ac064c20b1111 0x14402b805501af 0x84019800d165a 0x23e2028c12501fa) (w 0x45202ac87d042e 0x23a07ec38707ae 0x2da2028c02100a2 0x1f343e4877304f6)) (q (w 0x13bc0db80fd1486 0x1f9410382d70a36 0x14e43f085d50676 0xf4c5e183ff0fda) (w 0x1fa42e787db0c8a 0x69c2d780071386 0x23404382170fd6 0x1e243eb87dd0fa2))) (q (q (w 0xcc0108aaf0c1a 0x23c00680510b5e 0xa443af40218042 0x2e1c3f88897053a) (w 0x77c291881516da 0x208a019c8310baa 0xcc3b484e316e2 0x20bc0ef8a211062)) (q (w 0x8ac3b885b30276 0x1c8c0368bfc8067 0x17d43b989c90dea 0x20b42298b7905ae) (w 0x2ab2028c8231062 0x144043c5391786 0x64c590882307da 0x20d42ea8a210066)))) (q (q (q (w 0x8ac3b881df0c1a 0xdc51d89e68067 0x146c16b84ef0bea 0x1b451087070baa) (w 0x250c54b893a806f 0x1dc40ef8037124a 0x2b403680a3034e 0x3401987710502)) (q (w 0x2d8c40640378042 0x213c5c48b6d112e 0x252449b81ed05ae 0x2722046c3ed127e) (w 0x69c140808d006e 0x8401987710146 0x259c3b44037801a 0x266c125808d89c6))) (q (q (w 0x1dc400682810e12 0x52404540ad8042 0x16cc2a782010112 0x6bc54740fd83be) (w 0x177416083410382 0x22c4ce8c01014e 0x1af43788a03098e 0xbbc07e828900c2)) (q (w 0x30f4271853b070e 0x2b43e088e51286 0xfb4140822f0902 0x92c03685b30b9e) (w 0x272401781491336 0xcc00380370ee2 0xbe01080a3001a 0x203401bc2730bdd))))) (q (q (q (q (w 0x252449085d5021e 0x266c1ff806d005e 0x16cc30b85cf1392 0x69c3b881df0c1a) (w 0x84051800d0066 0x14c01b8800805f 0xf4c1ff88ef070e 0x175451085cf1336)) (q (w 0xcc003802f11f6 0x16cc30b80a3001a 0x843b881df0c1a 0x843b8800d0356) (w 0x340498020801b 0x36010822f11c6 0x2a6c5278c0d0095 0x2874175402f949e))) (q (q (w 0x14e615814c806f 0x2dfa045c2671851 0x7ac3e740a78942 0xb2425940ad83c6) (w 0x16cc28e40fd8586 0x4564ca8818821f 0x4c095829700a5 0x1cac4cf8b0d0c32)) (q (w 0x1db40e081af06a6 0x290c5f7805b16ea 0x136429d851b0baa 0x1914054834e80a7) (w 0x4964e58708823b 0x14a095c76d0629 0x30e29d80c3037a 0x247a09dc5bf14ad)))) (q (q (q (w 0x2d43fc414b82a6 0x5d612988070daa 0x1c220c8c08915a1 0xe045e2419d806a) (w 0x6be2dc85ea8357 0x1eca0e0c5b90411 0x9a438241cf88b6 0x7b62d3832e83a3)) (q (w 0xd520fdc02b09d1 0x10145494207802a 0x1862d080608413 0x352012c41b0049) (w 0x9a40ba40d586a6 0x8ce2df868482eb 0x1892150c5bd0611 0x15e436742b38822))) (q (q (w 0xaf61ea894a856b 0x20920bac26702e9 0xe1c15a42c787ca 0xb2661687f0856b) (w 0x1c22169c3890ce1 0x1bc05642e189ae 0x1fb43e887cf0116 0x2fa4448406f912e)) (q (w 0x2aca045c60d03c6 0x2ad413680ad8c42 0x74306806f0116 0x225c30982890b4a) (w 0x1f6a037c00d0522 0x8a464387eb17d6 0x248c53488ee8117 0x9b4534887c85c7))))))))) (q (q (q (q (q (q (q (q (w 0xbae0f082e317d2 0x215c178ca5b0b3d 0x1bc27d808b05d6 0x168c00e85970c1a) (w 0xa4444b82890b4a 0x1f2a037c00d0b32 0x165c3e882290ace 0x8040a5882885d7)) (q (w 0x22320a5c1e317d2 0xbac0a58ab31352 0x16842cb860d00de 0x225c14485a50b46) (w 0x1be00685990522 0xbc20f4c1e90f9d 0x1e6434d42eb9362 0x165c1758b0505e3))) (q (q (w 0xbac0a5887a85d7 0xa4444b806f03d2 0x742cb860d0512 0x342d285a30b42) (w 0x1f9428d8af080df 0xb0408987e3010e 0x1de43b986c70e46 0x13ec0de8555053a)) (q (w 0x52e3e482f30f96 0x13ec5b987a901a9 0x192c4e140d58a46 0x3543e581e98502) (w 0x8fc51f80e902d6 0xa8c4be876d0d6a 0x30d444b8a8b0f9a 0x77c19d814b01a2)))) (q (q (q (w 0x8a43f587cf0116 0x18343f687d10f12 0x15dc2ba857b0aaa 0x342cc85a5003a) (w 0x29944fb40d580de 0x299455940e98b2e 0x8fe6478c6c8297 0xa064e18c890c95)) (q (w 0xa762aa88e3047e 0xa7455a828104d9 0x342cc860d0aaa 0x26a4636426d81aa) (w 0xbcc64788288503 0x2b455a42818502 0x2e0a140c281015b 0x2234419809b02a6))) (q (q (w 0x54e140863f1282 0x21bc42b8c8f0b3d 0x13544d74281803a 0x9b40a98280853b) (w 0x16842cb860d01aa 0x342cc85a50b46 0xb044e0878e81ab 0x14720a9c4490226)) (q (w 0x9440a9426d87fe 0x54c58487c882a7 0x1bc0de8681112e 0x743e785a50fa2) (w 0x1fac13687e30116 0x3543068c870b32 0x1f2a045c00d0b2e 0x1f44114808b05e6))))) (q (q (q (q (w 0x22e00685a50c1a 0x9462cb83c305e1 0x323c48d815305c5 0x165c6178c2d01d2) (w 0x94443d80e9912e 0x29942cf4153837a 0x54e2cb8153037b 0xd1c426829d1029)) (q (w 0x2b41e180e9036e 0x22c47181530502 0x1684306806f01aa 0x342cc85a50b46) (w 0x20ba045c22b00df 0x22c00685a1024a 0x270c043864a815b 0x288441183ed00a2))) (q (q (w 0x7a4414883517d6 0x1bc306808b015a 0x155400685a30aea 0x30ec006405183be) (w 0x342d2887b00a2 0x21e00e885e80a3 0x13aa028c00d00a2 0xe7414f408b8522)) (q (w 0x14603780510146 0x1460288c430019 0x205a037c5bd0aad 0x32056c22b0442) (w 0x2232043c051010e 0x3562cb8c8b0296 0x3a63f48c8f1241 0x2c02092c23f0451)))) (q (q (q (w 0x1f8c19d84471662 0x52e2bc85750fda 0x13441d085651591 0x257c48e87730dea) (w 0x24044928525088e 0x92c48d88cf0f5e 0x266c20388291462 0x52c14e8a690b22)) (q (w 0x64c4d78ab107a6 0x183406a80e9024a 0x15e42ba8597010e 0x52e00685a50b46) (w 0x18340a581bd0f9d 0x4920a5c00d0b2e 0x52c06a80e90732 0x16942d180870c1a))) (q (q (w 0x132a06ac8e3001a 0x3200ac0150026 0x2144e440e98b32 0x29e26f80a6824b) (w 0xeca0a5c5a100a5 0x3543d641539542 0xba20c9c1e501ab 0xba20dec1ef0b26)) (q (w 0x20c06941e9805a 0x34e471878b0326 0x101c20c859f003d 0x26bc10588808327) (w 0x74006860d0326 0x356069878b01aa 0x8a62c585890761 0x30c41882131861)))))) (q (q (q (q (q (w 0x74306819316d6 0x30e262885f04c6 0x30c3238bd30779 0x217c00e860d003e) (w 0x30e069878b01aa 0x30c0858c37105d 0x1c1c069878b01aa 0x14c4d780568187)) (q (w 0x2cb40ac82630326 0x14e00e860d003e 0x34c11fc193135d 0x14c064878b0c1a) (w 0x35442f80c3186e 0x242029c0d30f16 0x18340c98053135e 0x8fa029c0d30f16))) (q (q (w 0x83441040918c1a 0x34c3c5885f0122 0x2a4114851c8123 0x14054c64508b6) (w 0x74306801f0326 0x34c3c580d510be 0x184095405380a6 0xa5c13484e305de)) (q (w 0x21b443887f510c2 0x252030c86510ae 0x311402b805f011a 0x35c4d78bed00c2) (w 0x2cb450b8ac50f3a 0x6ac4d78597003e 0x14c0488c370b9e 0x18343c5819301aa)))) (q (q (q (w 0x1652029c8e301a6 0x15e3068a35010e 0x17e043822b104d 0x7ca030c5271531) (w 0x16cc638408d962a 0x256042878c8123 0x2082061c22b00a5 0x52c3dd80a3034e)) (q (w 0x272c41040c980a6 0x30e06180c90e12 0x14a064cb3d0fed 0x2882061c0c30e92) (w 0x94c44b885f03c2 0x88400287070186 0xcc41340c380a6 0x222a019c22b015a))) (q (q (w 0x34e043800d0b4a 0x70a061c7530185 0x24406140d5803a 0x2082048c0530e92) (w 0x1d22061c0530456 0x1f644e440d7935e 0x69c325412b935e 0x1dc4051860d1562)) (q (w 0x238c02980910186 0x52e00683da8123 0x8843a4808b001d 0x1074424400f8146) (w 0x64e55888808117 0x6ae43180870ed5 0x6ac00e826d0385 0x2420d5c5b10c1a))))) (q (q (q (q (w 0x52a007c053001e 0x34489414b8b3e 0x34476405780ae 0x23da0e1c60d1462) (w 0x452110c8ed010e 0x21c00688310b4a 0x3410a8192822b 0x19143e189c318da)) (q (w 0x64e04880530c1a 0x242c48883ad1219 0x2774556805700a2 0x14c05181c3083e) (w 0xbcc49f40518122 0x21c00680d30b42 0x200c13286c28387 0x2c542778c270a3e))) (q (q (w 0x243c4868913108a 0x70e5c481cd0386 0xd44e1823900dd 0x16840ef893f079e) (w 0x36043800d01a6 0x2ee451c850f0ac1 0x1e143c187190dca 0x13bc1b5853b11ae)) (q (w 0x270c0ef82a0806b 0xfcc01a89110ee2 0x232c4868913022e 0x1784006890f0f56) (w 0x29b411081c3112e 0x14c0c980510b62 0x1d4c061800f0122 0x14c306814a801b)))) (q (q (q (w 0x24400681ab001a 0x47420580a8801b 0x9e4361892a806b 0x13bc127851f036e) (w 0x1cc42f08a830116 0xd43b882f9068e 0x93c0db82c080a3 0x1b1c3b883471086)) (q (w 0x23c458881170f0e 0x1a0444b805111de 0x3401a800f00a6 0x3e3dd80910186) (w 0x3a01ac3ab0c11 0x14c06180a3034e 0x3c0958770801f 0x345f6800d00a6))) (q (q (w 0x340498052801b 0x1c019400d91c6 0x3e00680530146 0x3c019c10f0e91) (w 0x3e006841500a6 0x20c44178b6b0ed1 0x1c590883508a6 0x3402980a30456)) (q (w 0xb94006895b0496 0x14a007c00f001a 0x3400784150066 0xce20780d6801f) (w 0x1c006805300be 0x14600680530146 0x4441380f31055 0x14c051822b0906))))))) (q (q (q (q (q (q (w 0x3c125800d05fe 0x34201805700a2 0xcc02980d700a2 0x28c003800d00a6) (w 0x209a007c00d00a6 0x3c029822b022a 0x340198052801f 0x14c0518007001e)) (q (w 0x14c3a4899b001a 0x461678c18801f 0x1c029800f0159 0x238c029800d0146) (w 0x17a413a860a801b 0xce0ef8be8801f 0x82028c7d3113e 0x863d6800d0b32))) (q (q (w 0x1712029c24b02ad 0x3202bc4f307c6 0x8bc006405f81d2 0x22e1338a32810f) (w 0x10fc16940918daa 0x119452040938bb2 0x2b6139878c8153 0x1c32061c5b9145d)) (q (w 0x77c0ce40d38616 0x21e04388ea81af 0x3a628581a306c1 0x2082079c7010e11) (w 0x8ac051831707f6 0x456420897e821f 0x172a043c10f010d 0xb1c389410f8b5a)))) (q (q (q (w 0x149c0a18a7e823b 0x52e58d81ee8257 0x7ca0c9c1cb02c1 0x179413e85c9006a) (w 0x1cfc2a440358c6e 0x2fc442541a386b2 0x96c44941a78a2a 0x24604888bf107e)) (q (w 0x20720d5c01712c1 0x70e45b883f027a 0x1cd20b1c1630f21 0x28405c41cd8032) (w 0x104c5e582e88143 0x112408e878e8173 0x14ca08ec4ef0226 0x4fa110c32d066a))) (q (q (w 0x172209fc64d0d5e 0x21c3f742298826 0x112c36f422b801a 0x149c22c42398bfa) (w 0x93e59e87c8847f 0x17f2128c6cb0dd5 0x17ca131c52304de 0x1524264426d94fa)) (q (w 0x8961fd822484e7 0x420d7c09b035d 0x9f43c94011866e 0x98e226826284eb) (w 0x17f213ccbbd0969 0xb407c427d92c6 0xdc18e42818836 0x99c2938bd6806f))))) (q (q (q (q (w 0xa8622880ca853f 0x17ca06cc25b01b1 0x2852151c5d90876 0xff41d942c78c72) (w 0x7a171c39505a7 0x2832172c01d0b92 0x176c06c42eb888e 0xbce27c829a85e3)) (q (w 0x3ba17ac05f0f59 0x73620681cd0106 0x1e2a184c22f0f15 0x7340104311810e) (w 0xd143df83090146 0x165c2d987bf1152 0x11c3cd81c10f8e 0x6400d8045007e))) (q (q (w 0x643cd8c390f32 0x11c022803f0036 0x87c0b1403f8f32 0x5c00c8b830f2a) (w 0x5e3cf87990036 0x16e402282b118ed 0x11c01f8235002e 0x33c3c640178f32)) (q (w 0x6e57383a08033 0x5a01fc20b1151 0x2941d040178426 0xf942238c1b008b) (w 0x131417d404785ae 0x33e2628552814b 0x1c220b1c4c505f9 0x16ec38441c18a9a)))) (q (q (q (w 0x8d62da8708839b 0x1c22158c2f70e11 0x54438442f7899e 0xbee556870882a3) (w 0x1c2217eca4d0e11 0x8243844315986e 0xc5e2d587088413 0x1c220d0c1a10e11)) (q (w 0x1bc384431991b6 0xa7614e870880df 0x3a218dcc950e11 0x166400640e9898a) (w 0x5e00b88208643 0x22a2194c00d11d5 0x344544017802e 0x5e0d58016865b))) (q (q (w 0x11c2bf858304d9 0x111c27782d70a36 0x10340e78010808f 0xcc419980210902) (w 0xc84306801f0656 0x4600b80870f16 0x5c43d8b1b0185 0xfe41e3401f90be)) (q (w 0x12e00b804a8187 0x18ca0d5c0170661 0x5c19541cf802e 0xb3e00b82ce84db) (w 0x28ba165c0170595 0x5c5274321802e 0xcbe00b8a9c8657 0x1a6a0d0c0170341)))))) (q (q (q (q (q (w 0x5c1594331802e 0x83e00b820e8567 0x180200bc017005d 0x12a017c6fd0e56) (w 0xe0c5694333812e 0x6dc15d85c4866b 0xcde2288b488577 0xcee1a683490649)) (q (w 0x15a19ec19b0a91 0x258c179405796b2 0x171206cc5db01b2 0xbce2ba857d17f2) (w 0xce416f825106e5 0xce62d68a6884a3 0x7160e481c50095 0x1e2c0e4c0871151))) (q (q (w 0xd1630a84888683 0x308211cc5150471 0xfc457c434987c6 0x106c50b82e4869b) (w 0x172c32280d485cb 0x10243d9409f813e 0xd3e31d87b281ab 0x1eca1a9c4190f65)) (q (w 0x123c3d94355881a 0xd6622e87b286af 0x1eca1aec4930f65 0x11ec3d9436188f2) (w 0xd9e24887b286cb 0x1eca1b7c3790f65 0x12543d9437386f6 0xdee1bf87b286f3)))) (q (q (q (w 0x1eca1bfc4170f65 0x4843d943818802 0x49e09387b28243 0x1eca1c6c49f0f65) (w 0x12743d943978932 0xe96240847c8733 0xd6a1afc48106bd 0x1204230435b8902)) (q (w 0x4a62408128874f 0x5d21d5c4810c95 0x4c0fe41758be2 0x7f61b785728027) (w 0x30a1d6c3530ba1 0x5545a140c38562 0x1fc18841558bfa 0xdcc18e43b19152))) (q (q (w 0xdce00888a8863b 0x9621e1c6bb0885 0x1aec36f42598d76 0xf635d803c878b) (w 0x1b8a1e3c6bb0cb5 0x1aec38143cd8d76 0xf5e35d8656879f 0x27321edc6bb1639)) (q (w 0x1aec3da43e98d76 0xfbe35d8a8687db 0x12a215ac6bb0569 0x1aec5e743f98d76) (w 0x100635d896887ff 0x28211cc6bb0471 0x32442b42e385c6 0xe5406140c990ea))))) (q (q (q (q (w 0x173a061c465039a 0x100e2d681cd86a6 0xe62204c32b0ae1 0xdbc191437b86f6) (w 0x64e1c181928647 0xd841f8811301d9 0x96c4b240ed88ca 0x102e462804a84b7)) (q (w 0x139c076440d8656 0x2be1e780ae81db 0x10564b689f316ed 0xe7c20bc1370801) (w 0xea41c4838b00ee 0x1de4b689f30742 0x1964220844f0799 0x129400580710742))) (q (q (w 0x2d4c25d8b550b06 0xfac27982d70966 0x14a428b84168017 0xe0c08081a0873f) (w 0x544511410183be 0x105e1b783248753 0x15ba20cc5270bf9 0x13cc05842f785ee)) (q (w 0x50c3be40b187e2 0x107e1f885c4883b 0x22a2216c0830f15 0x104405e442f842e) (w 0x2cf4413443b805a 0x1f4a21fc81b0fe2 0x2bf2127c7df049e 0xdbc1c6444186fe)))) (q (q (q (w 0x49c090804a871b 0x95612a88e68887 0x2ea218c4310749 0x2aea222c02d06fe) (w 0x9520cfc5c1033e 0x139c3d2425583a6 0x113e013804a8897 0xd4e1a980c50ba1)) (q (w 0xd361a68ab90eb1 0x114e3ac89f512e1 0x22a438680330979 0x1164551823288b3) (w 0x49c05d42338e1a 0x29457f4459804e 0x3ec02584450206 0x4ec0a7838308b2))) (q (q (w 0x16fc04d83810166 0x29aa059c2330e1a 0x3ee38682cd059e 0x16fc2c9858f0641) (w 0x166c076413b8e1a 0x77c03788eb01db 0x3b41c182e088b3 0x8cc22c88730c52)) (q (w 0x26c2df813b07a2 0x22a4111870d00be 0x1ba076c0b30892 0x3b43d2406f83be) (w 0x3b638680fb080a 0x73c102807f01dd 0x238c076835f0f1a 0x2cc45487ad0356)))))))) (q (q (q (q (q (q (w 0x40c07d83fd080e 0x26c2df813b07a2 0x26e16682330e1a 0x2ce11d85810481) (w 0x3b6016837f0645 0x147c3b089f5009d 0x3ee57985cc81df 0xc7405d82ed0321)) (q (w 0x4ee02587c5024e 0x1e3a0b0c32b02c1 0x40c21841918226 0x175c29b89b4839f) (w 0x8ee20782fa840b 0x131c26581990299 0x4ec4c180bc85c3 0xe1c1bf80430052))) (q (q (w 0x4ee1798a508053 0x13fa179c0830875 0x3fc1d2431d8a02 0x5440af40ff886a) (w 0x2141db898882bf 0x1ce423583ce8647 0x66439985490346 0x128400a85f9098e)) (q (w 0x10ac033839e86bf 0x5140c380df01c2 0x541af8301096e 0x145c25084f30b36) (w 0x18540d140678a52 0x6640c082c101ee 0xb0c14c85f9096e 0x12342448067058a)))) (q (q (q (w 0x1b1c1a6811304ca 0x1d744f987670d32 0x12843ad872b002a 0x1d9438c83770a2e) (w 0xfc42cd84f30b8a 0x21422f81f080cf 0x2d2c3fe88cb04fe 0x2394286896d00ce)) (q (w 0x12dc0a1885d0a4e 0x1d744f984a10586 0x166c27983f10b8a 0x23ac1488894810b) (w 0x1214163800f0582 0x61442e8085086e 0x12dc18681430302 0xb1416188dd11ca))) (q (q (w 0x1d9c363834d0942 0x1d9436c875d13e6 0x166c27983f10b8a 0x1a92007c5270a1a) (w 0x216170861f0cd2 0x1f3a028c68100a1 0x14643d80510466 0x8cc44740df845e)) (q (w 0x10f4033404d809a 0x774063824280cf 0xf3c32780df0bc6 0x5f40a180150d6a) (w 0x13400785290a2e 0x4dc117808505de 0x1cac3b286d9028a 0x1b1c16082890eb6))))) (q (q (q (q (w 0x6140c082170ece 0x12dc09e84b30a4e 0x17143ae89f30942 0x17042cd84f307e2) (w 0xa340a6827281c3 0x65c0a6417d8522 0x1ce40be80de830f 0xbbc02680e10d42)) (q (w 0x85c1178289010a 0x1b1c1a685c10582 0x1cac3b286d90ece 0x5140a1813d0eb6) (w 0x12dc0c28181026e 0x27cc25985170a4e 0x166c1f885c50eba 0x71a042c4a109e6))) (q (q (w 0x93c3e740df8336 0x26c21f811081c3 0xe2420040e181c2 0x4420bec3a10716) (w 0x44604d88350592 0x1f7c3e781250f91 0x5f443d8111024b 0xbbc1898485042e)) (q (w 0x1704333861f0046 0x1d9436c875d12da 0x17143ad872b002a 0x464089859b07e2) (w 0x26c092417d822e 0x1fc40318826824b 0x60641a88290f96 0x1eb40d28063067d)))) (q (q (q (w 0x18c10b87f680c7 0x18c10b87d080c7 0xe82031c181024a 0xbbc56141258872) (w 0x193c1c8812500c6 0x44c08b817d079e 0x145c294800f010a 0x50c0a281370a4e)) (q (w 0x1bf425b84b3027a 0x543ae89f312da 0xfc42e2875b0e56 0x3e25084f30b36) (w 0xf41e080f50691 0xb8400986a5071e 0xbbc2638199002a 0x1bf410b803d8b36))) (q (q (w 0xfc42e2875b0e56 0xd1417340638b36 0x1c2c1fc854908ae 0xf3c1eb83cd0e72) (w 0x3d610b814c810b 0xf2092c1990d42 0xe3c1bb831d03b2 0x494364864f08ae)) (q (w 0x145c503813705b2 0x2b0c0f68199010a 0xb5c16a82ef098e 0x1cac00a800f0586) (w 0x267c3b287190942 0x27cc1a6875b0dfa 0x13cc1f885c50eba 0xd340428b5d0b36)))))) (q (q (q (q (q (w 0x1c643ae89f3133e 0xb5c16180150eca 0x1bf4561800f05aa 0x128417784c70332) (w 0x17143ad872b03da 0xf62cd84f307e2 0x8e409b86a305c1 0x149c10b8267140e)) (q (w 0xbbc561803d01d6 0x1d744bd89f30dfa 0xfc42e2875b0e56 0xb0c25084f30b36) (w 0x69c057403d801e 0x149c60a82670546 0x2aaa042c1770956 0xc0417040eb878e))) (q (q (w 0x49607b82950916 0xdb40bec4210915 0xfb42a4418186ee 0x4c42fc41858e76) (w 0x109421183010cca 0x11ac09284890916 0x1c643ad872b0942 0x13cc1f885c50eca)) (q (w 0x4c417041258b36 0x108c18086650bf2 0x184414b84890916 0x1a8c09281a30c2a) (w 0x1d6c3958015030a 0x1c640c083270942 0x166c27985c50eca 0x9fc191412587e2)))) (q (q (q (w 0x1f7c3e787c908be 0x8bc43d81110fda 0x4462e082170446 0x21401e82d705a2) (w 0x25ec00782c305aa 0x13cc1f885c50eba 0x616116834d0b36 0x65e2148425090d)) (q (w 0x4c609881d70299 0x6662138423090d 0x121c08483f91555 0x175c2ee8457091a) (w 0x65e3648197079e 0x6641c9800101e9 0x132416c81310cca 0x131c1808197045a))) (q (q (w 0xb5c16a803d030a 0x1cac00a800f0586 0x1d9438c84a10eb6 0xfc42cd84f30b8a) (w 0x5ec5f8811081eb 0x128428b8507140e 0x1d744bd89f3132e 0x1232098c59b0b8a)) (q (w 0x46412c417b82fa 0x4c41e6817b0212 0x65c07a86a30d4e 0xb4400a87650e32) (w 0xf416a82d70586 0x614263822d0602 0x3c3ad872b0942 0x166c27983f10b8a))))) (w 0x1eb 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1338767789881998520019520950681604),(2,2064508),(3,136902687924376),(5,59157542131308132142980326755477463046),(6,8523808833),(7,299612623073596295416759459885),(8,16979583041),(9,163424407381515613989675089924),(10,13208400238713586335751),(11,1085478023397187742),(12,120409073868828),(13,6896534309053738621164861247889490),(14,974901),(15,140204510199860),(16,116556755902488),(17,9740061028098951421956),(18,9187505485984119988377),(20,3813890246367848004380812764932646320359530581),(23,8376927351593282970459234346778646),(25,968378385771700377),(26,9408979025201089388717),(27,42540427933785968189895573222295388296),(30,2454426608218900915107237057634332),(31,450613),(32,1139531116745236628),(34,2495003807733439070947687925432388),(35,4612194980717128228937),(37,11678236816),(38,76171477076534302637301814),(39,111225344864159682825560109),(40,76471568240714762345152536),(41,99516070469660),(42,1117002670965063745),(43,2576175541247943418765349703090221),(44,1062181872851422762905601449992),(45,38388006967746293205008432),(46,1605732),(47,8523522113),(48,314474552747727231760134938660),(49,90552450345188532988337305661437019592456510671814660),(50,10256632915856673923093),(51,20106784473939827658558116055291895837),(55,824258248953741414),(57,13134568225872583958569),(58,140204444663932),(59,38091568504006427437466809384741607941358917754886),(61,139100368871452),(64,86321931657300),(66,517249969179165332601507923114270552080429),(67,532505),(69,1135009365041324077),(70,103366241001556),(71,16644489281),(72,138550948757565),(73,15827869416879370706970),(74,117110136283164),(77,100616656592982),(78,968378385771675807),(79,139104933036085),(80,7969957310228610580616),(82,13423403111),(83,37783433332437438158970921),(84,103371385356380809277906966),(85,9150400295663697403962),(86,103916399665180),(87,311994743918519654298616873006),(88,2535603294400404365641304639086652),(89,11584834534455803985946),(90,99517413433497),(92,75264709096032758347800724),(96,16643530793),(97,968391031362732127),(98,141304358969440),(100,7859132662421911928860),(101,12544330956260780974100),(103,1144045712696524903),(105,64682143584893574792577044),(106,119311307448416),(107,855784546662424678),(108,309521584181328966144806576173),(110,314474553374925539114781876260),(111,108203214755541699262930991),(112,41209779763240936913340882661610323992),(116,131957435752551),(117,311989605208932944843932565510),(118,8892235975916099149920),(119,279807698175922038052412039204),(121,140203907399782),(122,65300779719542211157251574279224795164),(124,972864940955304072),(125,3925075450783618379819196245455508394859429894),(126,1603340847951945795),(127,122609909063777),(128,74357830061201471201935462),(131,2535603290470768222057908778074148),(133,12080128041),(135,17181909118),(136,485309976564776542854388711452),(138,13909331476968385454153),(141,14056963984599689240664),(142,279804977834492407918379696157),(144,88521357598816),(145,99516071190556),(146,90553181185216985546074185395717153617422695409188896),(147,88520954880096),(148,725166411895406689),(149,107599010095646715792498733),(150,126037194830559324255322173),(153,124825206662251983023669283),(154,13134568226422339739683),(157,20771641897889357776962290898417713188),(159,20771479613851007510316186828466847764),(160,107599010140682712871411717),(165,12147916854),(166,10846928735012546469922),(168,96218610196582),(169,8117540287062321045652),(170,1032556847395154903053548322901),(171,103366240968732),(175,792729753027149926),(176,132502493905054),(177,14362927207),(186,837753651719577661),(189,12986944727089064575008),(192,871539107465737146605353828369),(193,5760474216501333891119185895047188),(194,20106825038759034961817894757180219420),(195,10846969271807239315490),(200,871543943390394555002683662365),(201,1085468127121449062),(206,855784546461098086),(207,113646849008260079369855063),(208,8892154895179149541478),(210,1135007169977983041),(213,219),(215,1148536115030319257),(221,118760746066073),(222,8412688192242479177876),(223,1042378157802076468892043608100),(224,140203907735654),(225,1026915284315275301),(226,97318390276254),(228,25),(230,136905707692128),(231,1004424227301351521),(232,14020088511400132485149),(244,564565947767651419570452988041),(246,13208332683068834390054),(253,8892303531561723437201),(254,9445818463005349118048),(255,104465886920854),(258,309519165960727844261875646512),(259,3763460089245669244944),(260,7933005282983690838118),(262,12214247465),(263,14765695124),(272,1135037413527871660),(274,140204443893813),(276,1148557009912242329),(277,139648178257985),(280,10201538601),(282,17114783846),(283,17114800224),(285,136903493492838),(287,2535603288354815978322932367990820),(296,29017319088586640263872516),(298,34155954888288459867660308),(299,98964435607611),(300,1783450743219552262),(301,1711436585125765165),(303,1135006073687121981),(305,14020088508101597437981),(310,205),(314,139100905971756),(316,7220847340483807024486292795359268),(318,1697925786243924028),(320,9187383865151862284436),(333,13872496543862660702281),(334,1121496923871846502),(335,940942028866989159238418833453),(336,102763306898245296610058260),(338,1121514516929642550),(343,105015844192401),(344,118210990497894),(345,117111478624409),(346,32702359268957250212457692545293912996525304233988),(348,108863933456486),(349,20106967040385967671505755085683925024),(350,12544222867120810532893),(357,197),(358,199),(359,211),(361,8117535783464169840788),(367,11953868503918762827780),(368,59488916131983744046680402108340305954),(369,66498890031611233592049800),(370,1139547608412528693),(371,945889557857517473087800000574),(372,8412688192243150422164),(373,14020088499304699232315),(376,1711436585461309485),(377,7859218298442515480729),(378,14228119617),(379,72846488431842334396964966),(380,14362935495),(381,16711876710),(382,130856313757798),(387,1603406818917769252),(388,10201538625),(389,37783433305408145155653652),(391,16644489257),(392,1245249),(394,136903493099622),(395,855784545856962662),(396,100617126486118),(397,136902687793254),(398,15237542090670196015154),(400,16779231410),(404,17046634561),(405,132503030800542),(406,1040504),(407,118761551470745),(408,139104731226293),(409,824254399589310608),(410,905324141758062694),(411,20771662145633012813227876524625338397),(412,136902687793278),(413,995414278663643272),(414,13503584177088541573183),(415,963870383936290881),(416,152),(419,139100503318701),(420,846787561231138974403494821961),(421,1153054011731583152),(422,299615645461950335877518991405),(423,141304359002208),(425,140204443902048),(426,119311307055200),(427,122610379333728),(428,121510330343520),(429,941364485729419361),(430,141302211256416),(431,267898183939766524827427024594004150859299438960590864),(432,140202699579488),(434,140202699120736),(435,122610379268192),(439,132505178546272),(441,2072703),(442,12396716465226405969936),(444,122609573568608),(445,77380144785897670455730272),(447,119310501748832),(448,119311441272928),(454,77380144776890473952575584),(459,9445732885817342951520),(460,9445732883617782431840),(461,1121514514916376600),(466,1004422578033639521),(467,9298154428527721807969),(468,1085463728806232166),(469,1157564759124344929),(470,140754199715936),(472,12147990677),(478,12215287976),(481,119697676230353639034028061),(482,1783483732595408962),(483,1841997538375368710),(484,77078208586985036366405785),(485,136351657033793),(486,1837526928123854914),(487,1769972933713297474),(493,7971868421699069449160649796501540),(500,262470491963644309505084358662),(503,15053020599040051159106),(509,140204444033176),(511,2576128490155725788161253572739078),(513,136899466346592),(516,9445818464105330450590),(517,792729203271516313),(518,1085463179050598553),(522,1032474637598514425730978979908),(523,8892303531561588949088),(524,14020088501504192249901),(526,279804977834492407918379835437),(527,13872496543862660800585),(534,117110136283160),(535,991287),(544,7416352313939464454240),(545,95668317397088),(546,7416352313939464470624),(549,109959283810407),(551,783719254499467401),(553,279805582445030211018172047405),(554,106389641527147773028442129),(561,9298154428528259072029),(571,12913288357382577635358),(575,12147179564),(606,12080586817),(609,12550840468),(634,1026930674324283433),(663,12618117933655130808342),(676,13503584177088541573166),(677,13503584176538450182190),(694,34155881083312061513310249),(726,16712130686),(739,103915996815404),(751,37782916796574630708518941),(764,108203214751036998446268454),(767,12282404925),(792,1153061708313116862),(800,141304358903904),(806,37783433377474536360345636),(807,14499438098204019703812),(808,14647012050793696116740),(814,1715937986401337432),(821,3350793),(830,14056968488198980911154),(831,3252501),(838,14020088513050473963580),(844,3547421),(849,3252519),(851,3350823),(852,3219755),(853,3547437),(858,3383611),(865,18777536198219978401174215792364224537),(867,3547457),(869,3252549),(873,2190757759251544668352068463411268),(877,2292174757820739162940198795452420),(878,9408965512754617630815),(880,16980598910),(882,3481969),(889,113945870599076777038479420),(890,3449173),(894,3383639),(899,1867876),(908,3514721),(912,126035128867289459990167588),(913,3449189),(917,3383655),(923,702630265642000443),(926,83571004678233),(932,12214345753),(937,15369666760),(939,92369177813047),(940,111225344823623436009480237),(952,1490969),(957,35893476559417857741561012497716887612),(958,279804977834492407918379769892),(965,1245208),(966,1277980),(969,1409068),(978,1638472),(982,1736788),(984,106390158144070977000759328),(989,1966192),(1023,11806776483217989402672),(1040,1376296),(1071,1474612),(1075,12080128055),(1085,1490998),(1099,1523770),(1108,64),(1124,2292179711696442697310855957446664),(1126,88521223381088),(1129,20771662155537440301522509057554415676),(1137,2031736),(1141,2080894),(1156,12618536781614682906631),(1182,129661463554729384641896480),(1193,13134644792563942072356),(1198,963853891261964377),(1206,3416405),(1208,13134590743870720876589),(1209,117110136520857),(1210,117110270763161),(1213,3416445),(1219,117110606307481),(1220,959370086871089309),(1222,309521886412716319656584380466),(1227,3449209),(1231,3383679),(1237,14161453204),(1238,990910679572979860),(1243,11275280449),(1244,968391031162069145),(1252,12282405012),(1255,500914421643819640010762882085025894088710),(1259,977365239832690760),(1263,140754200109209),(1266,14020088505352482988061),(1269,703187724824866011978448142348),(1270,37782326356633139330547744),(1273,3416421),(1277,633898146049189266215262355601),(1279,118211795673241),(1283,13134626775416653520932),(1287,14020097521898190503981),(1289,1873563973359304792),(1295,132502762365064),(1300,1878069772278399068),(1302,1080989268317249641),(1312,103367511432038939215175702),(1313,1711437685778645052),(1314,111225344855152483302383633),(1315,1693419987324903511),(1317,110512731136153),(1320,309521886523486867637536489532),(1321,940942028867007175288410308644),(1324,106389641527147773028802592),(1332,136905708085401),(1336,299617156803705809000379121700),(1339,959370086871089305),(1340,68626385290013864731876430773832441957),(1342,14056905430107817787460),(1344,309519165960714326864380264496),(1346,15532644956004581916740),(1354,9187383881097264046233),(1359,1711436585125814331),(1363,1711436585864364092),(1364,959369537115234457),(1372,3088753),(1373,13872496541113680330839),(1374,100063678824501),(1381,111225344855152483302449200),(1383,1693419987324952664),(1384,103367511405016791560798230),(1385,110512261349529),(1390,117659958976631),(1401,2150175607069896720337866078683142),(1402,12214804533),(1403,1085478022726099097),(1404,1693419987928932440),(1405,309521886523486864888958820437),(1409,10201538613),(1413,2292179711696774761222180664901661),(1416,14093884482798926438459),(1421,12148170806),(1439,106389051208818866430148639),(1440,103366375415956),(1442,106389051217826065685323808),(1443,14462814868371346866222),(1444,20771662145633012960815346511126167597),(1445,1531274456747122755),(1447,103366643851412),(1450,13134568228071808999492),(1451,1711436583582261277),(1453,12986944727638819987479),(1456,14056833363716612964420),(1459,1080989268317118505),(1466,309521886228302930912586891324),(1480,1135009372893569078),(1482,141304224751742),(1484,1148557009912217778),(1485,2190757759251544686370865824809028),(1487,292182262422707962826025648148),(1490,12080586793),(1491,111225344864159682825420845),(1496,103367511432038939215175750),(1499,125359158362309),(1502,37783396461468940426248280),(1507,106390084249006641569308697),(1508,100067236438119),(1509,136905708183753),(1514,2535581007550171788191001263603741),(1521,17114800369),(1526,16711868629),(1529,9445818464107209531561),(1531,7969817686545936883848),(1535,102816485154844),(1538,14020097521897922068509),(1539,309521885637935051961773850653),(1543,117108257234972),(1550,14056981996249419653156),(1571,138542827675701),(1572,138550008324149),(1575,16845856894),(1587,963880283634851912),(1593,140204444033049),(1608,102763085447249917576388681)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2320383 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x294c10b81370299 0x1a84088852704ce 0x614264822d01ea 0x1cac3ae897b13e6) (w 0x166c1f885c50eb6 0xb5c16884a109e6 0x44207ac03d001e 0x426160822d04ce)) (q (w 0x38410b80c91101 0x1704095852704b6 0x45c3ae897b13e6 0x1d6c39580df0212) (w 0xf407a81ad0942 0x1b1c00782d105ae 0x13cc1f885c50ece 0xb5c01e81110b36))) (q (q (w 0xf6116800f05a2 0xcf42458301098d 0xc41f483ff01ee 0x1ce40c3812f0312) (w 0x145c03383cf0d42 0x27cc355834d140e 0x543b287190eba 0x8b400782d50586)) (q (w 0x1b1c16080df042e 0xf413281130ece 0xfc42e2875b0e56 0x19e279859b0942) (w 0xa3c03180510099 0x8bc11185c10076 0x140c263403b8512 0x6040c68305079a)))) (q (q (q (w 0xec12c803100b2 0x53435186a70786 0x1aac03384b1026e 0x1d9438c875d12f6) (w 0xb6416a82c3002a 0x37c10b822d001e 0x44c3b386c70582 0x1d6c395803d04ca)) (q (w 0x166c25083f10b8a 0x1854075403189e6 0x494245805901ee 0x7b42648301060a) (w 0xb0406f80310bf2 0x543b28719069a 0x3c250875b0e56 0x17143b386c7045a))) (q (q (w 0x44c2cd84f307e2 0xf3a018c03d04ca 0x1a84034806b063a 0x5fc0a6801301b6) (w 0xadc018403b826e 0x14605587ce809b 0x16604d89b91051 0xb9c010887b0f16)) (q (w 0x861e787390a92 0x4dc01d80bf0025 0x17e40108517140e 0x1cac37e82ff014a) (w 0x27cc34c875b133e 0x994089822d05b2 0xf4026822f042e 0xb5401881ad0ece))))) (q (q (q (q (w 0x17143ae800f0586 0xd342cd84f307e2 0x26c02c88268027 0x904010c87b00a2) (w 0x85c2e085010a06 0x3c4057822f0446 0xbbc180848b08e2 0xbfc05280850026)) (q (w 0x25ec3ad86b5069a 0xb0c3b287190eba 0x8b400782d505ae 0xc40d682650226) (w 0xfc42e2803d009a 0x281a009c59b09e6 0x409b807d0306 0xf14350867f029a))) (q (q (w 0x2cc0104001879e 0x428b8a0702f2 0x1234245844d01e2 0x131c26482ef0602) (w 0xbfc05285c10026 0x1d6c39586b50942 0x1c643ae89f30d32 0xb5416b82c30eca)) (q (w 0x44c116800f05b2 0x85c01881ad04ca 0xf4026822f0446 0x13cc1f885c50ece) (w 0x10f459f40018b36 0x17143b287190002 0x44c2cd84f307e2 0x4dc5034001807a)))) (q (q (q (w 0xc041f482e10a2e 0x27cc244848b087a 0xb0c3b287190eba 0x5412c86a305aa) (w 0xfc42e2875b0e56 0x4e25084f30b36 0x7b4264854108ed 0x145c5038137029a)) (q (w 0x1a8c1e3870f07d2 0x13cc2cd801504b2 0xc041af40218942 0x4c010832702f6) (w 0x6b40da82170002 0xf4089822d0062 0x1c6400782c305aa 0x1d743b2872b13e6))) (q (q (w 0xd341f885c50eb6 0xad2000c59b09e6 0x3e25082d705b6 0xe82009cb1b03d5) (w 0x110c1cc402187aa 0xee27c841e8063 0x13e401d8ab91595 0x166408d8a0e807b)) (q (w 0x9b40d583a6809b 0x16649e877680a3 0x1441ce827b0119 0x23b422388fa80a3) (w 0x146028879280c7 0x43423683e1180d 0xdbc01840678baa 0xdac28d85de8063)))))) (q (q (q (q (q (w 0x1ae111800c80d3 0x1bb203ec1b3174d 0x16dc4754085878e 0x2961aa832e811b) (w 0x2072055c36111d5 0x20a2057c8770136 0x21ec04d882713fe 0xf7c113873d0422)) (q (w 0x1bcc14d40b387ce 0x2fe1f584f305ae 0xa1a064c1770505 0x9dc3c940db82ee) (w 0x3ae0e5879281c3 0xa12078c2710f25 0x287c3c940f582ee 0x43655487928213))) (q (q (w 0x97a088c1771891 0xd1c3c9411782ee 0x2d605a87928237 0x1e4a092caf70f25) (w 0x5dc0e14035806a 0x2460bb80908257 0x1e4a097c1770441 0x7143c9413197e6)) (q (w 0x5de0c98792829b 0x5e647585c10659 0xca20bdc2530e6d 0x1dc43e8417d8b82) (w 0x60611b817882ff 0x104c13a80511359 0x60e0c08083130e 0x223c41a82190fd9)))) (q (q (q (w 0xd43f68c730306 0x10b410740358306 0xfec3ab4183810e 0x6040288182830b) (w 0xc4201ac0350be2 0xd4028c1df12e6 0x60e3ab817e806b 0x1704006803511d5)) (q (w 0x11c3d240359152 0x5f45f187bb030f 0x3a0c4c8a90302 0xfec3e5400f85ba) (w 0x342d6818914d2 0x21c109817d0b82 0x7cc13a80051152 0xd43d6414b8296))) (q (q (w 0xd40a587ac8313 0x63653487528297 0x63202cc3e500b1 0x170400685ad006a) (w 0x2d5c02c88f2831b 0x24ec53484490226 0x16b40c0818d1012 0x225c2e38275001a)) (q (w 0x23aa02cc5c101e2 0x3402c87bb17c6 0x6240f9814b0b82 0x22a4043878b1152) (w 0x64453487a480b3 0xbac3bb87190f1a 0x604002844702f6 0x1eec2e0800d0b5a))))) (q (q (q (q (w 0x22a40be86370c7a 0xd43d6805900fe 0x11fc454817d030a 0xf242e980d280ff) (w 0x17fc3d682cd0642 0x16403680350302 0x21ec2e0800d0b5a 0x1fc58d88a902fa)) (q (w 0x18dc0bc40d3800a 0x6441cd40d381a6 0xc2c3bb87e10e32 0x11fc22385db05d6) (w 0x1fb41d885ff0f92 0x5fc45480870fbe 0x60431b863d0f76 0x1fc02c806d006a))) (q (q (w 0x8ac454403581a6 0x172c2e080d3006a 0x22a42e0800d0b5a 0xe2c03883a2806b) (w 0x13b40bb87ba80b3 0xebc5db407189b6 0x34e5e4816480ff 0x1fb2078c0870fb5)) (q (w 0x26c441414b810e 0x176c223898c82ef 0x5ee12681d3003a 0x5e20bec3e5047d) (w 0x9bc033418197c6 0x616277882280cf 0x2ec41df8b5b040d 0x604471418995e6)))) (q (q (q (w 0x1bf4014804a831b 0xa63ae896d0eb6 0x2d120c8c0eb03f9 0x20c188419388ce) (w 0x6661338418832f 0x4fa0cdc4f3083d 0xcca09fc4d90a36 0x110c05e80b7004e)) (q (w 0x68e1ac878c816f 0xdfc0168bf70051 0x69e04f88e28053 0x6ea0d5c5ad1795) (w 0x303c1dc41b3880a 0x1eea0ddc437089a 0x23343c641c38302 0x5f6223817c838b))) (q (q (w 0xe740e3c2f51151 0x75e10488828397 0xa00dc6f50035 0x17f2001c1dd03b6) (w 0xd4c0bc41d9888e 0xbc427c865c83bb 0x3ce07988ea83d7 0x1e32017c2ef005d)) (q (w 0x3445e41ed9312 0x29a420e887c83e3 0x88c105888d110e 0x2bd2107c8771102) (w 0x8660f0885f03c6 0x78442f81e30419 0x20420983b4841b 0x172040c2cb0f5a))))))) (q (q (q (q (q (q (w 0x6043dd82cb008e 0x208454a87a500ea 0x238c0bc8081041a 0xb342c9858d0432) (w 0x16340e6405d8596 0x864471405d80ba 0x2c0c471405d80ba 0x1d602f88eb044a)) (q (w 0x5fc043821d1179 0x85c43d40818f16 0x60404788a882ff 0x88c10b801e811f) (w 0x7e0c688a90bca 0x73625185170969 0x7c106c37311d5 0x23e427b8938803f))) (q (q (w 0x1fa210ccb670302 0xdd210ec7e509e2 0x2d43c64085810a 0x4cc0ad818a816b) (w 0x12940b681db026a 0x19f42fa4133827a 0x5b632088ea82b7 0x1d6427787210e89)) (q (w 0x1b6a0edc2670a3e 0x3843c640098012 0x8861a788ea81c3 0x12f41678b9911c5) (w 0x1e34623889700ba 0x8340f2824d04c2 0x296202ec311188e 0x6043f4420d87ba)))) (q (q (q (w 0x1b7447542258fd6 0xeec17c42278a6a 0x1eea115c09b0572 0x8440574233803e) (w 0x862057c85b174a 0xd4471421189ea 0x6be0d781788433 0x2ba0bcc22902f1)) (q (w 0x16741a440af897a 0xc61bf80308453 0x64a03ec4f100f9 0x167402b419387aa) (w 0xbe2d3802e80af 0x81211bc26f066d 0x136407742058a22 0x5564bd815481df))) (q (q (w 0x23aa11cc5b911d5 0x18e44754235846a 0x90615388ea847f 0x23aa0e0c1c111d5) (w 0xaac4754243855a 0x93e15488ea849b 0x23aa062c0c511d5 0x18c4475425386ca)) (q (w 0x97e31688ea84b7 0x23aa130c62f11d5 0x18d4475426d8c56 0x33e30680ce84e3) (w 0x1e32139c60d0755 0x3943c640cd819a 0x38e071878c81cb 0x1e32073c0e70f19))))) (q (q (q (q (w 0x171c3c6411f823e 0x9ee06883a684ef 0x3d2094c0d10251 0x34406d40f581a2) (w 0x67c0aa875c81a3 0x81c1e040db888e 0x9cc2d6419f870e 0x7740c08a6913be)) (q (w 0x861c38020840f 0x5ce0b986a9168d 0x9c6627824104e1 0x56a139c0ff048d) (w 0x9120e9c5db03a6 0x3a6120827101d2 0x14ec627824104bd 0x68c1d942458a6a))) (q (q (w 0x58a13fc355181e 0x13b40274283880a 0xa1e2198462850b 0x634146c9b71151) (w 0x5560aa8a12831b 0x94c2b88509019d 0x12f2067c04906ce 0x10cc23188a90106)) (q (w 0x4141ae80ce851f 0x2dc5fb815d051e 0x6044718351003e 0xc5c0ff81210092) (w 0x412067c18d012e 0x33c1ab8355050e 0x25c0908351003e 0x22a40f984bc819f)))) (q (q (q (w 0x2da071c0e501c6 0x11941ab8b9f00da 0x68c3d680e3020a 0x1e9417783e3019e) (w 0x48404b8317088a 0x26c2ce84370092 0x25e0c6818111c6 0x102c0c6814f02c2)) (q (w 0x25e0c680970656 0x2de12682430819 0x22fc3ae85d51451 0x1e9405b805f0536) (w 0x7c0b180ed0896 0x238c2ce83bb0a1a 0x8aa02fc09b0302 0x10dc3d6805f066a))) (q (q (w 0x22a202fc097031a 0x6044718975097a 0x9bc06e405f80be 0x171204bc8bf116e) (w 0x17c1a040b784fa 0x110403f841680bf 0x2af203fc37f005a 0x20c0de40cf897a)) (q (w 0x38e0d288be81bb 0x22f202fc05f011d 0x6042aa8225010e 0x39610c885e811f) (w 0x416055808d04d9 0x15e43d682d71735 0xea422141218aee 0x54a0aec02d05e6)))))) (q (q (q (q (q (w 0x54e04a82770346 0x1eea008c0110009 0x7840f6416189da 0x68e1b98004831b) (w 0x25ca0d2c3fd05d1 0x70412f41bd9636 0x24e427788f883db 0x2c0a0ffca2d0f76)) (q (w 0x33412340af815e 0x7042b840cd81c2 0x93612682008457 0x80a12fc0ad03e5) (w 0x7ca13bc2390482 0x3341d2427d812a 0x313c0f1824101d2 0x52401740cd81c2))) (q (q (w 0x90413b82010112 0x32017c23903c6 0x94c018400d897a 0x17e02f83968063) (w 0x5260d4824f0095 0x1c1c10881850f75 0x6a60ee88e2830b 0x1d744f9897b053d)) (q (w 0x22a410f80e48403 0x8461bf838c81cb 0xc210fc9c9061d 0x97444940318092) (w 0x167428d81548093 0x1145a4424f87b2 0x93a022c52705ae 0x90c025424f88a2)))) (q (q (q (w 0x94e08588a88097 0x302119c2330009 0x21c3c588a903ba 0x20c10f40c19152) (w 0x3060608820843f 0x1d72098c1c10261 0x13cc2e280bf025a 0x932096c3eb05ae)) (q (w 0xde401b414f829e 0xefc1768089088a 0xb41bf84651762 0x15fc0224037870e) (w 0x116228826f046e 0x313c082814904c1 0x93a046c0ab011a 0x8e40a7410589da))) (q (q (w 0x276121809c8293 0x12f20a7c3ad11c5 0x93c19f424d816a 0x49402a424f89da) (w 0x2fc25e824f0f76 0x1704126826908a2 0x53e0a780e315ba 0x2da12ec24d0351)) (q (w 0x1e92130c4ed0a36 0x1c405b41918322 0x9843dd81910a1a 0x9741348451017e) (w 0x26c0d483d90b3a 0x110c014809a80e3 0x53c03880048053 0x1c6043878b0f5a))))) (q (q (q (q (w 0x114413083d9067d 0x1456e824d04d2 0x41405a414f91c6 0x238c002809b097a) (w 0x5b43dd878b029e 0x1eb40438071018a 0x31604d887a80e3 0x85c082c1b310f9)) (q (w 0x2fa0a7c3bb0136 0x93413484510242 0x13b428d814f07d6 0x85c43e41918f5a) (w 0xdbc02f81fc8367 0x49e093837a80bf 0x166c090850d0261 0x6cc27983eb017e))) (q (q (w 0x2340ba824d08a2 0x1eec075805f024e 0xe0405587ad0322 0x41202fc3bb0136) (w 0x13b407e87970016 0x1dcc10b86f50e46 0x9a428d84510bfa 0x1eec1dd809b049a)) (q (w 0x238c3d6805f02da 0x238c071807103ba 0x1c41dd809b03ba 0xd0438380c11152) (w 0x17e20188e28017 0x17ea038cb610331 0x58c0e0408d96c2 0xdbc01880ed0812)))) (q (q (q (w 0x2ae0e188e28063 0x36410b825f10e9 0x714091844100aa 0x1704111885f049e) (w 0x80414d40bf95ba 0x6cc06cc4f305ae 0x1eec0b6803115ba 0x88c02f4031817e)) (q (w 0xa43d240bf9152 0x26c2ce83d91576 0x842014c1df0292 0x1eec0b687a500fe) (w 0x77c0a484430052 0x167406c80bf10be 0x30438380310136 0xa6002805f1152))) (q (q (w 0xc60e281230881 0x3642bb8a7d154d 0x99c29384f305ae 0x3040a7802880ff) (w 0x1438388a900fe 0xc4400587ad00be 0x6a43c5400b9152 0x22a410b8029810e)) (q (w 0x4e13a8012817f 0xa411180bf10ae 0x12f205fc8a90016 0x22a401480bf0236) (w 0xa445440bf8016 0x1bc11487a48053 0x9b4232852f0112 0x1be1c3887b0472)))))))) (q (q (q (q (q (q (q (w 0xe6412d82650ffd 0x1bc01b803106fe 0x13c1b1853510be 0x1bf436386e50ac6) (w 0x2aec3ad87670ec6 0x85c0bb83d90b3a 0x21c3c582210dc2 0x88c0db851f0f5a)) (q (w 0xa427680bf1152 0x2c00f87bb0e0e 0x26c0bf400b8182 0x1e2c014800b0776) (w 0x2e45480c1010e 0x1faa00fc05f0681 0x2940054029810e 0x2c25e801e8017))) (q (q (w 0x2d02005c78b1152 0x21c005401f832e 0x584383400b9152 0x17e11a81a6806f) (w 0x111c0cc8c1d0635 0x84c2b6888f10fa 0x604410813d0f76 0x26dc1e581830432)) (q (w 0x2c38383bd1152 0x1f43dd406f8f5a 0x3fa052c5350382 0x90413882490066) (w 0xce0ef8239189e 0xf1c063846b0125 0x1ce43a0865107b6 0x291403e854b0e76)))) (q (q (q (w 0x6143d180938282 0x1ddc0c0831b0f76 0xc1c03987750dca 0x1dcc391876d0266) (w 0x1aac0c5816b02e2 0x6c422381990ef2 0x176c0be82670a4e 0x2fe383813d0016)) (q (w 0x1b943bb84f10125 0x1db409980730eea 0x5ac0b887730e46 0x6643bc86ab0316) (w 0x99c29381b1088e 0x2fc4714093827a 0x62c0b48033112e 0x99c0d887790d56))) (q (q (w 0x1c8c03980a5027a 0x1dd437285270ee6 0x1c1c00584470332 0x7340ca81728067) (w 0x87403e8093026a 0xcc1128789011e 0x1b940c58073060e 0x1dcc3ba86ab0e46)) (q (w 0x149c13381990ef2 0x42c3d6800b088e 0x26dc072813d0362 0x14383806f1152) (w 0x1dcc13140339042 0x1cc5c88723015a 0x76c43e823b014e 0x261c09e85271116))))) (q (q (q (q (w 0x26dc10980e50302 0x2c3838033061e 0x22a40c182531152 0x1bc4ba803280df) (w 0x2084002878b04a6 0x6600c82468067 0x238a019c1c90065 0x90400c406f972a)) (q (w 0x1ce11a81ec8033 0x1be037810f11c5 0x73c13640338066 0xca03ec1c100e6) (w 0x21f2019c8a9136e 0xce443e408f9496 0x6bc066819c8127 0x24c12081e30032))) (q (q (w 0x662d680e1189e 0x64049c00701e1 0x217c2aa820b11c6 0x2963d680470432) (w 0x1b404c830b02ed 0x53408f82810176 0x21f4016841b011e 0xa72036c8e3008e)) (q (w 0x26c1c3817b0942 0x238c2ed805d00da 0x82c471809300db 0x86442f80a5112e) (w 0x5da047c7ad008e 0x24c471809b054a 0x23c15e820b11c6 0x11c0ec87730dea)))) (q (q (q (w 0x217c02e851b0f5a 0x1c64106408f8432 0x17f45408777057e 0xbbc36982d10376) (w 0x128428d836b07ba 0x640e988968133 0xe141ca81770132 0x146c2aa8c0f0ef6)) (q (w 0x1284209805d003a 0x26610588e3062a 0xb7c170830300d1 0xe433786cb0d46) (w 0x4e40f389eb0686 0x254c2598a45028e 0x1cac34c87230dca 0x1db43bc87730eea))) (q (q (w 0x26422681130bfa 0x7428d83150942 0x82c471839d00ba 0x2c047878b02b2) (w 0x86442f87070066 0x1b444b40399152 0x6647185550032 0xaf404d810502ed)) (q (w 0x7643b986f50032 0x82c47183150f5a 0x17428d80330016 0x13bc454821910be) (w 0xc44383803909b2 0x2d442f40199152 0x265c52380c48073 0x113413485fd0ee6)))))) (q (q (q (q (q (w 0x88c10b885f016a 0x643c584ed0a36 0x22a400580330e0e 0x1dcc2be8a848033) (w 0x2d202ec5fd11a6 0x1bd43e8877303a2 0x4b42cd8c910632 0x1a610b844701d6)) (q (w 0x1a43c581250f49 0x2ac3dd87ad097a 0x1b622689e480d3 0x12f410b81bd0f15) (w 0x1c1c00c80690156 0x1445480330016 0x290200cc8a9010e 0x3a2034cb5b08de))) (q (q (w 0x5e4471408f84e6 0x86443340998f5a 0x29645482171152 0x16b401a809f10bd) (w 0x27e2d6809e806b 0x12f201ac03511c5 0x6405280350026 0x23c0ce40139152)) (q (w 0x660d781e30482 0xd63d6820f00e9 0x6662785ad0031 0x2c2d68555006a) (w 0xcc00987ad00ea 0x5ec10388fa806b 0x26c14e83870942 0x16b401a8897041e)))) (q (q (q (w 0x1eb403a8707083a 0x217c01f88e31152 0xd6019800b0026 0x1d400585ad041d) (w 0x9c2047c0130f5a 0x1c7c29a86fd0152 0x674044897101de 0x78c12083d50406)) (q (w 0xd4064808f0136 0x22a400e87ad00ea 0x238c2d687070286 0x2c009885f007e) (w 0x242b140358066 0x1aac3a385d9031e 0x1c8c29b864d027e 0x3bc47d88c30e52))) (q (q (w 0x29a422984d912e2 0x50c0db851f062a 0x76c0d587da8013 0x16b401a80090fda) (w 0x217c043814311c6 0x4c0058707022e 0x2d3c04540099152 0x55c00440358496)) (q (w 0xe1c16d8188807f 0x5ac0b8810718ce 0x8f41e9840713ae 0x1ad437e871905f6) (w 0x1db43bb864d0232 0x230c0ec85db13da 0x1df447d80630f46 0xa2c0fa81b70a3e))))) (q (q (q (q (w 0x19ac011406383aa 0xb045aa83ef0232 0x1d1436389f3082a 0x1d641b588c90e9e) (w 0x23ec1f284ef05ae 0x18c0a2818711ca 0x1c1c0db851f004a 0xa2c0ac8035010e)) (q (w 0xfc056889711c6 0x4c00580330246 0x8e3d680091152 0x1fb43f580470125) (w 0xcc3d680870046 0x8e45487070016 0x2544d585ad0171 0x2401188e3006b))) (q (q (w 0x1b943ac87da807f 0x147c54f87750e92 0x8543f6406383ea 0x7cc056889700c6) (w 0xa404a85ad1796 0x1c1c0058023007e 0x8e00488a90026 0xa602389c910f9)) (q (w 0x1eb401489c9111d 0x1c1c0918207006a 0x2401188e30016 0x692004c8a90622) (w 0x39c1d940238246 0x2aa014c2f30822 0x2cc09d40098012 0x13b428f81110286)))) (q (q (q (w 0xb44104887c806b 0x17404d88830b36 0x111c06d821702aa 0x13b428f826700fe) (w 0x1eb41f3822310be 0xf43d2403f800a 0x26ac01181770b3a 0x39c53b403d8246)) (q (w 0xbcc20883b31636 0x26ac10b803d008f 0x6dc42f803f0246 0x147c01988a90446) (w 0x2c00480130e0e 0x7600e8034807b 0xf401ac3091151 0x27400b403d8012))) (q (q (w 0x2e44001815a802f 0xe1c065825f10ea 0x4040bb8add1212 0x12b43d2802d05fa) (w 0x28c0df827905ba 0x2d2c391812303ca 0xe0e082350dea 0x5dc52384af0041)) (q (w 0xf9c0e0800305fa 0x1e944cb86f5088e 0xc26d8ace8007 0x1dcc37e8997042e) (w 0x1fc22381990eda 0xe133852707ce 0x8c00082f901e5 0x8e21780088043))))))) (q (q (q (q (q (q (w 0x1eb44d580210f49 0x22a425e81230006 0x4c004803d0f76 0x11c01987070016) (w 0xc3d689ab0046 0x1eec45484bd0246 0x2c0098009007a 0xe00280330e0e)) (q (w 0x35c0a4802b0095 0x8d404081df0202 0x22a40018308800b 0x27c47140038012) (w 0xc42004c85f0006 0xc454800900f6 0xe001807b097a 0x2603982430341))) (q (q (w 0xe1a080031151 0x3bc43e82451131 0x2e54172811d04aa 0x219c47181c30b5a) (w 0x17c42f80790286 0x225a010c09910be 0x4fc12a888f0032 0x6647185550286)) (q (w 0x64103829d10f9 0x1e408e820b11c6 0x34442f814304ca 0xcc00180210156) (w 0x6600987070016 0x23ec391877300d9 0xc545e5897108a6 0x643d688e30b5a)))) (q (q (q (w 0x1c1c01080ab0a3e 0x217c00180130016 0x6625e80870f16 0x861928283063d) (w 0x8e1ce802511c5 0x3c4012c4ef1615 0x3c2ec815a8057 0x254c25989cf026e)) (q (w 0x3e28f84a109b2 0x3d2011c0230065 0x20c4c3803d8986 0x8c025c7ad008f) (w 0x1bc00c80030026 0x21c00387ea8047 0x2f52003c0330046 0x7fc47c894d06d6))) (q (q (w 0xa5400740238aaa 0x3e0db85a903ee 0x3c43e80fb0135 0x1c64160804f0a7a) (w 0x1cac36387230dca 0x1dd43bb837106d2 0x2a043b687790ee6 0x1e8c461806d040a)) (q (w 0x44c26c8b0b11f6 0x11240db851f04ca 0x7e4149819e801f 0x1b1c38c82c100d2) (w 0x1de43bb83710dfa 0x319c03685df0eda 0x9447d89d710fa 0xbec14e83d3080e))))) (q (q (q (q (w 0x9940898449001e 0x3e02581b70a3e 0x2fb407a802f1249 0xa243a4801f01ae) (w 0x13bc3ac86c30e86 0x9943f688fb07e6 0x6dc28f802b0f5a 0x1f6c0288748803f)) (q (w 0x1b43ba86e50eb2 0x3c01587ad003e 0x2ac28f81b70046 0xcc383806f000e) (w 0xc00982650016 0x166c53840078032 0xd8c010400f89b6 0x105438c82d1091a))) (q (q (w 0x166c2e2875d0eca 0x9b200fc3e709b6 0x8d40e080730206 0x1b84525832b003e) (w 0x82011c02d047e 0x123403b836305a2 0x25b438c80151696 0x1d6c3ae87650e56)) (q (w 0x128426d859b0b8a 0x1f2010c3e70892 0x8411a81c105fa 0x143429485170c0a) (w 0x8fc37084490046 0x27ec0944023805a 0x1041d980f90656 0x20c17984111356)))) (q (q (q (w 0x8fc01680230f5a 0x8e3dd81130682 0x960d681b50109 0x62c327816f079d) (w 0x16403284af0d06 0x1a45688025016e 0xb7417682a10326 0x1aac37a871905b6)) (q (w 0xd8c038801b0dfa 0x1db43bc87730eee 0x5dc03685df070e 0x85c071879710f2) (w 0x70417e810115ba 0x11241f3801f046a 0x1eec17f82650226 0x6e01680a30046))) (q (q (w 0x7ec09780d305ed 0x9ec0b2804306fa 0xb8c19d832b0252 0xbcc4ba841101f2) (w 0x38a00fc02d0106 0x145c01082350202 0x1eb400d85290a4e 0x1eec089802d003e)) (q (w 0xc00c80070046 0x1c1c00580330026 0x25740ef80168037 0x52c22680b70102) (w 0x170413284db0b36 0x52a002c5c1000a 0x8c00d80050a4e 0xc00980330f76)))))) (q (q (q (q (q (w 0x2c00387070032 0x194407b8258800b 0x2d2c02c84550912 0x25b438c801501be) (w 0x1d9409b81450e56 0xaec007875b0eba 0x44c22483e715f2 0x1284276851f04ca)) (q (w 0x6f43d6400f8b36 0x3e3838217001e 0x1b9424482270509 0xa243b287630e32) (w 0x5627682bb0b8a 0x2e6c168809b03ad 0x542bb85790b3a 0x44c22483e7042e))) (q (q (w 0x8d4276851f04ca 0x5e15987ac802b 0x1c1c370800f002a 0x1c00180130016) (w 0x3e0198019000a 0xfa00ac9ab0ef5 0x1c1c0078017073a 0x1c00980330016)) (q (w 0x1c117878b000a 0x600087a4800b 0xd6c0138009055d 0x40c195822b0696) (w 0x704039826d0662 0x1b8411f8001046a 0x38c27980448013 0x242e083e700aa)))) (q (q (q (w 0xc00c8007000a 0x1c1c00580330026 0x1dec1fe8adc801f 0xfc42268bbd016e) (w 0x26ac02a80e309e6 0x170400787ad0106 0x6400380050012 0xcc009800304ca)) (q (w 0x113a007c7070016 0x4040ce81490486 0x38a00bc23503be 0x400b800f0a4e) (w 0x6400980330012 0x1400580070e0e 0xaea004c7bb0682 0x6741ef859d0512))) (q (q (w 0xb4a007c09b03be 0x29644d58add086e 0x265c38c80830076 0x2c2c3a3874d0f5a) (w 0x3c43e83f10eb2 0x9940898001042e 0x1e2c0db84ed0a3e 0x1c0028009045e)) (q (w 0xcc00587070032 0x645480030026 0x3445440038346 0x72c00040058002) (w 0x1341e98014800f 0x128400085270496 0xa2004c70709b6 0x26a005c0951356))))) (q (q (q (q (w 0x22ac0d988991622 0x1db44cf80ad0016 0x283c3b989970336 0x42cc87070496) (w 0x3e11688a88017 0x9f4146800b0069 0xc05580050f5a 0x17c40234013800e)) (q (w 0x2f1c06188b2802b 0xfd403388ab009a 0x16642ea80b1045e 0x30143bb8719089a) (w 0x5e383826f0002 0x1eb400b80150f15 0x1400980070006 0x26ac0f440138156))) (q (q (w 0xb4453e40158106 0xb41378417141e 0x4c000803106fe 0x1438382330a4e) (w 0x22ac08a829a8033 0x42cc839d05ea 0x7ca00dc70709b6 0x6c3d680830012)) (q (w 0x8cc29380050032 0x7c438384db0942 0x242004c1810002 0x4ac030809717fe) (w 0x128426d8009136e 0x7c438385f1000a 0x2611980010302 0xb441ec83870119)))) (q (q (q (w 0xac420b84511166 0xb413787ad05ea 0xc40ae837f01da 0x175438385270026) (w 0x60400081f10466 0x290a004c0050012 0xa6c3ae897b00a6 0x22ac27983eb046e)) (q (w 0x149c002839d05ea 0x42cc85d50e0e 0x3d413f40198466 0x25cc4d581f303c2) (w 0x643d6801b8106 0x17c400980050012 0x8cc000818103e2 0x25d410d88768013))) (q (q (w 0x207400280070f5a 0x60400081f1136e 0x1eec0e4878b0012 0x5140dc82508013) (w 0x193402d8b750966 0x147c29d84a109b2 0x1c1c34687730e46 0x4e00085d50012)) (q (w 0x2a00cc32d0001 0x7442f8083007a 0x175457d87ad0be2 0x642cc8555006e) (w 0x2428f80030002 0x1eb404181f30e0e 0x155401b85d515f6 0x217c28f80010b32))))))))) (q (q (q (q (w 0x1c1c00485f1003a 0x21da005c0030032 0x29441258b41085e 0x8bc00b83f5012a) (w 0x2bec3d6800b0f16 0x16642aa80370baa 0x7442f851f0002 0x6438380090be2)) (q (w 0x26dc40e400b8006 0x71c00040178032 0x2b4c02a88aa803b 0x110c137801302a2) (w 0x544ba80bd04fe 0xe741aa80831356 0xc00c85c1003a 0xd400280170016))) (q (q (w 0x15c05740138032 0x64383885f04d6 0x17c400d80030002 0x2e00e800b0006) (w 0x9ac137818d10b5 0x7ac52888930496 0x2c3c583f7045e 0x1c1c00b8013003a)) (q (w 0x175400480190b32 0x6400780010006 0xd044ba80048013 0x3e067885a8017) (w 0x3ac007801502cd 0x40f880090f76 0x2c1a083550386 0x3e00680008017)))) (q (q (q (w 0x2c00780150211 0xd041aa80090f76 0x1ac454400b9042 0xd5406e8004801f) (w 0x9a402440058682 0x54c12b88588027 0x3c00040138026 0x24086885e801f)) (q (w 0x36006885a802b 0x16340a68a7902bd 0x26ac07c84430142 0x20c179897503de) (w 0x4c346876d001a 0xc2ea800f002a 0x1406a8341005a 0x2c00480010e0e))) (q (q (w 0x1611880039042 0x1704002821f1749 0x71c000832d0006 0x2401c40038002) (w 0x160e4878b15ea 0x1eb41a0897510bd 0x2002c005000e 0x22a2003c0030f62)) (q (w 0x419680050446 0x5fc04d89b6800b 0x30143bb8719000e 0x9a4089844d0f16) (w 0x40028011045e 0x419688a90006 0x2cb0982 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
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
  intro h28 h58 h64 h66 h73 h81 h82 h96 h113 h116 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2320383 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3968,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1389 u92 92),Z2256,Z3199⟩,⟨⟨Z479,Z4041,Z479,Z479⟩,Z1546,Z2435,Z3417⟩,⟨⟨(R u71 Z748 71),Z4116,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1819,(R u37 Z2714 37),Z3719⟩,⟨Z1089,Z2059,(R u57 Z2925 57),Z3883⟩⟩,⟨⟨⟨Z160,Z3986,Z160,Z160⟩,(R u28 Z1406 28),(R u37 Z2278 37),Z3239⟩,⟨⟨(R Z545 u73 73),Z4060,(R Z545 u73 73),(R Z545 u73 73)⟩,Z1572,(R u57 Z2490 57),Z3500⟩,⟨⟨Z791,Z4143,Z791,Z791⟩,(R Z1868 u116 116),Z2767,Z3776⟩,⟨(R u71 Z1167 71),(R Z2138 u58 58),(R u57 Z3010 57),Z3914⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4004,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1471,Z2336,Z3298⟩,⟨⟨Z602,(R Z4078 u96 96),Z602,Z602⟩,(R Z1630 u64 64),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3616⟩,⟨⟨Z880,Z4159,Z880,Z880⟩,(R u37 Z1910 37),Z2817,Z3825⟩,⟨Z1202,Z2194,Z3052,Z3935⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4022,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1512,Z2379,Z3337⟩,⟨⟨Z678,Z4097,Z678,Z678⟩,Z1735,Z2652,Z3666⟩,⟨(R (R (R Z1018 u82 82) u92 92) u116 116),(R u101 (R u71 Z2000 71) 101),(R Z2884 u64 64),Z3861⟩,⟨(R u121 Z1268 121),Z2230,(R u57 Z3118 57),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3974,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1393,Z2260,(R Z3207 u122 122)⟩,⟨⟨Z493,Z4045,Z493,Z493⟩,Z1553,(R Z2458 u64 64),Z3434⟩,⟨⟨Z768,Z4130,Z768,Z768⟩,Z1831,(R u101 Z2729 101),Z3743⟩,⟨Z1097,(R u57 Z2070 57),(R u121 Z2935 121),Z3895⟩⟩,⟨⟨⟨Z185,Z3991,Z185,Z185⟩,(R u28 Z1410 28),(R u37 Z2290 37),Z3257⟩,⟨⟨(R u28 Z558 28),(R Z4066 u96 96),(R u28 Z558 28),(R u28 Z558 28)⟩,Z1595,(R u57 Z2503 57),Z3519⟩,⟨⟨(R Z808 u96 96),Z4147,(R Z808 u96 96),(R Z808 u96 96)⟩,(R u37 (R Z1888 u5 5) 37),Z2772,Z3783⟩,⟨(R u71 Z1175 71),(R Z2143 u58 58),(R u57 Z3014 57),Z3920⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4010,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1499,Z2342,(R Z3313 u96 96)⟩,⟨⟨(R Z621 u5 5),Z4084,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u37 (R u1 Z1678 1) 37),Z2616,Z3620⟩,⟨⟨Z917,Z4163,Z917,Z917⟩,(R u101 Z1933 101),Z2830,Z3829⟩,⟨Z1220,Z2218,(R (R Z3099 u116 116) u122 122),Z3939⟩⟩,⟨⟨⟨(R u1 Z395 1),Z4028,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1516,Z2385,Z3357⟩,⟨⟨(R u7 Z707 7),Z4101,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1761 u66 66),Z2656,Z3690⟩,⟨Z1023,Z2025,Z2899,Z3866⟩,⟨(R Z1313 u58 58),Z2236,(R u121 Z3138 121),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3978,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u28 Z1398 28),Z2264,Z3226⟩,⟨⟨Z512,Z4049,Z512,Z512⟩,Z1557,Z2463,Z3446⟩,⟨⟨Z773,Z4135,Z773,Z773⟩,Z1843,Z2755,Z3758⟩,⟨Z1117,(R u57 Z2083 57),(R u121 Z2941 121),Z3900⟩⟩,⟨⟨⟨Z261,Z3995,Z261,Z261⟩,(R u28 Z1414 28),(R u101 Z2304 101),Z3261⟩,⟨⟨Z579,(R Z4070 u96 96),Z579,Z579⟩,(R Z1603 u96 96),Z2560,Z3568⟩,⟨⟨(R u1 Z825 1),Z4151,(R u1 Z825 1),(R u1 Z825 1)⟩,(R u101 Z1898 101),Z2792,Z3789⟩,⟨Z1193,(R Z2164 u122 122),(R u121 Z3028 121),Z3924⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4014,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1503,Z2348,Z3321⟩,⟨⟨Z652,Z4088,Z652,Z652⟩,Z1712,(R (R Z2641 u113 113) u116 116),Z3652⟩,⟨⟨Z950,Z4167,Z950,Z950⟩,(R u101 Z1939 101),Z2856,Z3833⟩,⟨Z1235,Z2222,(R (R (R Z3104 u92 92) u116 116) u122 122),Z3943⟩⟩,⟨⟨⟨Z447,Z4032,Z447,Z447⟩,Z1531,Z2392,Z3382⟩,⟨⟨(R u7 Z720 7),Z4107,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1787,Z2660,Z3707⟩,⟨Z1032,Z2031,(R Z2910 u116 116),Z3875⟩,⟨(R (R Z1339 u82 82) u122 122),Z2240,Z3158,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3982,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u28 Z1402 28),Z2268,(R Z3233 u64 64)⟩,⟨⟨Z526,Z4053,Z526,Z526⟩,Z1562,Z2482,Z3458⟩,⟨⟨Z778,Z4139,Z778,Z778⟩,Z1862,Z2762,Z3762⟩,⟨(R u7 Z1148 7),(R u121 Z2102 121),(R u57 Z3000 57),Z3906⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3999,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1463,Z2330,Z3292⟩,⟨⟨(R Z596 u92 92),(R Z4074 u96 96),(R Z596 u92 92),(R Z596 u92 92)⟩,(R u28 Z1612 28),(R Z2566 u58 58),Z3596⟩,⟨⟨Z873,Z4155,Z873,Z873⟩,(R u37 Z1906 37),Z2808,Z3820⟩,⟨Z1198,(R Z2169 u122 122),(R u121 Z3038 121),Z3930⟩⟩,⟨⟨⟨Z360,Z4018,Z360,Z360⟩,Z1508,Z2361,Z3327⟩,⟨⟨Z668,Z4093,Z668,Z668⟩,Z1728,Z2648,Z3658⟩,⟨Z970,(R u37 (R u7 Z1974 7) 37),Z2866,Z3854⟩,⟨(R u57 Z1251 57),Z2226,(R u57 Z3111 57),Z3947⟩⟩,⟨⟨⟨Z459,Z4036,Z459,Z459⟩,Z1536,Z2414,Z3388⟩,⟨⟨(R u71 Z736 71),Z4111,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1813,Z2664,Z3713⟩,⟨Z1077,Z2054,(R u57 Z2921 57),Z3879⟩,⟨(R u28 Z1347 28),Z2251,(R Z3182 u64 64),Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3971,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1390 u92 92),Z2257,Z3200⟩,⟨⟨Z482,Z4042,Z482,Z482⟩,(R Z1548 u96 96),Z2442,Z3424⟩,⟨⟨(R u71 Z751 71),Z4122,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1820,(R u37 Z2716 37),Z3722⟩,⟨Z1092,Z2061,(R u57 Z2926 57),Z3884⟩⟩,⟨⟨⟨Z162,Z3987,Z162,Z162⟩,(R u28 Z1407 28),(R u37 Z2281 37),Z3241⟩,⟨⟨Z546,Z4062,Z546,Z546⟩,Z1590,(R u57 Z2493 57),Z3501⟩,⟨⟨Z795,Z4144,Z795,Z795⟩,(R Z1869 u116 116),Z2768,Z3778⟩,⟨(R u71 Z1171 71),(R Z2140 u58 58),(R u57 Z3011 57),Z3915⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4005,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1472,Z2339,Z3301⟩,⟨⟨Z605,Z4079,Z605,Z605⟩,(R u37 (R u1 Z1666 1) 37),(R (R (R Z2593 u82 82) u116 116) u122 122),Z3617⟩,⟨⟨Z882,Z4160,Z882,Z882⟩,(R u37 Z1912 37),Z2821,Z3826⟩,⟨Z1205,Z2195,(R u28 Z3072 28),Z3936⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4025,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1513,Z2380,Z3339⟩,⟨⟨Z685,Z4098,Z685,Z685⟩,Z1749,Z2653,Z3670⟩,⟨(R (R (R Z1020 u82 82) u92 92) u116 116),Z2011,(R Z2885 u64 64),Z3862⟩,⟨(R u121 Z1274 121),Z2231,(R u57 Z3124 57),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3975,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u28 Z1395 28),Z2261,(R Z3209 u122 122)⟩,⟨⟨Z500,Z4046,Z500,Z500⟩,Z1554,(R Z2460 u64 64),Z3436⟩,⟨⟨Z770,Z4132,Z770,Z770⟩,Z1836,(R u101 Z2742 101),Z3746⟩,⟨Z1098,(R u57 Z2074 57),(R u121 Z2937 121),Z3896⟩⟩,⟨⟨⟨Z186,Z3992,Z186,Z186⟩,(R u28 Z1411 28),(R u37 Z2291 37),Z3258⟩,⟨⟨(R u28 Z560 28),(R Z4067 u96 96),(R u28 Z560 28),(R u28 Z560 28)⟩,Z1597,Z2541,Z3534⟩,⟨⟨(R u1 Z814 1),Z4148,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u101 Z1890 101),Z2773,Z3784⟩,⟨Z1182,Z2156,(R u57 Z3015 57),Z3921⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4011,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1500,Z2343,(R Z3314 u96 96)⟩,⟨⟨(R Z625 u5 5),Z4085,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u101 (R u65 Z1692 65) 101),Z2618,Z3635⟩,⟨⟨Z924,Z4164,Z924,Z924⟩,(R u101 Z1934 101),Z2832,Z3830⟩,⟨Z1221,Z2219,(R (R (R Z3100 u92 92) u116 116) u122 122),Z3940⟩⟩,⟨⟨⟨(R u1 Z396 1),Z4029,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1518,Z2386,Z3359⟩,⟨⟨(R u7 Z710 7),Z4102,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1763 u66 66),Z2657,Z3691⟩,⟨Z1025,Z2028,Z2900,Z3868⟩,⟨(R (R (R Z1336 u82 82) u92 92) u122 122),Z2237,(R u121 Z3144 121),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3979,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u28 Z1399 28),Z2265,Z3229⟩,⟨⟨Z514,(R Z4050 u96 96),Z514,Z514⟩,Z1558,Z2464,Z3449⟩,⟨⟨Z774,Z4136,Z774,Z774⟩,Z1844,Z2757,Z3759⟩,⟨(R u7 Z1139 7),Z2086,(R u121 Z2944 121),Z3902⟩⟩,⟨⟨⟨Z264,Z3996,Z264,Z264⟩,(R u28 Z1418 28),(R u101 Z2311 101),Z3262⟩,⟨⟨Z581,(R Z4071 u96 96),Z581,Z581⟩,(R u28 Z1607 28),(R Z2562 u58 58),Z3582⟩,⟨⟨Z833,Z4152,Z833,Z833⟩,(R u101 Z1899 101),Z2804,Z3791⟩,⟨Z1195,(R Z2166 u122 122),(R u121 Z3029 121),Z3926⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4015,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1504,Z2349,Z3322⟩,⟨⟨Z653,Z4090,Z653,Z653⟩,Z1723,(R (R Z2642 u113 113) u116 116),Z3653⟩,⟨Z952,(R u37 (R u7 Z1962 7) 37),Z2858,Z3835⟩,⟨(R u57 Z1242 57),Z2223,Z3105,Z3944⟩⟩,⟨⟨⟨Z453,Z4033,Z453,Z453⟩,Z1532,Z2394,Z3384⟩,⟨⟨(R u7 Z722 7),Z4108,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1788,Z2661,Z3708⟩,⟨(R Z1049 u5 5),Z2033,(R Z2911 u116 116),Z3876⟩,⟨(R (R (R Z1340 u82 82) u92 92) u122 122),Z2241,(R (R Z3179 u58 58) u64 64),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3983,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u28 Z1403 28),Z2269,(R Z3234 u64 64)⟩,⟨⟨Z529,Z4055,Z529,Z529⟩,Z1563,Z2483,Z3469⟩,⟨⟨Z779,Z4140,Z779,Z779⟩,(R Z1865 u116 116),Z2764,Z3763⟩,⟨(R u7 Z1149 7),(R Z2112 u73 73),(R u57 Z3001 57),Z3908⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4000,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1468,Z2332,Z3293⟩,⟨⟨(R Z597 u92 92),(R Z4075 u96 96),(R Z597 u92 92),(R Z597 u92 92)⟩,(R u28 Z1617 28),(R Z2567 u58 58),Z3613⟩,⟨⟨Z875,Z4156,Z875,Z875⟩,(R u37 Z1907 37),Z2811,Z3821⟩,⟨Z1199,Z2170,(R u121 Z3039 121),Z3932⟩⟩,⟨⟨⟨(R u71 Z365 71),(R Z4019 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1509,Z2367,Z3328⟩,⟨⟨Z673,Z4094,Z673,Z673⟩,Z1729,Z2649,Z3661⟩,⟨Z977,(R u101 (R u71 Z1988 71) 101),Z2869,Z3858⟩,⟨(R u57 Z1253 57),Z2227,(R u57 Z3112 57),Z3948⟩⟩,⟨⟨⟨Z461,Z4037,Z461,Z461⟩,Z1543,Z2418,Z3390⟩,⟨⟨(R u71 Z739 71),Z4112,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1814,Z2666,Z3715⟩,⟨Z1081,Z2055,(R u57 Z2922 57),Z3880⟩,⟨(R u28 Z1349 28),Z2252,(R Z3183 u58 58),(R Z3965 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3972,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,(R Z1391 u92 92),Z2258,(R Z3205 u122 122)⟩,⟨⟨Z485,Z4043,Z485,Z485⟩,(R Z1550 u96 96),Z2450,Z3427⟩,⟨⟨Z754,Z4126,Z754,Z754⟩,Z1822,(R u37 Z2719 37),Z3733⟩,⟨Z1094,Z2064,(R u57 Z2928 57),Z3885⟩⟩,⟨⟨⟨Z164,Z3988,Z164,Z164⟩,(R u28 Z1408 28),(R u37 Z2284 37),Z3246⟩,⟨⟨(R u28 Z549 28),Z4063,(R u28 Z549 28),(R u28 Z549 28)⟩,Z1591,(R u57 Z2497 57),Z3505⟩,⟨⟨Z797,Z4145,Z797,Z797⟩,(R Z1870 u116 116),Z2770,Z3780⟩,⟨(R u71 Z1172 71),(R Z2141 u58 58),(R u57 Z3012 57),Z3916⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4008,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1495,Z2340,Z3302⟩,⟨⟨Z609,Z4080,Z609,Z609⟩,(R u37 (R u1 Z1672 1) 37),Z2594,Z3618⟩,⟨⟨Z883,Z4161,Z883,Z883⟩,Z1931,Z2824,Z3827⟩,⟨Z1209,Z2198,(R (R Z3073 u58 58) u64 64),Z3937⟩⟩,⟨⟨⟨(R u1 Z389 1),Z4026,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1514,Z2382,Z3351⟩,⟨⟨Z688,Z4099,Z688,Z688⟩,Z1752,Z2654,Z3675⟩,⟨(R (R Z1021 u92 92) u116 116),Z2022,Z2887,Z3863⟩,⟨Z1288,Z2234,(R u121 Z3132 121),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3976,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u28 Z1396 28),Z2262,Z3211⟩,⟨⟨Z503,Z4047,Z503,Z503⟩,Z1555,(R Z2461 u64 64),Z3439⟩,⟨⟨Z771,Z4133,Z771,Z771⟩,Z1839,Z2753,Z3756⟩,⟨Z1100,(R u57 Z2076 57),(R u121 Z2938 121),Z3898⟩⟩,⟨⟨⟨Z187,Z3993,Z187,Z187⟩,(R u28 Z1412 28),(R u37 Z2294 37),Z3259⟩,⟨⟨Z568,(R Z4068 u96 96),Z568,Z568⟩,Z1598,Z2544,Z3550⟩,⟨⟨(R u1 Z817 1),Z4149,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u101 Z1891 101),Z2788,Z3786⟩,⟨Z1184,Z2158,(R u121 Z3026 121),Z3922⟩⟩,⟨⟨⟨Z334,Z4012,Z334,Z334⟩,Z1501,Z2345,Z3318⟩,⟨⟨Z628,Z4086,Z628,Z628⟩,(R u101 (R u65 Z1698 65) 101),Z2619,Z3645⟩,⟨⟨Z938,Z4165,Z938,Z938⟩,(R u101 Z1936 101),Z2837,Z3831⟩,⟨Z1227,Z2220,(R (R Z3101 u92 92) u122 122),Z3941⟩⟩,⟨⟨⟨Z440,Z4030,Z440,Z440⟩,Z1519,Z2388,Z3372⟩,⟨⟨(R u7 Z713 7),Z4105,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1765,Z2658,Z3696⟩,⟨Z1028,Z2029,(R Z2907 u116 116),Z3873⟩,⟨(R (R Z1337 u92 92) u122 122),Z2238,(R u121 Z3149 121),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3980,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u28 Z1400 28),Z2266,Z3231⟩,⟨⟨Z519,Z4051,Z519,Z519⟩,Z1559,Z2470,Z3452⟩,⟨⟨Z776,Z4137,Z776,Z776⟩,Z1853,Z2758,Z3760⟩,⟨(R u7 Z1145 7),(R u121 Z2093 121),(R (R u121 (R Z2945 u113 113) 121) u122 122),Z3904⟩⟩,⟨⟨⟨Z267,Z3997,Z267,Z267⟩,Z1447,(R u101 Z2317 101),Z3263⟩,⟨⟨(R Z593 u92 92),(R Z4072 u96 96),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1609,(R Z2563 u58 58),Z3589⟩,⟨⟨Z868,Z4153,Z868,Z868⟩,(R u101 Z1901 101),Z2806,Z3805⟩,⟨Z1196,(R Z2167 u122 122),(R u121 Z3036 121),Z3928⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4016,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1505,Z2353,Z3323⟩,⟨⟨Z664,Z4091,Z664,Z664⟩,Z1724,(R (R Z2644 u113 113) u116 116),Z3654⟩,⟨(R Z966 u81 81),(R u37 (R u7 Z1971 7) 37),Z2859,Z3837⟩,⟨(R u57 Z1248 57),Z2224,(R u57 Z3106 57),(R Z3945 u96 96)⟩⟩,⟨⟨⟨Z455,Z4034,Z455,Z455⟩,Z1533,Z2401,Z3385⟩,⟨⟨(R u7 Z723 7),Z4109,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1791,Z2662,Z3710⟩,⟨(R (R Z1072 u69 69) u81 81),Z2034,(R u57 Z2919 57),Z3877⟩,⟨Z1341,Z2242,(R (R Z3180 u58 58) u64 64),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3984 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u28 Z1404 28),Z2270,(R Z3235 u64 64)⟩,⟨⟨Z538,Z4056,Z538,Z538⟩,Z1568,Z2486,Z3470⟩,⟨⟨Z780,Z4141,Z780,Z780⟩,Z1866,Z2765,Z3764⟩,⟨(R u71 Z1161 71),Z2117,(R u57 Z3002 57),(R Z3909 u96 96)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4001,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1469,Z2333,Z3295⟩,⟨⟨(R Z598 u92 92),(R Z4076 u96 96),(R Z598 u92 92),(R Z598 u92 92)⟩,(R u28 Z1618 28),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3614⟩,⟨⟨Z877,Z4157,Z877,Z877⟩,(R u37 Z1908 37),Z2813,Z3823⟩,⟨Z1200,Z2191,(R u121 Z3040 121),Z3933⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4020,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1510,Z2368,Z3331⟩,⟨⟨Z675,Z4095,Z675,Z675⟩,Z1732,Z2650,Z3663⟩,⟨Z1002,(R u101 (R u71 Z1997 71) 101),(R Z2880 u64 64),Z3859⟩,⟨(R u57 Z1254 57),Z2228,(R u57 Z3116 57),Z3949⟩⟩,⟨⟨⟨Z464,Z4038,Z464,Z464⟩,Z1544,Z2430,Z3397⟩,⟨⟨(R u71 Z742 71),Z4113,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1817,Z2667,Z3716⟩,⟨Z1083,Z2056,(R u57 Z2923 57),Z3881⟩,⟨Z1385,Z2253,(R (R Z3184 u58 58) u64 64),Z3966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z39 1),Z3973,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1392 u92 92),Z2259,(R Z3206 u122 122)⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4044,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R Z1552 u96 96),(R Z2456 u64 64),Z3433⟩,⟨⟨Z758,Z4128,Z758,Z758⟩,Z1830,Z2722,Z3739⟩,⟨Z1095,(R u57 Z2067 57),(R (R u57 Z2929 57) u58 58),Z3886⟩⟩,⟨⟨⟨Z184,Z3990,Z184,Z184⟩,(R u28 Z1409 28),(R u37 Z2287 37),Z3247⟩,⟨⟨(R u28 Z552 28),(R Z4065 u96 96),(R u28 Z552 28),(R u28 Z552 28)⟩,Z1592,(R u57 Z2499 57),Z3506⟩,⟨⟨Z802,Z4146,Z802,Z802⟩,(R u37 Z1885 37),Z2771,Z3782⟩,⟨(R u71 Z1174 71),(R Z2142 u58 58),(R u57 Z3013 57),Z3919⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4009,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1496,Z2341,Z3307⟩,⟨⟨Z618,Z4083,Z618,Z618⟩,(R u37 (R u1 Z1677 1) 37),Z2615,Z3619⟩,⟨⟨Z884,Z4162,Z884,Z884⟩,(R u101 Z1932 101),Z2829,Z3828⟩,⟨Z1215,Z2217,Z3084,Z3938⟩⟩,⟨⟨⟨(R u1 Z392 1),Z4027,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1515,Z2383,Z3352⟩,⟨⟨Z694,Z4100,Z694,Z694⟩,(R Z1760 u66 66),Z2655,Z3689⟩,⟨(R (R (R Z1022 u82 82) u92 92) u116 116),Z2023,Z2888,Z3864⟩,⟨(R u28 Z1302 28),Z2235,(R u121 Z3136 121),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3977,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u28 Z1397 28),Z2263,Z3225⟩,⟨⟨Z509,Z4048,Z509,Z509⟩,Z1556,Z2462,Z3443⟩,⟨⟨Z772,Z4134,Z772,Z772⟩,Z1842,Z2754,Z3757⟩,⟨Z1102,(R u57 Z2080 57),(R u121 Z2940 121),Z3899⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3994,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u28 Z1413 28),Z2299,Z3260⟩,⟨⟨Z576,(R Z4069 u96 96),Z576,Z576⟩,(R Z1600 u96 96),Z2557,Z3566⟩,⟨⟨(R u1 Z823 1),Z4150,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u101 Z1892 101),Z2790,Z3787⟩,⟨Z1191,Z2161,(R u121 Z3027 121),Z3923⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4013,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1502,Z2347,Z3319⟩,⟨⟨Z635,Z4087,Z635,Z635⟩,(R u101 (R u65 Z1703 65) 101),Z2639,Z3651⟩,⟨⟨Z948,Z4166,Z948,Z948⟩,(R u101 Z1937 101),Z2855,Z3832⟩,⟨(R Z1232 u96 96),Z2221,(R (R (R Z3102 u92 92) u116 116) u122 122),Z3942⟩⟩,⟨⟨⟨Z444,Z4031,Z444,Z444⟩,Z1520,Z2389,Z3375⟩,⟨⟨(R u7 Z714 7),Z4106,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1773,Z2659,Z3699⟩,⟨Z1030,Z2030,(R Z2908 u116 116),Z3874⟩,⟨(R (R (R Z1338 u82 82) u92 92) u122 122),Z2239,Z3155,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3981,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u28 Z1401 28),Z2267,(R Z3232 u64 64)⟩,⟨⟨Z525,Z4052,Z525,Z525⟩,Z1560,Z2481,Z3454⟩,⟨⟨Z777,Z4138,Z777,Z777⟩,Z1859,Z2760,Z3761⟩,⟨(R u7 Z1146 7),(R u121 Z2096 121),Z2999,Z3905⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3998,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1461,Z2329,Z3291⟩,⟨⟨(R Z595 u92 92),(R Z4073 u96 96),(R Z595 u92 92),(R Z595 u92 92)⟩,(R u28 Z1611 28),(R Z2565 u58 58),Z3593⟩,⟨⟨Z871,Z4154,Z871,Z871⟩,(R u101 (R Z1904 u69 69) 101),Z2807,Z3806⟩,⟨Z1197,(R Z2168 u122 122),(R u121 Z3037 121),Z3929⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4017,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1507,Z2354,Z3324⟩,⟨⟨Z665,Z4092,Z665,Z665⟩,Z1726,(R Z2646 u113 113),Z3656⟩,⟨(R Z969 u81 81),(R u37 (R u7 Z1973 7) 37),Z2862,Z3840⟩,⟨(R u57 Z1250 57),Z2225,(R u57 Z3110 57),Z3946⟩⟩,⟨⟨⟨Z458,(R Z4035 u96 96),Z458,Z458⟩,Z1534,Z2408,Z3386⟩,⟨⟨(R u7 Z725 7),Z4110,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1799,Z2663,Z3712⟩,⟨Z1076,Z2051,(R u57 Z2920 57),Z3878⟩,⟨(R u28 Z1342 28),Z2243,(R (R Z3181 u58 58) u64 64),Z3963⟩⟩⟩,⟨⟨⟨⟨Z141,Z3985,Z141,Z141⟩,(R u28 Z1405 28),Z2271,(R Z3236 u64 64)⟩,⟨⟨(R Z541 u73 73),Z4057,(R Z541 u73 73),(R Z541 u73 73)⟩,Z1571,Z2487,Z3477⟩,⟨⟨Z785,Z4142,Z785,Z785⟩,(R Z1867 u116 116),Z2766,Z3775⟩,⟨(R u71 Z1163 71),Z2126,(R u57 Z3003 57),(R Z3910 u96 96)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4002 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1470,Z2335,Z3296⟩,⟨⟨Z600,(R Z4077 u96 96),Z600,Z600⟩,(R u28 Z1623 28),(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3615⟩,⟨⟨Z879,Z4158,Z879,Z879⟩,(R u37 Z1909 37),Z2815,Z3824⟩,⟨Z1201,Z2193,(R u121 Z3041 121),Z3934⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4021,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1511,Z2374,Z3333⟩,⟨⟨Z676,Z4096,Z676,Z676⟩,Z1734,Z2651,Z3665⟩,⟨(R (R Z1017 u82 82) u92 92),(R u101 (R u71 Z1999 71) 101),(R Z2881 u64 64),Z3860⟩,⟨(R u121 Z1265 121),Z2229,(R u57 Z3117 57),Z3951⟩⟩,⟨⟨⟨Z478,Z4039,Z478,Z478⟩,Z1545,Z2432,Z3415⟩,⟨⟨(R u71 Z746 71),Z4114,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1818,(R u37 Z2712 37),Z3718⟩,⟨Z1088,Z2057,(R u57 Z2924 57),Z3882⟩,⟨(R Z1388 u92 92),Z2255,Z3188,Z3967⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
