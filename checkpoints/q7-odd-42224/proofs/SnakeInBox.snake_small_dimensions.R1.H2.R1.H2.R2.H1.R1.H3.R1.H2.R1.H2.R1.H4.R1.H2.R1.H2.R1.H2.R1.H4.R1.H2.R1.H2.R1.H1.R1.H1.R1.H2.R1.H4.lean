import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2460263 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1597612) (lf 286725) (lf 286725)) (lf 7449600047) (lf 999917878962077846) (lf 2072763)) (node (node (lf 5436088337) (lf 15436636262) (lf 5436088337) (lf 5436088337)) (lf 11584834534455804051482) (lf 123709890928797) (lf 3178785)) (node (node (lf 87421711769747) (lf 16644964464) (lf 87421711769747) (lf 87421711769747)) (lf 55530505183301) (lf 108203214782563847118798886) (lf 3277151)) (node (lf 87650737709102135901454371) (lf 14027432077) (lf 139104127639725) (lf 15436144742))) (node (node (node (lf 2483101701) (lf 109963377180726) (lf 2483101701) (lf 2483101701)) (lf 11216124826914795094032) (lf 136903762043093) (lf 140203773386943)) (node (node (lf 84672462880915) (lf 16644636744) (lf 84672462880915) (lf 84672462880915)) (lf 139101174472877) (lf 52232909938719) (lf 3506487)) (node (lf 121506840682645) (lf 8412670170696942895236) (lf 62129454227529) (lf 3539303)) (node (lf 15369281669) (lf 1712209) (lf 61030076833839) (lf 13087473688))) (node (node (node (lf 1368199) (lf 12482895930) (lf 1368199) (lf 1368199)) (lf 3691405347) (lf 9150593986187708924056) (lf 3285391)) (node (node (lf 14295408773) (lf 17046683727) (lf 14295408773) (lf 14295408773)) (lf 69823216705591) (lf 123710025212113) (lf 3162439)) (node (lf 10671579287) (lf 114912455614661) (lf 136904835899561) (lf 3449251)) (node (lf 26940786663433) (lf 5839167571) (lf 7584194641) (lf 102265050841116))) (node (node (node (lf 918820095555379332) (lf 116561118134336) (lf 918820095555379332) (lf 918820095555379332)) (lf 1499305) (lf 68725987057749) (lf 3358995)) (node (node (lf 1253401) (lf 139652339056726) (lf 1253401) (lf 1253401)) (lf 9371806279240076607646) (lf 6913024035) (lf 3211601)) (node (lf 106113677910173) (lf 8560262142083443753096) (lf 1941739) (lf 12214255623)) (node (lf 129205167038635) (lf 120960776315028) (lf 679987) (lf 13087604776)))) (node (node (node (node (lf 1106053) (lf 14362706006) (lf 1106053) (lf 1106053)) (lf 11745452199) (lf 1777753) (lf 1925307)) (node (node (lf 11879456905) (lf 16912449603) (lf 11879456905) (lf 11879456905)) (lf 35738222026781) (lf 139103053717709) (lf 3424553)) (node (node (lf 120409073885339) (lf 17047683198) (lf 120409073885339) (lf 120409073885339)) (lf 55531042086981) (lf 130857454854342) (lf 3514795)) (node (lf 93469629776035) (lf 15906611405) (lf 139104396091597) (lf 2031751))) (node (node (node (lf 10000375941) (lf 117659958689846) (lf 10000375941) (lf 10000375941)) (lf 132503030849709) (lf 136903762043081) (lf 8523849793)) (node (node (lf 15944596496389) (lf 14228774996) (lf 15944596496389) (lf 15944596496389)) (lf 139100905906333) (lf 123710025195735) (lf 3440955)) (node (lf 8117414157133615939724) (lf 98530627489893313900199942) (lf 132506789404901) (lf 3285391)) (node (lf 56628003282983) (lf 101553901283135817486237712) (lf 132507192090799) (lf 116558433779736))) (node (node (node (lf 40134925950981) (lf 123157785346106) (lf 40134925950981) (lf 40134925950981)) (lf 1548437) (lf 14967087323) (lf 3482023)) (node (node (lf 47830433718291) (lf 125358553464916) (lf 47830433718291) (lf 47830433718291)) (lf 106115691405487) (lf 123709890961617) (lf 3375433)) (node (lf 14966841503) (lf 128107132035271) (lf 132506789159081) (lf 3391869)) (node (lf 10920940888539839889416) (lf 1744981) (lf 1085498367919390896) (lf 13892812828))) (node (node (node (lf 1187975) (lf 126456722931776) (lf 1187975) (lf 1187975)) (lf 1581225) (lf 51132995575837) (lf 3375385)) (node (node (lf 10330320810210796666888) (lf 16644833376) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 4362477601) (lf 107598678076773038304280612) (lf 3424597)) (node (lf 123705863938201) (lf 1925325) (lf 62129722712165) (lf 12885426183)) (node (lf 130304007577765) (lf 1761367) (lf 7852564565) (lf 116559507521576)))) (node (node (node (node (lf 1204359) (lf 16107536496) (lf 1204359) (lf 1204359)) (lf 16040452263) (lf 53332287348761) (lf 8389500989)) (node (node (lf 14027202705) (lf 13422420040) (lf 14027202705) (lf 14027202705)) (lf 12953559227) (lf 8265136760400524181660) (lf 3309867)) (node (lf 18143888187405) (lf 125907840344261) (lf 130857387475110) (lf 3457381)) (node (lf 95119098552483) (lf 663631) (lf 139104127590573) (lf 17046757502))) (node (node (node (lf 13221666949) (lf 131953610063926) (lf 13221666949) (lf 13221666949)) (lf 132503030833321) (lf 123709622493337) (lf 8389533793)) (node (node (lf 10268876947) (lf 15302516836) (lf 10268876947) (lf 10268876947)) (lf 35738356244527) (lf 140202833862815) (lf 3350935)) (node (lf 6375612447) (lf 7896134315035445444742) (lf 136905372803303) (lf 3441009)) (node (lf 127004935774371) (lf 132506252353741) (lf 140203773485287) (lf 126454038577176))) (node (node (node (lf 110512261177481) (lf 16644522042) (lf 110512261177481) (lf 110512261177481)) (lf 34638307581975) (lf 14967070875) (lf 3195149)) (node (node (lf 84023517546408279781031942) (lf 138552693194836) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 140200686117023) (lf 1013431976714764448) (lf 3490121)) (node (lf 35736342749209) (lf 128107132035269) (lf 9150666052579047833768) (lf 3383707)) (node (lf 1400875) (lf 102762089264516544363790356) (lf 958563) (lf 131951865233436))) (node (node (node (lf 1433735) (lf 139650862661696) (lf 1433735) (lf 1433735)) (lf 2039977) (lf 123709890978005) (lf 3490073)) (node (node (lf 10330573015638421438472) (lf 131956697071716) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 869299194305052832) (lf 128108474179749) (lf 3408215)) (node (lf 123708011454609) (lf 1679437) (lf 68726792429645) (lf 13422878792)) (node (lf 8707709976289488486564) (lf 103367511405016791359471638) (lf 7986798679) (lf 126455112319016)))) (node (node (node (node (lf 1597603) (lf 102266795671606) (lf 1597603) (lf 1597603)) (lf 62125695688745) (lf 48933972287513) (lf 14093884494345342271550)) (node (node (lf 82814444134824463330082835) (lf 123158724870216) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 103916399599773) (lf 53332690034775) (lf 3359031)) (node (lf 85837127663781805736280076) (lf 125908377247941) (lf 57731273498665) (lf 3408231)) (node (lf 11611218085) (lf 1712335) (lf 1957999) (lf 100065759117336))) (node (node (node (lf 319495) (lf 105565599039546) (lf 319495) (lf 319495)) (lf 132504104607889) (lf 136904298930329) (lf 3162371)) (node (node (lf 10268876933) (lf 2031695) (lf 10268876933) (lf 10268876933)) (lf 35738356211743) (lf 1843297) (lf 3522881)) (node (lf 10805829787) (lf 44535120453641) (lf 136904835915945) (lf 3391859)) (node (lf 8486322024707362447494) (lf 132505178546321) (lf 9372022478413690945710) (lf 139648178307096))) (node (node (node (lf 1155085) (lf 13087801408) (lf 1155085) (lf 1155085)) (lf 11437512780695877238806) (lf 68725718605909) (lf 3244303)) (node (node (lf 6715326495144419672198) (lf 126458199326806) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 7084410014100092207262) (lf 6913040483) (lf 3260747)) (node (lf 35736342700049) (lf 7969930299079227113608) (lf 7449960547) (lf 10470088732)) (node (lf 102816082665643) (lf 102762974726248130400518164) (lf 974931) (lf 11544100904))) (node (node (node (lf 927837191354318982) (lf 14362894422) (lf 927837191354318982) (lf 927837191354318982)) (lf 16711491737) (lf 121510733455517) (lf 3391773)) (node (node (lf 32437673631771) (lf 131956831289446) (lf 32437673631771) (lf 32437673631771)) (lf 811075) (lf 129757741613220) (lf 3359067)) (node (lf 1335331) (lf 7315496973) (lf 139104396091627) (lf 14362402902)) (node (lf 8707709976289488437388) (lf 122610110881943) (lf 16712007896) (lf 139649252048936))))) (node (node (node (node (node (lf 286727) (lf 13423181896) (lf 286727) (lf 286727)) (lf 11879702695) (lf 122060287959190) (lf 2089195)) (node (node (lf 10805715085) (lf 16107724912) (lf 10805715085) (lf 10805715085)) (lf 11584825526706189451290) (lf 139103322218701) (lf 3457315)) (node (node (lf 102815008792731) (lf 138554572243056) (lf 102815008792731) (lf 102815008792731)) (lf 55531042054213) (lf 108202919607636519910162470) (lf 3318163)) (node (lf 11208532131) (lf 14832738501) (lf 139104396091621) (lf 16107044871))) (node (node (node (lf 4630618117) (lf 12214460470) (lf 4630618117) (lf 4630618117)) (lf 11216124835161333678096) (lf 123709622509769) (lf 140203706269886)) (node (node (lf 1220629) (lf 138551887888456) (lf 1220629) (lf 1220629)) (lf 12684992669) (lf 105784551419033653416149022) (lf 3522871)) (node (lf 121506572181645) (lf 8412670172895966150788) (lf 62129454227497) (lf 3244397)) (node (lf 1368103) (lf 62128917192777) (lf 110621361578709332567638062) (lf 109961363914776))) (node (node (node (lf 1630343) (lf 13893058618) (lf 1630343) (lf 1630343)) (lf 3691405331) (lf 6376104027) (lf 3293443)) (node (node (lf 7822122132367603810436) (lf 17047347326) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 69823216672815) (lf 123710025212065) (lf 3211591)) (node (lf 14966579355) (lf 119310502125765) (lf 128108474212521) (lf 3187075)) (node (lf 57727112241161) (lf 6107603027) (lf 111225344864161882050265136) (lf 105563585773596))) (node (node (node (lf 918828891648401540) (lf 117660629778496) (lf 918828891648401540) (lf 918828891648401540)) (lf 1499289) (lf 53332555767837) (lf 3391763)) (node (node (lf 18143619768341) (lf 125359358771296) (lf 18143619768341) (lf 18143619768341)) (lf 1581121) (lf 1876069) (lf 3342673)) (node (lf 123705863954589) (lf 12175328519692063703106) (lf 1958123) (lf 12214919222)) (node (lf 1053937981860438178) (lf 118761551593620) (lf 13651122103079349665842) (lf 109962437656616)))) (node (node (node (node (lf 1204357) (lf 15033794656) (lf 1204357) (lf 1204357)) (lf 12819226795) (lf 53332287348821) (lf 1794235)) (node (node (lf 14026940553) (lf 16913031292) (lf 14026940553) (lf 14026940553)) (lf 68723839311931) (lf 121510330736797) (lf 3457321)) (node (node (lf 981886983952621714) (lf 139654889193596) (lf 981886983952621714) (lf 981886983952621714)) (lf 55531042021381) (lf 130857454854310) (lf 3375461)) (node (lf 1351717) (lf 14832738445) (lf 139104396091565) (lf 16912449543))) (node (node (node (lf 11074117765) (lf 123157516910646) (lf 11074117765) (lf 11074117765)) (lf 132503030849705) (lf 136903762043033) (lf 8523751521)) (node (node (lf 46731190542357) (lf 14362001487) (lf 46731190542357) (lf 46731190542357)) (lf 9298023808194401632412) (lf 140202833862875) (lf 3506491)) (node (lf 8117414155484147122316) (lf 98531217785703672605851654) (lf 136904835916005) (lf 3309935)) (node (lf 56628540153895) (lf 101553901350691461298487312) (lf 140203907735783) (lf 117657945423896))) (node (node (node (lf 22541666230281) (lf 125356808634426) (lf 22541666230281) (lf 22541666230281)) (lf 1351829) (lf 1810651) (lf 3514795)) (node (node (lf 30238650343447) (lf 126458065109076) (lf 30238650343447) (lf 30238650343447)) (lf 106115691405471) (lf 123709890896033) (lf 3408201)) (node (lf 8191210140627843104918) (lf 128107668906183) (lf 136904835670185) (lf 3416479)) (node (lf 10920940892388331929608) (lf 46734814781461) (lf 1085498367650955440) (lf 117658213859356))) (node (node (node (lf 1302673) (lf 131954281152576) (lf 1302673) (lf 1302673)) (lf 1581209) (lf 68725718556701) (lf 3408153)) (node (node (lf 10330573015638421454868) (lf 138553498501216) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 11806208975238779502624) (lf 107598382910851810972958756) (lf 3473749)) (node (lf 106113677893777) (lf 1794255) (lf 68726792478821) (lf 12886007872)) (node (lf 130304007577741) (lf 103367511432038939215151174) (lf 8523800679) (lf 117659019165736)))) (node (node (node (node (lf 1335431) (lf 2031788) (lf 1335431) (lf 1335431)) (lf 16040583343) (lf 48934106505241) (lf 14020088509751603462204)) (node (node (lf 7674638256168252833928) (lf 13893173320) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106115557187757) (lf 9298167940976811278492) (lf 3178801)) (node (lf 33537319477269) (lf 125908377215173) (lf 1908841) (lf 3506533)) (node (lf 11611185315) (lf 647239) (lf 130307497500845) (lf 85772107743256))) (node (node (node (lf 13221798021) (lf 16644489270) (lf 13221798021) (lf 13221798021)) (lf 106114751766673) (lf 136903762026697) (lf 8389533761)) (node (node (lf 10537312403) (lf 15436734566) (lf 10537312403) (lf 10537312403)) (lf 35738356244511) (lf 140202699612375) (lf 3375425)) (node (lf 4228112411) (lf 8486430125394151096454) (lf 132506789404873) (lf 3482023)) (node (lf 127005338427555) (lf 132505178579089) (lf 140203773452463) (lf 131951596797976))) (node (node (node (lf 6198790635083801870468) (lf 138550948364346) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11437260579116744491030) (lf 1794203) (lf 3244301)) (node (node (lf 87421443301523) (lf 139652204838996) (lf 87421443301523) (lf 87421443301523)) (lf 105015911309471) (lf 1013431976714698912) (lf 3539273)) (node (lf 18143888220177) (lf 128107668906181) (lf 9150666052578913616040) (lf 3441023)) (node (lf 58827831894059) (lf 102762974726248130400632852) (lf 958547) (lf 16644276252))) (node (node (node (lf 1433759) (lf 13423370312) (lf 1433759) (lf 1433759)) (lf 2039961) (lf 139103322218715) (lf 3522841)) (node (node (lf 88520954929301) (lf 16644866148) (lf 88520954929301) (lf 88520954929301)) (lf 565315) (lf 129757943210180) (lf 3473751)) (node (lf 7084274890716363292816) (lf 5436448837) (lf 13429734148749317144652) (lf 1695879)) (node (lf 8707655931444491223180) (lf 103367511432038939215052822) (lf 7986798647) (lf 131952670539816)))) (node (node (node (node (lf 873787397950718084) (lf 105565330604086) (lf 873787397950718084) (lf 873787397950718084)) (lf 35737416572945) (lf 53332287234073) (lf 17114718431)) (node (node (lf 10134659219) (lf 125357748158536) (lf 10134659219) (lf 10134659219)) (lf 12953559213) (lf 69825498701911) (lf 3408183)) (node (lf 85837127663780156267462668) (lf 125908377182341) (lf 62129454243913) (lf 3424615)) (node (lf 15369314469) (lf 1695943) (lf 62129856929895) (lf 102264782405656))) (node (node (node (lf 581639) (lf 12482797626) (lf 581639) (lf 581639)) (lf 7084346957107568115856) (lf 136903761928345) (lf 3195139)) (node (node (lf 14295441557) (lf 2031823) (lf 14295441557) (lf 14295441557)) (lf 69823350956087) (lf 6510338081) (lf 3547567)) (node (lf 10805829783) (lf 99135754527523827993837576) (lf 136905372803301) (lf 3473779)) (node (lf 1384489) (lf 132506252353681) (lf 1974385) (lf 92369446043676))) (node (node (node (lf 1207006482650996740) (lf 109964048269376) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 11437512784544503480342) (lf 51133398294557) (lf 3260687)) (node (node (lf 7895918115861830975622) (lf 131955757547606) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9371810785588751548590) (lf 7181475939) (lf 3293515)) (node (lf 53328528744465) (lf 8560226109437932765320) (lf 7449960491) (lf 11274616839)) (node (lf 129204361732267) (lf 121510599237781) (lf 974899) (lf 100066832859176))) (node (node (node (lf 1187857) (lf 15033172035) (lf 1187857) (lf 1187857)) (lf 1116998272919339160) (lf 139103053766813) (lf 3440925)) (node (node (lf 32437539397651) (lf 16644882534) (lf 32437539397651) (lf 32437539397651)) (lf 1614019) (lf 1062977070777794724) (lf 3277149)) (node (lf 2617548835) (lf 14027432133) (lf 132507057873069) (lf 15033171975)) (node (lf 3288719403) (lf 119311441649815) (lf 2089213) (lf 12215222326))))) (node (node (node (node (node (lf 286739) (lf 1695916) (lf 286739) (lf 286739)) (lf 12819243183) (lf 118761685827734) (lf 2089179)) (node (node (lf 14026940557) (lf 2031683) (lf 14026940557) (lf 14026940557)) (lf 855787295844155546) (lf 123709890863261) (lf 3375401)) (node (node (lf 102814874558611) (lf 139654083887216) (lf 102814874558611) (lf 102814874558611)) (lf 46734143692805) (lf 108203214755541699262988326) (lf 3375457)) (node (lf 11476967587) (lf 15906480325) (lf 132507057823949) (lf 16107233392))) (node (node (node (lf 11074084997) (lf 13893025846) (lf 11074084997) (lf 11074084997)) (lf 97318524526761) (lf 136904298930391) (lf 8523849841)) (node (node (lf 15944596496403) (lf 139651399532616) (lf 15944596496403) (lf 15944596496403)) (lf 16980091053) (lf 105785658228184424664121374) (lf 3359035)) (node (lf 6936696433977169445004) (lf 1630279) (lf 57731139051561) (lf 3309933)) (node (lf 30239321546787) (lf 62127843385361) (lf 132507192090855) (lf 10201194520))) (node (node (node (lf 1122313) (lf 116560715481146) (lf 1122313) (lf 1122313)) (lf 3959840803) (lf 6376087579) (lf 3326211)) (node (node (lf 1237015) (lf 117661971955796) (lf 1237015) (lf 1237015)) (lf 69823216672799) (lf 123710025179345) (lf 3227975)) (node (lf 12819095703) (lf 128106595147973) (lf 136905372803273) (lf 3219847)) (node (lf 10920688686960707141640) (lf 5704933395) (lf 1085498367919587536) (lf 13087506460))) (node (node (node (lf 385041) (lf 123158187999296) (lf 385041) (lf 385041)) (lf 2039991) (lf 68725987057693) (lf 3424531)) (node (node (lf 48929945346057) (lf 126458870415456) (lf 48929945346057) (lf 48929945346057)) (lf 4362592305) (lf 59930162274341) (lf 3375445)) (node (lf 123705863954585) (lf 1679555) (lf 16040943787) (lf 12482723847)) (node (lf 1053944579064422562) (lf 120960574849172) (lf 8389566565) (lf 11274936360)))) (node (node (node (node (lf 1335429) (lf 15302230116) (lf 1335429) (lf 1335429)) (lf 16040452267) (lf 48934106603593) (lf 1144052859522465978)) (node (node (lf 11879587985) (lf 17046683715) (lf 11879587985) (lf 11879587985)) (lf 68723570860061) (lf 139103053652125) (lf 3506473)) (node (lf 1286173) (lf 97926090784102505085681668) (lf 1071984270166769830) (lf 3391845)) (node (lf 55528088969251) (lf 15906480269) (lf 132507057627309) (lf 16912539772))) (node (node (node (lf 13221601413) (lf 125356540198966) (lf 13221601413) (lf 13221601413)) (lf 132504104607919) (lf 123709622493385) (lf 8523751489)) (node (node (lf 46730922074117) (lf 14362992726) (lf 46730922074117) (lf 46730922074117)) (lf 1564735) (lf 140202833862871) (lf 3522875)) (node (lf 8117414157133615890572) (lf 98531217821735768159698950) (lf 128108608659657) (lf 3342703)) (node (lf 56628540137507) (lf 123709085556937) (lf 132507192058031) (lf 123155503644696))) (node (node (node (lf 40133852274697) (lf 126456320278586) (lf 40133852274697) (lf 40133852274697)) (lf 12617810068) (lf 14832853147) (lf 3547567)) (node (node (lf 47830836387863) (lf 131955623329876) (lf 47830836387863) (lf 47830836387863)) (lf 140200686117051) (lf 123709622460577) (lf 3424585)) (node (lf 1318945) (lf 128106595147913) (lf 8855486620552901755048) (lf 3441021)) (node (lf 10920940892388331913224) (lf 51132995510293) (lf 1085497268139327664) (lf 123155772080156))) (node (node (node (lf 1433745) (lf 16644571200) (lf 1433745) (lf 1433745)) (lf 2040001) (lf 68725718491165) (lf 3424537)) (node (node (lf 10330573011789929414664) (lf 139653010145376) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12953575585) (lf 107598678058756990325784612) (lf 3539285)) (node (lf 123705863938193) (lf 1925339) (lf 68727060930661) (lf 1597575)) (node (lf 130303739076749) (lf 103366625961301253300994070) (lf 8523800663) (lf 123156577386536)))) (node (node (node (node (lf 1335443) (lf 16912842876) (lf 1335443) (lf 1335443)) (lf 1450033) (lf 53332287332425) (lf 139104060407996)) (node (node (lf 1204243) (lf 116561655005256) (lf 1204243) (lf 1204243)) (lf 12685107373) (lf 9298154428528259072156) (lf 3244337)) (node (lf 51129505521685) (lf 117111478853765) (lf 62129454243941) (lf 3539301)) (node (lf 125905692565667) (lf 778319) (lf 139104127393965) (lf 92369177608216))) (node (node (node (lf 73735) (lf 138550679928886) (lf 73735) (lf 73735)) (lf 132504104607917) (lf 136903762026649) (lf 8389402689)) (node (node (lf 14295408787) (lf 16107044943) (lf 14295408787) (lf 14295408787)) (lf 69823350956091) (lf 9371954918371161129118) (lf 3408193)) (node (lf 6375596059) (lf 8486466157489704943750) (lf 132506789404841) (lf 3539313)) (node (lf 127005875298467) (lf 132506252353737) (lf 8855513644349823500462) (lf 16644243480))) (node (node (node (lf 7379454313395251101828) (lf 139650460008506) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11437512784544503578662) (lf 1810525) (lf 3162383)) (node (node (lf 118209782145171) (lf 123159664394326) (lf 118209782145171) (lf 118209782145171)) (lf 140200551833775) (lf 1013431976446263456) (lf 3195211)) (node (lf 35736342732825) (lf 128107668971721) (lf 7449976939) (lf 10200743943)) (node (lf 1342130966160039970) (lf 102762974708232082422267924) (lf 958515) (lf 138548935098396))) (node (node (node (lf 1695903) (lf 14228676692) (lf 1695903) (lf 1695903)) (lf 16711688361) (lf 123709890977949) (lf 3277083)) (node (node (lf 7969714099905612644488) (lf 138553766936676) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 581699) (lf 129757943210148) (lf 3490135)) (node (lf 8264866511433774596240) (lf 7315529805) (lf 13429788193594314408012) (lf 14228185172)) (node (lf 8707709976289488486540) (lf 103367511432038389123694614) (lf 7986667575) (lf 16644374568)))) (node (node (node (node (lf 1089541) (lf 12214362166) (lf 1089541) (lf 1089541)) (lf 62126769446953) (lf 123709622509781) (lf 17114718399)) (node (node (lf 10403094675) (lf 126457259802696) (lf 10403094675) (lf 10403094675)) (lf 12953559197) (lf 53332690001951) (lf 3424567)) (node (lf 85837127663781805736230924) (lf 7822338331541218279556) (lf 62129454243881) (lf 3457383)) (node (lf 11611185285) (lf 1827023) (lf 69826572574823) (lf 105563317338136))) (node (node (node (lf 1122439) (lf 13087752250) (lf 1122439) (lf 1122439)) (lf 8855301943827497287824) (lf 8265118743802991411352) (lf 3227907)) (node (node (lf 10537312389) (lf 16912449615) (lf 10537312389) (lf 10537312389)) (lf 34638576148527) (lf 6510223393) (lf 3178821)) (node (lf 12819112095) (lf 99135754527527676485877768) (lf 132506789388489) (lf 3539315)) (node (lf 26940786663461) (lf 8265082710607389065360) (lf 7584211053) (lf 11544002588))) (node (node (node (lf 95118293082253) (lf 12885549120) (lf 95118293082253) (lf 95118293082253)) (lf 104465886920854) (lf 68725718605853) (lf 3293455)) (node (node (lf 7896026202252887867526) (lf 16644751446) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 9371810785588751548574) (lf 6778806307) (lf 3342667)) (node (lf 53330676293657) (lf 8560262138234951729288) (lf 7181459499) (lf 11275395112)) (node (lf 102815948431523) (lf 119311307415701) (lf 811091) (lf 102265856147496))) (node (node (node (lf 3288473613) (lf 15033983072) (lf 3288473613) (lf 3288473613)) (lf 1531963) (lf 123709890928845) (lf 3490077)) (node (node (lf 50031738724379) (lf 138553901154406) (lf 50031738724379) (lf 50031738724379)) (lf 1630403) (lf 1892455) (lf 3162463)) (node (lf 2885984291) (lf 14832771277) (lf 139104127639781) (lf 15033491552)) (node (lf 3154468903) (lf 122609976533143) (lf 2072811) (lf 12483657786))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14228488276) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040468655) (lf 122060220711062) (lf 2089147)) (node (node (lf 10805715081) (lf 2031811) (lf 10805715081) (lf 10805715081)) (lf 1548349) (lf 139103322218653) (lf 3408169)) (node (node (lf 120407060603027) (lf 16913465468) (lf 120407060603027) (lf 120407060603027)) (lf 55530236715013) (lf 131407277777095) (lf 3440993)) (node (lf 11476983971) (lf 13758931085) (lf 132507057823917) (lf 2031623))) (node (node (node (lf 13221568645) (lf 116560447045686) (lf 13221568645) (lf 13221568645)) (lf 106114751783085) (lf 123709622509721) (lf 8523849825)) (node (node (lf 46730922074131) (lf 14227767375) (lf 46730922074131) (lf 46730922074131)) (lf 16980091037) (lf 105785658228184424395685918) (lf 3391803)) (node (lf 8117414157133615939732) (lf 56630687899719) (lf 62129453998121) (lf 3211631)) (node (lf 30239724216359) (lf 101553310987325458780586000) (lf 140203907735787) (lf 13892780056))) (node (node (node (lf 22541666164741) (lf 117660227125306) (lf 22541666164741) (lf 22541666164741)) (lf 1548453) (lf 12765570287955625000986) (lf 3350935)) (node (node (lf 30238247673875) (lf 123159530176596) (lf 30238247673875) (lf 30238247673875)) (lf 96114251527134608856825886) (lf 123710025113761) (lf 3342663)) (node (lf 14966579351) (lf 119311039013063) (lf 136905372803241) (lf 3375485)) (node (lf 10920940892388331929636) (lf 5839151123) (lf 1085498367919587504) (lf 109961632350236))) (node (node (node (lf 9961593105864873607174) (lf 125357211287616) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16711606441) (lf 68725718556749) (lf 3227927)) (node (node (lf 18143619751945) (lf 131956428636256) (lf 18143619751945) (lf 18143619751945)) (lf 4362592289) (lf 107598678076773038304280644) (lf 3391829)) (node (lf 123708011454623) (lf 1794253) (lf 1941613) (lf 12483354682)) (node (lf 97318390243469) (lf 990910679573102740) (lf 8389566549) (lf 13892911144)))) (node (node (node (node (lf 1597573) (lf 15436447846) (lf 1597573) (lf 1597573)) (lf 12819226791) (lf 48934106603545) (lf 2072701)) (node (node (lf 14027071633) (lf 17047249022) (lf 14027071633) (lf 14027071633)) (lf 68723839311901) (lf 9298167940976811344076) (lf 3522857)) (node (lf 18143888236565) (lf 117111747322053) (lf 127558852591782) (lf 3424613)) (node (lf 55528088969221) (lf 8707854109071898083468) (lf 139104127590605) (lf 17046683655))) (node (node (node (lf 11074183301) (lf 126456051843126) (lf 11074183301) (lf 11074183301)) (lf 97318390276241) (lf 136904298930389) (lf 8523620417)) (node (node (lf 46731190509573) (lf 15033172047) (lf 46731190509573) (lf 46731190509573)) (lf 35738356244535) (lf 123710025162911) (lf 3277119)) (node (lf 1302559) (lf 127008023060679) (lf 128108608659625) (lf 3375473)) (node (lf 56628540203047) (lf 132505178579145) (lf 140203907735727) (lf 125354526933016))) (node (node (node (lf 40134926082057) (lf 131953878499386) (lf 40134926082057) (lf 40134926082057)) (lf 1499191) (lf 1827035) (lf 3178765)) (node (node (lf 47832447000599) (lf 16644735060) (lf 47832447000599) (lf 47832447000599)) (lf 140200686117039) (lf 1013431976714764496) (lf 3457353)) (node (lf 18144022470681) (lf 119311039013061) (lf 9150634525732254580904) (lf 3539325)) (node (lf 8560081976655523119240) (lf 102762974726248130400632900) (lf 974965) (lf 126454307012636))) (node (node (node (lf 1302663) (lf 138551351017536) (lf 1302663) (lf 1302663)) (lf 1384601) (lf 105181121531399715726917660) (lf 3473689)) (node (node (lf 10330573015638421454856) (lf 126459138850916) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12953460897) (lf 107598678076773038304034852) (lf 3359063)) (node (lf 123708011454621) (lf 1053962173398220994) (lf 62129722662989) (lf 13422362631)) (node (lf 6936768500368374268044) (lf 103367511432038939215151126) (lf 8523800631) (lf 125355600674856)))) (node (node (node (node (lf 1597587) (lf 17047060606) (lf 1597587) (lf 1597587)) (lf 35737416622121) (lf 53332287332377) (lf 2089087)) (node (node (lf 1543675923) (lf 117661166649416) (lf 1543675923) (lf 1543675923)) (lf 12685107357) (lf 1826911) (lf 3309873)) (node (lf 85837127663781805736280084) (lf 125907571875973) (lf 57731273498697) (lf 3359079)) (node (lf 15369281699) (lf 909391) (lf 9298240007368016167116) (lf 11543969816))) (node (node (node (lf 188423) (lf 139650191573046) (lf 188423) (lf 188423)) (lf 132503030833297) (lf 136904298930377) (lf 7584096321)) (node (node (lf 10537345173) (lf 16107823216) (lf 10537345173) (lf 10537345173)) (lf 35738356211759) (lf 9371950412022486253726) (lf 3440961)) (node (lf 6375858207) (lf 1646665) (lf 136904835915977) (lf 3359091)) (node (lf 6715398561535624495238) (lf 123709085524113) (lf 9372026984762365821102) (lf 138548666662936))) (node (node (node (lf 7379454317793297612932) (lf 12885450816) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11437512784544503578646) (lf 53332555817045) (lf 3211535)) (node (node (lf 118209782210711) (lf 125358687682646) (lf 118209782210711) (lf 118209782210711)) (lf 140200551833759) (lf 1013430876934635680) (lf 3244363)) (node (lf 53328528777241) (lf 8560262142083443769540) (lf 7315742763) (lf 10201653272)) (node (lf 96218878664867) (lf 102762974726246480931749908) (lf 974947) (lf 139648446742556))) (node (node (node (lf 1695919) (lf 14362001475) (lf 1695919) (lf 1695919)) (lf 16711688345) (lf 139103053766869) (lf 3375389)) (node (node (lf 1269787) (lf 139653278580836) (lf 1269787) (lf 1269787)) (lf 680003) (lf 127558718357668) (lf 3539287)) (node (lf 8265006124671624741008) (lf 6241755205) (lf 132507057873125) (lf 14362001415)) (node (lf 8707709974640019669132) (lf 122610110881991) (lf 16712016089) (lf 138549740404776)))) (node (node (node (node (lf 872488965) (lf 13087719478) (lf 872488965) (lf 872488965)) (lf 62125695639569) (lf 119311441764553) (lf 17114587327)) (node (node (lf 10403111059) (lf 131954818023496) (lf 10403111059) (lf 10403111059)) (lf 16980123837) (lf 69825364451415) (lf 3473719)) (node (lf 88521223348365) (lf 8412634141899923931268) (lf 57731273269289) (lf 3506535)) (node (lf 15369347237) (lf 1958095) (lf 62129856897071) (lf 10201096216))) (node (node (node (lf 1237127) (lf 109963645616186) (lf 1237127) (lf 1237127)) (lf 3959873587) (lf 9150562459341049888920) (lf 3252619)) (node (node (lf 14295474325) (lf 16913129596) (lf 14295474325) (lf 14295474325)) (lf 34638576148511) (lf 106389051217826615441096736) (lf 3227973)) (node (lf 14966595743) (lf 99135754527527676485861384) (lf 136904835899593) (lf 3252619)) (node (lf 22542605918217) (lf 8855378520966094717072) (lf 7584210993) (lf 100066027552796))) (node (node (node (lf 112711552966797) (lf 13893107776) (lf 112711552966797) (lf 112711552966797)) (lf 1581239) (lf 53332555767885) (lf 3326223)) (node (node (lf 7896026205551489900678) (lf 138552827412566) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 9371810785588483047582) (lf 7181492323) (lf 3178833)) (node (lf 87046201075363972919820304) (lf 8560262142083443769480) (lf 16040960235) (lf 1409159)) (node (lf 129204227498147) (lf 120960776315076) (lf 811059) (lf 105564391079976))) (node (node (node (lf 3288473609) (lf 15302418532) (lf 3288473609) (lf 3288473609)) (lf 11584834534455804051498) (lf 139103322218709) (lf 3522845)) (node (node (lf 10404368998033204142098) (lf 139653412798566) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1613893) (lf 108203214782563847118798918) (lf 3211615)) (node (lf 6644129827) (lf 15906513101) (lf 130307900350637) (lf 15301927012)) (node (lf 7449468971) (lf 122060287959238) (lf 2072795) (lf 12886310976))))))
set_option maxRecDepth 524288 in
private def p2460263 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16e2199c2fd0665037601f80dc80af00f402b41e3841a078a04fc03f013d287e2ce8a1d89b2140250dc4ad09a128661978508942f0f0450ac0cf07dd196e32d80668c7718ec0034a1386060cea508c1df03e11ab635d86ac8d4b1d443524963811a258a507c4ad076a108c2674229846e08a403c42dd83be062216dc2dd00e60b6a506c389071607d2505c37d07121722504c58709f50f2e1e583ce940f019c32a87430d011ca62cc85c68d5f01b403582e0858f086410f82c70d5e019a32dc7290cb5281642488550936211a4fcc58d0b9127c64f889f886470bec1914a038a6616ac2e54495821a1252500c5a70af617224ffc4ad0846100a4fec2150b910f2e2ee83cb09d927ee1e083d293f3172c2e683890abe0dba4fbc38306fa0d5a4fac2ad133527ce25683fe93e30bec17e835693df0b5416b807892330da448c49ed873e0e642e549eb87820fc248bc53d09e520f6303883d122d078e2b281e293d306440ee81ee93cf07740c449e58a66142a31cc7430c72001a35fc73f0d7d278e06780ec8dcf1d2c17f86e7079d278606380ec93bf16ac28449dd91fe17cc41b49db91c217d441b49d9936e275e34c80ee93ab109420149d38e2e1a1236ec6dd06c5274614a824c89c3136428c8997137e13a226fc4df09c2246a4e6c5e708c20f4a495c2af047e0bac49589b69387032c063865292bf0c0c4af49c18bc20f4a4c1c5e70c26260c1e949b7819e17d412b49a9864e14124bcc233044e01e2349c69300cd19ce20d89a88cdb1d04336464d8c9a19ca32bc65700cd248e2fd88c3111e25e44e085fb111e230c34588d31386248a4a9c2ff0675050e0a1810a929f14dc2fc491180be07da345c68b054e17ec44785fd118624444e88978923f165430a468b8bf6270c2fd89cd10e2254c452894f121210a448f88ed136e17e2324c6490d15247e2fd888f118625e42fe891f13a3270430a494f8bf62734438860110aa1f5c470890904ca09cc41b87b9047e0abc2fa80cf02aa02ac207894e939f00540f249cd8bf609b448446898e821a224cfc19f0499254e2fd89531211266605589a892a717ec4cf88f7111e230c4bc860110aa26644a949cb847e0abc0d589cb1335266629d89050a5623fc2a087f90a260994139826d0bee20dc3dc8871047e0abc0d585f3009e08744cc89cb92a2072a4a9c58f09ea13cc1238952939327244844927924e1a224e4c2710ff1271e22a83d0933f17ec4cf89088daf1b5c1b149c58d161ccc337499f8bf609b4438888f118625e42fe827304e21ee43fc89c1133e02ac3eb8911054e18524cfc04f133e270e1528816933f1064461888f133e1854476845502ba26cc078893d927a1b9a4e0c595102d26fe386868692bf1364273473789b20f042f883d512be1b943a88736937b0c0c29084ee9377105c0ae80ea937313b42ee83d4936710544d949b78a8a18dc48249b5860625824d9c30307a126a60ab89a893630bfc1e849af886e26b629f85f8935710644d4c04f01e1269e2c784f48db30c6427c464186c6190436c49a580be07e24d1c1a7057a0952104c209030e0792338c7090ce12686493866c933f18542fe891e933b0cbc296850e933717cc0d582549333255c47f825503561fe42a085f8932f14640d581c6932b06ac28f81c892ef25dc1c18978932711fc21783e68ddf1d4437746af8cb61ca43574991827e023403c498f862614b427b498d8b4a14224c5c4a907fd08b611c822d00f12626046820700f125de30a85790b1225da4c3c5ef0576167428e89128ab315542ac84e6930b0f041f7422b8b5e08ac2e549838e9a1ba63a086e8930317bc16082568dab1b541b1467d847e0abc140464b8c9619f24bfc8670b0621aa165c6010c0e242a164c2c905950896112807892fb18d4483497b8a8a17e24bcc5fd12ef17fc1b7497583ba07c24b9c193049925c60cf859109e919e63a5867892df133c26b813f02e525b615782ea92d70cbc2024969925e14124b3c31309ed25960f781f1071a0182165c2cb00f11c4638887330dd5258e102813d00f119fe326867e8e1b1d2c38649238c2a17f4491496187820f5243ac8750035257e1e085e90bc525763ba88a900f11c3e3a0870e92b720f43b3801a92b309cc13787f492af14ac2fc495589f2254e1c1861492a324a4342494f84ae03ac34cc6990ea219a24a6c06706c6195c3a286d4929712041f049498a7617e24a3c3850c292516217871b88fe0f82351c7410e35050632686a2813f050404f80d892871d4c34ec7410d3925062e885cf0356140249fc587046e07e404285cc927b1d2c335493b817e093249cc5f30a02177c12c4937819e08fc12c465f8d8e191e03386470cbd24ce29d8932926b161c0cf84f49267161c27a418583f207d40c281e48e931d2c3a449318776134a497c70b0e2f1d4438b492d854a200a495c6b312531d4434c49278e821ada329c00700ce18ec3a286568c7f047408b805b01f6194c31ec0070c7e18f2492c7330e211ae632686b8924711dc244836e92431d2c373491f88e6120c1b7491d80d601b416c491b800e0d8c31e873f0dad24661b684948d2719543a18692922f180c302836e922b05b40b18078922706ac28085df04a90f662fa80cf08220fc21e8c3d10ba60f62488c47b091a0dba487c1af0b3e1402486c31307bd) (ReplayFast.packedGroup 6 0x134254cc74d0dd20f422d4c5a90b912a5e12284dd0cc12a5626d84e6934708fc4d1456f847e032c2b74a938dae137431e49b98a6606d428547258e1a2484185818f13711a5e11f899a84471a5c11145738ae60d8c3924a9187860f3a547c7d105462042546c29d05361ef253dc4dd14f52a2e29684f4951318542c485790bfe29ca439c25510e6095a543c1590c85295e1d083b51146013c52b48bf808e063c0e6417b839a05ec0e546dd80be0e3a2b7c2bf04ad15a62b7856909ca1b7432283c5014e0f52454c8bf0032003c00b873e8eb317fc454875886e70dcc1d348878bfe17f43d3800f110d29f62fe85ff144922c653e88b0950b28942c4886a95070ec42694a818096054c0784a7f8b1616545144a7d8b06163c514c8b70032003c00b801a916323c445885890032003c514474b8e961ffa162c21d0ffd0b0e16282c30cad29ee0c684e8910f1e9c2fe85ff110d11be0c989a50031110e22183d306ee11ba010c1c70042072a53cc29f054e1f0a53bc2a5054e1ef237dc6d506ef0f4c1bb83d488df190437d846e940f0bdc17983d488870f0c22183d282bf281c0af4a738fce29ca53ac40907aa0f441e087eb084a118c3f64a73801e006400b86f494e320d4132890694df099441a4a6d8ad2136c27449178622245a535c8bb0c2a15e42c485ff10e9223e447881294d30a944094a67862214b42794a6580e601ac11e4759801e1d62531c0fb050529860d180c504b9289642f8a2494bf106451d4703801e1c0a52dc0ab08c6296c4cc4a5d867613b438686ca94b719ac49089b294b3026c06d4a5786060cfa52ac15d02aa1f32529c8250032003c00b873894a3099440c4a4f8dde19a2526c92107a1292e15287fc9493099440d4a47882e02ac23183d2948b14ac27a45b78a12143c10885b68d830a943cb4681819e0f04207869b0d42248433886d107a603b407587450886012c098815f094a1b043404a438be606ac28c8a3e948306ac51fc4d90a0928f621489ac9477149418189b8947309b4437487f801e21fa51bc2a1146b162c30a4875801e21d2447c8bb137a223a519c04f0a4e0732518c0f101d6012c4e14a2f808e072204cc3c5018e0262516c77d11c928ae40288110b121b6e00786da9453005c37e4a27878a0f4a512c019002e003c399474b8bfe18542ca858110be26f400c874a944702f4059873a9103210c4404a218a6e285e21485f883d7017402f83bd0b9607ac2e24a138cca19ba440c9bd110127c62928a12800f001c34881d4937b18542fe85ff0b2a003a36dc01700321b6a447c6150bfa17fc2ca88749117266c4a881c6910f006400b873c91070cbc1ac48818c2a17f42ff859510ff006400b895a8e07006400b87028eb300643ac487d84da1f7a439c1a710e521e6136883890eb006400b873a90e706944e1485981da1a642d1481f860a0f42400c6a10da20fc23f0c26d10d50e4e1c9865f06591dfe3bf87bc8f8b14ac3d0c4f709ea1e061c2831c8eff0a243fe477d8a6217e23bac5ef04a91dce30480188edb1d7c50681f5070e0f923afc389070a0f92169c10305a60a12119c293044e08cc164807902060a123acc0170e851d462c3857b00321bf23a5c0170e651d162fa89bc80371e1400d47418efa1d0239fc78d0e7d1cf63ab873c8e771e2439d47398ec61ce2399c76b0e651d0e3ba88748e3b1de438e47098f021c22381c7590e051bf63bf86fc8df31e4437c46f58eba1bd236dc75f0db51ac63b886b086df1dcc1b742fd80860bf219ac39b06690cc61cd833086670e6c199432d87260cb2195c39306550ca61c98328865b0bd4196432b85ea0caa194c2f506510dbe3b6836e803300641b7400f801e0dba00bc01706dd006e441801a8e8321f400d473f9116006a39ec7a100351cee443801a8e73207c00d473390b2006a38ec87900351c26440801a8e071f1400d46fd90fe006a37cc88f00351bd63f0801a8db7200400d46b190e6006a17ec2fd00350d961b2801a85f70bec00d46458d6219121b1c70306c5019e3818066800f1c0c00346678e7e199a362c73f0d891b563a286d48c771d1431d46518e8a194232ac7430ca91b063a186fc8d771d0c360468f8d761a3a32ec7410cb91b363a086cc8cc31d2c33046598e961962353c74b0d4d1b4638486f48d9f1c2436841818e660602341c7330e39199639986ce888f1d4422340998ea202622f1c73b0bc5198e39e85e28cc31ce42f144478df2111a1b1c6db06c5060634181808133198404c465d8cca026232cc6630131019e32e80668cab195403346438cb2019a003c643000d19163228006858f087416349ed93da27c24e1c03713851cde2f48736937317a44dc44df85f2137a4ccc415133125de17d8976937b103c50b49818bd226f2487c5f3121d25ae214896a8b4708fc4c043a9872e168a1c8c3910751128e1ca84a2894b0e54252430d85e60c32196c03b06590cae01d832a865300ec19443a787220e9a1d5c3910755129e1ca84a681a300dc0684989873e26224c8c39d13210c7617d831c80ab00f402a4053807a014a1dfc399077d0ef61cc83bc81b700fc06d40d9807e036206fc03f01bd06e602081b88b6b0e7c2da41b7808206da25ac39d09690c7e17d831e86430bec19045b7873e16da25bc39d096d0cd617e833486630bf419845b9873e)) (q (ReplayFast.packedGroup 6 0x174c424862f1245256e019831c9087145c26c884291030c9c27f487f8866253a421c6f10de61c34332868309da0cec0df85048ffb096434c80ec8fbb2484378471189ce1c441e745d39496174c44087fc8ba7174c421848308e621fc2c087fc8dc71c54362c68f1465174e52585d28ca305541e9893d01d5174e42186150bfe17f4241887e8b7f14fc27945bd90a221e42de88450bce214c2f4884b0ba616fc12486508b7f16fc4e2884e8b7f21442e988430b7a21142f385e910a6212c29d824912ed16f62de85d3016a03044ad45bd90a216f42df88530bca212c29d884f0c6621e22dfc7dd109e16fc42285e910961b1432886e310911b1612485d28b7f292c3fe86c5110216042df47dd8b7a14ec42585e9108a292c42186c50b1215e42ff80188d8b18542fe85be8b7b16f44c3879a8b7b21442de8853140a17e22dec6c5109e16f41368839157227122dec5bd14a1173e1f78a4f01d516f62fd8847019e27f42ea85cf10aa16f43508257057621e22dec847019e25843ee85d3014619c436880ed0b7a013c41f8a15886e17e2362c5f9140a214c2e988430d8a21142f4824912ee212a362c5f9140a214c4fe89610fba174c210842f07b610cc423883f009e174c132826d049202fc40c88390c2a295406785890d8928162e985e70bca211442583dd032e13da4fec4090bf221424b0c27110a116fe42184770b7d1c1e0ab80ea8ba71c1c2e988450bce214c2f4884b108625844278a4b12ef160c4bb84f292c32144136883912c2271631b884893271b4438f47078ba6211442885e9109609b441c8961109214ec383498784e621424b0c5d3108a17a442585e710a6292c328c8430bfe17f4328887f128b120c30a49418a4a013c0e689c501dd249e13887dc907b09cc3cd47078c6e213a371c26d0c6e20e22e9c8510ba6212c2f28853128a2124491826d0c5e20e2328c8430afa163c43f45d390a2210c2e98651085e09b412686e313260f9c240847108fa13e4155857f10fd1b8e42885d30ca209341368319107210bc42183e1128a252c2388853055621fc2bf84f50a7618cc427465f924e072a328c8510ece212432882730f3609c43ee865f062620fc027841b063209b441c815d04ca206436280c5019e211c202895706651b162ea85cf108603bc334892904ae0aec41e88548cbf0f8c328c85110f221441328819086a1e6c2108847019e10cc3b38331107e057420485d50b9e09c42fb87dd009e03bc334892904b2068c0d5850f1099174e0cf87fc8b7f122443f45bd8ba6173c4238a051429167621083fe8ad317641e083c50a0a18ec361832889cb26dc552874488d317e4298854506650396072845b84e21fda1d3c42513e50e8e2ce89f31215039607288f50a7e228c1d1868d01ca23d429f88a3009e14ac47e85bf1206144c136886f043a072c0d58a6e81cb16fc4818513117a22243c580e511fa14dc45183a30e260e9c376864d0e0d0e9e18184190bd202ac1e883d514be116c2ee818f0ad10e8e338870681cb138c0dd85bf12060e8c28984fd0a9a28e41328835035617cc21b833708d20c2418582ff09b212e405588bd11121e2c0aa821d0b7a06342728651074e103c46f865f0d0a072c022804b01ca1b142828501064a16741ac898b12160eb430188a88ca308740d585f30cd219bc49487170c92243c0e5804b1386096412d8ac30572195a1d3ca31150203ac487859f018e1c5c322872f0dc60e9c2e145bd843a06ac2f984d90bd213844cb86850e2e16f42804133822e0474099805b0ca2195a234c4691472103c46f84d90bd222f4444878b043a099441a85f30356197c342870b039622fc27380e5009616f428086c58e42050412c825b15862b0232fc1ab0be624a438b89870a0a242c19289f288d322f4444878b04da21bc0aa821d14de13642f480ab0be606ac32f83d112c211a422d89410a0214142cd83290d8a1b5a4a0c5e90e421c64347870d0e4a071c2b4c4e7031a15a22dfc3a30a2614c42a385450a7623f43fb88a311ea1064027830304ca20d42f981ab0b7e1c1e5558a388b7f13642f486690cd619bc38b870d0c92199428084e70396295c2cc856713f90e8e53788eb0156144c1d188f50a5614ec29f854111fa240c45185bf0fed0e8e05588eb02ae118c2fb83a30fee296c4518545120618dc51c465f835617cc37286ed0e2e1934487850501d62a0406780cb0cbe0ca21d1c4170f1a151c2a585391206228c19983a313661bb4374864d0e0e03ac25f80c5019e125c20088de8b7f17cc0d5804f0ce619a4335866f0e2e248432481cb0b7e250428085dd148d2b3e52d88f4959b04ec06c4acb8d061a7a564c3df07c200c418f4ac787c60e0c1f044a18dae12843214ac5819a03243294ac38482090c31d49f9846e0ecc4fc429d853a1f02560c2b9056e195a55fc51f064e0cec55ec2ff09e52ace4ef85ab15652aee2878509042308440db4ab9884a17e255bc3d5127a03b255ac19f14112ace1fb862295630c0c2928aaf89ce17741e74aad876a10dc26b4aab815605544d547818a561e02554c42514352a9e2f9841907820c9c067880104b12a9636886a08f03143c28485b3036e00340c18a450f0213da4b0c40f12c12a8e15180b304992a8633286ea93f7103c4fd4a9f81f2053c08b4a9d882e273254dc4d306aa) (q (ReplayFast.packedGroup 6 0x21bc1328835055e08fc13987b7114609c43fb804f0bf2144c0c589cb11fa14ac47a818f031a110c3ea815501ca0a2458c88d112561adc46f866d095a100c06280e90c0a028c3018ac71151110e2fc852b11ea14c44818265106a09c43fb826d10de144c13987b7114622f4444894b1546234418183a3125226dc46f84ad08060ffc06c8507028a188a1d1c419009e19a434286c903960cfc0d383a5138603b407780a702a2194a0e3c513066e10dc2a289af0a6e152c48188f511fa1fdc10e84d9035625b458d86850d661b940e388bf031a181c42982af035617cc26c821d09721e2c11f899b0d3e1a8434186d10a0214142cd83250746237c58c87d5129623442f4874505ee103c2214b1982aa0a24175496d935e23d42a289030a6e23f40d58513086e136458d8685038e20540c5821d03961acc0518b1901ce1f544e88853051225b258dc5f312521c5c2808505064a0e8c46f80cf162e096a58cc0a303162c3440a4b17855e2c563038844955f242c55289e791be1fdc41a88a306622c0c3b288fc8e4706444f3457581de1a6412d43758b7622f43c58889162a03142fc85130a8a14ec298854711460ccc47a88fd0fee1364136827304ca21bc3db8835009e17cc0d5814711a20c0c20c82b70bd21b4c38a8721067e13b44af850106ea063c0c685550aea1c8c31e8243014e1ff215bc1ab0be6013c15b8aae828f0ffc525814715ea002c06c4b1592f6281c2024aaf835617cc02781410d1e266c12d8995039609040c7821b042e270a503c77d066515a62c6857b1151110e503844285ef0bdc2b44651815619424c3c585130d0266053809888870e5422145698bba15a2328c5e70ca12ab62f38aae806b00d45564afd85e62bf250cc5e91431194e01c8652922717cc4894ac5806e2b12250c39509412ac62f48ab088df0a8c23746bd85e61af2559c52915651d462c6875095bf103456f44498a8a1122234c04308d10266121809892bf145c4af49178b0a245a1c9c03b072528ae53f8a2a909714cc4254a7f8b0229fa36dc8050db521d645d8874940b010c502433580860cd2199c04306652c06461800f1601071e28e821d038d2ab6025804715592c4e4db8b118282198a587c26d10e12c36151824c8ca311ac3284ad789b217a41e08327081a0c0c2828ad707a920fe0d0883f09e5284e50980ee947f1c5c51f4b0b86260f8a383c0cf08221c1a584c63512152c0e0d58b02960f11c423e8018960b09cc3dc4b038a3e16f2580c8c30032005c37c43fd8552160430a43f987fa0fe41ac434b880e0d2c201495b8a1216dc1b4855f12b50cc6021833095432a841e74a3f8a2e28fa57fc299020a04aa4d4c51709b226a257ec301060e246a57dc3030bd213b257cc6310c66219257bc3c108d602ac4c14aaf8c261d34374870f155d257e2f4895e95eb0f8c1f08383063d2bce3e182a30ffd0c8e1c2832295e30f841ef80b505f52bbe2f2856d09b214542744a1f8bd6287a205c40b0cea231c20888c48ceb105c20788d488171ea43d6840b0f5503fe32d867501fe0a020e9c6d703a6190a576c41d0e35009e013832295d711ac4fd47c98c6a18dc48147038f921c0a574c41d08fe2b222bec8bb0afa163c43a4aa7809e106c0784a118af62842549c24d053609ea49dc2a3127528661ea85dd09cd249e26d8a928d7b18e435e830c90f314a449a485183f207bc2bd81e49097169450c48478b4a142a35dc6bb0dbd018e09381250716018a422c3f310a121060a680f087e70fcc493483f863a0da44c3483d88420f8241dc425074e17e429c854b0665206637f84a48ca7069c0d286528ecf051c06c45d392521c5c12c8505018a0c9420243f387e621e22dec5f3019e104c19385bd07e217842ee8259159614122dec5f30dee1bcc0a0868304b2177c28243f3907a099440c85d310a61d9c31486350c662154424884f07e621142de8409086e109441f8847066217d43b2884d0356147c1938adf154e1bcc2ef86830a091d9629889de8b7b0fcc42285d310a618a442a8633109e18d4424883d04ca20642de87670bf2151429d8531107e212c42683330eca27cc42347658be60c0c20c832710862b7a1f9c5d310a618cc4278635109220f413288190ece1d9441d8841085e2b4c2fc8469107e144c29d8531009e212c42685f3035613641f983ff108e033c19385050e42050415b825a87e7099440c85d310a618cc427862910aa20f431a8849085e17e4298884d0be614ec4258ad3107e125c2568847019e104c1f94ae787820f62556cac30cad112621b83b506ae0d7c0138053010e022455684d5089227b2572c20f036d2b8e2f083f0896b10842ce84051496051c1f0844909692b862b5818d12352b7e2f980cf064e27aa56ec1cb12a2096a56dc0a7015a18ea4a5c0bf12950ade15c82b702821a3c0e481cb031e063410d89c30cae2b0c12c4ad9895a10942004ad78d061baa56ac41301dd2b4e219897a95432a8419f4ad185fe2b0622a83de8a37146c193833c943f145450f4aa58a8a285252bc53b09ed294617f84e6932716ac28843f38a4a13640d583270a0a264c1f94a4b880a0ffc0a3809b01b128c61c18322940b0cd4214833292b729144ad84f293fb0f041f549c5818a10024c3c53b09e60dec103c5cd0b8a081c2dc49618a8a285a2e9c26d1072) (ReplayFast.packedGroup 6 0x9fa45dc47111752d163198900968716c42884b4188f612345294b3d91ba17c447d4b3b8c060c6a1a1c3e106860f9259cc48916492cde302831b09ed2cd6093812b0276020c0bb48bb88fa107445d800f002e0bf41ff4b1b9636135a598c0191657005c00d4b2788461352592c017001e00643a0431b86360c64591c36f1643005c00c82fa8e13005c00c800f0e112c1e18c859309f52a161ab85cd0b8a010c4c44a7f8b5614cc2e24a1980321ac22bcc86b0af22a124f7c63311cd27a647285f3105526fe0c181b6937b085417549798b56142a4b4c8fd0be620d23b3c76712d125de44e841311b11d9e2f9876692d320bc2fa88d892c720ac41789f30ecf17c44144147828e10120c8c76707fd01d603a8190811301d4044491580ea2c92461c075164122ee03a8b06916f01d44bb446f80ea11ba007c075001d005e03a8016916701d44de48ad80ea25e200cc0750031224e03a896290bf01d44f7422980ea08a2116c07504590b2603a82c880f301d403c483d80ea2452412c81b0be621a2402c81b0bea218a3f3c8350bea237a3d3c3df00620f823bac477091221d23b9c5fd14e51d4620b84191131199e2fe85ff10e9151e29184e88a6f14ec55c44f1937e13b2205c90711d6109446f43eb8c5a0e7e1ba8902873b1064450439b86260f9a0e0c1c101dd034633380d08733237c41e88d086d723ec2a388f886a700cc18f41e9864e0faa03ac075117501de329825880eb09b442f826500ea18b403b407580ea230a03bc8bb00ee09cc3d34077917607a445b8399073e17142a385310a8a1f9c459889300ee22b45818265104901de45d85f707360e741ff407580ee01d41ce839f0c46181c16c4323833e2742169c3e507c213c40198353063d0a660d58252846708fc3ba41e99176201445b836b14fe07a42b4422f89b20c9c4b4895e83d308bc13681e8845f230c303839d073e188c03b807504ca09b416c41e98c52217a0eec1551255071e12180c704b10646246847b0031040e21b84250661022614c81dd164e071c3b9810303622cdc1178773020606440f48b3106fe163400682990c1607745938b2b16460c8c2b381b1166e2ce40e3819303de062459f89d1042a068c0448273014608cc430881b10d61e742918a1910b614dc4418b3b06b6102c4318865064a0f044e687dd07b108ce0c9819113a2028c14c827303ba2c9c0f7810303622cdc3b981e91662163459f80890312068c10a837f001a182c5958b230646159c0e38b3d119a1ecc1198b1f1432227a119c60f16762d120f4cb370532182c0ee8b2716561d44433419182062ce459b81b10ee62c9c0ee8299032216ec0c981ef03ee2cfc1c4808d168204b20c8c29903ba2c9c3b9819303ee163448041038532004c0ee8b270ee6040c16981e90321089639189050c5221aa0f4c2290b1a07d20c8c1030c0e071c59b82650e462402081c2990026077459382330ee6071c14c801303ba2c9c5a581e913d2258c5a18191044a07dc0818b3496870a6459381dd038e1dcc5a5822f968616341174b438fbe2cb631987f293d307744f481f50b1a2d0a0f4cb4b038e0a6400981dd164e0a143038103044a07a41148b2c969b2c0c44f4b4b83760a640ee8b27032607bc0c48b49840606e24a8c951132d2d1e2b684e08ee7182c3b94b458f92239a5a1c60716592d0605b827a84b7148c2f2818f06161caa129c25b0bb6094a59fc1ef0312080c11e4b3d8c66071a50cc04f08320c0c0e5868712421c3450c4751838e0a64006860b03ba2c9c5958015032607dc3a8863311e12cee21b853706c12ce60ee81b50326062259bcb2703ba004c14c8233846607a2391c6330c4a21c20e3cb2703ba182c14c81c70e4608ba0e3c29903ba2c9c0e381e9832607ba0e3c0130c1607745918b31164a241c11981e9038d2cd61c48128838f21bc46889d1016e071c3db4b338bbe175c12a4b3185320774593822e910710a44414723964a15a2117c19303ed06c60d88722844b004c4f4822f04492cbe47989010ada241a596c7f30c4a1fe2595c195164207da36cc1950b261b62594c7ed043a239a590c57f16412c9e305805f0ee52c962ca858100312c8e0c9893a9643164c00c48ef96422c8c477851d11e12c8e28c852311f12c863f787f30a2a1fc258fcb1f0a46149c44d4b1f91e2149444f472b8ada13ba215c42b08760cc2010c3970cae019c31d872b004208741d4477585821dd2392c0ad0e49289e0538a26963b017c0fa4b1b86f60f9a58cc5cb06fe171a572c333080d2ace23083d0955f15e430a415b82b628e602580ee93cf019c395496d809e208241dc26d10651e062c285771151071e3e488eb1206071c316890a88871a6412b43a38b561f14559800d15ca142a0e3ca390f1a071c45183a308322ae441d84ad084a0dd428987f712060994027821d106a2c5c3c0852b11ea0c0c4f9832506761b4c303868f10a628cc22188148f0323f419985f3035610040628adc838f10dc0e385f887470f2413283a31629071e0e38a6e8887110c212842f04ca28e41d1c835047e09cc3db82af08b6237c41a80cf0bea234419888a30c2e22f444481bb009e2abc5818903136e23f410e85270d3e24a43c08add0c9223d40d288bf06060e8a221c2730f6e09b4437827104ca1fdc221821d12060dd44f3444384da)))) (q (q (ReplayFast.packedGroup 6 0x121c3e8466194c203ba243c28b10222eac42743fd89ea1e842c9857f001d0fe621b894e856b159c4af415182a22932153c40d136901161388a550c2e0f245438045056a2a9441f4045978201143f78a55150e0ad455286010fc60fcc20c8303054e1eec05583f904ca1df423487db0fe208fc39b87eb13161f64152891f0ee50fe60228a55150e0ad415387bb17822a943f187ef084a0fe43f542a7890e0a9c54443f9860610642f48155015629d4376864d01d6033c5db42b5808a18b43f9404594aa0ff44d78a8714aa0ff421b894f154a23bc30083f3056a295421b894f066e22cc2f486fd054a0994316878311f220c426c823f0356266c34d869f0e1a1984324868316720f0417b8a4111b6063453d8325080a13b40e4856707fe0bfc022861509820fe23dec2730f611dfe139879687fb295454383fd0e07185c1e4883f07921c0c37e8591033e247c27c85fd0bfe2dea381c2a50dfb18b440843fd9782295454383fd0dfa24b440185fd0bfe247c00b800f14311bf652a8a870b7618041f986fd05120a1c3de877e8dfb18041f985bb138e1c0c40685fd0bfe22c44a286fc8e0716ec52f8a770e061ef62438615155e28aa381c7030f79271e5e285bb178e271c1328b40938f0c0c20c80ab15562cc4335858b1242271c30a4bc7854a2cc613287fa87fb0ff4316889e87fb2f045e383fd116718b447843fd94aa2a1c5e482870c5a18041f982890fa22044243891f11660ff42ff8b308eff0a1c3bf8703923e17f42ff8702923f120c48f4bc994aa18b430083f314be1f4424382a70c2a17f4515c5ff1455297e15d815501562aac334866b0cda24a4490870d0d6e08cc52f81bd05d52f1e132862d10612f16132882c978309cc5e0480d854a203241fc53b0b0614dc1328b97107e13d25e0ca55150e2f043cb82a50b161854241888697872e5c2128956978309cc31687b296d72c0c47e4a8794aa2e94314837507820fa413987b7117a22243c587f707922a944518419009e0cc4132883505762c0c06788fd0a622e5c47a8a338bd214941818ab7014e02b451985750346143a519c15102b2194c56e821714662dac5434a338ca6195c51981c886eb12e4205837511bd261e1b48986977f067c15189a4977b06744e84a8782a22a1a5ddc7d1175702245d54bb984e61eca5dbc2650fb52ed613282730f312ebe02781ca97572eac4e8819d00362ecc57fcaff00be182c5d74bb388ea12145d7c609002d2e96314862d12052dc6535848308e617f443a4b4b90262ca60ce81930e7507a61e0840d03d12b5e28b8ad694ab18bc474862f038b0714248c2710fd9071631781c50922202a526c1590cad12461528ba4838b18bc474862f0c2e0b8c1e481c5031609944158a4d17361eb40dd880b0c5223ac31688e716e2162c3e68a551652180430a85ff07e6124411f828907160bac0fb86b303a22d2a5d3c19709e9071630b82e3079218bc0e28ba58c5223aa5cfc105166a02821b0c4290a8a0d820e0c69b0cd607041294a4d8c5e0aec415826511d111ee526866a80eb048c23d8075122a077c0fb49a58b0e14ec27d89a503f200b6016831c972320cc527c2610fe9212640988490fa528b62f48ba6944702b45cf40d581aa100a424c089144507165d2862f175a293c5d7827104ca20ac40587ed02aa04341528b290c5a239c5c888e30c022124144823f038a25445164b29842a2ca42c586010bfe17f430a8491176328341c58a0b041b08340c24baf85762ea6132882a949f18bc5d741c588120bac49586b711aa19b43448429038a013c44c4a338d0a1a1c4948725175125ae4f58a4f01d9071607781cd038a031406781ab11aa23944b58899146614945c888e2975f1f344058b7116e52eb631788e8975702cc05e801a968317fc2fe8a2b0f7e2d0430a4ba9958621ca5d3c52516d116262c48614974b2e6c5d1c62f0f592e862ca8a24891b123423d8a24839f01140e74b9f808e03c2349c69304412e7629f84f4973709cc5c189088bc7178c4f5495192a2266a2f1c6c30655174626c85e289df0494093805f0c16123a275c4eb0ba213ba5ccc4d916212e5e19887c4943b06ac50e4b95835608ca4bac19312e92e160cf88129673063c5c2447788ee2ce25c9c1ab13512e464738b8f8a7622da5c6c26310652e2e016831e97130c0c43347c58a561f125c1c273170623a2108c50f0a12060c1084b8384e62e0a3e2cabb0a1e00340c187c4970f06741264b85861613b216fc06b05bd2e0e317886c96df2dbc1264b7596ea233a5c0c1a1032e1cea5bfcaf500660f8a5bec6cb067526d62f489b496f315245bc4b7b801e0c725bcc3b906bd2dde0e88188878f13644794097878e025c1f845e38d06178a421c5e910852dd62f488f296e718b44734b718552162c2fe85ff0c2a123459248438606210a5b7c19703421cca5b6c037007627ac3bb4b6b831a18f25b4c3030e1a24841e589b296cf02c405c873a92b714ac4ad4b65820a02825b1c6030c0a00625b0c57f09f117b648285ed11b52d7e47685ed11a92d76409858d16b715ec43a4023804604ca5acc5930afe21d25abc31109ed2d563cc85f50f551bf6007801700321bf2048c5c50122171a5a9c47d10e927764ee85eb0bde20ba5a8c8710bde206a4edc9db0bde17b44144b4f8a72152c1994b4b8d4a) (ReplayFast.packedGroup 6 0x1e1c45c887506e22532011c35d0dba008c42a82af12dd0fb63018605001e2d8c59542e78962186c11485c8812b12b431182b10b5600fc3d340238dba0ab442282af0c6a18cc0118ba90c06181404a826503d3179c529876310622a9408188210eca1064027882f074e20a43b3826103d2125c15887bf015611ac55582e5927a27ea158c3b1090a2722130c3270de6210c332882d0b0a04ce29d8abe812b09944b1402385ca0b9c31986350dba211415782b305620a2c30186050bce0ab43c388b910ea20cc474890106e209843fa802311ba103c04a87d3015611ac4fd86ed0c9a19fc5118a810265025646e840f07821fd448086050c0621d41d8878911721e1c44288450bce038424289c9092e12c430d844704ba031406d83ed012a1bdc378864d144603bc025804f0c86228431e891711e62a5c4f28b3c888f24043c48209102616341148986804723a4302860310ea0ec41b882af10661e2445c8787110a0acc158828b0bce0ab41ae83e9095a188c2d785ab0f4e0314406807b1282196c3e98701015611ac25380230812106426a84cf114202344f689170a2623cc52086130ad625341e180fd088e19dc08b4a418e9e19fc34788bf0265008e23580ab0ee619ac33c8921023a008c1e8499396b2204a1f6c3c1130a0fb459e8325132527fe10a85c913bb163440949c98c46134c2d7883c930f0a8c58e4941907a121449847a7895a27fc57246dd8bce0d7417186350c0e1e9c476822512122a94452841912820d7431a87a70c0e242447682e3044a2a943058609160206ec1e48297090a27741278987102e28d419086dc930f14dc5cb898692831f5c055846b155619ac49089fb07a2238418189c88f9f1f3c3e34883818a181c07086c11212277412780df12822294441836111fe2d1c4824a35817a2e1a515c6311201287605e81a104992776303896e939314dc47b496f906e0994484494791ba203e13887ea8f4f181c4e4475990261c0e13887d88d831b04381471b9776239a381c6070ff11b0613887368c5f0aa4276462d8b060aa42768ae109cd18a60598afe870f05344d5402d870e00b22c4c31115c5160e22c8a908a730044004873c88ff03dc08b43eb8812108c22180cf11b90d76022862f11d201143168901143a011452041c5833209ea022c045038a0d745698b10804b10cc29f8024838b07141aec3eb008a2a941ae82650b050d7621b847f0bfa17fc045c7a707be0c3c591407d80fa0472012c31306ba0d5c0458053004a259a1f5c3eb0a71160e5438af08a7318a453a4051876a01444b743eb808a2a945d24045808a2eb41f580450a7211fc2c18a351025160e022862d120114e602283eb1456233a25ac5390bf101161388589096a0fac022842112922c44210847f0e35011625a83eb0c2e1b042c18b8f04ca0a941238a4513ba011440346c187d6162425a8b110a6e1c0c57844b58eb2251c2c486c101c2185c40784210efa099425a480f8eb2071631781c5118d1d661f58589128e109430b89db101e1d624a3cb110b120fac2128265150e2bc4407caed15d211fc1ef8249128d1c6e2fe85ff0e3517b621789488b130fac3608601108a17b42c4862d113e203c3178898901f11fc51a88028b1317b42c4880f0c5e202c51a8a738bfa11da407cb110b1317b4132842f08fe247c3168b13149a28d440785fd0bfe0f8453982490b11203e40487fb1606203a51ac2a514692c4e3f988db10621f440278413019e05544eb85a28f9f1f2c3df8b030f9d247e217894a8bdb185c2f6862f16be011446345ed8c2e18b42f689db0eb3011440382a5123e17f43ac45ed8bda01144664b118c5e2dca578c62d119912d619984b495c7161427d4ad7818202d439d43eb87d62902557c6550dbe0eaa544c89911aa20ac58188e494d3033c49486ef14d12a1e31680450bde20c2537c66901d528f62c685cc87d728f4537842107d529be314845b0c521b0451e8265106a29bc53ac62f11d529be45188df160623f45268ba494d32b8c4db4a618f4e2bc252fc2710fe52936217877c828f10840a346dd8762163436e4a3d949a28f42f78a6f0bde099452ac635105529365d28617147a276e13289dd13b610943be4a3d808a18a446845ed8c2e18b42f647ef88e22d4a019c03305f51c6e18d83de8d83185c17187ef0d82233c3da80bb147a2e6c38d8a418c52241a443c4d91622266a360c2730f522e8c13986290f6e10bc23f86c10c2a221c1c283de947b10c45c1403b818202d439e4039807600e428247ef947a17bc3f78a3d0bde2ed251ec0450c52241c515ca550c5a240450eca6916e128662b884e6878f144c29e83c709fd1cde39b8812938f06644e8444388861dca4dacadb02a126a60eb818892c709c43ed43a38746255a20ac41512c508be2f8822e928b17cc4a243a3947a0e8a15bc525056d262e2fa8b1292c717a45b4492792c62772154c2f9124d08be28b822e80eb0aa403a49758bd22ce24a2c519143924b62fa8b9291df11f458d41dd851207721f5c62907d522ce2f88ad68e57179439541e98be207a2028c05116f122c62f889a88f030a544ba447788fe11da2b4c58b0ad111a62c187808207040c234484f870e2e2a41fc5dd07ad203601f80d700f11fbe5c687b48ee7055405580ea8e6f066442489d08dfb2eac4084487851e)) (q (ReplayFast.packedGroup 6 0x11ac2f3888511721e243c3824f0156055401187a70c46031406b85af0ca21dcc03c85e1078619a4335807b01a21a9433c874905d609fc54f861303f6155c223434b88d6179c055815500460d9c1c189ed06b2152429e83250fea23cc1e387210e321ae433f874905d62a7c32d8613042e03f42b5844681a311ac2f380ab02aa1ad406886790e92074e08e83790c25016623580ab02aa085417385cd00b2074c08e80c5139219ea0e9c40706960cca068c46b0bce02ac01186b30d6a1adc35286790cda09fc54f877312420f4c51383c301a2074a173c21505cd0dd62b3858511e60c0c28b8aac85cf0614409413586ba04d4115c68b02b318cc483413586ba1a2c09a413d85d62684555413581c20b8c13d890712021e2441984b9012a008c1ae82e30c0e211409a88dd095a0b9c204841913e6228419783b502b2283c2a4822b027a18143d3862313da04ec4c442e791ba240425686031066211411f87890046181443a830511f60b9c2f98651018a101c20183eb06650c161d885ab0a6a2c6431185c51126290217cc3c1019e1942173c8fb0be612b401185e10486110c19980c507d6100a121c0230bc2101c120c0c50885082624b84e483d717d4534413d827a0b6204ac35d0d1602520c0c4df0a02156c0c04159876a12b459340ff8a6225e204fc1030ec9025604a8265013e1f5404a815911d603fc3e44021843a008c1ae81ab0a3a266c14c891305d2090c12080cb0b36167c025802081ff0b9c04f80950faa0564475841702ba20d445e878b00460be4429823f0306258446f80cf125613944db821b042e070424c849d0d421a9c33889bb014e03fa0c1c853037623ac20b815d07920b8c07083050efa14c42d58765087a18141fb86230c06247428582091152083c58c81b70476060c15181eb0ad207da182c8a3009e20d411f8889117a1e2c01183c911fa25a40d5851f133615d44e588150d3e1a8406580c7042a086c10b8bbf0c9219c432b88f5132a288c0c6863a85f3027c1ae82ca85d3197c17542e7813e116c04a4159906a222445e878b004609c43fb80e3120608740ac8853047e098446f87e7081e033c49584e5136e053424b869b0d3e1a8449086490ce20ad44518a15086e26bc4a78a9b0a2623d447e84550bd2272c07389fa856b0874011804f0a4e2b740bd80ed034e26d2130c7f7106a0f2455c84ad074e144c192844511ea129447e8a211146181420c804f0606180c4ea88a9018a1214248814d1551056614b8815011228d439f8133976618a2071c7f7106a0dd40818aa50eca2dac451409f812a09941738095013e0fa409986350f9a038c0818aa50eca1f3a099c09f012a04cc52a835d004618d409a83948267027c1738095026605640f4c63310610566099835d004612e409a815907e504d62fa85e70269056631986fc8267103c1f485bb02062a943b2876702b21d8c410804f026618143018a5303d2187451e858d0ff504ce0818765105e0c9c1f48767092e12ac4fe86f304c2210c3328a53105a15dc09941598972179c011835d0c0e0be204fc095013e1f2c0ac86350f9905661d3810301c718cc3e8409f85ce025404f815901c605f631a89ee82b318d446a40e38376008c17189610ea2181c4228635105621ec457877b113208fc027815913d223940d580e31336086c10b82e90d361a7c35085750d4e1924338827f132a288c0be89c282b31df429885ab13be18141fb86030c46142c1048b25123a083c0db8b19030608ec151858d1221038e28f81ab009e179c01181cb15ba1a143438689018e24a438b89210d6e266c48982eb0bc209040ac80e307a60f541bb8459060a270c2d0891a813f0b9c04a82b5013e0fb631988da813f025417381bb00460f240708607084a2ae425683a7108a0c942228633106223c411f84a511f2141c31183ed08061214408809f028a036402f80b3151e04aa252c99b1596290a248ca13067511164d78bc306650ad601183c902062a941d38765112e20a446c804f0a3e0e5411f89cb1336085434d869f10121a9c3868649054609fc4ca81d1031626940f882b511ad0e5630383f285f304d442242e7812a099404a844505cd04d620783c107d2033c11f825709ca262c34d86a1072a0be435389210da209fc1408b6d0269111622282710c6a1fb44b1827106ba008c0818aa50eca1f8c3f88adf0dee05044db823f0d820fca158c271128e0ac43f642e7812a0b9c222c63314bd0b9e407863509220ac608183a6812b241c04a87890fa618d431988e912020ac416a885f0c3e1112158c9010f12181430188750562204c1d8858d05cd11163c4883d1262250423a817f8c0621d204ac907012a103c1e0802306ba179c31a88b9110a1e1c4198607108a08fc27289b713161a6c3538921050209fc09ac445026a15740bf84a50dfe2b6c37d4095920e18d447486050c06025430e861f0c661e243e988751202277451eca3d0762224c2e440958c660252520c38909a528f62428a82942f241c4f2c63511d1272633687728cb70554055811680470d7432d8023130f1a2c485496f8a96285a0e2c1c504991cc639885c2901b2aac410465b8cb61b761ae868a8cb7008c32d82af14e1196e01184a68c371f2447544a78bf6181c4294237876608dc51e40958c06181448088dd0fa6025443a4447910a) (q (ReplayFast.packedGroup 6 0x237420e89f2803f0d7402c801f00462154145898680470d7402c801f00461f5c14782ca80470d74345805906ba2424086801f050e008c1e482e301c2242c2f38271102e1fe40448a350df202cc551810502662e7c13283230316182447684ef08aa20dc47b815d082e182c0508b0102760e0c1be817701be021c06b8905043a220a06bc0c5082e179c48483611106229451681c081a30a3c14587c0812b117c22b83cd0c5d016636e8095120e099404a890700b2240c3c58889117a007c01188350c0e2114144823f0faa09c43fb80d111be1f9c1e0840f019e26dc34f86a10c9219c406b88a30c3626bc1fc88f511fa17a444340d7809e0ad407740d18046098430d409580b2007c145884501a202543e4801f051e18cc38d40d1803e18cc2434095901618dc408405981a2241c132809501a223ac483801f00b21fdc06b85e9004620d43038845051208fc3ea818312c2237c3f383c1136e1a8436883d9064a1d9444388fc81c716644a24095803e0164068809481af034447a89070a7624d440a40d1803e0a2c58a4095920e0994071405984e2241c147828b0e6e211200fc35d003e01644c3801f05c6089202cc35d003e2424132835d003e01644768635130d01661ae801f106e2234460878f00460f2455289db0206229413884190ff2013c02c88e10782033c58188ff0a622f0c51988f680b30d7455288a5009e1064081888d0f2223043c78023084a2ae429b877d0a2623dc47f8303056e06ac36987150e42205c19f895f128a0e842b385990b9208541148add095e2712010c17b039606a4562401f803e0994010813d0042034433a805906ba007c04a815500460f24070877d087a1d9419283471406085417586b301ae18d4345883503d6237a06bc82b03d62352068c0590042007c04a80d703ca034451080e503e618dc44f41f38c6e1fcc52d88f10a5625c440841e581ae016400f809505c614c43be80ff0b56258413886050eca17ec303860307ee18d445181f31152188c43c8b19041e247411d40d780b2008400f809503ca288413880d683cb0fa402c8021003e02540aa80230a6216ac4b082b10c0a226455586030cda2c9435b89bd1631016602c8021027b0d7434580e481af22643f680d711cd03960be861a81ab0b9438340598042016400f809504e21b74072813d01aa20aa09ec0ab004604f431a88df0fee033c3838699053104f633a88eb05f2235202cc35d0d160344010801f12c21d4404a80e5027a01640f2863503e72b3c3fb41e5815621ec457877b11d620ac47187ed08d60c0c15b86ed07a104f644c863511450396472805b8c6a23f202cc01f0a7603444b0833300421d4404a805b00b2035631a883480b3007c29d802112c21d4404a80ab02aa008c2f9863500b21fdc2348673009e147c0d5866905d224a438b82150e52244a02dc0ab11d61fb42358aab0cd6202c49089b11569016601184b300b2101c2ea824080b312cc1218407148e031402c4021803e016c204841900420fe43be889f0bf618cc4514021803e09941ae868b012a055402d840f003e10640f284090bf204f401080230792039431988f901aa1fca09ec54b169e04f20f2c103154a04f61d38896826b19ac490811d8156179c575405b80b6099400f40d782aa008c06b4021804620a43bb887711b623643f5821d05d61acc35b89290e2e1a2401040d7843a04f2068c271003d016e36e801f012a0554011805b04e2034406b80e51206285410e813d1145035e01180950156007c02d827101a20f24235863310620be446d83a701aa111447c88f107f2227c555830308f5035641883a70c0e0c94222884511e208fc25240d18fe618cc3fb405b897202ac04f8103154a09c41d380e30bce11ac02d80d1078227ec32886ed019e193440640d18156008c41488d9112e2aac334866b125224844e0899a80b7258c17c82b080b324f43b9401f86ba007c3458a16803f0d7411586dd1202221445c8787012a02ac0aa8023120e179c235805911ba0f0420789fb0ca21b9437680cd0d4a1ae4326867f05d603c408e807f003e181c4c1884506f218fc02d82450c9e09fc0fd865480b304d404a810d05c60384256860301a2176c2eb86070c0a016443a840908320ec426a84cf08060ffc450838b07120e0c06b832f150a05cc1a6807b00da0234505859901aa211447d890708d6179c055815500460d9c1b88389070627b41ac85130a9214f419287f511e6079417586b30d6a1a9438b86790e9209fc1408503153e184c2ab80fd03fa111a0f2c845120e11ac442878701560554086802305c60b9c1558b2903e607440f2827f02f21aa4355870f0c9625d431f40d1826a12b43018907012a043417180e10c0e1814422887507620164204841909aa133c20183ff11420e241c180d7065e2a140b988fb069a01ec0468a0b0b320d2a02cc135095a180c30288750762181c42283e9012a241c23585e7110a22e43c48787049e02ac0aa802300b216ac311885f13fe01ec0684059826a180c30288750c0e21141f48095120e11ac2f3888511721e243c3824f01560554086802305c60ddc42f861d00f627e4155805901a30bac35a80d11242270202cc095026a0ddc30e82d511f612b4301860510ea0ec4303846b042a01645058375141e22821bbc607108a1814256860307d2) (ReplayFast.packedGroup 6 0x4042f485e710ce21bc5c7815d048e118c05589b10481081e40d82730f3a216c430804f0a3e06ac018866b0d0e26640e487c30403062c58687fe820317e4132881b04e61e740f6885b1606218c2128865033221840d68101081200c443589210402057423180ab14b60f4443382ff171e091c120415d8f8629e4246815c84031d24490886510361e7443084fd104a21bc2308a270c26189c2b38871041e081c2c182011711083e1b886051449081e4908461040e147c0d5876910ba215c26f820f0ad6155443385010ffe267c39082a30c9a26643e1420f923615cc0c68a2c840f02b440f420192422af42c141ed835a099440d81ab09fa2094139879d0bf210cc21b842910c2219443180cf09fa21ac0f6886f0bf629f42ff8579075e081a0f6c3c10bce189c43886050c0e289441c8917047e219c5cc8258835b099440d81ab04e61e742fc886b0bfa180c30485610ac621bc43888390b8e08cc10a869f0c9204ac42d84370c4e2192095c51f175d041e331814104b1040614380310ffe25cc27e820110ce099440d82730f3a17e4502886b049a0674399820f0202182c3048607144a163410383b1075e0dec1be886510b60f945cf886114b61f0a080c86f0316146414384fd10720a343e18101025628942258106825708fc30185610ac621c42e382c1042a2542083ca250c0a041c050812b024e2cd40f684cd040d04060dd876b06ce0da411b858d00be183402981ad0256040411480790b5e2c620d6c45509160df4242838310c21714432835b035a216c20a8718841f21ac2fd858b02ba29f42fe837d040d08061438031133e1ffa0d6c5990b562514434403190d600c442d85450bf200c442d843310c210a443183c1086e219421d879d081221ac2a280a304ca206c40280cf035a219c1008249171e21bc4e686ed0c9a12ec0754201878226142e786f102ae24844e6886f14f222da0d6c03110b610a4431843b0f3a21ac132881b019e20142198861078210dc43284090146217442b85e901aa1b9437689290dde1c5c326874507b203b424d849d10e209c43ef8035064a05de3b28868806b06ac14c894504b2080401a40d58782291c4e689fb10de115453c815c806321ac06a88670a7600c42fc886702ee21aa018c86b01aa219c29d83370062092c3d040d584ca0cdc051820f10c60cc41158861035a09cc3ce881b01aa21944358b0310d214c43be89df07b621c4124815d0477189c437420f84e61e7427180d510ca0cdc43582710fbe08844308a5b15e6083a110c1470842281a107c2710fbe09cc3ce80d510ca028c10789b308aa11840ae886e841f0c0c027852508361bb4375864d0cca2a9c25e833e81ab09cc435810301aa218c212826514950356107886101aa219c0518242841f099406a886b085e040c19b881b028e083c43140d590d603542f68860841f09c411040d584e20f24435853710c6040c19b87df04e609943ce881b0f8a083a018c86b005e00c406a886704761ffa121c2650455035606a886501822184132886b04e62a9442d8103014608ac4318425149508ae139879d1036106418185e90782033c55b804f035b09c43ef40d5806200bc05181ad10de090413980c1017a1e7443087c30bd2118c132881b04560354431422b84e61e74435896104550906435886712fe14ec27d41ad835a030443041ad835a1ffa11dc53b141106b6018886b017a1f0c11d886704ca09cc3ce886b103609c43ef8a5b10b604d44b08862826b04d40d6422b84e208ac42d423b8a762ad2115ca5b0fbd089614b87c282ef05dc1ee8a5684431f7c3ce8aa50efa216c107cb0310d107f60c589d10ffd07ce10f82191299079643c87fe839f2c0c46241c1847e1ab40a0825504fe06be0d18b7681cb099c07241ad81561c1a0d0c35d11a6007c3dc4199886a10843ce8b0310c5060e30a85ff122905ee210833082ef00bc05a873303261ffa0aec6150bfe15e206dc2af0d2d023e4c7819703420bf2043c13b01b501661cb89e70751014620e84ad1296014430188ba80a31074256840300a2133c09d805880ff17ec011c177010e1fdc04780230c6a1fb403f891f0f7501fe0478023010e1fdc303884505161f6c157815d0fd608fc4db86350fda10bc34d86a7050209fc3508671019e1d6c3f2815503ba03e40fd86330fe61a4c4bd807f15aa1f8a0aec15d02ef0994011415d811e008c04387f701c2035c596413d947e1b22099c57f09e90396210896f096a17e41998541028d023e00f87e9010f09c4011ca4f0045014620e8a1a804717ec0118b45120d008e48387590fea023c479802313ca1d643fa801f119e08c4043810d05c6038407283b5085a280450187ef066a0142072c7590fea007c4678231010e05540cc88dd10662284198813301ca277c47d40e58826033c193851701ca16f433481a3039e03ba099c4130eb21fd400f88cf010e05540cc85bb019e22143c385130a6a0dac2de8327035e06b4072866901d603bc05180a9014a01344e8863d108a1a5411081dc811f007c4678199011d008e01187f4811f18143018b59063613e2011c907003e2d1401189e4810f066449d87d280b3023c0b9402387d2233c0118059010e0cca072cb1703d5035e569842112921df41998146810f1e2425686050c060c1443a4059941e180c3f74023919e))))) (q (q (q (ReplayFast.packedGroup 6 0x9540088013001200f4358806f0f122b4c158403d8022004c0048789007a0d7412a403d8022004c004803d003601bc01f871d0dea07b43c480430df201a41ed403d8012004c008803d0e820914318873e84ab09b4399424580260044004803d0e82023e3158922807f1e24021803f08421012037c0110012004c13082b50e7900f63c480130012004413382ab00790106581871c807b1e2413680090026004437a80410d6200f4037801a807b0ed401e406f8012004c008873306ba18cc491873e80d32c0c139873c8083004c00880090e66023c00d833700de01a41df835d0df2095438e804300820a5c21c836f0956133c12286330e7d023e009801100121ccc1ae86f904aa1c743c4829707b10146047805088bf25e402840ff81fe014222dc4fd151111664a78050842308440284457972e0142228c95b00a1111e3e28050888b13f459e444389fa249a21eca7f00a110e65a18050886b13f4412442989fa2d220d8c1b100a1105643c805087f7277c02843f98b6e01421fbc84b00a10fae43f805087b71d9402843d98efa01421eacabb00a10f4e5338050879b2a2c02843c7948a01421d3c9b900a10e8e4ce8050872f255c02841b3836601420dac1b500a10cbe1978050872b16b402843918b6601421c5c5b100a10e162d28050870313f42a643798a0e01421bbc52b00a10dd6297805086d713f42a743618a5a01421acc53300a106e627e81b8869b13f42da434b8a22014219ac50d00a10cce2858050861f143c02843098a120142182c5ab00a10be627e833485d313f42dc42e789fa0cca172c52900a10b2e2988050858713f42a84261802600440048743003e0982038c38507120f7a037c01300220024038873300de0ac63c2835d0df217ec319878c84c301c43b5406f8f1201bc3c8835d04c101be037807184da1e22037c78900260024008873300de1dc456983af007a1d0c21d801f0a7101be009801100121ccc021878903da093c155876500a21d74038806f00d20ac415ac2730f110ac629c8b03003e1de406b895c855709c43c4403d8f12010c01e854506bd0a5e3c481ed160609cc3ab4267885e1d0c21c8539003e0986136876a84ab1e24021803f15b10916239848306dd090e08a80ee84830e041df4207833e2d820f6c76304ca1e220f2c7b30fe6236c5a6883080b702740a1405180a20904434835d0c0e23fa028c8fb04e6213412288fd048221a4121835d11fe23ec103882f055e08fc3d881e500b62394217805111b226dc06786a10ce218cc47c8ad3113a25dc02780ef01da053405188ef03d9016e120886900b60916120886906ba17ec47f4243919623ec1208869003e1ef2120c26d11f5026607d8098847708640e5423782a628e2115c0cb029e03aa107c0f90501081e13288fa840315b455641ed8c0a180c38441e580fe1ec20d6c8c309f106662f2856d0a42139a0bbc7490c250576018886c828711440a1410794d617f43ba4103864e129204dc09b01b903ce079809b1599040618a830f1641035600f80e100fe234c470890901ca1fe204fc21f0395025626c81ab020d00c6435803104e21f7c13982650f3a206c06a885b009e066404a88610442218c198817708262c0c43888690a6226345268865013e20e43ff85310422274204fc0cf0b46189c350886f0ce205740ab80ee812b09cc3ce82710fbe02540cc886704ca09c43ef82730f3a035442d8419009e206c018886b0206027c4348825020206ac58185f710c606b40c581fd0ffe2c3441c87c3047e02ac3fe80c5080906b626c83030bd214942788994813f21ac081826504e21f7c139879d01aa216c0cc88670606106440d80310ed2217442b8531013e263455c887110c608ac05580ad014e1f0c0ae886f035a20e414b8211049906b606783c10bd208fc16085a31316139434d84db09ba127c490891b08ce0f3a0ccc2710fbe21ac29d810103ca21a20bbc85b10361f7c4318331160605da0adc5811741035643585450bf210cc4308437012b21943ff826501aa080406a881b006221ac3b4885d0a7614c4433886914b61f0c04a818b161902560278417132a025434340d590d6216c2a2810110d2099406a887910cd0356435885b0a8a07b449085f90852218c1e085e9148e1f0c0808869082e038425c83c900621da442e88571036201406781ad0dee1bbc06a82a30c9a050438280ad014e25cc0ad8a350e6601dc41c8609020a2e7c0ae84ef08aa05341e78309040e09641298ac305860662103c0a7015a105c0d2865315b612743708391097d01de11f856f00ed0806139879d03da17e420480310ed22174103886714b61f0c10080958a4a1c942f4870d12420252103c10110d207944354095945a28ec053809483db040443485f9081200c4435869b0de219ac3658265103607b44388b51035a218c214885b009e26643e1820f107208cc0d18847040d083e0dd8409052e0934108832507f627c45b28b6f10cd081e0ae823a83db040443486f104ca206c34383c90bf221ac3b2832515ce218c214885b009e17e4214885b020221a443585ab0376180c3028979144a068c58c8215040626fc1d188670a4a072a0d6c81b019e27ac3a283250936277c43841998c0e21c2080c5f904ca206c139879d03da216c5818863084a21940cc8861035a102443582071242) (ReplayFast.packedGroup 6 0x8fc16081ab111504865c280dd92460d742ff85fd01ba09a44368a250a82269a06ec0dd0bfe048414f826d0afa255433341218c022114491835d0bfe17f44368a250fbe206c01882730b1e1e7427c84f5078e0c441c1851303562e5442d869f009e192430a81cb054a0b1206ec923017b0d7412f8120805f248c2ff85fd063600bc27c858f06ba2894136857c805f17f42ff831b005e02f424483e5032e02d40c840bd8bfa17fc0cf86da805f17fc2fe802f001e12241f2408d8bfe17f42c785910db502261ae8a2480eb02dc2548187095e02cc05e873303260a8c03a886f02ba21ac31882a3016602f43998193011a03740ae8123028602240ef820303e1022604482a3003211bc02f815a828702242b08019071a0dfc0948143090d056e532810b0251048e091842d144a077c2b081f6811b037405980bd0e66064c151818302ba21ac046815b047b18c44374183823e02cc05e873303260a8c0c1412184ca21b206ec0b3017a1ccc0c982a301ba047c090818382c605b402081d705b601e40f741218242060c16e40dd81ba02cc05e873303260a8c11e807505bb21bc4368631006108f60ae886b10c611f423a80b3017a1ccc15186050e46060c205848481bb0d9c05980bd0e66064c15180dd0bfe08f4437858710d618c423a82db08a6113c094805d090e12144368341077d0b6e08f816302da01040eb8b3e81bb21b405980bd0e66022441c8867096221bc2f483c107d20db41b387df032602dc3ce82a3021a028c1328031103603742dd823f019e165c04a844b011a114c094805d05b6113c0a58041036626a216dc839103608fc1e082ad05b626dc30b869b0d02248454e408d823e07e404681f6847b0f2411e84f882bb16ec0ae423d863a2e74436420385ba077c10181f700ba08f2258c0b3017a1ccc0c982a300eb01d40c1408d94ca023425a44af830e09c44364187816e12a400f835d0f7212c40c380b7003e02f4059873d06ba1ee431987b30b1a2d8a0c3c0b7003e12bc00f80b7030e1ed225ac1d70081061e05e80b3016e007c39e819306ba1ee41518265030e12c62fd87b6830f007c044879b0f321e541ae87b9030e12d40fb4187851608fc15781d1030e12c225ac05f16c512c613f86a90d3a266c31980ff0f6512be13887b489531e5c00f87fe893f10c421383fe893b127445c43b7876e05c40124357865e108c1ab449d893a229c13682730951127624f88bd095e22e431a849c895f12c445c836f096a12bc13283d904e21f942a282731122208c3d28221160622aa25ac5f911710fde1da836508fa0cbc1fb800906ad12c625888b906de252445c44b3876210bc24144af916a127c25788bc896322d424f88bd117212be136863310b912b61ae8922893f17ec24f88c089570ed42e644a990ba007c3d2449f91720d7424ec26d10b90606020806f072a172a002c005030112662f2862c806b17cc01a40958be60252249c5f3110d05de2f28176888717cc221408b86ca022a220c4b9088105d625c8174891f12e4249448d8972123a1dec4b90779009626a8024890f134c012448589a20092241c4cf0049120626b802482e305c4012416382c600920b2c1650049059e0b3802488fb12a4012447588ea0092239c473004911c62388024883b10740124427884e0092211c423004911ee262802488ef132c012446989920092231c4cd00490eee1dd802488b7131c01243b7876e00921dac3b5004911262618024887b1304012443b895e009221cc4b1004910de2558024886312b401243b187620092217c47d004910b62428024884b120c01243ad875a0092202c481004905a60b4802482db05b401243d7886200921d7c42500490dbe217802482df05bc0124365885a0092045c5fd0bfe022a1a3c32f061d0d0621b802485f7204c408880715a6200a0bdc3eb02f617e217cc34706820f8a164c5c906f60b4a15ac3af08790ac60608bbc8557104c28d427986060f5c2ee8198804b009447442758a7a259a116c203137d05f6172845e804b009413c4147878217444964025804a231c00f82aa804b0ac40be802501c209b443282970fda09d411682e704ca051c22d427584da2be413a417d84ea0ad4136886507b205f215ac4330bee1084198827504da21941ae88ed07f605f2012c025056a1084219833106ee0c24136826504e22194108835d078e23b42af8b36856b0094219842104ca09c422d87ec804b0094158c8ed06ba0aae1368864804b00941cb405180a202d4585402584da219407082970fda0aac17c802504ca116a155c2b105ce099415542b18a7e0c4c1f1824b09ed0aae2ce8a4b09662cec1f14297837601fa13ac27510ca0d7449188ea84f309cc3d6427584da23a2045c4770115099e07880ed02a6270a130c3a50725095621d8458848b0c442df422d95a6239a080c1bb04ea09e443587b306ba01fc482400980120402019c009006508a60048a6083db002445641b780120bea0c8c00906c901e6004822880df0024116406980122642021c009059101060048078807f080c0db403d88660f8a011c41f07fd006e1ae86f9003617ec39f401b8c1e0d7437c802303760d7437c873b003e1d0c07082fd0c6a18cc3a0801b08920994358873901c20bf406b804107b5004e0c884048023125c30c400985561e2400980090022)) (q (ReplayFast.packedGroup 6 0xd0c31385cd085e11c45ad400d81fe06ac28981c302fa23cc29189010a4a22841998221034a069c0d18b2912122114160835d10da003439d8189068e075c13388dc86e70f0406789b7081e2002133c84512120d74436829b046a093c126826b01461ed40678859081210441da81cf004a0bc40a482e0801b211411f829b046a003413587b504ce23741978335049a0e54014885084cf26dc3508671003a00344428a35049a1f4c0518ad704ce103c4674333844224241ae886d0666189c30089068667182411a83b50b9a1634305887485fb0e1443a424588e6109443a417d81fe24240be8245053b189448042458a2605420bec02f120d03fe07f829c82f7091411040ff835603fc0d18513061e0ccc17e817d072e05ec0c3842b003e18dc3d9433382460e5a0cac19504410bf614e826d05fa06ac28981a3061e00c4293885b08b218c409142fd84da17ec43742f58032003c00b82fc833f067c110429d835603fc28981a3066605f4480852711420e2c302887507a609562c9822081ff06ac28981a306e6148c07f845f120103fe0d181ab0a260dcc291852501fe117c14e825500610a7629182e30fc1095617a8255053903fe07f889e86e706ac0d188f305ea0dcc46482550f5e007c136886686e703fc58f42f587d6131458f4299803e1eba0cec49907e9054649a8220813f067411040378356148c129804b09b2031c01b85e50ada29ec273815b0c7208642cf86df0256170c31883728073007c0c340358bca08842b6852309b217cc0d587170a0a0bd44878a1f007224a421088e1013e033c01a8259053208fc422815d09c2072c0c5818f04da1a344e88ac310e219c4051815101d110860d589290be610842608258884324a4210899b098308fc58a4421819e17942b681ab0e2e148c26c85f30a0a0bd448780391252071c27181bb0b761304270818f031a191421086c70d0e0ca438683370c620e042fc895f06de061a260c21d04da218a25ec5f30ba5089e113822089770a6c11043cd956a088203fc07f0f290dde139879c863b25b43ed42a9847e0b0413f413d827a27c2153c2c1172a250c30c421186ee08420ccc52508320c0c490870d0e4a06620d4c04f0a4a10641818aa1067e1b2c490870d0e4a0bea0ccc2fb079d060e18183c112421c3415383cf0b06066405680a708ce0aa2010c04f0a3e06340c7831d004206a41e64021819218f40668183042e0082254c235044109860278521083227c4130833e893b0a4c110442184a2012c129815a828f17cc0a343f9854208821d3c41d07fd06d60da83a709390c5618a80c107c50f1620e83e081bb0d9406e435387ca1d7c1a9824c85f717741e28a1908a50a5e20e83de84230c241fc82110abe0f1a110c4bb01c2088426084a88443204c3818807097608844048813052e204426087ff06ba205c17d84bd098908864098297102212ec0708961084225241328220852f130c40a8631052d1316165817b07f5130e26184c184da204a22bc1bb07d20cdc581839706de115a14bc81304da12ec07088130ffe12a41ae8297100e205c3ec836f0bf2131440882fb0596151426044c58986205431987fe898712b43ff44c185ce114440484bd96062cc225dc77f10250a5e1ae8297102d12e61a08458896b09a43fa44b187421cc2257ca770fa912ae22f830506b21276198834a8933080c40c446f8bbe0a021afc0fb0cb10c2e26c851715f50ae620e835e853b1ecc00f88cc85230d941da8480844b0ed42e2419183220a441124191853a20e208dc0b50182064208cc923121502be057830b107e25d2073c11b023202a4073814f06c60722129c18f145d032e1bb8332813f032c12982b9161d012e025809e88a310c41d783fe880310c420043f782460d0422343f389e60dec2e243cd93a622c21b3c0fb01fa113a122c19f0799038e34180e30b91061e4678245119e0d7446985fb11a218cc31a88cd04e21fa413982650f52209c1b385f90246061c1fd43678bee1514165889505ce2c0c462835f88620ffa106c20d03e90d5e1b3836d0b2d0c362118482858b24a438b8938847301e42e441cf82ce05c4020418786820ebc0c34197877617220c3c1cf112906062a484aa82470d041d78330811311cc2128088804f0ed41ac8423065e04841ab848106be27dc013412182e2059c0c040dd88e22432011c32f00460d641fb408d82e208e41784045861a1afc0c34033885e11c4529402f81ba066c0908923008a21f406e81970066067c0908923008a02340c5802f0bf611bc24c803104e6216c2dd82c50a4e1e74027841902460ddc22884f3064a0bfc19d86c50da5048e0908923008a03740cb80330932216c0188527033e0b1430083f30316048c524449984da0482237c12112460114017824584da2182019c121011a03742ff85fd0a7e0914279801700650916090808d0489099e24e826683e712740f94035893a00d203bc49d00ed001624e8004804312740104453893a1262227c49d1235102e24e8aae82a312740a843bf893a1a4a154c49d05510ade24e82b6871b127457e4363893a194a18ec49d1589057e24e815e85bb127443942db893a15ca163c49d06c50a7e24e86408407127436a41df893a191a033c49d00cd061e24e86d683071274321415d893a0b1a0adc49d1385050e1d884808247) (q (ReplayFast.packedGroup 6 0x181c48e8145085e05cc242407584da0ddc13887df00920fac42d804f06de08843e182651036215c2fc8513019e104c03a86690cee1a14077823701da0454089810f0222028c052809701cd01d6044804907d60fa4198826d10b60ddc20982651036033c2fa803106de0e5c433856d04e21f7c02782210f861da442b86170bf2144c49486a50dde01d438a87350152028c12580c1016a03b4399866b0cde1924056818f0c0e211411f828d04b2068c0de8189069607442cc82830b8603ec1d2807682630a345608612815b15b42f28a7b0bea1cac2a38a6d039a0c1c18085df0bba086410f825707de128409b863d06be0572054c71510ce00c404b872b05fe0f8a04bc18b049901d6132881b04e21f7c42b83770c9a19fc34780ef046e03b408a8113021e044405180a9014a039c0fe8077108901261368265103609c43ef837706de012443389ad0096216c22b8862809309b4132881b04e21f7c1bb80310112012438580358e2e00d405688628093136413680310ada1794044836f0bf2144c27382ff07c6030405a873307be10bc5b1403587d200d201bc27304e209941368049003e00c443787df1036025c01b88631606216c1a089ad02fa04c408e87c300ea09340c58aef006a1c2a098c0350dc900de138826d003e1f7c132881b012e215c01882730112012c01b817c80970ebc04489ad05ce114201bc51d035617cc05687210e321c5c0a0868f0e5e071c386804b04a600dc03b8b14815b290c1928450812f179c136801f006216ec132881b04e21f7c3b48857079209cc04484b9001a216c58f817d0832013c2b6809710c610c41d780ad0f8611ac05581a903320e843358387004902b6138826d0fbe00c40448075049a062c4c0871308a21b3c19289f0814f0c0c02784190bce1a1c34689210e1a066439286710b0629ec54a84670422113a04bc303009e10642f3801f0782033c0c18ab70de219ac34386cb0156029c056874501de0cfc09883a502be0d8c11d4049879209cc138826504da02243ce87550f3e1e543db87990342051c20483af0682048c3d58b550f460c2c0be804907b60b2a024c525060606ac4968327045e22cc38c813d108615c404b89210e1a0124229430b84e61edc136879d0c660d6c11a414784e61edc136879d0792051c3d789490595051e04482730f6e179c132879904e21e541e4830b046a25ec1ec82e70f46181c422823f028e11443d5430b84e609b4319879c834309cc3db82650f3209c43ca826d0f3a0f24044818b033e05f40d08299059718cc11a429992f60f643d1830b0e1624a406d8b148343062c13987b704ca1e64138879507920ebc1a081230bee1eac3d18633046a0fec496892f061505f614c88668233007c4318af70f85022e067885881130994138827304da02241ae81a10ff20dbc2fc808b114a0b2c0be872302310b2e3dc88370596035c58188e0811702241ae8273034209b4569817d0e46022c485408984da21c401880890c4a21ba044c1910e9617f404443f1885e2892130c30304c10cd619a84f48443101405f836f07c1066e0cd8220802b005411043d3976208821e5c9c7044108e611c8220841b083411043a395260882158c2b1044106c60d8822087171054110438592e608820e2c1c5044104ce099822086e70ff4110435b926608821a3cb0704410c8e19182208687267c110433591860882199c6d904410be6508822085bf214411041ed83da0882152ca0d04410a8e3b6822080f301e411042a192ca088202ec05d0441076e0ed822083af075c11041e783ce08820f0c1e1044106160c2822083ef07dc11041f583ea088202fc05f044107c60f8822083f307e4110429b8af6088214ac58d0441064e0c98220846308c411042938546088213bc26d1201099e14a8220846b2404466826d10d6007c5dc422388c2248438683cb1565084605389e0840f1e0411041ef9532184a080c101120107660ec822083c707bc11041c390c2218c20e8431080506b60d6822080cf019c111419b8b2a0a8411a8bb1146d06461528220801b0994006415183362d5a090c58507e504164fc822081ff159c0cf84f88197081c11040638b0e0882029c93f044101460678adb0bc5005611a829305e100361fb83968017014c00680e1001603fc2898015006205f41ae81a100a2149456988a480a305f40a88120802b003407081ab001603fc0e181a3049e06ec2dd85230a4e04840658211064a099c2f7835d10b60e8c43180cf00a221841e0840f12d60fc405180ab0dee1f0c326814101de168c0a6883903220c8c5b78a1d002a04140f18063050a01b416f426790e2229402881a082fb24141ae8030824323dc1ae886680a310cc028400d8242002c0be835d001a1ecc13b8030801b05f40d5800b049e148c133862b04ee1ebc006839684cf05f41ae8377001505f600580ff1609048600580ff0b76014c018835d1609014e136800a801b06ec091834106de111c3d185250f5d002e0be88f30a46240407f890906ba21b411085251142144c0d581a303760ccc006826b0f6a002c1a388dc8017002c4848845058208fc1ae886d053608d42f7824f01c226dc34e875304ce0cd42cc8619092e126c1da8121004a0bc424383650d5e28c4029835a84cf0d74436829b046a17bc1928373119e041c05a890705f2) (ReplayFast.packedGroup 6 0x180c302887481630d0c131883304d621b44ac819b108a036c34d86a7055e08fc13780b7017202c40578289028e074413f41a19246241a0a3c19f028e10a40dc806d0541066e13580f10303181c0604007847e11bc14182bd000d05f61ae80c1120e0a3c23585e51066211411f82af12fa057c182860516c62d741d882b50472228421c816506060094204842707a2237437685f50381057e24984a507820c940af416f832225f20afc49f11b904b609680ae828f2e040a3415d88ea10b443a414783121cea09ec42308fa009209bc313079904c612f883282470034450852511e5046e23c80ae81b309fc14081d501fa036208cc47107c1045600685cd0b920dac1ca40f388fa0c3206fc13b01e60f1406f4113839e11dc2d44111801a21b2083c01f10d9040e00680f186ba21b205fc0bf015d03b620f8b0a80d30c4c06e806881cf00343fa40d9858e1a4206bc6ed079d034620280ae819b1c34490846104460f3c0c782fa819305bc057407f8c0201fa060c00d121102be00687d2815b073c00a403b879606c400dc0bb016a030400d803a81530ec411c408f84620602044c24b07c50206149805f025901fe03f81870dba17f4006886d0336199a03fc191001a041a03ac70d12421c94108845280d306540d640658902121c23e843e80b302041d5404d816a0d0a025c1d903e100f602683be806f1f743a240338ae2119c309403183fe0162010c51f1101005e00c8016801b09b40068021006208f40068021011e00c2010c021030e003431a801f04e61b743db4021806617ec010800d04da08f40184033804200cc0c8826d0e9609b40198021091229f2019c26d004200c4391886e804300341ae8021095a2c22010c5fb04e60084006827104ca01fc01980d715a600da019c7c90019005e00b800f006500de31a8835015a1eda01ac5e509d900ce00d873c8043003431a835d001a131431b892312050036044826d006e099c0c8884504e600341e4836f04ca09c41248605006a01fc01083eb07b20e5c019803d106a1edc481821d03ba0e642178603001e2bd201ec1e9047e0abc31987b3113e0554027803d07da033c20989d8807b0f14301842f145100ce14984af0c662a3a010c089001a09c4139826d006e0a1c1498267108a092401a826506de00843df84af00ea18cc01e89490fa10086044800d04e209cc1368037050e06441338845049200d403f826506de008441a87b702aa0332010c089001a09c4139826d006e0a1c1498267108a092401a807f0c2e0dbc2fc851304ca012c01e80750f321d8440e882d03d205542f285bb15a6208418e802105fe0f9c301803280430c9c20984d90be20cec2488a5d0d921b2c064818d031e008438b870d0c76019427f87270ab20ea2025c36f129226b417382b9015101263a4870d0bca13642b68a51026100d61b786050c060fc41f0400d806e099c422829303220a1c1368089030e0124018837710de1f0c23580ab009617e4132851304e2206c3ef823f006a12e4006885b10ce10641818200806b206c2f38031086a01a44d688670ada184c01a874680d306ac173885b0832013c58187fd10c60314200404b84da01241bb8187006e0a4c3e1819110de00c41438409075e0d0408c886310b6159c2b6811d10ce1bac2e0819f078e09c433282ab009e1f7a024c089030e09cc00f826d006e0a1c0c88267108a0a4c3c98049075e1eac1e0812306821edc2f3860504ca09c412385f700fe1e641b9823f055e05f4319849307b608d2024c273030e007c1328799055e08fc138807f0f6e11ac2f3879f0eaa17e4289804901b618cc34d82350d4e248438687490a760a04309817d0ae215ac14c80af031a0d9a024c187003e1edc1ec82ca806f022430b892304e609c41328089006e061c1b78221009201fc302804b106a1edc3ea81550c06129c4548289085e01c4563811b019a0f7c125833307d6213c1bd81f703f2120424181d700d1033615780db12521acc175821d12060e7c56980ad91be2c0c451404b81122c54025808904e209cc024807f006e061c110836f04ca02b41f583d903d208fc1578633113e1ecc3e8804f0826033c4db815513ad02b60248633009209cc132808904e200dc0c3836f0442012c03a87990f7e05542fc8513106214ec5698821063a104c19380ad049a028c07886030cde00cc332895307bd02b61258b7e812f0334180840a80eb0a2c1f4807f0bf208fc157863301b61a6c34f86a70d0609fc1408075012e25244d681e4812f185c056897b0f061f4404b88f0815b2c0c3b787c71136025e07c81dd128a086c10b855b00b101d63d9853b15a61ebc08187a2809701240448037030e08841b7827304e2099403a8097108a034401e8949135a012c054c63303c900f630b836f0bf2144c139827104ca00f417383810572110c2dd89470f5621dc3bb88290f96225c46b81ab047e0abc06d804f056e136434d89cb0e421404353821b042e09fc140855b01f2016201ec36f0bf225ec1f6845108620d241a28025080603cc01e40978c0e022203ac0890c0e022401b818706de0f6402485f904e6099413683ed08a20de421886050c46180c201814505b203641058205016a0a8c00b4049811200dc0c3836f0bf20884139826504da21bc02480750386218c228843106f218143018623144a)))) (q (q (ReplayFast.packedGroup 6 0x384450843f009e0c0c0c186f10d961d1419f84970555005e17881ed03fa1212007c00f0376005c0068b90802f00fc15a8111001e06ec00b83e901ca03543da4017849e00fc15a8111001e003401087b511ba01e431981010076228400b829b011d00ee0aa828f019e00343c381bb082600ec42281dd047e0abc4db869b0d421a9c338814704fe03bc0fd803c8077104c067803b05420f2c19380a303d629ba03cc219017e06b2007c0e7001e008600681a0801f041c088828f0c6606f40838111007e02e40aa80f5056a0a2c00688331202087c46e800f09b201e42cc81c7002e146445080870042085c10d87210e3e1934367804f08260c9c11180ef012e0cf203cc0a900f1021e0068901043e237405c8155010e0ab40f281e705d6010435983bb0e2e02a42cc81c7038600844508365096602ec24140a983ce079402083bb02ea034c0b64087801a240410f88dd0172055403c8599038e021c390864d0d1e02a4450801786ca035c2598081002d035e06980d7024902a602784130cc204aa043c44511ba240401085011142068c1b283b504ba02a405a8a59010e07f401240a986ca046400b8009085e0f9a03cc0c1010200140fe816f0152005a007c03f056a04440068901043e01540e28225036a006c00781e503ce01e406d8040801f0ad401f800d018200140b1800e837b093c01f81bc856b04440c3801f803e0ace01f80b885570e840124299851617a4091815d060620fc01a412585220ed409f812501a6020c0ba81c704ae002414a838e843f02dc20e84b3000a0876040825682eb087c082825682db0304040800503ca05b20b1c1fd01a601e40ba829b02c505b611c8163852a095a083c0e7007e248c083821d030e034405f821907c20a1c1b2846302c605b41a98298843b0a2c083818701a2044405f8219001a0f8412683e50f6a2404597836503160bfc291821d09d61b8c45042a786b20a4e58c82928547099c178428985e2116c2e44287817e0a2406883e506ca0a1a150c2bb03010a660208079022900ae0fa81f100560182149c1c5048104de29e8136851700344794289817e03441f04287909e04b20dcc5d70bb2061c18181b884f702dc1d34265889209940e742498536092213cc00d073a02e2139c00d120e22143c380b90fea23cc45081990606013c5be4247801a091a138c47110e909be0068906820f003408380b884cf07dc0f4804084cb07340604257802e2892046c00d11ba103c05c406b80da01ac102808c84930e24006844b10e9091e442878711e622843fa81a901710906040800505ea0c2211ec0810477001443a4231883a02dc201422f80ba04a2116c05d025908961ac822484470c9c209833a8443104c4f1407180e22b220a2c1450805087e14d823882eb0d9423d85c90b9a0dac0e2410d821a05d20b9c10d091d04960868172818704340614061821a0182057c125015d04a609480ae824f049c0574219852602ba0b1c163015d05b60b680ae842310b4057420f88ea02ba0b0c161015d017602e80ae823f047c057416b82d602ba059c0b3015d017e02f80ae8417122c0574109821202ba102c61705c1080630b82e883ff185c25b40c18c4603020fec439018107de16880c083d30b3c06041e785aa03020f2c2d7018107561c880c083a70b3406041cd8b5e03020e3c5a70181071618280c08387188406040058c060302001c0030009012628a804880a317d402841c1803e1a020dec00d04f506a62f481a8833317940cc4183881a060a0dcc5e90e2106c600683a2835b00340e2419b8bce09e2019c5e7006506562f582a68323103c57b41478512051a011c023004d00862f88020808b0bcc022417f832a0cd206ac35d01a905f6006884882df00345ae41698a7a16220b2c00d169500fe006803e82bf021412041518a860542007c3e115ea2b1c238800e82bb0034450415988da074a0a3c2b3041d03d6006878681af10bc00b40d3886e030205dc471002d02e600687b4816f10c406040b186d20db4246403f84d603c406080b1007e233c05b80bb07ae0f84217817e816f09ac436814712f902c613580f101031814060403f84d603c4345803e80ab0154060403f807e09ac07880c110da056402ac9010c0a2d7201fc3c901622dd4479826b01e20304436826f12b2098c4198055050e0a4c1338247032205bc0578845120e056423582af0172240430283050c0621d41d882b504721724450816508720c0c0128409084e237425585f5078200fc0e080d680ab0f240588b7511e609ac07880c110da09bc4ac8263106602dc1258b4b013e066c4228147120e02e40ac80550c6a05a4302860310ea057404040558182240418289070c6a181402a860310ea0ec415a85c90642079c1c740558c0a0c1448c887506fa0f4c08282b5047208b402a80d302ca12ac21380f4828f09ac078892281b7240403580c1077608e42e6836b060902de13580f10182181c05b40b9855e08fc31a815e816f02e412680b111e609ac078886d12b2098c0518b67016e02bc345817c817309ac05c40b184d603c405885e70d16241a058c0b104d60e2c05cc86d120203c431981a08163138c13580f1018221b44ac8263106622140cd8845047e036c157869b0d4e1d24058828705260644057890708d618cc309867d04fe155c07e82db06e2) (q (ReplayFast.packedGroup 6 0x240412f8049011212a43c3888501c212ec010800705160f2452d88a100ee0004178808102de000c014810d0772020c2e481c703020832014c13b0272093405081648007092c0c081f903e2020c014810d00c2030c0398369139d00060d585f3026a296c20b85e5055a074c422828d047e266c24984a5011e1a6c34f83c3065200040c687490d061b0c019800304050026028800d120212a404381bb0976002446780bf00ba0bc40b0816b0082073405385c90b8e016c1b5835506a20f8a02ec0bf00a212ec052809b023605ba004c00d1202014404384a903760acc07084bb0042001c230805d05e205840b58041039a029c2e48009074201dc123400980a20034480825f0092001c01082b3010e0224004805d097612a4178816102d601040e680c1092e05342308181108a17242e383a1097e1c1437780990e8a237202ec3c9030212a425d860f04ce0bb402e80a9012e026c057844d02dd02a604a80a7810205ba047c5e50356266c249869b0d3e023c392868305ed016e028800700ee016c10583bc814b014425d81810952099c0f4805d000a061202dc051097612a405f809b05e205840b58041039a0f9403b805b049a0d4c164409b84ce0bb41164099847e021c0dd800d051613640d5836b06aa12f204bc26703d20bb402e8185016204b204ac4a90976092c0fc805d023e0a8a004c2b3001a001c20d84171142233c05f8008811f179418180cc8113014414581230a3201da043c05100f309a40734077838a12a415340098102001443a800904160f9202dc1c502c201bc149405586da05ca028c92304de044431a80068093003441940079246001a023c20911b9011602e822f0077016c096400f8bca02ac2358419060607ba003c00704d2003a00ec0c9151a0bc2003c079001e001c0984017885e09c2003c2b300f2241c3fa803b003a003c14584bb0302211411f8045000e159c2b68b2f008e12a42f981ab002e09641da80e30d3d001e022800f03022114146823f09761fd414585e5000e011c26c85f30356146400b825906ca1a6c386874909ce2b443094047801e240425481c500aa0a9c06d826705120302003c0450302211411f87f50516001c2f981ab002e09641b280490d35011606280cf0462237200bc8a105ce2c0c13d88dc800f1fd41458523001e0604422828d047e12ec12780e10bca1e1c44283c900a2237406785f5000e0cdc1b2808f14f601dc309845508ba11b41f082290146092c022818f008e022433480170d361a9c1408283055a07440c481b3010d005e2fa80cf136e096415681bf01d2053400b4089847e24a43528259035e0a0a023c0fb06ce1af454a4045819e148c2f2872b0a8e29b42ee8203008a1b0c023832b011219a434280e9117e053c0f940898bea033c49486ef0ade067203bc5e5011e0384127805111ba17d40678181108a0a3411f84bb110a1d1c3a789290d4a19344db8259055a068c044818b031e06fc12680a315ae03a40c4815303a2298c03b40898976148c0c088450e560bfc044824d15ae026c0c481d103ae0a0c0e780f705e207b40fe814a811f0384127805111ba17d40678181108a0a3411f84bb0e161c3c494874d136e096430982ad034611541f08229049606240eb8087839e005a003c0e1049e014446e85f5019e16ec0c08845051a08fc3fa828b0bca22144508553009e023c003818f0662025430980870cd224a412c81a3061d014620e8051085e11c411d40958e9e19343a38929009e033c2fa8221082608dc0528076800f17942918a7b009e08fc3c388850e56151c53682ff06020c1c2ee8367000e115422e83e5052e0e3405188dd018e19643358220800f0d9c2ee85d7051a08fc2f2861302ee1d1c3a6869b0d0e1a944d181c901b2001c12880a50cb9023e12780e10e2a1c3c326874d0c26115404388dd083a0142043c0cf0442104c121407984da003a028c0b70462037c242403b803a00343fa8b75120e233c15980e108d6003c14584bb04be20cc0c08845047e00ec2b3856d165e12a402883b50b9a17241ac8599039a25140e7872105e205044fa4051801e12a412380db0742099c08a81cf05e100ee14688cf0156038423581910c2623743a3874d016e1c5c04c86e90e1e00ec480805108460ed41db80250906099c1324051919e228413c8ab08077237405b8787110a148c0cd825b14f6228432284230d8e0ca4521832f07fd007600780c9151a0a1c007801d001a04c200ec2b3001e2a34064800d030e241c0c08845047e00ec05b803d003a240425482f104ce0eec06d8249090d00f605b80c90846009424283ad041e08ea00ec00d0fea0a2c29189070ada16ec159800f030e0604422823f007602dc1f48787110a2a3406488a1009e029c01e801d05e2030410a81ed044e02040028599069a072c0978875034e084413084870d9a12c200ec5bb001e06040c38a8d01920a2c15681f704ce07b402e801d025a08bc059824b02160d5c0fc401d80f61064291856d01c2115423481b90332024c34d8057003a0b7201ec025090a0e8422a81a880771fd45ba800f151a032414588dd007a00ec48080550952036c151403d8f0e221454680c9066e00f415682f103da07f4040800510ea08441d68486807b0f040678095081e26dc4c586a10382137436880508077148c46e840f0f0e) (ReplayFast.packedGroup 6 0xdcc0004053974e0002028c31b0001011e191800080870ccc0004041879a000201ac4f7000100ce29e800080630c5c000402b84aa0002013c3190001009627c8000804713ec000402180c6000200cc05300010056188800080230c4c000400f8566241c07080110002040c0cf8015001e06c200ac001033e0dd41a381330439004600584bb00020024007cad7066608f2005c00107160a72004c3430001000e00080bf06850006006800300120004483862b00fe2402004c0030c4e0002001c003030e00fc006800b00020d74088800901922a34007817d002208441078054802304b4093805f02120152007c7b500020d74088800901922114160823f001e0044124816f002a0ed4243813d008d0056007801102de092401080310002000c1ae81110012032413c806507420052008c845004200041ae8111051612a400883b500321734390835902822e52008c00106ba044400480c9151a12a417880210376093c0188279002a0e842e485cd00220dac108820f05f90046001800100ca121c008814903fd00563da88a1009e0a2c181812303761e1c4428247067e119c36986cb0c9a01d2008c00106ba04442548487022a10ec102400f800200440184009801a0024005c833017a0002004c00d0f6a02ac018800b002a09240b78009076a03cc04688dd023a033c37286ed0dde19343a280eb092e05342434009801600c400487b5002a05bc124800301561e1c44281bb08d6183c145824704f2048c450827307420ce40cc80650cd62102005c00b006200243da800f00020d74088849d051617a400a84a900460ed400c85c90b9a1c6428983590e1a1364274818b03e207640f08200804700041ae811109521ed40558787110a00240dd803108d6183c005828b0bd2091c13c8123114209cc1d08339060606642e6811507a21a6c335836b015a1bac540822b04420ab4492839309ce069c5994015800200460018022801f02ac00085ef08d6183c1ae81110516159c59784a9001e22841da80190b921c8438c86a30b3219fc4908753023a237421180270056005401282ad002100ae254849d039e044c0ec844b054a21d2013c00106ba044424e8481029a073c17681d9050a184423f400f80020d74088860f165e12a4145856d0ae2159c3c3888503760cdc20c804f035206641d0866b0d9617344d5822113e20dac02c86bb0659002e4228031051a11ac0048001051617a41ae8111001a0acc00581910c26003c46e8747114204c4494800100060d740888b95004e008e312823480170acc055800d0f0e2214000835d022212ec4228031051a11ac30780090516159c2b6856b0ae22cbc254825f00d620cc2f780330cd219dc34280230d521a7435189a30b4608cc00c80410016069413c88bf1502056a011c00d05660a34442800106ba044425d825f106600cc372811d11ba11ac0558677153e1c2c11f82c109520aa414081d101fa07c4015829f03160ec438082990b92128c0118599032900ce11f8001058217bc49486a5134608cc0d280d8806300041ae81110053003425d89070bfa09144474019876a17242e68599128a0d62001c001020609ac001400780860052001c03104be001c00080190052003425d89010952000c1da806b08e210bc12485c90056159443a402980320124003836500520024145849d001a24042548003076a11c4217824913da172443a82070a260d642cc856515ae13644a281f107c61c640c582ff0e1a00d200cc0510051001e0008029001206ec00682b3097600c4450825f1066014448084a900662114035828d00ae237420e800708e210bc12488750056044c0ed82f1040a00640a24057858208fc0278413019e022c4db869b0d421a9c3388281021e03ba019c00d006611c421780558c1221d2019c00d0052014448084a900662b5c103860b02dd0146312800080832a7c033815300f900a6006890707f200a2019c4bb07ca213c254800903760ac41a98057063e07d41bd81d9039e02b40498042806312ec0648286805329cc447400389760d9418a800309520a4411481cf02e2064c0eb81e303e20a540304021800201e407840198002052421e8205042608e2004c00106ba01e40884007883a01c456481430762059c0e7806f0229000e06480d10521000600380210c62021c15980e100a212ec0068021000e0a2c48084a90112002400088cf00060bc400c81c5000a0304040813f02de21d408683b304710066028800d120212ec254828b000e008415980870112002400088cf00060bc412f80490f0e03841718019070a00a4086807b00da020c01985e504fa0a3401882df057e0af40c5806703be265c270872d0d0a15ac38b83a9128900661258019006706044224019801a2b5c17c8179014606ac0ab84650f0e22140708033128a1664060813f021a0414040801880670a342f287210e3219fc3478749022e056412986130ad60d9a001c15708ca0034480825f009212a43c384bb0c1e0ab40e981f704ce07a4422807b051a000c01881c5014e04140488239010a07e40c2805505a500c611f899b0d361a7c353868304fe0a044a2855b01f200c2001c07b001a1e1c44280a315ae05e40c982f900060714082808110e9000e11f828d0bca06ac4cd869b0d3e19e43a4864902b2094c31f40018012021c1598051001a))) (q (ReplayFast.packedGroup 5 0x1400082e700ee12ec010804d002600241ee8024800f008425481f9000a0004173827b0015000e00380030c5600a2003c00304de01fc13b40038c4a01e43138049000a003403b84bb1202008425481f103f207440018007108a2e54146869b0d4e0aa2003c0050976008403b84a903e200740ec81e1000e08040cb4003897601dc0008003001700b40124001805e09b4483803f000a002c008801f030e1ed40c088450002111446e811d0dca09a449487f504be20cc0d589368003001400c8011003e002c000818708d6179c21180b7076e0604133884501820a3411e8599080601cc00a80c50fea01b412f851d0c2620cc3a381ab0589007e3128018803b073c177804a80330044000801f046900460008067002200742178018803b00041b280690451006603788748003003401f89070032002c00087b5119e237409a8130800318c400089008033241c005801d0c6208d425d8077006612a4020802100fa00640fc803100c1007603d80b51696018c515400b801a09ac00589070f6a001425a825f107606ac2f98023119e179c03b8047003e2114480823f0c4a00f400e88dd08aa083c06783c1081e01d412c80250dce1a6a011c36501a202fc02d401d81920074022848706aa0d3c01a401f8066020a005ca8d120e015c5158077004200cc0298023003e06da002c00d000a233c02f825f0015007e018809f0045002e017800b10da001400f88ce801700fc028800b120e20cc00288cf0f6a00ac01d803700b2019424a838907060172032c005119e0144419800b006e121c11e837f06f6017603b8024806f125c05b88dd006e047202cc171039e099c0ea80c08077002c040402b80a2002c015803b042208f201dc05100162a340c080c900b2001402e80b7087e12040af803b02510176028800b151a032402c848702be08f4094812d06fe0dec04e8b4b004900ae00582690055002e017800b120d015e059800880570174015808100e100ae032802b00ba01dc02b83d501020bd202cc05900d501160648485003b2a3406481fd008a07b4133801c81070ed425480210b9901ae0e2806b04810146017805080bf007c4364051920e017c515404782fa011a002c00d000a003e0178906800b183c006800f0106098c081807701020014028825700560092041c25f001d000609b800080fb05a4000404d809a000203dc0ed000101a6034800080ef067c000407593260002039c151000101c60bf800080df032c000406d81fe0002017c02f000101ae090800080cf0374000406582f60002031c2750001017e1c5800080bb0d84000405b8736000202cc2e50001015e099800080ab) (q (ReplayFast.packedGroup 3 0x1e001800d0566000401c8027047900160068001005e25f2000c0010221000e081800184be00fc024800d000a000445087b5000e000c00485f305ce09a407381ab009e2c0c46e827b016e061c0c080ab0832211411f87fd018a101a003c00d000a002403c800304d2000417387b511422c0c46e827b000e0b0c000807701020152003c0050002228403c8003160623745468077000d0026004800d001d002600280090016061c2f38079035600040ae80b9001a147c581899908822374334866b1242291c2f085dd09790026318800b000608d45468021012a0022005c63104ee001405c800102ba01e4581800d11ba) (ReplayFast.packedGroup 1 0x1800d0566000401c8005008608f2002c00500020acc01c800d0036001c037801707c9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460263 : (runProg 6 (evenMask 217) (s2460263,get4 s2460263 0) p2460263).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  intro h22 h60 h64 h90 h92 h122 h125
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2460263 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4004 u22 22),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u7 Z1149 7),(R Z2218 u105 105),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u7 Z343 7),Z4094,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1470 u61 61),Z2368,Z3469⟩,⟨⟨Z626,(R Z4162 u60 60),Z626,Z626⟩,Z1724,Z2616,Z3754⟩,⟨Z833,(R u101 Z1935 101),Z2788,Z3930⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4038,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1205 u22 22),Z2252,Z3257⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4111 u60 60),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1541,Z2395,Z3578⟩,⟨Z691,Z1762,Z2659,Z3792⟩,⟨(R u90 Z910 90),Z2011,Z2819,Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4054,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u57 Z1250 57),Z2275,Z3324⟩,⟨⟨(R u90 Z486 90),Z4130,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1566,Z2463,Z3642⟩,⟨(R u71 Z742 71),Z1845,Z2688,Z3861⟩,⟨Z976,(R u57 Z2067 57),(R u64 Z2873 64),Z3964⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4070,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u92 (R u90 Z1422 90) 92),Z2341,Z3401⟩,⟨⟨Z546,Z4146,Z546,Z546⟩,Z1605,(R u57 Z2503 57),Z3690⟩,⟨Z787,Z1870,(R u125 (R u101 Z2734 101) 125),Z3905⟩,⟨Z1058,(R (R Z2166 u105 105) u122 122),(R u57 Z2928 57),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4009 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1167 71),Z2223,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u71 Z366 71),Z4099,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1503,Z2372,Z3510⟩,⟨⟨Z635,(R Z4166 u60 60),Z635,Z635⟩,Z1729,(R (R Z2641 u113 113) u123 123),Z3763⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1939 101),Z2793,(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4042,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1212,Z2257,(R u64 Z3268 64)⟩,⟨⟨Z451,Z4115,Z451,Z451⟩,Z1546,Z2409,Z3593⟩,⟨Z702,Z1787,Z2674,Z3823⟩,⟨Z924,Z2034,Z2836,Z3951⟩⟩,⟨⟨⟨Z157,Z4058,Z157,Z157⟩,(R u92 (R u90 Z1326 90) 92),(R u101 Z2304 101),Z3335⟩,⟨⟨Z497,Z4134,Z497,Z497⟩,Z1581,Z2472,Z3652⟩,⟨(R u71 Z751 71),Z1850,Z2692,Z3874⟩,⟨(R Z994 u28 28),Z2117,(R Z2909 u128 128),Z3970⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4074,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u92 (R u90 Z1431 90) 92),Z2347,Z3432⟩,⟨⟨(R Z567 u28 28),(R Z4150 u60 60),(R Z567 u28 28),(R Z567 u28 28)⟩,(R u64 Z1626 64),Z2563,Z3710⟩,⟨Z797,(R u101 Z1892 101),Z2754,Z3909⟩,⟨Z1115,Z2170,(R u57 Z2954 57),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4013 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1174 71),Z2230,(R u64 Z3173 64)⟩,⟨⟨(R u71 Z370 71),Z4103,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u90 Z1527 90),Z2377,Z3524⟩,⟨Z663,Z1750,(R (R Z2646 u113 113) u123 123),Z3780⟩,⟨Z891,(R u37 (R u7 Z1962 7) 37),Z2797,Z3938⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4046,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1221,Z2262,(R u64 Z3278 64)⟩,⟨⟨(R u90 Z469 90),Z4121,(R u90 Z469 90),(R u90 Z469 90)⟩,Z1555,Z2418,Z3613⟩,⟨(R u7 Z714 7),Z1813,Z2678,Z3828⟩,⟨Z947,Z2051,Z2843,Z3955⟩⟩,⟨⟨⟨Z186,(R Z4062 u60 60),Z186,Z186⟩,Z1358,(R u101 Z2317 101),Z3373⟩,⟨⟨Z519,Z4138,Z519,Z519⟩,Z1589,(R Z2484 u128 128),Z3658⟩,⟨Z764,Z1856,Z2698,Z3881⟩,⟨Z1023,Z2139,(R u57 Z2916 57),Z3976⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4078,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u92 (R u90 Z1435 90) 92),Z2356,Z3437⟩,⟨⟨(R Z572 u28 28),Z4154,(R Z572 u28 28),(R Z572 u28 28)⟩,(R Z1656 u128 128),Z2583,Z3718⟩,⟨Z804,Z1905,Z2770,Z3916⟩,⟨Z1124,Z2194,(R u57 Z3013 57),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4034,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1189,Z2238,(R Z3237 u61 61)⟩,⟨⟨Z410,Z4107,Z410,Z410⟩,Z1534,Z2383,Z3572⟩,⟨Z676,Z1755,Z2651,Z3786⟩,⟨(R u90 Z901 90),(R u101 (R u71 Z1988 71) 101),Z2806,Z3943⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4050,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1228,Z2268,Z3317⟩,⟨⟨(R u90 Z480 90),(R Z4126 u60 60),(R u90 Z480 90),(R u90 Z480 90)⟩,Z1559,Z2435,Z3619⟩,⟨(R u71 Z733 71),Z1825,Z2682,Z3835⟩,⟨Z968,Z2056,Z2858,Z3959⟩⟩,⟨⟨⟨Z247,Z4066,Z247,Z247⟩,(R Z1365 u28 28),Z2335,Z3385⟩,⟨⟨Z540,Z4142,Z540,Z540⟩,Z1600,(R u57 Z2490 57),Z3666⟩,⟨Z775,Z1866,(R u37 Z2712 37),Z3898⟩,⟨Z1051,Z2143,(R u57 Z2921 57),(R Z3980 u22 22)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4088,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u92 Z1440 92),Z2362,Z3452⟩,⟨⟨Z602,Z4158,Z602,Z602⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2592 u113 113) u122 122),Z3733⟩,⟨Z811,(R u37 Z1915 37),Z2781,Z3924⟩,⟨Z1128,Z2203,(R (R (R Z3099 u122 122) u123 123) u128 128),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4005 u22 22),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u71 Z1161 71),(R (R Z2219 u105 105) u123 123),(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨(R u71 Z362 71),Z4096,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1472 u61 61),Z2369,Z3483⟩,⟨⟨Z628,Z4163,Z628,Z628⟩,Z1726,Z2617,Z3756⟩,⟨(R u65 Z840 65),(R u101 Z1936 101),Z2790,Z3931⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4039,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1206 u22 22),Z2254,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z440,Z4112,Z440,Z440⟩,(R u90 Z1543 90),Z2404,Z3579⟩,⟨Z696,Z1763,Z2660,Z3813⟩,⟨Z917,Z2028,Z2830,Z3948⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4055,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 Z1251 57),(R u37 Z2278 37),Z3325⟩,⟨⟨Z488,Z4131,Z488,Z488⟩,Z1571,Z2465,Z3644⟩,⟨(R u71 Z746 71),Z1846,Z2689,Z3866⟩,⟨Z980,(R u57 Z2070 57),Z2882,Z3965⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4071,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u92 (R u90 Z1423 90) 92),Z2342,Z3403⟩,⟨⟨Z547,Z4147,Z547,Z547⟩,Z1606,Z2541,Z3696⟩,⟨Z788,(R u37 (R Z1888 u5 5) 37),(R u125 (R u101 Z2740 101) 125),Z3906⟩,⟨(R Z1072 u69 69),(R (R Z2167 u105 105) u122 122),(R (R u57 Z2929 57) u61 61),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4010 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1169 71),Z2224,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u71 Z367 71),Z4100,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1504,Z2373,Z3512⟩,⟨⟨(R Z651 u69 69),Z4167,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1732,(R (R Z2642 u113 113) u123 123),Z3775⟩,⟨Z864,(R u101 Z1940 101),Z2794,Z3935⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4043,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1215,Z2259,(R u64 Z3272 64)⟩,⟨⟨Z453,Z4116,Z453,Z453⟩,Z1550,Z2411,Z3595⟩,⟨Z703,Z1788,Z2675,Z3824⟩,⟨Z926,Z2035,Z2837,Z3952⟩⟩,⟨⟨⟨Z158,Z4059,Z158,Z158⟩,(R u92 (R u90 Z1328 90) 92),(R u125 (R u101 Z2310 101) 125),Z3337⟩,⟨⟨Z499,Z4135,Z499,Z499⟩,Z1582,Z2476,Z3653⟩,⟨Z754,Z1852,Z2693,Z3875⟩,⟨(R Z995 u28 28),Z2126,(R Z2910 u128 128),Z3972⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4075,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u92 (R u90 Z1432 90) 92),Z2348,Z3433⟩,⟨⟨(R Z569 u28 28),Z4151,(R Z569 u28 28),(R Z569 u28 28)⟩,(R Z1627 u28 28),Z2564,Z3712⟩,⟨Z798,(R u101 Z1895 101),Z2758,Z3910⟩,⟨Z1118,Z2191,(R u57 Z3010 57),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4014 u22 22) u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1175 71),Z2232,(R Z3183 u61 61)⟩,⟨⟨Z386,Z4104,Z386,Z386⟩,Z1528,Z2379,Z3545⟩,⟨Z664,Z1752,Z2647,Z3782⟩,⟨(R u90 Z895 90),(R u37 (R u7 Z1971 7) 37),Z2798,Z3939⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4047 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1222,Z2263,(R u64 Z3279 64)⟩,⟨⟨(R u90 Z472 90),Z4123,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1556,Z2420,Z3614⟩,⟨(R u7 Z719 7),Z1814,Z2679,Z3830⟩,⟨Z956,Z2053,Z2850,Z3956⟩⟩,⟨⟨⟨Z188,Z4063,Z188,Z188⟩,(R Z1362 u28 28),(R u125 (R u101 Z2322 101) 125),Z3375⟩,⟨⟨Z520,Z4139,Z520,Z520⟩,Z1591,(R Z2485 u128 128),Z3660⟩,⟨Z769,Z1858,Z2699,Z3883⟩,⟨Z1038,Z2140,(R u57 Z2917 57),(R Z3977 u60 60)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4080,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u92 (R u90 Z1436 90) 92),Z2358,Z3439⟩,⟨⟨Z573,(R Z4155 u60 60),Z573,Z573⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2588 u113 113) u122 122),Z3721⟩,⟨Z805,(R u37 Z1906 37),(R Z2776 u22 22),Z3920⟩,⟨Z1125,Z2195,(R u57 Z3014 57),Z3995⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4035,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1199,Z2241,(R u125 Z3251 125)⟩,⟨⟨(R u65 Z415 65),Z4108,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u90 Z1537 90),Z2388,Z3574⟩,⟨Z677,Z1758,Z2653,Z3787⟩,⟨(R u90 Z905 90),(R u101 (R u71 Z1997 71) 101),Z2807,Z3944⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4051,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1229,Z2269,Z3319⟩,⟨⟨(R u90 Z482 90),(R Z4127 u60 60),(R u90 Z482 90),(R u90 Z482 90)⟩,Z1560,(R u64 Z2445 64),Z3620⟩,⟨(R u71 Z736 71),Z1842,Z2684,Z3839⟩,⟨Z970,Z2057,Z2859,Z3960⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z4067,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R Z1366 u28 28),Z2336,Z3386⟩,⟨⟨Z541,Z4143,Z541,Z541⟩,Z1601,(R u57 Z2493 57),Z3668⟩,⟨Z776,Z1867,(R u37 Z2716 37),Z3899⟩,⟨Z1053,Z2156,(R u57 Z2922 57),Z3982⟩⟩,⟨⟨⟨Z334,Z4089,Z334,Z334⟩,(R u92 Z1445 92),Z2365,Z3454⟩,⟨⟨Z605,(R Z4159 u60 60),Z605,Z605⟩,(R u101 (R u65 Z1692 65) 101),(R Z2593 u122 122),Z3746⟩,⟨(R u1 Z814 1),(R u101 Z1932 101),Z2783,Z3925⟩,⟨(R u7 Z1132 7),Z2205,(R u125 (R u121 Z3132 121) 125),(R Z4000 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4007 u22 22),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1163 71),(R (R Z2220 u105 105) u123 123),(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨(R u71 Z364 71),(R Z4097 u60 60),(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1494 u89 89),Z2370,Z3508⟩,⟨⟨Z631,Z4164,Z631,Z631⟩,Z1727,Z2618,Z3758⟩,⟨(R u65 Z843 65),(R u101 Z1937 101),Z2791,Z3932⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4040,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1209,Z2255,(R u64 Z3266 64)⟩,⟨⟨Z441,Z4113,Z441,Z441⟩,(R u90 Z1544 90),Z2406,Z3589⟩,⟨Z699,Z1765,Z2663,Z3816⟩,⟨Z919,Z2030,Z2833,Z3949⟩⟩,⟨⟨⟨Z141,Z4056,Z141,Z141⟩,(R u57 Z1253 57),(R u37 Z2291 37),Z3327⟩,⟨⟨Z493,Z4132,Z493,Z493⟩,Z1572,Z2466,Z3645⟩,⟨(R u71 Z748 71),Z1847,Z2690,Z3868⟩,⟨(R Z991 u28 28),(R u57 Z2074 57),(R Z2906 u128 128),Z3967⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4072,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u92 (R u90 Z1424 90) 92),Z2345,Z3405⟩,⟨⟨Z555,Z4148,Z555,Z555⟩,(R u64 Z1615 64),Z2560,Z3707⟩,⟨Z791,(R u101 Z1890 101),(R u101 Z2742 101),Z3907⟩,⟨(R Z1075 u69 69),(R (R Z2168 u105 105) u122 122),(R u57 Z2951 57),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4011 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1171 71),Z2225,(R u125 Z3155 125)⟩,⟨⟨(R u71 Z368 71),Z4101,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1510,Z2375,Z3514⟩,⟨Z652,Z1734,(R Z2643 u113 113),Z3776⟩,⟨Z868,(R u101 Z1941 101),Z2795,Z3936⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4044,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1217,Z2260,(R u64 Z3273 64)⟩,⟨⟨Z455,Z4117,Z455,Z455⟩,Z1553,Z2414,Z3596⟩,⟨Z704,Z1791,Z2676,Z3825⟩,⟨Z932,Z2048,Z2839,Z3953⟩⟩,⟨⟨⟨Z159,Z4060,Z159,Z159⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),(R u101 Z2311 101),Z3339⟩,⟨⟨Z500,Z4136,Z500,Z500⟩,Z1583,Z2479,Z3654⟩,⟨Z758,Z1854,Z2696,Z3876⟩,⟨(R Z996 u28 28),Z2135,(R Z2911 u128 128),Z3973⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4076 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u92 (R u90 Z1433 90) 92),Z2349,Z3434⟩,⟨⟨(R Z570 u28 28),Z4152,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u92 Z1638 92),Z2565,Z3715⟩,⟨Z799,(R u101 Z1901 101),Z2764,Z3914⟩,⟨Z1121,Z2192,(R u57 Z3011 57),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4015 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1182,Z2234,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z387,Z4105,Z387,Z387⟩,(R u90 Z1531 90),Z2380,Z3547⟩,⟨Z665,Z1753,Z2648,Z3783⟩,⟨Z897,(R u37 (R u7 Z1973 7) 37),Z2799,Z3940⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4048,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1223,Z2265,(R u64 Z3280 64)⟩,⟨⟨(R u90 Z476 90),Z4124,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1557,Z2432,Z3615⟩,⟨(R u7 Z720 7),Z1817,Z2680,Z3832⟩,⟨Z958,Z2054,Z2855,(R Z3957 u60 60)⟩⟩,⟨⟨⟨Z190,Z4064,Z190,Z190⟩,(R Z1363 u28 28),Z2329,Z3382⟩,⟨⟨Z535,Z4140,Z535,Z535⟩,Z1597,(R Z2486 u128 128),Z3663⟩,⟨Z770,Z1861,(R u37 Z2703 37),Z3895⟩,⟨(R (R Z1046 u5 5) u22 22),Z2141,(R u57 Z2918 57),Z3978⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4086,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u92 Z1438 92),Z2359,Z3446⟩,⟨⟨Z594,Z4156,Z594,Z594⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2589 u113 113) u122 122),Z3722⟩,⟨Z806,(R u37 Z1908 37),(R Z2777 u22 22),Z3922⟩,⟨Z1126,Z2196,(R u57 Z3015 57),(R Z3996 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4036,Z35,Z35⟩,Z1200,Z2250,(R u125 Z3252 125)⟩,⟨⟨(R u65 Z418 65),Z4109,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u90 Z1538 90),Z2389,Z3575⟩,⟨Z678,Z1760,Z2654,Z3789⟩,⟨(R u90 Z907 90),(R u101 (R u71 Z1999 71) 101),Z2811,Z3945⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4052,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1233,Z2271,Z3321⟩,⟨⟨(R u90 Z483 90),Z4128,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1564,(R u64 Z2455 64),Z3632⟩,⟨(R u71 Z739 71),Z1843,Z2685,Z3841⟩,⟨Z971,Z2059,(R u64 Z2861 64),(R Z3961 u22 22)⟩⟩,⟨⟨⟨Z287,Z4068,Z287,Z287⟩,(R (R Z1393 u89 89) u123 123),Z2339,Z3388⟩,⟨⟨Z543,(R Z4144 u60 60),Z543,Z543⟩,Z1602,(R u57 Z2497 57),Z3670⟩,⟨Z777,Z1868,(R u37 Z2719 37),Z3900⟩,⟨Z1054,Z2158,(R u57 Z2926 57),Z3983⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4090,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1447,Z2366,Z3456⟩,⟨⟨Z609,Z4160,Z609,Z609⟩,(R u101 (R u65 Z1698 65) 101),Z2594,Z3750⟩,⟨(R u1 Z817 1),(R u101 Z1933 101),Z2784,Z3926⟩,⟨(R u7 Z1141 7),Z2214,(R u125 (R u121 Z3136 121) 125),(R Z4001 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4008 u22 22),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1165 71),(R (R Z2222 u105 105) u123 123),(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨(R u71 Z365 71),(R Z4098 u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1500,Z2371,Z3509⟩,⟨⟨Z632,(R Z4165 u60 60),Z632,Z632⟩,Z1728,Z2626,Z3760⟩,⟨(R u65 Z849 65),(R u101 Z1938 101),Z2792,(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4041,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1210,Z2256,(R u64 Z3267 64)⟩,⟨⟨Z444,Z4114,Z444,Z444⟩,(R u90 Z1545 90),Z2407,Z3591⟩,⟨Z701,Z1773,Z2666,Z3820⟩,⟨Z922,Z2033,Z2834,Z3950⟩⟩,⟨⟨⟨Z155,Z4057,Z155,Z155⟩,(R u92 (R u90 Z1325 90) 92),(R Z2299 u61 61),Z3328⟩,⟨⟨Z496,Z4133,Z496,Z496⟩,Z1577,Z2470,Z3651⟩,⟨(R u71 Z749 71),Z1849,Z2691,Z3873⟩,⟨(R Z992 u28 28),(R u57 Z2080 57),(R Z2907 u128 128),Z3968⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4073,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u92 Z1429 92),Z2346,Z3425⟩,⟨⟨Z557,Z4149,Z557,Z557⟩,(R u64 Z1616 64),Z2562,Z3708⟩,⟨Z794,(R u101 Z1891 101),Z2753,Z3908⟩,⟨Z1114,(R Z2169 u122 122),(R u57 Z2952 57),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4012 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1172 71),Z2227,Z3158⟩,⟨⟨(R u71 Z369 71),Z4102,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1516,Z2376,Z3515⟩,⟨Z653,Z1749,(R (R Z2644 u113 113) u123 123),Z3778⟩,⟨Z880,Z1957,Z2796,Z3937⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4045,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1220,Z2261,(R u64 Z3274 64)⟩,⟨⟨Z458,Z4118,Z458,Z458⟩,Z1554,Z2415,Z3610⟩,⟨Z705,Z1799,Z2677,Z3826⟩,⟨Z935,Z2049,Z2841,Z3954⟩⟩,⟨⟨⟨Z161,Z4061,Z161,Z161⟩,Z1341,(R u125 (R u101 Z2316 101) 125),Z3372⟩,⟨⟨Z503,(R Z4137 u60 60),Z503,Z503⟩,Z1588,(R Z2482 u128 128),Z3656⟩,⟨Z759,Z1855,Z2697,Z3879⟩,⟨Z1019,Z2138,(R u57 Z2914 57),Z3975⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4077,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u92 (R u90 Z1434 90) 92),Z2353,Z3436⟩,⟨⟨(R Z571 u28 28),Z4153,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u92 Z1649 92),Z2567,Z3716⟩,⟨Z800,(R u101 (R Z1904 u69 69) 101),Z2765,Z3915⟩,⟨Z1123,Z2193,(R u57 Z3012 57),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4016 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1187,Z2236,Z3211⟩,⟨⟨(R u1 Z389 1),Z4106,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u90 Z1532 90),Z2382,Z3550⟩,⟨Z675,Z1754,Z2650,Z3784⟩,⟨(R u90 Z899 90),(R u37 (R u7 Z1974 7) 37),Z2800,(R Z3941 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4049,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1224,Z2266,(R u64 Z3284 64)⟩,⟨⟨(R u90 Z478 90),Z4125,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1558,Z2434,Z3616⟩,⟨(R u7 Z725 7),Z1818,Z2681,Z3833⟩,⟨Z964,Z2055,Z2856,Z3958⟩⟩,⟨⟨⟨Z191,Z4065,Z191,Z191⟩,(R Z1364 u28 28),Z2330,Z3384⟩,⟨⟨Z538,Z4141,Z538,Z538⟩,Z1598,(R Z2487 u128 128),Z3665⟩,⟨Z771,Z1865,(R u37 Z2710 37),Z3896⟩,⟨Z1050,Z2142,(R u57 Z2920 57),Z3979⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4087,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u92 Z1439 92),Z2361,Z3451⟩,⟨⟨Z599,Z4157,Z599,Z599⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2591 u113 113) u122 122),Z3724⟩,⟨Z809,(R u37 Z1910 37),Z2780,Z3923⟩,⟨Z1127,Z2201,(R u92 Z3098 92),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4037,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1201,Z2251,(R u125 Z3253 125)⟩,⟨⟨(R u65 Z424 65),Z4110,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u90 Z1539 90),Z2394,Z3577⟩,⟨Z689,Z1761,Z2657,Z3791⟩,⟨(R u90 Z908 90),(R u101 (R u71 Z2000 71) 101),Z2813,Z3946⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4053,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 Z1248 57),Z2273,Z3322⟩,⟨⟨(R u90 Z485 90),Z4129,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1565,Z2457,Z3635⟩,⟨(R u71 Z740 71),Z1844,Z2687,Z3854⟩,⟨Z973,Z2060,(R u64 Z2868 64),Z3963⟩⟩,⟨⟨⟨Z293,Z4069,Z293,Z293⟩,(R u92 (R u90 Z1421 90) 92),Z2340,Z3390⟩,⟨⟨Z544,Z4145,Z544,Z544⟩,Z1604,(R u57 Z2499 57),Z3689⟩,⟨Z782,Z1869,(R u101 Z2729 101),(R Z3902 u22 22)⟩,⟨Z1056,(R (R Z2164 u105 105) u122 122),(R u57 Z2927 57),Z3984⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4092,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1469 u61 61),Z2367,Z3458⟩,⟨⟨(R Z621 u5 5),Z4161,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1712,Z2615,Z3752⟩,⟨(R u1 Z830 1),(R u101 Z1934 101),Z2786,Z3928⟩,⟨(R u7 Z1145 7),(R (R Z2217 u105 105) u123 123),(R u125 (R u121 Z3137 121) 125),(R Z4002 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460263 ok2460263)
