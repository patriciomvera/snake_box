import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2478501 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 10200743943) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 59926403964965) (lf 5436448781) (lf 132507057823917)) (node (node (lf 5570256915) (lf 117658213859356) (lf 5570256915) (lf 5570256915)) (lf 3959840803) (lf 972894631594852500) (lf 7852564565)) (node (node (lf 981871590655615122) (lf 131953878499386) (lf 981871590655615122) (lf 981871590655615122)) (lf 9224227824150619963546) (lf 68725718556701) (lf 8389533793)) (node (node (lf 1335331) (lf 126458065109076) (lf 1335331) (lf 1335331)) (lf 9371810785588751548590) (lf 107598382910851810972958756) (lf 3211591))) (node (node (node (lf 1368199) (lf 1105992) (lf 1368199) (lf 1368199)) (lf 7449468967) (lf 909391) (lf 69826438324327)) (node (node (lf 14295408787) (lf 116559507521576) (lf 14295408787) (lf 14295408787)) (lf 12617924756) (lf 9076770979996205891734) (lf 16577650871)) (node (node (lf 8117414157133615939724) (lf 589891) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139101174472891) (lf 9298167940976811344028) (lf 3293449)) (node (node (lf 55528357404677) (lf 131956697071716) (lf 55528357404677) (lf 55528357404677)) (lf 869299194036617376) (lf 130857387475110) (lf 3473749))) (node (node (node (lf 42334217805837) (lf 17046683655) (lf 42334217805837) (lf 42334217805837)) (lf 26941055115281) (lf 1008921229322190992) (lf 62129856946257)) (node (node (lf 7895918115861830975622) (lf 123156845821996) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9076653868811560468630) (lf 15101272279) (lf 17114816747)) (node (node (lf 14966579355) (lf 16913031292) (lf 14966579355) (lf 14966579355)) (lf 9298023808194401632412) (lf 140202699612319) (lf 3522845)) (node (lf 8486322024707295297670) (lf 55531042021381) (lf 7181459499) (lf 3391845))) (node (node (node (lf 1695903) (lf 125354526933016) (lf 1695903) (lf 1695903)) (lf 106114751766673) (lf 46734814781461) (lf 974899)) (node (node (lf 119309428007061) (lf 125356540198966) (lf 119309428007061) (lf 119309428007061)) (lf 12953526425) (lf 14967070931) (lf 8523735135)) (node (node (lf 53328528744465) (lf 14362992726) (lf 53328528744465) (lf 53328528744465)) (lf 106115691405487) (lf 1013431976714764496) (lf 3178801)) (node (lf 25841543503907) (lf 647245) (lf 62129722662957) (lf 3391859)))) (node (node (node (node (lf 1597587) (lf 11274616839) (lf 1597587) (lf 1597587)) (lf 97318390292621) (lf 14832771277) (lf 139104127590605)) (node (node (lf 12013723795) (lf 131951865233436) (lf 12013723795) (lf 12013723795)) (lf 1466531) (lf 103367511432038939215151174) (lf 8523800631)) (node (node (lf 51129237069845) (lf 13087801408) (lf 51129237069845) (lf 51129237069845)) (lf 35738222026797) (lf 139103053766869) (lf 3195139)) (node (node (lf 6644129827) (lf 123159664394326) (lf 6644129827) (lf 6644129827)) (lf 9371806279240076607646) (lf 1933541) (lf 3457353))) (node (node (node (lf 40133852209157) (lf 14228185172) (lf 40133852209157) (lf 40133852209157)) (lf 11745452199) (lf 1958095) (lf 132507192090855)) (node (node (lf 14295474325) (lf 126455112319016) (lf 14295474325) (lf 14295474325)) (lf 34638307680279) (lf 53332287348821) (lf 16510550200)) (node (node (lf 4228128799) (lf 14228676692) (lf 4228128799) (lf 4228128799)) (lf 103916399599773) (lf 53332690034775) (lf 3244303)) (node (node (lf 30239724216359) (lf 138553901154406) (lf 30239724216359) (lf 30239724216359)) (lf 680003) (lf 57731273498697) (lf 3408215))) (node (node (node (lf 112161730035853) (lf 94568200896536) (lf 112161730035853) (lf 112161730035853)) (lf 35737416572945) (lf 6107603027) (lf 132507124990160)) (node (node (lf 18143619768341) (lf 138550008840236) (lf 18143619768341) (lf 18143619768341)) (lf 31339772715033) (lf 123709622493337) (lf 16846119099)) (node (node (lf 8191210140627843104918) (lf 1695816) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738356244511) (lf 9371954918370892693662) (lf 3391779)) (node (lf 89462576903014139050622984) (lf 125358554259650) (lf 15906726059) (lf 3539301))) (node (node (node (lf 5435957261) (lf 139648178307096) (lf 5435957261) (lf 5435957261)) (lf 132504104607913) (lf 102762974726248130400632852) (lf 811059)) (node (node (lf 7969822190145161576584) (lf 139650191573046) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1515673) (lf 16846119067) (lf 1148555360443678942)) (node (node (lf 123705863954589) (lf 15302516836) (lf 123705863954589) (lf 123705863954589)) (lf 106115691372703) (lf 1013431976446263456) (lf 3473719)) (node (lf 10994736874783114616866) (lf 1695949) (lf 59930162339885) (lf 3252619)))) (node (node (node (node (lf 78582687194285503361908741) (lf 12214919222) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 130304007577741) (lf 13758931085) (lf 9298240007368016167116)) (node (node (lf 15944596496403) (lf 100066832859176) (lf 15944596496403) (lf 15944596496403)) (lf 12550824083) (lf 103367511432038389123694614) (lf 2089207)) (node (node (lf 85837127663781805736230924) (lf 116561118134336) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723570860077) (lf 123709890928797) (lf 3326211)) (node (node (lf 12013887651) (lf 138552827412566) (lf 12013887651) (lf 12013887651)) (lf 4362592305) (lf 1892455) (lf 3244363))) (node (node (node (lf 40134926016521) (lf 15033491552) (lf 40134926016521) (lf 40134926016521)) (lf 16040452263) (lf 62128917192777) (lf 140203907735727)) (node (node (lf 47830433718291) (lf 100067101294636) (lf 47830433718291) (lf 47830433718291)) (lf 93696104730989123407855654) (lf 53332287348761) (lf 8523849851)) (node (node (lf 6375596055) (lf 15033983072) (lf 6375596055) (lf 6375596055)) (lf 12953559197) (lf 69825364418591) (lf 3375385)) (node (node (lf 88858040197222780681601030) (lf 139654889193596) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1728707) (lf 57731273269289) (lf 3539287))) (node (node (node (lf 9961593105864873607174) (lf 10201096216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751783085) (lf 14430150867) (lf 132506990543024)) (node (node (lf 18143619751945) (lf 12214362166) (lf 18143619751945) (lf 18143619751945)) (lf 12416639129) (lf 1794139) (lf 139105067180221)) (node (node (lf 35736342749209) (lf 15301640264) (lf 35736342749209) (lf 35736342749209)) (lf 69823350956087) (lf 6510223393) (lf 3424553)) (node (lf 89464347826477860678582280) (lf 98531217785703672605851654) (lf 1941613) (lf 3506535))) (node (node (node (lf 10805715085) (lf 102265050841116) (lf 10805715085) (lf 10805715085)) (lf 8855301943827497320616) (lf 119311307530437) (lf 2023635)) (node (node (lf 32437539397651) (lf 12482838586) (lf 32437539397651) (lf 32437539397651)) (lf 12416524441) (lf 68725718605909) (lf 1148553160883421374)) (node (node (lf 123705863938193) (lf 16107823216) (lf 123705863938193) (lf 123705863938193)) (lf 105015911309487) (lf 6778806307) (lf 3391803)) (node (lf 129204227498147) (lf 1794255) (lf 132507057873125) (lf 3391869)))) (node (node (node (node (lf 319495) (lf 12886007872) (lf 319495) (lf 319495)) (lf 1062952877965025420) (lf 8707854109071898083468) (lf 1957999)) (node (node (lf 46730922074117) (lf 13087604776) (lf 46730922074117) (lf 46730922074117)) (lf 12685090965) (lf 122610110881943) (lf 17114783975)) (node (node (lf 88521223348365) (lf 126456722931776) (lf 88521223348365) (lf 88521223348365)) (lf 68723570745373) (lf 139103053717709) (lf 3482023)) (node (node (lf 55528357404707) (lf 131956428636256) (lf 55528357404707) (lf 55528357404707)) (lf 106115691389105) (lf 108203214782563847118569510) (lf 3342673))) (node (node (node (lf 83572548509830) (lf 16107044871) (lf 83572548509830) (lf 83572548509830)) (lf 35737416622125) (lf 101553901350691461298487312) (lf 8855513644349823500462)) (node (node (lf 47832446984211) (lf 11543314476) (lf 47832446984211) (lf 47832446984211)) (lf 93696104730988573316399126) (lf 48933972287513) (lf 17114833147)) (node (node (lf 12819112095) (lf 15436636262) (lf 12819112095) (lf 12819112095)) (lf 12684992669) (lf 140202833862871) (lf 3490073)) (node (lf 127005875298467) (lf 55531042054213) (lf 62129453998121) (lf 3375457))) (node (node (node (lf 1695889) (lf 13892780056) (lf 1695889) (lf 1695889)) (lf 132504104607919) (lf 14430134419) (lf 958547)) (node (node (lf 84628054252200188107194376) (lf 13893025846) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12953526455) (lf 14967087323) (lf 1139548160517701820)) (node (node (lf 35736342732817) (lf 17046683720) (lf 35736342732817) (lf 35736342732817)) (lf 69823216705583) (lf 123710025212065) (lf 3309867)) (node (lf 101166412513416) (lf 99135754527527676485877828) (lf 59930565189677) (lf 3211631))) (node (node (node (lf 14027071633) (lf 10469572636) (lf 14027071633) (lf 14027071633)) (lf 1466419) (lf 121510599237781) (lf 1728691)) (node (node (lf 102814874558611) (lf 117660227125306) (lf 102814874558611) (lf 102814874558611)) (lf 105016045559963) (lf 53332555767837) (lf 8523849793)) (node (node (lf 123708011454609) (lf 17047347326) (lf 123708011454609) (lf 123708011454609)) (lf 140200551866527) (lf 64328745918501) (lf 3408193)) (node (lf 1053937981860438178) (lf 1925339) (lf 130307900350637) (lf 3383707))))) (node (node (node (node (node (lf 1204359) (lf 10201653272) (lf 1204359) (lf 1204359)) (lf 59926672416805) (lf 6241755205) (lf 139104396091597)) (node (node (lf 10134659219) (lf 123155772080156) (lf 10134659219) (lf 10134659219)) (lf 3959840787) (lf 990909030104334484) (lf 2023543)) (node (node (lf 981886983952629915) (lf 138550948364346) (lf 981886983952629915) (lf 981886983952629915)) (lf 9224218816401005428890) (lf 123709890978005) (lf 8389533761)) (node (node (lf 2617548835) (lf 131955623329876) (lf 2617548835) (lf 2617548835)) (lf 9371810785588751548574) (lf 107598678058756990325784612) (lf 3375433))) (node (node (node (lf 1630343) (lf 1105999) (lf 1630343) (lf 1630343)) (lf 11879702695) (lf 1712335) (lf 61030076833839)) (node (node (lf 10537345173) (lf 117659019165736) (lf 10537345173) (lf 10537345173)) (lf 12617973908) (lf 9076798002144061472918) (lf 16577667257)) (node (node (lf 8117414155484147122316) (lf 1597512) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12685107373) (lf 9298167940976811278492) (lf 3178765)) (node (node (lf 1368103) (lf 138553766936676) (lf 1368103) (lf 1368103)) (lf 869298094524989600) (lf 135255433986214) (lf 3490133))) (node (node (node (lf 9887797112474236461060) (lf 17046757502) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 62125695672361) (lf 1080978823360118928) (lf 7584211025)) (node (node (lf 7896026202252887867526) (lf 125355869110316) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1515577) (lf 123709622509721) (lf 17114816731)) (node (node (lf 12819095703) (lf 17046683715) (lf 12819095703) (lf 12819095703)) (lf 1564735) (lf 140202699579551) (lf 3522847)) (node (lf 1384489) (lf 125908377247941) (lf 109412288176133265261609002) (lf 3424613))) (node (node (node (lf 1695919) (lf 126454038577176) (lf 1695919) (lf 1695919)) (lf 132504104607917) (lf 51132995510293) (lf 1007699)) (node (node (lf 119307817394313) (lf 126456051843126) (lf 119307817394313) (lf 119307817394313)) (lf 1581241) (lf 16846151899) (lf 115457101795695841518534718)) (node (node (lf 53330676293657) (lf 15033172047) (lf 53330676293657) (lf 53330676293657)) (lf 106115691405471) (lf 8302034753247350751392) (lf 3359031)) (node (lf 32438747504683) (lf 745551) (lf 68727060930605) (lf 3424627)))) (node (node (node (node (lf 1597603) (lf 11275395112) (lf 1597603) (lf 1597603)) (lf 130304007577771) (lf 15906513101) (lf 139104127590573)) (node (node (lf 14161240211) (lf 138548935098396) (lf 14161240211) (lf 14161240211)) (lf 1466515) (lf 103367511432038939215151126) (lf 7986798679)) (node (node (lf 51129505521685) (lf 12885491776) (lf 51129505521685) (lf 51129505521685)) (lf 35738222026781) (lf 139103053766813) (lf 3227907)) (node (node (lf 87650737709102135901454371) (lf 125358687682646) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1581121) (lf 15839568068) (lf 3490121))) (node (node (node (lf 40134925950981) (lf 14362001415) (lf 40134925950981) (lf 40134925950981)) (lf 12819226795) (lf 1712209) (lf 140203907735787)) (node (node (lf 954848893111279762) (lf 131952670539816) (lf 954848893111279762) (lf 954848893111279762)) (lf 30239992635415) (lf 48934106603593) (lf 16510550200)) (node (node (lf 6375612447) (lf 14362001475) (lf 6375612447) (lf 6375612447)) (lf 139100906021037) (lf 69825498701911) (lf 3326223)) (node (node (lf 56628540153895) (lf 139653412798566) (lf 56628540153895) (lf 56628540153895)) (lf 811075) (lf 57731273498665) (lf 3424599))) (node (node (node (lf 647185) (lf 100065759117336) (lf 647185) (lf 647185)) (lf 62126769446953) (lf 5704933395) (lf 132507124990128)) (node (node (lf 13745439023113) (lf 139649520484396) (lf 13745439023113) (lf 13745439023113)) (lf 35737953443865) (lf 14564368537) (lf 2072701)) (node (node (lf 1318945) (lf 14227767368) (lf 1318945) (lf 1318945)) (lf 69823350956091) (lf 9371950412022486253726) (lf 3309863)) (node (lf 89464347826477860678582308) (lf 1630279) (lf 16846282987) (lf 3359079))) (node (node (node (lf 3288473609) (lf 92369446043676) (lf 3288473609) (lf 3288473609)) (lf 132503030800529) (lf 102762974708232082422267924) (lf 679987)) (node (node (lf 7969822190145161560200) (lf 105565599039546) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288604825) (lf 9224371956933029675162) (lf 1148555360443678910)) (node (node (lf 106113677910169) (lf 15435874383) (lf 106113677910169) (lf 106113677910169)) (lf 140200686117047) (lf 1013430876934635680) (lf 3506487)) (node (lf 96218878664867) (lf 1679555) (lf 68726792233005) (lf 3449251)))) (node (node (node (node (lf 1105927) (lf 12482723847) (lf 1105927) (lf 1105927)) (lf 846773498580123788) (lf 15906611405) (lf 8855504637150434525356)) (node (node (lf 46730922074131) (lf 102265856147496) (lf 46730922074131) (lf 46730922074131)) (lf 12685090995) (lf 122610110882003) (lf 2023655)) (node (node (lf 103914386186389) (lf 117660629778496) (lf 103914386186389) (lf 103914386186389)) (lf 35738221912093) (lf 139103322218701) (lf 3350935)) (node (node (lf 97867944738979) (lf 139652339056726) (lf 97867944738979) (lf 97867944738979)) (lf 4362592289) (lf 108203214782563847118798918) (lf 3293515))) (node (node (node (lf 40134926082057) (lf 15301640199) (lf 40134926082057) (lf 40134926082057)) (lf 16040583343) (lf 53331750363153) (lf 140203773485287)) (node (node (lf 30238650343447) (lf 102266124582956) (lf 30238650343447) (lf 30238650343447)) (lf 93696104730989123407855638) (lf 48934106505241) (lf 8389615675)) (node (node (lf 86441664369572614550798358) (lf 15301640259) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 16980123837) (lf 105785658228184424664121374) (lf 3408153)) (node (lf 100616656707747) (lf 1613893) (lf 62129454227529) (lf 3162463))) (node (node (node (lf 1187975) (lf 13087473688) (lf 1187975) (lf 1187975)) (lf 132503030849709) (lf 14698586323) (lf 974965)) (node (node (lf 84628054252200188107210772) (lf 13087719478) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1515703) (lf 6376104027) (lf 139105000063196)) (node (node (lf 18143888220177) (lf 15435874376) (lf 18143888220177) (lf 18143888220177)) (lf 34638576148527) (lf 106389051217826615441096736) (lf 3457321)) (node (lf 89464347826477860678565896) (lf 963883583311200390) (lf 62129722712165) (lf 3539303))) (node (node (node (lf 10805715081) (lf 105563585773596) (lf 10805715081) (lf 10805715081)) (lf 8855234388183685070992) (lf 119311307530389) (lf 2023603)) (node (node (lf 50031738724379) (lf 12482895930) (lf 50031738724379) (lf 50031738724379)) (lf 1531963) (lf 51133398294557) (lf 9408965512754617893054)) (node (node (lf 123708011454621) (lf 16912449615) (lf 123708011454621) (lf 123708011454621)) (lf 105015911309471) (lf 7181492323) (lf 3440955)) (node (lf 129205167038635) (lf 1925327) (lf 139104396091627) (lf 3416479)))) (node (node (node (node (lf 581639) (lf 1105987) (lf 581639) (lf 581639)) (lf 3288719403) (lf 663631) (lf 62129856929895)) (node (node (lf 46731190509573) (lf 11274879016) (lf 46731190509573) (lf 46731190509573)) (lf 12617973938) (lf 9076798002144061571270) (lf 17114783959)) (node (node (lf 121506840682645) (lf 131954281152576) (lf 121506840682645) (lf 121506840682645)) (lf 12953559227) (lf 139103053717661) (lf 3514795)) (node (node (lf 24741763391493) (lf 138553498501216) (lf 24741763391493) (lf 24741763391493)) (lf 869299194305118384) (lf 108203214782563297027211302) (lf 3375445))) (node (node (node (lf 92368641532038) (lf 16107233392) (lf 92368641532038) (lf 92368641532038)) (lf 35737416622121) (lf 132506252353741) (lf 9372026984762365821102)) (node (node (lf 47832447049751) (lf 13892943916) (lf 47832447049751) (lf 47832447049751)) (lf 9076653869361651925158) (lf 53332287234073) (lf 16980599019)) (node (node (lf 14966595743) (lf 16107044931) (lf 14966595743) (lf 14966595743)) (lf 16980091053) (lf 123710025162911) (lf 3522841)) (node (lf 6715398561535624495238) (lf 46734143692805) (lf 1925227) (lf 3440993))) (node (node (node (lf 1302663) (lf 116558433779736) (lf 1302663) (lf 1302663)) (lf 106114751766697) (lf 14698569875) (lf 958515)) (node (node (lf 101715631349909) (lf 116560447045686) (lf 101715631349909) (lf 101715631349909)) (lf 12416639145) (lf 14832853203) (lf 139104060407996)) (node (node (lf 53328528777233) (lf 14227767375) (lf 53328528777233) (lf 53328528777233)) (lf 69823216672815) (lf 123709890961617) (lf 3391789)) (node (lf 828759099802173576) (lf 99135754527523827993837576) (lf 68726792478765) (lf 3441009))) (node (node (node (lf 14027202705) (lf 10469629980) (lf 14027202705) (lf 14027202705)) (lf 3959873587) (lf 119311307415701) (lf 137455463973042)) (node (node (lf 120409073885339) (lf 123157785346106) (lf 120409073885339) (lf 120409073885339)) (lf 7010609527555859234970) (lf 68725987057693) (lf 8523751521)) (node (node (lf 7084274890716363292816) (lf 117661971955796) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200551833775) (lf 59930162274341) (lf 3440961)) (node (lf 1053944579064430763) (lf 1053962173398220994) (lf 139104127639725) (lf 3441023))))) (node (node (node (node (node (lf 1335431) (lf 10469212167) (lf 1335431) (lf 1335431)) (lf 90673421238059478307651620) (lf 5167947789) (lf 139104396091565)) (node (node (lf 10403094675) (lf 125354795368476) (lf 10403094675) (lf 10403094675)) (lf 1499315) (lf 990910679573102740) (lf 8523800679)) (node (node (lf 981886983952621714) (lf 139650460008506) (lf 981886983952621714) (lf 981886983952621714)) (lf 9224227823600260169882) (lf 139103322218715) (lf 8389402689)) (node (node (lf 2885984291) (lf 138552693194836) (lf 2885984291) (lf 2885984291)) (lf 9371810785588751483038) (lf 107598678076773038304034852) (lf 3408201))) (node (node (node (lf 1122313) (lf 1695879) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 1695943) (lf 69826438291503)) (node (node (lf 117108525703317) (lf 123156577386536) (lf 117108525703317) (lf 117108525703317)) (lf 1499191) (lf 9076798001593970114710) (lf 2015448)) (node (node (lf 8117414157133615890572) (lf 1597519) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12685107357) (lf 9298167940976408625308) (lf 3162383)) (node (node (lf 30239321546787) (lf 139653278580836) (lf 30239321546787) (lf 30239321546787)) (lf 565315) (lf 1108016365720617126) (lf 3539285))) (node (node (node (lf 95118293082253) (lf 85772107743256) (lf 95118293082253) (lf 95118293082253)) (lf 35737416605713) (lf 1728595) (lf 111225344864161882050265136)) (node (node (lf 7896026205551422750854) (lf 126455380754476) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35737953558569) (lf 14564384921) (lf 17114816699)) (node (node (lf 14966579351) (lf 17047249022) (lf 14966579351) (lf 14966579351)) (lf 35738356244535) (lf 8265145767599913156766) (lf 3178785)) (node (lf 26940786663461) (lf 116561924366530) (lf 16040960235) (lf 3457381))) (node (node (node (lf 927837191354318982) (lf 131951596797976) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030833297) (lf 102762974726248130400632900) (lf 1007667)) (node (node (lf 7969822190145161576596) (lf 131953610063926) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416524441) (lf 14967070875) (lf 140204578824383)) (node (node (lf 87046201075363972919820304) (lf 15034081376) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 140200686117051) (lf 1013431976714764448) (lf 3408183)) (node (lf 32438613270563) (lf 876623) (lf 68726792429645) (lf 3506547)))) (node (node (node (node (lf 106663500726406) (lf 11543830572) (lf 106663500726406) (lf 106663500726406)) (lf 130304812884139) (lf 14832738501) (lf 130307497500845)) (node (node (lf 7748434236364146507923) (lf 139648446742556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550856883) (lf 103367511405016791359471638) (lf 7986798647)) (node (node (lf 51129237020685) (lf 12885549120) (lf 51129237020685) (lf 51129237020685)) (lf 68723839311931) (lf 123709890928845) (lf 3252619)) (node (node (lf 11476983971) (lf 126458199326806) (lf 11476983971) (lf 11476983971)) (lf 4362592317) (lf 1876164) (lf 3539273))) (node (node (node (lf 22541666230281) (lf 14362402902) (lf 22541666230281) (lf 22541666230281)) (lf 16040452267) (lf 53331750395977) (lf 140203907735783)) (node (node (lf 1237015) (lf 138549740404776) (lf 1237015) (lf 1237015)) (lf 34638307581975) (lf 48934106603545) (lf 1769656)) (node (node (lf 6375596059) (lf 14362894422) (lf 6375596059) (lf 6375596059)) (lf 139100906021021) (lf 53332690001951) (lf 3457297)) (node (node (lf 56628540137507) (lf 138554572243056) (lf 56628540137507) (lf 56628540137507)) (lf 1614019) (lf 62129454243913) (lf 3473751))) (node (node (node (lf 647199) (lf 102264782405656) (lf 647199) (lf 647199)) (lf 91882494582086001678942224) (lf 6107619411) (lf 1085498367919390896)) (node (node (lf 31337759301653) (lf 102266795671606) (lf 31337759301653) (lf 31337759301653)) (lf 12953526455) (lf 15101272217) (lf 114852565098911132447113276)) (node (node (lf 18144022470681) (lf 14362001480) (lf 18144022470681) (lf 18144022470681)) (lf 35738356211759) (lf 1843297) (lf 3375401)) (node (lf 89464347790445215167578120) (lf 56630687899719) (lf 16040943787) (lf 3408231))) (node (node (node (lf 5435957257) (lf 94568469331996) (lf 5435957257) (lf 5435957257)) (lf 132504104607889) (lf 102762974726248130400518164) (lf 111830139851395718072385586)) (node (node (lf 1269787) (lf 12482797626) (lf 1269787) (lf 1269787)) (lf 12953526441) (lf 1810525) (lf 1148555360443547838)) (node (node (lf 123708011454623) (lf 15436734566) (lf 123708011454623) (lf 123708011454623)) (lf 140200686117039) (lf 6913040483) (lf 3522871)) (node (lf 102816082665643) (lf 1794253) (lf 110016382146554406048989228) (lf 3187075)))) (node (node (node (node (lf 73735) (lf 12483354682) (lf 73735) (lf 73735)) (lf 1062952877965025450) (lf 14832738445) (lf 9298240007368015970476)) (node (node (lf 15944596496389) (lf 105564391079976) (lf 15944596496389) (lf 15944596496389)) (lf 12416606357) (lf 119311441748167) (lf 2023639)) (node (node (lf 121506572230805) (lf 123158187999296) (lf 121506572230805) (lf 121506572230805)) (lf 68723839311917) (lf 123709890863261) (lf 3416479)) (node (node (lf 24741763391523) (lf 125359358771296) (lf 24741763391523) (lf 24741763391523)) (lf 4362477601) (lf 108203214782563847118798886) (lf 3342667))) (node (node (node (lf 79790579942186610048679940) (lf 15301927012) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1450033) (lf 62127843385361) (lf 140203773485231)) (node (node (lf 47830836387863) (lf 105564659515436) (lf 47830836387863) (lf 47830836387863)) (lf 93696104703966975552176150) (lf 53332287332425) (lf 8523833403)) (node (node (lf 10805829787) (lf 15302418532) (lf 10805829787) (lf 10805829787)) (lf 139101174472877) (lf 123710025195735) (lf 3424537)) (node (lf 127004935774371) (lf 46734412161093) (lf 62129454227497) (lf 3211615))) (node (node (node (lf 1302673) (lf 10201137176) (lf 1302673) (lf 1302673)) (lf 106114751783081) (lf 14295916691) (lf 1007733)) (node (node (lf 84628054252196339615170568) (lf 12214403126) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 106115288719529) (lf 6241869907) (lf 139105000063164)) (node (node (lf 35736342732825) (lf 16107044936) (lf 35736342732825) (lf 35736342732825)) (lf 34638576148511) (lf 123710025212121) (lf 3506473)) (node (lf 828759099802173576) (lf 1035941177349128326) (lf 62129722712109) (lf 3441003))) (node (node (node (lf 14026940553) (lf 10469531676) (lf 14026940553) (lf 14026940553)) (lf 8855301943827497287824) (lf 117112149942421) (lf 2056403)) (node (node (lf 102815008792731) (lf 13893058618) (lf 102815008792731) (lf 102815008792731)) (lf 94905178124558541550665770) (lf 53332555767885) (lf 8523849841)) (node (node (lf 106113677861009) (lf 16913129596) (lf 106113677861009) (lf 106113677861009)) (lf 140200551866551) (lf 6913024035) (lf 3522875)) (node (lf 102816082649251) (lf 1794243) (lf 132507057873069) (lf 3441021)))) (node (node (node (node (lf 1122439) (lf 1597575) (lf 1122439) (lf 1122439)) (lf 4228259887) (lf 647239) (lf 62129856929839)) (node (node (lf 10268876947) (lf 11274936360) (lf 10268876947) (lf 10268876947)) (lf 103366442500244) (lf 8191327264458147414166) (lf 17114783927)) (node (node (lf 121506572181645) (lf 138551351017536) (lf 121506572181645) (lf 121506572181645)) (lf 106115557187757) (lf 139103053652125) (lf 3522821)) (node (node (lf 55528357437477) (lf 139653010145376) (lf 55528357437477) (lf 55528357437477)) (lf 869299194305118368) (lf 135255904018630) (lf 3391829))) (node (node (node (lf 24740957921293) (lf 16912449543) (lf 24740957921293) (lf 24740957921293)) (lf 62125695688745) (lf 132505178579089) (lf 9372022478413690945710)) (node (node (lf 118209782161559) (lf 116559775957036) (lf 118209782161559) (lf 118209782161559)) (lf 9076653869361651925142) (lf 123709622509781) (lf 16980599003)) (node (node (lf 10671579287) (lf 16107724912) (lf 10671579287) (lf 10671579287)) (lf 16980091037) (lf 140202833862815) (lf 3391773)) (node (lf 8486285992611741450374) (lf 55530236715013) (lf 7449976939) (lf 3514795))) (node (node (node (lf 1433735) (lf 117657945423896) (lf 1433735) (lf 1433735)) (lf 97318390276241) (lf 8043744303020015894674) (lf 974947)) (node (node (lf 119307817394325) (lf 117659958689846) (lf 119307817394325) (lf 119307817394325)) (lf 12416639129) (lf 16846135515) (lf 2089087)) (node (node (lf 53330676293661) (lf 14228774996) (lf 53330676293661) (lf 53330676293661)) (lf 69823216672799) (lf 123709890961569) (lf 3440941)) (node (lf 101166882300040) (lf 99135754527527676485877768) (lf 68727060930661) (lf 3482023))) (node (node (node (lf 7674638256168252833928) (lf 13892812828) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691405347) (lf 990910679573217476) (lf 8389566565)) (node (node (lf 120409073868947) (lf 125356808634426) (lf 120409073868947) (lf 120409073868947)) (lf 9224227824150620029098) (lf 68725718556749) (lf 8523751489)) (node (node (lf 8264866511433774596240) (lf 123159530176596) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200551833759) (lf 107598678076773038304280644) (lf 3522881)) (node (lf 1053944579064422562) (lf 1679437) (lf 139104396091621) (lf 3473791))))) (node (node (node (node (node (lf 1335443) (lf 10470088732) (lf 1335443) (lf 1335443)) (lf 90673421238059478307602444) (lf 14027432133) (lf 132507057627309)) (node (node (lf 10403111059) (lf 126454307012636) (lf 10403111059) (lf 10403111059)) (lf 1532083) (lf 1761367) (lf 8523800663)) (node (node (lf 1286173) (lf 12885450816) (lf 1286173) (lf 1286173)) (lf 1548349) (lf 123709890977949) (lf 7584096321)) (node (node (lf 3422871587) (lf 139652204838996) (lf 3422871587) (lf 3422871587)) (lf 9371810785588483047582) (lf 15839568068) (lf 3424585))) (node (node (node (lf 22541666164741) (lf 14227767303) (lf 22541666164741) (lf 22541666164741)) (lf 16040468655) (lf 1827023) (lf 110621361578709332567638062)) (node (node (lf 14295441557) (lf 125355600674856) (lf 14295441557) (lf 14295441557)) (lf 31339772698647) (lf 1777753) (lf 2015416)) (node (node (lf 1302559) (lf 14227767363) (lf 1302559) (lf 1302559)) (lf 16980091067) (lf 1826911) (lf 3211535)) (node (node (lf 56627600613411) (lf 131956831289446) (lf 56627600613411) (lf 56627600613411)) (lf 581699) (lf 62129454243941) (lf 3359063))) (node (node (node (lf 112711552966797) (lf 92369177608216) (lf 112711552966797) (lf 112711552966797)) (lf 62126769446957) (lf 5839167571) (lf 132507192107217)) (node (node (lf 1253401) (lf 131952938975276) (lf 1253401) (lf 1253401)) (lf 35737953558553) (lf 15101272277) (lf 16846250171)) (node (node (lf 14966841503) (lf 647240) (lf 14966841503) (lf 14966841503)) (lf 35738356244527) (lf 9371954918371161129118) (lf 3359011)) (node (lf 22542605918217) (lf 125358017388738) (lf 16846266603) (lf 3506533))) (node (node (node (lf 1187857) (lf 138548666662936) (lf 1187857) (lf 1187857)) (lf 106114751733905) (lf 102762089264516544363790356) (lf 811091)) (node (node (lf 7969822186296669536392) (lf 138550679928886) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1515689) (lf 14698569883) (lf 140203773386943)) (node (node (lf 106113677910173) (lf 15301640271) (lf 106113677910173) (lf 106113677910173)) (lf 106115691372719) (lf 1013431976714698912) (lf 3424567)) (node (lf 58827831877675) (lf 12175328519692063703106) (lf 68726792429613) (lf 3539315)))) (node (node (node (node (lf 2483200005) (lf 12214255623) (lf 2483200005) (lf 2483200005)) (lf 130304812916909) (lf 15906480325) (lf 139104127393965)) (node (node (lf 1220629) (lf 94569274638376) (lf 1220629) (lf 1220629)) (lf 12550824099) (lf 103367511432038939215052822) (lf 7986667575)) (node (node (lf 85837127663781805736280084) (lf 13893107776) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 33539064438813) (lf 139103322218709) (lf 3293443)) (node (node (lf 12013854883) (lf 131955757547606) (lf 12013854883) (lf 12013854883)) (lf 4362592313) (lf 15839568068) (lf 3195211))) (node (node (node (lf 40133852274697) (lf 15033171975) (lf 40133852274697) (lf 40133852274697)) (lf 12819226791) (lf 62127843418185) (lf 132507192058031)) (node (node (lf 30238247673875) (lf 139649252048936) (lf 30238247673875) (lf 30238247673875)) (lf 93694038668630720082395158) (lf 53332287348809) (lf 2056315)) (node (node (lf 4228112407) (lf 15033172035) (lf 4228112407) (lf 4228112407)) (lf 12953559213) (lf 69825364451415) (lf 3490065)) (node (node (lf 56628540203047) (lf 139654083887216) (lf 56628540203047) (lf 56628540203047)) (lf 1630403) (lf 62129454243881) (lf 3490135))) (node (node (node (lf 647215) (lf 105563317338136) (lf 647215) (lf 647215)) (lf 97318524526761) (lf 5839151123) (lf 132507124760752)) (node (node (lf 31337759301641) (lf 105565330604086) (lf 31337759301641) (lf 31337759301641)) (lf 12416639145) (lf 1008925627905638552) (lf 139105067180253)) (node (node (lf 35736342749213) (lf 15033172040) (lf 35736342749213) (lf 35736342749213)) (lf 35738356211743) (lf 53332690051153) (lf 3408169)) (node (lf 89464347826474012186542088) (lf 98530627489893313900199942) (lf 1126030764565946538) (lf 3457383))) (node (node (node (lf 82209907429036952849055752) (lf 100066027552796) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7084346957107568115856) (lf 121510599237843) (lf 2056439)) (node (node (lf 32437673631771) (lf 13087752250) (lf 32437673631771) (lf 32437673631771)) (lf 12953526425) (lf 53332555817045) (lf 1148555359906676926)) (node (node (lf 106113677893777) (lf 16107044943) (lf 106113677893777) (lf 106113677893777)) (lf 140200686117023) (lf 7181475939) (lf 3359035)) (node (lf 102815948431523) (lf 1925325) (lf 110016824881924623630434348) (lf 3219847)))) (node (node (node (node (lf 188423) (lf 12885426183) (lf 188423) (lf 188423)) (lf 1062952877763674252) (lf 15906480269) (lf 9298226494919463764140)) (node (node (lf 46731190542357) (lf 11274838056) (lf 46731190542357) (lf 46731190542357)) (lf 12685041813) (lf 122610110881991) (lf 2023607)) (node (node (lf 121508719730843) (lf 125357211287616) (lf 121508719730843) (lf 121508719730843)) (lf 68723839311901) (lf 139103322218653) (lf 3449251)) (node (node (lf 55528088969251) (lf 126458870415456) (lf 55528088969251) (lf 55528088969251)) (lf 96716463925156082222497824) (lf 108203214755541699262988326) (lf 3178833))) (node (node (node (lf 92919001391241) (lf 15436144742) (lf 92919001391241) (lf 92919001391241)) (lf 26941189365801) (lf 101553901283135817486237712) (lf 140203773452463)) (node (node (lf 47832447000599) (lf 13087637548) (lf 47832447000599) (lf 47832447000599)) (lf 93696104730989123407757334) (lf 53332287332377) (lf 8255266875)) (node (node (lf 10805829783) (lf 15435874371) (lf 10805829783) (lf 10805829783)) (lf 139101174472861) (lf 140202833862875) (lf 3473689)) (node (lf 127005338427555) (lf 55530505183301) (lf 57731139051561) (lf 3318163))) (node (node (node (lf 1433745) (lf 10201194520) (lf 1433745) (lf 1433745)) (lf 132503030849705) (lf 14698602707) (lf 958563)) (node (node (lf 84628054252200188107210760) (lf 12214460470) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 106115288719513) (lf 6376087579) (lf 139104999932092)) (node (node (lf 53328528777241) (lf 16912449608) (lf 53328528777241) (lf 53328528777241)) (lf 69823216705591) (lf 123710025212113) (lf 3522857)) (node (lf 101166882300070) (lf 8486466157489704943750) (lf 68726792478821) (lf 3309933))) (node (node (node (lf 11879587985) (lf 13087506460) (lf 11879587985) (lf 11879587985)) (lf 8855301943827363070096) (lf 121510599237829) (lf 2056371)) (node (node (lf 120407194837147) (lf 116560715481146) (lf 120407194837147) (lf 120407194837147)) (lf 94905178124558541550665754) (lf 68725987057749) (lf 8523849825)) (node (node (lf 123708011454617) (lf 17046683727) (lf 123708011454617) (lf 123708011454617)) (lf 140200551866543) (lf 1876069) (lf 3375425)) (node (lf 129205167022243) (lf 1925315) (lf 139104127639781) (lf 3473789)))) (node (node (node (node (lf 1237127) (lf 589831) (lf 1237127) (lf 1237127)) (lf 7449468971) (lf 778319) (lf 69826572574823)) (node (node (lf 10537312403) (lf 13892911144) (lf 10537312403) (lf 10537312403)) (lf 12349489300) (lf 9076798002144061571222) (lf 16577781975)) (node (node (lf 8117414157133615939732) (lf 139650862661696) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557187741) (lf 8265136760400524181660) (lf 3547567)) (node (node (lf 55528088969221) (lf 126459138850916) (lf 55528088969221) (lf 55528088969221)) (lf 869299194305052832) (lf 135255904018598) (lf 3424597))) (node (node (node (lf 24740957888517) (lf 16912539772) (lf 24740957888517) (lf 24740957888517)) (lf 35737416605737) (lf 132506252353681) (lf 1974385)) (node (node (lf 6715326495144419672198) (lf 117659287601196) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 9076626847213796245654) (lf 14564384981) (lf 16980598971)) (node (node (lf 12819095707) (lf 16912449603) (lf 12819095707) (lf 12819095707)) (lf 139100905906333) (lf 140202699612375) (lf 3440925)) (node (lf 8486322024707362447494) (lf 55531042086981) (lf 7315742763) (lf 3375461))) (node (node (node (lf 1433759) (lf 123155503644696) (lf 1433759) (lf 1433759)) (lf 132503030833321) (lf 1744981) (lf 974931)) (node (node (lf 119307280490633) (lf 123157516910646) (lf 119307280490633) (lf 119307280490633)) (lf 12953526441) (lf 14832853147) (lf 8523833439)) (node (node (lf 35736342700049) (lf 14362001487) (lf 35736342700049) (lf 35736342700049)) (lf 106115691405495) (lf 123709622460577) (lf 3522861)) (node (lf 1400875) (lf 99135754527527676485861384) (lf 62129722662989) (lf 3359091))) (node (node (node (lf 1543675923) (lf 116558702215196) (lf 1543675923) (lf 1543675923)) (lf 3691405331) (lf 990910679573217428) (lf 8389566549)) (node (node (lf 837756402579759250) (lf 126456320278586) (lf 837756402579759250) (lf 837756402579759250)) (lf 9224227824150620029082) (lf 51132995575837) (lf 8523620417)) (node (node (lf 8265006124671624773776) (lf 125358553464916) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 7084410014100092207262) (lf 107598678076773038304280612) (lf 3547567)) (node (lf 1417261) (lf 7315529805) (lf 132507057823949) (lf 3506559))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfea4d9c6730535 0x11b24dac50b0a3a 0x1232233c4670cb2 0x11b634780b70962) (w 0x23dc4dbc3b908c9 0x1924dcc8f111fa 0xfea4ddc17102d2 0x1d824dec6c10d86)) (q (w 0x14412687250fda 0x43898710849b 0x1d8619989b28e23 0x1b4a4dfc3330da9) (w 0x1fa43c849c18a1e 0x1fa600083e70e16 0xdfa4e1c08f0541 0x16224e2c05500ae))) (q (q (w 0x144c1fd49c78bfa 0x1fcc3ce49c98a0a 0x142428c83fa9397 0x1df638f877c939b) (w 0x1c2a4e7c7dd0f89 0x1c9a385c0010e1a 0x402887090fde 0xfc07880ef0e1b)) (q (w 0x1a9a4e8c111021e 0x1fac3bd49d385a6 0x275e3fc876293ab 0xe5c15889d98eee) (w 0x1a34162823f0356 0x1f2e3fc87ca93b7 0x15fc2ca89dd8f7e 0x1a342b6819d0356)))) (q (q (q (w 0x278617386a693bf 0x7724f1c07303b9 0xb7c1cd49e5806e 0x27a6053829e93cf) (w 0xa7a4f5c43f0acd 0x132c35449ed8146 0x1fc63f987f093df 0x1a9a38dc71b0f45)) (q (w 0x18042c447a38d22 0x27ce17487a293e3 0x1924fac2e30d4d 0xbac1b7826913ca) (w 0x144389872a93cb 0x165433482b48e27 0xc94150472b8d1a 0x27e605482a093ef))) (q (q (w 0x1a9a4fdc7df0cd9 0x1a444f049fd85d2 0x28063f9873293ff 0x1652501c4510935) (w 0x195c3298a058356 0x2826229867a940f 0x1eaa505c3c30b0d 0x1d9a3d5c7fb0fd6)) (q (w 0xa2400647678fd6 0x4f404380be8ff7 0x283e14282bc941b 0x1db2508c2850535) (w 0x1a54355476d8e3e 0x19e414f4a13898a 0x285e193829a942b 0x286614580a10539))))) (q (q (q (q (w 0x16723fdc7fb0535 0x11442504a1b8b8a 0x287e17489ee943b 0x11fa510c6930d4d) (w 0xa2c14f4a238a1e 0x1ae436a4a258142 0x28a628d86d6944f 0x1a92511c4c71445)) (q (w 0x144423f4a2b898e 0x28be2fc8588945b 0x1632518c6710d49 0x1a4c3524a3388e2) (w 0x28de34886a4946b 0x30251cc673053d 0x28ee15d82bf0286 0x28f614282d3053d))) (q (q (w 0xa7c51fc6730d4d 0x1e3a521c2e31483 0x1441f387270fde 0x1d8c3fc8730948b) (w 0x291e14c86a68ec7 0x22e2524c4c70d59 0xa2414d4a4b847e 0x208449187fa949b)) (q (w 0x1a5425f86a88ff7 0x29460a08100949f 0x1d32529c6bb0cf5 0xa241504a5593ae) (w 0x29661a289da94af 0x1aa252dc2e70d59 0x297e1698a5d8d2e 0x39a530c2690c9d)))) (q (q (q (w 0x9a40ed4a63814e 0x299e33b829a94cb 0x29a647788150019 0x1d743e1c7eb0f85) (w 0x29ae22a808c8ebb 0x29b6414895d00c9 0x29be22386810cd9 0xa6a494c9290019)) (q (w 0x9a44634a71850e 0x97c48d4a73916a 0x752539ca7304b6 0xa720eac25b05be) (w 0x29de1458a75813a 0x1d6a53cc3330539 0x1a6c24f475b8fe6 0x29f6223846a94f7))) (q (q (w 0x1b5436d86bb1399 0x2a0630286d494ff 0x179c103875d0b09 0x2a0e1b282fe8ebb) (w 0x192542c7f30f81 0x1c7c3a0425584aa 0x2a1e09c80648e83 0x1f743d04a89844a)) (q (w 0xd8c0324a8b8f8a 0x5dc26680e886c7 0x1fde3ee87f6951b 0xf5e349869507ad) (w 0x165a547c70312a9 0x1b141824a9193ba 0x2a5631686ea9527 0x1ab254bc6b90da5)))))) (q (q (q (q (q (w 0xcec14d4a99899a 0x103c20686d29537 0x2a7e27686d2953b 0x1fcc39e4aa18ba2) (w 0x2a8e30585888e7b 0x192552c33b0541 0x9a40ee4aa78456 0xdb41b780649553)) (q (w 0x146c19b86d69557 0x2abe35e83fa955b 0xb9c14d4ab18d76 0x2ad61ba82bc9567) (w 0x19255bc32d0dad 0x4e4553424f849e 0x4d4553c2ff0606 0xd861b083629573))) (q (q (w 0xd8e35f86c51361 0x2aee1a1835105fe 0x1bb255ec1ef0605 0x246a55fc5390d36) (w 0x192560c9170bfa 0x2302561c37706f2 0x240a562c99b062a 0xdc417e4ac78612)) (q (w 0x2b2619182fe86e3 0xdc23c7c78f07cd 0xdcc17f437183da 0xdc61b8806501ea) (w 0xdce34483570565 0x1fd43cfc7eb0f3d 0x8c411381da9597 0x2b3e35a82f4959b)))) (q (q (q (w 0x1b61ed806d07b1 0x2aba568c4470915 0x1b6c36b85f30c06 0x6bc0d6870c955f) (w 0x2b4e15982b10172 0x2b56136825900c9 0x161a54ac6b91529 0x95c0324ad78be2)) (q (w 0x14d422b849a95b3 0x2b76314859c95b7 0x192256fc5f30c91 0x18ac56f4ae18c52) (w 0x2b8e29c86e895bf 0x289a572c3330dad 0x114c2414ae78666 0x4ec03b806495d3))) (q (q (w 0x2bb618d8a7095d7 0x2bbe04284df0201 0x12123d3c7f90f4d 0x2ba2578c50f098e) (w 0x10345584ae98a12 0x73a579caaf0daa 0x72a57ac1ab0b62 0xac257bc5ab0356)) (q (w 0x272257cc68d0356 0x272636d86d50d76 0xf7257dc0bd057d 0x1cd257ec5b90862) (w 0x2c061cb8aff93aa 0x269239cc7bd0e71 0x6340fe4b038b12 0xd4c15842298452))))) (q (q (q (q (w 0x11c10c4b058352 0x2c260cd81d2960f 0x1aa2585c6090b11 0xcc06c4b0d899a) (w 0x119a588c4b9161f 0x55c5874b138766 0x26d419b86da961f 0x2c561dc8466936b)) (q (w 0x264c58bc3b914f9 0x2c5258cc4c112b2 0x129c58c4b15896a 0x160c333846a9633) (w 0x15b42f0857e9637 0x2c7e27c8b14963b 0x2c8625b816301a5 0x2c8e1dc85b30b09))) (q (q (w 0x29bc3cd87f90fbd 0x15b4223868b08d6 0x29be20a82188fbf 0x21a45598033115d) (w 0x264c21884c507be 0x11ac58c8447133a 0x1c5438c87850f42 0x16144d787c10f8a)) (q (w 0xee434085d10c06 0x15b42be4b19894e 0x2c9e542874e964b 0x28043ce4b298b0a) (w 0x58c58a80d91403 0x272436d899d09da 0x272625c8979128a 0x55411f8b0101b1)))) (q (q (q (w 0xcf419d888d1196 0xcc25c89c9060e 0x1d4c3ee87369657 0xcc0e980d9165b) (w 0x2c6a597c24b0596 0x1e76340879d0f82 0x119a3c8c79107cd 0xb0c35347c189da)) (q (w 0x2782599c66f1663 0xcc4e44b358cde 0xb8c58c8869123e 0x22bc35386a505d2) (w 0x2ac433b866f166a 0x2ccc35c894512f2 0x21a401981d29393 0x232c17488af047e))) (q (q (w 0xcec48f86a713c2 0x1c543a789c90666 0x1ae41dc866f0f3a 0xd1459547159666) (w 0xb8c4748869123e 0x183c54d82d305d2 0x241433b819d1196 0x25144bc8ab10d7e)) (q (w 0x1c5638a8b330d72 0x1c543cec9e1115d 0x1a9a38ac6b90cde 0x27543a849c98cde) (w 0x223419e82a093ab 0x27241748869012e 0x2c6635c8677011e 0x2c6438a84a70d49))))))) (q (q (q (q (q (q (w 0x16dc3ce47158cde 0x1c5635c866f0e2a 0x6ac57c8a5503a1 0x2ac258cc27b068a) (w 0x26944a289791616 0x2c3a38ac6b90e2a 0x10442c74b2b812e 0x2cce16f829a8823)) (q (w 0x1b6a59bc7eb0ea1 0x2562204c40b0812 0x296238ac6b90e2a 0x1d4a59cc9ab04f6) (w 0x11c10b4b3b8e32 0x2ce659c88e8967b 0xe7a59fc1410209 0x15402f814704e6))) (q (q (w 0x267425e85670a96 0x25e40aa8157123e 0x2a4446439f8296 0x103c23e8483073e) (w 0x29fc2048aaf0c1e 0x273455886bd0cea 0x1aec4a28715130e 0x11f21cfc6b912f2)) (q (w 0x247a557c56b080e 0x22340aa8b418666 0xe7e35c839f067a 0x132633a84c9155d) (w 0x19d423e80e10905 0x103c19e8a7e81c3 0x2ac435d89cd01c2 0x25144bc8715130e)))) (q (q (q (w 0x5745a04b438d72 0x103c53f8b43111a 0x21a4264899d01c2 0x261c4e68ab1073e) (w 0x25e435d89450e2a 0xe7e0e1814b0d72 0x29fa557c675155d 0x2d0619e8483081e)) (q (w 0xb7c4468155123d 0x120c07088690152 0x1c544c389cd0cea 0x22bc4bc86bb128a) (w 0x21a2070c6b9073e 0xb9448f888d02aa 0x103c53f8333067a 0x25144bc8ab101c2))) (q (q (w 0xe7c4578715130e 0x21408240e18d72 0x105c090813f024a 0x247c4da8337073a) (w 0x25140ab8163111a 0x152a1cfc14b12f2 0x102c1ce8567028e 0x12f407086bd0da2)) (q (w 0x1aec4e6814b155e 0x25e45588715130e 0x29fa4dac6b9128a 0xe7c4ce89b50666) (w 0x1c544c389cd01c2 0x1afc4a289791562 0xe7e35c86bb0d7a 0x223419e80a90539))))) (q (q (q (q (w 0x19dc1cf891f02aa 0x38435c8715130e 0x19d40528b40873f 0x1aec4e6839f10d2) (w 0x25e45588715130e 0xa724dac6b9128a 0x57448f8333014e 0x13244ce89b5111a)) (q (w 0x52c070839f10d2 0x261c4e68ab10cee 0x25e435d89450e2a 0x132c23f40e18d72) (w 0x261c4e68675014e 0x25e435d89450e2a 0xbc44f7439f8d72 0x26d617789ee8993))) (q (q (w 0x2abe1e6856d0b25 0x16dc4d286091415 0x2ac44ac8b35115e 0x1c544c3894512f2) (w 0x19bc5234a0b8d72 0x1aec4e686750906 0x25e438a898714fe 0xaf25a0c6b9128a)) (q (w 0xd1405688e905a6 0x1cdc1cb80d70686 0x1d4c38b87190ef6 0xb2c0ce81d30ea2) (w 0xcec48f88cb047e 0x269425d80330666 0xc1c5a083c312b2 0x241433b866f14fe)))) (q (q (q (w 0x25144bc8ab10d7e 0x21a40708715130e 0x1c5e50586b9073e 0x19dc38cc2e30535) (w 0x2564597891f0ea3 0x120c0ce84a7011e 0x26bc4d288cb08fa 0x1b44304860f081e)) (q (w 0x2ac433a87170c06 0x251438a8987139a 0x21a407089790d76 0x38650586b9073e) (w 0x22ba1cfc72700a1 0x38635c80e1166a 0x131c51182990d51 0x1c544c386750cde))) (q (q (w 0x1c5e35c80e1133a 0x11f238fc71f0e75 0x1c5c53f840f098e 0x261c4e68ab10cea) (w 0x25e435d89450e2a 0x38635c80e1133a 0x2c3a38bc7eb0e69 0x1fdc3e247278976)) (q (w 0x1cee23d858c8e6b 0x1d4e130825100c9 0xaca3e2c3cd0b2d 0x28ea3fbc0b70d1e) (w 0x130435441b38366 0x1b345658468939b 0x19ac2344a0b8cfe 0x2ac61dc8b2494ff)))))) (q (q (q (q (q (w 0x1c32565c1a3057d 0x11a2587c0b3015e 0x27643fb4b258cc6 0xb1c1a2827b072e) (w 0x19fc27b846893b3 0x15cc2ba87e8965f 0x19cc192829a966b 0x11ac545857c9683)) (q (w 0x2d0e22384ab0772 0x12025a2c3310545 0xa825a3c29f0cf2 0x8bc5434b498cf2) (w 0xf7215ec2bf057a 0xbb43564a878866 0x2d3617186ac9697 0x2ce634986971671))) (q (q (w 0x16ac57b8b270afd 0xb4c5074b4f8ada 0xa1c19182a0941f 0x1e563ca83e696a3) (w 0x1aaa5a9c2df0545 0x1f2c3a64b558d26 0x2d663b180d696af 0x23a25adc25b0735)) (q (w 0xa8a5aec9930d1e 0x1a344744b5f85ce 0x180c3694b619356 0x12243d3878296c7) (w 0x1a6433d4b6587b2 0x1a64316859c96cf 0x2dae05780d496d3 0x12225b6c0ad0919)))) (q (q (q (w 0x64a294c44d0a52 0x7bc1094b6f83de 0x2dce2e681f896e3 0x23be36288ef1379) (w 0x14824dec81500c9 0x167a290c52507da 0x2dd634c85258c5a 0x2dde2f385e31341)) (q (w 0x193a5bcc4470919 0x1bba5bdc4290846 0x192377c6f10cde 0x952378c37b06fa) (w 0xd9c032425584ce 0x136424d426786d2 0x111c2344b7d89b6 0x199c230858296ff))) (q (q (w 0x2e061d9858a88c3 0x23e25c1c6070c99 0x2e1647d89050a56 0x2e1e26e84df05fd) (w 0xbee180867705f5 0xc0624e86710945 0x127621384230ad1 0x128e02b80550711)) (q (w 0x162a2b4c6190c95 0x1fb43a24b898c02 0x11925c5c0510e4a 0x14bc522446188c2) (w 0x23d44de4b8d8a62 0x137426c86ec937b 0xe0c02f8380971f 0xe0e0f881928703))))) (q (q (q (q (w 0xbf25c8c6c705f9 0x94c0324b9383de 0x1fe44fd425384ca 0x2a2603b8a8893f7) (w 0x1dd23b7c7f90edd 0x7c410a47758efe 0x2e5e0d581ce972b 0x25ccc3b907b5)) (q (w 0x2dc24547098e12 0x15925cec4471737 0x15b42ca4b9f8a72 0x28325d1c61f1743) (w 0x4545774a0d803e 0x8b61168b7295df 0xf52061c01f0185 0x10a431e43d5875e))) (q (q (w 0xf4e1d783d28c7b 0x15122a4c4270a91 0x109c2a54545884e 0x18ee214863a8a97) (w 0xf1a1e4c3ad0791 0xec422e43c7875a 0x151e213854688bb 0x6ea0e0c0210381)) (q (w 0x10a431c41bb8042 0x6f601081bc8c73 0x2fa0dfc021037d 0x7c06240bf803e) (w 0x30600f80c0818b 0x110a220c4230881 0x7401c44438846 0xee00e803a8073)))) (q (q (q (w 0xf5a1e2c3ad0789 0xa2454d43d7875e 0x2bae2138aea96e7 0x2722507c697141d) (w 0x106c21c4ba585da 0xf3e00d83ce8873 0xd21e8c01b07a1 0x107c2994035802a)) (q (w 0x10de20d84368a67 0x6c2313c4210c4d 0xbbc54641b18032 0xdce13d8372951b) (w 0x2c8a552c2891549 0x12b45ce4b238d02 0x277e2d589de973b 0x2ae252cc30914b1))) (q (q (w 0xeb45794ab980c2 0x2c661628b1895e7 0x2caa5a1c6811685 0xeac59a4b2b896a) (w 0x1d7633e875c966b 0x2c6a1b8c28d06e1 0x1a043ef4b1b8d02 0x2c3e00b8b0e8fbf)) (q (w 0x274259cc6911671 0x1a2c56949d1861e 0x6387800095a7 0x142008c71d0021) (w 0x1c94028470f8e52 0x1c76397806e80a3 0x4ca037c72d00dd 0x1d240c541338e86)))))))) (q (q (q (q (q (q (q (w 0x62e3a3818a8e4b 0x170a1f3c79307cd 0x1f8433645c38faa 0x1cb63f1866c8e53) (w 0x19b2397c7e70cd9 0x1fe40c5466d8fca 0x1d0e3ee87888317 0x1ba3a3c7dd0f9d)) (q (w 0x1ef43c5406f8fba 0x1e263de87ae8e93 0x1dc238ec7bd0e39 0x1fcc39247718fe6) (w 0x1ca63f987288e4b 0x1cb23c3c7eb0f0d 0x1dfc3af472d8fd6 0x1d5e3bf87568ebf))) (q (q (w 0x4ca008c77f0021 0x1fb43d941338efe 0x1463f680508eff 0x1e3a384c7ef0e11) (w 0x1edc390478b8fde 0x63db80008e43 0x321f3c7b707cd 0xfac00643ad875a)) (q (w 0xec61d8800c87d7 0x321fbc3f70019 0xfd400643af875e 0x1e3e492800c87eb) (w 0x323c9c9230019 0x226400647af916e 0x1ede4a2800c8f67 0x323dec9350019)))) (q (q (q (w 0x24e400647cf90ee 0x1f76496800c8fab 0x323f0c9090019 0x214c00647e391a6) (w 0x1f9e4a0800c8fcb 0x323f5c9310019 0x241fd400d927a 0x2e00583fa8013)) (q (w 0xf3a1fdc81d07f5 0xe9c1e843cf874e 0xf3e20e83ce87a3 0xf521e8c41d07a1) (w 0x10941e943d5884a 0xf5e21283d687a7 0x1e3a1d7c023075d 0x20941fd478f9046))) (q (q (w 0x1e4e410879287f7 0x1eca3d7c80d0f5d 0x210c3db47b39016 0x1ef641a87bc8f6f) (w 0x1f523e7c8070f9d 0x20b43ee47d5906e 0x1fb641489288fbb 0x1f8a3f0c8190fc1)) (q (w 0x200c3f247e39022 0x1f9e41f87e68fcb 0x323f5c8310fd5 0x1a3c5ce400d9076) (w 0x1fce13d8a588fdf 0xdc23fcc05b1571 0xc2459c43718652 0x20761b689e4900f))))) (q (q (q (q (w 0x1ef2412c0090fc1 0x20a630085f50016 0x1fb2429c3ad0905 0x3f41fa48778012) (w 0x22de14783029133 0xd8403280f505f5 0x234e18e825104c2 0xbf2484c6c51505)) (q (w 0xa341ba89238d8a 0x1b2444c82fe924b 0x104c20784829133 0xa4414783f49253) (w 0xa341ba8a92925b 0x127c34f83d49263 0x2e44005449f8602 0x20bc386493583de))) (q (q (w 0x11fa49cc92f12c6 0x225c386493d8cea 0x18cc2ce4941913a 0xb8c14e49458d32) (w 0x1a2415849e58666 0x2a0e0ce81d294b3 0x2a4e36b866f0d51 0x1c7601e84330e39)) (q (w 0x1b5a139c05504e5 0xc4c4594ab99392 0x103c1e24b398616 0x2e9e2c68589173b) (w 0x2ea634986951319 0x2ce4436830910e1 0xb1416388469673 0x6743408b1c9757)))) (q (q (q (w 0x6940ca81ce963b 0x2ebe171891a975b 0x1232549c3331525 0x2a4a5d8c76b0f12) (w 0x2a4e475890305c6 0xdca5d9c3bb08cd 0x2c3a5dac0d50ec6 0x78c3864bb7834a)) (q (w 0x2eee1998ab89773 0x1a443764bbd85c6 0x2ede0d48bb6977f 0x183c43bc00b10ed) (w 0x1b5c36d86bb0d7a 0xcc25d8afc9783 0x2c00487ce95fb 0x2c0048a689787))) (q (q (w 0x1aec35e860f178b 0x1f925e3c6d70db6 0xac25e4c00b0012 0x9ec1648373176e) (w 0x72a5e5c3570d12 0x1a925e6caf914aa 0x275c57c4bcf8cde 0x2f4e144867a97a3)) (q (w 0x2f56004800b0f5d 0x6000875903d1 0xa720f4c5b71731 0x1fac3acc28b013e) (w 0x2f5e14487e69733 0x1ba5ecca4d0fcd 0x844324406f8866 0x11402384410c9e)))))) (q (q (q (q (q (w 0x2f6e2f08b228867 0x2f1a5eec4c11469 0x23c1514bc791ea 0x243c005882497bf) (w 0x2f8630785fb104b 0x2f8e36b86bd0db6 0x1b5c5f2c6770541 0x2fa6225846897cf)) (q (w 0x2f525f5c0090f79 0x2fb645d88c70c06 0x2f064ae83351781 0x2fbe120803d040d) (w 0x62a5f8c027039d 0x19ea5f9c1e50aea 0x16e40e94bf588ae 0x58406c4bf78066))) (q (q (w 0x181436d4bf9805a 0x2b925fec33517f7 0x1a543534bff8e2a 0x16dc1dc8b1a9803) (w 0x30162b685969807 0x16ac6024c078356 0x1d12604c68d0356 0x4ac0b285330efe)) (q (w 0x34c3f784d3005a 0x1ce43c4846901aa 0xb243b2876b1396 0x134e05b8447095a) (w 0x1d16422810d040d 0x1dfe27784f50f29 0x1222605c2270c71 0x8c431d47ab8f56)))) (q (q (q (w 0x2842606c59d0b46 0x30461838c0f85a6 0x304e4c5819d117d 0x12dc04b84f908d1) (w 0x305e4e58466982b 0x122c60cc7a70e61 0x2c8622384b71642 0x306e3bc89cb1829)) (q (w 0x236400580090fc5 0x58c0aa8882983b 0x308604180c0983f 0x308e15d82bf0286) (w 0x352612c5c50c71 0xa7c15f808f015a 0x309e14281d10346 0x274a614c19d0afd))) (q (q (w 0x1c7c61349d38d2e 0x272c58a4c2b8eae 0x1f242c14c2d8e66 0x1e844e78582985f) (w 0x30ce54287849863 0x2caa61ac3db0b06 0x30b604b84f9185a 0x3523ccc7110f31)) (q (w 0x23a261bc017002a 0x3261cc6910d2e 0x1af461dc0090016 0x12e46014c3d92e2) (w 0x31062608912987f 0xb643534c43922a 0x311e4588c458d2e 0xcf436b4c49916a))))) (q (q (q (q (w 0x1aec2fb86d89897 0x17c02a8274989b 0x3146166829a989f 0xd0c5074c538666) (w 0x2c9c0e64c55815a 0x31661b48ad498af 0x1eca62dc08f053d 0x229262ec00b0012)) (q (w 0x111c45184c109f2 0x317e253846b08ce 0x164a630c28b0f65 0xa82631c7fd0e8e) (w 0x1a544e64c658516 0x317644f8c5c98cf 0x27ea634c6950d49 0x592635c3a90756))) (q (q (w 0xe9423541659716 0xa146284b8b8752 0x314e1428c5298a3 0x100e234840308d5) (w 0xec433d4c6d8f16 0x31c630589a098df 0x31ce19d833d10d9 0x31d614282cd0539)) (q (w 0x31de199833d10e5 0x1c2c1cf861d0f21 0x27c3f2461d8e12 0x31ee583800a98f3) (w 0x216435d86bd1791 0x31f61998a109793 0xe7a63fc09f14d1 0x22d2640c35d06b6)))) (q (q (q (w 0x1baa641c2430496 0x2f8c45a4c858686 0x22242fe888497c7 0x231c2fe88c2990f) (w 0x31c63028c709913 0x25a4301800b17d5 0x25c461d4beb9342 0x322e2fe86091877)) (q (w 0x3236302860f1875 0x323e016815301b1 0x246a648c43b0acd 0x2faa649c8250c06) (w 0x1af44124beb9916 0x17f43694c958d76 0x21de4ae8876992f 0x243f3495d8d7a))) (q (q (w 0x11aa64cc9750016 0x1e54388844b0126 0x15ee2ef85d30af6 0x10622e9c3550565) (w 0x60c0e84419808e 0x67c0e9418383a6 0xf142c745df804e 0x1c3a3cacb070e23)) (q (w 0x2edc1594c9b82be 0x9c5844bb78562 0xe8c62c839c9613 0x1e9c2464c59859a) (w 0x327e35e8c5c993b 0x328636d86030be6 0x2912651c33315ca 0x32964b389331066))))))) (q (q (q (q (q (q (w 0x2e2e61b8b8b1489 0x119261bc1eb0325 0x1192653c3a9074a 0x27c3f54ca99702) (w 0xcbc4364cab9106 0x17343794cad8662 0x32be22484648de7 0x17b41f3c3e70fad)) (q (w 0x1f5e13d8af88bdb 0x272c1e0819f1635 0xa245344cb1950a 0xab40e84cb38516) (w 0x201443a8a44855b 0x1e442b8870a996b 0x18ac36086e88f23 0x32e63338596996f))) (q (q (w 0x174e13d80b30ba5 0x1ca2582c27b1609 0x2aaa141c2830896 0x32ee1ce83a304c2) (w 0x163265ec03311e1 0x33062358cbf8766 0x330e443809f0fa9 0x116e22d828b0cf5)) (q (w 0xd561aa83530e1d 0x11aa597c4b7165d 0x5340874cc5811e 0x12b45bf414d81de) (w 0xb2416588ce96ff 0x3326142829e998f 0x332e19c809f0541 0x263253ec4ad14f9)))) (q (q (q (w 0x1daa4e6c997139a 0x2ec415a4ccd8f12 0x111c1e680b7199f 0x32ea668c68d0972) (w 0x13045cf4cbb865e 0x25c0aa8b1099a7 0x199c2324cd58596 0x280406a4cd78afa)) (q (w 0x13043524cd988d6 0x8c40dd4cdb8d2a 0x6ee34985a30b3a 0x30a266ec3310539) (w 0xcbc1d14cdf8bce 0x1a542674ce184c6 0x33963568ce38d4e 0x7440cd8241161d))) (q (q (w 0x6ac57a8bad056a 0x339e01985b10d1a 0x164a670c2e319c1 0x2e041ed4ce98c32) (w 0x1872675c5b1079a 0x10d405880b5034e 0x165c2c983bb076a 0x1f4c1ed83dd16f2)) (q (w 0x12e4019878d0f62 0xb8c65d461d879a 0x186464282b09977 0xb2434681ab0b2a) (w 0x33be198887099db 0x280a673c2c919cd 0x10f45c14cf18a72 0x19ac244426584ca))))) (q (q (q (q (w 0x1f443b6878915f2 0x6ac16285970fa6 0x3334244443d8d1a 0x10f4334866715f2) (w 0x2f4221ec68d0b62 0x2bdc5a7874d0cb6 0x9fc3844b83833a 0x17845a74bd184fa)) (q (w 0x1c32679c19d0486 0x1fa205ac0b50162 0xafa226c44d089e 0x362168c28505a2) (w 0x159267ac027012a 0x15aa67bc5030a6e 0x1d1c3b44cf98876 0x6ac57c859919f7))) (q (q (w 0x33fe61689a299fb 0x1872680c2e30d51 0x13cc1dd80b1166a 0x2dfc53e840316f2) (w 0x25c3458447079a 0x1cc43d3871f0972 0xa6a058c7331396 0xf6230ec2870646)) (q (w 0x1f2c3a185930c82 0x2d0c53e879b0f42 0x15b425c868b079a 0x1aa2320c3b90d02) (w 0x2b6216cc69705b2 0x33343f74ad984d6 0xbfa682c7f71a07 0x2e4a683c29101f2)))) (q (q (q (w 0x2a2c2c24b93851e 0x1a041dc85b7162a 0x1c243c083ce9a13 0x197c223844b0b2e) (w 0x8bc11886ea8cbf 0x1876173861c9a17 0x343634a84bf1405 0x194c47c8b851735)) (q (w 0x14645e24b9b8cb2 0x34460708c969a1f 0x68c0d585a311fd 0x35c39889d7056a) (w 0xb9c35188930066 0x344e253865b0ca6 0x58c6898cb3053d 0x20541e988f1058e))) (q (q (w 0x213425f88f9016e 0x344e51e88cd0996 0x290e6898a4311d5 0x2d1c14582890759) (w 0x1bcc0c94b47853e 0x122c1a181a30a4e 0x1e9c3fb82b51736 0x2dc06b873113ae)) (q (w 0x114422988f90016 0x194c47a86710cea 0x2d9a379c65b0cb2 0x6ac48288ff11de) (w 0x275c15982b506a2 0x194c47a80d70e62 0x28d41ea4b9b8cb6 0x2dc47c86950942)))))) (q (q (q (q (q (w 0x23343798b9b015a 0x23ac0b182c3147a 0x12ec1e18cb305c6 0x224c2c688f10066) (w 0x2d1c174884d05ce 0x1bce40a88fb1486 0x137c24f81410205 0x2dc53588f9022e)) (q (w 0x40e22a8815015a 0x241434888ef0cf5 0x1cc44eb82b306a2 0x115423f810301ae) (w 0x12ec01986f314d2 0xa842c683c311e2 0x224c42681631966 0xb8c17382e911d6))) (q (q (w 0x23ec5218b470586 0x196c32988f5102a 0x742081ca3d119a 0x28bc5e2411793aa) (w 0x288c51685030682 0xf0c26388f508fe 0x6ac1e68cce88ab 0x127e32d86590ca6)) (q (w 0x23fc379ca1b0b11 0x2f1405b84b3093e 0x114422988f907a6 0xf0c47884550ce2) (w 0xb0c51e88cd11ea 0x224c65982a105c6 0x2d1c174884d05ce 0x115640a8103098e)))) (q (q (q (w 0x163c1a085f91789 0x121428885030a1a 0xb8c150845515e2 0x40c2638b471966) (w 0x2f12081c8f5102a 0x115647a85f70c12 0x1ba2288c6971199 0x2a741e348ef99d2)) (q (w 0x11fc20683c693ab 0x28be37f88ea9437 0x2a7433b80e113ca 0x19f44818a2311f6) (w 0x40c1e3810311fa 0xb2c1258bf69487 0x2794517890494d7 0x288c47d86730d22))) (q (q (w 0x40c47e867d1206 0x14645298bc4945f 0x240c47a8ae90906 0x40c47e8a2f0cfa) (w 0xa241fb4a2f9486 0x2f1440a8a2f0516 0x120c47a8ae90a32 0x23f433e89031486)) (q (w 0x283c4664a2f8206 0xe5c05680b70686 0x2cdc39c877b01ae 0x16dc01981d30eaa) (w 0x57442688f10596 0x121447d84a70996 0x28545174a4395e2 0x74c59680d6942b))))) (q (q (q (q (w 0x1a92529c5b70066 0x23e43388a4308e2 0xcf4438830708a2 0xcec459823f033a) (w 0x28bc33c89e511d6 0xb9c449867d1206 0x40e08188fd142a 0x19c4081846f0d49)) (q (w 0x28bc33c82a1145e 0x285628786d68207 0x1b5c36a850508a9 0x290e28986da945f) (w 0x1af435d8455178a 0xe5a517c8f5145e 0x5545804af18ef6 0xba45864b2d99aa))) (q (q (w 0x33a64e988cc999f 0x8fc1658b2d06a2 0x29061738a40965b 0xd442938bbf1209) (w 0x1e9c3fb87ef0686 0x2dc069873113ae 0x336c46688f9095a 0x55404b865b13a6)) (q (w 0xcf4438833311d6 0x240c34088fd145e 0x1e243e84bbf8cfe 0x1a045d388fc9a27) (w 0x40e0818d1591ee 0x2bce2fe8af30b0d 0x34a21ec3cd0879 0x1cec0814d1782ae)))) (q (q (q (w 0x19ea68ccba70d5a 0x343a68dc6910d72 0x3462687c8f50a12 0x1bfc4824d1985ce) (w 0x131c68d88fb1a3b 0xa6c19988eb08e6 0x29a433e89030512 0x23dc17381030142)) (q (w 0x1ab468c88fd0d02 0xb3c0d94d1985ce 0x114433d41b38512 0x2cce1998b329a3f) (w 0x12cc47d8cdb11f1 0x14443554d218976 0x346444982c30592 0x348669088f08a23))) (q (q (w 0x127e05b849f11e1 0x1a4c34a88ff11f2 0x23343528d191126 0x1446690851114be) (w 0x19f447b873b11f9 0x2e6a691c1030cfe 0x1b6c60f80b70c06 0xa6405488cd11d6)) (q (w 0x40c14482d305c6 0xcc1618d191126 0x131c23c88f911e2 0x224c08184bf08e6) (w 0x348c4818d211a32 0x2bcc47e4b9b8a22 0x2e6c47b86810532 0x348c481810311ea))))))))) (q (q (q (q (q (q (q (q (w 0xb2424f45118a22 0x1a5446688ff11f2 0x144435386970d26 0x127e6908d191126) (w 0x187c15a8cfb0b29 0xb2405b85af0356 0x241446688ff11f2 0x1a4434b86930d2a)) (q (w 0x224c32d86570ca6 0x32f406a45119a32 0xf4c2d14b9b8e72 0xad40d181ab11fe) (w 0x224c32d8653102a 0x144447c80b71a32 0x1daa65ec49f1202 0x23c05b8cbd1736))) (q (q (w 0x348468c88930206 0x30640694b9b91f2 0x2e6c6744cbd8916 0x348638388fa9737) (w 0x2e6c4fa88eb19b6 0x127c48085111662 0x21340538d14893f 0x1aa224fc103093e)) (q (w 0x2845344b9b898e 0x29a268ac49f0206 0x29a624f8103013a 0x240c691c9c711f9) (w 0x345447b867f0d02 0x349469089009a4b 0x346444982cb177e 0x240c35e8a69109a)))) (q (q (q (w 0x2efe68a88f70cfe 0x2efc693c9f511d5 0x213469289010a22 0x19fc481845514d2) (w 0x345447b868111fa 0x240438388ea88ab 0x14444fa88fb1a4a 0x29a44268d251202)) (q (w 0x1c5454e83c48a23 0x23ac2c788b3165a 0x23c418383330676 0x23f422a8511145e) (w 0x23dc33f86811206 0x213463f8d1510e2 0x3464449849f14d2 0x144c5e241038206))) (q (q (w 0x1b5436d86bd0d76 0x32743cd445591ea 0x23c44dc80b7079a 0x133446688ff109a) (w 0x1a0c34b8693094e 0x23e408186a70d5a 0xb6c466449f98ce 0x33540698893016e)) (q (w 0x55453e87a50e3e 0x40c19e8871012e 0x144625583b90586 0x23e428882e91099) (w 0x28040694a6999b6 0x2efe0aa8469165b 0x29a622a8a6911e1 0x1a9c24f866f153d))))) (q (q (q (q (w 0x336c47c844714d2 0x2e3224fc45f11fa 0x164c03685bd0c4a 0x15b41e6857d0912) (w 0x1e6c3e587a70d0e 0x29a63d089cf0e86 0x127e2c4849f11d5 0x131c2878bcf0da5)) (q (w 0x2fda24fc49f11ee 0x2f1254fc7c90eae 0x1af435d847d081e 0x33525c6c8f50cea) (w 0x333c438884d0162 0x204c47688f3067a 0x133442640b18206 0x149c21580cb0ac2))) (q (q (w 0x123424483d907b6 0x1efc3e387a70e92 0x15b41dc8b430afa 0xf3434584470206) (w 0x2a2c2324c7f8956 0x13b468ac57d193b 0x40c2558c7f0772 0x240263fc56d088e)) (q (w 0x2f142f98d198dfa 0x349647a85130a0a 0x224c459823f1705 0x34a616182e70676) (w 0x34a447e85fd1a31 0x127c2e88d250dae 0x23341a8866f0d5a 0x1a4448288eb0d2e)))) (q (q (q (w 0x8cc31c4d198d4a 0x31fe2d48c7e9a4b 0x1a8c05889e11125 0x24042d68a2f11d6) (w 0x23e463f88fd0bfa 0x23c424f85d119b6 0x1bf448240b19a32 0x240405886a70d22)) (q (w 0x23c463f88fd0bfa 0x23e424f85d111d6 0x117c5d340b199b6 0x21c428b8be69a33) (w 0xcc66c808f012e 0x111c08182e71126 0x1a9c16184a711f2 0x1a9447884cd109a))) (q (q (w 0x14441dc8cdb0d26 0x23ac05b8d1911fa 0x21343538cdb11f2 0x1a4c35288f1099a) (w 0x2c667480b111fe 0x19c436b82991445 0x143c35686a5171a 0x127c05888f7098e)) (q (w 0xe2c2878a928163 0x127e05884c70d96 0x144605882e31391 0x28ba549c2e30161) (w 0x29a2517c0b10666 0x13b445989b90bd2 0x174422a86d3066a 0x23c42558c7f0772)))))) (q (q (q (q (q (w 0x40c40988ed11e6 0x23e422385110162 0x127c47b8a9318ce 0x1a444828a2f11fa) (w 0x23fa058c69311fe 0x1a4c47880b10b52 0x2a4c51788fd0d4e 0x11564e587a88163)) (q (w 0x1e9c24483cd11e1 0x23dc22384690f36 0x23e45c2808f08f2 0x1a54276829d11fe) (w 0x1b5c33986830d26 0x27243d186a7094e 0x40c19982e3169a 0x1154244449f8162))) (q (q (w 0x165a288c44708d2 0x1d1c2c183db038e 0x1ea43d68a850e86 0x28be1b68638838f) (w 0x3482549c2dd0d4d 0x2e3624f88eb0162 0x1b5a5e3cbc71165 0x1ba25f3c6bd0a12)) (q (w 0x17146924c7f8a4e 0x26e45508ab099d3 0x10b43d48a69150a 0xf342238b650912) (w 0x1a544828b8511f2 0x23cc33786830d22 0x117c081881311da 0x15dc05888fb096a)))) (q (q (q (w 0x71a409c3b90b52 0x1a9a0e3c5a90ada 0x240469182e91026 0xba43564813971a) (w 0x23dc4dcc4cb11db 0x1a4c4fe48139026 0x204e478881311fe 0x29a65c689c71201)) (q (w 0x343c68d8493099d 0x1b4c36a862b0526 0x241407086eb0dda 0x23ac058834306a2) (w 0x204c5c68901093e 0x306c47b4aa18d4a 0x8fc222846f072e 0xa4c45988710cf6))) (q (q (w 0x1b4c36a833b067a 0x204c42681630206 0x127c47580b111f6 0x1bfc070446f8586) (w 0x23ec550846f16cb 0x1a9424f88eb0162 0x2a8637f88fa88df 0x1e9c2d083cb091d)) (q (w 0x1ddc685868f016e 0x14fc1cb837f11f2 0x1ba41a181470a4e 0x2a84482862d0dd6) (w 0x8fc0ce8b4f11fe 0x18145e288b30d7a 0x11bc2e885f30c06 0x2e34480810311ea))))) (q (q (q (q (w 0x23ec409884d02c6 0xb0c24f88eb0162 0x129c53488fd119a 0x142c59c446f8d4a) (w 0x17cc3018605178a 0x23ac47a86d50dae 0xc1c5c68901093e 0x2c447d846f16ca)) (q (w 0x3472237c49f11d6 0x23ec23788138d22 0x224c24f88eb0162 0x1924113863c88df) (w 0x161c20388fd8ca2 0x2a8611f839694d3 0x2d3e2b687cb0b25 0x11be17382d308dd))) (q (q (w 0xe5a409c81311f5 0x11bc3534b658686 0x127c47580b11026 0x1fdc335848a8163) (w 0x164a237c0b70962 0x114423e449f8cce 0x2e1605680e89027 0xf642c987cb0f05)) (q (w 0x2f162238488971b 0x10a565c2791595 0x2fa021c0510e46 0x128424d81450106) (w 0x162430483c48107 0x344c24747238b1a 0x3a2685c5971837 0x187c5574d0f8296)))) (q (q (q (w 0x29c5a34aaf8d0e 0x2e8e2d38ba2968f 0x343e05680251a1d 0x1a9a689c2db1441) (w 0x35a68ec69705b6 0x149c4774d218966 0x348e3a387a091df 0x240c3d186f71209)) (q (w 0x349626688fb0162 0x1ab2694c6910d51 0x1a444f74d259a4a 0x34ae37c88ea93df) (w 0x2132696c6f91209 0x272c2324d259a4a 0x3492698c7cd1a5f 0x1aaa692c84d05d2))) (q (q (w 0x68c0eb4d33898a 0x34de3488cce9a6b 0xf6269cc2f10f45 0xc02619c57d1866) (w 0xad269dc5390982 0x924587839f17a2 0x73c0e8819f032e 0xd34164876d0eae)) (q (w 0x2d245164d3d869e 0x35a69fc3390152 0xb2438f8757055a 0x24c04c8708855b) (w 0xada6a1c0d51a83 0x168a6a2c1d114aa 0x2a45164d478d26 0x2dc1e68b78945b))))))) (q (q (q (q (q (q (w 0x65c3f44d498d1a 0x13642a34d4b8bae 0x2874041814508fe 0x114425f86951a1a) (w 0x3536335848c9a1b 0x11b26a7cbd1073d 0x28ac47d446d888e 0x1be448286910e0a)) (q (w 0x1bb2515c0b11206 0x19d422c80bf0286 0x354629c849b0602 0x240c37c8a371209) (w 0x1d1c2cb4d538162 0x352466887ad0cd2 0x23fc0d585b1079a 0x23e41e9868f16d2))) (q (q (w 0x354c25384c111e2 0x23ec4808a2b11ee 0x1be43828703120a 0xb240588903102a) (w 0x205669289d3119a 0x1d1c15a86690b2d 0x1a343d887ad0eda 0x334667d85969457)) (q (w 0x12343358667056a 0x2dc25983cd1456 0xeec2354d538d1a 0x1a5440a8d269aab) (w 0x23c42d88d5311f2 0x233469282c90356 0xb8c6944d2793a6 0x356617187a29aaf)))) (q (q (q (w 0x349c47f82e31441 0x11f240ac81511d6 0x51405f4d278766 0x6a40d2870c9ab7) (w 0x357e3da85329abb 0x123a6b0c7630fed 0xcc41d14d63879a 0x1bdc4ff89049acb)) (q (w 0x35a617686a69acf 0x35ae40a89ff1125 0x21c2696c9ff1a59 0x34940478097168a) (w 0x35b640a889305da 0x23ec43881731ac9 0x40c5bf8b2f0a02 0x111c69280b11206))) (q (q (w 0x35b440a889305da 0x35963d189048207 0x23fc39887a71a91 0x2dc6b68a2101aa) (w 0x131c47c88f711e2 0x23345a584a70982 0x224c1768d2513a6 0x359c47d4d6d902a)) (q (w 0x224c05889031ada 0x34b44754d67902a 0x240c40a88931ace 0x12fc23f4d2d8162) (w 0x35ac4824d6788a2 0x35b634989e09ad7 0x240c13486f51201 0x35be40a88930162))))) (q (q (q (q (w 0x9440a889303ba 0x240c6958d6b1a5a 0x224c1738d6b0162 0x11546a44815902a) (w 0x23e447b88f10206 0x23ec47f8cdb098e 0x1bdc6b78a21094e 0xb0c05889030d5a)) (q (w 0x349440a82c711d6 0xb0c6b289d3119a 0x19a42ca40b1902a 0x13aa081caf90356) (w 0x32e424440f781ee 0x1ba40a386ea902b 0x1ba2478c62d0d32 0x28be26c8b8f145e))) (q (q (w 0x167a0b3c16700c9 0xb7c0eb4d258c52 0x5bc0b34d2b84d2 0x147430186d882cf) (w 0x2a5634c8a949a5b 0x3ae075813701cd 0x1a6431b836d0dd5 0x1e462b787908c6f)) (q (w 0x359623586670af9 0x2fa6b5c33913f1 0x1a6c252849b0986 0xec41d787dd0a72) (w 0x2fe1fd80090016 0x29d2261c30f05ed 0x104253ac28b05c2 0x1a6c5fa4411882e)))) (q (q (q (w 0x8bc0c94bf58d86 0x12ec06c4d6f8456 0x1bcc6064d718066 0x21f45e146f38d26) (w 0x2b261438ac890fb 0x2f0e4e58a851635 0x1c14606c7071359 0x266c37a89989ae7)) (q (w 0x14045bf4d75933a 0xee01d80e89aef 0x35e629b86c30dd9 0x2622060c13d0181) (w 0xae209ec4b7095a 0x18f26bdc27b06ae 0x194432782310b8a 0x10a421386e89afb))) (q (q (w 0x360614587e09aff 0x1baa5d1c6851745 0x76a1b6c36d0c62 0x7e20edc01d0042) (w 0xb1c4744d838456 0x2841d64d85923e 0x31d26c3c47f08fa 0x13b436b4c758662)) (q (w 0x13e4625886e9b13 0xa243f14d8b89da 0x363e3ac829b1b1b 0xbfa6c8c86f067a) (w 0x364e35f8287064e 0x36563de809f1109 0x21126cbc3f90a3d 0x21c0604d9982ba)))))) (q (q (q (q (q (w 0x366e65c848c8183 0x2352498c0c11261 0x24726cec90b058e 0x36326cfc8e7058e) (w 0xa243f04d8d8516 0x8415f4da18516 0x286c2404da3803e 0x1f2c32185929437)) (q (w 0x15b455887bf1866 0x2ac2321c3b90d02 0xb0c3d14da58d02 0x36a624b86e89b4f) (w 0x1fd43cf87c319ad 0x306c2c94cd78d9a 0x36ae34683cd016e 0x31fa6d6c0970c81))) (q (q (w 0x334415c4c7f8c32 0x1e243e342b98d1a 0x36be22e867a99a3 0x147a6cbc3ef1b2d) (w 0x171436986d5067a 0x8cc31c83ef07f2 0x18e635c86ed0dd2 0x36c646d82c71221)) (q (w 0x36ce46f82c71229 0x23726dac7bb0aa5 0x282a6dbc913058e 0x36e62238501012e) (w 0x170e30d81e70b85 0x12346ddc7890cd9 0x165c39287cc9b7b 0x1a340d681e50332)))) (q (q (q (w 0x238a6dfc27b0ada 0x1baa6e0c919058e 0x7726e1c6c506ea 0x9a46be843f0072) (w 0x11026e2c26903ae 0x192c327840b00f2 0x35f66be81d69b8f 0x1d40ee4dc98c8e)) (q (w 0xfbc6e6c4411b97 0x8c40eb4dcf8c7a 0x75e6e486511b9e 0x192c327840b1b99) (w 0x28846e281d783ae 0x37266d382c304d2 0x37361618da703ad 0xf342d4856d1719))) (q (q (w 0x217443183b90d0e 0x2154434885b10c2 0x30cc2e8864a9b9f 0xf342d4856d0c32) (w 0x218c6e786810772 0x215442d886110ba 0x2e342e885689b9f 0xf342d4856d1866)) (q (w 0x23826e8c3b90d02 0x37446e9c917058e 0x36746db8db11b82 0x27844e986831b9e) (w 0x131c2538dc91b4e 0xb0c3568dcd0982 0x373c1e2858c9b9f 0x131c6be842b0876))))) (q (q (q (q (w 0xb0c3568da71b9a 0x3345bc4d7d9ada 0x1f444e5878914fa 0x1be443340cd8f9a) (w 0x213c43480ab067a 0x373e37f885e9b9b 0x213c6e68dd1898e 0x342a6e6c6ad10d2)) (q (w 0x233c2d4856d016e 0x163429586ff122e 0x129c263847b1b66 0x16346e94d0b879a) (w 0x272c53e83b30772 0x52429384890f52 0x111c6cf83810cfe 0xcf419281690226))) (q (q (w 0x342c67280ab1b62 0x36dc6c28dc1079a 0x30c0478dcd1b3a 0x7040038a4d053e) (w 0x95c35684a71b4e 0x19cc1618a211afa 0x274c4f086950d06 0xe40ec41139b92)) (q (w 0xee434085828383 0x9ac08981c084af 0x2362089c2c31afa 0x342e4878859058e) (w 0x206440882c71005 0x352466885829b9b 0x15b42d483b90d02 0xedc1de87e89bab)))) (q (q (q (w 0x44c0d181c0876f 0x274c6858dcd15b2 0x37241618d7d04d6 0x70615385968227) (w 0x9ae2d4856d0f89 0x48e19480f90245 0xa6a153c5a91809 0xb1c48d47c58516)) (q (w 0x68c2d14ad991ca 0x342e04b8b1e980b 0x16342c4847b1739 0x33223dca5b1482) (w 0x33625986810772 0x15f428785dd1b3d 0x123429386590ac2 0xf6c21580cf091e))) (q (q (w 0x12cc2b685ad171a 0x1bd46cf40cf879a 0x19c46934b9d8a1e 0x2e7426386a9019e) (w 0x1d243c480cd1b62 0xf343e687d1150a 0xb0c6338db7155e 0x3362d6861f0d0a)) (q (w 0x374c06686fb1b65 0x2b645108dc108f6 0x369c1618d9d1b0a 0xcd45ad40cd8226) (w 0xcdc28e86da819f 0xf4e01183d295b3 0x330251dcda31475 0x17dc36a4b5b8cce)))))))) (q (q (q (q (q (q (q (w 0x33061dc846a973b 0x1e9c3e5849f0919 0x349e2d683cd093f 0xfe444c8d830605) (w 0x3f607e8291000e 0x1b6a44cc52b1a09 0x15fa6bec33f0bf6 0x1eda6c1c56d0b52)) (q (w 0x1eda6c2c759149a 0x36764bc800b0012 0x2a6d8c5b11aa5 0x1c326dbc5030a1a) (w 0x6ac6d8470d8056 0x370619386d69b63 0x21a46e4cdb112b1 0xb0c17382e9115e))) (q (q (w 0x1a4c4d58c391b9b 0x374e34886951326 0x30e46e4c2c91b91 0x1a4c4d586951326) (w 0x37660538a1a9baf 0x29226edcdc9115d 0xc1c4d94dd39ba6 0x2a9409f8aee9bbb)) (q (w 0x1b5c0f7830305fa 0xc4c4d880b11196 0xb8c48f83170616 0x1a4433786731bba) (w 0x17ec0044aa5860e 0x26c446586d50a12 0x247c20683170626 0xb8c351848108fe)))) (q (q (q (w 0x2a943db8a190142 0x25e43378671060e 0x37344d94aa58d22 0x264c34989ab1872) (w 0x247a4d9c6910d2a 0x3776348832f0e0a 0x9ec4e883530565 0x1c1448f831b120a)) (q (w 0x275c39e8111007a 0x250c06987310e66 0x55c27d89771082 0x44c38089ae86a7) (w 0x12c41a982c9115e 0x1edc4348181016e 0xd4e04780a1014e 0xa7a27dc7350d99))) (q (q (w 0x19cc6ee88cb06a6 0x1a544c98c390d06 0x22345528dd3133a 0x26ba1a9c9b30d22) (w 0x276411a824703ae 0x30e434984cb10d2 0x201c45786951326 0x201c4578a5b0d22)) (q (w 0x232c48f890502ba 0x26c419d8333064e 0x2a946e9899d06a6 0x37344d98691111a) (w 0x264c34989ab1872 0x32e20ebc6910d2a 0x28ac3b4848d0e8e 0x12c468b4353856a))))) (q (q (q (q (w 0x17ec36a4735816e 0x26ce2f88588900f 0x28e2515c0a903ad 0x28ae5158aa585ce) (w 0x1a445158dd7115d 0x7ce0f983029457 0x21a405282e9053d 0x1a440eb86731456)) (q (w 0x75e3e582a6814b 0x1132062c0eb0189 0x123430d83d9085e 0x1f1c3d38d270e92) (w 0x1e12075c3cd0f7e 0x179c581442f9a5e 0x1acc2808a0b0ba2 0x186e3ab81ca889b))) (q (q (w 0x6ac01281d9115d 0x1d0c15383db0346 0x11ac3cd87a10f96 0x269434085a90772) (w 0x19cc14f808f174e 0xba42238c390d06 0x12ac34989ab079a 0x264c052898712b2)) (q (w 0x39a515c6910d2a 0x11ac0568025011e 0x1d2438d848d07b6 0x160c3df87c70f4e) (w 0x1a042b685a90772 0x2c0e25583cd088e 0x28ae3488a2b10d1 0xee42cb8d2308d5)))) (q (q (q (w 0x1a0422383cd0956 0x945c24cb98ada 0x13b464e8ab0970b 0x19bc36a86d70ba2) (w 0x14045df4ab18772 0x264c6e48a2a977f 0x1a4c4d58c390d2a 0x35840694d178d22)) (q (w 0x24140aa827b068a 0xc9c446891f019a 0x2dc063833d0666 0x15b45ad89a49a47) (w 0x1fdc3b289cb0e52 0x241413d83450d66 0x1a0c5df888d1682 0x2dc22386931356))) (q (q (w 0x23c69189b10cfe 0x19cc173829b154a 0x28ac2568d17115e 0x1a5c61c86951326) (w 0x2d0634880a5130e 0x2414465844d1119 0x111c576832f0662 0x23c69189b1060e)) (q (w 0x19cc173829b154a 0x261c2568d17115e 0x1a544c98a2b014a 0x29634886971872) (w 0x29448f80cd1681 0x1a5c3488d17115e 0x1cba052ca2b018e 0x28ae3fb844d8eda)))))) (q (q (q (q (q (w 0x2d0601680271a9d 0xf525adc33315e5 0x8c1eb43d58046 0x30e61438cb287af) (w 0x32225eac8bb17a9 0x17dc6454c7198e2 0x322e2fd8c8c9913 0x27ba63cc0a318f1)) (q (w 0x17f42c34c8d85de 0x1fe602a87f89967 0x332a5f6cc8b17d9 0x1a6c5714ccb8516) (w 0x33606380cc95c7 0x369268bc6891af5 0x1b2407e4d238b52 0x349e1648db081fb))) (q (q (w 0x2fca5cac5f91729 0x19f466f4bf38502 0x34be2558d4899bf 0xaf2557c5a7155d) (w 0xa3c49a42bd9b46 0x25064048940926b 0x1c72414c6071051 0x21ec65a415b82b6)) (q (w 0x19062d686408e3b 0x6ca4e6cba91399 0x169c6d641b3800e 0x35262598dd4996b) (w 0x31ea24fc68b093d 0x1a3467e4c7b8672 0x2d600b80b499fb 0x11ba081c68d0205)))) (q (q (q (w 0x646ae446f8d1e 0x357616f87a29a9f 0x3592517c3f9145d 0x12cc6d54d618d02) (w 0xe961d283b69acb 0x2d021dbc68b1605 0x16b43214b03802a 0x2d0633f8cd68c87)) (q (w 0x2efa1a9c68f06a5 0xb245db4bbf8cfe 0x197e333865e976f 0x3aa2bcc5790af5) (w 0x15c13b40eb8b5a 0x10a42d0427184e2 0x8c2d04277884a 0xc07e457b8042))) (q (q (w 0xf5e1eb86a481fb 0x28ba0d9c0050365 0xb1421e4a2f8d86 0x29a62ff8a68887b) (w 0x197a5dfc097177d 0xa146c6465f8752 0x3ae34580ea99af 0x1ab26bdc0a50d49)) (q (w 0x36962668d8d85e2 0x36ae30385f51931 0x1a043d289c308d5 0x92411d8b0e9b5b) (w 0x2bd40e8827d033e 0x1db43ab8af9056e 0x36c60d5868d0066 0x286e22880831435))))) (q (q (q (q (w 0x1a340198d3d1b61 0x1d8c15b4d3d8356 0x16dc5414db181ae 0x2dbe1478b6e9507) (w 0xf4c6938b691351 0x264445688e712ae 0x1b140584dc99362 0xd0c1a286ed1b9b)) (q (w 0x24c0a88d4e9ba7 0x10d458780d501ae 0x1e0c0e883df0352 0x12e401987310e9a) (w 0x268c0d285df0772 0x275c5d38d451676 0x1fdc12585b90ed2 0xb2c0198dc9135a))) (q (q (w 0x1b744b9893f0386 0x2dc347898512ae 0x22b22efc99111ce 0x219c1a285df13c2) (w 0x239c13d8691199e 0x37565938b228bbf 0x268c0ce8a830bc2 0xcc11f89ad174e)) (q (w 0x255c36e88ad1b92 0x37266cf891d08be 0x33646ebc08f16a1 0x2e9c4d186810772) (w 0x111c30e88ad0066 0xe2c6cf8957095a 0x2c44c888e7016e 0x177e22f89d30bbe)))) (q (q (q (w 0x177c46489e11b91 0x336c1c5869113a6 0x177c4fa891c8bbf 0x1d645ec45df8d22) (w 0x2bc659b8af097b3 0x26c26cfc7630565 0x266c4d685df0dfa 0x17c464c45df9ae6)) (q (w 0x1a5c5864dc98bfe 0xa1c4fc4b0d85a6 0xa2414e4ddd864a 0x142c2f98c1c9bbf) (w 0x2e426f0c6d51a5a 0x3ec17f4b918b92 0x1b1c45b4de38d92 0x37961718a4c916f))) (q (q (w 0xe8a6f3c2691121 0xee45a04de984d2 0xbbc54c4deb8bce 0x37a61768de89bdb) (w 0xb60b0802d01ad 0x30720b0c5f30db5 0x102c3254def8c06 0x101c2424df18c9e)) (q (w 0x37ce1198dc6880f 0x37d628b87150dad 0x2d12491c3651245 0x24c5f44df7811e) (w 0x32c604c8cb097d3 0x3ec364892d1579 0x1af436c492d8652 0x307255ec33f0c16))))))) (q (q (q (q (q (q (w 0x29626fcc5090a32 0x1bec4574a5986ae 0xc45434dfb9156 0x1b5420986d68063) (w 0xf4a6fec6b9150f 0x16dc4aa4dff898a 0x16e44a84e019342 0xe1a700ce010b6a)) (q (w 0x146b7821311a6 0x380e0f78329051e 0x2a6fdcdfb1149 0x17ec0054e058c1a) (w 0x35bc1c34e078c1e 0x22dc363813f06e2 0x11400583611586 0x24b4194828f008e))) (q (q (w 0x38121b8c1ef000a 0x92c4cc4e058bf2 0x381410b4e09914a 0x22ac37a88ae9c0b) (w 0x383635f8a289c17 0x145b8825d049d 0x6d60da8b6e849f 0xca402383711269)) (q (w 0x35aa12ec005125a 0x234c1094371851e 0x140f7825d16df 0x97410b4d6b8652) (w 0x36aa707c32903de 0x2bea708c2171c0e 0xac216ec69705ba 0x219a57dc6690cba)))) (q (q (q (w 0x26145a880a30bbe 0x104c09045df923a 0x381c46985de9c27 0x24b40f783711c1e) (w 0x7bc12e8213000a 0x24b41948e110652 0x177e12e81ef000a 0x384638186f5123d)) (q (w 0x85c41487031341 0x7bc12e8e05000e 0x177c1948005125a 0x272c5428d609053) (w 0x12e41dc81d10e9e 0x1c0c2ef4e158066 0x64c11182749c2f 0x19841574e198426))) (q (q (w 0x28c15142af856e 0x334c6b98998856f 0x1a64365867b08ba 0x380c0df82a115de) (w 0x177c3638371000e 0x84c5448d6f1c2e 0x93c2fa8193126a 0x24b400588b701ea)) (q (w 0xca40f7825d000a 0x1be44d74661851e 0x385c2ef8661124a 0x24b40f7800b0bea) (w 0x246a330c0050652 0xca412e81ef16de 0x14496800b0bea 0x24947084b6f8cc2))))) (q (q (q (q (w 0x334c3808914924b 0x2d445b38aef08ba 0x380c0df828f000e 0x1b1c1b885df124a) (w 0x3d4127866116de 0x84c5448d6f116e 0x64c194893504ba 0x7bc002892d0016)) (q (w 0x1410988d3051e 0x198612e81ef0652 0x85a45bca5515ed 0xca40f7825d0cc2) (w 0x6fe11181be8cc3 0x234e4898d271215 0xa3c10981bf0325 0x249619481ef04ba))) (q (q (w 0x349c4aa49358386 0x84c1298e0a96cf 0xbec36280f5049e 0x140f7825d1726) (w 0x24d649a85df0652 0x93c10b80f51c25 0x24d45b88a89124a 0xca400281ef04ba)) (q (w 0x93e1948c0f0cc2 0x38444d786f91235 0x19fc33e897e924b 0x2dbe38188aa926b) (w 0x9747028829122d 0xca4002892d03de 0xb0c14d48299ad6 0x380470a895496e3)))) (q (q (q (w 0x2dc470b898310ca 0x24b470283710ba2 0x64c0d18235000a 0x19844148e0f0c0e) (w 0xba40f7825d0426 0x23c14783290536 0x3854485492d96a2 0x244448d884f0b6a)) (q (w 0x68c174808f125a 0x64c14d8b51046a 0xa3c6b58b710426 0x7bc12e83710ba2) (w 0x20a470786070652 0x181c5b743718cc2 0x35ac1b88895042e 0x177c330824f036a))) (q (q (w 0x6d619481ef04ba 0xf4a12ec2e71499 0x131c6bd43718982 0x109c37489788bbf) (w 0x1b5a330c0a50852 0xb7c52648298a2e 0x1474285800a925b 0xbd43b887649727)) (q (w 0x23641a2827b15f2 0x974607889f16e2 0x1acc186827712da 0x1c64487427791ea) (w 0x6440c6820d04ee 0x18c1f981fd03f6 0x1672106c97503be 0x82c5bd42778d26)))))) (q (q (q (q (q (w 0x9a45bd420b92e2 0x35ae18d8de499a7 0x11ec6b7c26f0c9d 0x35ac02c84230852) (w 0x185c1f9806303f2 0xfcc1f4820d0416 0xc9c12e420b92e2 0x35ae1778a12841b)) (q (w 0x10a419387191add 0x70c03180590846 0xbfc41481009adf 0x1b7437f838712ca) (w 0x18c03086611a3a 0xc9c48786bf07e2 0x6446b7889f14c2 0x322c0fd81f9000e))) (q (q (w 0xfcc21184290416 0x6464b883f100c6 0x1841508aef0dad 0xc9c35f82870606) (w 0x7ee0aa89d883f3 0x21646d286ff12c9 0x1a5411a896103f6 0x34744f08b7b11b2)) (q (w 0xfcc19e887d0cc2 0xc2436883e907e2 0x82e47a8cd3121e 0x82c4f086731565) (w 0x6464b8819103f2 0xfcc1f4847b0c2d 0x9da0c8c8bb0322 0x227a0fcc4250852)))) (q (q (q (w 0x97c5bd41918322 0x6464b88191113e 0x108c214820f0c9d 0x303c38c837e8417) (w 0x10a4377806300c2 0x35fc3628677084e 0x193a107c979014a 0x97e211842904c6)) (q (w 0x83c12f86f9121d 0xf345488d22841f 0x82c107425f8ada 0x25c41f88c8b1b56) (w 0x83e3b086a68417 0x193c137827785c6 0x18c02c84230852 0xfcc1f486170386))) (q (q (w 0x6444b8820b0aee 0x31141378b7a8417 0xe1e0e1806300b2 0x37b442c8d271291) (w 0x1a544b086f712ca 0x1be448782e30d4e 0x9ba1f4c1f912da 0x1bbc3d1864f0732)) (q (w 0x16421184270852 0xfa44bc405980c6 0x37241c388d900b2 0x82c4b48beb0c02) (w 0x70c4b883f107e6 0x5dc24e40598322 0x64634d8d5082ef 0x1b6a105c0a918e9))))) (q (q (q (q (w 0x9ec52c43878666 0xfa62958d628733 0xa721f8c1ab055d 0x21415043f3864e) (w 0x25c2212c101010b 0x10a421180590c92 0x35fc362837e80b3 0x18421384290dde)) (q (w 0x13340bb406180c6 0x25e4052806080c7 0x5de0fc896c80c3 0x25d20fcc6fb00b1) (w 0x2946bf86b90e02 0x259402c81f912f2 0x2c2031c06303f3 0x349c0bb442395da))) (q (q (w 0x25844e988d91292 0x216417181f918ce 0x1bf4030406380c6 0x164031890f13a6) (w 0x18e1988c5080c3 0x12220bbc4c50601 0x1c0c02c41f9879a 0x186030889e884f)) (q (w 0x1643d186f512f1 0x184213890f05da 0x10a637a80a4884f 0x198224ec32714e1) (w 0x109c4ba89790d72 0x198619086d48c2f 0xbb435386731665 0x109c4ba80610da3)))) (q (q (q (w 0x18437e890e80c3 0x297202cc0590c2e 0x146443e406185b6 0x26b216dc51b0a12) (w 0x109e63888c90c02 0x185e4cd84c11321 0x30a23b0cb270b05 0x197432985e10b6a)) (q (w 0x216601085a28cbb 0x253a44fc4e30cf5 0x317245dc4b70972 0x275423e48d98d76) (w 0x243e1968e0c91eb 0x2e1c00483fb18dd 0x1a3c4c8494980b2 0x17ec6ce496191ce))) (q (q (w 0x1a3c48949658a16 0x1a3448c4969919e 0x1644dd496d919e 0x19602c806492e3) (w 0xd8240ec0591039 0x164553436180b2 0x25e602c8ad492eb 0x94a15ec0590579)) (q (w 0x164555425380b2 0x275602c8ac29377 0x2a22378c0590de1 0x1641334a5980b2) (w 0x2e02c800a84cf 0x223a9c0590ea5 0x16462c400980b2 0x298602c8c7a94bb)))))))))) (q (q (w 0x32ea538c05915e5 0x1640b34a8980b2 0x2fe02c80be82cf 0x36da548c0591c09) (w 0x1647034aa780b2 0x2ace02c8b5a9557 0x93a12ac05904a9 0x1640da424f80b2)) (w 0x16602c8b92836b 0x2372561cd5b0935 0x1a3c4c74ad58d16 0xaf391ca)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2150098839976533167854894152990724),(4,128657491853459),(5,128657491853475),(6,131952268165232),(8,130868728892618215167950853),(22,693275741697817789794676293649),(24,812120101421584147896101838865),(26,9740061028098951421956),(28,10201727113),(29,65288783417701809146478736),(33,1582216129874555527191914881269764),(40,14351918195407746891782),(44,1139539363417579677),(48,14497013929),(49,12953510045),(50,95668115996806),(54,99135754527523827993837585),(55,1052278352537139713558777528328),(65,609131789255712101706524459157),(66,103366039658643),(82,2023550),(88,1523770),(90,1764762774112797123438590556241924),(95,631420150498008126055739801686),(96,117658147291287),(97,963870386017198226),(98,4381530368342877960579801465110664),(102,864791195355127833),(103,9334921800491069710505),(112,16980598910),(117,32611015415260446786770271848805858271620312907780),(123,75566055071195379098968221),(126,986391685037916307),(129,7261870194180952373618037546737705),(137,132502493790265),(139,97020134199069293020495880),(145,66497819940297229112336524),(153,130869688240410236721250326),(158,1008923970248548377),(166,703177749821822150881258446868),(173,1062181872851422762905601449992),(176,1139543212648267964),(178,1947304459941199242945950717706246),(179,869290396399935622),(187,999917328065044630),(193,89464347826477860678557704),(197,124825206662251983023669283),(200,77077323008161509486805144),(216,10846928735012546469922),(217,9076761955202013356184),(218,102815948365981),(221,1040440377788924066),(222,1035923583082487970),(223,1035927981732987047),(224,7261394823392441142168785078640663),(227,56993043930844721628562713756427649065),(234,869289847181066376),(235,124825944770738149598478374),(237,101166882300039),(244,812119194395164532798566768648),(249,75566534542408513138040986),(252,846786653983331405525146026057),(253,215421214094099937019488870425),(261,117110941868189),(262,139100771655843),(263,16980123832),(276,128655344099495),(278,131403183644834),(294,2271823009066154195719340926566406),(295,1035930730243580061),(297,1085464828586475654),(298,869292046204256390),(299,107598235323386772274618404),(302,12617851043),(303,2393591759715254546336093397655590),(306,1085498365838729361),(307,869299743725060230),(309,108203214751036999385817126),(312,1080969475564863656),(313,8855234388183685071007),(315,2072769),(321,1032478869355459468289701797907),(339,108203214751036998446268454),(342,71946574860353840919886549875855400968),(343,11437260579666835849238),(347,103366442328217),(348,2109625644049131916409294293352470),(350,74355727132375418508853392),(360,1107986124788408470),(364,14497095863),(365,1139539363417989148),(366,968374537145335961),(381,855787295844155546),(384,999917878962077846),(425,17282053251296826103403107055718154262),(426,119686534117683002794442758),(432,869299743993495686),(433,138001259675772),(438,9408965512754818982063),(440,15101272263),(441,11437553315291949621270),(448,1144019871287689398),(449,1058443780578132131),(451,139104060408001),(460,11437553315291949621286),(463,14462598659850004201478),(466,2150185509078721673959301611405318),(470,108312768168070),(471,13355991186),(472,116009349562502),(475,4381456082568430915963916080717860),(482,14228750533),(483,15302492357),(484,15302557893),(487,179226167279687),(488,179227241021511),(489,1753287),(490,1884359),(491,1769671),(499,13466600604851732316226),(500,6936898556885961916388077344464918),(501,112710814679174),(504,93695551328666912121233430),(505,1139513522411421844),(506,120407396073606),(507,129203489095814),(509,128657491853447),(513,102762974708232082422341652),(515,8117540287063730528404),(516,139102248345788),(520,15369609357),(524,71334740861516989100040349),(529,12953518138),(530,8043627190734449508507),(531,8744788083430233243692),(532,16576913521),(535,99438428722307900170190916),(537,8892402623396231487629),(539,12396716465226405969936),(540,12396716473473078755344),(542,2089320948503085798947426310479913),(544,123159329734800),(545,131955422757008),(550,93998484012079937745469490),(554,2810197),(557,137455464046739),(558,981902380739747986),(560,484618585038254266976980523600410250084373),(563,12544200349672429617172),(566,103366736637260995613876249),(567,6937351636593147726148268479406105),(573,1876137),(590,16980074680),(591,1022571721747150195846537592854),(593,1144019321196298385),(609,777463219196379063835288641562),(612,135254225789081),(617,3467937399960193317124879320418807794152710164),(637,107901241636127014692552764),(648,2393611563733162676467502080901140),(656,1135030266232471708),(658,1148553161084821670),(660,103367511445551387431854150),(665,12913288357932669026334),(674,1008928926708973726),(675,1144037465621479582),(676,1144037465621446814),(677,1144036915530088606),(692,132506990280815),(700,254428528097405331854512304655125540310407590812106756),(701,15973802119),(737,8518914125059426593619907929661485),(745,93696104717478324525588505),(751,15101239422),(758,2271899778577775274351287710793772),(779,1135026411431264342),(781,130870057148278909912268836),(782,12550774953),(787,13503584177088541573166),(795,1148555359436677295),(796,631425893670513640128393232596),(797,1144046262788374702),(798,1144045712696983726),(800,279805582444985181619504750612),(801,2393604140324573219754021319417926),(814,13134617770966043172905),(815,59485062437015105915108400262820184068),(816,1139548160517480635),(822,129359564235807841105625138),(872,16980123817),(887,140203706269886),(888,1148522920622030982),(889,1144046262251462854),(900,14499438098204019703812),(901,14647012050793696116740),(902,106180229023547274675281792488792834252806),(903,14610172612439680614406),(904,129757741744332),(905,15089787958356128956422),(906,139105066270805),(907,3449113),(908,12953551026),(909,3514709),(910,386269332112014665571836854288),(911,3547417),(912,3318025),(913,16980418772),(914,126034132481866612198375459),(915,693275741144415467583658205204),(916,126035018231867610875183154),(917,7261870194180952373614738944606230),(918,127243944051482240049889330),(919,130568490055422470280331314),(922,693275741660924309344107044884),(924,3514649),(925,125908645748885),(926,3416349),(928,3547421),(929,3481929),(930,408364763334237644928849831261654726410261),(931,3481959),(932,3514697),(936,16845906108),(937,869292046472691846),(939,3547433),(940,103366442328211),(941,3416365),(942,2535558722512516134796365530431500),(943,3547437),(944,89767022219441209998868516),(945,2547993),(947,3449143),(950,3547447),(951,3383611),(952,3416379),(954,3547451),(958,3547457),(959,123314344747336099095494722),(963,3449161),(964,3514711),(965,14499618272979467206722),(967,10872832079),(968,2048768509300306193827614299308036),(969,10872832072),(970,71335072920915367190438045),(972,12433402761948549922820),(974,139654486540328),(975,3449173),(977,2089144),(979,3383639),(981,115759001083088888255889478),(983,94568872820780),(985,92369849565224),(987,139648849559678),(990,125355198398564),(992,12544781314024360411156),(993,3449189),(994,12617973907),(997,3383655),(999,89070912028700),(1002,126454710026342),(1003,93695551328668561455898665),(1006,117658617004118),(1007,2474709017822220544144454808125460),(1008,105563989098560),(1009,100066430959670),(1010,89070643593240),(1011,138549337931900),(1012,2150158270771006118228631549427716),(1013,123156175143008),(1014,116559105376340),(1015,12617996332616766644249),(1016,3416445),(1017,31132238197548901095252000),(1019,93694961032856553415655449),(1020,9224218816401005355167),(1021,103366442238024),(1027,1139548160450330797),(1033,990910679707459780),(1034,59489889687644719326842747075712040998),(1038,77077913200375880677007494),(1042,1053962173263904832),(1044,1139548159779242141),(1065,66498779337624997000790150),(1068,135255433986183),(1083,1053962173800874068),(1086,1053962173263609884),(1100,2576106206328656309979313431003161),(1103,1108008118578200754),(1115,770029838001856142396757450788),(1117,123151275696153),(1129,64684615363012914997174297),(1132,9335183024663962124328),(1142,1769625),(1143,59488125444868289422899942028556886086),(1144,1148555360108077215),(1146,76473782489603825892761810),(1150,9372031486712725946576),(1156,9408708775686597656730),(1159,139102516633757),(1169,9408708775686597656746),(1170,139654084427901),(1172,1067470223769706644),(1174,106115489931427),(1176,77076917049169904617586839),(1178,125358553669749),(1180,554626153516774707917492453380),(1182,1130524467246309524),(1184,415961757322706005379592093700),(1186,140203505017030),(1188,41543364920463858403387307941611061410),(1198,9335183033460592312404),(1200,1135024766056366199),(1202,628950013259815903561828769918),(1204,963875885588340800),(1206,1035933479626268736),(1208,1013405584475791494),(1210,619026846056096037842839535750),(1212,1085473624947933318),(1241,16175161573),(1242,135254225985689),(1243,841834289289484093616735010889),(1244,1745049),(1245,1148524020670529670),(1246,837765198806908986),(1247,139105000063169),(1248,1139548160517742805),(1249,12617924629),(1250,864796144299327633),(1251,16980517093),(1252,2056376),(1253,3416405),(1254,1035929076210860118),(1255,3481957),(1256,25942680003081725013854013281011702741382419578886),(1257,183),(1258,1148522920890466438),(1259,3383607),(1260,215421214094099937019488895001),(1261,2089249140121793214143371439054880),(1262,2941285),(1263,287235338559208272290812108841),(1264,2015401),(1265,828759099802132625),(1266,139101174382740),(1267,869299194305052841),(1268,117110337847449),(1269,8892344075504718184593),(1270,101167016419481),(1271,140202028236953),(1272,16175112365),(1273,2089113),(1274,2015425),(1275,102816283861140),(1276,117110606282909),(1277,124826092412252981700476978),(1278,2015385),(1279,2089129),(1280,2793753),(1281,9076798002144061595846),(1282,886400735498763035597200613417),(1283,108203177889075699699343401),(1284,1126035161471426738),(1285,2535603290470436162648534027829268),(1286,100065961246871),(1287,12752183446),(1288,12617973943),(1289,14429913241),(1290,1139548159779446972),(1291,139100771778738),(1292,117110606332051),(1293,609135416070086959987015729304),(1294,9076770979996407218326),(1295,16510525593),(1296,1892536),(1297,1139534415078768788),(1298,14295695507),(1299,140204713017532),(1300,1139548158973935773),(1301,166077403523357974247707965192843230068761),(1302,1013428677710069917),(1303,77078097879507244225880257),(1304,1769683),(1305,125908645748947),(1306,1892568),(1307,2089176),(1308,16577396884),(1309,609131183648982553635815882898),(1310,1499284),(1311,1507507),(1312,1384596),(1313,1139540463197987004),(1314,2150158270771006118235229424582662),(1315,16510328981),(1316,15101239480),(1317,774658722688802857),(1318,12617973923),(1319,14430150840),(1320,1004422574141300882),(1321,16783288479585856710620094892066676758),(1322,2548009),(1323,12617801876),(1324,105015240040582),(1325,1769641),(1326,8892199941622461628550),(1327,1769655),(1328,71335257415371104779002013),(1329,7969952807728494854280),(1330,8892199939422498898056),(1331,16845865144),(1332,9372031485612945875149),(1333,89464679944441726964629529),(1334,954858789118541908),(1335,8707858611021116997805),(1336,139104396026044),(1337,797230050293841964),(1338,106115489800339),(1339,103366442295443),(1340,1139516820946305172),(1341,9408839395470833500310),(1342,102762974703728481855021076),(1343,102762974726248130400378900),(1344,1139548160852983981),(1345,732891031327367254858969456648),(1346,3416421),(1347,139104999809212),(1348,1148524019462701190),(1349,2924885),(1350,1013416029299327112),(1351,131949784531009),(1352,69219046800125506727731340),(1353,16510279833),(1354,1148557009375518910),(1355,140204713017564),(1356,15101001881),(1357,139100570402989),(1358,139104999809221),(1359,883923342897642492283918254105),(1360,792301272474878625566500921376),(1361,16980418733),(1362,16577274004),(1363,1053966022695624867),(1364,1085473625417785480),(1365,1139541012483776675),(1366,1139548158973976733),(1367,108203546837467422882717769),(1368,344406799051739823314011049861284715184201),(1369,139104396026049),(1370,77078097640791172657332374),(1371,1139548159443689629),(1372,139102986404024),(1373,465521978621104480033287168055),(1374,9335083946572678275229),(1375,1148555359034204350),(1376,9335119959969353203776),(1377,4990007617582793537179848369430674),(1378,9298167914030587977789),(1379,9297996750854388424749),(1380,1126004372998037658),(1381,9076626847211916255271),(1382,1076461477756739720),(1383,94905362591999278646181930),(1384,103367511432038939215175702),(1385,28317742830095193367526226271256677185542011535364),(1386,963870383802212406),(1387,132506923606212),(1388,1139540461855711389),(1389,9076811514592278274246),(1390,1108018015256764614),(1391,1148557009375551696),(1392,1085497268340842704),(1393,1148555359906701527),(1394,139104999932097),(1395,140204713017537),(1396,1139531116543770772),(1397,1004400035360940166),(1398,12953542840),(1399,121506639339669),(1400,89765140462371964467937312),(1401,1080981570527879280),(1402,732891635790277066021579030536),(1403,732891636823294734149783724068),(1404,93695551328666912121307177),(1405,11437427216151650689062),(1406,99136086609449551411879961),(1407,2629913),(1408,84929437183913447769112608),(1409,1582191373794627758048966672064521),(1410,93696104717478324525719593),(1411,8707786544080424902813),(1412,732891937394506636878170759173),(1413,16980418765),(1414,15100993689),(1415,1582191373794443236556237485244420),(1416,693272114366956623696335413268),(1417,12544673229832528240660),(1418,102762421346446116274118676),(1419,841834289289466078668469641236),(1420,257522660409556646080314417160),(1421,7221379649562506678158901750562836),(1422,881447463962981562626609618985),(1423,102762421346442267177754644),(1424,19608080564318087995829644182501376020),(1425,107598567396306945705582628),(1426,102763233088753752615854100),(1427,2924841),(1428,89767022237457257977118756),(1429,693275741587213894793495289881),(1430,103064173001323283021479956),(1431,102763306790157805840179220),(1432,2015289),(1434,255045572327589054522597621764),(1435,3449129),(1436,837764099160416317),(1437,3481897),(1438,8707786544080223551645),(1439,1004422576154566802),(1440,20771662155537440301522509057554415676),(1441,267426484283635823224025587732),(1442,106115221397652),(1443,972894629849669766),(1444,14161510548),(1445,14497095849),(1446,1769665),(1447,124825944802264998271033414),(1448,12550774932),(1449,106115489931412),(1450,15503917240),(1451,2941225),(1452,93997229354213564211183624),(1454,1144031965311123575),(1455,12617851028),(1456,1144040761404145783),(1457,1139548160853246157),(1458,96721112518173455911616544),(1459,72539681711468855488225305),(1460,140203907670214),(1461,693273020434127523765565939720),(1462,103368729025234195102449734),(1463,1080956277934792744),(1464,12617924665),(1465,139100570362019),(1466,140203907670182),(1467,1080989263283986477),(1468,103367511405016791560798230),(1470,9076793500193768792262),(1471,102762974726247580644352020),(1472,15839567941),(1473,2190755283370137787889277928316969),(1474,7969822190145160536073),(1475,8154447273364238590130),(1476,132506520682669),(1477,2084403467049405538270549240874693975910806444111651045392),(1478,19608344260406572436250161416688418884),(1479,1148553159742546110),(1480,8744815141316982169778),(1482,8671001142324062691491),(1483,732891939128536614101445804040),(1484,8264988122917767454816),(1485,135255031455928),(1486,1139548160450666684),(1487,9408852908468806017184),(1488,108203214782563847118823462),(1489,13208440776058035019814),(1490,16845906089),(1491,1876180),(1492,16576725078),(1493,756688304644497463),(1494,732891937394538162075562434568),(1495,131953811390528),(1496,93998336303003415255498774),(1497,102762089264516543759417349),(1498,2576083914944398493133443833167880),(1499,421969742677092898114105378711087295365124),(1500,106179065807071620372715647736749119029252),(1501,139102986444984),(1502,16980345025),(1503,2535519103596072255525511036608534),(1504,9335043409776240599124),(1505,1032473428561955796014757871636),(1506,103367511432038939215175750),(1507,9335043396581630361644),(1508,1139548708125474840),(1509,51510160895823749418672850371321397252),(1510,17282053186914574332031971726914273316),(1511,2056408),(1512,14499438109751106387972),(1513,137455463973027),(1514,1053962173263740972),(1515,138550478782588),(1516,1135010472539693180),(1517,107598567364772951415431204),(1518,15503990999),(1519,12617973781),(1520,9335119974268373672000),(1521,9335043398780787884076),(1522,16845865108),(1523,139102919499964),(1524,102762974726248130400165907),(1525,9335119983066211024996),(1526,9335119983066211024940),(1527,742796666782169733297973993489),(1528,732891937394475107832152924165),(1529,124825391170226766032961571),(1530,140202431144114),(1531,732894658104826098746225098777),(1532,693275741697817789794676277265),(1533,1139543211641372845),(1534,1139543211641413805),(1535,1139531664956833877),(1536,1761464),(1537,7221379648655332684584615657373716),(1538,135255433986087),(1539,886400735277397602011667947561),(1540,13208332683067693391913),(1541,1080995317913796785),(1542,1135039055814991937),(1543,1540279),(1544,1499197),(1545,8412679162495584509989),(1546,102762974748764479068282905),(1547,15384998937023700566036),(1548,2810137),(1549,108505446165401113207554070),(1550,1053962173263822902),(1551,1008892082800304153),(1552,963857191877664917),(1553,609131183648982553635815882901),(1554,1080995318115123374),(1555,3300891446510976962897089979700700395805548552),(1556,881448370804924729788666847273),(1557,589409937000352289443260608491135065858056),(1558,250093207523047756379608817689),(1559,130568268631434944645201956),(1560,103065206235202130920636452),(1561,19275996696640531701773554442528407620),(1562,19275915559573569796012425065751937032),(1563,801736952550572195),(1564,1466426),(1565,1080992568060772464),(1566,9335183036760603590768),(1567,7221379648655221950059385349939220),(1568,1013429226055581760),(1569,977386678698819648),(1570,1581239),(1571,106114415247404),(1572,94562295398444),(1573,139104999932061),(1574,1139539913710731452),(1575,1080969475564830879),(1577,16980123831),(1578,12281438231),(1579,107900466539568310081847304),(1581,12349489173),(1582,1053962173263708200),(1583,6896556581997782250464252017221652),(1584,98417566302248),(1585,115759001155155279460712518),(1586,12617678995),(1587,15101255864),(1588,1769687),(1589,15237560108917600051250),(1590,534980375342558108005023515616144156803092),(1591,9224480020230516654214),(1593,139100904849436),(1594,106115154288788),(1595,139100905013276),(1596,89070979162136),(1598,139101174431927),(1599,1148555360442638431),(1600,118479416146543790589607942),(1601,864785694038827049),(1602,1148555360443678783),(1603,9335119940178143903772),(1604,1139541013222342768),(1605,1139541012483776624),(1606,140202028310681),(1607,693273020434064475570141560849),(1608,8892344075504718553248),(1609,76473302901278406085574720),(1610,1139548708125802560),(1611,1139548160853319900),(1612,1135035763589218428),(1613,980472087565787576298069237766),(1614,107900909459610304393134148),(1615,9335183033460055146536),(1616,76473819441638766588264488),(1617,9335137989766461849640),(1618,564532698138107373520033136656),(1619,12544308438262711230531),(1620,841870561786547103951902908498),(1621,1008895386972848156),(1622,106115556016156),(1623,102762974726249779869425732),(1624,1032473428561955796012945842181),(1625,139104396026052),(1626,279805582444985181619504783385),(1627,1148553161084854494),(1628,2393581855892634958362446972370964),(1630,19608019702233996458672799008914849812),(1631,1876037),(1632,841834289289466077568756686868),(1633,1035916984737120284),(1634,102764192319443386287931460),(1635,864791187838803993),(1636,12349530260),(1637,11611119763),(1638,2810167),(1639,16510623897),(1640,2924887),(1642,84627943648315082530856985),(1643,1466422),(1644,19275591001400993670928665712114434056),(1645,1843415),(1646,869295895098925204),(1647,107599010100150317097525289),(1648,132504104575136),(1649,1008925627771191448),(1650,123159530897560),(1651,3457018417210073632517848702781493931560738841),(1652,1080995318115123391),(1653,6653214726911094197125756091703304),(1654,3992255383046177083172629721919846757897150489),(1655,869298644414054428),(1656,77078097811945552831226054),(1657,287236245069096510587331256361),(1658,693273020434064477219677478917),(1659,9408852907919050186912),(1660,8892344074404938490016),(1661,2941239),(1662,2231322579062277784232364159156265),(1663,41875306563652931907501831397092597785),(1664,16510550209),(1665,11474298200046774444057),(1666,232759024658453856363122933785),(1667,9224227824150619857043),(1668,2190750330402161762012256058769428),(1669,102762421346442267177754649),(1670,76775054655265005635027096),(1671,7969822186288816775177),(1672,1139543212245614718),(1673,15503646889),(1674,19275996696640531701791573239889805380),(1675,11437553315291882373142),(1676,1876053),(1677,140204712804530),(1678,1499305),(1679,1126035161202991282),(1680,693272718829866426062650654728),(1681,13134568225872584286281),(1682,1108018015256764582),(1683,3800421132487614603289),(1684,17114529976),(1685,132504104542374),(1686,9335178533708785746077),(1687,103366957998189880329822233),(1688,108505372369417618980487236),(1689,135254360129689),(1690,101166882299943),(1691,17114603673),(1692,17114144921),(1693,1148541614467629206),(1694,39553047839231002073372720432780646951064478883846),(1695,1013428677709766813),(1696,118780098020886115820675078),(1697,534970405564630251497344240197709959593990),(1698,19608222461947780761275046981909266440),(1699,15503769766),(1700,255046176679849920945535090713),(1701,1393944954803470532306562123364968728857985028),(1702,103367511405016790554009622),(1703,1582191373794258791636246970105860),(1705,257522661221276436268543426585),(1706,841834288809837219203554377733),(1707,17114529985),(1708,2089153),(1710,17114341545),(1711,14462814860124271362078),(1712,7221379650771543236786418746949652),(1714,2231322579063310946032723608133657),(1715,120960709206164),(1716,16510361769),(1717,14429986969),(1718,1892521),(1720,693275741144415467583859531796),(1721,138554572021825),(1722,1144052859925168224),(1723,841837009925958029092501790740),(1724,1148553160010981566),(1725,1769598),(1726,1139539913106366621),(1728,105565130080320),(1729,107598678076772488548261924),(1730,1144017671794434174),(1731,8117540287063797284998),(1732,139104999669853),(1733,76473782282370614813171766),(1734,14496899225),(1735,846777897230508086),(1736,1139511873008746524),(1737,139100973129882),(1738,1026909785482362908),(1739,1058469072567173276),(1740,5756068751471416713240),(1741,59489889687644719326815724927050891286),(1742,1144042962843959422),(1743,84931392538783061891235862),(1744,12886368320),(1745,1107986675685277831),(1746,15100879001),(1747,2089017),(1748,77078245480485829444559047),(1749,9298244510966569345148),(1750,1069637020023586247271235862596),(1751,75566940505900969258008722),(1752,19607897943394122334503222880940245000),(1753,8265006136212335304729),(1754,126940790151275311411101728),(1756,2535603290470288584192343247396889),(1757,103669890568996971143118898),(1758,20273120547284909002700680861441212438),(1759,257522661737771761182796259363),(1760,139104999932091),(1761,1148553160883134647),(1762,628946386224120650994304753816),(1763,1085498367113822369),(1764,9298244510967307911292),(1765,941353489002733713),(1766,17114816570),(1767,1008889887938060312),(1768,8006846278281982386200),(1769,9408947485150357741623),(1770,89766911556991165378666532),(1771,12550774805),(1772,1026939476592181401),(1773,76772988219047902739619865),(1774,14295720093),(1775,103366442377364),(1776,626473226634454375834336862262),(1777,8080529691580627828893),(1779,8892199938323523223592),(1780,1085473625686220960),(1781,20771662145633012960815346511126167597),(1782,15101075609),(1783,76473450488750592482525238),(1784,132507124736176),(1785,8892339554859707916449),(1786,9335065914577821614165),(1787,106115221397525),(1788,9335106465120168362038),(1789,1144046261781200936),(1790,140204712763580),(1791,14564253849),(1792,131956697014313),(1796,8855446054062535483441),(1800,139650862653553),(1802,147019264522524461962985266866275303497748),(1804,39880734561710635661450597851076886668)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478501,get4 s2478501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cce471868f1319 0x317256ac68d15a9 0x1a2c4c44b5b88a6 0x2e4e345898e96f7) (w 0x254a628c4770b15 0x22a262cc5b70b56 0x316662c889b0b52 0x31c64a984b31319)) (q (w 0x31ee440868b110d 0x2bf43c381571b69 0x2cca3c3c4310976 0x1a344724afd95aa) (w 0x26a434688e69667 0x334e11a83969977 0x265c6a8c68d11bd 0x358e38189989ab7))) (q (q (w 0x35be4d5868b1325 0x22e26bfc12f01ad 0x21fa6dac9571502 0x265a6dbc97d0a2e) (w 0x28a26f2c9951a46 0x8c2504e0381c2 0x17cc6494e05803e 0x2c3c94c939236)) (q (w 0x2ad61468ab49c0f 0x2a5a571c62d15c5 0x2c3ea4e0b8c12 0x2c1d64e0d8012) (w 0x383e1e183fb0012 0x384e004800b0fd5 0x385e004800b0fb9 0x15aa705c5131c15)))) (q (q (q (w 0xebc5014407880e 0x143425e8aa70012 0x2a9e22c867a9407 0x1b5a70dc5091b39) (w 0x383c2c64e1d8a16 0xb02710c6c31c3f 0x384a711c375051a 0x20c2404e258a32)) (q (w 0x38a627c85529c4f 0x38ae285851d1839 0x280a2d2c6330b49 0x1ae437446338a06) (w 0x16ee2dd8a449407 0x35bc34286871319 0x22344b288ca9adf 0x259636b8a870daa))) (q (q (w 0x38b648f86871225 0x38be434868710b9 0x212a718c76f159d 0x2372719c8690d12) (w 0x2d765ae86890d0e 0x233a71ac50b1b39 0x238a71bc91f0d12 0x2d865b086850d12)) (q (w 0x38e64bd84af1295 0x38e425484b51299 0x186429386ee9c73 0xf4c5b44e3b8686) (w 0x192403d864a9c7b 0x390635c86ea9c7f 0x390e448868f1145 0x391646085fb1c25))))) (q (q (q (q (w 0x1ef2195c32b0da9 0x2172723c0090016 0x1f92724c84b0d1e 0xbc45094e4b8012) (w 0x1ee03d84409c9b 0x393e361853f0dd1 0x39464ce86871311 0x394e4d78687131d)) (q (w 0x39564d8868911cd 0x395e0ba816b00c9 0x2a72cc6c51a0d 0x392a72dc6c10d86) (w 0x397628c8e4b8016 0xd61ed806d0069 0x31ba046c0f90119 0x1a1c4a64e5f8142))) (q (q (w 0x1c1c4d74e6192b2 0x39961e28cb29cc7 0x2a144e584611629 0x103473244618772) (w 0x399e0cb870a9ccb 0x5c00d8b791055 0x39ae2958bc49cd3 0x38d2195c6bf0655)) (q (w 0xee40e34e358be6 0x17cc2858e12838f 0x1b5436b8a871332 0x1b6c28e8e129cdb) (w 0x2a0430286bb0d7a 0x32742c14e6f867e 0x266a64ec56d0772 0x1a040e34e718df2)))) (q (q (q (w 0x39ce38289b0838f 0x2662429c3b110a5 0x1fc2464e758dfa 0x1cc15e4e77889e) (w 0x1a8405e80e701ca 0x15b42d58cde80e7 0x396273845c817b 0x231a15ec1df0325)) (q (w 0x1bec44446a18df6 0x12bc1e68c1a99bf 0xc9c6074c1b84d6 0x123c1e6894a9cf3) (w 0x39f600e80e69cf7 0x2c5a73dcad11cf5 0x39fe0478b178d02 0x2332046c4590119))) (q (q (w 0x22e222cc3510696 0x160a466c8c30772 0x2e46a74e818782 0xcaa741c2b10566) (w 0x17ec4584e858c16 0x17ec00487929d0f 0x142c2f98c5c9d13 0x3a2e36b8a870daa)) (q (w 0x232746cc050731 0xcf41514e8f8522 0xfce14383f29d23 0xba4748c0a31d21) (w 0x3a561dc89169d27 0x3a4c74bc6f71239 0x3a447384e938dfe 0x3a461748e93122a)))))) (q (q (q (q (q (w 0x245a749c40d0789 0xba450b4e99974e 0x2b046544a17850e 0x1ea40e389cb122e) (w 0x288448c83cd1cd6 0x13e437d86f7123a 0x3a62654c2e9088e 0x244c4858ca90d02)) (q (w 0x22544888873098a 0x32a674884a70dfe 0x3792748ca711331 0xc9c36a8e910ba2) (w 0x1f3447d8a850d7e 0x1b8467e859904f6 0x10f40d583cd0b62 0x1be44cd8a21132e))) (q (q (w 0xba416283510dfa 0x25f42628989129e 0x32a446f88a5122a 0x9aa654c4a713a6) (w 0x14247124e9b8356 0x32a62658ca89c4b 0x3a021f3c3e70bdd 0x1ad405845ef833e)) (q (w 0x3a760d583989d03 0x1b5a5d0c1ab1741 0xba43554de19bc2 0x3e40f980089d3f) (w 0xba41514ea18522 0x231454089a69d47 0x3a9e2b6844c9d4b 0xf62080c13f0201)))) (q (q (q (w 0x4fe2d983b9085e 0x23b2217cc770545 0xffc1f34ca99952 0x232418688b287cf) (w 0x192403d864a9d53 0x3aae14389f680f7 0xc0a756c40f0c25 0x1612080c2fd0202)) (q (w 0x20522c0c5810cae 0x205625785b1079a 0x1ffc3fe87890e8e 0x293453b87e08ffb) (w 0x293453b87ec8fff 0xbc43ff4eaf85ca 0x26da3ffc6ff1952 0x1ea448b89cb0d02))) (q (q (w 0x24641e68e6b08f6 0x13e46b684471216 0x129c262891318ee 0x1ab43ff86ff1952) (w 0x24423ffcca905e2 0x3a5a3ffc7ff0dfe 0x296a3ffc7ff0dfe 0x1ffe65487ff0996)) (q (w 0x39b24dbca770fd5 0xc9c4db432d865a 0x26da106c2f1041a 0x3a32736c2f104ba) (w 0x1b45694e8d93ae 0x26c3b287850176 0x3ac63948ad39b7a 0x3ace145809d053d))))) (q (q (q (q (w 0x1f340e04eb58fd6 0x16a42b687291b7a 0x15b43ef8eb1079a 0x35b44cb83cd0b52) (w 0x1c8c4ca86810772 0x9ec736833d1106 0x111c10688fb0d6a 0x129c2628989129e)) (q (w 0x20bc49789631952 0x24544e988df06a2 0x32a46c687ff12fa 0xa2c14487ea8383) (w 0x70417289e9041b 0x26520e0c7ff1952 0x1be448a4d8d974e 0x7063ff81c11336))) (q (q (w 0x1eda3ffc8b715f1 0x1a9a45bca4d14ee 0x3ac61748e6d814a 0x3ac275bc0a70545) (w 0x17cc72541c18382 0x34b436b86d50a16 0x3aee5c3851e9d73 0x3aea196c6bf0659)) (q (w 0x32ca75dc6d7150e 0x1cda732cc971cca 0x9c06c4ebd8e8e 0x2ade35f8ab6804f) (w 0x3afe28e850b1049 0x2a1c26f8b911c95 0xc9c6c986d50dae 0x212c426828d0d7e)))) (q (q (q (w 0x3b061a183510696 0xa72761c1c11b9d 0x31e2762c28505a6 0xcf45af833d04ba) (w 0x3b2630186da9d8f 0xcf475c8bc90a3a 0x3b2e38388649d73 0x22e2766c9f1117d)) (q (w 0x8fc5414ecf93e2 0x11862db84609da3 0x2a6a32ac6551649 0x2f1a167c285059e) (w 0x2eda592c6d70d7e 0x38ac36d4bc797a2 0x27c3d94ed390de 0x3b56435888f036a))) (q (q (w 0x3b5e0da8ccb0019 0x37844374ed9918e 0x3a2c4354edb91ca 0x37bc7694e8b9156) (w 0x3b6c47286bd0d76 0x3b4e06688909bdf 0x253a76dc0ab1479 0x29540e44edd8066)) (q (w 0x3440648d4f055e 0x39d2068c0990126 0x72644188c11cde 0x2956441833d181d) (w 0x2fdc2db8e911329 0x35276fc1d3129e 0x2f1a60ccb791832 0x1d343a789d71962))))))) (q (q (q (q (q (q (w 0x2cdc76e8ede978f 0xe7a76fc3970ef6 0x1d345e389d7160a 0x258c4a785b71506) (w 0x3b74253882f125e 0x28d476f815f02a2 0xc2413d87ff132e 0xcb474888fb132a)) (q (w 0x8fc52a88df0dfa 0x220c19e8ec30392 0x237a0e4c6ff114a 0x29561a8832d981e) (w 0xb9c5cc4b05867a 0xb2c0e44b9984ba 0xcf45828b99114a 0x72637f8ec31106))) (q (q (w 0x1c5c582cb11129d 0xc4c11f83970ef6 0x1b6c537851e9dbb 0x382454086050d7a) (w 0xc2c76f4ee1846a 0x266454086bf11f6 0x41c19d8ee10dfa 0x230276fc8a502aa)) (q (w 0x25c0aa8edf1dba 0x39e40584edd914a 0xd441a588df1dbf 0x3b9614580aa9dc7) (w 0x230419d8a9b16be 0x24e2773c2e7020e 0x9f40d783c1048a 0xabc235839704fe)))) (q (q (q (w 0x275c4e5877b0cda 0x1c5c39c86df0a62 0x34c65e87310e66 0x111c05b86810ada) (w 0x129c4e38989132a 0x265c4f086ad0d2a 0xc4c37e8d6d1332 0xb9c68e88df1dce)) (q (w 0x14c604b81551dba 0x229236fc49d0161 0x36cc165869713c2 0x1bfc0e48ee30a62) (w 0x1f9a0e4c1c11d86 0xc946074531813e 0x9e04c80269273 0x2f62230c68108c1))) (q (q (w 0x332c3f14db3864a 0x22c4761c86f036a 0x1e5630087949dbb 0x85a5eccbd91115) (w 0x142c02c8aab03e2 0x305c3994ee3823a 0x1cfc3cf8be8982f 0x9141cf89d10e12)) (q (w 0x7247384ee78472 0x7261c5845f0dfe 0x39c252ac6ff14a9 0x23ec52a8ee9864e) (w 0x262252ac6ff0696 0x23605680b7011a 0x1dec38b8cd5129d 0x1ddc0ef8e309dd7))))) (q (q (q (q (w 0xc2c20a8397042e 0x1af4058851f04f6 0x307c770832b0db6 0x39bc3028a811106) (w 0x1be44cd86fd1332 0x217c16581c31182 0x303c46f8a550382 0x105637f838b08be)) (q (w 0x1be437e8e911335 0x72420a819d132a 0xcec73841c98dfe 0x38c60af839e882b) (w 0x220c60f8eeb072d 0xc1c37c899b067a 0x72420a88c1047e 0x70442f82cb14aa))) (q (q (w 0xa6a0e4c6ff0716 0xb9c5cc8b5f1dca 0x22941c5845f0382 0x39d220ac6ff0392) (w 0x3ba447d4a558226 0x1a047534e6f8696 0x26244ca87f7088e 0x265c34a827b138e)) (q (w 0x34746b689e111be 0x23ec35a86fd1332 0x39bc37c899b064e 0x724452841514aa) (w 0xe2c0e086ff10be 0x15b42d58c288393 0x224c192886a882b 0x29562d48cb89127)))) (q (q (q (w 0x32e622384ab03f1 0x27ea085c10b08c9 0x1f2c2b682a71596 0x2b2e5d5884a854f) (w 0x23c35a827b0fbd 0x348c10085829cdf 0x2cc634b8b308403 0x2b2e565811310c9)) (q (w 0xc9c14f8e6f0161 0x2a640e44e6f9562 0x1bf45988acb0586 0x159c35e854a9533) (w 0x144c3694acb8da6 0x2a1410082f49663 0x8061dc856d0ee2 0xb2c16389d31da5))) (q (q (w 0x30ba54cc38b1532 0xfc0d080290022 0x19442f9863c8053 0x1b1c0044c2f8c9e) (w 0x141c28a8e719d42 0x25d43648e709d23 0x2d424bac047008a 0x2d42127c24f1986)) (q (w 0xcc0e84cc39daa 0x3e4748811e9ce3 0x6d46ca8b50823f 0x37566ea8a6a9b2b) (w 0x36564428d951185 0x309a661ccc3111d 0x255a613c717166e 0x3a863bd871719aa)))))) (q (q (q (q (q (w 0x222a753c669176d 0x2f0c3a745318a62 0x16d425c83b914d6 0x326e0a88c9a9787) (w 0x2312476c4cd11d9 0x2382127c887049e 0xce43ca4ed59a4e 0x3b3e6938ece9dc3)) (q (w 0x352772c9c319b1 0x375e3b587391bae 0x2952534c3ef14d1 0x23b40e44c5b98b6) (w 0x185c63489909dd3 0x2f1c0e74eeb8a9a 0x326a5e3cd4f073e 0x351411d8bc71cce))) (q (q (w 0x2f1e0a8815f1a9e 0x2645e38c051b61 0x16dc1dc8cd90126 0x2e9c4d18bc78d02) (w 0x349c05b89a90d26 0xf4c4e988e706a2 0x117c4ab84b90066 0x24fc41e88ad1532)) (q (w 0x121c774886712e6 0x72437c8eeb088e 0x326e37e8864980b 0x326a55bc517156d) (w 0x2f5264dc1c911da 0x17dc282887d0626 0x399e36a86d7150e 0x17ec774c50510f9)))) (q (q (q (w 0x6743b08af69ddb 0x2f22777c56d047e 0x181454086db0a26 0x14147254ef18676) (w 0x1b5436b8a870be6 0x1dda779c6bf064e 0x1541374e8d9d1a 0x10ec3178acb0ca2)) (q (w 0x18be3698bc90b3a 0x14142ad8ae11c95 0x81a317c62f0a26 0x275c3af8e83007e) (w 0x17442c287bf0f92 0x52c0ac814f0c5e 0x217413d8e8d072e 0x1a4c51a83710982))) (q (q (w 0x212c0ce8eef10c6 0x1a042db83b913a6 0x2a6436e838b10c2 0x3b0442a885710a2) (w 0x3bc44248313047e 0x3bcc4268eb9108a 0x271c0e48c051936 0x22c20a7cc9b180a)) (q (w 0xedc558819d0676 0x319c46e84470956 0xba466785b10d02 0x2c3426688d511c2) (w 0x19cc62d88be82b3 0x18be1748ccf18ce 0x16fc0cb801b0001 0xea46038ba1043e))))) (q (q (q (q (w 0xbd469185830bde 0x2a1439482830e8e 0xe643b287690ee2 0xcac05886b504f6) (w 0x15b4777862f0c0a 0x72454c86810772 0x62d881ab06a2 0x2c640a58b8506a5)) (q (w 0x8fc0d587f304f6 0x17cc2828e46843f 0xa0e36a86d7150e 0xcec058821f1185) (w 0x12ac1e68283064e 0x333c633866f1316 0x87e2d884cd05d2 0x18bc540866f199d))) (q (q (w 0xee40008eef060e 0x2a642d8821f0d02 0x2c2000c1ab0392 0x174413d86d5064e) (w 0x8fc0ce8b830ffe 0x36d419d88b8843f 0x2544667866f043e 0x2a640ac83510002)) (q (w 0x74a000c1c90d96 0x1d5c15983971a1e 0x1e9413d89d70efa 0xc9c23280b10f36) (w 0xba436986d509da 0xe5c0858b1682b3 0x1f243e3877d0e36 0x6740ac85d10b0a)))) (q (q (q (w 0x16dc340823f0626 0x42e25584470772 0x42c462833b1d49 0x19bc5d489ed110e) (w 0xba466783510ce6 0x44a9899f11c6 0x28d4586863f1532 0x271c60281c9099a)) (q (w 0x664d8c05029e 0x10e404985710f31 0x160c2c2815f07fe 0x32c41cb83df14fa) (w 0x1dec3c687a50f92 0x2a0c6138c2b0e9e 0xcc25c823f033a 0x3072085c3b90d02))) (q (q (w 0x1b5454384df0b92 0xa1c6c982fd0dae 0x53e1a184590d7e 0x141460e83131d0d) (w 0x1b5c36a8a8710de 0x56618386bf156e 0x74e4e986fd11c9 0x13b404b8c1719a9)) (q (w 0xc9c55b86d71112 0xe5a1a9c4b90d7e 0x1dec1cc8c3f038a 0x1c5c4eb89cb150a) (w 0x25c66a87310e66 0x2a0a0e2c35102aa 0x2fb411f819d1652 0x1aec1d4c6bd0ba2)))))))) (q (q (q (q (q (q (q (w 0x145c19e88290db6 0xd4c05881c51112 0xcc0e48a990dfa 0x1b6a1ffc3b90d02) (w 0x21f226fc5130c1e 0x1b522c2c6bb0d7a 0x16142dfc6d71dda 0x18be1838b3909be)) (q (w 0x20a426f8d7d1879 0xc2444488c70a2e 0x1bf41a980b10616 0x30141dc83ff060e) (w 0x1bf44d043538392 0x380400081d306a6 0xd4e37e895483a7 0xc4c45c8aab1d11))) (q (q (w 0x1b5454388790a0a 0xc1c35f8ab70dae 0x74e0e9835287ff 0x17cc00480ab0541) (w 0x1b5c36a8a870a0a 0x1afc1938287156e 0x319c16988b08f33 0x2c5c58d8c13033a)) (q (w 0x335439989cb150a 0xee42db84b9012e 0x319c08588808fff 0x2014436869705a6) (w 0xcec3ff886f10ea 0x42e2db854d067a 0x18144e587c10db5 0x25c66a87ff0e66)))) (q (q (q (w 0x37ba3e0c3b90972 0x18fc08587c1181e 0x335411f8b008217 0xcec44288c302aa) (w 0x238460787c1867a 0x1fdc440410b8216 0x1d3451a89d70982 0x8fc7778a83110e)) (q (w 0xcc19e8c730fff 0xcc3ff49ed8b6e 0x137c2c247ff8b6e 0x16163ff886d1502) (w 0x20a436d81610751 0x7144f685850a2e 0x18fc34085b70772 0x71613d834b0066))) (q (q (w 0x1af45f58a431c8d 0x7143e082830d76 0x2c41a5863f0216 0x42e22f80c70f32) (w 0x1b6c0b086bd17d9 0xc1c31785171052 0x2c4085830b0612 0x18fc063845f0f32)) (q (w 0x42e0e48c051532 0x7164a68bdd12a5 0x235413d81fb15f2 0xe5c3bb89d713a6) (w 0x21e445c8155047e 0x7121d4c33d0676 0x55411f87f303f6 0x16160048e06838b))))) (q (q (q (q (w 0x22e435d86bd09be 0x2352317c6cb1b6a 0x1e6405881c5181e 0x16120e2c62f018e) (w 0x1b6c0b086bd0c06 0x71443c85171052 0x31c3cc80b10752 0xc2431741c588be)) (q (w 0x2c41a581c5060e 0x117c0e9810b0f32 0x31c0e48c051532 0x2a84463410b8002) (w 0x335438b86fd0ef6 0x22220e2c34b02aa 0x2c40e281d38dfa 0xea619e83270676))) (q (q (w 0x1414317c6fd1911 0x1f0635f86d50dae 0x182e30584df0e21 0x20a436d86bd0c5d) (w 0x182c0e281d30a2e 0x117c1d487c10162 0x1afc55b8e66838b 0x18245ea41d3860e)) (q (w 0x313436d86bd0753 0x2ce418485171052 0xc1c30581d30162 0x271c0e283528c17) (w 0x42c0e2c45f0c16 0x40e48c051532 0xc0c04281008003 0x21630985c9050e)))) (q (q (q (w 0x4085c6fd1155 0x111c2558e6e8c17 0x3a7c63386731146 0x2244266868105d2) (w 0x226c62c83b9161a 0x13344538a351152 0x40e48c05108e 0x2dc4e988908c5f)) (q (w 0x317c3d2871f01a6 0x12e43408155012e 0x328441447118772 0x228a3e0c517067a) (w 0x229c54c84c10e22 0x1f04435862f1136 0x40e48c050c16 0x6b405789408e23))) (q (q (w 0xe641b982450472 0x1de43b283970ba6 0x1a0454c80290402 0x5541a586b50772) (w 0x8e62b6827b012e 0xcec54084df11b1 0xc2c11c888e848b 0x228c34a8adb048a)) (q (w 0x22a462c827b0fbe 0x297c51a83d71122 0x1f0443580970e22 0x2c425c83b90d6a) (w 0x117c30587991136 0x445381c9180a 0x182a000c62f018e 0x66028001138e)))))) (q (q (q (q (q (w 0x38c211cc4ab162d 0x2a2c691424582a2 0x1e9c5b682a68ba7 0x2c5c3cd82a7879a) (w 0xa7a305c4470d02 0x34bc3d489cb1cfe 0x19cc4d488e712ae 0xb9c4f08d6d13a6)) (q (w 0x36944338eeb095a 0x18be0e480010df2 0x18be31786f91345 0x39ba388cccf10c9) (w 0x174469147c18ce6 0x12ac22387c08fff 0x1c4417385a90772 0x1bf44aa88e5131e))) (q (q (w 0x43178d1d0d02 0x2b4c3ef47118392 0x2ce435a827b0402 0xf340588849108a) (w 0x3b1c22385a90772 0x129c7798ef11d82 0x215c425885d10aa 0x3694356880110a2)) (q (w 0x34741738c670e22 0x72431780011532 0x20a2388c56d0d02 0xbc58747c1867a) (w 0x55404b802901b2 0xac40d681af1102 0x8043b287330566 0x2c435a827b0612)))) (q (q (q (w 0x237445f8351093a 0x1a0454c895f1256 0x12e466d8d1d0ada 0x19cc54d83b90b52) (w 0x278433787c105ce 0x28aa100c1c90002 0x53477348d984f6 0x1df43a084ed072e)) (q (w 0x17443d281870da6 0x2d0c52a8b170fbe 0x22c40aa80970052 0x235c40788d11b22) (w 0x2c422c86b511b2 0x111c5588307064e 0x19cc3378a9b0402 0x1a0454c89e105ce))) (q (q (w 0x12e40008d1d0ada 0x37020a6c3b90b52 0xdcc5bf80b109da 0x1cc439989d71396) (w 0x21e40aa809701a6 0x19bc46a87c1016e 0x25342568d1d13c2 0x2a643888cdb029a)) (q (w 0x1a040e4862f0002 0x61e6b68952829b 0x55404b8b2d162d 0x238c3e080b7110e) (w 0x129c3378ba910c6 0x369452d89e11ada 0x2a640a681871a3a 0x5360e4862f0002))))) (q (q (q (q (w 0x20c3c6050655 0xc9c14142019ada 0x1db41b980b10d7e 0x2dc4a88d2f0f62) (w 0x218466d88e11316 0x1bf44d08da51a3a 0x18bc0a68201133e 0x11ec0008a990392)) (q (w 0x333469740018002 0x3b5c480414d8fee 0x222418a830d118e 0x2743f341c9862e) (w 0x25c06942018546 0xdc41eb428382aa 0x11662fe8dc886e3 0x1982317c6051b55))) (q (q (w 0xccc49646618d7e 0x109e2bb84268e23 0x2ad22d2c6990b49 0x1a7471148d98d3a) (w 0x27b63488e40925b 0x3892521c69b1c9d 0xcc46c74a7d8a1e 0x2a6e2858abc9533)) (q (w 0x9aa550c6b90dad 0x1a2c65c426b8d16 0x2af66638ed2956b 0x2952565c3291d21) (w 0xc2c0fd4a558d16 0x101e286840683f7 0x39aa286c68f1d35 0x16ac5d04ad38d0e)))) (q (q (q (w 0x17be34085ee95b7 0x3b8a570c2e71b65 0xca408f433f867e 0xca635b85c2823f) (w 0x306a12fc5a904bd 0xeac3c845c38d16 0x1e463458e7a8d6f 0xf9a3fec68b0ff9)) (q (w 0x3a140e943e78836 0x2c063408c9c83a7 0x4fa40ac68b1029 0xa44046413f8d02) (w 0x2c362db8e14811b 0x28aa014c3bd0051 0x1a045584a2b8d1e 0x2c5e2db8d3c9563))) (q (q (w 0x2b6a569c4a915a5 0x17541944adb8d1a 0x97e345825e8653 0xa22eac5a91601) (w 0x16a45584029812a 0x2c061648b169563 0x40258bca4d0f5d 0x34cc5ae4b1b83de)) (q (w 0x2cb60058c6e9653 0x15e2045c08b01c9 0x2a142358d610892 0x1ccc0cb819f1396) (w 0x12e41dc8cd51786 0x3752072c0970b6a 0x35041224579833a 0x2e161a58ede9707))))))) (q (q (q (q (q (q (w 0xa0a5d0c70711bd 0x26225d4c2c71b3e 0x2ca47194bc38e0a 0x274c71982e90d06) (w 0x160a594c0010dba 0x297a101cd230406 0x2843f24c05898e 0x304e19d8a80980f)) (q (w 0x2ca442d8dd10d59 0x1a2447681c09837 0x260a476c8db0716 0x274c4764c2b8dfa) (w 0x2e6a476cb291836 0x306c47680a71472 0x32a45aa8b609473 0x274c36e838b1472))) (q (q (w 0x70c60d88ed0996 0x2d1e4058b469473 0x132c5a38aa50d55 0x306c4768a39014e) (w 0x2f24207847c91db 0x28e636b86db0cea 0xa64511ca311445 0x219c263850f1472)) (q (w 0x2f22518c2e90df2 0x28c46e74a398c06 0x2be2518c2e910b6 0x23b2226c56d089a) (w 0x23d2476cb291462 0x143c35486710cde 0x1a943378c969463 0x1bf47294aa58a1e)))) (q (q (q (w 0x1be44c24b298dba 0x2f745ae4b478002 0x239a5aac9d316c2 0x1a2437c8bdd93a6) (w 0x181c20c4b47968e 0x12cc4c444198876 0x1a5450d4c1b8976 0x131c51a4a1b897e)) (q (w 0x30fe050800c987b 0x253a626c7051149 0x1bfc4524c5b8dfe 0x326e50c87ce98bf) (w 0x7e264ecd4d0fed 0x2e6c5a341f98f4e 0x1f9a650c2d30d2e 0x1bfc4cd4ca99432))) (q (q (w 0x328637c8ca11973 0x26446938c3d1351 0x32844738cb912ae 0x328637c88ed168e) (w 0x22b41738a491971 0x292637c8b471942 0x2924650c4bf18d1 0xb1c55e4a49968e)) (q (w 0x1e9c64e4b478716 0x287264ec0b713ae 0x16bc44d4cb98d2a 0x16e44a94ccd8b5a) (w 0x383a666cccd1152 0x349c4cb4d0f8d92 0x34ce4a7898911be 0x253c60d84b11299))))) (q (q (q (q (w 0x2843f54c1b9836 0x353639d829e9a7b 0x10e602887970871 0xd445c28327029d) (w 0x180c2f98b5a829f 0x131c28789c111ea 0x236a1a8c8a51156 0x314435649c19a3a)) (q (w 0xd2c0a780b096b7 0xf54686414f9492 0x31c3cc8c2a8697 0x2e1437f897c970b) (w 0x1b7473c8b5d0002 0x21437e8c8a970b 0x2a1c36a86d70a12 0x1afc1938b85121e))) (q (q (w 0x17cc37f8a7c921f 0xc9c48786d50dae 0x39d2487cb850d7e 0x180c43b4b858dfe) (w 0x30ae35d86bd0db6 0x2ca659480011305 0x2bc611f8af11505 0x2a044aec6bb12b9)) (q (w 0x30aa686c33b09be 0x21fc6db87c1067a 0x22f41848af102aa 0x25fc16580331a1a) (w 0x2ca45aa80011142 0x30ae2a686dd0dfa 0x1b7473080011295 0x3944000897c9a1b)))) (q (q (q (w 0x1b746868c2b0dfe 0x1f0433a8a2c9857 0x349c4434d61898e 0xdca6bec88110de) (w 0x12cc05b815516b2 0x263c47288890066 0xcec5fd4b599156 0x262c57888be97f7)) (q (w 0x238457888b09b1f 0x276411f88c49b23 0xc2c6c78d911a4e 0x363e0198d7d02aa) (w 0x2e6c62e82991d91 0x19bc35d86bd127a 0x30f45fd8d8f06a2 0x2d1c6b086fd16b2))) (q (q (w 0x153460284c70a1e 0x24f65c283519856 0x1af430186ff1c25 0xcf451481610db6) (w 0x1aec53e41618a36 0x230419d8bfb1502 0x2654441830b15e2 0xcc0b08c1f0dfe)) (q (w 0xd4449e8c5f0596 0x7ec43c41619856 0xd466028d6111aa 0x143c1a88bfb1495) (w 0x253437e895518b6 0x2c461581611136 0x53c52488ed121e 0x14142fb887682c3)))))) (q (q (q (q (q (w 0x71436b8a870daa 0x29c45c282cb142a 0x37ea0e2c6bf064e 0x1afc1938a71142a) (w 0x228c34380011142 0x2ca20e2c6dd038a 0x1bf45ac43518dfa 0x30146b083530596)) (q (w 0x131c552435186a2 0xd464e3835086a7 0x8fc0fd46fd970a 0x262444188c111be) (w 0x274c19d833d0dfe 0xd461a886fd14e2 0x11dc70786bd192d 0x1a4c51a8cb315ba))) (q (q (w 0x42e1a8810a8dfb 0x2284085835318bd 0xd4445186870002 0x23b40b081c50162) (w 0x58666d810b9492 0x2bc20e2c9d311bd 0x1a240e243518612 0x58437f897d0002)) (q (w 0x28d4169834a86a7 0x1b741a984bf149e 0x58408588ed018e 0x5862e483028217) (w 0x1e242c986e10f21 0x1fdc3b4876b0e8e 0x2704163827b016e 0x16a41e6849d0162)))) (q (q (q (w 0x25fc4c084b30ada 0x34346b7800112f6 0x23b436e8c671ada 0x42c173814f1492) (w 0x31c2678a5a8003 0x1fb2181c10b11da 0xb9c19e875904ba 0xc0c34a89e08697)) (q (w 0x65d3810b0002 0xb9c23d84c71461 0x42c0008b850607 0x11e436b43539492) (w 0x123a343c32707e6 0x1d1c3c485930dc2 0xf343fb87690ed6 0x9ec05b856d0b52))) (q (q (w 0x26244ca88df132e 0x316c36e8b5d0dfe 0x288433786870162 0x296c0898d1d13c2) (w 0xb9c0a780c706a6 0x42c00083031836 0x42c23d88ed1492 0x408582e7149e)) (q (w 0x42e01983508003 0x53e192832310d9 0x17c1178c21141d 0xb4c34b82851846) (w 0xd4610f88c08607 0x1a5c14287591475 0x23e4192888086a7 0xf261e484188f23))))) (q (q (q (q (w 0x3ba220cc0030fc9 0x28e436d48ed8be6 0x24f62788cae921f 0x325a4e0c6bb1c8d) (w 0x223a514c6bd0a0a 0xc9c36a4a3193e2 0x2b1a51cc5fd0d7e 0x29264f88ea9062a)) (q (w 0x27c0918975023d 0x7ca091c2870006 0x352c2be41f38d8e 0x25d649e86b70b06) (w 0x23b20b0c6c702c1 0x1b5436b8a87156e 0x79456748ed8d7e 0x1adc2c14a4b8502))) (q (q (w 0x296e4ff88a28b07 0x1e7244bc9ff112d 0x22323cec66f0d8a 0xbcc449832513fe) (w 0x2ade60788e8954b 0x2342563cabf11b9 0x341c6d74b29941e 0xc945acc6c51bc6)) (q (w 0x23a449c888c970b 0x30450749398d8a 0xa941968ab7157e 0x306143814f05fe) (w 0x29120a7cd270f25 0x1eda55bc92b1056 0x1a925fdc1b51996 0x2d6460dc67b0926)))) (q (q (q (w 0xc9422f80a50dda 0x30861a18001050e 0x109627281410849 0xa1c17f80a50dda) (w 0x29462728a509857 0x138422e84931af5 0x316e05282870cf6 0x18b462fcd7d10f1)) (q (w 0x2a944418889157e 0x2532552c0a50dd6 0x2c4655f8a5b1622 0x2c444ff8b051149) (w 0x1cfc38b879f16fe 0x2a9404b8501021e 0xc140768087141e 0x1bac62d8007045a))) (q (q (w 0x30ac19180a50dda 0xd0c000845f1842 0x1c0c38282870cfe 0x21e1c9838d071e) (w 0x27ac67c84930115 0x1944b8867b0a2a 0x3d40fa81f70016 0x341c17f82fd0f6e)) (q (w 0x210c14383251bc6 0x336c4c9408b814a 0x335439989cb16fe 0x3d644680970a02) (w 0x25644f088af0116 0x21c4ce8925014a 0xd0c000845f0716 0x1d72043c7050cfe))))))))) (q (q (q (q (q (q (q (q (w 0xf24465408b833a 0xf7c21c80690116 0x16dc1dc82ad0f1a 0xd341a78ba7134a) (w 0x117c08385151272 0x21041c88393071a 0x1b243638d9d07fa 0x24944ac80330972)) (q (w 0x1e74362899d0716 0x43818705010e 0x1e744ce895901ea 0x438280870d8a) (w 0x1b1404340698cfe 0x1a6000806912ee 0x283c376849914bd 0x22e0038dae810f))) (q (q (w 0x1eb421c874307b9 0xf3455a806707fa 0x19460e80330b62 0x18ac44888d511c6) (w 0x12b44ff862d0c62 0x2b1c4728d790a7a 0x235c46f8811101e 0x274c37685270dd6)) (q (w 0x43828703014a 0xd141a483470686 0x23a207ac0690162 0xd1407a81f793a6) (w 0x3d603480010162 0x25c2156c2d318cd 0xc1637785670c62 0x2f40ce861b0f91)))) (q (q (q (w 0x27fc44843918b56 0x6421e4c9d30727 0x17fc67541918982 0x1eb40e3874311c2) (w 0x14541824499879a 0x28045bf43058876 0x21bc04b850119aa 0x126455a8527060a)) (q (w 0x238c0c888dd15fa 0x23545b484b90066 0x307440888e506e2 0x274c182c67f018e) (w 0x71436086c30792 0x2c41a287050e06 0x3d607a80690686 0x3d4482834503ed))) (q (q (w 0x32f2034c00100d2 0x257c55b40f5888e 0x8e422a8ab4838b 0x1ae436289028793) (w 0x186e2828e1688ab 0x2a1c36a8aa10be6 0x26444c788f9064e 0x147a364c455157e)) (q (w 0x17cc70b405980b2 0x2a8454386d5170e 0x264447c8327050e 0x2c4a4473f88aa) (w 0x1bb41438c1a8ebb 0x115439f80b10d36 0x1623cec34300d2 0x1b5c2e689490a7e))))) (q (q (q (q (w 0xbf44f68dfd1ba6 0x240419382870d36 0x1e744d688e5131e 0x1a4364845508be) (w 0x21c39f40598686 0x1a7403484550686 0x14fc2e6875c8d93 0x1bb43758a870dae)) (q (w 0x13e4087473f85fa 0xc9c143873e8ebb 0x1b244d6898f1202 0x1a422a80590d3a) (w 0x172430d40598686 0x2a1c36a86d705fa 0x2afc1438991064e 0x172603484550686))) (q (q (w 0x1a430dcd731335 0x1cfa364c5c90c7e 0xd0c34d86c9064e 0x164143806908aa) (w 0x1b2438389888d93 0x16605880590b92 0x1641a2806917b9 0x2cec0c189d08b93)) (q (w 0x8fc39987370e7a 0x21bc45880971656 0x37f4033833d0676 0xcc2d88c1d00ca) (w 0x18c4315853f0a86 0x1bb46c588d511c6 0x2a540b1839313da 0x237c46b88d1101e)))) (q (q (q (w 0x2afc34d88e51022 0x21a2a1c0010e2a 0x1c542a186c98d36 0x171460e45438002) (w 0x2afc5d0473f8daa 0x72a3cec0010e2a 0x1b2247cc5b5033a 0x150c3ce80010e2a)) (q (w 0x1b260048b2c8a87 0xd0c1a283470a85 0x23722a1c5c900b2 0x1641a2854313a6) (w 0x150e693895680b3 0x2e1444545c99352 0x1fbc3d8871f0506 0xd0c22f86ed0a4e))) (q (q (w 0x115405b84ad090e 0x1a41a28903050e 0x4052806911ce 0x2ad222ac05913a6) (w 0x235460e80330932 0x37823cec4ad1af2 0xd1c0284939867a 0x10dc6c987970162)) (q (w 0x4442a980ed0802 0x1d043dd8bf90eba 0x1e943cf83cd0e3e 0x111c1a18c150a22) (w 0x14604b8163095a 0x2e3c2c58a9d1839 0x1a044708d110bfa 0x362c49c886f00a2)))))) (q (q (q (q (q (w 0x2bf4293879d11be 0x2a54376862b11c6 0xe4c47280a513da 0x5c09780b711ae) (w 0x438a84870686 0x100619e8df480a3 0xd14058832711d9 0x2bca21bc86f1112)) (q (w 0x32f2288cafd152a 0x149c21b8155012e 0x12b422386ed0802 0x121c28880010e2a) (w 0x277c3d944378686 0x2c4ff86810faa 0x2fac5f68c1d0012 0x142c30c862b0ba2))) (q (q (w 0x34b455086eb0daa 0x2d623a0c33d152a 0x23941a280b1050e 0xd0c22f833d0e82) (w 0x2c0c15a47418e2a 0xd3c4ff886b0356 0x21d444380d7069a 0x1c7c3b6886f10f6)) (q (w 0x2b4465e87b1012e 0xd0c54a86ed0a4e 0x438a84ad088e 0x25c2938b20869b) (w 0xd344cc88890dda 0x1c5421b8741183e 0xd0c24385110002 0x1464e980510d22)))) (q (q (q (w 0x312c36a85c51c55 0x2a1c39f434d867a 0x238c32088d4869f 0x235221bc86f012e) (w 0x35b4448851199aa 0x307470588e1086e 0x438a834d10de 0x124138807c886f)) (q (w 0x15642ab8d2905ce 0x18d454b80650aaa 0x9421b83ef0b8a 0x18fc256838b01b2) (w 0x21bc04b81551022 0xd3c19d853d069a 0x2352024c0010e2a 0x307470588e10472))) (q (q (w 0x21bc04b86d30b8a 0x3cc2dd407d869a 0x43c60e803d0082 0x1f427685130222) (w 0x25c46b873d1396 0xcec458834d10de 0x1ccc0244041869e 0xc9c05883470082)) (q (w 0x5c0288d79069e 0x1bb40568b29025e 0xd344378155014a 0x438a834313da) (w 0x14405b8ba1016e 0x1261fd86c8802f 0xbf42728a870b9a 0x1461438d93064e))))) (q (q (q (q (w 0x305446f8d790081 0x32f439986531396 0x21bc0aa80970506 0xd14468880f069a) (w 0x14405883470692 0xd0c37686eb0a4e 0x438a84ad088e 0x5e4e98691002e)) (q (w 0x122020c3271d75 0x14654386d50b8a 0x1f637586d7171e 0x43e301851d152d) (w 0xe3402c801708a9 0x23ec1a288de802f 0x5e1c7801680b3 0x1414088cb911b39))) (q (q (w 0xc9c36b8a870daa 0x26c438a8343050e 0x23a41a2890500d2 0x1b52097c001002e) (w 0x10407d8a870222 0x4bc1438d93064e 0x26c438a834308be 0x23a41a2890500d2)) (q (w 0x259200bc001002e 0x10618383090616 0xa8200bc9d3002d 0xb9c4574069822a) (w 0x44628a8c9081f7 0x456374862b0092 0x44421d8a590c99 0x1ed46a08c6c825f)))) (q (q (q (w 0x4b42e081890a66 0x8d4327412d89ae 0x45428389ea8313 0x22941b88190822b) (w 0x263a138c9ff14b6 0x9c21a4ccdb0e06 0xe5a1a6c0c70e0a 0x35046aa41898312)) (q (w 0x6240a882451282 0x19c21f81150dce 0x5c1bb89d512e2 0x12b42238001014a) (w 0x202c44e8809112e 0x2d6436289ff1136 0x9ec13e81af0162 0x1fdc157827904fe))) (q (q (w 0x1ea43be876d1396 0x226c4548d2f0f62 0x5c22f837116d2 0x27fc2438001014a) (w 0x5320c4c393016e 0x224c454814d84f6 0xdc40c48b691136 0x27fc1c98705114a)) (q (w 0x2dba0c4c67f002e 0x62400080a513c2 0xbdc734812c8313 0x1dc44e5878905ea) (w 0x1d943b5841f0756 0x9ec1598d051456 0x12b42238487016e 0x91605289e0825b))))))) (q (q (q (q (q (q (w 0x6241a6434f8002 0x1acc096418993a6 0xaea1a6c0b1025b 0x1c0c444438d86ea) (w 0x6244ff886a871f 0x39641bb89708313 0x6d43ee809f023e 0x17fc70b411f905a)) (q (w 0x14dc37386490be2 0x262c4b8843f022a 0x8fc1c8837713aa 0xa1c08f88bf16b2) (w 0x20b405887910d8a 0x8543ff898a8757 0xce417a81df0f2a 0x1d9445f8771150a))) (q (q (w 0x2c6457c8235047e 0x16c41d586b304f6 0x23744c680330356 0xdc40c88b69129a) (w 0x29400b845f018e 0x33ec60443ab8002 0xeac1a4443795f2 0x27c446043498312)) (q (w 0x18b46d48b688757 0x188c3f44455946a 0x100c27883bb161e 0x57c064846908d6) (w 0x40c1cb866b04fa 0x1f2c4e5877b15f2 0x1d3c59b80af13ae 0x5c0e88d450e9a)))) (q (q (q (w 0x16c40d580330cfe 0x31bc655808c8193 0xe544608db1036a 0xcc0d580c9047e) (w 0x20c44a78d5b132e 0x237c4978963105e 0x1b1414384550e0a 0x22ec00080a5002e)) (q (w 0xce43038b3c88d7 0x27141178df104de 0x1bbc2cf82291c26 0x115452184970d82) (w 0x135e51a862d16d2 0x2bd40138185161d 0x1dc459d873905ea 0x1d943b4876b1b62))) (q (q (w 0x2be4124823b072a 0x356c4cb81ab0192 0x253c13d803309ae 0x237c4978963105e) (w 0x11ac05886b30e0a 0x29400b838b1176 0x358a0c2c1c30002 0x2f0c0c283958e0a)) (q (w 0x220a0c2c1890692 0x220466d83498e0a 0x2646a74185830a 0xe5c06a82af02a2) (w 0x1ec43be871f0eda 0x149c68287ef04fe 0x27544b88067022a 0x25ac11f8b5906ee))))) (q (q (q (q (w 0xcc1278837126e 0x121c00b845f1a4e 0xa1c36280b7095a 0x25c408a427f864a) (w 0x1ba4376863113aa 0x1dac3c487ef0a4e 0x9fc410895307e2 0x2dc00b86c5050e)) (q (w 0x19fc00b8001069a 0x17c467541158a9a 0x71c3a18c1d11c2 0x14dc5e287ad0932) (w 0xf342438afd0a4e 0x9fe1b88b6911c6 0x16243c18b4f11c1 0x159c215864707ba))) (q (q (w 0x25c40888c1d0a0e 0x1ba430c862b0c62 0x36421a6c8d51022 0x52c09786070bfe) (w 0x307418281110dca 0x9fc1a686c30d82 0x238c01983cd0b62 0x2bf408a881111aa)) (q (w 0x5c31f837116d2 0x12b42438001014a 0x1a3c33f812c8223 0x5440af80d0822b) (w 0xee4578819d19b2 0x25bc76c89a1047e 0x5c01987031276 0x2dc25684470cfe)))) (q (q (q (w 0x2c422f8ba7151e 0x400b854d022a 0x1c0c47240d18222 0x6140c4811101a2) (w 0x4462438d3281a3 0x44408ac4cf1469 0x121c22f80c70e0a 0x3460c2818901a2)) (q (w 0x4461b88b6918bd 0x3443828883071e 0x3460c48185090e 0x21a096c3030379) (w 0x342043c6c506ea 0x5344d440d193a6 0x2884481899112ae 0x4be57082e719b6))) (q (q (w 0x3bac1b88b690b91 0x3b920a6c8ad11ce 0x2e9c4d186810772 0x22b422f89570066) (w 0x239c05b84ad088e 0x3e45658122830b 0x336c0c289908247 0x239c0978287064a)) (q (w 0x6a45c14189802e 0x16e46a2818301aa 0x60e12580170066 0x1dac59d873912ae) (w 0x2dc4ec87f70ed2 0x336c4c88961095a 0x92c0c4890304f6 0x4bc456814d135a)))))) (q (q (q (q (q (w 0x24fc4b9883d002e 0x27fc456412f91ce 0xe5a0d4c0d10313 0x3a3c3f34117822e) (w 0x8fc46481b50a62 0x26446d880ad022e 0x32ec69381ab0b62 0xcc44588e71352)) (q (w 0x28d422a84ce8607 0x117c06389570606 0x12dc0b180a5002e 0x6a4445812f1336) (w 0xc0e00080d106c6 0x2bd401381970e11 0x2cec39c839f1346 0x8d4124823b1dc2))) (q (q (w 0x1da43b580b3015e 0x2be46d88b191192 0x32ec0d585b10fe6 0x20f400b845f1352) (w 0x239c13d893f12e6 0x85a013c9570066 0x9bc19c84330c5e 0x8a464c822f1be2)) (q (w 0x1bbc36089c50b3e 0x133c521849708aa 0x9c51a862d16d2 0x29422f838b018e) (w 0x266c25b81630002 0xc0c013c9030386 0x6a4068888b025e 0x222c097899b181a)))) (q (q (q (w 0x17842bc40af81a2 0x4be2d78b1c81a3 0x2da2057c9d3015d 0x64408841a986e2) (w 0x27fc4358371018e 0x420089d30223 0x21b46fe85be8453 0x34443c423b98e6)) (q (w 0x27844358ba7110a 0x8a444480a508be 0x438a84010476 0x2da2124c0af0453) (w 0x2fb410f87d5075e 0x31745f580090016 0x1b544ff850b0be6 0x18fc6f0810f1542))) (q (q (w 0x1c1c709410f867a 0x2a1c36a8c890bee 0x1c54625850b067a 0x1c1c4ca43038002) (w 0x231a182c3031342 0x322c0b1803315e2 0x22921a6c9991156 0x34472243778e0e)) (q (w 0x5c1a683770e0e 0x2554383894e81a3 0x142c182834f01a2 0xcf462586d5150e) (w 0x2bc0008715021e 0x1a3c64e40d1802e 0x19747538c28821f 0x92406843058b6a))))) (q (q (q (q (w 0x15142498a5e81a3 0xdf402886e90cf6 0x1c54625807d0a16 0xa1434e833d0002) (w 0x346057824901a2 0x32245f585f31341 0x384c2f98998869b 0x1ba4316888686ef)) (q (w 0x147c43684d9043e 0x1b5c5438a81190e 0x22244ff886b0daa 0x221c22a888086fb) (w 0x21c411f87f313b2 0x21ac1be832718e6 0x5c22f80a513fe 0x307c00080af0e2a))) (q (q (w 0x220c383886f1112 0x2be12480d113a6 0x159c323840b0885 0x2afc29c89c51406) (w 0x8cc1bf40d18d36 0x14e406881391406 0x2ba068c69b157e 0x2b45d440af9b4e)) (q (w 0x111433584a50493 0x2dc5df437d802e 0x33ec2cd438f888e 0x1a34335866715f2) (w 0x2bfc66a44338356 0x180c598446b872e 0x13ac17c86d68927 0xde405f850508ae)))) (q (q (q (w 0x14e465b8abf090e 0x12205fc4930d36 0xf54252867908ae 0x124c05f837f0286) (w 0x280c1198cb715c6 0x2fe55f85390d36 0x2dfa068c0d1152d 0x12664e583271b12)) (q (w 0xe5a26bc5d11415 0xcec46344f19d42 0x14c650082828a3b 0x31c1c9838f04e1) (w 0x33543b18af8871f 0x23744c6894d04f6 0x29fc57c4533802e 0x1cc439989d71396))) (q (q (w 0x23744c6894d19aa 0x14422abc097002e 0x2efc3d280b70e3e 0xe3c2ab844716fe) (w 0x6440a6867f0a02 0x31c0d4837113fe 0x22b21c7c54d012e 0x305a288c8ab0e06)) (q (w 0x26844aa8cd50772 0x117c2808703174e 0x25c1c7834f0a22 0x92c2784557815e) (w 0xd3c2888557135a 0x2bc0aa8017071e 0x31c2998270871f 0x9ec05b8ba889e3)))))))) (q (q (q (q (q (q (w 0x28a44704511802e 0x272c65b8239183a 0x3354019873304fe 0x13c4288839311aa) (w 0x117c06387990162 0x124c052854d012e 0x438a80bf15fa 0xe3c057838b0352)) (q (w 0x92c0198116817f 0x26344518ccd0356 0x9fe46e898f129a 0x280c3768ce90da9) (w 0x32f40588527064e 0x25c0aa80b70a22 0x111c0008715014a 0x11ae125846a8727))) (q (q (w 0xe4c46a889111ca 0x55400b834f04fe 0x2fc66d8afd015e 0x1a04072427f871e) (w 0x2534451898b01cb 0x20ac4af892b131e 0x1ccc24c80b08727 0x2ea414185110cb6)) (q (w 0x25c00b80b70d1e 0x2382141c0010e2a 0x235444888e501ca 0xa0c468880f11ae) (w 0x35b45d38cdb0726 0xe3c057845f04fe 0x1c76d40bf817e 0x283c15f837b037a)))) (q (q (q (w 0x11aa072c2d3050a 0x2fa13fc155002e 0x19fc6bb40bf93a6 0x129c51b437b812e) (w 0x2b429840bf817e 0x115c1be84a5182a 0x196c124437d8a7e 0x14fc22b837d094a)) (q (w 0x2c4c5c44249802e 0x8fc39988c11396 0x229428080c919aa 0x20bc4cd88df1ab6) (w 0x32604b892f12c6 0x1f2c11a85690205 0x6ac398811713ae 0x116439380330b62))) (q (q (w 0x1a343828249115a 0x2bc04b8155002e 0x2fc45d8001014a 0x92438288e68493) (w 0x2fc45d80af0192 0x26a2064c34f07aa 0xdf64cb82498e0a 0xe3e4a7870512ad)) (q (w 0xee458087a508cd 0x237c4ca88a50a02 0x24bc4b1882f1336 0x33fc456446b812e) (w 0x32423587050927 0x22ec057837d071e 0x2292064c34f017e 0xd4646f899506a2))))) (q (q (q (q (w 0x16c40d5823f022d 0xdf645388c30066 0x1df44e78203072d 0xee444787a50f42) (w 0x15b46168b1f18b2 0x25c0aa80170d02 0x80c1be88e08407 0x1c540aa801706a2)) (q (w 0x30b44cb42038002 0x80e10188a9133e 0x254444d821f1171 0x304c101895311aa) (w 0x40648715138e 0xd3c05f80af002e 0x31c26786a48193 0x80e00080a508be))) (q (q (w 0x186a064c0bf0192 0x9fc4cc421f872a 0x1b521a8c94f114a 0x45c1a6823f0a3a) (w 0xcc2d881ab185a 0x1c1c47289551156 0x1c5431c853f06a2 0x55400b845f043e)) (q (w 0x2fc00080a5015e 0x265a08bc34f0192 0x2fc08b89a70e0e 0xa0c4cd41178192) (w 0xdf609e88df1312 0x1c1c4728283131d 0x4f41ca837d1ae6 0x2bc05f80c9022e)))) (q (q (q (w 0x1dec6698df08193 0x335436087171c26 0x9c4521894f08aa 0x55400b80c70c5a) (w 0x2fc00080a5015e 0xd4208bc4870192 0x2fc05781171ada 0x271413741178192)) (q (w 0x1bbc4f88df1045e 0x1c144ab84931932 0x1ae436286c1092e 0x27fc521845516d2) (w 0xe2c51a85250c5a 0x32400080a5015e 0x8fc463413d822e 0x26843bd83971546))) (q (q (w 0x22ac3938c2d0e2e 0x1c1c04b8155002e 0x8bc3838954845f 0x45c09e834f043e) (w 0x452057c0bf015e 0x2bc064845f018e 0x297a057c9d3017e 0x274c5a340bf899e)) (q (w 0x2f1c4d240af815e 0x2dc69389ab174e 0xcc66d8993088e 0x25644f084b9115e) (w 0x5c22f8b5506e2 0x2944a189771082 0x32600080af11d2 0x2a0c44683031349)))))) (q (q (q (q (q (w 0x2cdc4ac8b2b0066 0x8fc1cb877b0e2e 0x278460988af1196 0x58c38289b10e2a) (w 0x29400b80c9133a 0x152a064c001015e 0x274c064411589c6 0x17ec2828d9c8193)) (q (w 0x249208bc6d709be 0x2bc064813d8716 0x256465a89aa843f 0x11ec6b6888d134a) (w 0x26bc10f89b10802 0x466d89930192 0x9fc4ac422f815e 0x87c4d88401111a))) (q (q (w 0x3244d7822f115e 0x361210fc0af0002 0x398a117c2e7067a 0x2bc10f899d0192) (w 0x2fec46540c98002 0x22bc089813c843f 0x406480c70596 0x405789b1015e)) (q (w 0x264c156899c827b 0x11ec4d286410e0e 0x223468980971356 0x26bc4ac813d045e) (w 0xb2c5a388af0226 0x406380af0192 0x3b74767824e815f 0x303c0d48ecd1462)))) (q (q (q (w 0xc340588d9519b6 0x3261838317062a 0x32409ec9d30299 0x1c141d540c993fe) (w 0x2c46ca80af062a 0x32418b8315061a 0x270c06c414d815e 0x6ac0e887550e72)) (q (w 0x115411f89a90b62 0x27c436282871192 0x239c05783071492 0x405286a705a6) (w 0x255c26788ad0066 0x58c4ff845f018e 0x268c0008d7b1336 0x32605780c9029a))) (q (q (w 0x406484a71af5 0x22e4693888e8193 0x53c661414d917e 0x5340da811f0246) (w 0x4440d48191049e 0x44606383711dba 0x1b1408883750181 0xc5c18a830d0162)) (q (w 0x2bc1838001018e 0x3064ff813d0a9a 0x44605787051589 0x6ac0468dd7055d) (w 0x265c65587eb0066 0x1c140da88bb129e 0xd240578317002e 0x44476180af062e))))) (q (q (w 0xc5c06084551986 0xc3405886c5062a 0x2bc4ff8001014a 0x2fa046c0c10406) (w 0x2c4052808d010e 0x422f80c7061a 0xf9a046c0c1015e 0x348c56d84490b7a)) (q (w 0x1f243e98dad07be 0xee45808eef0f1a 0x255c4d48c590066 0x18fc057830708aa) (w 0x22b449f89730d02 0x239c00080a5107a 0x5fc2870d8a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1040449),(4,128657491853459),(5,128657491853475),(6,131952268165232),(8,130868728892618215167950853),(11,46733606772761),(19,23295492566925703986032560853476715001661893189657),(20,2353017036080757964170407656497157),(22,693275741697817789794676293649),(24,812120101421584147896101838865),(26,54503702640835042062978554688285376516),(28,10201727113),(29,65288783417701809146478736),(32,76776124723999430064709691),(33,1582216129874555527191914881269764),(36,9224480051020600803506),(40,76473782570679064679907506),(44,8264979114614571147327),(48,14497013929),(49,12953510045),(50,95668115996806),(52,995398883688554651),(54,99135754527523827993837585),(55,1052278352537139713558777528328),(57,65289927187904619238072468),(61,1085498367919521996),(62,77078356178969066445701298),(65,609131789255712101706524459157),(66,41543243233435992865833255967204409500),(67,1148553159339630775),(69,75566940505900969258008739),(70,631425591254073302051591749657),(82,2023550),(87,46733606748185),(88,1523770),(90,1764762774112797123438590556241924),(94,13134644787066249257001),(95,190836675108243117054523111434792506598497710334476313),(96,77078319244936970460733465),(97,963870386017198226),(98,4381530368342877960579801465110664),(100,631425591253960712060907487257),(102,864791195355127833),(103,9334921800491069710505),(104,5172640922157220112183269160075446),(112,16980598910),(114,5172623584951561236781331098304662),(117,32611015415260446786770271848805858271620312907780),(122,19608019702233996569353263451172159508),(123,75566055071195379098968221),(125,139650392899624),(126,986391685037916307),(128,619035913036677177452637946002),(129,7261870194180952373618037546737705),(133,16782984223636575101623001793100513305),(135,1022565072027804383796517068825),(137,132502493790265),(138,1144052309028421790),(139,628950013739503318618193895550),(150,569517102354889336649631858837),(151,107598567373788947568500777),(153,130869688240410236721250326),(159,2292162376909115265666066590277702),(172,76472859967731654837379126),(173,1062181872851422762905601449992),(176,8744815140217403359386),(178,1947304459941199242945950717706246),(179,869290396399935622),(187,999917328065044630),(193,121781398673078973251014562713059936944224870258928045137655414790),(194,41874495410894314208025398498292072473),(195,139104395681965),(196,140204644991016),(197,124825206662251983023669283),(200,9408852905718818717848),(212,140203907670241),(216,10846928735012546469922),(217,9076761955202013356184),(218,102815948365981),(221,1040440377788924066),(222,1035923583082487970),(223,1035927981732987047),(224,123158188466294),(226,529870376669163829950157144080),(227,6957158679035360798901875314835497),(228,1080932637562380349),(233,9335083949319308976189),(234,869289847181066376),(235,124825944770738149598478374),(237,101166882300039),(244,812119194395164532798566768648),(249,8670816494189718904986),(251,17046683702),(252,1022574139561855404560821665865),(253,26296534919090384597655577),(256,9298005791045502312572),(261,117110941868189),(262,15033852000),(263,16980123832),(271,1144017120226426924),(276,77078356066290556685484057),(278,131403183644834),(284,12544240881519320178708),(285,77078356178957519290728476),(290,1384574),(292,1135033556780458049),(294,2271823009066154195719340926566406),(297,1085464828586475654),(298,869292046204256390),(299,107598235323386772274618404),(302,12617851043),(303,32644797613785568709779494),(306,1085498365838729361),(307,869299743725060230),(309,13208332683068834390054),(313,8855234388183685071007),(315,2072769),(321,5131667533468059660062517790744601),(339,37727754255741581461739473254897371331437110378569),(347,103366442328217),(348,2109625644049131916409294293352470),(350,97867676278827),(359,139100503253161),(360,1107986124788408470),(364,14497095863),(365,1139539363417989148),(366,968374537145335961),(381,855787295844155546),(384,999917878962077846),(386,2182505630330049904984992188186477500658173622750617403396),(404,126941380505638513257439277),(405,139104060137645),(406,123157919563830),(415,9335047891933377831061),(421,1139527265299963988),(422,1139541012483276900),(423,1384513),(425,64684468153917323529658520),(426,119686534117683002794442758),(432,869299743993495686),(433,138001259675772),(438,9408965512754818982063),(440,1843399),(441,11437553315291949621270),(443,76473302856242410617176160),(445,12544348967910376710169),(448,1144019871287689398),(449,1058443780578132131),(451,139104060408001),(454,77078097640791172657332390),(456,309516143387694676285791215654),(457,4868342870218044877900423125770265),(458,131956428742721),(460,11437553315291949621286),(463,14462598659850004201478),(466,2150185509078721673959301611405318),(468,76473302901284455144849452),(470,108312768168070),(471,13355991186),(472,116009349562502),(475,4381456082568430915963916080717860),(482,14228750533),(483,15302492357),(484,31133566520765790011596820),(487,179226167279687),(488,179227241021511),(489,1753287),(490,1884359),(491,1769671),(500,6936898556885961916388077344464918),(501,112710814679174),(504,93695551328666912121233430),(505,139100771778708),(506,120407396073606),(507,129203489095814),(509,128657491853447),(511,9335065914022361047101),(513,102762974708232082422341652),(515,8302007727800557240468),(516,139102248345788),(520,15369609357),(522,107598678076772488548032553),(524,89070643503128),(529,12953518138),(530,1004406082943287451),(531,1067479014090604588),(532,16576913521),(535,1139511870727127068),(537,272377941545113539477376524329),(539,255046176052557030302132092969),(540,2271867584580155762065474714730502),(542,2089320948503085798947426310479913),(544,123159329734800),(545,131955422757008),(550,166077403523370357879341187646794332782633),(554,9408965512754819293399),(556,1085497817693896828),(557,137455464046739),(558,981902380739747986),(560,8458014897930527936529354805551140),(563,12544200349672429617172),(566,103366736637260995613876249),(567,6937351636593147726148268479406105),(573,1876137),(590,16980074680),(591,1022571721747150195846537592854),(593,1144019321196298385),(609,777463219196379063835288641562),(612,135254225789081),(617,3467937399960193317124879320418807794152710164),(619,4807240597950899331063477678080020),(637,107901241636127014692552764),(646,108202661339699891323461673),(656,1135030266232471708),(660,103367511445551387431854150),(673,76166901892170512041582617),(674,1008928926708973726),(675,1144037465621479582),(676,1144037465621446814),(677,1144036915530088606),(701,15973802119),(704,13134568226422339960868),(705,3969690553638714926067063953873865666218475524),(706,128657491853384),(722,1148547113099509926),(737,255046177048825342514161827862),(745,12581165903661297737801),(746,255046176864330879080394727460),(751,15101239422),(758,2271899778577775274351287710793772),(759,107598235323386772274356229),(773,2743242137649885606854581325556615383649689620),(779,1135026411431264342),(782,12550774953),(787,13503584177088541573166),(793,74357571995958167096451285),(795,1148555359436677295),(796,631425893670513640128393232596),(797,1144046262788374702),(798,1144045712696983726),(800,279805582444985181619504750612),(801,2393604140324573219754021319417926),(810,12544339963460102823956),(814,13134617770966043172905),(815,59485062437015105915108400262820184068),(816,139104060186811),(822,129359564235807841105625138),(835,9335178520515183075512),(848,1080958477092528172),(859,250093812170447533423001124868),(872,16980123817),(879,16980049978),(887,140203706269886),(888,1148522920622030982),(889,1144046262251462854),(894,9335137995816192090310),(900,14499438098204019703812),(901,14647012050793696116740),(902,106180229023547274675281792488792834252806),(903,14610172612439680614406),(904,139101174309027),(905,15089787958356128956422),(906,139105066270805),(908,12953551026),(909,3514709),(910,386269332112014665571836854288),(911,3547417),(912,3318025),(913,16980418772),(914,126034132481866612198375459),(916,126035018231867610875183154),(917,7261870194180952373614738944606230),(918,127243944051482240049889330),(919,130568490055422470280331314),(922,693275741660924309344107044884),(924,3514649),(925,125908645748885),(929,3481929),(930,408364763334237644928849831261654726410261),(931,3481959),(932,3514697),(936,16845906108),(937,869292046472691846),(939,3547433),(940,103366442328211),(941,3416365),(943,3547437),(944,89767022219441209998868516),(945,2547993),(947,3449143),(950,3547447),(951,3383611),(952,3416379),(954,3547451),(959,123314344747336099095494722),(963,2292152473993411412333976445231129),(964,3514711),(965,14499618272979467206722),(967,10872832079),(969,10872832072),(972,9335137992516516143256),(975,3449173),(977,2089144),(979,3383639),(981,115759001083088888255889478),(983,94568872820780),(985,92369849565224),(987,139648849559678),(990,125355198398564),(992,139104999973021),(993,3449189),(994,12617973907),(997,3383655),(999,89070912028700),(1002,126454710026342),(1003,93695551328668561455898665),(1006,117658617004118),(1007,2474709017822220544144454808125460),(1008,105563989098560),(1009,100066430959670),(1010,89070643593240),(1011,138549337931900),(1012,2150158270771006118228631549427716),(1013,123156175143008),(1014,116559105376340),(1015,12617996332616766644249),(1016,3416445),(1017,31132238197548901095252000),(1019,93694961032856553415655449),(1020,9224218816401005355167),(1021,103366442238024),(1022,948293203511548103772258770982),(1027,1139548160450330797),(1033,990910679707459780),(1034,7261949420227588158694346490978342),(1038,77077913200375880677007494),(1042,1053962173263904832),(1044,1139548159779242141),(1065,8117526748223207784582),(1068,135255433986183),(1083,1053962173800874068),(1086,1053962173263609884),(1100,2576106206328656309979313431003161),(1103,1108008118578200754),(1115,1144017671794401406),(1117,123151275696153),(1126,1026915278745280556),(1129,64684615363012914997174297),(1132,1148520721666203798),(1143,59488125444868289422899942028556886086),(1144,1148555360108077215),(1146,76473782489603825892761810),(1148,732894659137843766874228465702),(1150,9372031486712725946576),(1156,9408708775686597656730),(1159,76473819441638766588133400),(1169,9408708775686597656746),(1172,1067470223769706644),(1174,1148520721598955670),(1176,77076917049169904617586839),(1178,125358553669749),(1182,102763306875729497698246724),(1184,415961757322706005379592093700),(1186,140203505017030),(1198,1139548708662771796),(1200,1135024766056366199),(1204,963875885588340800),(1206,1035933479626268736),(1210,17879270029863546260076370463505778473528311694397320049246212),(1212,1085473624947933318),(1241,16175161573),(1242,135254225985689),(1243,8264988122917767422048),(1244,1745049),(1245,1148524020670529670),(1246,837765198806908986),(1247,139105000063169),(1248,9335183030162460082276),(1250,864796144299327633),(1251,16980517093),(1252,2056376),(1253,3416405),(1254,1035929076210860118),(1255,3481957),(1257,183),(1258,1148522920890466438),(1259,3383607),(1260,215421214094099937019488895001),(1261,2089249140121793214143371439054880),(1262,2941285),(1263,287235338559208272290812108841),(1264,2015401),(1265,828759099802132625),(1266,139101174382740),(1267,869299194305052841),(1268,117110337847449),(1271,140202028236953),(1272,16175112365),(1273,2089113),(1274,2015425),(1275,102816283861140),(1276,117110606282909),(1277,124826092412252981700476978),(1278,2015385),(1279,2089129),(1282,886400735498763035597200613417),(1283,108203177889075699699343401),(1284,1126035161471426738),(1285,2535603290470436162648534027829268),(1286,100065961246871),(1287,12752183446),(1288,12617973943),(1289,14429913241),(1290,1139548159779446972),(1291,16980074649),(1292,117110606332051),(1293,8412683688642717597848),(1294,9076770979996407218326),(1295,16510525593),(1296,1892536),(1297,1139534415280119956),(1298,14295695507),(1299,140204713017532),(1301,20273079937896535517608669670483050521),(1302,1013428677710069917),(1303,77078097879507244225880257),(1305,125908645748947),(1306,1892568),(1307,2089176),(1308,139104396026043),(1309,609131183648982553635815882898),(1310,1499284),(1311,1507507),(1312,1384596),(1314,2150158270771006118235229424582662),(1315,16510328981),(1317,94905362591999278646140963),(1318,12617973923),(1319,14430150840),(1320,122606016749714),(1321,16783288479585856710620094892066676758),(1322,31133566489239492302782484),(1323,12617801876),(1326,8892199941622461628550),(1327,1769655),(1328,71335257415371104779002013),(1329,7969952807728494854280),(1330,8892199939422498898056),(1331,16845865144),(1332,1144046811940167885),(1333,89464679944441726964629529),(1334,954858789118541908),(1335,8707858611021116997805),(1336,139104396026044),(1337,797230050293841964),(1338,106115489800339),(1339,103366442295443),(1340,1139516820946305172),(1341,9408839395470833500310),(1342,1139539363417989216),(1344,1139548160852983981),(1346,3416421),(1347,139104999809212),(1348,1148524019462701190),(1349,2924885),(1350,1013416029299327112),(1352,69219046800125506727731340),(1353,16510279833),(1355,140204713017564),(1356,869295895367360566),(1357,1139536614504374429),(1359,883923342897642492283918254105),(1360,140204712886460),(1361,16980418733),(1363,1126035161202704531),(1364,1085473625417785480),(1365,1139541012483776675),(1366,1139548158973976733),(1367,108203546837467422882717769),(1368,5132061228926593601193156702519369),(1369,139104396026049),(1370,12618036868861838139465),(1372,139102986404024),(1373,465521978621104480033287168055),(1374,864791187838910489),(1375,1148555359034204350),(1376,9335119959969353203776),(1377,4990007617582793537179848369430674),(1380,1126004372998037658),(1382,1076461477756739720),(1383,94905362591999278646181930),(1384,103367511432038939215175702),(1385,12618144956902162473030),(1386,117659958960231),(1387,132506923606212),(1388,1139540461855711389),(1389,13208364209366676987945),(1390,1108018015256764614),(1391,1148557009375551696),(1394,139104999932097),(1395,140204713017537),(1396,1139531116543770772),(1397,1004400035360940166),(1398,12953542840),(1399,121506639339669),(1402,732891635790277066021579030536),(1403,732891636823294734149783724068),(1404,93695551328666912121307177),(1405,11437427216151650689062),(1408,589386175366227660190707159678207494660102),(1409,1582191373794627758048966672064521),(1411,8707786544080424902813),(1412,732891937394506636878170759173),(1413,16980418765),(1414,17946626676938204743888359281576321044),(1415,1582191373794443236556237485244420),(1418,102762421346446116274118676),(1419,846777896559329324),(1420,257522660409556646080314417160),(1421,5071142199596459437693659790934162),(1423,102762421346442267177754644),(1425,107598567396306945705582628),(1426,1139531664620732460),(1427,2924841),(1429,693275741587213894793495289881),(1431,102763306790157805840179220),(1433,1080963974113919079),(1434,255045572327589054522597621764),(1435,3449129),(1436,837764099160416317),(1437,3481897),(1438,8707786544080223551645),(1439,1004422576154566802),(1440,20771662155537440301522509057554415676),(1441,267426484283635823224025587732),(1442,106115221397652),(1443,100059920670745),(1444,14161510548),(1445,14497095849),(1446,1769665),(1448,12550774932),(1449,106115489931412),(1451,2941225),(1453,1062975420973621432),(1454,139652339515511),(1455,12617851028),(1456,139653413257335),(1457,1139548160853246157),(1458,96721112518173455911616544),(1459,72539681711468855488225305),(1460,140203907670214),(1461,693273020434127523765565939720),(1462,103368729025234195102449734),(1464,12617924665),(1465,139100570362019),(1466,140203907670182),(1467,1080989263283986477),(1468,103367511405016791560798230),(1469,1008923972261961824),(1470,9076793500193768792262),(1471,102762974726247580644352020),(1472,15839567941),(1477,2084403467049405538270549240874693975910806444111651045392),(1478,19608344260406572436250161416688418884),(1479,1148553159742546110),(1481,1080981566299963495),(1482,8671001142324062691491),(1483,732891939128536614101445804040),(1484,1008909681966686304),(1485,135255031455928),(1486,1139548160450666684),(1487,9408852908468806017184),(1489,13208440776058035019814),(1490,16845906089),(1491,1876180),(1493,756688304644497463),(1494,732891937394538162075562434568),(1495,131953811390528),(1496,93998336303003415255498774),(1497,102762089264516543759417349),(1498,2576083914944398493133443833167880),(1499,421969742677092898114105378711087295365124),(1500,106179065807071620372715647736749119029252),(1501,139102986444984),(1502,16980345025),(1504,9335043409776240599124),(1506,103367511432038939215175750),(1508,1139548708125474840),(1509,51510160895823749418672850371321397252),(1510,17282053186914574332031971726914273316),(1511,2056408),(1512,14499438109751106387972),(1513,137455463973027),(1514,1053962173263740972),(1515,138550478782588),(1516,1135010472539422748),(1517,107598567364772951415431204),(1519,12617973781),(1520,9335119974268373672000),(1521,9335043398780787884076),(1522,16845865108),(1523,139102919499964),(1524,102762974726248130400165907),(1526,9335119983066211024940),(1527,742796666782169733297973993489),(1528,732891937394475107832152924165),(1529,124825391170226766032961571),(1530,140202431144114),(1531,732894658104826098746225098777),(1534,1139543211641413805),(1535,1139531664956833877),(1536,1761464),(1537,7221379648655332684584615657373716),(1538,15101239479),(1539,959355791273533464),(1541,1080995317913796785),(1543,1540279),(1544,1499197),(1545,139105000104109),(1546,102762974748764479068282905),(1548,19607898005299889564447825843500253192),(1550,1053962173263822902),(1551,1008892082800304153),(1553,609131183648982553635815882901),(1554,1080995318115123374),(1555,573076383388147243197018627334410191708168),(1556,881448370804924729788666847273),(1558,250093207523047756379608817689),(1559,76776124683524217620529326),(1560,103065206235202130920636452),(1561,19275996696640531701773554442528407620),(1562,19275915559573569796012425065751937032),(1563,801736952550572195),(1564,1466426),(1565,1080992568060772464),(1566,15503990997),(1567,1080981019430133872),(1568,1013429226055581760),(1569,977386678698819648),(1570,1581239),(1571,106114415247404),(1572,94562295398444),(1573,139104999932061),(1574,1008898683896864808),(1575,1080969475564830879),(1576,1062975420973654229),(1577,16980123831),(1578,12281438231),(1579,107900466539568310081847304),(1580,126455112343653),(1582,1053962173263708200),(1584,98417566302248),(1585,115759001155155279460712518),(1586,12617678995),(1587,15101255864),(1588,1769687),(1589,15237560108917600051250),(1591,9224480020230516654214),(1592,1035945568885219353),(1594,106115154288788),(1595,139100905013276),(1596,89070979162136),(1597,1035945572509343772),(1598,139101174431927),(1599,1148555360442638431),(1600,118479416146543790589607942),(1601,864785694038827049),(1602,1148555360443678783),(1605,1139541012483776624),(1606,140202028310681),(1607,693273020434064475570141560849),(1609,9335119974268373172288),(1610,1139548708125802560),(1611,1139548160853319900),(1612,1135035763589218428),(1613,7859159753296157311004),(1615,9335183033460055146536),(1616,1761493),(1617,9335137989766461849640),(1618,564532698138107373520033136656),(1619,12544308438262711230531),(1620,9298118383236686299260),(1622,106115556016156),(1624,1032473428561955796012945842181),(1628,972895731307823254),(1630,19608019702233996458672799008914849812),(1631,1876037),(1632,841834289289466077568756686868),(1634,102764192319443386287931460),(1635,864791187838803993),(1636,12349530260),(1639,16510623897),(1640,2924887),(1643,1466422),(1644,19275591001400993670928665712114434056),(1645,1843415),(1646,869295895098925204),(1647,1080949680999505948),(1648,132504104575136),(1649,1008925627771191448),(1650,123159530897560),(1651,3457018417210073632517848702781493931560738841),(1654,3992255383046177083172629721919846757897150489),(1655,869298644414054428),(1656,77078097811945552831226054),(1657,287236245069096510587331256361),(1658,693273020434064477219677478917),(1659,9408852907919050186912),(1661,2941239),(1662,2231322579062277784232364159156265),(1664,16510550209),(1665,11474298200046774444057),(1666,232759024658453856363122933785),(1668,2190750330402161762012256058769428),(1669,102762421346442267177754649),(1671,9261319493223376789691),(1672,1139543212245614718),(1673,15503646889),(1674,19275996696640531701791573239889805380),(1675,11437553315291882373142),(1676,1876053),(1677,140204712804530),(1678,1499305),(1679,1126035161202991282),(1680,693272718829866426062650654728),(1681,13134568225872584286281),(1682,1108018015256764582),(1683,3800421132487614603289),(1685,132504104542374),(1686,9335178533708785746077),(1687,103366957998189880329822233),(1688,108505372369417618980487236),(1689,69521499733056581682929689),(1690,101166882299943),(1691,17114603673),(1692,17114144921),(1693,1148541614467629206),(1694,1008923425392205920),(1695,1013428677709766813),(1697,534970405564630251497344240197709959593990),(1698,19608222461947780761275046981909266440),(1699,15503769766),(1700,255046176679849920945535090713),(1702,1031443625975152818),(1703,1582191373794258791636246970105860),(1704,1008906380075917408),(1705,257522661221276436268543426585),(1707,17114529985),(1708,2089153),(1710,17114341545),(1711,14462814860124271362078),(1712,139103322153117),(1714,2231322579063310946032723608133657),(1715,120960709206164),(1716,16510361769),(1717,14429986969),(1718,1892521),(1719,139653413519479),(1720,693275741144415467583859531796),(1721,138554572021825),(1722,1144052859925168224),(1725,1769598),(1726,569517102317941753621516615705),(1727,693273020692386448246155976712),(1728,105565130080320),(1729,107598678076772488548261924),(1731,8117540287063797284998),(1734,123159530209376),(1739,1058469072567173276),(1740,5756068751471416713240),(1741,59489889687644719326815724927050891286),(1742,1144042962843959422),(1744,12886368320),(1745,1107986675685277831),(1746,15100879001),(1747,2089017),(1755,9335047913369357680668),(1756,2535603290470288584192343247396889),(1757,103669890568996971143118898),(1758,20273120547284909002700680861441212438),(1759,257522661737771761182796259363),(1761,1148553160883134647),(1762,628946386224120650994304753816),(1763,1085498367113822369),(1765,941353489002733713),(1766,17114816570),(1769,9408947485150357741623),(1772,1026939476592181401),(1773,76772988219047902739619865),(1774,14295720093),(1775,103366442377364),(1778,881482829618542760213879627849),(1779,8892199938323523223592),(1780,1085473625686220960),(1781,20771662145633012960815346511126167597),(1782,15101075609),(1784,132507124736176),(1785,8892339554859707916449),(1787,106115221397525),(1788,9335106465120168362038),(1790,140204712763580),(1791,14564253849),(1792,131956697014313),(1793,1139527816330846334),(1794,1108004270019068039),(1796,8855446054062535483441),(1798,1053968771273293926),(1799,1053968221517553861),(1800,139650862653553),(1803,1053962173935091798),(1804,39880734561710635661450597851076886668),(1805,76776124651994072762384510),(1806,1139548159376588957),(1807,128658230165717),(1808,1148555909394112725),(1811,4990007617582904271696285201252504),(1812,871539107576417617645687537693),(1814,1144031965982154816),(1815,1144031963297800216),(1818,628950013407461923093472321662),(1819,1144019870683160640),(1820,117661972045913),(1821,140195182403647),(1822,140203907670230),(1823,132507124990097),(1825,963870387090677800),(1826,76473302856242410617045036),(1828,963870386016935960),(1829,1053962173263577112),(1830,14429790361),(1834,1144052856032034935),(1835,869290396399902854),(1837,140204578537635),(1838,76473192162267170082062360),(1839,75566940483363176556175494),(1841,1144046255203950657),(1842,1139548160853319892),(1846,1507454),(1848,732891938021731965830582026265),(1849,1144052852273717313),(1851,103367511405016790553763859),(1854,7969822186296669536391),(1856,12483289211),(1861,76473782309431246514880540),(1865,14832795845),(1866,8412580035474154364992),(1867,1135012667737251904),(1868,116561118265408),(1870,93696436957031684236566569),(1871,16510550169),(1873,12617719956),(1877,12550643860),(1878,8855504637150434468012),(1879,954866486438207572),(1880,1253502),(1881,12349284499),(1882,1008907482473635936),(1883,117110606332057),(1884,1139543207413219352),(1886,2941209),(1887,9335106465118758871104),(1890,12617965716),(1893,1080947479962722328),(1896,732891031327407791653662302216),(1898,564555667839405557962009550873),(1904,8892362084402716844189),(1911,19275915564526235909612857694374699049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478501 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133c6938a351351 0x2fc4c880c712ae 0x266c25b88ad08be 0x9c44540bf91ce) (w 0x32405f80b10616 0x23405789ff115a 0x9e0578c110182 0x2222046c707118d)) (q (w 0x1c0c0e440bf8e0e 0x2fc44140c1815e 0x30601380c0817f 0x336c4c889e10309) (w 0x405280af060e 0x1c1c4cd40c9850e 0x3264d680c90223 0x44208fc2e717b1))) (q (q (w 0x35a088c9ad19b6 0x1ce44ab80330306 0x1fdc3b4876b1676 0x26444b084ad016e) (w 0x9ec08f88ad0222 0x239c06480b10616 0x25cc0578307002e 0x9c4d6883d127e)) (q (w 0x2bc1838c0f0182 0x9e67d8ada802f 0x582060cbf50a3d 0x294143804900d2) (w 0x1b5c28586d51bfa 0x438a80af060e 0x17cc4634069802e 0x1c1c064cc8b17da)))) (q (q (q (w 0x1a405883091c8a 0x142c41486d51bfa 0x1c5405783070dae 0x302034c0170002) (w 0xa1c36b8dfd19b6 0x12e414183928183 0xffc114879902b2 0x1f4060837503a6)) (q (w 0xd3c0528069050e 0xc1c00b80010e2a 0x446063845f015e 0x30408884cf146d) (w 0x1c54034845f018e 0x2bc1838001002e 0x2a0411d80be8183 0x2c459c83090616))) (q (q (w 0x5c38a80af060e 0x5e06080690002 0x1a600e802103b1 0x13d427784630b05) (w 0x3062a080f6817f 0x3de10c804500c9 0x5c1618a11168d 0x87a00bc0af060e)) (q (w 0x405789b1062a 0x38d436a4111802e 0x26747318d2d1896 0xc1c08887150f82) (w 0x4460008017015e 0xd8c18381170655 0xc5c4d883131196 0x5c0578111111a))))) (q (q (q (q (w 0x304c73141178002 0x232c18b83631362 0x45c4ce80af0626 0x5c0008111111a) (w 0x26c438a80408223 0x40888905061a 0x359200bc017015e 0x374c37585270c32)) (q (w 0x2945cd40418686 0x177c45240af8dba 0x33c2088c9ff1142 0x7941d24117897a) (w 0x1b3404084d503ce 0x1ca417a82f70afa 0x1d943b88a850fe2 0x1a342d4856d0566))) (q (q (w 0x19f42f386b304f6 0x1b7400b81108103 0x44438281888223 0x47e35c8c968223) (w 0x312c28d834b1141 0x44600b81110d72 0x1d1c15a86690b35 0x1a343d887ad0eda)) (q (w 0x25f425f89888247 0x1b14143867a827b 0x53e25f8a36829b 0x47e2fe8c51023d) (w 0x5660588b3913b1 0x374a0b0c4bf1af5 0x1e9c087848f0a4e 0x131c6264183816e)))) (q (q (q (w 0x1b7400b88a11af6 0x53c450418593fe 0x4242a94189802e 0x1ec432781330856) (w 0x14b46b2848f0c32 0x6b41cb8941046a 0x15b46a98041035e 0x229408f88a718b2)) (q (w 0x2440178a37098e 0x1ee406980d7012a 0xf340c187310eee 0xf4c2598b691152) (w 0x5c45088ab1136 0x1ae40aa86dd014a 0x224445180b71c86 0x151402886e88083))) (q (q (w 0x1b5c03e850906f2 0x2941938287142a 0x564028c6b90dba 0x6244518041048e) (w 0x5541898185115a 0x2284448886b111e 0x106088801713fe 0x10203ec07902f5)) (q (w 0x11cc68d404193a6 0x2e7a048c285147a 0x1c0c4c14095897a 0x5c4ff88a081a7) (w 0x4460eb87828213 0x28472f8a091635 0xa1c1918b511bba 0x42436e80a50082)))))) (q (q (q (q (q (w 0x4ce4ff86c51016 0x34fa0acc14f0211 0x348444d4183898e 0x86c381824d00d6) (w 0x7fc0aa81fb01de 0x2dc404889d0082 0xbdc17a876b0e72 0x1fdc35987650ee2)) (q (w 0xd140ac88a304f6 0x4cc058830d1122 0x21aa035c9ff115a 0x1c14452806b0306) (w 0x27fc45681090082 0xb4c0578c4c80d7 0x1ac4ff88ad0212 0x2be2848c5c80d7))) (q (q (w 0x37f436a86d70bf6 0x27fc450833b0d72 0x10600b804100d6 0x1f2084c69b0299) (w 0x29ec04a8561026e 0x1f625e853908a2 0x27140a1823300c9 0x18cc3608abf0dd2)) (q (w 0x3814516810900fa 0x14e42288a7b0d36 0x4a46bf407d897a 0x42636184ea812b) (w 0xa1463782d31b45 0x4ce0548a3c8253 0x225209bc3450fad 0x53648b88b5033a)))) (q (q (q (w 0x39a0acc01f1cf9 0x6ac39540c5818a 0x1f2c4eb861f0b5e 0x60e12188f881cf) (w 0x324a0c2ca8b0471 0x62636d86d70d7a 0x184a0d6c4bf1025 0x39a0d7c3ed07f2)) (q (w 0x24644678913016e 0x29434986970d2a 0x74e25f83d28393 0x75e50a84c7179d) (w 0x1b6c36b86bd1555 0x213c693891283b3 0x21a2101c4cb097e 0x86e0008987002e))) (q (q (w 0x308a10fc0970e69 0xb4c1428697025a 0x8a62848e5c825b 0x25ea117c69d0719) (w 0xba44f4423b9a4e 0x242c0d58a54849b 0x1a4c48c8da5112a 0x1a5c46786951226)) (q (w 0xba448b829f011e 0xba426686ab0ce6 0x9be3d1891e849f 0x38dc48c81b905b9) (w 0x1b740e086851c5a 0x1f84144824f04de 0x1ca04ec2e9013a 0x38b471b84c5050a))))) (q (q (q (q (w 0x93c4f982e90382 0x2442039cd19013a 0x532039c0731372 0x6e6475809d96a2) (w 0x28d44858d271231 0x21ca127c895109e 0x1b1c687426f9bba 0x9fe192887284e3)) (q (w 0x3360668cc71129 0x27fc44a8c2d1215 0x213c06686f7123e 0x2b042c5428380e6) (w 0x35b448c42ad922e 0xcc3d388951a5e 0x2dc11c8cd90f36 0x12e41dc8681088e))) (q (q (w 0x1cc42780cd119e 0x1cc23d824e855f 0x131c3528697119e 0x336c4898d191222) (w 0x244c173824e8567 0x1ab41b888cf1436 0x1ab416982b3098e 0x303c157424f898e)) (q (w 0x24441598917011e 0x336c48942dd849e 0x274c15742dd85ba 0xb7414c8c671226) (w 0x24441598917011e 0x123a127c073049e 0x1e9c087849f1c76 0x15441ef410f816e)))) (q (q (q (w 0x1e8438f87431ae2 0xcc2db84bb0f4a 0x62448e42b38772 0xacc58a84ed09ee) (w 0x213c1278915011e 0x1a544f0889500e6 0x286c25f83d68567 0x244452382b285bb)) (q (w 0x1cc2bb869505ba 0xa640c48e968567 0x2da43538479123e 0x349c48c8693146a) (w 0x233c12789151236 0x2462181c073109e 0x27846b680a507d2 0x1cc43d38303112a))) (q (q (w 0x244405488730e6a 0xf4c4b482af016e 0x213c25d82b31226 0x245404788cf00e6) (w 0x3af4135424f849e 0x93e4e9824e8567 0xb9c44a43039d32 0xc5e39d89168617)) (q (w 0x244c4678d270615 0x1a9448c86950d2e 0xc5c51a86ad0617 0x93c1818073109e) (w 0x1cc066884e849f 0x8e218bc6970607 0xc5c353432b9862 0x2462127c24f0586))))))) (q (q (q (q (q (q (w 0x93c485431796d2 0x242c51a830a849f 0xc2e03986ad109e 0xd26183824f17c9) (w 0xd2e14e86a30cf5 0xd46397876d0569 0xc2c5a48d810695 0xd24183824f14ae)) (q (w 0xd2e52b8d808693 0x37aa1b1c24f0541 0xc9445a88eb0d66 0x245c14188730672) (w 0x244427b85b11366 0x130425f89151216 0x274c18584a71236 0x24746d0836311a6))) (q (q (w 0x274c4678073109e 0x31046cb42838692 0xcf448582031a4e 0xa0c2f986d50da6) (w 0x1cc427830b1236 0x39c2141c9d3119e 0x2cec48583258b62 0x192c1cc82350ed2)) (q (w 0x171c2e5891f11d6 0x246c14186c10d8e 0x233c0d58073109e 0x196c60a428393a6) (w 0x1ccc4eb89cb056a 0x111c05b821f0e62 0x23ac7558872843f 0xd8e33186b3182a)))) (q (q (q (w 0x1f2c0f086270b29 0x2eb40ca874d0e4a 0x1e2c59a87e90fb2 0x2e0449e41958356) (w 0x2645d941e19396 0x17b40cb846086f3 0x6562d881950fd2 0x65e48b89f11169)) (q (w 0x241c0ca85d70bb6 0xcc48d8817121a 0x6564e584f706f2 0x24742f585e5032d) (w 0x24f40f08e94832f 0x1bdc2e88197032a 0x13dc5f483630d9a 0x16444b6891b123a))) (q (q (w 0x2454467884f1222 0x6220cac7f11396 0x6264398c771d7e 0x65e23383b30559) (w 0x62427c8097185a 0x129c12789cb032a 0x80c48882830692 0x349c48984c1122a)) (q (w 0x233c039884f1216 0x247a0cac30b13a6 0x15b41ab81e199da 0xa8448b88eb0cee) (w 0x22d419c8ee116a2 0x874439823519ce 0x1d3c57c8b2b064a 0x241c3b287cd0e66))))) (q (q (q (q (w 0x6ac127891b121a 0x244c34a89110b62 0x1cc427890b1a4e 0x25c0cb421d919e) (w 0x19fc48e818909f2 0x8744e581950d02 0x80c4888283094e 0x349c48984c1122a)) (q (w 0x233c039884f1216 0x21ca0cac30b13a6 0x272c60a819793ee 0x1ccc5958196843b) (w 0x19ac13d88eb043a 0x24540ca865b04f2 0x349c48889130982 0x213c467890b0406))) (q (q (w 0xc2c127807313a6 0x14ac5b4891e832b 0x2dc5bc87ef0796 0x16dc0e84197919e) (w 0x37c411a8ba7122e 0x1b0c5ba88250346 0x246448d862d0d82 0x1ba4101c90b032a)) (q (w 0x244c24b890b0066 0x18b45b483cb08da 0x117c349830b1236 0x1ea44e988cf0e9e) (w 0x23aa10ec1951232 0x167c14381a30732 0x73a141c4950cf6 0x68c2db83990372)))) (q (q (q (w 0xa0c5d385a1122e 0x233c22f86930386 0x3aac47541b99216 0xab60c48e968507) (w 0x93c48d81b90c52 0x6e60ca89190616 0xe640d18d250559 0x6e433b89f711d6)) (q (w 0x242c0198b2b10e6 0x247c71b81971226 0x1d3c4e988cf043a 0x246c3b287a90e66) (w 0x1a4c18584a7049e 0x247a0cbc1951232 0x171c03d41b9855a 0x3a6203dc3ef0c52))) (q (q (w 0x246c5b483cb03d2 0x87622f830b094e 0x22d4120803d00dd 0x245c4eb89f11796) (w 0x30b41bc87310e6e 0x6e427c8b2b02ae 0x246c486890711d6 0x3a5a037c91f0066)) (q (w 0x87448f806f0d7e 0x2464253891b00f6 0xcc0cb89cb032a 0x1be467854d0616) (w 0x11846018093017d 0x87674b891e817f 0x133c34984551cca 0x246c22f854d00e6)))))) (q (q (q (q (q (w 0x2cac10181b8855b 0x1bc3c6871f0eae 0x246448d82ad00f6 0xcc4e980cd032a) (w 0x15341858073109e 0x272c05f406f88be 0x16dc6588681150a 0x1154609821c80f7)) (q (w 0x53419c82a10cee 0x245c616887300f6 0x205c48684cf00de 0xc2c253824f1236) (w 0x2464349845f0386 0x3340cb854d032a 0x1be039884f13a6 0x12dc57a807b0e9d))) (q (q (w 0x11c433d407b8066 0x47c6bd40bf946a 0x349c18b411f8dba 0x233c44a891307a6) (w 0x331c42741979216 0x22540ca807313a6 0x29020dcca211232 0x6e60dc8203849e)) (q (w 0x27ea156c62d1b85 0x1bf410e43178d66 0x12fc48a83d3032e 0x876039884f098e) (w 0x2e9a037c06f1229 0xc2c0ca8919043a 0x80c44a82c31236 0x119210ec1b905a6)))) (q (q (q (w 0x14bc4e587e909fa 0x34143b2856f0ae2 0x9ec1ab83731456 0x1ac405b84470d02) (w 0x21cc0c4891d0506 0xabc04b80990126 0x2b7466d891f1226 0x243448386930352)) (q (w 0x233c161824f102e 0x87448b83b90972 0xb4c039884f1216 0x6a648d83710372) (w 0x1a042db876115e9 0x2462141c56d0772 0x225416181a9032a 0x242c03781b90406))) (q (q (w 0x35a037c203112a 0x247439c818902ae 0x2dc1b986f70ed6 0x113c0148d4e8313) (w 0x73c1ae86590cce 0x1e9c59d846f0916 0x904398873713ae 0xcc0ab8a5301ae)) (q (w 0x14ac05b84b30b6e 0x243448388b504de 0x2b740c488eb122e 0x12cc48d8d271232) (w 0x27444a88cf0066 0x24540c488eb16a2 0x24643498add187a 0x65c2598d27123e))))) (q (q (q (q (w 0xb74489896907a6 0xcc10e806f1222 0xb4c42788cf1216 0xb0c101889500e6) (w 0x1be48d824f0372 0x2762b681ab06a1 0x62630685f91049 0x245448f86fb00dd)) (q (w 0x1ab414c81d6832b 0x65651b81951446 0x19e42228b6d057d 0x120c49483c6832f) (w 0x10142c041a98cea 0x22d20dcc5e9040e 0x132c5a541cf97c2 0xe8c6f98e5683af))) (q (q (w 0x318c37142038736 0xe842518440843b 0x93e6f88dc70c9e 0x36940ed83330405) (w 0xbbc0eb898304d2 0x261437b898683af 0x395c40e83a08407 0x76c5d2869106da)) (q (w 0x25f410182ef04d2 0x27746c141db9b4a 0x76c4c1420384d6 0x9be17786ac83b7) (w 0x75c0ed82af8996 0x1d1c3c4881483af 0x76e29587690ed6 0x13ea15fc2af1305)))) (q (q (q (w 0xf3421b43498bce 0x22f405e898486a3 0xd8e1d18ce10666 0x1c321b6c2ef0f45) (w 0x1d5c3a481cd0062 0x1f4c3e880b90c4a 0x143468b821d1b7e 0x25ec0ed852b079a)) (q (w 0x129c26684c512fa 0x16dc413892712b6 0x6ac2b68685033a 0x50c47b803b0d6a) (w 0x29741ce88db06c2 0xdb44c382ef1296 0x98c45e82351142 0x29b40b5812700b6))) (q (q (w 0x25f201dc26d04b2 0xccc4c286f71bda 0xee1b689870076 0xd8c4c280dd13c9) (w 0x14343e68a850dee 0x131446d867312f6 0x1ab462286a712fa 0xdb44c3894b1bda)) (q (w 0x3761778a211302 0x3720a1c5d10829 0x228451089810076 0x1bdc4c2403b85de) (w 0x25f42c485fd01bb 0x25fc3538ded014a 0x75c15f82af0076 0x3c45dc403b85de)))))))) (q (q (q (q (q (q (q (w 0x1ad417b8acf01de 0x1b8c33387aa81df 0x5d41b041d7843a 0x2f210ec3a30736) (w 0x2cfa15fc67d0692 0xa244fc434989ca 0x17742d9857c86c7 0x37b46e243718cfa)) (q (w 0x1bdc61789a886f3 0x9a401c805700ea 0xe631f800100de 0x30bc31e83ef0881) (w 0x1bdc12789a90466 0xdc07183a106c2 0xde44cb8aa90072 0x1a5c000806f04d2))) (q (q (w 0x18fc41b80a50d22 0x1d66d380408073 0x4052437990c6 0x28c1708cdc86fb) (w 0x1b04706438d8cee 0xa2c3ea438f8d86 0xeae3d189aa8727 0x311448c82d30002)) (q (w 0xf2e1668cc8878f 0xe8c1ce836904a9 0x6940f2818a86d3 0x9641cd418b8ae2) (w 0x9662fd8e0c834b 0xb241218b090609 0xf5e51f8718860b 0xa6a0c2c18517b5)))) (q (q (q (w 0x22a21c9ca4d0726 0xf9e06382c90226 0xe635380390d59 0x1a9c1f4c6f70149) (w 0x2ed404b898087ff 0x1a9c35680a5098e 0x254c638803307ce 0x265c4e68c67016e)) (q (w 0x238c01c88a907fe 0x26a41988887078e 0xe4c18d88ff0666 0x26a437b83aa8073) (w 0x218a1d5c3930666 0xeac4cb80391bda 0x26a438089cc8073 0xe44d383930666))) (q (q (w 0x129c6dc898087cf 0x265c0528d571736 0xcc444386dd0756 0xcbc46285e307ce) (w 0x23fc3598039134e 0xc1c19989a90636 0x1bd44d543ab8726 0xccc4d488630756)) (q (w 0x37b401c89a70726 0xeac38089968757 0x269c1c983331352 0x8f40e840398072) (w 0x8f61318b0683a3 0x218a01cc2e30071 0x44d5801713e6 0xe4e4c080391232))))) (q (q (q (q (w 0x1b546fe850904b1 0x1ae41c9833b0dae 0xe448c80011356 0x27640a7898c84b3) (w 0xf1c47183ab82c6 0x8fc43188ff0612 0xdf41c98a1f06f2 0xe448c80011356)) (q (w 0x26321f3c259118a 0x3584068888703f6 0x8fc1f389970a1e 0x231450f886306f2) (w 0xf1c47186b904b2 0x44d5837d11fe 0x3461c980391232 0x246400085df0725))) (q (q (w 0xeac4cb42598072 0xc341c9823f04b2 0xde447f80d11352 0x246443180011356) (w 0x9661e388e30072 0xe448c80d10491 0x18ac2fa85ce8757 0x33dc2038e0d071e)) (q (w 0x35c06a814b011e 0x269c4a98c710066 0x1ce417a870303be 0x2dc3b2876b0ee2) (w 0x131c03e898d0fee 0x96446283ab132e 0x9ec4318379058e 0x26ac1e388e3068a)))) (q (q (q (w 0x246418683930002 0x3444d486b30072 0xdf41c98a1f11fe 0x347a03ec0391232) (w 0x26ac362837d050e 0x1f401c89190002 0x1c142ef899681a3 0xe448c89a90002)) (q (w 0x26ac03e80d100a2 0x34601c89190002 0x34dc4cb8a170491 0x3444c0801710c6) (w 0xe448c80011356 0x8cc127403980fa 0x4e44dd836100ca 0xbb46f4839b13c6))) (q (q (w 0xbac10e407d84d2 0x926136836081a3 0xe8a127c60315b1 0x692124c39d0492) (w 0x9240b7816706c2 0xc8436b4167863e 0x9841b0416f8d7e 0x201a0d2c3a3073a)) (q (w 0x8cc31e4259866a 0xa3c52882fe84c3 0xa44528428f800e 0xa3c11682fd05f6) (w 0x8b636286eb0dda 0x22ac4c78b6711c9 0x2c0fe428f90ca 0xa4634b881083fb)))))) (q (q (q (q (q (w 0xbae00f802105a1 0xb041af80010fc1 0xa3449688430522 0x1400f8003137a) (w 0x17402d80530042 0x1c143f542919022 0xe1400b8a6d022e 0x368c20c82cd0fc2)) (q (w 0xc66b82d10582 0x8c0108005003e 0x204402e805b00a6 0x45e41f829105e6) (w 0x28ea148c2eb1021 0x45c4088021050a 0x204416980030522 0x335c1668da2822f))) (q (q (w 0x38409442919022 0xc14887e10dfe 0x45e0028811022e 0x204408b8c051061) (w 0x5c1688802822f 0x45c3f682910fc2 0x84002801f0006 0x14641fd41179022)) (q (w 0xb063378a808523 0x45e4088697022d 0x380a166c033172d 0x18b42bd42d1867a) (w 0xa46284829085d7 0xbf6282851307f5 0x34aa18fc5f3137d 0xc6c484435f8042)))) (q (q (q (w 0x7c69d4379850e 0xbb4532437d8046 0xbac01c8d271016 0x106441080171032) (w 0xc26384cd0fda 0x45c010801d000a 0x202a175c37d105a 0x10644108d271696)) (q (w 0x74002801f151a 0xbac3564385822e 0x349c6678802871f 0xbc44014393822e) (w 0xc3f0838f0082 0x20841c9880b000a 0x8c5b48039070a 0x1a441be882d05d6))) (q (q (w 0x58453642eb9b4e 0x10646938017105a 0x286c693882c870b 0xa9401180050832) (w 0xba41c2438f822e 0x1b7402e805b00a6 0x27fc5b480391016 0xc3f08023022e)) (q (w 0xe1641087a3000a 0x674198823d0f5d 0xc616807b0f9e 0xb244118013000a) (w 0x35641c2407b822e 0xeae5348834847b 0x20b41e68ad3038e 0x5643f584a7098a))))) (q (q (q (q (w 0x1a2400e801f151a 0x45c2c88003000a 0x440c835f1016 0x2d143e743c79086) (w 0xf1c20c83e7812e 0x20641718003000a 0xf1e04788430002 0x8f42c883ef11f9)) (q (w 0x20b40bb88028803 0x8c00f8a5500f6 0xd7c40581170356 0x10ec3f585470756) (w 0xfb402d83c70802 0x42c888211032 0x8f400180051086 0x5de6a3883680f7))) (q (q (w 0x1ee011802100f6 0xeae01180211a8d 0x200c26580a70189 0xb8c527882d1a4e) (w 0x29b41d580391042 0x20641af880b00f6 0xc11e88430002 0x17402d8053003a)) (q (w 0x5da03dc117054a 0x31601180210b62 0x8f63f080011085 0x14001835f13fe) (w 0xc7461c871886bf 0x60c1cc87af137a 0x16c02980050006 0x1f4c3ab876d00ba)))) (q (q (q (w 0x60e08b81ab1746 0xc54686fb0fd5 0x210c00e8005003e 0x60c2c488348733) (w 0xe41cc84190592 0x8c01080050b42 0xfbc31d8843022e 0x60e03d883b00ba)) (q (w 0x1a441e3c02310b1 0x45c69388370306 0x2b9c41f4401905a 0x6443f584058e02) (w 0x8c00280030802 0x1ec41d8117054a 0x64641080c70306 0x100638a8701107d))) (q (q (w 0x1fac03d84051075 0x7454680050006 0x60c0c88803003e 0x405283c68307) (w 0x64600280030fc2 0x30e401c834506a1 0x100433d819104f2 0x40528117058a)) (q (w 0x132c22e882d0fda 0x13343f583ed098a 0x64600280030fc2 0x132c0c88ba71069) (w 0x5fa0c8c83b1042 0xba4074815918f2 0x7c40181911a6e 0x1ec02d8053003a))))))) (q (q (q (q (q (q (w 0x60c3f080010f6e 0x20c2074c0050006 0x20ec00087070bbe 0x3a400b8a6d00f6) (w 0x1400181830fc2 0x1ee029805d00b6 0x200a074c7070fd5 0x400b87b71a6e)) (q (w 0x1400187ed02b3 0x6640758d2282ff 0x35241dc85e10342 0x75401c8835101a) (w 0x208c0098d6d08f6 0x2084010801d1036 0x5c40c8117016e 0x3ae17680688027))) (q (q (w 0x64603d81839016 0x45c1528b470081 0x1400180010f6e 0x1a617880688343) (w 0x7563f081a11006 0xc03d880b0322 0x29c242407b800a 0x1ec20784130996)) (q (w 0xe14383883a8323 0xc3f080010f6e 0x355c1cc4351800a 0x180c37b883e870b) (w 0x355c42183851076 0xc3f5835100f6 0x16021c2c803000a 0xee40ce84651516)))) (q (q (q (w 0x20d4406867d09ee 0x180c2ff8607107e 0x12d4062807b0ba2 0x20fc37d8bfe818b) (w 0xe6603d84130e02 0x208422380c51076 0xd441c284c5105a 0x1a440581910fda)) (q (w 0x1400187eb1006 0xc1cc87ea80d3 0x1a400b8819000a 0x1f3c1718df6818b) (w 0x67427b8c2d1a12 0x20fc41a880d0592 0x180c2ff86071016 0x2064062883b06be))) (q (q (w 0x1ec2e88117002e 0x1a400280030fd6 0x202c1c78176818b 0x8c010835f0bfe) (w 0x29b403d8069018e 0x14c02e805b018a 0xe4693818282ef 0x6b441681170756)) (q (w 0x29b403d8413081e 0x14c02e805b018a 0x1c1c3f0406980d2 0x20ec03480050006) (w 0x1400187eb02ee 0x1a5468040699042 0x104c2b08d570a96 0xfb4034807b0816))))) (q (q (q (q (w 0xc0ac40c580b6 0x32f20acc069000a 0x111420c80b70966 0x121423e808f01b6) (w 0x1ec2078413000a 0x45c347814b1042 0x5643f640db8586 0x20b429386ad01b6)) (q (w 0x1edc1be856b0ac2 0xc06287e10002 0x1ec2058413000a 0xb8c40c40db80d2) (w 0x1400187ed002e 0x5cc198812482b3 0x336404780970f9e 0x2e9c41a83b90d02))) (q (q (w 0x105c20982c90066 0x2dc253882100f6 0x13044168447022e 0x131c3f680171032) (w 0x1a426684190006 0x4c405407b800a 0x10643f6882d00f6 0x129c26684c70982)) (q (w 0x14001883b01b6 0x31411e40db80d2 0xd7c405807b05d6 0x14001806901b6) (w 0x1ee510803880d3 0xe2062c59107a9 0x167401c40db8c5a 0x60e2d1803882ef)))) (q (q (q (w 0xe20c8c5910379 0x1a7c01c41ad8d26 0x8f634c8038837b 0xe20dbc1b70071) (w 0x2da401c42eb946a 0xe164a2803886a3 0x29a20ddc1bb0071 0x23c401c438f8b22)) (q (w 0xeae68980388733 0x18e21e3c591145d 0x18dc01c43d58b22 0x10166b680388803) (w 0x25b20dfc591037d 0x38f401c44078b22 0x10ee2d280388833 0x2d8222ec5911add))) (q (q (w 0x164463d44618b22 0x11ae2c88c5888c7 0xe2236c5911bc9 0x1644617446f8de6) (w 0x124e2c88d7c88e3 0xe224ac5911a65 0x1644072445588aa 0x125e2c88c2481cb)) (q (w 0x4b224ccb750071 0x2fc01c412d8b22 0xe61568038817f 0x982156c5911815) (w 0xd7c41d42618b22 0x8c1c9835086bf 0x1edc1be87dd014a 0x1400187e10002)))))) (q (q (q (q (q (w 0xbf438187e6893f 0x10ec1fd85370ac2 0x29401180210726 0x43db837d0fba) (w 0x3403480530886 0x1400187e1093e 0x1400187b30f26 0x349c3ee4069969a)) (q (w 0xdf65a5806885fb 0x5fc3f280a50991 0xdf43f081a10002 0x1400180690386) (w 0x129c009835e80d3 0x131c53684c10fba 0x1f94029805d00b6 0x140018069099a))) (q (q (w 0x336404783e68027 0xb243de83b90d02 0x4c3d98ba70066 0x5c22381590fc2) (w 0x29b43c987e5016e 0x130426384cd0fba 0x140018069094e 0x45c02e805b00a6)) (q (w 0x5640638ce50027 0xccc1ff87e680a7 0x1400180130fd6 0x176380800c80b7) (w 0x39b202dc05b07ad 0xc3f080698002 0x1f94174805b000a 0x14e001800500a6)))) (q (q (q (w 0x8c00f84bf1971 0xc00980e880b7 0xa4457240e9800a 0x32343f28d270876) (w 0x8c01087b701c2 0x16c3ee87b3022e 0xc07487e100a6 0x4c3f586fb000a)) (q (w 0x1f9a010c0050006 0x4c3f580210e02 0x1f92009c0050006 0x2941a88d27143e) (w 0x1ecc08b80230f6e 0x34029805b0fba 0x4e00180050026 0x7c26582ef14c5))) (q (q (w 0xc00087e1003a 0xb8c03d401d800a 0x1f94010cd27003f 0x4c00087e1003a) (w 0x16c3ee87b3022e 0x1e4c001800500a6 0x752009c0050006 0x4c0e180050006)) (q (w 0x282a001c01301d6 0x1b32002c6650cd6 0xb7c1d140138caa 0x2b0c250401d8666) (w 0x346c14b8aa08047 0x1f8400b87ed10a6 0xc35c83b115ca 0x53c17e835080a7))))) (q (q (q (q (w 0x8a02dc7e3075e 0x16c3c940e9897e 0x1fac00684c714be 0x5c3f687050e06) (w 0x1b2c03580010f6e 0x1edc6d380010f6e 0x346c3db405b8002 0xec41638cd70002)) (q (w 0x1ae001805b0fce 0x92c3d78c130019 0xb6c3ee81fb047e 0x30e466b805301d2) (w 0x31c1fb83af0252 0x1ae405280170fda 0xec402d87e71a36 0x1ac00087b70082))) (q (q (w 0xc3c07740538006 0x1ae143871880b7 0xc03240e99236 0x3ae001836080cb) (w 0x25e2077c00315d5 0xc12941178006 0x56600189ba8253 0x1bc20bfc00313a9)) (q (w 0xc13341a18006 0x7ee00183ea83ab 0xfd2125c00307ed 0xc1d642538006) (w 0xa46001875284cf 0x2a2214bc00314b9 0xc6c342c78006 0x956001825485b7)))) (q (q (q (w 0x214a16fc0031cad 0xc07b42fd8006 0x876001821c81ef 0x34203ec00300f9) (w 0xc12440d18006 0x59e00181668493 0xda20d2c0030349 0x142461d40038006)) (q (w 0x6f433d435f8a32 0x6d408041bd88a2 0x2402080c00703de 0x29d400640e981d2) (w 0x1e9c3e58d9a83df 0x68c06b873106c3 0x1a5c50782bb015a 0x75a15dc2d3050a))) (q (q (w 0x75e35a83590c4a 0x1a2c5bc8cd11a45 0x1044d74359879a 0xbc448d88650002) (w 0xda60e182c305da 0x7521bec2ed00f5 0xb5c1ce83a304da 0xe6c1b382de8727)) (q (w 0x6841bf43678726 0x38fc0a3817f044a 0x68637586e90c96 0xdda112ca190fd5) (w 0x2a8436a8a870a12 0x253a1bbc99b133a 0x36c374437f8216 0xebe35e8ae4875b))))))))) (q (q (q (q (q (q (q (q (w 0xb8453a8a4d0fd5 0x26da1d8c99b0666 0x5ac08b43d796e6 0x2c8a1b3c36702d7) (w 0x2eec4cd43e7953e 0x11e415143eb85c6 0xfac171899b0666 0xfd60a3839c87d7)) (q (w 0x1ab41f582e319c5 0x2f6a1d8c3b105c6 0xba41eb43eb833a 0x14244be801710be) (w 0x2a846fe86d51c8a 0x3844ce81ff0676 0xec448a80011336 0x81c086888287af))) (q (q (w 0x2c427683091896 0x1d7c38d83f308ca 0x6143e487c7011e 0x1784070819d07d6) (w 0x26641eb88c1048e 0x262422384a70d02 0xee44cd82e91426 0x40528e9f129e)) (q (w 0xec448a801710be 0x149c0fc87be821b 0x10145bd83d508da 0x111c4a7810d114a) (w 0x284c74f8989094e 0x25f400b885f05d2 0x4052899d1336 0x23042f083b1122a)))) (q (q (q (w 0x4364ca899907ae 0xdfa03ac1c300e9 0x21437580b10686 0x1b5453e85090b8a) (w 0x26540708aa11bfa 0x229416583d71182 0xb4460f899d00ea 0x43450f885f1336)) (q (w 0xec448a8001014a 0xb2c02c837e810b 0x307c4ce8075114a 0x287c42f899b05a2) (w 0xec448a8001014a 0x315452940598162 0x297c253894f0216 0x21419380b100b2))) (q (q (w 0x67416582d1183e 0x287c42f8075114a 0xf5c4608247021a 0x2944ce899b1332) (w 0x26541d889150002 0xc9c4e98058810b 0x265400b897d06ee 0x21460988c10c7e)) (q (w 0x2454000899b01c2 0x27cc42f40598762 0x2454000899d00b2 0x27bc39140598762) (w 0x266c02c82e9133a 0x2161d889150002 0xf3415d877b16c9 0xb4c03d8c2716f6))))) (q (q (q (q (w 0x14405889d911be 0x29425384bf027a 0xcc7048c1f0596 0x1d4452894f0b72) (w 0xf5c46083131332 0x220c4ce8059023e 0x217c00b897d05a2 0x24544cd8001010a)) (q (w 0x2aec6a2410d8762 0x2b45068287064e 0x1fcc0d58a1d0162 0x237c0628d51092a) (w 0x16e40868a5f05d6 0x38244a788c10066 0xb2c60f899907ae 0x25f445282d1023e))) (q (q (w 0x21442f801700ea 0x44ce80a500b2 0x1664cd83b1122a 0x26740008b4d1229) (w 0x35d2086ca37010b 0x1a9a0fcc0590d96 0x229424a82bb8d2e 0x26721bbc10d097e)) (q (w 0xdda1bfc00100ea 0x1254452437788f6 0x12fc1bb82d305ce 0x388433d4377821a) (w 0x28cc144899d0b8a 0x24540dd80010b12 0x5dc17182d305ce 0x1ec0d684bf07a6)))) (q (q (q (w 0xe52086c10d06ee 0x2454000899d06a2 0xf4c02c807b05c6 0x12521bbc2eb097e) (w 0x22940628a5f1436 0x31c6ab891500ea 0x2160428377021a 0x162112c25d0449)) (q (w 0x308c24143958dea 0x68c1d987a7032e 0x80c61a87bf09da 0x179c0ce80bd057e) (w 0xcbc05888c10d66 0x15b402c867d0636 0xa141e685a916f6 0xb4c34b8a11060e))) (q (q (w 0x3640d182b2832f 0x307c14f808f1846 0x65c48a82cb0266 0xcc1698697050a) (w 0x12fc25380c7092a 0xddc4a7810d132a 0x36622f8085027a 0x3520cbc6970365)) (q (w 0x2043988355005e 0x258c4ce8da7021e 0xf342d48059105e 0x44c04041b3816e) (w 0x6cc1ca83571332 0x9ec6de844f0e16 0x6040cb88df016e 0x24bc4b1808f1a7a)))))) (q (q (q (q (q (w 0x2dec25380c7105e 0x117c09e83cd097e 0xc6c05886b3060e 0x16a419788c10052) (w 0xcc444183770ada 0xdfc48a82e7044a 0x2144a780d9114a 0x16408689950cfa)) (q (w 0x44c6d381f8832f 0x1cc406b41b3914a 0x26740178153021e 0x1c2c040835706aa) (w 0x9ec6df8dbd089e 0x20bc4978963016e 0x16a401486b3079a 0xbe02c867d0ada))) (q (q (w 0x6cc0178a3d11bd 0x2c444188c1032e 0xc1c18d8331065e 0xb9c1bf8225122a) (w 0x2dec4a780d9114a 0x21425384bf027a 0x117c086899506ee 0x14046f5402f818e)) (q (w 0x5c6ac89148103 0x338a042c02f12fa 0xcc45cc40d9818e 0x245417180d8821b) (w 0x366017897d002e 0x1fd43e18d23129d 0xcbc46085e70d9a 0x164280867f060e)))) (q (q (q (w 0x5c48a810d1106 0x1f2087c02f12fa 0x273c1b8899900c2 0x22ec1dc84670f42) (w 0x1ac406c810f129e 0x14042b68085133a 0x434441809700b2 0x25f400b8915114a)) (q (w 0xbc5d34061805e 0x1014030807d932a 0x27d448a4061914a 0xbc4be81ad002e) (w 0x2c418d806a810b 0x1b0415640d98d66 0x94407786ed0dde 0x8d41c888c104c6))) (q (q (w 0xe6c1ce82c90356 0x25d2077c059065a 0x253c1dc8d230bca 0x1d944e58a851962) (w 0x9ec2268af90896 0xdac46f8d510592 0x1ac05880ef0686 0x19fc417892f12c6)) (q (w 0x18404285ab05c6 0x29406c8d57094e 0x25f400b8915133a 0xafa077c059005e) (w 0xcbc44188c10a02 0x3bc086c3070662 0x5c48a805901b2 0x214030802f12fa))))) (q (q (q (q (w 0x3be086805881b3 0xa6a086c2c91d39 0x1ac407782e3041a 0x184042805901b2) (w 0xbc4be8017122a 0xba475a402f80fa 0x25d2030c02f10be 0x39dc4e58a850bde)) (q (w 0x29541dc87cd0bca 0x15b428681c704be 0x19fc0d583cd0b62 0x258c22f8d8d0956) (w 0x253c02c882f125e 0xba45098b7b1312 0x93203ec02f10be 0xaec46f40858512))) (q (q (w 0xba4042897d00fa 0x1f6030802f10be 0x253c5a18a131311 0x26542ee856d0b4e) (w 0xbc42f82e900b2 0x29c0478ba712fa 0x18414482e9053e 0x70202cc02f10be)) (q (w 0x1ab46a880df1552 0xa7c02c89991a3a 0x217c174807d114a 0x1ec0308289005e) (w 0xbe017885f05d2 0x8ba02cc2e91d6d 0x14040094061851a 0x4e3f889cb0632)))) (q (q (q (w 0x1f612d832f13cd 0x2a1c36b85fb1c35 0x11dc56b8d9c810b 0x1a9468885190a12) (w 0x74c35240d9814a 0x1074210859281bf 0x43e00b895a81df 0x1f2c244866701dd)) (q (w 0x16c41ee87830f4e 0x107c20e841b0066 0x226044867a827b 0x15b42d483b91719) (w 0x54e210841d0836 0x123a0cbc0011219 0x108420e80b70246 0x54c4b341b3883e))) (q (q (w 0xd446ff86ac8383 0x43e087885683a7 0x346190826901a1 0x7e600580090f1d) (w 0xba0b9c173005d 0x13040174203898e 0x896266802e841b 0xba117c50f005d)) (q (w 0x145c017424d8aaa 0x5c60b8802e84a3 0xba146c513005d 0x14e401742ad8a2a) (w 0xaee29b802e8567 0xba15fc53d005d 0x1564017432d8a76 0xdae21f802e86ab))))))) (q (q (q (q (q (q (w 0xba1bbc55f005d 0x1574017437f8ab6 0xe56281802e8723 0xba1d8c505005d) (w 0x14d401743d58a0e 0x5b60b6802e87af 0xba0b4c169005d 0x1584017417982f2)) (q (w 0xfde2b2802e87bb 0xba1fdc567005d 0x1534290402f8ac6 0x10fe2a685488877) (w 0x151a236c54d0a89 0x153422044838a9a 0x12562a684ce8883 0x148a24fc54d0a3d))) (q (q (w 0x15340be44a58a9a 0x12f61178db682fb 0xd9a001c2d50005 0x47c06c42d785ae) (w 0x47e169835281b3 0x62a10fc68f043d 0x16c4166418b8332 0xb361628eee8333)) (q (w 0x75a085c2cb0215 0x1a3422641d78d16 0x276346809c86a7 0xa9a1b3c68b0c15) (w 0x19f44ba42a78d16 0x130611786d6889b 0x131e000801f1219 0x1c743c385f312dd)))) (q (q (q (w 0x142428d885703f2 0x107c20e8059045e 0xf84027804d0096 0x7e627683e507c6) (w 0x8f435c84550831 0x4fc3338c328833 0x1a041dc841d0836 0x12e474f8856827f)) (q (w 0x1c8c6524455894e 0x25bc2dc8455027e 0x17440fc895b0832 0x13b420286d5113a) (w 0x1340258dfd1542 0xf941f183e1009e 0x25dc11e86b9128e 0x5c42b413f898e))) (q (q (w 0x80c17541f9921a 0x10644b7870708ab 0x5c4ad84c712ee 0x4fe09f8333121a) (w 0x4fc42b82e900f5 0x2b9400b890c827f 0x80c126885712b6 0x10ca126c6b9044a)) (q (w 0x14424888f3068a 0x5c0d5895b0246 0x243442b80b70082 0x355c74f88d70586) (w 0x2941268a5f0d52 0x107c210841d0dba 0x14609f895f0d16 0xec41aa83f50a95))))) (q (q (q (q (w 0x45409d83f4849b 0xccc171824d0dae 0x1444bb8001121a 0x4560d581b280a3) (w 0x43e1128203021d 0x6ac21981230921 0xb0c42b80b70082 0x297c3548e9f11ae)) (q (w 0x3843768343021e 0x107400080a512ee 0x4fc345841f0842 0x48e5a6890c821f) (w 0x54c44e847b1949 0x80c4a3895b027a 0x1340258123094e 0xf941f183e1009e))) (q (q (w 0x1ab2091c13f0d16 0x48c42b813b844a 0x144087890d05c6 0x2acc0cb405192be) (w 0x16a44a3410f81b2 0x4fc087812392ce 0x25bc2d6894682a7 0x25da0a9c13f02a6)) (q (w 0xb9c0cbc7a30df6 0x14409f85af113a 0x1c740ae8e288367 0x29c4559833d121a) (w 0x13c026804b0836 0x1ee41f283e307c2 0x12a422384890f4e 0x1074028815312b6)))) (q (q (q (w 0x4fc4af868b083e 0x4fc09181b312de 0x10742548bc48247 0x132c6ec4153883e) (w 0x111405b88570367 0x107c20e8489091e 0x1f443c4815312b6 0x48c4b3856d01de)) (q (w 0x257c09f868b00a2 0xba442b40ef91ae 0x3bc25384b10d5a 0x3be028895f13a6) (w 0x5c4bb89f310ad 0x43c486895b0002 0x65a077c0ef1566 0x3bc4b7805105d2))) (q (q (w 0x3bc0cb896e821f 0x45444e40ef80a2 0xb0c16982e711ae 0x43c42b84b101de) (w 0x14409f895f0d16 0x256a077cc0100a3 0x215c000801702c2 0x3bc17182e9121a)) (q (w 0xa3436d405180a2 0x43e10686a881df 0x35ea08ac69505c6 0x1e41ee41238002) (w 0xb8c486413f87ee 0x54e6bd86ad0002 0x5ec03281f51245 0x2a414c813501fe)))))) (q (q (q (q (q (w 0x13ac0038289014e 0xfdc16d847f027e 0x1e3618453072a 0x243207fc20302a5) (w 0x25dc25f8d570e0a 0x12c3458685038a 0xf8c1f0804f009a 0x3fc028897307ca)) (q (w 0x1ec253895f027a 0x215c4a3889d149e 0x287c4ff82e31aae 0x1c144bb80a5121a) (w 0x1444b980ff0dee 0x1ec23d81c08097 0x136025895b05ce 0x256c17182e903f1))) (q (q (w 0x1662027c6a70096 0x22743a385b10356 0x12ac55a804d0f5a 0x256c20f8421083a) (w 0x235c0d686830096 0x13c34a895f0d2e 0x5c45a404b928e 0x1264432404d9092)) (q (w 0x1dcc3b38af90e06 0xd1413d804f85ea 0x974423811f1096 0xb0c433830d0d66) (w 0x30422b8a4d0db2 0x4740fe8e5b01ee 0x77c0c681eb03e2 0xce410a8219160e)))) (q (q (q (w 0x6d4426800110d2 0x28c00b809f0fca 0x9d41cc806480a3 0x396c0c981bf036e) (w 0x3061048047008a 0xd140ef818d009d 0x13e359830d04f6 0x21a402780c1042d)) (q (w 0x212c5b888470002 0x30600b81b5109a 0x219c35c833f1895 0xce460780c101ef) (w 0x1f94144800110d2 0x14404f80a3002e 0x3060f5806480a3 0x1f9419c825d00a1))) (q (q (w 0x1460518017013e 0x3924382820d05d5 0x2be40c981a30562 0x3fe425827b068a) (w 0x1ba4222835301b5 0x396c02482bb0212 0x180430385f510c2 0x3b438284ed10ca)) (q (w 0x1fc417b86cd0e06 0x13c07f87650ee2 0xd1413d8bab014a 0x174414488691096) (w 0x303c42386b3061a 0x419c867f04ba 0x27c3f281b5109a 0x3dc02880a3002e))))) (q (q (q (q (w 0x5c00087e510d2 0x13e051804d013e 0x1f84028c33f03b1 0x1f82076c339013e) (w 0x13419c809f04ba 0x30207bc0a3009e 0x9d203bcc4f00ee 0x7c41118217008a)) (q (w 0x1dc09040c18706 0x3fe0058411167a 0x42619c8b9514c1 0x313c060810501fd) (w 0x6d414483390212 0x3fc1f683c481ff 0x245c2c78e930b1e 0x18fc076891d0bba))) (q (q (w 0x1bc2e8809f0fc2 0x4841a483fa81ff 0x47e31f806e8213 0x1e6c33d81c900dd) (w 0x137426d891d165e 0x4d6047850b07aa 0x85a07fc45f01fd 0x1de08c821900ee)) (q (w 0x4f627384e90cf5 0x1d9426989cb165d 0xd0c1c087f70dba 0x23ac467827b088e) (w 0x54e270889e827f 0x52403281b7186d 0x484022813f02a6 0x4d40d68077027a)))) (q (q (q (w 0x9ec05b8611013a 0x1bc46780c30c7e 0xce4083808f181e 0x225414480a3109e) (w 0x121c1fc83ed0586 0x24743598681088e 0x6d4475891701da 0x386204ec09f0fc2)) (q (w 0x5a40b8806503d6 0x1a4470840c38232 0x11422183fa81db 0x3b409e81530242) (w 0x246c38083d50186 0x2a6c2c4891d0c02 0x1f841448339013a 0xfda04ec3ed013e))) (q (q (w 0x2fd470881d90c2e 0x27c3f082890672 0x246c48983d707aa 0x1c040374135823e) (w 0x4d4028813d923a 0x27404f87e10672 0x46c0ec813c813b 0x30c09482128237)) (q (w 0x5a40b8806503d6 0x27408c811b0187 0x27c3f082890672 0xa2419c80c2813b) (w 0x30e08c809f0fc2 0x2f8408cc7011239 0x30c08f891b00ee 0x27404f87e10672)))))))) (q (q (q (q (q (q (w 0x68c586890a80ef 0x84c0c98917046a 0xab441281f11522 0x30e44a808f023a) (w 0x41662781050241 0x1f340f0411b8422 0x1cbc39483570eda 0x9ec2b6840706a6)) (q (w 0xcb4017411d919e 0x4740db80650886 0x11141068213008a 0x171c0c9867b0116) (w 0x6d447583ef03e2 0x246c0c489170b6a 0x105c2058108805f 0x6d408d802f0016))) (q (q (w 0x412017c2c3112a 0xce40058a61008e 0x30410a4045836a 0x3b4017804503e2) (w 0x1acc33f82890186 0x47c48d8c0f11d6 0x117c028891d013a 0x6d416180ff00ee)) (q (w 0x27c3f080a3109e 0x47c48d87010672 0x1f8419c8051123a 0xa2407b829b013e) (w 0x13419c804f0fc2 0x165a017c09f0146 0xe4a022c6690556 0x1af470f404785ae)))) (q (q (q (w 0x4412404f8d76 0x2c133858c80a3 0x2c2c35e86bb0012 0x22e02f827280ef) (w 0xd5c0d582c91799 0x12c587409d84f6 0x306025870e8147 0x1c4a061c04b073d)) (q (w 0x12c3c540ed8096 0x3fe0258b8a81ef 0x3202082c04b1489 0x12c5db41098096) (w 0x47602581648237 0x10a05ac04b0169 0x12c6a740438096 0x4a6025877e823f))) (q (q (w 0x2c0209ac04b0749 0x12c581413f8096 0x54e02586b68293 0x1fa20b2c04b0871) (w 0x12c22641698096 0x16e025805a82e3 0x1aa2025c04b0609 0xa345e482ef044a)) (q (w 0x80c6bd417b8cde 0x64e00087070313 0x252a0cbc2251d3d 0xccc5a941b59a4e) (w 0x6fe0008894836f 0x1d620e0c23d0759 0x5cc14b41c58662 0xec443b41c98662))))) (q (q (q (q (w 0xec4146805083b3 0x77e25e86d680a3 0xf4a07cc0f90fd9 0x5e407541e1841a) (w 0x7ae18e81a50736 0x7c634d82b30dd9 0x21da0fac22b00c9 0x252a0fcc6070bea)) (q (w 0x1db41b941fd8476 0x3ac2c988f70fa6 0x25fc1b5856d0b52 0x252c23d8495079a) (w 0x228413481130ca2 0x171442d80b7036a 0x18fc1a182610076 0x35644c3807b0d0a))) (q (q (w 0x25ec4e988db0d5a 0x186417186a70d2a 0x5e456680648413 0x35c37b802502da) (w 0x2dc1b9876b0e72 0xd5c01d885b0226 0xc6c0a5898511ee 0x9a41cd83a10666)) (q (w 0x236c6ac89870c7e 0xb8c35684a713a6 0x6d60da885a8297 0x1fe408b42118276) (w 0x19cc18d82490736 0xec0da42138cde 0x228410988f706ae 0x261c31f82090296)))) (q (q (q (w 0x274c46d807b1ab2 0xb8c353869512f6 0x22f40a1897e8297 0xccc53886d50cb2) (w 0x1e244c2848b1826 0x1d943b586f7150a 0x84416483f10a56 0x129c337807b0d0a)) (q (w 0xec42d80b70d5a 0x18fc6ac898706ae 0x1a544bd89d311b6 0xdda0a1c2e30d4e) (w 0xe84327833301ba 0x50c45082690736 0x35644c3821311ee 0x52c17186a70d5a))) (q (q (w 0x16a409a8c3281bb 0xf344bf89350ada 0x7940f3894b08f6 0x261443f80f101e6) (w 0xcc417b82f5117a 0x209c183832f0666 0xdda09ac6b5094e 0x1dc409a8de9092a)) (q (w 0xdcc2e8842b0eca 0x9a4089864b0c9e 0x261c13d81431142 0x52c356807b1ab2) (w 0xd0c01d885b016e 0x274c46d863f01ba 0xb8c353869512f6 0x9b403c864e826b)))))) (q (q (w 0x23dc18d80eb0492 0xb8c0a580dd026a 0x37610681fc80f3 0x66c11b82410145) (w 0xcc0cc8325175a 0x105445e40a38356 0x76209ac5d10c0a 0x1b5436b8a870be6)) (q (w 0x17ec43b41439306 0x52e4c286d5150e 0xa1c08080f90849 0x3e619186c509ca) (w 0xc8c362828705fe 0x1018dce 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1040449),(1,869298094457823392),(2,309517654213071936775535353876),(3,77077212341208416874078304),(4,128657491853459),(5,128657491853475),(6,131952268165232),(8,130868728892618215167950853),(9,8458074324795401573762395369873428),(11,5704785945),(14,1139516820409360544),(15,1581158),(16,7120835065755333894169),(17,609131789255712101706524459154),(19,11474370266437979136041),(20,2353017036080757964170407656497157),(22,693275741697817789794676293649),(23,864777450117832748),(24,812120101421584147896101838865),(26,54503702640835042062978554688285376516),(28,9408947495603906469990),(29,869278848238911550),(32,1148453642865803289),(33,188180789725234124029280960516),(34,886400735277397584968231051287),(35,1085473625686335641),(36,9224480051020600803506),(37,2182505646771976782882258754257031949827576257964178350096),(38,864785696656367660),(39,139105067114709),(40,9335106465118758625376),(41,89070240276505),(44,14295728281),(45,3501389870579092290673567386909221339546042372),(46,1080952980809687137),(48,1148520721666203814),(49,12953510045),(50,11678236816),(52,1507393),(53,12953551035),(54,99135754527523827993837585),(55,12885819456),(57,12886155328),(58,140199074471961),(59,16980599013),(60,132505379807316),(61,1507430),(62,106115624181929),(64,20771662145633012813227876524625338397),(65,609131789255712101706524459157),(66,628950013739503312021124128894),(67,1148553159339630775),(68,1126035160866939027),(69,1080961228892078239),(70,1080958475079000108),(72,1148557007764758711),(74,84628054283738580041015304),(78,2576123542323950321540249443139609),(81,402911604487605293018183310578057482543127),(82,2023550),(87,76473192162264420699144232),(88,1523770),(90,215421515808933400127878594564),(94,13134644787066249257001),(95,9224480039474319212646),(96,1783450743219552262),(97,1765436344710070278),(98,1630311),(100,1139541012483276844),(102,864791188308697113),(103,9334921800491069710505),(104,9335137974922652229785),(105,1080980467190759489),(108,1139543212245557374),(109,140203907735654),(110,537330053918756285584054231065),(111,16510525639),(112,16980598910),(114,5172623579510325069798632909357159),(115,1022576860013924933752968257558),(116,1080967272178647098),(117,106115691405456),(118,1841997538375368710),(119,1139540461855670368),(122,19608019702233996569353263451172159508),(123,1769972933713297474),(124,77077249203155421298384980),(125,139650392899624),(126,986391685037916307),(127,254443782598804386995916655379606466156684559087992848),(128,77077839548519120740130900),(129,7261870194180952373618037546737705),(130,262470491963644309505084358662),(132,14462819345579271913478),(133,2048704128861886609078791503609881),(134,93696436957031684169343001),(135,135254360129632),(136,99438502558830936929648678),(137,132502493790265),(138,14429986912),(139,132504104607902),(140,1135012666797727808),(141,51509978324425546537373823031492870148),(142,237703832053155936910962720774),(143,163424709428498568361369796612),(145,1769537),(148,15053020599040051159106),(150,64684283614407446584533095),(151,107598567373788947568500777),(153,14295687325),(154,59155777858817215829144093558282289193),(155,93695551342179360338010153),(157,12349284448),(158,138551350796352),(159,71946554610133701010089988161378918406),(161,76473782417528632688509012),(164,163424709797464981081071755273),(165,75565907461196947490046036),(166,8412580083309285474341),(167,17114521813),(169,30529029805961730265759748),(172,140200686117008),(173,1062181872851422762905601449992),(176,14430150782),(178,277327586008310771481005129734),(179,1085473625619234973),(180,262470491963644302907209203716),(181,1085473624947957913),(182,106113677910112),(183,139102986444987),(184,266421884743309767549925436180803735999758357164507140),(185,106113677893728),(187,135255903748198),(188,106113677795424),(189,9335183026312490778648),(190,5940563246247708852321),(191,140200551866512),(193,135253219131494),(194,279804977465557526442846486548),(195,139104395681965),(196,14295220320),(197,1022569000003632902621381337123),(200,783718705347706983),(201,14295113793),(202,1139529467276296256),(203,16510034016),(204,732891635790277066021579030553),(208,77078245480487480121458880),(210,7121289991998519222432),(212,9261333003472972980372),(214,2023526),(215,1080994217999425708),(216,10846928735012546469922),(217,125358621474969),(219,139101174309012),(220,7221280614359363798183568682098724),(221,891812793053102182),(222,1126018118638256230),(223,105564391596072),(224,1148555360108003430),(226,106115221397651),(227,6957158679035360798901875314835497),(228,1085473625350578272),(231,9335119974268372779052),(232,732894659248524230766461501448),(233,1148550408479907942),(234,106115691372688),(235,2576123542325241742265639238066223),(237,770037091630745471645229850662),(239,9335178504564411891740),(240,14564253792),(244,812119194395164532798566768648),(245,7121285486749087539296),(247,8855306453473633181808),(248,1148555358362910816),(249,8670816494189718904986),(250,105014837362832),(251,17046683702),(252,8892398116500686610516),(253,13758644370),(256,9298005791045502312572),(257,14564368480),(261,117110941868189),(262,14564384864),(263,16980123832),(265,9113777046038339084472),(269,139652205051969),(270,7121289991998519247001),(271,240186664894139115863856619545),(274,14563876960),(276,9335106465120168116248),(278,77078097654304170831085724),(279,139103053717600),(284,12544240881519320178708),(286,17114783846),(290,1384574),(292,8892199941622730260640),(293,15771910290),(295,1139543210634780829),(296,139103053258848),(297,14698168466),(298,106114751733918),(299,107598235323386772274618404),(300,1139548160450371757),(302,12617851043),(303,32644797613785568709779494),(304,1144045712696664167),(306,1085498365838729361),(307,13221773458),(309,13208332683068834390054),(311,14497095833),(312,1130529414847176891),(315,2072769),(319,864795044853841948),(321,2089338278756424844159546516865032),(326,139103053652064),(327,72543445203088799530090599),(328,106114751766686),(339,4605438751921579768278139351276546696673902665),(343,14295769241),(347,103366442328217),(348,2109625644049131916409294293352470),(349,140202699612256),(350,97867676278827),(351,140202699120736),(352,1139546511585542317),(355,140200685969568),(358,2353017036685331531935163225579561),(359,139100503253161),(360,139102516387966),(364,14497095863),(365,990910679573217442),(366,1026938926836138136),(367,106114550341785),(373,1769574),(381,855787295844155546),(382,990909026882715794),(384,999917878962077846),(385,105565330604089),(389,14497087552),(395,1022576255735541137062188507186),(399,1139548160853369025),(402,732891635790277062173288349721),(404,126941380505638513257439277),(405,19275915559573569759172981763128721428),(406,122609976205408),(420,122608030015634),(421,864794494561845312),(422,1139541012483276900),(423,1384513),(424,140203907399782),(425,20273079950280167150831123621585764393),(428,267426182052135883570458206230),(431,9335133493865295290480),(432,8376927351593282970459234346778646),(433,117110606160029),(435,334868425006089547084445215388860987023380),(436,131953811857520),(438,17114341529),(440,107599010140682713744089156),(441,11437553315291949621270),(444,140200686084250),(445,12544348967910376710169),(446,12953395302),(447,121510599204960),(450,140203504746598),(451,139104060408001),(454,138001662582937),(455,1144046811872862311),(456,121510598811744),(460,1148555360107487334),(468,76473302901284455144849452),(469,12282306662),(471,139102986657985),(472,139103053766752),(475,4381456082568430915963916080717860),(483,77078097879502296289124455),(484,31133566520765790011596820),(485,12953510036),(487,179226167279687),(488,179227241021511),(489,1753287),(494,999920078052524128),(499,18777536190788711387962550160942465049),(500,16576913505),(501,107598567364772951415431209),(504,93695551328666912121233430),(505,139100771778708),(509,999920077515260000),(511,12349055073),(512,1148555356886392934),(513,102762974708232082422341652),(514,1384550),(516,139102248345788),(524,140204713058406),(529,12953518138),(531,1067479014090604588),(532,16576913521),(535,1139511870727127068),(539,255046176052557030302132092969),(541,1135028616360591457),(542,2089320948503085798947426310479913),(543,1144036915261194337),(544,114912656490593),(554,14295023712),(556,1085497817693896828),(557,137455464046739),(558,139652338999399),(560,139650191515751),(561,963856090151051292),(563,12544200349672429617172),(565,92366024007781),(566,1004422578033639521),(567,1144046262116991078),(568,76776124683512120845123687),(573,1876137),(577,1144036915529629793),(585,529893348694783285178199670809),(586,977398781111894113),(587,1080995318114664551),(590,16980074680),(591,8154442781860312612961),(593,1144019321196298385),(594,9298154428527721807969),(606,1139532208202743836),(608,1139548158973935712),(609,777463219196379063835288641562),(619,4807240597950899331063477678080020),(646,108202661339699891323461673),(660,103367511445551387431854150),(673,76166901892170512041582617),(677,1144036915530088606),(704,13134568226422339960868),(706,128657491853384),(737,255046177048825342514161827862),(745,12581165903661297737801),(746,255046176864330879080394727460),(759,107598235323386772274356229),(782,12550774953),(800,279805582444985181619504750612),(801,2393604140324573219754021319417926),(814,13134617770966043172905),(815,59485062437015105915108400262820184068),(816,139104060186811),(822,129359564235807841105625138),(835,9335178520515183075512),(848,1080958477092528172),(872,16980123817),(879,16980049978),(900,14499438098204019703812),(901,14647012050793696116740),(904,139101174309027),(906,139105066270805),(908,12953551026),(909,3514709),(911,3547417),(912,3318025),(914,126034132481866612198375459),(916,126035018231867610875183154),(918,127243944051482240049889330),(924,3514649),(929,3481929),(930,408364763334237644928849831261654726410261),(931,3481959),(932,3514697),(936,16845906108),(939,3547433),(940,103366442328211),(941,3416365),(943,3547437),(945,2547993),(950,3547447),(951,3383611),(952,3416379),(954,3547451),(964,3514711),(969,10872832072),(975,3449173),(977,2089144),(979,3383639),(983,94568872820780),(985,92369849565224),(987,139648849559678),(990,125355198398564),(994,12617973907),(997,3383655),(999,89070912028700),(1007,2474709017822220544144454808125460),(1008,105563989098560),(1010,89070643593240),(1011,138549337931900),(1014,116559105376340),(1015,12617996332616766644249),(1017,31132238197548901095252000),(1019,93694961032856553415655449),(1021,103366442238024),(1022,948293203511548103772258770982),(1083,1053962173800874068),(1086,1053962173263609884),(1100,2576106206328656309979313431003161),(1115,1144017671794401406),(1126,1026915278745280556),(1132,1148520721666203798),(1143,59488125444868289422899942028556886086),(1146,76473782489603825892761810),(1159,76473819441638766588133400),(1176,77076917049169904617586839),(1182,102763306875729497698246724),(1198,1139548708662771796),(1241,16175161573),(1242,135254225985689),(1247,139105000063169),(1248,9335183030162460082276),(1251,16980517093),(1252,2056376),(1253,3416405),(1255,3481957),(1257,183),(1259,3383607),(1261,2089249140121793214143371439054880),(1263,287235338559208272290812108841),(1264,2015401),(1266,139101174382740),(1272,16175112365),(1273,2089113),(1274,2015425),(1276,117110606282909),(1277,124826092412252981700476978),(1278,2015385),(1279,2089129),(1282,886400735498763035597200613417),(1283,108203177889075699699343401),(1284,1126035161471426738),(1285,2535603290470436162648534027829268),(1289,14429913241),(1292,117110606332051),(1294,9076770979996407218326),(1295,16510525593),(1298,14295695507),(1299,140204713017532),(1301,20273079937896535517608669670483050521),(1305,125908645748947),(1307,2089176),(1308,139104396026043),(1310,1499284),(1311,1507507),(1315,16510328981),(1317,94905362591999278646140963),(1318,12617973923),(1319,14430150840),(1321,16783288479585856710620094892066676758),(1322,31133566489239492302782484),(1323,12617801876),(1327,1769655),(1331,16845865144),(1333,89464679944441726964629529),(1335,8707858611021116997805),(1336,139104396026044),(1337,797230050293841964),(1339,103366442295443),(1340,1139516820946305172),(1344,1139548160852983981),(1346,3416421),(1347,139104999809212),(1353,16510279833),(1355,140204713017564),(1356,869295895367360566),(1360,140204712886460),(1361,16980418733),(1363,1126035161202704531),(1366,1139548158973976733),(1367,108203546837467422882717769),(1368,5132061228926593601193156702519369),(1369,139104396026049),(1370,12618036868861838139465),(1372,139102986404024),(1374,864791187838910489),(1380,1126004372998037658),(1382,1076461477756739720),(1383,94905362591999278646181930),(1384,103367511432038939215175702),(1385,12618144956902162473030),(1386,117659958960231),(1388,1139540461855711389),(1389,13208364209366676987945),(1391,1148557009375551696),(1394,139104999932097),(1396,1139531116543770772),(1398,12953542840),(1399,121506639339669),(1403,732891636823294734149783724068),(1404,93695551328666912121307177),(1405,11437427216151650689062),(1412,732891937394506636878170759173),(1418,102762421346446116274118676),(1419,846777896559329324),(1420,257522660409556646080314417160),(1423,102762421346442267177754644),(1426,1139531664620732460),(1427,2924841),(1429,693275741587213894793495289881),(1433,1080963974113919079),(1435,3449129),(1440,20771662155537440301522509057554415676),(1441,267426484283635823224025587732),(1443,100059920670745),(1444,14161510548),(1445,14497095849),(1446,1769665),(1451,2941225),(1453,1062975420973621432),(1454,139652339515511),(1455,12617851028),(1457,1139548160853246157),(1461,693273020434127523765565939720),(1465,139100570362019),(1467,1080989263283986477),(1468,103367511405016791560798230),(1470,9076793500193768792262),(1471,102762974726247580644352020),(1479,1148553159742546110),(1481,1080981566299963495),(1486,1139548160450666684),(1490,16845906089),(1491,1876180),(1493,756688304644497463),(1494,732891937394538162075562434568),(1495,131953811390528),(1496,93998336303003415255498774),(1498,2576083914944398493133443833167880),(1501,139102986444984),(1502,16980345025),(1504,9335043409776240599124),(1508,1139548708125474840),(1512,14499438109751106387972),(1513,137455463973027),(1514,1053962173263740972),(1515,138550478782588),(1519,12617973781),(1520,9335119974268373672000),(1521,9335043398780787884076),(1523,139102919499964),(1527,742796666782169733297973993489),(1528,732891937394475107832152924165),(1529,124825391170226766032961571),(1531,732894658104826098746225098777),(1534,1139543211641413805),(1536,1761464),(1539,959355791273533464),(1543,1540279),(1548,19607898005299889564447825843500253192),(1550,1053962173263822902),(1553,609131183648982553635815882901),(1556,881448370804924729788666847273),(1567,1080981019430133872),(1569,977386678698819648),(1570,1581239),(1571,106114415247404),(1572,94562295398444),(1573,139104999932061),(1577,16980123831),(1578,12281438231),(1579,107900466539568310081847304),(1584,98417566302248),(1586,12617678995),(1588,1769687),(1589,15237560108917600051250),(1594,106115154288788),(1595,139100905013276),(1598,139101174431927),(1599,1148555360442638431),(1601,864785694038827049),(1602,1148555360443678783),(1607,693273020434064475570141560849),(1610,1139548708125802560),(1611,1139548160853319900),(1612,1135035763589218428),(1613,7859159753296157311004),(1615,9335183033460055146536),(1616,1761493),(1617,9335137989766461849640),(1619,12544308438262711230531),(1620,9298118383236686299260),(1622,106115556016156),(1624,1032473428561955796012945842181),(1631,1876037),(1632,841834289289466077568756686868),(1634,102764192319443386287931460),(1643,1466422),(1644,19275591001400993670928665712114434056),(1647,1080949680999505948),(1654,3992255383046177083172629721919846757897150489),(1655,869298644414054428),(1657,287236245069096510587331256361),(1658,693273020434064477219677478917),(1662,2231322579062277784232364159156265),(1665,11474298200046774444057),(1666,232759024658453856363122933785),(1668,2190750330402161762012256058769428),(1669,102762421346442267177754649),(1674,19275996696640531701791573239889805380),(1675,11437553315291882373142),(1676,1876053),(1677,140204712804530),(1678,1499305),(1681,13134568225872584286281),(1683,3800421132487614603289),(1687,103366957998189880329822233),(1688,108505372369417618980487236),(1690,101166882299943),(1692,17114144921),(1697,534970405564630251497344240197709959593990),(1702,1031443625975152818),(1708,2089153),(1710,17114341545),(1711,14462814860124271362078),(1714,2231322579063310946032723608133657),(1715,120960709206164),(1716,16510361769),(1717,14429986969),(1720,693275741144415467583859531796),(1721,138554572021825),(1725,1769598),(1740,5756068751471416713240),(1756,2535603290470288584192343247396889),(1757,103669890568996971143118898),(1761,1148553160883134647),(1765,941353489002733713),(1766,17114816570),(1769,9408947485150357741623),(1773,76772988219047902739619865),(1775,103366442377364),(1779,8892199938323523223592),(1780,1085473625686220960),(1784,132507124736176),(1788,9335106465120168362038),(1790,140204712763580),(1792,131956697014313),(1799,1053968221517553861),(1803,1053962173935091798),(1806,1139548159376588957),(1808,1148555909394112725),(1811,4990007617582904271696285201252504),(1815,1144031963297800216),(1820,117661972045913),(1828,963870386016935960),(1829,1053962173263577112),(1830,14429790361),(1834,1144052856032034935),(1841,1144046255203950657),(1846,1507454),(1849,1144052852273717313),(1851,103367511405016790553763859),(1856,12483289211),(1861,76473782309431246514880540),(1870,93696436957031684236566569),(1871,16510550169),(1873,12617719956),(1878,8855504637150434468012),(1879,954866486438207572),(1880,1253502),(1881,12349284499),(1884,1139543207413219352),(1890,12617965716),(1893,1080947479962722328),(1896,732891031327407791653662302216),(1898,564555667839405557962009550873)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478501 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc8c4c286bf0295 0x6d600089868297 0x244414882e303d5 0x50407c8483036a) (w 0x1bdc0f540f989ca 0x261c0a3829105c6 0x2f020a0c0f906f2 0x7664c2814b09b2)) (q (w 0x69619182e30349 0x1960b6817900c9 0x50417d81ed034a 0x1bdc07c832303b2) (w 0x3e41bc898703b2 0x52c26c8b248283 0xc8c17981ff130a 0x7663828910834b))) (q (q (w 0x34a0f6c1a50282 0x1be44c341fd84ca 0x8260a081a51222 0x2b2443b81fd02fd) (w 0x82436281010576 0x50448881a503da 0xa1c19180f903e6 0x2a8438383b081f3)) (q (w 0x1ac48889850296 0x1ac48887030646 0x4fc4a541018646 0x260c0e08adb0fa6) (w 0x186441389270202 0x1bb41ba88db0dd2 0x187445080f90d8a 0x216c348806b1222)))) (q (q (q (w 0xc8c143829b05d2 0x1ac5d3897e80d7 0x260a07cc1b500d7 0x2f040c383b10df6) (w 0x1ac4c389850296 0x261c37a80f91222 0x244403c898300d6 0x6d4488406b81f2)) (q (w 0x76207cc07913fe 0x1864013410180f2 0xaec0e086e915f2 0x261c05286c30202) (w 0x24440008345058a 0x228413d897f00f2 0x7e403588f701f2 0x1ae4e988da804f))) (q (q (w 0x1f12013c0d3004e 0x9c48882e3065e 0xcbc1718a4d0fda 0x9e5d380271222) (w 0x261c069cd591221 0x18144c186fb0e0e 0x1af419d86d70762 0x261430785fb10ee)) (q (w 0x4e40fa4027804e 0x1c610c8071042a 0xe8a07cc33b144d 0x3741a8407180e2) (w 0x216c46d86a503c2 0x228403482e905a6 0x1c0c382898313c2 0x261c05280f9130a))))) (q (q (q (q (w 0x1b5206ec0270002 0x1bec4c280ef12ba 0x5641cd41018dea 0x4fe0b681790522) (w 0x3e416389850e02 0xb8c4c18101130e 0x374488832f00f2 0x1d4436a4027804e)) (q (w 0x5a2080c5d101bb 0xa078c0f101e6 0x216a079c1d502f2 0x44c380751d5e) (w 0x3a7c38382248283 0x40acc0a50297 0x12c32d811a834b 0x2a1459b865d1612))) (q (q (w 0x1ddc3bc877b13ae 0x5fc1cb88db00ce 0x554116834306ea 0x178449381070626) (w 0xb2c2da88bd048e 0x1c1c0ef89848097 0x1c0c4c240678e06 0x12c36280668237)) (q (w 0x69442d80271306 0x2944c181411142 0x46a025c001130e 0x12e4c1804b064e) (w 0x4052814b1305 0x23dc1a2806a80cf 0x10a035c97f0096 0x42c0af815502a2)))) (q (q (q (w 0x16040f183bd00d6 0x2a1410282070372 0x252c535874f0eb6 0xc2412385e1104e) (w 0x22f40ce804b11ee 0x25fc4c185b5004e 0x44c380751142 0x34c021c06710b6)) (q (w 0x12c37a89868097 0x9dc4c2404b9306 0x10e02189110096 0x78420c87051309) (w 0x2444000898706a2 0x12e02182eb00f2 0x196c19381350da9 0x29458c8ced11ee))) (q (q (w 0x275c2d5856d047e 0x2614070874d0f96 0x3b443a78a85017a 0x25fc165894b0066) (w 0x27fc450885b0096 0x401388bd130e 0x19e02180791222 0x2b4072833d1d89)) (q (w 0x58c6b88a53011e 0x1ae1658001014a 0x3940aa80ad14a5 0x1ac0a1833d10fe) (w 0xb2c00080a5130e 0x297a035c8a110b6 0x19c46d806b094e 0x1ce405e898501c2)))))) (q (q (q (q (q (w 0x3b443a78755150a 0xb2c025894b0066 0x25fc0ce863f10b6 0x261c4ff88a1047e) (w 0x10c03c89110002 0x9aa013c027117a 0x9a025c1cb16ae 0x2444000898713e6)) (q (w 0x1b4a013c04300f2 0xccc0774043851a 0x9e5d3802680cf 0x1b4a035c50b1895) (w 0x8840b240d3845e 0x940ee40e58262 0x19e41458022804b 0x46e0cf8bf081df))) (q (q (w 0x21607080850da9 0x662098c28b154d 0xb240ce80bd164e 0x4d612288ae817b) (w 0xe6a0a0ca9910dd 0xc079816d04aa 0x293464d400385aa 0x50e05081fa81e7)) (q (w 0x8a20a5ca770f79 0x17cc05741518be6 0x19ac154848a815f 0x57e67788ea82ab) (w 0x57e0af831b04fd 0x59622780b90915 0x29dc43587110f9d 0x125a0bfc2e10666)))) (q (q (q (w 0x438a419f8466 0x6d637d87b6834b 0x25544c18a551341 0x756525805a8373) (w 0x95a0ecccdf1119 0x315a0efc56d0b52 0x4be2d5812f033a 0x78e30485f70011)) (q (w 0x36e20f6c4b90101 0x9820f9c4ad0bce 0x7d632786510b8a 0x2362032c0650741) (w 0x16a404041f99262 0x75613d81d48103 0x22d201ec03f007a 0x1d4465403f8002))) (q (q (w 0x22d442481fb8002 0x7f603d837d05e2 0xbc43d186f71195 0x81e38288b4840b) (w 0x232417882050275 0x15b4340866c840b 0x230c13d86b50f12 0x111c4e388b315a6)) (q (w 0x1a8406883cd117a 0x22d445c84cb117e 0x1a143568e4d1892 0x8143d188cb0002) (w 0x3460fe82f10276 0x287a102c22f11e9 0xfc6bd4209814a 0x212426582af007f))))) (q (q (q (q (w 0x2124137803e8423 0x2334698850c807f 0x85622388b91186 0x15cc216802b02d1) (w 0x2e41ec83db0aea 0xd843a185290b2e 0x1e6c3d087a70f96 0x6ac347844708ca)) (q (w 0x232a10bc5b1079a 0x1c1437b88b506da 0x212401f88c9044a 0x8660528e9e807f) (w 0x22d2111c2250002 0x894137422b84de 0x894000822a846b 0x212411282191092))) (q (q (w 0x212434b8a928433 0x21b419b8ab88457 0x8ee17784ed09f2 0x230c340821500f5) (w 0x12a417788b1111e 0x22f411d8d6b117e 0x8544e386a0842b 0x21240688001116a)) (q (w 0x8ac10c803f0422 0xfc3d188ca807f 0x22f201fc84905d2 0x22d402680010312) (w 0x22e2068c03f018e 0xe2c01f8c491a4e 0xb8c03d821181a2 0x32b46f4421581a2)))) (q (q (q (w 0x272c1bd886d02e6 0x80c45e803f0f52 0x86606882ed0d5a 0x22f401f8d2f188d) (w 0x101406886ad0406 0x223c17688b90432 0x85646380d1042a 0x34410a8115117d)) (q (w 0x86617180d0842b 0x23c04b8cad0545 0x111c16480b719b2 0xfc0198c490457) (w 0x129c10c80d10716 0x233433f820d117e 0x8ee45c8203117a 0x23c04b8cad1d89))) (q (q (w 0x34401f83ab0c82 0x22fc10188bd1172 0xd64202424d841a 0x223c12688b1016e) (w 0xfc46185dd0476 0x22f445c84a7042a 0x11ec10688bf0406 0x854108888e842b)) (q (w 0x86410688bf00f6 0xea2108c2190d5a 0x26fc06842158bee 0x2b9210cc2111192) (w 0x86410a823b8762 0x84446486a50cde 0x8bc572424d81a2 0x95e10888c901a2))))))) (q (q (q (q (q (q (w 0x22f425683591171 0x174412688c304ae 0x1a5445f80b70432 0xb6445886a50cde) (w 0x230a10cc0d1007e 0x349c1ac888f08f6 0x22fc253803f016e 0x80c45e88b9041a)) (q (w 0xe2c62485d10432 0x19c5ea421981a2 0x34410c86bb0d7a 0x8644df82111192) (w 0x19e10888c901a2 0x22c210ccb4d01a1 0x1a04171822b18a6 0x22e401988c3119a))) (q (q (w 0x19c0fe888f007e 0x129c10888c901a2 0x80c45e820d117e 0x8641018ba70432) (w 0x1b5c285821480cf 0x34603b83370daa 0x1a541e386fb1195 0x142445e821f117e)) (q (w 0x29c40d58427042a 0xccc572807b0daa 0x311445882c905c6 0x1dc033803f111e) (w 0x1b4436580d110da 0xb8c0e28b1681a3 0xccc3a841fd8666 0x22f42e98d0a8423)))) (q (q (q (w 0x1b5c2e880c90a12 0xfc03d82110daa 0xb8c06888c300ce 0x3260fe886d0666) (w 0x286423c8ddf0f5d 0x2a1c30983f9093e 0x2d3453386d50dae 0x19c45c80c90c7e)) (q (w 0x7f419982e301a2 0x273c0808d228193 0x3461998d0b0f42 0x22c46938161117d) (w 0x31c02688bd0002 0x22d40fd888f1172 0x297a080c03f0192 0x22f446581010122))) (q (q (w 0x22d400080c7009a 0x232048c03f0192 0x232c03380910832 0x23606488b50002) (w 0x19a048c0df06a1 0x32604688c907fe 0xfc45f8d27188d 0x22e465082e300f6)) (q (w 0x19c04688c9040e 0xfa44f04101917a 0x23240338101111e 0xb8c0644067811a) (w 0xfc0638067009a 0x165c11081b0807f 0x5b408b404d8b26 0x1b5a033c39d0736))))) (q (q (q (q (w 0x5cc1d1408d80ee 0x1aec756847c8193 0x40626086db0cea 0x11b20a3c14708d9) (w 0x5b637486eb06de 0xd8c28d828b05f9 0x2ab20d8c9f90152 0x146c04686db0352)) (q (w 0xcf40d841a98152 0x7ee35d8b9c8363 0x11920d8c1b1004d 0x3c20fec44909e6) (w 0xc3c35a84c31496 0x81e1b486a681e3 0x36c32581170341 0x1d2a0d0c399047a))) (q (q (w 0xd602680350e42 0x1362ec85e901ed 0xd63a187470069 0x43a108c2030d51) (w 0xcd401f42158d2a 0x8662e885e10daa 0x128c43e817d0761 0x9646ae801d0272)) (q (w 0xbb412d82cf019e 0x2a1c57281c302fe 0x127c0d7838b18ee 0x31dc64d84130d9e) (w 0x2eec17687110716 0xd6209cc2ed0c7e 0x220443784b9016e 0x4e408a800310f2)))) (q (q (q (w 0xe2c63b88850ba2 0x70c0bf8845080a 0x4e44e486d48273 0x1c4463b8c9b004e) (w 0x222a09cc2ed0716 0x5fe17981390e02 0x190a0d7c4290421 0xf340d7887f0956)) (q (w 0x101443c888108c6 0x222c2ee817f022a 0xbcc44282ed0272 0xd94067822c8273) (w 0x4240a48d42819f 0xfc413e835b06ba 0x5260d5868d056a 0xb408d8bd10211))) (q (q (w 0x5543d8871f0eae 0x2dc0d582b507e2 0x4262d5852b0962 0x1c7c3b6802d0291) (w 0x46e15f8254805b 0xa0a0a4c51916c5 0xef405a41558066 0x1b141b286ea82ff)) (q (w 0x24c27e8152835f 0x119449e83710132 0x111c4e58a850472 0x23bc55a41538772) (w 0x1a2c1e687a70f96 0x18646428afa8443 0x275c3e585990b2e 0xb9403d422b8d1a)))))) (q (q (q (q (q (w 0x12fc2288e26845b 0x834352424d8d2a 0x71c56942558d2a 0x4440f44257879a) (w 0x9ec1ab8ace8223 0x19408d86ec83d3 0x46e2b9832880cb 0x213a132c2030d59)) (q (w 0x104423427380e6 0x9d638288668083 0x110213bc6950929 0x193c6f8827d9b96) (w 0x1ab2141c61904ff 0xbb424380c7092a 0x34d4135429188be 0xa5c23d89a2852f))) (q (q (w 0xbb455a87ad0e8e 0xa5e13489570a56 0xaa60008c451239 0x247416e80211321) (w 0x255c47380c70002 0x9a010c2a9115a 0x448942a9802e 0xfa156c695014a)) (q (w 0x5c43042b193e2 0x1fdc2568bb08567 0x245a15ac447016e 0x1ba15fc9a50002) (w 0x260a167c9af0002 0x29340f742d580f2 0xb9619982d785c2 0x213a179c79b08d1)))) (q (q (q (w 0xcec01f42f58e0a 0xbee5b9803e85ef 0xbf61d8828d1c95 0x1b7432380a50dd1) (w 0x17cc72582bb0d72 0x8843df43058c06 0x216c2d482219a46 0x954101885510ba)) (q (w 0x1b7418283dd014a 0xaec0e0856d0ba2 0x2a5c30185f31c96 0xc1635c8c9710c2) (w 0xbf456f837f146d 0x2f2418f4305860a 0x4427828d05fa 0x243a146c30510d2))) (q (q (w 0xa34186cae50666 0xc144348001109e 0x2340fd82fc851b 0x348c1be8846860b) (w 0x1e8401f89cf07d6 0x5ec23282590432 0xa3443284ed05fa 0x83442e8447094e)) (q (w 0x216c42a83b90d02 0x5ee5de8b4d0406 0x5ec43083330609 0x8662b6822082f7) (w 0x2a8462583070e89 0x1d7c38d846509da 0xfac0c287c90f8e 0x8642028847033a))))) (q (q (q (q (w 0x95442e84470956 0x16cc34083b90bc2 0x294070886910c2 0x5ec42782470002) (w 0x33f2110c28d10ca 0x12ac1e6843d18fe 0x117c5d38220848f 0x62442d422190aa)) (q (w 0x5ec42780010442 0x2a842fd82fc8443 0x443480f90676 0x88401f817b109e) (w 0x15c02f817c82f7 0x8c40c6819080bf 0x1860308dc303f2 0x21a20becdbb0911))) (q (q (w 0x6360bd86b90df6 0xcd41318a6f17f9 0x63443241918c1e 0x6465e4819103f3) (w 0x2f240c6824f10c9 0x88604789e4831b 0xf4078802b0021 0x17643cd87a50ede)) (q (w 0xee41108d0908ce 0x211c0ce8855096a 0x19dc40088511ad2 0x2f241fe807710c2) (w 0x9ec35c886906ae 0x213418789d31096 0x13e40c8803f0d7e 0x460bd818d108a)))) (q (q (q (w 0x4442d82290619 0x1b52008c1f90d76 0xf6199830d02a2 0x3fa008c66f0021) (w 0x323c234840309e6 0x2a8c01f40ff812e 0x63616f83a082a3 0xfa0c8cc650fc1)) (q (w 0xec45f041f9865e 0x88619d80f90dae 0xcc43ac8a4d0019 0x6da118c3690453) (w 0x6de4d68711187e 0x6dc37b82031695 0x6de1b48e6d05aa 0x2552127c6bd1c39))) (q (q (w 0x8e44aa425981a2 0x25c12c8115131e 0x6dc1188889080a 0x255469788e484c7) (w 0x101408a8003131e 0x1e9c12c8333036e 0x222420282630f36 0x1c212cc1b70462)) (q (w 0xfc539807d065e 0x273c69185d116ee 0xda44aa8d0b0f42 0x8c444484050716) (w 0x9644d68577036e 0x1b407283d880e3 0x1d0c2f2848d0b26 0x1e845a187a70f96)))))))) (q (q (q (q (q (q (q (w 0xf341dc85a90f36 0x111c5bf81b90792 0x263c5c98955095a 0x26b42808071022a) (w 0x15dc340856d04b2 0x101404b845f1072 0x1b60db82311112 0x1b6036847b1341)) (q (w 0x2c42468045062d 0x1e6c57687a70f96 0x15b41dc85a908ca 0x38e44d08447079a) (w 0x2ccc4aa847b131e 0x117c1b4822d1ad6 0x14044328d1d11ca 0x19fc03682311112))) (q (q (w 0x8945a54045836e 0x1160368865008a 0x26b4199871103dd 0x1160368865008a) (w 0x1141678691040d 0x8f42008064808b 0x1c60498b6a80db 0x8dc38580950181)) (q (w 0x2eb40cd83f10482 0xcc0cc80a3064a 0x1b842cc407d8356 0xf343d387cb156a) (w 0x28e11a82ce812b 0xdec060c2291111 0x26bc1b987651396 0x4544c780b705c6)))) (q (q (q (w 0x108c02288ab0592 0xb8c4c180a310ca 0x311447240a3859e 0x2192051c2cf0146) (w 0x356448d8017032e 0x28e4c180a30d22 0x26b40518d731235 0x1bdc4d740e59ab2)) (q (w 0x3964d680a301ca 0xfa0ccc339007d 0x7fc1a041b78646 0x7be12d803e8373) (w 0xfa103c1ff0c25 0x7fc30a42298bf6 0x8c65fe803e845b 0xfa11bc1ff1905))) (q (q (w 0x7fc07e423d858e 0x966540803e81fb 0xfa0a6c1ff0299 0x7fc045425b8582) (w 0x61e0c3803e8117 0xfa042c085007d 0x3e401f41eb83d6 0x4fe09f803e81f3)) (q (w 0xfa080c1ff0201 0x6ac10f403f8442 0x1a54472898f0592 0x11445586a7188a) (w 0x2ebc172807b10ca 0x30436e82cf0002 0x1b741678001175e 0x67c37440c1935a))))) (q (q (q (q (w 0x127c26c8b8f00f6 0x67e5508dfd0daa 0x7fe06089f3135d 0x219400b8baf0f45) (w 0x30606089af03fe 0x1b520ffcabd1095 0x2f8c02886bb0452 0x1bd4037405185ee)) (q (w 0x144110c91d123e 0x98e1718051923e 0x4146c1890435 0x98e17482630583) (w 0x84435482250435 0xcaa163c001014a 0x2ed2167c6810772 0x1c62172c2c9016e))) (q (q (w 0x98c51f82fd83f2 0x14613182c700a2 0x8f20aac2c902a9 0x14417181f9027e) (w 0x244c6dc8872827f 0xacc48b423d802e 0xace3d1805084c7 0x5c2163ca3700a1)) (q (w 0x39dc4e58a850056 0x1f3408881c70bca 0x14341e6825f14aa 0xae2db83b90356) (w 0x97e1a8870301c9 0x21545d382630056 0x8340f0885d1c92 0x219c42582c7094e)))) (q (q (q (w 0x213c4008851108e 0xb9c169813f00a2 0xb1e22f82b305d2 0x10d408e811f03a1) (w 0x1fbc06b83df0256 0x1e1404b80930132 0x33643d487330e9e 0x5c22380b702a6)) (q (w 0xee401984b90cfe 0x24c12a89128127 0x2e9c4858e0104c6 0x241c22f82e90586) (w 0x233c1738895102e 0x1bc31f82b305a6 0x5c48e813f002e 0x9a049c13f058e))) (q (q (w 0x1b7404980998312 0x1b740c4409380a2 0x1e15d800681af 0xfa08ec5431321) (w 0x384260817b0552 0x1b7415982e90126 0x91a01fc13f00a2 0x215412f80938b62)) (q (w 0x28dc10681e110ba 0x212c020827b068a 0x1a4416182d305ce 0x1a9c013801710ce) (w 0xd44072411f8d22 0xd14131870306a6 0x1044258ba704f6 0x1abc16182d305ce)))))) (q (q (q (q (q (w 0x784433867f023e 0x28dc106885d088e 0xfc17b81b70162 0x1a440cb8017027e) (w 0x212a08fc051004e 0x27ec5bc826b0556 0x1e6c3d387cb054e 0x111c1dc856d08ca)) (q (w 0x47c3534153879a 0x245a08fc0510d22 0x8f42e885dd0b12 0x1bc18384a7041a) (w 0x2c417b891d0d66 0x9c01f8199036e 0x35ec09f811f04e6 0x14406b80510dba))) (q (q (w 0x1b54114835e807f 0x26b417b80e10dae 0x12fc1e983510e0e 0x1c14000803f0246) (w 0x1c1401f4051807e 0x48e02987e4823f 0x4fe43c84931089 0x7461c58bab03fd)) (q (w 0x476473811d10cd 0x8f602081ff8e0a 0x29450f89ff03a2 0x8a402442478002) (w 0x3e45508dfd0a12 0x282207cc2f70d72 0x2409142298d86 0x1040a781fe8013)))) (q (q (q (w 0x293412e8c0f0586 0x14401f80a10246 0xa8400080a5143e 0x53e00080a501f2) (w 0x12fc252840d0901 0x28f4123425f9ace 0x53c0cc825f00a2 0x405280f90452)) (q (w 0x2940a78a47007e 0x11cc14f414f8002 0xfa0ccc2d314be 0x6640e8804103fe) (w 0x287c0a78451069e 0x405280f900a2 0xa2c50f812280a3 0x405280510512))) (q (q (w 0x417b808480a3 0x40288e7300a2 0xbf409e4051807e 0x14401f8289010b) (w 0x53e028822081f3 0x28643db86f70fcd 0x3e40a782e303f2 0x11e414e40f9807e)) (q (w 0x96411886a90cee 0x53e17182f704b6 0x28640a781b50019 0xbdc01f82e305f6) (w 0x325436a400d81f2 0x1442848519039e 0x2f8c00680f905ee 0x14407c82f7001a))))) (q (q (q (q (w 0x349c06d805c801b 0x1e4c3d98e1702da 0x1f841258d5d097e 0xb6c603814304a6) (w 0x19e41448cd70fce 0x1a44028803f0cee 0xfa02ec0a1001a 0x16402e8051010a)) (q (w 0xfa02ec00d1542 0x345508051027a 0x21417182a2810b 0x1441a5405d80ba) (w 0x2160068d590542 0x17404284791af5 0x4f2006c00d0dba 0x14400682f703f2))) (q (q (w 0xbdc08c400d807e 0x17652b819080a3 0x21601f806f00a2 0xba445b82f71ce5) (w 0x4006803f0436 0x74c38380e481b7 0x3e600b886705d2 0x284c4c8850d12ad)) (q (w 0x3e409b87690e8e 0x2c408f886705d2 0x3401f81b705ee 0x36e16280db002e) (w 0x219c0d282591d95 0x36c00b803f1d46 0x211a06dc03f0e0a 0x21207ccb5f1d46)))) (q (q (q (w 0x2f5c14f4119823e 0x46443382e91d66 0x5c06d80f905ee 0x28f442540db810a) (w 0xbdc75140f9802e 0x47c07c8a3d11ce 0x34013808501b6 0x3e60068ba681b7)) (q (w 0xfc15482f510cd 0x4660a88085001a 0x4640a1c26312fd 0x268a08cc0db001a) (w 0x21406d80f9023e 0x47e52b814a810b 0x3e408f82f70109 0x21606d811905d2))) (q (q (w 0x21417181f90545 0x36e383803e810b 0x212a07cc00103ed 0x46646788db002e) (w 0xfa08fc0011d61 0x9c00b811f04ea 0x38412c414b801a 0x47c432814b05ee)) (q (w 0x9c000801701b6 0xa5468d40db801a 0xbc543849f09b6 0x1445f1891f010a) (w 0xfc037800d004e 0x1bec05286a701b6 0x3606d803f00de 0x1bc00686fb01c1))))))) (q (q (q (q (q (q (w 0xfc09e803f01b6 0xbe4fa800d81b6 0x34017867305f9 0x31ac3cd8ca6801b) (w 0x260058008805f 0xe82005c0451155 0x1e8c4d7403f83ea 0x1c0437b8705175e)) (q (w 0x216177818c80a3 0x8941ec854f0ba9 0xedc2558447156a 0x1efc3d383b9079a) (w 0x36e0ef87c70e92 0x3b54430414b833a 0x5c04c414f9316 0x1bc36e88550133))) (q (q (w 0x1a440cb863f1ab2 0x180c2f9804882a3 0x130406980070526 0x5c01382110406) (w 0x356403786b902f6 0x1e34881970c7e 0x1bc36e809910cd 0x1a440cb863f1ab2)) (q (w 0x2f446af4007800e 0x10f404983970256 0x1b7426882bb1ba6 0xf340d5822b0eee) (w 0x17fc2c440498b62 0x8fc18a80491c96 0x66c00b880110a2 0x103c72540499366)))) (q (q (q (w 0x124361858d0b12 0x3732024c0171366 0x1d344eb822b026e 0xac0a780490396) (w 0x21742d881ab079a 0x784106835115aa 0x21444008a37094e 0x35c0138119002e)) (q (w 0xb0c1698041047e 0x27fc31f8d5900de 0x1e8c3488197001a 0x252a003c151000e) (w 0x2612024c855002e 0x276a049c867002e 0x14fc00440999b32 0x70424a85f30c06))) (q (q (w 0x356403782eb0342 0x34e35c80070c7e 0x5c0208eb90131 0x3401381d10612) (w 0xd1413d80d313fe 0x18fc6ac806f0232 0x33d405a4099800e 0xd1c0d3873902b6)) (q (w 0x294c085804b0eaa 0x12ec019819d1da2 0x238446888dd0b62 0x5743f988d51096) (w 0x744020823f027e 0x27fc006841905a2 0x1c31f8d5900de 0x1b7404c816101b2))))) (q (q (q (q (w 0x2660a789508097 0x2c2025c9d30095 0x1b7a05ac04b1472 0xb3408c40d78096) (w 0xb4c02086810772 0x35c16189ff004e 0x16a402580b1030e 0x50c31f806f0092)) (q (w 0x1260698d59016a 0x37f428485f30011 0x12435c8aa10daa 0xc9c31f8d5900de) (w 0x1ba024c04b0162 0x1c31f8d5904ea 0x8f4048404b8092 0x1a440258075168e))) (q (q (w 0x1c31f8d5900de 0x1b74025c1610092 0xb4c04380608123 0x24468e80390d22) (w 0x6e414d40398d22 0x341698133050a 0x12c01c80491ab2 0x1c1404940398dba)) (q (w 0x1bc00380490072 0x31a2003c63f1ab2 0x207a01cc991098a 0x6c00a80190222) (w 0x1e4f98006802b 0x95a00cc9b500f1 0x6cc46d401b895e 0x238446a88dd0036)))) (q (q (q (w 0x1a0c05286970d2a 0x872024c9fd0ce2 0x872025c39d02d6 0xbbc18d80471bce) (w 0x409a40618092 0x18fc030808780de 0x21a030c049000e 0x21e02480070c7e)) (q (w 0x22bc37b83331159 0x11e0038d1d008e 0x3c3d682810069 0x36c55a83c902fa) (w 0xee4223852b079a 0x131416a88dd0d02 0x16a45a584a70996 0x235444886b50ada))) (q (q (w 0x11c474846111c2 0x184058808705de 0x31c003863f0092 0x3c177807a801f) (w 0xd607c806e801f 0x3e003863f001e 0x9bc003863f0069 0x1ba007c00f044a)) (q (w 0xd631f82350446 0x3417482cd00f5 0x410440478772 0x261c34080468093) (w 0x256445785b70092 0x18fc03782bf0002 0x16a023c00f000e 0x62c187835717de)))))) (q (q (q (q (q (w 0xfcc44080b10136 0x385c335808f00d6 0x17442f985d5162a 0x2b9436a8a8709da) (w 0x1efc3b7892b0666 0x1f1c38d87c90ebe 0x2c7a024c19d03be 0xe344f28881011e)) (q (w 0x264c38d80490cee 0x1c0ef814b0f8e 0x6746b582ef00f6 0x27ec1794049801a) (w 0x21e4047827b09f2 0x1afc1c689e50162 0x2c202dc6770d5e 0x5a40478bf307e6))) (q (q (w 0x1e9c38d816508d2 0x1f1c31083c1077e 0x277c68a84d10f7e 0x17442f985850afe) (w 0x2b9436a8a8709da 0x2534295844700b6 0x67402489591242 0x1a3400380150356)) (q (w 0x1ec2b68d6b1c72 0x18fc16a868105de 0xf2200ac333001a 0x22bc44d852b17be) (w 0x1c19980151146 0x11ac31f82d51ad6 0xd400782ef00f6 0xeec10b4015808e)))) (q (q (q (w 0x30c07687090252 0x1b7c68b80bb0172 0x195c2ba85730c4a 0x1d1c01885970b32) (w 0x76c55a87ad0e86 0x16c40d5852b079a 0x20cc49988a71316 0x38e400a89a512a2)) (q (w 0xd4003863f05aa 0xbbc03d868d1ad6 0x11c157800f008e 0x87413680ea802b) (w 0x11c177831b0096 0x16dc27b8b408093 0x22bc00c83b9096a 0x1bdc00380a512b2))) (q (q (w 0x3200cc6b30bce 0x1bdc4d1404b8622 0x64006405b934a 0x6c03d40198096) (w 0x22b44d883570076 0x6472a89570072 0x5402480b100b6 0x18fc01a804705de)) (q (w 0x3e00782a5000e 0x9a4178823304fd 0x560078b4b044a 0xe840718acd04fd) (w 0x89413482f1002a 0x37c200ac00f1696 0xdc22083ef04c2 0xb7c13481dd007e))))) (q (q (q (q (w 0x541be8225010a 0x40378b4b04d2 0x18fc00782f1048a 0x38c566400f800e) (w 0x9f401f864f05be 0x1ff4371401584d2 0x255c0d583570a56 0x1ad445688e70072)) (q (w 0x98410980b10dee 0x11744e3864f0c32 0x16242f880a51ad6 0x894353838f002a) (w 0xbbc03d8c450d5a 0x116200cc007001e 0xbe421d84eb0dee 0x10fc1c4824902ce))) (q (q (w 0x15c02a8175010a 0x31146b580190882 0x19c43568225138e 0xe3c2c480a50cde) (w 0x1a9c157800700f6 0x89200cc00f05de 0xd617786ad07fe 0x41409483b5042d)) (q (w 0x1894310865701da 0x1d1c01885990b2e 0x134455a87ad0e86 0x16c40d5852b079a) (w 0x255c41e893f1932 0xd445688e70072 0x5400c8117024e 0x2941c785890be2)))) (q (q (q (w 0x271c22e84a7044a 0x1ec62286ad0d4e 0xbbc15782d51ad6 0x3e00780070c7e) (w 0x18fc007811f00dd 0x37e46938e16801f 0x1b5436b85f30a12 0x34403c8a67150e)) (q (w 0x1ec007811d0666 0x5631f806900de 0x1d241ed803102fd 0x68c13585c30fa2) (w 0x70c0968c230302 0x1a5c2db80330976 0x75c1e583cd050a 0x24fc4c8852b079a))) (q (q (w 0x2bb4058801518a6 0x16dc25d8e6d001e 0x18fc034806f00f6 0x314c03740159802) (w 0x222a00cc63f00d2 0x5540a0801900c6 0x1bc03d8a4f00f2 0x340ce863f00d2)) (q (w 0x297c10584948033 0x502018c11d1116 0x1e424a815514be 0x1a4037807b001e) (w 0xd6006819d0c7e 0xd40d48c53027d 0x5400c80310666 0x1a4037800f00f6))))))))) (q (q (q (q (q (q (q (q (w 0x6c443c40158c7e 0x70c736845f0042 0x4242958d028033 0x1a1440288751102) (w 0x1343c040218592 0xe9c1e784491852 0x10dc44c8729150a 0x3a741ab827b0eca)) (q (w 0x840b380b10d6a 0x1a142d5856d0592 0x31140a040218d02 0x39b400c80790042) (w 0x1ec00680150aee 0x6631f806900de 0x6ac164821f1299 0x5403c8c4511aa))) (q (q (w 0x18fc034806f00f6 0x11e457240198032 0x19cc337895713ca 0x1bc00c86a70d5a) (w 0x6600a863f00d2 0x9043b88cb103a9 0x27418783570eca 0x235405882c91d3a)) (q (w 0x34629849d033a 0xb5425b8921103e 0x16ac31f806900de 0x794392402180f6) (w 0xd4c65887470cbe 0xd5c13d87650ed2 0x1a040d582c91d3a 0x67435a85ab0ada)))) (q (q (q (w 0xc462981408063 0x1ec40f82d5001a 0x1bc43c81670162 0x12dc010863f00d2) (w 0x6452782d512ae 0x18fc034806f002a 0x1a544fa40159cda 0x66342801b10ba)) (q (w 0x4642d80110079 0x219c03d88550032 0x1a4037800f002a 0x4200ace6d0c7e) (w 0x117c24a4011801e 0x2d2c35386950022 0x1bc0078867108e 0x4600a863f00d2))) (q (q (w 0x272474580d11135 0x54008833300f6 0x6631f806900de 0x645a582770d4d) (w 0x18fc034806f001e 0x30044c8401988be 0x1bc00c88ad0522 0x4400a863f00d2)) (q (w 0x16a41418d648033 0x347429588e712ae 0x39b4456899104d2 0x15b45278011002a) (w 0x1bc00c807900f6 0x11c2008c63f00d2 0x52413e803f00be 0x1c1348ba5155a))))) (q (q (q (q (w 0x1a4037807b001e 0x2bc36a401b8c7e 0x327a010c33315ca 0x328a010c0210d76) (w 0x1e400d80210a32 0x4431f806900de 0x2d6a008c0150032 0x229c0278c970bfa)) (q (w 0x1a5c2c38098802b 0x142423b834d0d4e 0x18fc527807b001e 0x56008801b002a) (w 0xd3200cc38700dd 0x1bc00a8019075e 0x1ab4008863f00d2 0x47423d88ac802b))) (q (q (w 0x544d18c450033 0x4403d800f149e 0x5631f806900de 0x22b43d882c90059) (w 0x2dc295829715a2 0x311460088e71322 0x219c41e893f096e 0x39b403d8685001e)) (q (w 0x1a4037801505aa 0x2b644e0401b8c7e 0xcdc127834d0daa 0x4343b18b2a8043) (w 0x3114470402d8592 0x39b44a886df005a 0x3c43082d500f6 0x1a40378021110a)))) (q (q (q (w 0x5400d89c70c7e 0x14ac07a402d8022 0x1a54470898b016e 0x229c08986a71a3a) (w 0x22140ab8097005a 0x271c43084b70042 0x1a1400a82d50036 0x3c736801100f6)) (q (w 0x4631f806900de 0xf3404b80251831 0x25444c582d5016e 0x954253820311c2) (w 0x44c5a582691a3a 0x1a140078861114e 0x1bc03d8007134a 0x53a00ac63f00d2))) (q (q (w 0x54007820d188a 0x1ec4d18021110a 0x254431f806900de 0x1a540a7401b8022) (w 0x5400d86a905b2 0x268c0108951110a 0x1bc03d8011001e 0x6200dc63f00d2)) (q (w 0x6c6228c01138e 0x1a4037800f00f6 0xcc46f440198c7e 0x222c456801b82e6) (w 0x111c1998ab08043 0x220419b80c8804b 0x6413486a7004a 0x80c16a820d094e)))))) (q (q (q (q (q (w 0x4431f806900de 0x21ac1288ca2804b 0x1bc0088021004a 0x8603d863f00d2) (w 0x9662981c91115 0x504006819d02a9 0x94007817b00f6 0x1a403780110032)) (q (w 0x47403d402d8c7e 0x84012802d006b 0x80c16a820d001e 0x18fc034806f0022) (w 0x83400780348043 0xb3c46e40258022 0x15b4006819d02aa 0x940bd807b012e))) (q (q (w 0x80c16a820d001e 0x18fc034806f0022 0x311400c85b70042 0x9631f806900de) (w 0x1e6c3d38d2f0809 0x22b447380970472 0x1ba016c8671322 0xb431f8069041e)) (q (w 0xb54010802513a6 0x1bc0078203041a 0x64008863f00d2 0x311403740218d5a) (w 0x2c2012c63f00d2 0x226c006849d0062 0x2b92016c81f10aa 0x2e9400e80318722)))) (q (q (q (w 0x80c16a802d04d2 0x18fc034806f094e 0x1ec00389590032 0x9446a800f12ae) (w 0xb200ec0210022 0x19bc10282d5095a 0x745a586a90ce2 0x15dc31f806900de)) (q (w 0x256400788550032 0x23544ab807b000e 0x25340108011004a 0x460088021042a) (w 0x44006831903e5 0x162418c84d68033 0x140400c89510562 0x80c16a8447012e))) (q (q (w 0x1a403786ad094e 0x1ac400788550c7e 0x2534003801112b2 0x7143fd401990f2) (w 0x1a403780190662 0x256437b82150c7e 0x7b200cc011000e 0x5e4124401d8632)) (q (w 0x12c03380b101d6 0x18fc034806f060e 0xb2403e40218022 0x1ccc3a7882b11ba) (w 0x36e4017844b0eca 0x17440028a0b0026 0x1ac4007814f0b12 0x6425c867f1cda))))) (q (q (q (q (w 0x1c4e98b5d00f6 0x36e2002c0110a02 0x11ec2c488a30ba2 0x39b43588005002a) (w 0x6425c80210022 0x1c62002c6ad041a 0x11ec43580138662 0x221400d88a6804b)) (q (w 0x18fc034806f004a 0x6c009813e8037 0x274c356820d001e 0x1bc353867300f6) (w 0x12009c63f00d2 0x228a002c013012e 0x1744009847b1b72 0x1ac403d85b10b12))) (q (q (w 0x12e401080111cda 0x14356820d0032 0x1ec0a78014800b 0x64007801313a6) (w 0x3400286ad041a 0x4e19880c8800b 0x34bc451888104d2 0x1efc0a087a7017a)) (q (w 0x1ec2d48d23003a 0x1400685e713a6 0x1a403786ad041a 0x39b435880190c7e) (w 0x99403c40058022 0x18fc034806f000a 0x1673680110dee 0x101423d808110c1)))) (q (q (q (w 0x129c3588019001a 0x2d2c10182d50042 0x440078e6d0dee 0x18fc034806f000a) (w 0x540098844802b 0x1a403782690dee 0x1473680110c7e 0x17bc0b84013801e)) (q (w 0x1fc3cd87bf09fa 0x1a5c1b382a702a6 0xac0e3884b16f2 0x214440083b90ada) (w 0xf3422384ab0cfe 0xcc442240158b62 0x1e6c2328501053a 0x2543cd8cc50cfe))) (q (q (w 0x16c422384ab0cfe 0x19cc4258cbf0356 0x5443086a7188a 0x18fc034806f00f6) (w 0x4473686b10032 0x211c0038e2f10ba 0x4e002800f0026 0x3c009826510b5)) (q (w 0x1bdc0084005800a 0x1600280119cda 0x1600280110429 0xb02008c2e300dd) (w 0x22b2009c00f000e 0x4c0084015823a 0x23a2008c0050c7e 0xb8c00240139bb6))))))) (q (q (q (q (q (q (w 0x12ec05b8a528033 0xafc4ac8993033a 0x1c144d880d905ba 0x34169823f11d2) (w 0x58c10d80050586 0x4008800f10d2 0x1c31f801900de 0x64037800101f6)) (q (w 0x1631f8007000a 0x198419080fd03c5 0x1d469c8844800f 0x3e4398001111a) (w 0x465a58203174d 0x3c17687a303b2 0x57c079400f800a 0x1438088888033))) (q (q (w 0x760028cde8037 0x7444680a5019d 0x21c400d888b0642 0x3c00288890272) (w 0x7ac2f082188037 0x6bc113888110fe 0x19403681f10422 0x223405286c506ca)) (q (w 0x21e42d9813910e2 0x221400288890036 0x7bc0f5401d801e 0x2abc08788808043) (w 0x21fc69187bf0f96 0x1444485e10422 0x348c00c887e804b 0x220455787cd150a)))) (q (q (q (w 0x21e41c580250d2a 0x6c01085e1003a 0x14444813910e2 0x3e202800f110a) (w 0x21cc00087a31119 0x4446400f801e 0xbb4422887300ea 0x222007c00f05e2)) (q (w 0x93450e802304e2 0x6634a84bf08a2 0x400dc2e310e5 0x3bc33d401d911a) (w 0x4fc06284bf08a2 0x1a44007886b0d72 0x8e381888a8043 0x21cc00b887f0042))) (q (q (w 0x2114002888905c6 0x63c05f4021803a 0xe140c1858d1c42 0x9634880df0376) (w 0x2e9a00dc0170035 0x8400e800f004a 0x6e00d88448043 0x130425e82990909)) (q (w 0xecc10180230d72 0x1d3c54285810e0e 0x17840ce887317ee 0x21e400682e30486) (w 0x2114161801b10fe 0x8444285b5003a 0x3c43580051112 0x1a9c00dc2e905a6))))) (q (q (q (q (w 0x1e8a010c1ad003b 0x1a5c09f40238036 0x84007886b003a 0x6c09d801b042a) (w 0x3e002802303b2 0xcc164807100f9 0x2840298c068037 0xb8c736401d814e)) (q (w 0x247c0028e628043 0x31c14640238042 0xb2447440258046 0x1d5c0078bf718ea) (w 0x6143e4808f012e 0x264c4c3895907d6 0x247c17181150422 0x90c052819d004a))) (q (q (w 0x9144578005135e 0x247a012c023001a 0x11ba015c0a513ea 0x144c983d30026) (w 0x2c6400c80b08027 0x16e406388e90026 0x25640198005135e 0x115452f80c5115e)) (q (w 0x22bc00289af0486 0xac0068203048a 0x944d2802b0436 0x26ba009c0c70046) (w 0x84039800502b2 0x3a009c01310d2 0x14028401982e6 0xba437d813a8047)))) (q (q (q (w 0x2944fe8846804b 0xccc44a8001002e 0xac02888ac8057 0x65c423402d800a) (w 0xbe0008017014a 0x1e7c1bd813b108d 0x140435986cd0fea 0x45400780b11146)) (q (w 0x225417183310636 0x19fc2f1802d005e 0x34005802b115a 0x99a015c307000a) (w 0x1c04108402d97a6 0x1bd4002800b014a 0x22b4171802b1142 0xae002800b0666))) (q (q (w 0x4c16182e90081 0x1e8c01588950002 0xac44a80010026 0x2c37d84c08057) (w 0x84201ac02b000a 0x2c01a866f0df6 0x444a82e3000a 0x1bd445640358026)) (q (w 0x4c002800b006a 0x286452687b2806b 0x8c10140378056 0xde17180368073) (w 0x22540208c0f03a1 0xac02c8035006e 0x22540208012806b 0xde16182e3037e)))))) (q (q (q (q (q (w 0x29340158c610e31 0xadc0cf403b8056 0xbc002802b034a 0x211c00080a50026) (w 0x228401d8895002e 0x8c456402b806a 0xec44a802f0056 0xda015c0351142)) (q (w 0x3a015c02b05d2 0x8dc48d402f8152 0x79c0b44035847e 0x1af411d403b83ca) (w 0xd3422c89ac807b 0xcc04b82e4807f 0x9ec39640418956 0x49400740478d1e))) (q (q (w 0x12e1a686d48093 0x24ea026c33d001d 0x14432404f800a 0x14e23a858e80a3) (w 0x255202ac0051071 0x140224057800a 0x16e5a380cc80b3 0xfa01bc2e7006d)) (q (w 0x114147403f8aee 0x186255835880bf 0x2812031c6811981 0x90c09740658d1a) (w 0x1a634782b480cf 0x752035c08d0201 0x12e400d406d861e 0x1c636080128037)))) (q (q (q (w 0x4a03ac6c30025 0x1ba400940798dd6 0x1f636e854a8027 0x3a03fc6dd0905) (w 0xcc40074081813e 0x21e19b800e810b 0x3a044c51b001d 0x484007409184a2)) (q (w 0x24e08380aa801f 0x2472030c5e100c1 0x2d2457786f5011a 0xc0433a832d05fe) (w 0x834143815f0942 0xd6c333857301fe 0x2cc37d88eb0686 0x40c5038065015a))) (q (q (w 0x39c4e58739021a 0x1d3c3aa89d70f96 0x244c15689170e9a 0x6ac6938067064a) (w 0x12e406288cf00b6 0xd4037861f0b5a 0x9cc019800d000a 0x19644a89d31216)) (q (w 0x1f2c55786fb1885 0x1bc2f08d230f7e 0x19c68c891680cf 0x236485800d14be) (w 0x1e9c69782ad0d51 0x178469180670f7e 0x2344678d19122e 0x34037806505ce))))) (q (q (q (q (w 0xf6a032c90b04e6 0xf3432080610196 0x1d241dc85ad0972 0x1862f08d230f8e) (w 0x2472033c0a5021d 0xdc0338701085e 0x25c047807300de 0x274c467408d84e6)) (q (w 0x241c40b801b012b 0x1efc4eb85ad04e6 0x348c3e487570e3e 0x1bc00689170bc2) (w 0x38436b401b9216 0x1c04276891d18ee 0x2340338467163e 0x244c38d801b006e))) (q (q (w 0xee469180610f8e 0x1cc03789170bc2 0x9cc48584b9001a 0x1f8200dcd1900ca) (w 0xf9c48540378102 0x346448b814d0bc2 0x1bc0028895006a 0x196139805b001a)) (q (w 0xa6c01b828b0125 0x117c03282e704ba 0xde607805d00e6 0xdc14c801b00f5) (w 0xf9c51e805a806f 0x53401b85e104e6 0x101444a8005006a 0x1bc48b800d0036)))) (q (q (q (w 0x1fa00dcd191216 0x6ea01bc4a1028a 0xf4c6938a3317a6 0x65425f890b1226) (w 0x384052801b004e 0x9cc1528245112a 0x1e4574814680b7 0x35430c808f0026)) (q (w 0x244c21880b70c8a 0x9c25384bf0406 0xcc07080a50036 0x2cdc3ed87550e72) (w 0x1d3c54285810766 0xa94181827317ee 0x16d42f08005006a 0x9140a6889500de))) (q (q (w 0x1a9402d8917001a 0x4e04a890b014a 0x1bc0ca86fb0405 0x4e009801b004e) (w 0x247400d8039004d 0x1b6a009c30b0026 0x2141d1401b810e 0x293465440358032)) (q (w 0x48a02dc31b0073 0x176063828b0512 0x50a032c34300f1 0x268438381970326) (w 0xe2c0008005014a 0x8bc101806a80cf 0xd24007406b800a 0x1aa2007c08107f6)))))))) (q (q (q (q (q (w 0xa6c33986770062 0xc619982e3073a 0x19c48b82e3147d 0x245c19982e30536) (w 0xccc06e407380ce 0x1421489a080f3 0xb8c03989a30d4e 0x2b92033c067122e)) (q (w 0x24400d40738122 0x12e5f3804a8037 0x1b5a03dc2e90275 0x5ec433404d809a) (w 0x206381805080ff 0x14400b870300fd 0x4c013801700f6 0x23e1018a5e811b))) (q (q (w 0x2603a80710011 0x232038c4b314a5 0x20403f40758312 0x12b4259894a8103) (w 0x1d60108074811b 0x25647287f7131d 0x6c1fd8409040d 0x81a04cc0050122)) (q (w 0x26e36a8a870b8a 0x3e048800f0091 0x1d409e80051ae5 0x27600288e48093) (w 0x27e009870700e9 0x28600280c1004d 0x384365804d0112 0x1d436580a0809b)))) (q (q (q (w 0x1441048049013e 0x6f44c740a1813e 0x15c25d8a53016e 0xe5a053c00500ce) (w 0xc9c3bd809b00ca 0x1fcc57b80b1166e 0x1d40b1805d014e 0x340ce823f0596)) (q (w 0x294002806701c2 0x1c462a810a80cb 0x1a1c4c780570162 0x239452f82d3097e) (w 0x1d40b1800500ca 0x340ce823f0596 0x34189806701c2 0x5c013809f009a))) (q (q (w 0x28402480750026 0x1d438380590056 0x22436b40178026 0x5e01080168093) (w 0x302026c0051359 0xabc07280270d96 0x5c000806f000a 0xbc33b8a7880b3)) (q (w 0x13406080270092 0x1bdc037808505c6 0xbe00280170002 0x1ce45f78cf500d9) (w 0x1d943b5875b0ee2 0xb2413d8357012a 0x126187800b054a 0x12c40248c0f0139))))) (q (q (q (q (w 0x293c2e880e9131e 0x3041998079004e 0xb8c02a804f009a 0x67400b800100de) (w 0x55c03380050016 0x1bdc02c8051005e 0xec0f4402f802e 0x1f404c403b861e)) (q (w 0xd4572808b0d76 0xccc00b80190122 0xbc0028045007a 0x2740208056806b) (w 0xa6c24e82850162 0x1444c78027006a 0xb8c03d811500d6 0x13419980050016))) (q (q (w 0xbc00b800100de 0x4c1018b4c8017 0xbc05180170002 0x3a005c0050016) (w 0xefc078400f882e 0x100c07b402f8782 0xf442b789cb0f02 0x1a451587650a5e)) (q (w 0x5c03387f71a0a 0x9a01ac4ad088e 0x2a020c0670d02 0x3a022c0170df6) (w 0x1b5c35d82070812 0x244043801b02de 0x4c005863f0032 0x1e4a007c0170002)))) (q (q (q (w 0x255c19987111432 0x1dcc08d802e8033 0x1ad413d80470fbe 0xd0c24e88d50162) (w 0x111c01880970006 0x25340078333011a 0x2c4ab881f1242 0x1ec03f811505c6)) (q (w 0x4c02284050ada 0x19c01580170002 0xea00dc0270082 0x2374058844b09fe) (w 0xc24e806308ce 0xccc0fe80970052 0x24ac3b7871b001e 0x1efc3e389911056))) (q (w 0xee469184b900c2 0x178402080270036 0x1ec03f811505c6 0x11420285a70ada) (w 0xac00b80010026 0x1c0670016 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1040449),(1,1026937271594885160),(2,241),(3,9335083931727123603501),(4,1130515666857607233),(5,15301738541),(6,44),(7,1139536056493121564),(8,125907034775648),(9,1572928),(10,76170222661932687054307431),(11,1867902),(12,7859182271294763663432),(14,117108861214785),(15,1581158),(16,1581182),(17,1024097),(18,10268696689),(19,1736788),(21,1376296),(22,1126035160867315858),(24,139101174480992),(26,170621000379027002371735178091567923475852169406783508),(27,4990024949650259334720143267717217),(28,1135024216703697020),(30,139102919336032),(31,1067479020398936176),(32,15302557813),(33,1139548160517578848),(34,15301615661),(37,9335178518314481483876),(38,16912449648),(40,10201464856),(41,1062975420436734101),(45,9298118385985666875516),(46,12013019161),(47,8855401025766601654375),(51,1867876),(57,1139548157631004700),(59,16980599013),(61,1253472),(63,83571205996568),(64,83569326694424),(65,609131789255712101706524459157),(71,14295687264),(73,954846693886672925),(82,2023550),(88,1523770),(96,1080932087806828629),(98,1630311),(134,93696436957031684169343001),(138,14429986912),(152,137455464013971),(157,12349284448),(187,135255903748198),(196,14295220320),(214,2023526),(244,11585127268431583174698),(253,139103993372860),(256,9298005791045502312572),(257,14564368480),(258,76473782489601626668154976),(260,14295441534),(264,135254225911904),(278,9298240007368015970349),(284,12544240881519320178708),(340,14227611673),(348,2109625644049131916409294293352470),(350,97867676278827),(363,1080970026058719344),(402,732891635790277062173288349721),(489,1753287),(499,18777536190788711387962550160942465049),(501,107598567364772951415431209),(514,1384550),(557,137455464046739),(590,16980074680),(608,1139548158973935712),(706,128657491853384),(909,3514709),(939,3547433),(954,3547451),(1011,138549337931900),(1017,31132238197548901095252000),(1259,3383607),(1266,139101174382740),(1284,1126035161471426738),(1295,16510525593),(1298,14295695507),(1310,1499284),(1318,12617973923),(1347,139104999809212),(1367,108203546837467422882717769),(1369,139104396026049),(1446,1769665),(1470,9076793500193768792262),(1491,1876180),(1513,137455463973027),(1550,1053962173263822902),(1553,609131183648982553635815882901),(1570,1581239),(1598,139101174431927),(1657,287236245069096510587331256361),(1702,1031443625975152818),(1799,1053968221517553861),(1856,12483289211)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478501 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x1dd40d182bd03d1 0x9ec1ab87d30572 0x2c455783cd016e 0x264447383070fce) (w 0x19bc102803900b6 0x23c51286730ce2 0xc10182110032 0x101403f856d0b4e)) (q (w 0x19c022811500f6 0x400982e30016 0x2c37a802b002e 0x3a0401a4003802e) (w 0xa6c1a1849d04f2 0x3c1998031012e 0xf9c4ab8921129a 0xb24020802719e6))) (q (q (w 0x1ec5a6807f0406 0x6742f082e3022a 0x2c001824300ce 0x5c0008013008a) (w 0x255c63e88d48033 0x400982e30032 0xa1446e401b802e 0xccc04b829b0472)) (q (w 0x4541718019001e 0x1f1c38d807b00fe 0x2c033801b07d6 0xc5a68203004e) (w 0x11400b80010026 0xa146118a3c801f 0x68c00788e70d2e 0xfac3e48757039a)))) (q (q (q (w 0x80c013801b0066 0x45403d8b4d00fe 0x4c022801905c6 0x90c0ce80170002) (w 0x2c03380030b6a 0xe00580170dea 0x2e5be80370935 0x32000c0010025)) (q (w 0x3e2bb80038006 0x5e229845b0059 0xa00cc5890005 0x1824001401b8786) (w 0xbe2c680028053 0xa018c5f70005 0x2e9c00140339c1e 0xde5598002806b))) (q (q (w 0xa01cc0770005 0x3534001403b83f6 0x1e00380028083 0xa008c0110005) (w 0x14c001403f807e 0x3e007804a8007 0xf4c22881310059 0x8b42e2800902ee)) (q (w 0x1401780190036 0x7c00680130002 0xca004c1ad143e 0x640178031002e) (w 0xd40d680090072 0xb8452682008013 0x6601c8072802f 0x6e01c80290085))))) (q (q (q (q (w 0x12fc005808308fd 0x17a005c69508a2 0x1bdc0048005022a 0xb8437b813a803f) (w 0x9a00fc6f5003e 0x17c08a80c10016 0x7c062804d006e 0xdc16b400b8012)) (q (w 0xccc0264017802e 0x2e00f800b002e 0x4601580110df6 0x6c01e803b0b09) (w 0x5200bc9570666 0x279200ac009022a 0x6426080070126 0xa1c18d80150072))) (q (q (w 0x1d344eb810d0162 0xb241218017064a 0x6ac37d807f001a 0x2c00f80110386) (w 0x1bec01e40078012 0xccc01d8a87183a 0x7c00388e70072 0x8400580250016)) (q (w 0x2e0008007988a 0x1aaa008c0070025 0x2c05282e70082 0x1fcc51e88e48027) (w 0xe400783270162 0x140068011135a 0x1c1c00480130056 0x8c008805d02c6)))) (q (q (w 0x282401f80028013 0x144d6803917a6 0x8c004801d0e0e 0x4402e800b014a) (w 0x1638380508007 0x12001c0110006 0xe00880030552 0x16001800b0311)) (q (w 0xc00282a90101 0x410440038022 0x1a80070006 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h60 h64 h66 h82 h90 h100 h113 h116 h122 h124
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478501 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3895,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1083,(R u37 Z1909 37),Z2792⟩,⟨⟨(R u1 Z405 1),Z3972,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u57 Z1253 57),(R Z2167 u122 122),(R u57 Z2954 57)⟩,⟨⟨(R Z647 u69 69),Z4061,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1497,Z2348,(R u64 Z3278 64)⟩,⟨⟨Z811,Z4135,Z811,Z811⟩,Z1601,Z2564,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3916 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1148 7),(R u37 (R u7 Z1974 7) 37),Z2817⟩,⟨⟨(R u90 Z476 90),Z3990,(R u90 Z476 90),(R u90 Z476 90)⟩,(R (R u90 (R Z1339 u82 82) 90) u122 122),Z2220,(R u121 Z3041 121)⟩,⟨⟨Z702,(R Z4079 u100 100),Z702,Z702⟩,Z1530,Z2378,Z3357⟩,⟨⟨Z883,Z4154,Z883,Z883⟩,(R Z1657 u128 128),(R (R Z2643 u113 113) u116 116),Z3712⟩⟩,⟨⟨⟨Z267,Z3937,Z267,Z267⟩,Z1194,(R Z2059 u100 100),Z2862⟩,⟨⟨Z541,Z4010,Z541,Z541⟩,Z1393,(R u124 Z2255 124),(R u121 Z3142 121)⟩,⟨⟨(R u71 Z746 71),Z4100,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1550,Z2424,Z3458⟩,⟨Z969,Z1732,(R u37 Z2719 37),Z3776⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3954,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1222,Z2126,(R u57 Z2922 57)⟩,⟨⟨Z588,Z4044,Z588,Z588⟩,(R u90 Z1432 90),(R u101 Z2313 101),(R u64 Z3219 64)⟩,⟨⟨Z776,Z4117,Z776,Z776⟩,Z1581,(R Z2482 u128 128),Z3545⟩,⟨Z1024,(R u37 Z1873 37),Z2766,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3899,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1105,(R u101 Z1933 101),Z2796⟩,⟨⟨(R u65 Z427 65),Z3976,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u121 (R u90 Z1270 90) 121),Z2191,(R u57 Z3012 57)⟩,⟨⟨Z659,Z4066,Z659,Z659⟩,Z1502,Z2361,Z3319⟩,⟨⟨(R u1 Z830 1),Z4140,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1605,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3656⟩⟩,⟨⟨⟨Z156,Z3922,Z156,Z156⟩,(R u71 Z1167 71),(R u101 (R u71 Z2000 71) 101),Z2833⟩,⟨⟨(R u90 Z485 90),Z3994,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1353,Z2224,(R (R u124 (R Z3101 u122 122) 124) u128 128)⟩,⟨⟨(R u7 Z713 7),Z4086,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1534,Z2383,Z3385⟩,⟨⟨Z922,Z4160,Z922,Z922⟩,(R u37 (R u1 Z1677 1) 37),Z2650,Z3718⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3941,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1199,(R u57 Z2070 57),(R (R Z2906 u116 116) u128 128)⟩,⟨⟨Z547,Z4015,Z547,Z547⟩,Z1402,Z2262,(R u121 Z3150 121)⟩,⟨⟨Z754,(R Z4104 u100 100),Z754,Z754⟩,Z1556,Z2433,Z3479⟩,⟨Z991,(R (R Z1762 u66 66) u100 100),(R u101 Z2736 101),Z3783⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3959,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1226,Z2140,(R u57 Z2927 57)⟩,⟨⟨Z597,Z4049,Z597,Z597⟩,(R u124 (R u90 Z1436 90) 124),(R u101 Z2322 101),(R Z3258 u128 128)⟩,⟨⟨Z788,Z4121,Z788,Z788⟩,Z1585,(R Z2486 u128 128),Z3577⟩,⟨(R Z1046 u5 5),(R u101 Z1889 101),Z2772,Z3854⟩⟩⟩,⟨⟨⟨⟨Z61,Z3906,Z61,Z61⟩,Z1118,(R u101 Z1938 101),Z2800⟩,⟨⟨Z441,Z3982,Z441,Z441⟩,(R u121 Z1280 121),Z2196,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨Z678,Z4070,Z678,Z678⟩,Z1509,Z2368,Z3327⟩,⟨⟨(R u65 Z854 65),Z4145,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u64 Z1615 64),Z2594,Z3665⟩⟩,⟨⟨⟨Z160,Z3926,Z160,Z160⟩,(R u71 Z1174 71),Z2028,Z2841⟩,⟨⟨Z497,Z4000,Z497,Z497⟩,Z1363,Z2230,(R u57 Z3106 57)⟩,⟨⟨(R u7 Z723 7),Z4090,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u90 Z1538 90),Z2401,Z3432⟩,⟨⟨Z938,Z4167,Z938,Z938⟩,(R u101 (R u65 Z1703 65) 101),Z2657,Z3724⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3946,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1210,(R u121 Z2093 121),(R (R Z2911 u116 116) u128 128)⟩,⟨⟨Z557,Z4036,Z557,Z557⟩,(R u90 Z1423 90),Z2276,Z3193⟩,⟨⟨Z764,(R Z4108 u100 100),Z764,Z764⟩,Z1560,(R u64 Z2455 64),Z3510⟩,⟨Z995,Z1788,Z2753,Z3791⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3964,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1230,Z2145,(R u121 Z2937 121)⟩,⟨⟨Z605,(R Z4053 u100 100),Z605,Z605⟩,(R u124 Z1440 124),Z2335,(R Z3262 u128 128)⟩,⟨⟨Z799,Z4125,Z799,Z799⟩,Z1590,(R u57 Z2497 57),Z3591⟩,⟨Z1056,(R u101 Z1895 101),Z2780,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3910,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1128 u82 82),Z1957,Z2806⟩,⟨⟨Z455,Z3986,Z455,Z455⟩,(R u90 Z1326 90),Z2203,(R u121 Z3036 121)⟩,⟨⟨Z689,Z4074,Z689,Z689⟩,Z1520,Z2372,Z3335⟩,⟨⟨Z871,Z4149,Z871,Z871⟩,Z1637,Z2619,Z3696⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3931,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,Z1184,Z2035,Z2855⟩,⟨⟨Z509,(R Z4005 u100 100),Z509,Z509⟩,Z1367,Z2238,(R u121 Z3132 121)⟩,⟨⟨(R u71 Z739 71),Z4094,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u90 Z1543 90),Z2414,Z3437⟩,⟨Z958,Z1726,Z2666,Z3758⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3950,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1217,(R u121 Z2106 121),(R u57 Z2917 57)⟩,⟨⟨Z572,Z4040,Z572,Z572⟩,(R u124 Z1427 124),(R u101 Z2304 101),(R Z3209 u122 122)⟩,⟨⟨Z772,(R Z4113 u100 100),Z772,Z772⟩,Z1568,Z2465,Z3524⟩,⟨(R (R Z1020 u82 82) u116 116),Z1839,Z2760,Z3820⟩⟩,⟨⟨⟨(R u71 Z369 71),(R Z3968 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1235,Z2156,(R u121 Z2944 121)⟩,⟨⟨Z631,Z4057,Z631,Z631⟩,Z1476,Z2342,(R u64 Z3268 64)⟩,⟨⟨Z804,Z4131,Z804,Z804⟩,Z1595,Z2559,Z3615⟩,⟨(R Z1072 u69 69),(R u101 Z1901 101),Z2786,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3896,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1089,(R u37 Z1910 37),Z2793⟩,⟨⟨(R u65 Z415 65),Z3973,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1254 57),(R Z2168 u122 122),Z2999⟩,⟨⟨(R Z649 u69 69),Z4063,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1498,Z2356,(R u64 Z3279 64)⟩,⟨⟨(R u1 Z814 1),Z4136,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1602,Z2565,Z3652⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3919,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1161 71),(R u101 (R u71 Z1988 71) 101),Z2819⟩,⟨⟨(R u90 Z478 90),Z3991,(R u90 Z478 90),(R u90 Z478 90)⟩,(R (R u90 (R Z1340 u82 82) 90) u122 122),Z2221,(R u124 Z3088 124)⟩,⟨⟨Z703,(R Z4080 u100 100),Z703,Z703⟩,(R u90 Z1531 90),Z2379,Z3372⟩,⟨⟨Z917,Z4156,Z917,Z917⟩,(R Z1658 u128 128),(R (R Z2644 u113 113) u116 116),Z3713⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3938,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1195,(R Z2060 u100 100),(R u64 Z2867 64)⟩,⟨⟨Z543,Z4011,Z543,Z543⟩,Z1394,Z2256,(R u121 Z3143 121)⟩,⟨⟨(R u71 Z748 71),Z4101,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1553,Z2427,Z3467⟩,⟨Z970,Z1755,Z2722,Z3778⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3955,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1223,Z2135,(R u57 Z2924 57)⟩,⟨⟨Z590,Z4045,Z590,Z590⟩,(R u124 (R u90 Z1433 90) 124),(R u101 Z2316 101),Z3237⟩,⟨⟨Z777,Z4118,Z777,Z777⟩,Z1582,Z2483,Z3572⟩,⟨Z1025,(R u37 Z1879 37),Z2768,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3900,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1106,(R u101 Z1934 101),Z2797⟩,⟨⟨(R u65 Z431 65),Z3978,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 (R u90 Z1271 90) 121),Z2193,(R u57 Z3013 57)⟩,⟨⟨Z665,(R Z4067 u100 100),Z665,Z665⟩,Z1503,Z2365,Z3321⟩,⟨⟨Z833,Z4141,Z833,Z833⟩,Z1606,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3658⟩⟩,⟨⟨⟨Z157,Z3923,Z157,Z157⟩,(R u71 Z1169 71),Z2011,Z2834⟩,⟨⟨(R Z488 u66 66),Z3995,(R Z488 u66 66),(R Z488 u66 66)⟩,Z1355,Z2225,(R u124 (R (R Z3102 u116 116) u122 122) 124)⟩,⟨⟨(R u7 Z714 7),Z4087,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1535,Z2388,Z3390⟩,⟨⟨Z926,Z4161,Z926,Z926⟩,(R u37 (R u1 Z1678 1) 37),Z2651,Z3719⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3943,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1200,(R u57 Z2074 57),(R (R Z2907 u116 116) u128 128)⟩,⟨⟨Z548,Z4016,Z548,Z548⟩,Z1411,(R u124 Z2265 124),Z3158⟩,⟨⟨Z758,(R Z4105 u100 100),Z758,Z758⟩,Z1557,Z2434,Z3505⟩,⟨Z992,Z1765,(R u101 Z2740 101),Z3784⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3960,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1227,Z2141,(R u57 Z2928 57)⟩,⟨⟨Z598,Z4050,Z598,Z598⟩,Z1437,Z2325,(R Z3259 u128 128)⟩,⟨⟨Z790,Z4122,Z790,Z790⟩,Z1586,(R Z2487 u128 128),Z3578⟩,⟨Z1050,(R u101 Z1890 101),Z2773,Z3861⟩⟩⟩,⟨⟨⟨⟨Z88,Z3907,Z88,Z88⟩,(R Z1123 u82 82),(R u101 Z1939 101),Z2802⟩,⟨⟨Z444,Z3983,Z444,Z444⟩,(R u90 Z1315 90),Z2197,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z684,Z4071,Z684,Z684⟩,Z1514,Z2369,Z3328⟩,⟨⟨(R (R Z859 u82 82) u113 113),Z4146,(R (R Z859 u82 82) u113 113),(R (R Z859 u82 82) u113 113)⟩,(R u64 Z1616 64),Z2615,Z3668⟩⟩,⟨⟨⟨Z161,Z3927,Z161,Z161⟩,(R u71 Z1175 71),Z2029,Z2843⟩,⟨⟨Z499,Z4001,Z499,Z499⟩,Z1364,Z2232,(R u57 Z3112 57)⟩,⟨⟨Z728,Z4091,Z728,Z728⟩,(R u90 Z1539 90),Z2406,Z3433⟩,⟨Z945,Z1712,Z2659,Z3750⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3947,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1212,(R u121 Z2096 121),(R u57 Z2914 57)⟩,⟨⟨Z569,Z4037,Z569,Z569⟩,(R u124 (R u90 Z1424 90) 124),(R u37 Z2278 37),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z769,(R Z4109 u100 100),Z769,Z769⟩,Z1564,Z2457,Z3512⟩,⟨Z996,(R Z1813 u100 100),Z2754,Z3792⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3965,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1231,Z2147,(R u121 Z2938 121)⟩,⟨⟨Z609,Z4054,Z609,Z609⟩,Z1447,Z2336,Z3263⟩,⟨⟨Z800,Z4128,Z800,Z800⟩,Z1591,(R u57 Z2499 57),Z3593⟩,⟨Z1058,(R u101 Z1896 101),Z2781,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3913,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1132 7),(R u37 (R u7 Z1962 7) 37),Z2807⟩,⟨⟨Z458,(R Z3987 u100 100),Z458,Z458⟩,(R (R u90 (R Z1336 u82 82) 90) u122 122),Z2217,(R u121 Z3037 121)⟩,⟨⟨Z691,Z4075,Z691,Z691⟩,(R u90 Z1527 90),Z2374,Z3337⟩,⟨⟨Z876,Z4151,Z876,Z876⟩,(R Z1654 u128 128),Z2620,Z3707⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z3932,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,Z1187,Z2051,Z2856⟩,⟨⟨Z512,Z4007,Z512,Z512⟩,Z1389,Z2241,(R u121 Z3136 121)⟩,⟨⟨(R u71 Z740 71),Z4095,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u90 Z1544 90),Z2415,Z3439⟩,⟨Z964,Z1727,Z2700,Z3760⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3951,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1219,(R u121 Z2109 121),(R u57 Z2918 57)⟩,⟨⟨Z584,Z4041,Z584,Z584⟩,(R u124 Z1429 124),(R u101 Z2307 101),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z773,Z4114,Z773,Z773⟩,Z1571,Z2472,Z3528⟩,⟨(R Z1021 u116 116),Z1842,Z2762,Z3828⟩⟩,⟨⟨⟨(R u71 Z370 71),Z3969,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1248 57),Z2158,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨Z635,Z4058,Z635,Z635⟩,Z1494,Z2345,(R u64 Z3272 64)⟩,⟨⟨Z805,Z4132,Z805,Z805⟩,Z1597,Z2560,Z3616⟩,⟨(R Z1073 u69 69),(R u101 (R Z1904 u69 69) 101),Z2788,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3897,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1098,(R u37 Z1912 37),Z2794⟩,⟨⟨(R u65 Z418 65),Z3974,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u121 (R u90 Z1265 90) 121),(R Z2169 u122 122),(R u57 Z3010 57)⟩,⟨⟨(R Z651 u69 69),Z4064,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1499,Z2358,(R u64 Z3280 64)⟩,⟨⟨(R u1 Z817 1),Z4138,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1603,Z2567,Z3653⟩⟩,⟨⟨⟨Z141,Z3920,Z141,Z141⟩,(R u71 Z1163 71),(R u101 (R u71 Z1997 71) 101),Z2824⟩,⟨⟨Z479,Z3992,Z479,Z479⟩,Z1341,Z2222,(R (R u124 (R (R Z3099 u116 116) u122 122) 124) u128 128)⟩,⟨⟨Z704,Z4083,Z704,Z704⟩,(R u90 Z1532 90),Z2381,Z3382⟩,⟨⟨Z919,Z4157,Z919,Z919⟩,(R u37 (R u1 Z1666 1) 37),(R Z2646 u113 113),Z3715⟩⟩,⟨⟨⟨Z287,Z3939,Z287,Z287⟩,Z1196,Z2064,Z2882⟩,⟨⟨Z545,Z4012,Z545,Z545⟩,Z1399,(R u124 Z2259 124),(R u121 Z3144 121)⟩,⟨⟨(R u71 Z749 71),Z4102,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1554,Z2430,Z3469⟩,⟨Z971,(R (R Z1760 u66 66) u100 100),(R u101 Z2729 101),Z3780⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3956,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1224,Z2138,(R u57 Z2925 57)⟩,⟨⟨Z595,Z4046,Z595,Z595⟩,(R u90 Z1434 90),(R u101 Z2317 101),Z3252⟩,⟨⟨Z782,Z4119,Z782,Z782⟩,Z1583,(R Z2484 u128 128),Z3574⟩,⟨Z1028,(R u37 Z1880 37),Z2770,Z3840⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3902,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z1111,(R u101 Z1936 101),Z2798⟩,⟨⟨Z436,Z3979,Z436,Z436⟩,(R u121 Z1274 121),Z2194,(R u57 Z3014 57)⟩,⟨⟨Z670,Z4068,Z670,Z670⟩,Z1504,Z2366,Z3322⟩,⟨⟨(R u65 Z849 65),Z4142,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u64 Z1610 64),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3660⟩⟩,⟨⟨⟨Z158,Z3924,Z158,Z158⟩,(R u71 Z1171 71),Z2022,Z2837⟩,⟨⟨Z493,Z3997,Z493,Z493⟩,Z1358,Z2227,(R (R u124 (R (R Z3104 u116 116) u122 122) 124) u128 128)⟩,⟨⟨(R u7 Z720 7),Z4088,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1536,Z2389,Z3395⟩,⟨⟨Z932,Z4163,Z932,Z932⟩,(R u101 (R u65 Z1692 65) 101),Z2653,Z3721⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3944,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1205,(R u57 Z2076 57),(R Z2909 u128 128)⟩,⟨⟨Z549,Z4034,Z549,Z549⟩,(R u90 Z1421 90),(R u124 Z2268 124),Z3183⟩,⟨⟨Z759,(R Z4106 u100 100),Z759,Z759⟩,Z1558,Z2435,Z3508⟩,⟨Z993,Z1773,(R u101 Z2742 101),Z3786⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3961,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1228,Z2143,(R u57 Z2929 57)⟩,⟨⟨Z599,Z4051,Z599,Z599⟩,(R u124 Z1438 124),Z2329,(R Z3260 u128 128)⟩,⟨⟨Z794,Z4123,Z794,Z794⟩,Z1588,(R u57 Z2490 57),Z3579⟩,⟨Z1051,(R u101 Z1891 101),Z2776,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3908,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1124 u82 82),(R u101 Z1940 101),Z2803⟩,⟨⟨Z451,Z3984,Z451,Z451⟩,(R u90 Z1317 90),Z2198,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z685,Z4072,Z685,Z685⟩,Z1515,Z2370,Z3331⟩,⟨⟨Z865,Z4147,Z865,Z865⟩,(R u64 Z1626 64),Z2616,Z3670⟩⟩,⟨⟨⟨Z162,Z3928,Z162,Z162⟩,Z1182,Z2030,Z2847⟩,⟨⟨Z500,Z4002,Z500,Z500⟩,Z1365,Z2234,(R u57 Z3118 57)⟩,⟨⟨(R u71 Z733 71),Z4092,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1541,Z2409,Z3434⟩,⟨Z947,Z1723,Z2660,Z3752⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z3948 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1213,(R u121 Z2100 121),(R u57 Z2915 57)⟩,⟨⟨Z570,(R Z4038 u100 100),Z570,Z570⟩,Z1425,(R u37 Z2281 37),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z770,(R Z4110 u100 100),Z770,Z770⟩,Z1565,Z2462,Z3514⟩,⟨(R Z1017 u82 82),(R Z1814 u100 100),Z2757,Z3805⟩⟩,⟨⟨⟨(R u71 Z367 71),Z3966,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1233,Z2152,(R u121 Z2940 121)⟩,⟨⟨Z628,Z4055,Z628,Z628⟩,Z1469,Z2340,(R u64 Z3266 64)⟩,⟨⟨Z801,Z4129,Z801,Z801⟩,Z1592,(R u57 Z2503 57),Z3596⟩,⟨Z1060,(R u101 Z1898 101),Z2783,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3914,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1137 7),(R u37 (R u7 Z1971 7) 37),Z2810⟩,⟨⟨(R u90 Z469 90),Z3988,(R u90 Z469 90),(R u90 Z469 90)⟩,(R (R u90 Z1337 90) u122 122),Z2218,(R u121 Z3038 121)⟩,⟨⟨Z696,Z4077,Z696,Z696⟩,Z1528,Z2375,Z3338⟩,⟨⟨Z877,Z4152,Z877,Z877⟩,(R Z1655 u128 128),(R (R Z2641 u113 113) u116 116),Z3708⟩⟩,⟨⟨⟨Z261,Z3935,Z261,Z261⟩,Z1189,Z2053,Z2858⟩,⟨⟨Z529,Z4008,Z529,Z529⟩,Z1390,Z2250,(R u121 Z3137 121)⟩,⟨⟨(R u71 Z742 71),Z4096,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u90 Z1545 90),Z2418,Z3452⟩,⟨Z966,Z1728,(R u37 Z2703 37),Z3763⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3952,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1220,Z2112,(R u57 Z2920 57)⟩,⟨⟨Z585,Z4042,Z585,Z585⟩,(R u124 Z1430 124),(R u101 Z2310 101),Z3211⟩,⟨⟨Z774,Z4115,Z774,Z774⟩,Z1572,Z2474,Z3530⟩,⟨(R (R Z1022 u82 82) u116 116),Z1843,Z2764,Z3830⟩⟩,⟨⟨⟨Z386,Z3970,Z386,Z386⟩,(R u57 Z1250 57),(R Z2164 u122 122),(R u57 Z2951 57)⟩,⟨⟨Z644,Z4059,Z644,Z644⟩,Z1495,Z2346,(R u64 Z3273 64)⟩,⟨⟨Z806,Z4133,Z806,Z806⟩,Z1598,Z2562,Z3619⟩,⟨(R Z1075 u69 69),Z1905,Z2790,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3898,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1102,(R u101 Z1932 101),Z2795⟩,⟨⟨(R u65 Z424 65),Z3975,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 (R u90 Z1268 90) 121),Z2170,(R u57 Z3011 57)⟩,⟨⟨Z652,Z4065,Z652,Z652⟩,Z1500,Z2359,(R u64 Z3284 64)⟩,⟨⟨(R u1 Z825 1),Z4139,(R u1 Z825 1),(R u1 Z825 1)⟩,Z1604,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3654⟩⟩,⟨⟨⟨Z155,Z3921,Z155,Z155⟩,(R u71 Z1165 71),(R u101 (R u71 Z1999 71) 101),Z2830⟩,⟨⟨(R u90 Z482 90),Z3993,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1349,Z2223,(R (R u124 (R (R Z3100 u116 116) u122 122) 124) u128 128)⟩,⟨⟨Z705,Z4085,Z705,Z705⟩,(R u90 Z1533 90),Z2382,Z3384⟩,⟨⟨Z921,Z4158,Z921,Z921⟩,(R u37 (R u1 Z1672 1) 37),Z2648,Z3716⟩⟩,⟨⟨⟨Z293,Z3940,Z293,Z293⟩,Z1197,(R u57 Z2067 57),Z2888⟩,⟨⟨Z546,Z4013,Z546,Z546⟩,Z1400,(R u124 Z2261 124),(R u121 Z3149 121)⟩,⟨⟨(R u71 Z751 71),(R Z4103 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1555,Z2432,Z3477⟩,⟨Z973,(R (R Z1761 u66 66) u100 100),(R u101 Z2734 101),Z3782⟩⟩,⟨⟨⟨Z334,Z3958,Z334,Z334⟩,Z1225,Z2139,(R u57 Z2926 57)⟩,⟨⟨Z596,Z4048,Z596,Z596⟩,(R u124 (R u90 Z1435 90) 124),(R u101 Z2320 101),Z3257⟩,⟨⟨Z787,Z4120,Z787,Z787⟩,Z1584,(R Z2485 u128 128),Z3575⟩,⟨Z1032,(R u37 (R Z1888 u5 5) 37),Z2771,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3905,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1117,(R u101 Z1937 101),Z2799⟩,⟨⟨Z440,Z3980,Z440,Z440⟩,(R u121 Z1279 121),Z2195,(R u57 Z3015 57)⟩,⟨⟨Z675,Z4069,Z675,Z675⟩,Z1508,Z2367,Z3325⟩,⟨⟨(R u65 Z851 65),Z4143,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u64 Z1613 64),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3663⟩⟩,⟨⟨⟨Z159,Z3925,Z159,Z159⟩,(R u71 Z1172 71),Z2023,Z2839⟩,⟨⟨Z496,Z3998,Z496,Z496⟩,Z1362,Z2228,Z3105⟩,⟨⟨(R u7 Z722 7),Z4089,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u90 Z1537 90),Z2394,Z3397⟩,⟨⟨Z935,Z4164,Z935,Z935⟩,(R u101 (R u65 Z1698 65) 101),Z2654,Z3722⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3945,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1209,(R u57 Z2080 57),(R (R Z2910 u116 116) u128 128)⟩,⟨⟨Z554,Z4035,Z554,Z554⟩,(R u90 Z1422 90),(R Z2271 u100 100),Z3192⟩,⟨⟨Z761,(R Z4107 u100 100),Z761,Z761⟩,Z1559,Z2437,Z3509⟩,⟨Z994,Z1787,(R Z2748 u113 113),Z3789⟩⟩,⟨⟨⟨Z360,Z3963,Z360,Z360⟩,Z1229,Z2144,(R u121 Z2935 121)⟩,⟨⟨Z602,Z4052,Z602,Z602⟩,(R u124 Z1439 124),Z2330,(R Z3261 u128 128)⟩,⟨⟨Z798,Z4124,Z798,Z798⟩,Z1589,(R u57 Z2493 57),Z3589⟩,⟨Z1054,(R u101 Z1892 101),Z2777,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3909,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1127 u82 82),(R u101 Z1941 101),Z2804⟩,⟨⟨Z453,Z3985,Z453,Z453⟩,(R u90 Z1320 90),Z2201,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z688,Z4073,Z688,Z688⟩,Z1516,Z2371,Z3333⟩,⟨⟨Z868,Z4148,Z868,Z868⟩,Z1627,Z2618,Z3689⟩⟩,⟨⟨⟨Z184,Z3930,Z184,Z184⟩,Z1183,Z2034,Z2850⟩,⟨⟨Z503,Z4004,Z503,Z503⟩,Z1366,Z2236,(R u57 Z3123 57)⟩,⟨⟨(R u71 Z736 71),Z4093,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1542,Z2411,Z3436⟩,⟨Z956,Z1724,Z2663,Z3756⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3949,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1215,(R u121 Z2102 121),(R u57 Z2916 57)⟩,⟨⟨Z571,Z4039,Z571,Z571⟩,Z1426,(R u37 Z2291 37),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z771,(R Z4112 u100 100),Z771,Z771⟩,Z1566,Z2463,Z3515⟩,⟨(R (R Z1018 u82 82) u116 116),Z1817,Z2758,Z3816⟩⟩,⟨⟨⟨(R u71 Z368 71),Z3967,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1234,Z2154,(R u121 Z2941 121)⟩,⟨⟨Z629,Z4056,Z629,Z629⟩,Z1470,Z2341,(R u64 Z3267 64)⟩,⟨⟨Z803,Z4130,Z803,Z803⟩,Z1594,Z2541,Z3614⟩,⟨Z1067,(R u101 Z1899 101),Z2784,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3915 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1145 7),(R u37 (R u7 Z1973 7) 37),Z2811⟩,⟨⟨(R u90 Z472 90),Z3989,(R u90 Z472 90),(R u90 Z472 90)⟩,(R (R u90 (R Z1338 u82 82) 90) u122 122),Z2219,(R u121 Z3039 121)⟩,⟨⟨Z701,Z4078,Z701,Z701⟩,Z1529,Z2377,Z3339⟩,⟨⟨Z880,Z4153,Z880,Z880⟩,(R Z1656 u128 128),(R (R Z2642 u113 113) u116 116),Z3710⟩⟩,⟨⟨⟨Z264,Z3936,Z264,Z264⟩,Z1193,Z2057,Z2859⟩,⟨⟨Z540,Z4009,Z540,Z540⟩,Z1391,(R u124 Z2252 124),(R u121 Z3138 121)⟩,⟨⟨(R u71 Z745 71),Z4099,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1546,Z2420,Z3454⟩,⟨Z968,Z1729,(R u37 Z2710 37),Z3775⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3953,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1221,Z2117,(R u57 Z2921 57)⟩,⟨⟨Z587,Z4043,Z587,Z587⟩,(R u90 Z1431 90),(R u101 Z2311 101),(R u64 Z3214 64)⟩,⟨⟨Z775,Z4116,Z775,Z775⟩,Z1580,Z2479,Z3534⟩,⟨Z1023,Z1844,Z2765,Z3833⟩⟩,⟨⟨⟨(R u1 Z389 1),Z3971,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1251 57),(R Z2166 u122 122),(R u57 Z2952 57)⟩,⟨⟨(R Z646 u69 69),Z4060,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1496,Z2347,(R u64 Z3274 64)⟩,⟨⟨Z808,Z4134,Z808,Z808⟩,Z1600,Z2563,Z3620⟩,⟨Z1076,(R u37 Z1908 37),Z2791,Z3885⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
