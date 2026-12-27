import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2483064 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3490133) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 58827831877675) (lf 15435874383) (lf 58827831877675) (lf 58827831877675)) (lf 102762974726248130400632900) (lf 139104396091621)) (node (node (lf 3288473609) (lf 3416479) (lf 3288473609) (lf 3288473609)) (lf 12148170915) (lf 14967087323) (lf 9445818464106941382832)) (node (node (lf 32437673631771) (lf 11275567132) (lf 32437673631771) (lf 32437673631771)) (lf 12953460897) (lf 140202699612319) (lf 17249050875)) (node (node (lf 123705863938201) (lf 17047126142) (lf 123705863938201) (lf 123705863938201)) (lf 1679437) (lf 61029942616135) (lf 3244303))) (node (node (node (lf 4630814725) (lf 3440993) (lf 4630814725) (lf 4630814725)) (node (lf 15906250925) (lf 125358687682646) (lf 15906250925) (lf 15906250925)) (lf 972894631594852500) (lf 62129856897071)) (node (node (lf 14161191059) (lf 1376263) (lf 14161191059) (lf 14161191059)) (lf 1531963) (lf 53332555767837) (lf 2056419)) (node (node (lf 51129505521691) (lf 139648446742556) (lf 51129505521691) (lf 51129505521691)) (lf 55531042054213) (lf 123710025179297) (lf 140204310257855)) (node (node (lf 12013854883) (lf 1597632) (lf 12013854883) (lf 12013854883)) (lf 15906480269) (lf 7047274597) (lf 3391779))) (node (node (node (lf 1122439) (lf 3457383) (lf 1122439) (lf 1122439)) (node (lf 16040468655) (lf 138554572243056) (lf 16040468655) (lf 16040468655)) (lf 9076798002144061571222) (lf 8855513644349823500462)) (node (node (lf 117108525703317) (lf 14362001415) (lf 117108525703317) (lf 117108525703317)) (lf 12953493677) (lf 139103322218701) (lf 139654554501334)) (node (node (lf 2214846487) (lf 16912810108) (lf 2214846487) (lf 2214846487)) (lf 56630687899719) (lf 7181475939) (lf 8658067553)) (node (node (lf 125906229469349) (lf 14228676692) (lf 125906229469349) (lf 125906229469349)) (lf 62127843418129) (lf 7449976939) (lf 3350935))) (node (node (node (lf 112711552868493) (lf 3482023) (lf 112711552868493) (lf 112711552868493)) (lf 106114751766697) (lf 119311441764505) (lf 132507192107185)) (node (node (lf 711652314142883974) (lf 1474712) (lf 711652314142883974) (lf 711652314142883974)) (lf 69823216705583) (lf 53332690001951) (lf 16980599003)) (node (node (lf 12819095703) (lf 138550008840236) (lf 12819095703) (lf 12819095703)) (lf 99135754527527676485861384) (lf 107598678058756990325784612) (lf 3195139)) (node (node (lf 128104447402149) (lf 14227767368) (lf 128104447402149) (lf 128104447402149)) (lf 6107603027) (lf 68726792478765) (lf 3195211)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 1053937981860438178) (lf 16912449615) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 102762974726246480931749908) (lf 139104396091565)) (node (node (lf 10805715081) (lf 3539325) (lf 10805715081) (lf 10805715081)) (lf 837768498751226002) (lf 14967070931) (lf 958547)) (node (node (lf 10404224882845128286226) (lf 12886179868) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 565315) (lf 9371950412022486253726) (lf 16980484317)) (node (node (lf 123705863905425) (lf 12482838586) (lf 123705863905425) (lf 123705863905425)) (lf 6241755205) (lf 13208337187768711561254) (lf 3211543))) (node (node (node (lf 13221568645) (lf 3228003) (lf 13221568645) (lf 13221568645)) (node (lf 8707655931444491223180) (lf 125359358771296) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 12617996333166656897094) (lf 110620845065368920025317422)) (node (node (lf 12013756563) (lf 1474567) (lf 12013756563) (lf 12013756563)) (lf 11585104749883086422042) (lf 68725718556749) (lf 1859763)) (node (node (lf 10478164982626875818004) (lf 1573032) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 46734412128261) (lf 123709890961569) (lf 9445881521099733975230)) (node (node (lf 1351717) (lf 14228652116) (lf 1351717) (lf 1351717)) (lf 778319) (lf 7047274569) (lf 3309863))) (node (node (node (lf 1122313) (lf 3441003) (lf 1122313) (lf 1122313)) (lf 12819226791) (lf 1777753) (lf 62129856946281)) (node (node (lf 117110136348821) (lf 15301640199) (lf 117110136348821) (lf 117110136348821)) (lf 16980123821) (lf 121510330736797) (lf 2056315)) (node (node (lf 6375596059) (lf 12886310956) (lf 6375596059) (lf 6375596059)) (lf 963883583311200390) (lf 106993846205060452603936802) (lf 141304359002337)) (node (node (lf 125906229436549) (lf 15033983072) (lf 125906229436549) (lf 125906229436549)) (lf 62128917192721) (lf 109412288176133265261609002) (lf 3227973))) (node (node (node (lf 647185) (lf 3506547) (lf 647185) (lf 647185)) (lf 106114751733905) (lf 119311374647448) (lf 132507191877809)) (node (node (lf 84122774184073) (lf 1597592) (lf 84122774184073) (lf 84122774184073)) (lf 106115691405487) (lf 69825364418591) (lf 17114816699)) (node (node (lf 1318945) (lf 1474627) (lf 1318945) (lf 1318945)) (lf 876623) (lf 130307766132901) (lf 3326211)) (node (node (lf 97318121808009) (lf 15435874376) (lf 97318121808009) (lf 97318121808009)) (lf 102157552558725185994768402) (lf 68727060930605) (lf 3440973)))) (node (node (node (node (lf 1597587) (lf 3211615) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 117661971955796) (lf 26941055131685) (lf 26941055131685)) (lf 121510330785941) (lf 130307497500845)) (node (node (lf 14027071633) (lf 3441023) (lf 14027071633) (lf 14027071633)) (lf 99517749035156) (lf 53332555817045) (lf 811091)) (node (node (lf 120409073901723) (lf 13892812828) (lf 120409073901723) (lf 120409073901723)) (lf 1614019) (lf 106390194929471084095537232) (lf 14093889002893577404510)) (node (node (lf 8265006124671624773776) (lf 117660227125306) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 14027432133) (lf 9076870068535266394310) (lf 3195163))) (node (node (node (lf 11074183301) (lf 3391845) (lf 11074183301) (lf 11074183301)) (node (lf 3154468903) (lf 139653010145376) (lf 3154468903) (lf 3154468903)) (lf 12617996332616565440534) (lf 140203907735787)) (node (node (lf 46731190509573) (lf 1572999) (lf 46731190509573) (lf 46731190509573)) (lf 12953542837) (lf 123709890978005) (lf 958565)) (node (node (lf 10805813397) (lf 1376335) (lf 10805813397) (lf 10805813397)) (lf 125908377247941) (lf 9445746397716005191888) (lf 2105473)) (node (node (lf 99517145063587) (lf 15436611686) (lf 99517145063587) (lf 99517145063587)) (lf 1827023) (lf 7584161865) (lf 3522861))) (node (node (node (lf 92919001325701) (lf 3260783) (lf 92919001325701) (lf 92919001325701)) (lf 62125695688749) (lf 53332287348809) (lf 111225898279995991999184976)) (node (node (lf 7822230220957683957892) (lf 16107044871) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16980025501) (lf 9298167940976811278492) (lf 8389615675)) (node (node (lf 86441664369572614550798358) (lf 11543371820) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 48933166964805) (lf 15772475619) (lf 141304358772929)) (node (node (lf 6912598055) (lf 15436636262) (lf 6912598055) (lf 6912598055)) (lf 123709085556881) (lf 15906726059) (lf 3293511))) (node (node (node (lf 1187975) (lf 3424633) (lf 1187975) (lf 1187975)) (lf 7084346957107568115856) (lf 6376104027) (lf 141303419347153)) (node (node (lf 119307817394325) (lf 14228324436) (lf 119307817394325) (lf 119307817394325)) (lf 140200686117023) (lf 123710025195735) (lf 70926889607261)) (node (node (lf 1297089471455674384) (lf 1695924) (lf 1297089471455674384) (lf 1297089471455674384)) (lf 1794253) (lf 1062977070778040484) (lf 3490053)) (node (node (lf 792726454291169416) (lf 14227767375) (lf 792726454291169416) (lf 792726454291169416)) (lf 14698602707) (lf 59930162339885) (lf 3211601)))) (node (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (node (lf 11068532859376786292748) (lf 131955623329876) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 119311307415701) (lf 1957999)) (node (node (lf 1812111379) (lf 1245191) (lf 1812111379) (lf 1812111379)) (lf 516119) (lf 51133398294557) (lf 2056439)) (node (node (lf 981886983952621714) (lf 125354795368476) (lf 981886983952621714) (lf 981886983952621714)) (lf 1613893) (lf 123710025212121) (lf 140204578824415)) (node (node (lf 11208532131) (lf 131953878499386) (lf 11208532131) (lf 11208532131)) (lf 15906480325) (lf 9076870068535266164902) (lf 3440927))) (node (node (node (lf 73735) (lf 3539301) (lf 73735) (lf 73735)) (node (lf 7449600047) (lf 139653278580836) (lf 7449600047) (lf 7449600047)) (lf 119311441649815) (lf 140203907735727)) (node (node (lf 117108525670547) (lf 1105999) (lf 117108525670547) (lf 117108525670547)) (lf 12550840493) (lf 121510733455517) (lf 7852564565)) (node (node (lf 14832345237) (lf 15033761888) (lf 14832345237) (lf 14832345237)) (lf 1026932878448541828) (lf 9445746397715736690848) (lf 8658083953)) (node (node (lf 99517413531813) (lf 589891) (lf 99517413531813) (lf 99517413531813)) (lf 62127843418185) (lf 132506789388457) (lf 3522871))) (node (node (node (lf 24740957921293) (lf 3375473) (lf 24740957921293) (lf 24740957921293)) (lf 132503030849709) (lf 6510288981) (lf 111225898279994892218925104)) (node (node (lf 10256777031044682629126) (lf 17046757502) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1564735) (lf 53332690034775) (lf 8255266875)) (node (node (lf 14966595743) (lf 123156845821996) (lf 14966595743) (lf 14966595743)) (lf 57729796874309) (lf 57731139264581) (lf 141303419248833)) (node (node (lf 127005338443943) (lf 16913031292) (lf 127005338443943) (lf 127005338443943)) (lf 1008921229322190992) (lf 68727060930667) (lf 3424585))) (node (node (node (lf 1433735) (lf 3187075) (lf 1433735) (lf 1433735)) (lf 417811) (lf 8255168603) (lf 9445818464107210014928)) (node (node (lf 972861642219094152) (lf 15436284006) (lf 972861642219094152) (lf 972861642219094152)) (lf 1144019321196232862) (lf 123710025162911) (lf 14020102025499227619420)) (node (node (lf 123705863954585) (lf 15302295652) (lf 123705863954585) (lf 123705863954585)) (lf 1794243) (lf 1062977070777794724) (lf 3178761)) (node (node (lf 1044931881915941000) (lf 15033172047) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 1744981) (lf 139104396091627) (lf 3375445))))) (node (node (node (node (node (lf 1106053) (lf 3539285) (lf 1106053) (lf 1106053)) (node (lf 10994736874783114616866) (lf 15436734566) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 102762089264516544363790356) (lf 132507057823949)) (node (node (lf 5435957257) (lf 3441021) (lf 5435957257) (lf 5435957257)) (lf 12148170899) (lf 14832853203) (lf 9445818463007429755056)) (node (node (lf 32437539397651) (lf 94568469331996) (lf 32437539397651) (lf 32437539397651)) (lf 17248559281) (lf 140202699579551) (lf 16980599021)) (node (node (lf 123705863938193) (lf 12886425658) (lf 123705863938193) (lf 123705863938193)) (lf 5436448837) (lf 61029942616103) (lf 3260687))) (node (node (node (lf 78582687194285503361908741) (lf 3490145) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 11611185293) (lf 126458199326806) (lf 11611185293) (lf 11611185293)) (lf 990909030104334484) (lf 69826572574767)) (node (node (lf 10403111059) (lf 1376391) (lf 10403111059) (lf 10403111059)) (lf 34638576050203) (lf 68725987057741) (lf 2056403)) (node (node (lf 15944730714125) (lf 11544100908) (lf 15944730714125) (lf 15944730714125)) (lf 46734143692805) (lf 123710025113761) (lf 140203773386943)) (node (node (lf 15235080355) (lf 1572936) (lf 15235080355) (lf 15235080355)) (lf 8707854109071898083468) (lf 57731273498697) (lf 3522851))) (node (node (node (lf 1237127) (lf 3506535) (lf 1237127) (lf 1237127)) (node (lf 11745452199) (lf 139654083887216) (lf 11745452199) (lf 11745452199)) (lf 9076770979996205891734) (lf 9372026984762365821102)) (node (node (lf 99516071190661) (lf 14362402902) (lf 99516071190661) (lf 99516071190661)) (lf 12953493661) (lf 123709890863261) (lf 958569)) (node (node (lf 4228128799) (lf 17047027838) (lf 4228128799) (lf 4228128799)) (lf 98530627489893313900199942) (lf 6778806307) (lf 70926889525345)) (node (node (lf 125905424130181) (lf 14362001475) (lf 125905424130181) (lf 125905424130181)) (lf 62128917192777) (lf 7315742763) (lf 3547567))) (node (node (node (lf 774704907479523460) (lf 3359091) (lf 774704907479523460) (lf 774704907479523460)) (lf 97318390276241) (lf 123709622509721) (lf 132507192074449)) (node (node (lf 963857191877664902) (lf 12483493946) (lf 963857191877664902) (lf 963857191877664902)) (lf 69823216705567) (lf 69825498701855) (lf 16980598971)) (node (node (lf 14966579351) (lf 139649520484396) (lf 14966579351) (lf 14966579351)) (lf 647245) (lf 107598678076773038304034852) (lf 3227907)) (node (node (lf 97318121824393) (lf 14362001480) (lf 97318121824393) (lf 97318121824393)) (lf 5704933395) (lf 68727060930661) (lf 3244363)))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 1204359) (lf 1204359)) (node (lf 1053944579064430763) (lf 16913129596) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 102762974726248130400518164) (lf 132507057627309)) (node (node (lf 11879456905) (lf 3359103) (lf 11879456905) (lf 11879456905)) (lf 12148170917) (lf 14967070875) (lf 1007715)) (node (node (lf 10404368998033204142098) (lf 13087506460) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 581699) (lf 1843297) (lf 1153060609606910172)) (node (node (lf 123708011454617) (lf 12482895930) (lf 123708011454617) (lf 123708011454617)) (lf 7315497029) (lf 13208364209916567142438) (lf 3227927))) (node (node (node (lf 10000375941) (lf 3309923) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 126458870415456) (lf 1433647) (lf 1433647)) (lf 12617996333166656897046) (lf 110621361578709332567638062)) (node (node (lf 7748434236364146507923) (lf 1474695) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819325099) (lf 51132995575837) (lf 1728691)) (node (node (lf 10478164980977407000588) (lf 1376323) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 97926090784102505085681668) (lf 141302345474257) (lf 9445881521099197104318)) (node (node (lf 55528357404707) (lf 14362869846) (lf 55528357404707) (lf 55528357404707)) (lf 909391) (lf 7584161893) (lf 3326247))) (node (node (node (lf 40133315338245) (lf 3309933) (lf 40133315338245) (lf 40133315338245)) (lf 16040452263) (lf 53332287348821) (lf 62129856946257)) (node (node (lf 117110136283269) (lf 15301927012) (lf 117110136283269) (lf 117110136283269)) (lf 16980123805) (lf 139103053717661) (lf 8523849851)) (node (node (lf 4228112407) (lf 11543273516) (lf 4228112407) (lf 4228112407)) (lf 1035941177349128326) (lf 15504023779) (lf 141304359002305)) (node (node (lf 8412526040113556504708) (lf 15301640259) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 101553901283135817486237712) (lf 16040960235) (lf 3162439))) (node (node (node (lf 647199) (lf 3252619) (lf 647199) (lf 647199)) (lf 132504104607913) (lf 123159866687640) (lf 141303419347177)) (node (node (lf 88520954929289) (lf 1245256) (lf 88520954929289) (lf 88520954929289)) (lf 106115691405471) (lf 105784551419033653416149022) (lf 16846250171)) (node (node (lf 53328528793629) (lf 1597620) (lf 53328528793629) (lf 53328528793629)) (lf 12175328519692063703106) (lf 128108474179749) (lf 3350935)) (node (node (lf 128104984289445) (lf 16107044936) (lf 128104984289445) (lf 128104984289445)) (lf 14430150867) (lf 62129722466349) (lf 3457357)))) (node (node (node (node (lf 1597603) (lf 3244383) (lf 1597603) (lf 1597603)) (node (lf 59926403964965) (lf 123159530176596) (lf 59926403964965) (lf 59926403964965)) (lf 117112149942421) (lf 8855504637150434525356)) (node (node (lf 14027202705) (lf 3473791) (lf 14027202705) (lf 14027202705)) (lf 516147) (lf 68725987057755) (lf 811059)) (node (node (lf 120409073868947) (lf 116558702215196) (lf 120409073868947) (lf 120409073868947)) (lf 1630403) (lf 106390194929471084095537184) (lf 14093889002893577404478)) (node (node (lf 1335331) (lf 123157785346106) (lf 1335331) (lf 1335331)) (lf 14832771277) (lf 9076870068535266394278) (lf 3244315))) (node (node (node (lf 13221666949) (lf 3424613) (lf 13221666949) (lf 13221666949)) (node (lf 7449468971) (lf 126459138850916) (lf 7449468971) (lf 7449468971)) (lf 119311441748167) (lf 132507192090799)) (node (node (lf 86321931657363) (lf 1597575) (lf 86321931657363) (lf 86321931657363)) (lf 12953542829) (lf 139103322218715) (lf 958549)) (node (node (lf 14832378013) (lf 1695912) (lf 14832378013) (lf 14832378013)) (lf 125907840311429) (lf 8302034753247350751392) (lf 8658083965)) (node (node (lf 125905424130211) (lf 16107700336) (lf 125905424130211) (lf 125905424130211)) (lf 1958095) (lf 132506789404901) (lf 3309873))) (node (node (node (lf 92919001391241) (lf 3285391) (lf 92919001391241) (lf 92919001391241)) (lf 62125695672337) (lf 6510288983) (lf 111225898279995991999184944)) (node (node (lf 1237015) (lf 16107233392) (lf 1237015) (lf 1237015)) (lf 864793395117523100) (lf 9298154428528259072156) (lf 8523833451)) (node (node (lf 10805829787) (lf 13892943916) (lf 10805829787) (lf 10805829787)) (lf 48933703852103) (lf 15504007331) (lf 141304224686305)) (node (node (lf 10847144907794593103878) (lf 16107044931) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 132505178579089) (lf 16040943787) (lf 3342663))) (node (node (node (lf 1302673) (lf 3449251) (lf 1302673) (lf 1302673)) (lf 8855301943827497320592) (lf 6241869907) (lf 141303419347121)) (node (node (lf 119307280490633) (lf 14362542166) (lf 119307280490633) (lf 119307280490633)) (lf 140200551866543) (lf 140202833862875) (lf 70926889492573)) (node (node (lf 88521357631641) (lf 14228553812) (lf 88521357631641) (lf 88521357631641)) (lf 1925325) (lf 8707908163813707907236) (lf 3514795)) (node (node (lf 1044931881915957412) (lf 14228774996) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 14430134419) (lf 68726792233005) (lf 3342673)))) (node (node (node (node (lf 4630585349) (lf 3342687) (lf 4630585349) (lf 4630585349)) (node (lf 11068532857727317475340) (lf 138552693194836) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 121510330671253) (lf 62129856929895)) (node (node (lf 1812127763) (lf 1245319) (lf 1812127763) (lf 1812127763)) (lf 319511) (lf 68725718605853) (lf 2023651)) (node (node (lf 1286173) (lf 126454307012636) (lf 1286173) (lf 1286173)) (lf 46734412161093) (lf 123710025212113) (lf 140204578824383)) (node (node (lf 11476967587) (lf 138550948364346) (lf 11476967587) (lf 11476967587)) (lf 13758931085) (lf 9076870067985174806694) (lf 3178785))) (node (node (node (lf 188423) (lf 3359079) (lf 188423) (lf 188423)) (node (lf 11879702699) (lf 131956831289446) (lf 11879702699) (lf 11879702699)) (lf 122609976533143) (lf 140203773485287)) (node (node (lf 117110136283283) (lf 1695879) (lf 117110136283283) (lf 117110136283283)) (lf 12550840477) (lf 123709890928845) (lf 17114783975)) (node (node (lf 14832345229) (lf 15302197348) (lf 14832345229) (lf 14832345229)) (lf 1026937276495052932) (lf 9445746396616225063072) (lf 8658083937)) (node (node (lf 95119098552453) (lf 1597512) (lf 95119098552453) (lf 95119098552453)) (lf 44535388905489) (lf 131957033582820) (lf 3359035))) (node (node (node (lf 24740957888517) (lf 3408241) (lf 24740957888517) (lf 24740957888517)) (lf 106114751783081) (lf 5973385289) (lf 132507192107241)) (node (node (lf 87421443301523) (lf 10470227996) (lf 87421443301523) (lf 87421443301523)) (lf 4228341807) (lf 69825498701915) (lf 8255135803)) (node (node (lf 10671579287) (lf 125355869110316) (lf 10671579287) (lf 10671579287)) (lf 99135754527527676485877828) (lf 107598678076773038304280644) (lf 1157564759124345056)) (node (node (lf 783718705347707014) (lf 17047249022) (lf 783718705347707014) (lf 783718705347707014)) (lf 1080978823360118928) (lf 62129722712109) (lf 3457353))) (node (node (node (lf 1433759) (lf 3219847) (lf 1433759) (lf 1433759)) (lf 3959840803) (lf 6376087579) (lf 9445818464107210014896)) (node (node (lf 972865490711134344) (lf 16107372656) (lf 972865490711134344) (lf 972865490711134344)) (lf 12953575601) (lf 140202833862815) (lf 14020102025499227553884)) (node (node (lf 123708011454623) (lf 15436513382) (lf 123708011454623) (lf 123708011454623)) (lf 1925315) (lf 1892455) (lf 3227913)) (node (node (lf 1400875) (lf 15034081376) (lf 1400875) (lf 1400875)) (lf 48933972369477) (lf 132507057873069) (lf 3391829))))) (node (node (node (node (node (lf 1204357) (lf 3359063) (lf 1204357) (lf 1204357)) (node (lf 129204361715875) (lf 16107044943) (lf 129204361715875) (lf 129204361715875)) (lf 102762974726248130400632852) (lf 132507057823917)) (node (node (lf 5436088337) (lf 3473789) (lf 5436088337) (lf 5436088337)) (lf 12550824099) (lf 16846135515) (lf 1007733)) (node (node (lf 50029725442067) (lf 12080873500) (lf 50029725442067) (lf 50029725442067)) (lf 17248559265) (lf 8265145767599913156766) (lf 17249050861)) (node (node (lf 123708011454621) (lf 12482797626) (lf 123708011454621) (lf 123708011454621)) (lf 6241787981) (lf 13208364209916567371846) (lf 3293455))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (node (lf 15906218149) (lf 131955757547606) (lf 15906218149) (lf 15906218149)) (lf 990910679573102740) (lf 69826438324327)) (node (node (lf 12013723795) (lf 11543085063) (lf 12013723795) (lf 12013723795)) (lf 11585104751532957909034) (lf 53332555702301) (lf 2056371)) (node (node (lf 51129237069837) (lf 1474728) (lf 51129237069837) (lf 51129237069837)) (lf 55530236715013) (lf 123709890961617) (lf 9445881521099734106334)) (node (node (lf 12013887651) (lf 1572943) (lf 12013887651) (lf 12013887651)) (lf 663631) (lf 7584161895) (lf 3211559))) (node (node (node (lf 1368199) (lf 3539303) (lf 1368199) (lf 1368199)) (node (lf 12819226795) (lf 139654889193596) (lf 12819226795) (lf 12819226795)) (lf 9076798002144061472918) (lf 9372022478413690945710)) (node (node (lf 117108257235077) (lf 15033171975) (lf 117108257235077) (lf 117108257235077)) (lf 16980123829) (lf 139103322218653) (lf 1056857)) (node (node (lf 6375612447) (lf 12081004588) (lf 6375612447) (lf 6375612447)) (lf 98531217785703672605851654) (lf 7181492323) (lf 8657969249)) (node (node (lf 99517413499013) (lf 14362894422) (lf 99517413499013) (lf 99517413499013)) (lf 53331750363153) (lf 7449960547) (lf 3178821))) (node (node (node (lf 918828892453732493) (lf 3391859) (lf 918828892453732493) (lf 918828892453732493)) (lf 132503030833321) (lf 123709622493337) (lf 132507192074417)) (node (node (lf 963857191810515078) (lf 1573016) (lf 963857191810515078) (lf 963857191810515078)) (lf 8523341871) (lf 69825364451415) (lf 17114816747)) (node (node (lf 14966841503) (lf 12483723322) (lf 14966841503) (lf 14966841503)) (lf 745549) (lf 130307497681093) (lf 3252619)) (node (node (lf 128104984289447) (lf 15033172040) (lf 128104984289447) (lf 128104984289447)) (lf 6107619411) (lf 62129722662957) (lf 3293515)))) (node (node (node (node (lf 1335431) (lf 3359067) (lf 1335431) (lf 1335431)) (node (lf 1053944579064422562) (lf 17046683727) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 121510599237843) (lf 139104127590605)) (node (node (lf 14026940553) (lf 3383707) (lf 14026940553) (lf 14026940553)) (lf 12148170901) (lf 9224371956933029675162) (lf 1007699)) (node (node (lf 102815008776339) (lf 10469572636) (lf 102815008776339) (lf 102815008776339)) (lf 680003) (lf 53332690018337) (lf 2089087)) (node (node (lf 123708011454609) (lf 13893058618) (lf 123708011454609) (lf 123708011454609)) (lf 7315628109) (lf 131407277777063) (lf 3277079))) (node (node (node (lf 11074117765) (lf 3342691) (lf 11074117765) (lf 11074117765)) (node (lf 4228259887) (lf 131956428636256) (lf 4228259887) (lf 4228259887)) (lf 12617969311018801217558) (lf 110621361574202983892762670)) (node (node (lf 1220629) (lf 12483354682) (lf 1220629) (lf 1220629)) (lf 16845856939) (lf 68725718556701) (lf 1126035161941164210)) (node (node (lf 10478164982626875768844) (lf 1597608) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 97926681079912863791333380) (lf 123709890896033) (lf 9445881518900173848766)) (node (node (lf 55528357404677) (lf 15033958496) (lf 55528357404677) (lf 55528357404677)) (lf 1712335) (lf 62129454227529) (lf 3195179))) (node (node (node (lf 1188959098322862084) (lf 3211631) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 16040583343) (lf 48934106603593) (lf 62129856913457)) (node (node (lf 6641530511650192507012) (lf 15435874311) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12148121757) (lf 8265136760400524181660) (lf 8389615723)) (node (node (lf 6375596055) (lf 13087637548) (lf 6375596055) (lf 6375596055)) (lf 8486466157489704943750) (lf 15772459235) (lf 141304358904033)) (node (node (lf 1368103) (lf 15302418532) (lf 1368103) (lf 1368103)) (lf 101553901350691461298487312) (lf 15906726115) (lf 3211591))) (node (node (node (lf 647215) (lf 3375481) (lf 647215) (lf 647215)) (lf 132503030800529) (lf 123159866671256) (lf 132507057856721)) (node (node (lf 119307280507017) (lf 1245263) (lf 119307280507017) (lf 119307280507017)) (lf 140200686117051) (lf 105785658228184424664121374) (lf 16846119099)) (node (node (lf 53328528777233) (lf 1474632) (lf 53328528777233) (lf 53328528777233)) (lf 1695949) (lf 130307497435301) (lf 3416479)) (node (node (lf 128104447385737) (lf 16912449608) (lf 128104447385737) (lf 128104447385737)) (lf 14698586323) (lf 68726792429645) (lf 3490125)))) (node (node (node (node (lf 873787397950718084) (lf 3277151) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 59926403915789) (lf 125358553464916) (lf 59926403915789) (lf 59926403915789)) (lf 121510599237829) (lf 9298240007368015970476)) (node (node (lf 7674638256168252833928) (lf 3506559) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 417815) (lf 53332555816989) (lf 679987)) (node (node (lf 837756402579759250) (lf 117658213859356) (lf 837756402579759250) (lf 837756402579759250)) (lf 1728707) (lf 106390194929471083827036192) (lf 14093889002893577273406)) (node (node (lf 2886000675) (lf 125356808634426) (lf 2886000675) (lf 2886000675)) (lf 15906513101) (lf 8781695141208057757862) (lf 3326235))) (node (node (node (lf 13221798021) (lf 3457381) (lf 13221798021) (lf 13221798021)) (node (lf 4228243495) (lf 131956697071716) (lf 4228243495) (lf 4228243495)) (lf 122610110881991) (lf 140203907735783)) (node (node (lf 99516071190675) (lf 589831) (lf 99516071190675) (lf 99516071190675)) (lf 12953542813) (lf 123709890977949) (lf 8389566565)) (node (node (lf 10537312397) (lf 14228455508) (lf 10537312397) (lf 10537312397)) (lf 125908377182341) (lf 9445746397716005191840) (lf 70927023841393)) (node (node (lf 99517413499043) (lf 16913006716) (lf 99517413499043) (lf 99517413499043)) (lf 1712209) (lf 128108608659625) (lf 3359031))) (node (node (node (lf 684626317392527492) (lf 3309935) (lf 684626317392527492) (lf 684626317392527492)) (lf 1369155862660497424) (lf 5973401673) (lf 111225344864161882050265136)) (node (node (lf 5838659603) (lf 16912449543) (lf 5838659603) (lf 5838659603)) (lf 1135012671697289372) (lf 9298167940976408625308) (lf 8523833435)) (node (node (lf 10805829783) (lf 116559775957036) (lf 10805829783) (lf 10805829783)) (lf 57729796874311) (lf 15772442787) (lf 141304224686273)) (node (node (lf 96218610196643) (lf 16107724912) (lf 96218610196643) (lf 96218610196643)) (lf 132506252353681) (lf 9224444023324234498218) (lf 3375433))) (node (node (node (lf 1433745) (lf 3473785) (lf 1433745) (lf 1433745)) (lf 1466419) (lf 8255152219) (lf 132507057660081)) (node (node (lf 720660063086346376) (lf 15033630816) (lf 720660063086346376) (lf 720660063086346376)) (lf 140200551866527) (lf 123710025195679) (lf 114852675792889672658419804)) (node (node (lf 123705863954589) (lf 14362771542) (lf 123705863954589) (lf 123705863954589)) (lf 1794255) (lf 1044961022799544484) (lf 3547567)) (node (node (lf 1044928033423917192) (lf 14362001487) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 14698569875) (lf 110016382146554406048989228) (lf 3195219)))) (node (node (node (node (lf 2483200005) (lf 3375457) (lf 2483200005) (lf 2483200005)) (node (lf 11068532859376786243596) (lf 139652204838996) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 990910679573217476) (lf 69826572574827)) (node (node (lf 5570256915) (lf 10469212167) (lf 5570256915) (lf 5570256915)) (lf 4228177943) (lf 53332555767885) (lf 2023635)) (node (node (lf 18143888236565) (lf 131951865233436) (lf 18143888236565) (lf 18143888236565)) (lf 55530505183301) (lf 123710025212065) (lf 140204578693311)) (node (node (lf 12013838499) (lf 139650460008506) (lf 12013838499) (lf 12013838499)) (lf 15906611405) (lf 1908841) (lf 3277089))) (node (node (node (lf 319495) (lf 3408231) (lf 319495) (lf 319495)) (node (lf 11879702695) (lf 138553901154406) (lf 11879702695) (lf 11879702695)) (lf 9076798002144061571270) (lf 140203773485231)) (node (node (lf 86321931657349) (lf 14227767303) (lf 86321931657349) (lf 86321931657349)) (lf 16980074677) (lf 139103322218709) (lf 17114783959)) (node (node (lf 8117288054694580748428) (lf 15436415078) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 8412670172895966150788) (lf 1859683) (lf 70927023743073)) (node (node (lf 125905692598437) (lf 1597519) (lf 125905692598437) (lf 125905692598437)) (lf 62128917192781) (lf 128108541542568) (lf 3440955))) (node (node (node (lf 42334217805837) (lf 3441009) (lf 42334217805837) (lf 42334217805837)) (lf 132503030849705) (lf 6510288969) (lf 141303419363565)) (node (node (lf 118207768879251) (lf 1376408) (lf 118207768879251) (lf 118207768879251)) (lf 4228341791) (lf 53332690034719) (lf 17114833147)) (node (node (lf 12819095707) (lf 126455380754476) (lf 12819095707) (lf 12819095707)) (lf 99135754527523827993837576) (lf 107598678076773038304280612) (lf 1157564758318907584)) (node (node (lf 1035923583015338118) (lf 647240) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1728595) (lf 68726792478821) (lf 3490121))) (node (node (node (lf 927837191354318982) (lf 3375485) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959840787) (lf 6107586587) (lf 8892402629997261095088)) (node (node (lf 972865490711117960) (lf 16912679036) (lf 972865490711117960) (lf 972865490711117960)) (lf 12953575585) (lf 140202699612375) (lf 14020088513050675347548)) (node (node (lf 88521223381137) (lf 16107602032) (lf 88521223381137) (lf 88521223381137)) (lf 1925339) (lf 61029942616163) (lf 3162383)) (node (node (lf 32438747504683) (lf 15301640271) (lf 32438747504683) (lf 32438747504683)) (lf 51132995625029) (lf 139104127639781) (lf 3424597))))) (node (node (node (node (node (lf 1335429) (lf 3408215) (lf 1335429) (lf 1335429)) (node (lf 837765199746654370) (lf 16107823216) (lf 837765199746654370) (lf 837765199746654370)) (lf 102762974708232082422267924) (lf 139104396091597)) (node (node (lf 5436219409) (lf 3506557) (lf 5436219409) (lf 5436219409)) (lf 12550824083) (lf 14832853147) (lf 958563)) (node (node (lf 50031738724379) (lf 102265050841116) (lf 50031738724379) (lf 50031738724379)) (lf 1153027620231053472) (lf 9371954918371161129118) (lf 17249050845)) (node (node (lf 106113677861009) (lf 13087752250) (lf 106113677861009) (lf 106113677861009)) (lf 7315529805) (lf 13208364209916567371814) (lf 3326223))) (node (node (node (lf 11074084997) (lf 3195235) (lf 11074084997) (lf 11074084997)) (node (lf 15906218125) (lf 138552827412566) (lf 15906218125) (lf 15906218125)) (lf 1761367) (lf 69826438291503)) (node (node (lf 14161207443) (lf 11543830572) (lf 14161207443) (lf 14161207443)) (lf 11585104751532957909018) (lf 68725987057693) (lf 1859795)) (node (node (lf 51129237020685) (lf 12483625018) (lf 51129237020685) (lf 51129237020685)) (lf 55531042086981) (lf 141302345474265) (lf 9445881521099734106302)) (node (node (lf 8338730055520019054755) (lf 1695936) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 647239) (lf 62129454243913) (lf 3227943))) (node (node (node (lf 1630343) (lf 3359083) (lf 1630343) (lf 1630343)) (lf 16040452267) (lf 9076798001593970114710) (lf 1974385)) (node (node (lf 117110136316053) (lf 15033491552) (lf 117110136316053) (lf 117110136316053)) (lf 12953428125) (lf 139103053717709) (lf 1693423836420964440)) (node (node (lf 2080595991) (lf 102266124582956) (lf 2080595991) (lf 2080595991)) (lf 98531217821735768159698950) (lf 6913024035) (lf 141304359002353)) (node (node (lf 125906229502117) (lf 15033172035) (lf 125906229502117) (lf 125906229502117)) (lf 62127843385361) (lf 7449960491) (lf 3195205))) (node (node (node (lf 918828892453707908) (lf 3424627) (lf 918828892453707908) (lf 918828892453707908)) (lf 132503030833297) (lf 123159866687700) (lf 141303419363537)) (node (node (lf 88520954929301) (lf 1245251) (lf 88520954929301) (lf 88520954929301)) (lf 8523341855) (lf 69825364451359) (lf 17114816731)) (node (node (lf 8191210140627843104918) (lf 1573044) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 745551) (lf 130307766132933) (lf 3293443)) (node (node (lf 128104447402121) (lf 15301640264) (lf 128104447402121) (lf 128104447402121)) (lf 5839151123) (lf 68727060930637) (lf 3342667)))) (node (node (node (node (lf 1335443) (lf 3490139) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 17047347326) (lf 1417261) (lf 1417261)) (lf 119311307530437) (lf 139104127590573)) (node (node (lf 11879587985) (lf 3408255) (lf 11879587985) (lf 11879587985)) (lf 12148056213) (lf 1810525) (lf 1007667)) (node (node (lf 120407194820755) (lf 10469629980) (lf 120407194820755) (lf 120407194820755)) (lf 811075) (lf 70925010329681) (lf 69826438225983)) (node (node (lf 7084274890716363292816) (lf 116560715481146) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 100344827939109294114897932) (lf 128108608413863) (lf 3326231))) (node (node (node (lf 13221601413) (lf 3375461) (lf 13221601413) (lf 13221601413)) (node (lf 7449485359) (lf 138553498501216) (lf 7449485359) (lf 7449485359)) (lf 12617996333166656798742) (lf 132507192090855)) (node (node (lf 46731190509587) (lf 1572871) (lf 46731190509587) (lf 46731190509587)) (lf 9224227823600260169882) (lf 68725718491165) (lf 1024117)) (node (node (lf 14832345243) (lf 1376328) (lf 14832345243) (lf 14832345243)) (lf 97926681115943859833552900) (lf 141302345474209) (lf 9408965512754617893054)) (node (node (lf 95119098552483) (lf 15302393956) (lf 95119098552483) (lf 95119098552483)) (lf 1695943) (lf 7047258185) (lf 3326251))) (node (node (node (lf 92918464454789) (lf 3244399) (lf 92918464454789) (lf 92918464454789)) (lf 1450033) (lf 5973401685) (lf 70926084202577)) (node (node (lf 7822122132367603810436) (lf 15436144742) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16980025517) (lf 9298167940976811344028) (lf 8389615707)) (node (node (lf 6375858207) (lf 11543314476) (lf 6375858207) (lf 6375858207)) (lf 44535120453701) (lf 15369789603) (lf 141304358904001)) (node (node (lf 6912532515) (lf 15435874371) (lf 6912532515) (lf 6912532515)) (lf 132506252353741) (lf 16846266603) (lf 3227975))) (node (node (node (lf 9961593105864873607174) (lf 3408249) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132504104607889) (lf 1794139) (lf 132507057856689)) (node (node (lf 88520954912905) (lf 1695896) (lf 88520954912905) (lf 88520954912905)) (lf 140200686117039) (lf 105785658223678075989245982) (lf 2072701)) (node (node (lf 1297054836638056464) (lf 1474639) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 1679555) (lf 1062977070778040516) (lf 3449251)) (node (node (lf 128104984289417) (lf 17046683720) (lf 128104984289417) (lf 128104984289417)) (lf 14295916691) (lf 68726792429613) (lf 3178833)))) (node (node (node (node (lf 1089541) (lf 3293535) (lf 1089541) (lf 1089541)) (node (lf 11068532859376786292772) (lf 126458065109076) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 121510599237781) (lf 9298226494919463764140)) (node (node (lf 1204243) (lf 3539327) (lf 1204243) (lf 1204243)) (lf 516135) (lf 68725718605909) (lf 13651140117477859147826)) (node (node (lf 981886983952629915) (lf 123155772080156) (lf 981886983952629915) (lf 981886983952629915)) (lf 1859779) (lf 106390194929469984315408416) (lf 14093889002892771967038)) (node (node (lf 87650737709102135901454371) (lf 126456320278586) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 14832738501) (lf 9076843046387410583718) (lf 3522845))) (node (node (node (lf 7231862348606289805445) (lf 3506533) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449468967) (lf 138553766936676) (lf 7449468967) (lf 7449468967)) (lf 122610110881943) (lf 132507192058031)) (node (node (lf 117108257235091) (lf 1105992) (lf 117108257235091) (lf 117108257235091)) (lf 16980123835) (lf 139103053766869) (lf 8389566549)) (node (node (lf 121506572181645) (lf 14362673238) (lf 121506572181645) (lf 121506572181645)) (lf 954875284410613892) (lf 9445746397716005126304) (lf 70927023841377)) (node (node (lf 125906229436579) (lf 17047224446) (lf 125906229436579) (lf 125906229436579)) (lf 53331750395977) (lf 132506789404841) (lf 3408183))) (node (node (node (lf 756683911430455428) (lf 3342703) (lf 756683911430455428) (lf 756683911430455428)) (lf 97318524526761) (lf 53332287332425) (lf 111225898279995991730552880)) (node (node (lf 5838725143) (lf 16912539772) (lf 5838725143) (lf 5838725143)) (lf 1135009372759752860) (lf 1826911) (lf 8523833403)) (node (node (lf 12819112095) (lf 117659287601196) (lf 12819112095) (lf 12819112095)) (lf 48933703852101) (lf 1876069) (lf 141304224555201)) (node (node (lf 127004935774371) (lf 16912449603) (lf 127004935774371) (lf 127004935774371)) (lf 1080987069898670284) (lf 1941613) (lf 3408201))) (node (node (node (lf 1302663) (lf 3506553) (lf 1302663) (lf 1302663)) (lf 483379) (lf 6241869851) (lf 141303419314353)) (node (node (lf 972865490711134356) (lf 15302066276) (lf 972865490711134356) (lf 972865490711134356)) (lf 864796144299262110) (lf 140202833862871) (lf 14020102025499227619436)) (node (node (lf 106113677910169) (lf 15033860192) (lf 106113677910169) (lf 106113677910169)) (lf 1925327) (lf 1062975421309026468) (lf 3383707)) (node (node (lf 1044931881915957384) (lf 14362992726) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 8043744303020015894674) (lf 132507057873125) (lf 3342675)))) (node (node (node (node (lf 4630683653) (lf 3408225) (lf 4630683653) (lf 4630683653)) (node (lf 11879686315) (lf 123159664394326) (lf 11879686315) (lf 11879686315)) (lf 990910679573217428) (lf 69826572574823)) (node (node (lf 10134659219) (lf 10470088732) (lf 10134659219) (lf 10134659219)) (lf 1396149972701069334) (lf 68725987057749) (lf 2023603)) (node (node (lf 18143888236557) (lf 138548935098396) (lf 18143888236557) (lf 18143888236557)) (lf 42336097181701) (lf 123710025179345) (lf 140204310388927)) (node (node (lf 11476983971) (lf 1572931) (lf 11476983971) (lf 11476983971)) (lf 14832738445) (lf 62129454243941) (lf 3359011))) (node (node (node (lf 581639) (lf 3424615) (lf 581639) (lf 581639)) (node (lf 12819243183) (lf 139653412798566) (lf 12819243183) (lf 12819243183)) (lf 8191327264458147414166) (lf 140203773452463)) (node (node (lf 99516339658901) (lf 14228185172) (lf 99516339658901) (lf 99516339658901)) (lf 12550774941) (lf 123709890928797) (lf 16577781975)) (node (node (lf 1302559) (lf 16107503728) (lf 1302559) (lf 1302559)) (lf 1630279) (lf 6913040483) (lf 8658067569)) (node (node (lf 99517145063557) (lf 14227767363) (lf 99517145063557) (lf 99517145063557)) (lf 53331750395921) (lf 1925227) (lf 3522875))) (node (node (node (lf 112710479126669) (lf 3457393) (lf 112710479126669) (lf 112710479126669)) (lf 132504104607919) (lf 123709622509781) (lf 132507192107217)) (node (node (lf 118208171548823) (lf 11543969836) (lf 118208171548823) (lf 118208171548823)) (lf 8523341883) (lf 69825498701911) (lf 16980599019)) (node (node (lf 14966579355) (lf 131952938975276) (lf 14966579355) (lf 14966579355)) (lf 99135754527527676485877768) (lf 107598382910851810972958756) (lf 3187075)) (node (node (lf 92919941079177) (lf 1695816) (lf 92919941079177) (lf 92919941079177)) (lf 5839167571) (lf 59930565189677) (lf 3162443))) (node (node (node (lf 1187857) (lf 3391869) (lf 1187857) (lf 1187857)) (lf 12550840499) (lf 104576584825608357357961242) (lf 9445818464107209818288)) (node (node (lf 1269787) (lf 17046896766) (lf 1269787) (lf 1269787)) (lf 17248559295) (lf 122610245099679) (lf 14020102025498824900700)) (node (node (lf 106113677893785) (lf 16912908412) (lf 106113677893785) (lf 106113677893785)) (lf 1053962173398220994) (lf 57731273482311) (lf 3211535)) (node (node (lf 32438613270563) (lf 15302516836) (lf 32438613270563) (lf 32438613270563)) (lf 46734814781461) (lf 130307900350637) (lf 3473749))))))
set_option maxRecDepth 524288 in
private def p2483064 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1be25bbc2910d5610825bac8350ab92dce1ef844d0642101c575855a96e3169c1918b6f0b1216140e7861b14dd2dbe2a2854714dd2db635b849f08092dae3468404959f0c845674b698632175c2bb4b678d6e1bf45b2cb1b08092d8e37b8aa70cb12bc61a08588906b2bc441a4b618d6a178c37b477f8efe01ba5afc3910d05057e29f85848233057c08c4b5d81ba02aa5adc23b04152d66363883116552d5e1cd857696ab16cc2b84b4d969a1b745a947e38fc60daa5a9c2c5136d2b3e29f855a90c714fc1ef8407159e1fe4446886296a30c842d68562969f128422b8b4e95b70c8456d4b4f8642100a5a6c6dd13012d2e2da8570969309ac341420d8486067c1064b318a9616d45984b479672070c0fa85710aea0e64014833696171b4439a82df16161bda5a2c5b503e52d0e209833695eb1ad457a4b3b896e2cea402c88d10092d060c38269060d2cfe2d585e30d8e298c37b4b3d8662107259dc3ed08452ce60e183350ae92cde31a86bb0d021f7c17884fb0e592bee0bd818d15f52cd631785510b21200640087ba96670fb420e4b31836615c2597c25d00f92cb606284208fbf09bc12f807c8ebf1d7c3ef836a96571ac429f855c96530f2432c4b278d961bda592c15d022917162e085c50ab52c8e1ef842a96430d74041835a963f1b5c152468f8d1e1c5258ec63904ba1a0258dc8830ffb21cc3fe4b19849207da58bc61f0ca12c562a7857096271f841b54b1185e60bd403e4b0f89ee1af43944b0d85be26da576c0c109960fac20f42e985d22bb2445c4df0e291dde3bb888b0e2906060bf818113592c2e38a8b09954621f2583c2ef05e201f2582c1f7033207e2581c265037a07e2580c54b0add183e307857095ff18042b8460984ca18243414afd87320e5c3854afb8c7201f257cc6dd0e151db63b68af790de1b1a57ac6cb0bde1bda53fca7f0b112bce36886f89513090c5444af190c22212577c53f0b421582576c2eb00f92bae41a88610ffd1e5e11f815700f91dd63ba8796906329844184ae984b601f2573c85b15cb22044184ae383f207dc0cc81ca95c30b1450d4adf87da107a3b7c76f10412b26353854f1592108256ec44f15b70f7c203440b894211642054ad98f121e4643d879095af02ec5634ad595aa098413289b295ab2524135895e8f5b21ec3d64ad394e621ba568c1b912b527064e08014959f0f7c35c8696959b25b40e089e6959722fc4f9807c959302dc00a4ac787de02aa419c87310652b164c388ad00292b0e3a489ac958309ac33d4abf925e279c2dc89ea957b24a40c58938957709ac3404ab9872e15ba55bc711156b2a8c40e4ab385be1c52558c06f06d61dfc43d87e0955f0df42684aad8d3e0a42411c82510452aae289887f1102207a554c3eb08852a9e542885a954b2a8c42c483f90e620fa3dcc7750f712a8e446888a95431b8c3564a9f90e621c254ec54b0b6a164a0adc15b0146038254dc891153321cc4044a9787d610f252dc6970df2218c400c88d10f9198e52d86390c6a198c40089a2952b02dc547c3ef083d29b645b89bb018e030c05a80150a9e15d45368570950312b437c4a6d87320cda400c59d116e277c497826b14d220ec54783068cc72a044f68a5b0c6a27a445b89df13760d2c31886390c3225b449788eb134609ac548871f05e20bb4534807d1312198c2dc880100a6061c3688277012a279c29f82c30582253c2f78a6d0e822794541839f00ce001c01681dd03e129b635786c70dee1124536887d087a1ddc1ee8a9390c61a5a548ca91060d20ee1358177060d2006136805310de1db4418886d0eee20ec4f488b7100207340ee8587036214fc0fc85b913cd200635789e903ee07c452f894f035207044f3853f10011f4e24786f48f0f1f4c3b5c06f0ed61e1a548c177151f061c03e4a8d894e144a545c05311d52a260cf81dc950f05ec0c6807c94db278c45b89df137611245368a4d089e01f44f0817b0a7214d41e784b106fd29a6178826b00fa014c53441c78c0a071c2b848018bde15723b9c77310012a16440887e94f3070453c4a8387aa14da540ca7b12d929fe4178a7d911a20ea53dc2c513451ed644687b494f316e413681f9011a1a0a094c12d0252016c081810114ef0004037876110f61dfa3b2c0010ec71d943b14a7590c220d2539c8810ff5296e52d89a294e301cc03a82f694df00041b5876310d61f8a52dca5b14cb27b452ec2c512d9296e52e872b116e277c3778a5b0e82268c4f282f105de01f4532826f031a19fc34085390a6e0e744b6892f11d60b0c2dc84650c2e29ae1be84d294b71c94357872b05b21aec35e869d116e277c4dd89a305e20bbc176807d131209bc13b86d114d629b4363886d10de1ddc3b687bb10fe0a9415386f70df207ec07f85d7091e19fc52d848d07a60dfa536c449149a0f540c6853894d722dc2ce8681125e0234534c1f703f206640ee4a678da21bda532c8b713be1d044d189e505e20f5403e4a6390fe2986440886e94bf06e40e385bc94bb268c160896c94b718c42ea869b0e49296637286e706fd295e4c48995131e2956190840086f70dec00a440388061a242054a5383a218842c34a51877a129428b4a4f892a13642894a4d9492287c22a89e4949728442298a129493114c22e89e2948f291c51985a51469291e2d585a11475) (q (ReplayFast.packedGroup 6 0x25ae1ea874d0d05253631d85510ba9242e48589fa925b277c22e89fa9217114c4fb48e991d6115447948d988ba23aa461c43f08821afc1a548bf8a9a1ab245cc39d0732108a45bc04f012922ce08680aa914f03f407a846101c9166635584228b2b165434d8598913f0044435488d8d560a14440c311084521ee1778a6890f31cfc59f48738d5e2de200ac8d300292186463886090bf235c42f48539136214a428c8b110a12126455884890d722fc4e048479186211a420c8cf108120ae44f882a9053232c414482791b2209a412c8a3104920664538818902f22dc40b48698dc22d0a433c03316550dfe45d837e8f8322e43e04313808e0c4a432c04515110d361d7834c86930ebc1a4434b875e0d2a1a3c3a7068d0d161d3834486870e9c1a1434786160d1a1a2c30b06890d0e185834286ff22cc1bf401380260dfa004c00906fd0046008837e802b275400a48619392005242fc9d90029214e474801490a3268400a484992d60052423c9c5002921064e880149057242c00a4829939a0052413c9db0029209649680149033253400a4817937600523e0c9bd00290de61bc801486270c4c00a4315862a00521b7c36f00290c461888014862f0c5c00a47698f821da23d7c7c10f5d1eae3e087aa8f2b1f043ca478f8f821e3a1b5c81906d501be40c806e80032064000480f9032205a3e8c8190fa1203642988508fcb21ac3f247a790d61e9a3c5c86b0f151f3e43587ce8f4721ec3d1479f90f61e7a3e5c87b16251d8643d87608f8f21ec3e3477190f21dc23e1c8790f95065e3e181968f631f0c3d847ed90e61fb23ecc8730fb11fae44087ea8efb22043be47a1904a1e823c2c8250f09008e41280229017209440547dd904a1f723ccc8610f311fde430885e8feb218442047db90c21f6a3f4c88d0fd111fe446847e8f0322343c0469790d21a5a3f6c8670d2d1fae43286968b9321242e447e9908e17222a4c82b0a911f9641485488f47209c2a4447f901a11fa3d0c80f08fd0fa63fb83e88f3f1fd41f4438f8fd20e3a3ccc7eb071d1e163f6838e86d71f941b541978f46065a3c0c79f032d1df63d0819682a31e640a8406f8f0a01ba3b8c77d00dd1d9e3c0806e80471dc401140018ece00023b4c76900012dc618d8b70973b11445e34b8d87622e72431c6b910c52d1e0048b46966f1d4459b4b3f8d6a2cfa3fdc6b70ff51f861d587e096df0c3c5b74b738d722dca564c31715912e1e3448baa96f3114c5c34b518d722d42205c6b3081515ce2da857296870fb45bc4b2b86222d0a581c5a116552b763598adc95df16e4581462d8d622bba0e9c03d03a50fa618683e88a930c3c2a4462b875618aa1e5c3a507950cb6184832c8c530eac31444ef875618b2276c3a909dd13ae1d484ea865f0ea4276432b86120cba026c309065500e601c804c868f00fc1a34345807e0d121a1c03f06850f361d283cc81b300ec06c4a4b87662e3219bc311066d015e020805680ab010402a43d9875a0f621ebc3ad07ad039602180e481c3010c07040e38086038a320c3b30c81076e02281da83bb01140ee4645976a292a283c3b10a0d0fde18a83f686730c4419c433b86220cea321c3b30c8514261d885088a0b0ec4282434d86260d321a4c3130691174e1d9864486970c4c1a54247848e174a077c04101dd056e021815a94c30ec41d68a6097fb187c29f858697f7265c5fcc5a913112fde5b586f88f071e0c0374bf58d3615da3b0c76100012fce02781f094c314cc4fd47bf8f861efa3ddc88d0f751e5e047879690ff21fc5308bd297e321bc5f7c5a90d8d2fb629b8beb8cd21caa549c88d15252fa6133825900f920b600085490ed21f04416479381b60fd40554763821600043b187928fc30dac31487e110f621325f3caa310d92f96029872d01fa0e7c015806697c7113c4794be1890a12043944bdf8e7e1ccc5214bdd8c7219fa5b2cb650df12f6e35386a30ba92f66318872697af298c37a4bd587260e7433f4bd38b4a1b1a5e8c26f07aa19fa5e7c1a3179b06843564bcb89d213945584bc98e9e18d433d4bc78a220d3c214479b88b611644f2416f80de05bc3be88790f352f1635f8a9c978718140de8578978301d403982f8977f18ec393444587620eb429c443f887e1a742224bbd8d961be25ddc36d06ea134a5dcc0d301ed1e0e4298782976f116447a4bb588b2113c50f460b8c1619fa5d9c6cb0e292ec60dd81f8867b0c4419e4baf8236134a5d6c0db01ed2eae34883ff0ac12ea606e84408ae706f42a58572974f08041524ba5805215d25d1c0ad01ed1db63b6887e974316942d889e8973f120c240843c973b1d4428d84fb0fbe19fa5cdc92f0b5224f25cccb0709f61caa574c26915d12e5e1c983db875a0f6a396c05301291cae39686990e5529ae1b98a6a90e30ecc1d686808ff721c443788731102220c3fd8b958df21a342004b9387be10b25c8c5ef0bd228d25c7c3c30cb113562a58590899f13541b884ce94b3152c40449878dd2261c52c4b8d8a96153432245d38ba608225c5c3e509b210a25c4c6cb0e6e1c525c3c7410d8d1f2643587c8970b21c4439885c8ef721ac3bd48098d7618d42c8476f8ede20225c1c6991703181c38540ef81120094077805496ff1b445bec4a70df11f9e3f3836a96f71a7420e4b79896e12325b6cb6d1636) (ReplayFast.packedGroup 6 0x14420aac0fd02aa03e25f0c6bd08792cde2d98b00961f16cc6324afb84d607ca52cc54b0c0a06f42b840838102020c32c499189022f846558724930f16cc52c496b8c6a1aec39281650e4d22b64c688ad0e621d0439f8733132626644c1899d130e175c4b5899115230c1c52bcafb150e148c5ee496b8bae260c4c688ad05e22c1c3ef896b12ca0b0449389470b7233ea4c3c987131e1ccc4ce89830e7e26643a089930e6226344568a57152218e45438991060d2a4652b872b14ae263445684fb0fbe0c1c0c588e294af263445682ef160e2a1c49388e312ca119402980c701f9261e39f89991306261c4c8c26b124d261e52b8733133a260c39f89990e82264c3988a9109ee264427984fb131a22b44c386810c721c8c68249879312113c64e898d115a0ed41ea83cf160e01f44c389d50c7219ec39385f70d7626544cb8bfb064214fc1a08c0c9523295c399899d13061cfc4cc874113261cc44c688ad15220f545838afa95230fe4399899d13061cfc4cc874113261cc44c688ad166e1a043418639150e14dc29c839d130e2a44471887b124d2a465488b0f08d1295e52b89889a0b2a1c1834b9984de1f7c3328b9894af1cfc4cc898312ca0b0c48384ad124e116c2ce83f9193a16e42db8995132e2b3c41b88330ee6220c52b868d0df92bee1838afb0e55340e07782909a03099433d4b3f967e196267fc169060d33f64a38cfb8bde265267cc28105062b1255ac715156a144a573c5e315cd33de0608424981b156c606835a99eb152c2a781dc99e71b3c37c4cf1907a33be539840099db058c072476f8ede1442675c4e109b22ac261fc619187d33a639a8b2699cf0c642114ce58bb21b3437b4ce38c4618745584b6d87be127c5b64aab95561be2670c029006a07d258bc3c30b4e2c5a66fc5e30b5a2d8a66ec31b06b5336e5428b2699b3169c1a0835e99af208c5ce84008edf1dbc2144cd58b3e187c0af4bfd8b3e2ff2669c68b19a32f5c3634ccf818e2dda666c3190ab5332e2a785750ae2183419b4cc98786145219ec397067932b6656856e998f0dc419c4cc587d6031c20f4cbb8da632ea661c3df085133061ad858514fa1f5265fc3eb083932f630f8b790e2e1b4c5894cbb8daa2ac265cc6910b0932de2a886ac996b12dc20f4cb38daa1c421dec3c9077932c653e8584995f1a0c33c82410ba532b601a833699570bbc3204ca98b0a210c41f880b112210a43468c7c962f1cf458b4ca78ab632965758400994705642844ca19016210a64cc29116ee0a0c1408c98993f152c2cb4c9d9306259435782c51335326e2dc8afe99330cd41884c978fda220a64ac1c10ae9324e1ef83e30b121d843e683428413090c0cf8208965f09b45974ae795ce156a648c15501c1323e20e8c8d883e322e019833899130294072460b87ca0f9c537426784ce0f4c3054c878d7a119427b8a96990b0b0c4834aa58e222a943284c838c7a1c9a640cb27154f2a9c3294c7f94ea221437b4c7d89be1c4263dc6f7154e194263cc4570806305418d8ab098ef092c0ed4c758ab61a4420047958a9e071a2e1c2a701360a9415385c302161e543f34c738d6e0f8424b8c670df12ade55b851098e32414163894498df072440c4c6d85ba0b6c3b34c6b87ea0a0c3564c69820e3082633c8830ffa1002632c54b038d05060a0814d0a2520362758629101a2052631c27b0a861faa540c6d1150131862a0855a98bf1a442c44c5d8c621b943924c5b87560e9c29e854b0b0a2802425c7e30a861d922fac2df0e250dae2fa836b1095316630e871298af0b0c1608902828f051c1534c55874a0ea42884c53861a0c242004c51874a0eac3284c4f93fa272c4648ab0989b0fc43564c4b909a13ba624ca0b00260024008885e913f27cc44f4c47863215da622c6010e15310e5448607136531064be860112f130fe0e68586987b1b7c3708ad898770b9c172877e987305b428b4c3784ee307261ac4910a2530ce16282d1121130c63a5875714612b0e56189b6985f0e141c18402985b0c5418b86ac98570e2c2014c29880a0e242034c2787c2041c24c8c2308fd309661289b70e8e26ca612c74b0eaa290a611c3e108e21012610c3e10922136c23f41438286051438a4c1f87560ea43884c1d861a0c3c5494c138dae138c6094c1b8dae0b843118712983324cc00480130022209260bc61f0e2130561f084910809304e171871481ff03fc26b848c913f002444f4c1182060aa2544c9a71511274600489d0981f0d742b08c0d95ca1f5a605c60d0bfa2b664b88ad89813172c3204ae795ce194a053c0a70d59301e36b888a980b003c00380ce98071b5c5bc4c018b22165c125864295371c4454d842897ff09043204bc7878a0edc5894bb58a961f6c3fb86590cae175c30c856f0b220c645d5c33f06b52de630f871296871d9c3e78344967f1f6442e49d580122752595c15d02ca1232589c4db09c62ac23c0c1ff0a8e1e024edc00913b52b66009801100122122544c013002200244284a778bca2d42534c28110bd0ef61de8ab093b70044009881893b3026c0858ad901b1275600980111589274600980111055227e009889e939b08043f049c989ae144a3c3c1fd14ed0d1e1d38787068d27162ba857107320cda4e0c6bb0c7616424dec931125629da4ddc6a3083d26861ea874d0a75))) (q (q (ReplayFast.packedGroup 6 0x1abc4d383af076216ac4b88daf10fa220c53e8aa3153e1b1c224843d0d7e280c30f8d191a190a7636588711b560a745018dbd10de2a146df887913fd36fe36588710e7e1abc49983af0766152c2da85911b7e357c2eb86f69b7f24cc0e089709b7b21c439f86af0d8e16c44ef4dab884e36ac4d3429d93be21c430f85a50d961cfc357845506822f4c4368a7d154635842c5829d16f10dde49981c1134e1bbc438864706ee0db46af82c10c29135643883af076616742d284d5140536ee1ef8b649b730d0421445e78bce12bc37d47cf86ee0dd41b689d507620ecc3e782ed0e5d36de2f486f69b630fac06384209217242c35e8db09b6b0fbc18a4db38d6e0c842f1840116361bd2503c19f03b521c643889a6925b070464d487190e225c435782c5141521c61d983ad10e2281c496867d134e09ac4994db193f60ebc1d884491216116454b89f2925b21c450383ad0766269c49985b90b6e09ac4ff8a030cfe1cc43a787590eaa283c4968a0b10de2a144b88daf85822bd44a94da78892369a6d6c461152d36ae224890b1b4f23bc222c18b088929fe29f834114fe2b3a438c87112e20b044d348719266281c4388da7134d36a60638c989b4f19ac39885d7075e0ddc1b683b30eaa1d3c3ac8a0b0c2e283c4fd86af12e20ac44c68b2710fa220c5518a9f125a280c2a585910d7e0b7c60389f690e3281c1bb836d134e21c46d186169b4b16e40e08afa9b470b144b848718b7209ac4384da1830a14da5f7c2b112e124b64ef892d17dd367e1e186509b3b1b2c4454d9b92fa2de44bd4d998bc6158a557c373155d365e19a85989b2b1a041ca867a9b27298c57a4d91893e11646684d8f8bee18c433f44078642116c2034d8d893e100a6c5c74f0c621caa6c4ca9f0d8d361e38a82390e21361603788549b071a843944d818bde0c8469c4bd98dca2f62675ca73150a33aa6bfc577072e0cda6bec5f70aed2eee2fb857097530fcc5d44a61977629826a4c4f708c614d2649c7dd06b531f65a684b70e1531e602980f4973b0c3464949918dce26423e7c6e90dca1b9c4ea414b893e1adc39b86cb0df221f45518c7d089620141ef84df0852220c3fe8401110e208c5ce888b04722c8c0a583ab0076144c28880850ece1f3c1a283830ee21fbc30f83ca8813102463c4d338d6a34ca65ec73d19792dc61848b7099271a4464944358d7610d269cc6b71a71193e2d3864e95231d645484a578eb2295a68bc3091a912f1e1d48bc699f7112c68b44078d72101a675c6b719f526461be899099c70eac67143bd874a0ef266fc6b519bd332e1d48cea97970ea45e54c278db6309a589c3a91625320639a8c8098ff1ad463f4b958d6e2e525b6c44b16d929662d98a589733001c66546778cee2e62669c68719a5182e186860a937b22844de4ca98b6a32a2639c6cf18e531a636d8c688f0309ec3c0488d850e22320ddc2630375354e3308d52959f168c5674d1d8e9e34725aac54b16a9308636a8c2098e3113c5914347807e0d1a59bc601166d30c662b8c70958730c4561494d8dca25324e0c5511381276e4a989da93ab26344ea4cf984fe33e21a6c04706990d2e023834a9af71a6434d8245049a1752694c4ad1a5135e634d89c49aef07e411e81dc9aeb030c6b9c1bf052135c667787d69adf05540724d6d8e861bea6b5c3c30b4e0d6a666cccd083935a6039805301ca03ea6b3c4b10976004a6b2c39107b5358e29f85a30ab935862d383411973201453e8cb90859357e34d857097e709a45f941bb83762fca6aeca850de9356e2f282510ca5355e6ab897e993f16d464f4349808e0d226acc08b00aa07d26abc2c912893556355843c809f09a402781f89537169c30f873d1535354e11085cb0c29300e5848c029aa3154c0eb85929a2334444474d4f863215d21e2c3c50a292bc62d1853f15e135361e283609a970a6c2c44d49863a0c945374d4780660cda6a2c6cb0e6e1c423bec2770a7e073c0ff81ab0b121df441e4d43885a350640586968b93186c10085c89a7f00a40f84d3d87ee1ab269dc80b106d34e637e88830ffa20cc63a4435901218d41a484350e492b3e35c8ace8c9f0c8435c853f159e20bc6068a7d0c9e161269bc3ef1a6a1aac1484d35836206fc18a4b9594e62a145ca4d338842107c18c848f0ab620d437d4d318842107c1cb83389a5f07cc045827299431a2c3468589194210b263fc5e318fe346a696c1f3004e07da695c263009e2ec262fc6a708451bfe62f842c8df71bfc34286fa9a531b445b34d278bd22c9a692c1c303f1348e16f8c0699031ad42f18c8095ff070457f4b658d6e2d92690c2df1805347e20f841d01760c4268ec2ef0c721c9a68dc6b50bc614fc2cf855c9a330a5c5bc4d1789be20145518b230532222a5b6c6b716d934565428a818d6e2a02689c1a105062142688ca8515e9343e13b82df053d343629f859f0b0d102618683090811342e2a8862f0b35342602b80fa804b03dc01280fa9a0f2c245d9408b83e6022c0fa4b7d8d962df2654c54b038606cc189859693a324444e84a9b8682114426f8ca90d161a4454d4c4d8dce1af46264b5787422d5a682c013002200241bf8289185933ee5b586f4880f101c348855a99e707340f84cab87861442425c541109531962308aa896eb2dd457a4bfb893633ca24ac49509b6) (ReplayFast.packedGroup 6 0x27146f7800700a22d1c13f81f903b20b5448880df1ba11e2607e8155011e06421dfc9a90e7624a4359845912ce30cc15e84a113060b7c1df84df180e170c4d143bf857a260c16789491866116435983bf10da1b1c4d1859d0b5e16a42d889af136226cc2a58afe877f26ac13b82df0dae116435988af133e26943da87bb154631a41538b1f18261c4c08181fd03fe08041df881f104229cc54f86c717e2343c06c87890ec21f2c058832908152fc630c81cd0b0626c435f8a9d134616bc4d743bf8206304c16f86d709421164457899f134a2fc468780d90f121e343e58783077e30e25f8c715115e267c4d289a3094211643598bc70a2e05b408e806f08121ea45398bf103a538561ee843c82bf16840af4e138ee61a5a708c3ab07521c5a2b1c3f301ba230a2afc55f0d0e158a707c4df08a232aa706c62d1361382e14083109543154c1428aa09c130ef431487e110ae0efc3b54cdd896e283a1a3c34719b935c66b8835a9c0f338c65d87129c0b037c21f4e03836e07244204d558d3e3552700c02f067131de2cb8591033231da6ffc27f154137f64ad8dfb8642253a6fcc1c9036e20926fbc3210c5937d66988035084136d60288041018e0a440d881c11b6a34c23edc7db10e937ce35986b1142937c606380f9052235d402181b11a6a0c442104adb8d722b6a6f7c1c10b720a4406189c49bdb16740fc4dd99bb21b1a6f5c04101f1277e25b89de9bd31acc4b94a4f875e293c5584de7876a145a61ac4db186937963b686f89bc721343154de1953600526efc1b1037e21826eec1b1037e21426edc5a10ed9376641188769baf1abc3588a369bab030c1484dd19162375442880b31ba1375602880bd1ba3374407a817300f9374e357897e9b9b16a41a08dcc91030c544404dd180a605f407a4d899b1222426e7c1c9036e2182652c53f064232942b04dcd912a22444058a9f08521a243634dcb876e1442186c30b061a270c26f8428807700ec01f842e9b93181c56c4d738aa635cc18b4dc7816a030c4284dc5924e2dfc4804dc390da1b1a1e2c16d0789370626f8cc296870e9c5a14dbf872e2cdc3008337006a2d52655c73d1955335e49b814b1269170e1ef888f112a29cc4058cd6828f051c2e14dbd852206fc6984db383e203a42214dab9b561ca2163c961058e247a686c009002634326d7c6e50dce004a596c33516592fa63738be8977f1b945df4dab8a0601f26d4c18702ee01f26d3c4211b4700a46984d018b6e34026d0c6e709fa1c926b3c0dd01f1183e0de860e9a1b00444294d0581ee03f406f805300f933de0d285d499530024008801310510006277800110a9322e2658cf698cf19e4049c0930cf5310e3738a0e954f22fc50747c5954e1bda3e1c3450f861f125f7cc6717792fa627e87288b370d242cd4b2f8c7615442cd4b118bfa15da583c6e5117d2ba65748a350b5e27aa574c5b10b56279a548ca0f0ae92a1e1f986ac94c300240088013108d295e008800900262182507c33506620dfc00880130621282e008801300122102501c54f0d59033604f80cc93ff004c40b49fb936617e462140478086011c22149f78a9606f42ba49f386320d82054c0a90919277e2638a88934f1b9c60c429d853a2ba24c6c29d1acd25c614e8d0492a70a745484933853a295a33bc29d0ced244614e8b2e80130a740044011853a0042009c29d00251e5e14e879692170a7458848ef853a2c1a45dc29d17d11f7e14e87de90f70a7454342e9853a0ba2438c29d10f501f614e807c8f9f152c2b844d599522d12222c02906710f2620e8033083d0ece20e841f15fa322a1d8c08d012607da1d7c513070a145214ec29d134d0dde1a08d6a86db0f2461c429d853a368c505429d86da0a744378a8510e21cfc35789a706ee0a744d382b513190dde36886f70bd20b1c4a9429d90de2a1414e89fb10e21cfc35789a712222dfc1d7436d86ee36f214ec36d13e60a7450789a70ea223bc232844486ef0a745078377134d0db614e8a0f134e0db41bbc90b0ea2369a1b6c29d141e269c1d887cf06da220c54f88710e7e1abc1bb8bd314050ec614e8a0f10e21cfc35789a70d761af450189f70b4a113c363886f150a0db41d7cbef13190eb607280f686ef0a7450788710e7e1abc4d386bb0f9e0db44418a9f06ee27fc2d586c686ef24cc1d783b309a90db636888710e7e1abc54089110df20a7450789a7075a0ec4247849f13f61d446d0429d92e224cc477836d10e2191c38686ef053a1d6c45d81c106ee27cc2328da886ef269c477836d05622634161891106ee21c4323870d0dde0a743ad818b0a161cfc35783f91502298444184491b1113562a585b50b210dd65428bbc86db25c443889ff0c8e1c34377829d0eb6142c49988bb06da0dd422484d511de277c06380fd00a20ce46988b7707de06c418a49df8892269c37782c314c113564d3830505390dd643886cb10f10a7636588710e7e269c14e897111de0dd44ff8dab13f611146d38d0d08c6123c4fb89df07be36ca1bac9a707f221c439f86af0dde0dd41b682b1131a0b0c4888a8111062a7c1bb84d30d8e343422c89fa86ef16741bb84d49b571b2c39f86af0bc616ac6c84d0d875a0ec40c58536853b27cc14e89f71a1a27fc4b888bb126607044778d1988c236a2686c29d13ee0fac36588710e7e)) (q (ReplayFast.packedGroup 6 0x10840028e6c986f0f9c1f2860b1a2e30da5e8c75111de39245e84e79800e06dc6bf4bf1850602ec5f84c9181ce027c6484cb18c3232c2641c6e5190539de358897886ff0dfc009800900220c4418a841c8beb1b5c2fa4e758da22a4a0a8c4e1020210bc54c81509ce71b446c042bb85762422738c28110a139be64b86fc9cdb00a46b74e6b87d634ca734c5e90df5399e36685dd0de92fde35b8a73150a2fda713c6f70df20e34713836a82930b8c15381490e2939965c286c69cc7040c3b24e258c36389262fcc5f0aed1dde16c87769b3316ac6cc48319062157a170c2ab048a081a119c2e1054a08cc3894e618e6626d2575c96715d624a265dc37106fa185a575c0bb1bb91c5e5758ada845b1c4438b822d1975397e25387411bc932d62dc8cb48057001401580e518f133860148ce09cbb26bc4da8949130617bc53348098b6e20226b7cd6f01f137ae0218dea98ef1aec63b4c4388462c1c62186ac9cb71b1c5318cfd8df21bec3688cfc9c1b38344d74cb78dca32da72cc6e7091920d641a855e9caf031c23280fc9cab07042dc81f89ca706246d480469ca30d042d485889b0b0ee41e38e0087130e242ad462b875636143154e4f9672217a726c6030d051f663ec835e9c53283c7144e4b873a1852724c723150506760ce82889c8f07f41524c6398c60cb2722c34b088d38c61f884fd1c61390e0ab82f69c831404394432f829a0cba623c26d038216e40fc808d0d012c062a78c4695fb2bf43068b009c7f16942c34c2d86fe30b271ec00f03461ab424483f69a7b068c0078d3c9c770f842024c2d802230b260fc91f098628ba460c9f51181270e1d38cc313e923064e188c115611e8636784970f410e6e60f86cb141109ee13d81ff163d00be1cd802e9c73048408e8404995b32b42b84e37889e116c4f14e358d6216bc22a86c69c67002c00188529c171a9c2a98e1e857f382c48282bf12891d8e3b18765094a1f8a347c6d70202138c34782a69c371a8c36f86e11c3538c6223815b091938be24985e18be617843f348bf8dd622fa716c49707c22d92715c7710fde0f32714c6030add389e2e08e258a8a1612711c4eb0f3e2042710c08d07b502e605c841e9c3f0f2468f40b9883a0f2405c831096eb1ad42f78b74977715345dd4e1d806a0c4270dca0f08393846503813c9c13031400a4e0780a234c26e6c0cb0176214a6dec5a90b42279a01fc1bf1b7900f601f803d0b1130de2f6855a930b261436b8c36985b00240098c2c8f430f843d0460f8b6a183a652c5a31949364635b8d909b8311546e645c98bb61722225c44b1b8138067088e069b970eac70445c388a2170a6dfc69b1b95329635c8ca49b231d046c8484b8e7236fa187c30f109535ce3548d7294ff168c53f45c98db21722220c6b1088134ae3598d2a96fb1cdc5be4d998d6a36621f4c54b07d1071635981c4968700fc5a149f78b6a27da6cec7371b3931e60c38c7897a31d645e84aab8a162aaa6d0c6bd1b412efe35d8bbe965f1aec5974a0787363802121c243140d183e2a5860e9c3312ac02e812a9c2f030c05a885e9c170aec15c89029bf30e4c2694df18c2217fc56c4adb889a2b6a4ffc011001227fa0cac19503a537be184830f0ab535de40d84ea99c335dc6704dd180a603f26e5c6a10aa635d46164dbf96f22f9c5e94dbd8362217a6a5c4ab064e10026a1c69b0ba934ae22d86c686170c2c187858499f30f7c2268db89903187c2cf8c80904b07046fc41c587be113c20241b5836a06e40d881bf103106d649181c5036a209258ac1b7162900be0178336996b18143414c39837e06c400a4c07825201640964b6b8d0a2daa5dbc1b1037e214a11ac2350b0d2c461f18a92961f31146df8b3682170f841f1810a95db1b5426d871495572edc4784047808e26da527c7dd06bd1f3e3548290878b20bc2ad43bf8682168c29f87eb1a8620f46a54191850602d414841338a9a2c42023c9ad12520efc4588967018e34dc02389b5026626ac0c8841f091e137c3658737018e1abc2298bbd155621f40b48aa301fa36740288db505be33e20c8c737018e11244d186af0322367416f898304fe0aec148890903822df44d788830b5e2a7c43941918d5e137c39b888f112237345428a9f13622c9c43985d70b3a16bc0c889ae808f24a41df8967018e22c469b8c33057a0b3c4c1894905be09dc1e280470b1e107c4d5848f098e2a242df84df0dae22bc4cf89a50e76301c2298897112a2ad43df882302d605b41538b1f0a22041c0fe8ab1076e268a1e2c6d7115e267c4d2844908c21cec4d589a309be301c44b88950f7e208c1538b1f078a040408381fd0402293c55881211b95163e1f68cb4888316bc2e243e98b6a15d20ddc76907d106460e087ce8267031c23083eb0842107c5878397026613442408563191a1a7c13f82811aaa110416a831301be06441a581bb0b1e34aa3c4c0c71b6a37c41f78bf0808f031c1f58aed0842107c25b8b0f1872158c646869f050235542208047062203ac0df878903e20d2c2c781f8991b36d46f845638016158a61cc1590a0d2fc614881c11b792c3e06380fd01ee01040288db501ba382a57fcc8d197d0efe4d483bf12521cec4da86b308b2127c0a58bbd1356259c4418a9f0d8e167445889a30b5e16c42d489af136626c40e0854b161e) (ReplayFast.packedGroup 6 0x183e30781c887d30fa40e44a3b95420722519cb0f039128ae6b981c894472a740e44a0b9a020722500cbbf039127de59781c893d327dc0e4459b8b36072226ac4d50391273e2bd8d9a9383327c0e449879a16072221ac435039125ae2bd8cae929b29640e448d798020722469cb550391232e59b81c8918f25ac0e448b1930e0722455cbc90391228e4a681c8913727040e44871976a0722432c57b173515ce2b981c88d832cc40e446bf968a07220ecc1d90391075e0eb81c88c6f18dc0e4458d8b1a072231fc63f039118ee31d81c88c5f18bc0e445538aa6072235dc6bb0391190635f81c88c6b15ec43845b78b6e07222dac5b5039116f62bd85bc8ba715ec43245bb8af619020eec57b03b916562ca81c88b27164c0e445978b2e07222c8c591039116ce2bd8a468aa318d40e4454b8aa2072224bc54b03910d362bd834c869715ec2e940798af616ea03bc57b069501162d981c8808715ec52f40418af61b02001c8ab0006273c46b873f11a61d0446388b10082010c44d88a30316011414780f480e317dc33c4045808a010413581f0801b09ac2dc86828007000c455400b892e38ea001c07100f201dc0018acb1416010400688b11c66062c72b4003801a000c00588b111960ac416282c310de2b1446b8d151055232e50089e911961b1a50bcadb15a638d2505ca0113d20034001800b10c222c446588ab0d8e21bc5428a0a9197228c45580450082002c2ce81f703ea09ac41288ca94170034001800b05620b141618ac511ae2dfc4154a018892010400680030086002c45888ab113603ec500818b10d6116443048cb919616ac4694a01818e37aa4f4c6af11ae273e45582c5116126c62568de4934316c469549978e1219fa4c8c6d11b6d263612685d292f7105420d80fc92bb127c57946778cee339459386fb09461f2c625495389423a1a116cce3045a194a49ec6cf1c59246e35e88ef1b5523e601880f4839307244bd48cf80a23492466c3eb08c2107a43dc3df14a907260e489b0901b1d1c57c468f85062b5a33bc6cf09261bd2145c6d71565072615882c50582265c51e895d0da2072451d85e905161abc39f86f711062a7c33b845513d119de39f86af0d1d0a2e511828b147e1af416281c9058619dc515875109ee203422488f90316352429c899106960e4c64384d2901b0b044ae82c5147a072451d85e90562265c368873f0d5e1bdc4418a9f0d1f2e843634677858a28f40e48a3b0562265c36882c30cee246a145c2c112ba0b1451e81c914760ac44cb86d10586246c14586778d5e27a45d083c188ba397a145ca01139e233435780218e6a0b7c2f486d104ee33a4585880110fa222444381010206041c3dd8aa30f6213ac58f827b0466204440a881b04021da43e5878300b612bc12983c10f0a008410e41c98562265c1628a3d0da209dc160895d0586246c467864711f21a3c515818b0d5e07245118463051628fc16f8733063e21f454086f9142e123c662431f8da21eec5518b1f029208cc1538bb30e260804083880c851713dc14541c98d1e28ac3ac88f903160ac44cb82c5147a1b44160895d0586246c467831f147e27a422a81c908ca285c256887b05f609ac33b8b9b1b0228cc49e8a8317d924f628c872b10821984499cab9195921ee25689e908aa1d640c586d1060e24cc2ce895310f524ce46788711279072646782c3058223e43478a2b0eb2062c162828b09e613ec3ef830711de1c8c1ea89a117ca1a045ea85bd0392134a18fc2b1132e0b0c48d82c5147a0b044ae868f145624cc51989530e660b7c357875911f21b4413b88cf13d2115418f888f11222a1454f86f715021be436385d7142e123c5cd8b15018e119469b8e1e863f27a422a87330d5e191c3688a01139e23345d9871309ca13a430c831f0f7a1eec54f887d0d8e1bdc5cd85d715810c7e3688713163e09ec15382330402040c3f08629095e01742f9884f10ae2ef43b2876b110a0c7c1dd879892a716e449e49338e662bd44418a9f1c6a27a243dcd8114651a3e1628a3d0586246c47c82c112ba0ac44cb868f08ba27a2347c6af0e822dfc443882310fa2a8c3dd84a70c8e1b4413b8a01139e233c4668de50b3a24f443d8a3f05be1a3c58f8b8904661c4c10084db0c52372c42b851702da1daa43dc26b10e21d3c41d8b41060e01f40b48de71639210634d8d8285171d6429c83d511de2fac18341c98516072414780cb017621042a7887b083635f44c6487b919e29dc43d84f309f61f7c4a986030bee282a43dc7590a6a14c439583010cbe24ca145c759119e0a2c53b8a830e5618e443d83070cd214da541c7590a4213ec7364a778eb2233c17e88ef17a22a0c30185f709e6282a145c759097612c428c85251416362c17d8d8e83931d6416088cf19320a2c70181b703920fbc68f8b071d061a6c34c85f70c6217545c682e10e551c5e38b8a769d1306546874e8782d6144a742c4ad03892c1e5838e83883e10842588a0e85c70b8c3474801854e200437b4e818e7e2d82717c04906c132de37c8e2f0ded16b635a85e30b5a156a196c01f06592d2e35d8cb68917152c5a541198916046273fc1c3009d39f61f980dd088539ee25387431cd11f3e19a81c90f9e15da3c3c6d7054e2c7c08081030f0d34260128d089cdb1f7c1834d118e6e34446ce4e499a62)))) (q (q (ReplayFast.packedGroup 6 0x12c401045298a5200820c5c18b00411486290802088bf117c010446388c60082295c52b0041147e28f80208a5b14b401045258a4a00821e8c3d100410f561ea80208a47148c010451d8a3a008228dc51b004113e627c802089f713ec01044f589ea0082279c4f3004113de27b8020879f0f3c01044bb89760082261c4c30041130626080208e9b1d3401044bf897e00820c1c1830041131626280208a33146401047598eb20082293c527004111962328020897b12f401047538ea600823a4c74900411d463a88020830b061401047578eae00824c9c013002200243e04977837a122a4acc6c70fb60d6a49cc49f0e82315248bc3ab074e0e9429f85a30642330247ac74508ba2f4a43fca090e660e6a430c3a707561612131c3b70946145a12bc26304ae01f2010c97700420b044d6479b9a3a000a37cc6e7176919165428a73095a26821ffc1b103ae16dc57d4047850206c4148402191ea28bc4bb8959004202fc0638917142612b402383ff1459011e4bb8021018602d443080471452153c6e780c7138a16e449c43ff8bd21cfc37d8883153e26344f24047945e25642f789770042031c50980bf122e12b405689e50f360c842018b1b0c8900864ac8a2f004228a42f78046804325dc49c802112b228bc37781c105221aa4352827f05022f444c9805113ca0ffc37c8a1310fe15d42b881f9153a231451689110ce6231a462c6d10d5e1cfc6db8a63131921fe51786d10d5e25642da85b9145a1cfc43f8db68df3070414886ab0d522ce419a87cf0b72108c01b88b90c2a04ec55743ff88921e6c5698a12808f25dc49c8a2f07fe1914247804708922f1407e8181122e12b450986f1963a107a023c3ff12ee26b4023897712720ffc322848f004226b46628557145e27e4462873f0de20ac44c982c304ee245c25684af14262c7421188cd083e0c6450f86f914ae20bc41b89e50f7629f43ee8af106820a5c0e8835b16420a9c0808e2a87ff25dc0108939135a331451786af12b227e44e388c51112220c3ba8833153e293436387310e7e32bc5168ce1146209ac477853f16060ac441d8c87060e156c0d481ab132601f448b8169063209dc368822b16ee1fb450983ff095a301a526c883106621f451786af08922f1407c80fd02aa2c3c14e8a4d0a7e2c0c2ad81a906322ddc1588a1313260fec13b8e74949b07645e281f11bbe03745264bc5978a01445e84ce1830e3742662c5af13c932be441883310fa29f44d6855712ee24e40108a2f0e7e28b41358a570a7e2c0c0d489e5159e284c2308291143e2f447288c9f80a233ca52bca2f0e7e28b413587310dde16dc2a888ab1b2a185c2e785cd086928c63988a2f0e7e28b413585b70aa2295c34088ef05fa023407e46f9891e28bc357873f145a0b0c48b84ad14262c7423084230692279418c85af0ab614f429f81c88c8b28bc35786fd0da2264c15889ac808f28bc35786f70da20ac44c9402192ee011c01082c3122d008649c8977008e28bc51886cb0d5e25640108a1f0c8a27945268c991452070415881910522264c3548bd105be01446b78467167216d42dc884b1459191650f8a2f0e661b2c3224021945e24e44bb8a310e661b2c3578427193e1be443e8883153e32bc66280211aea279418f8a131a5616bc51481c1092e271218fc4610f1100864ac8a2f12ee1ccc35789f9138e231413a827f13260b7c010831e998b32bc517897714621ccc36589590d5e327c37c8883153e109c49c89f9138e23142ce85b70d8e28b4224879b0042284c4c9827f0f1132be517897714621ccc36586af193e1be44418a9f023624e451786af0dde279403b85a90d8e34ac2248a13018e2c743c488cd08421a7c5cf839709a1327e517848f095a2dac5094645815a031c5098645095a36ea64cc7331b2638d2643c17f060d31de3998bbc989b31345074a578aa21cc46048a01135a1b9c1358a569897153c18b4a579b2a295a604c6bb0aa21c9a600c4970d592ffe39586e510112fb62568d8097d710641484bd185020a0c4304bc98aa21c925e2c4491b6a1e6c5094a2f945e26b25dfc5b70b2928be51782c512ed2ed64778e4100f92e8636f854b0c5e175221dc43b01f52e6e2db875504d617e4317867a972309ec3c34b818eaa2e025c6c0d31ac12e2614d858a96d7031c4664b5586822e4c69d8ace96972e445a2c2c514811bfe4028a7d0dfd023e047807c966f09a4396491b87d6190435640038006246a59ac0031ca52cc60018e1c8173000c05c4a5580062952597c0031c3d28f60018a3c963b000c69b488180062202515c00314552c3e0018da8960f000c6824afd8006346214ec00305392b5e0018d34886b000c21a491180062442569c00319312236001888c8623000c188431780060c5a1bcc00306f10dee001837a862b000c18a436f80060dba461c00311851e5e00187969217000c48548ef800623ba45dc00311751f7e00187de85d3000c1744ac980062b2231ac0030c6901f6001807c89c7075c2ca414389c6050c2894acb8c720bbc39549a196d61bf24c6c73f134115ee2bd898c901315ec5ff41c99012072255ccc770391122e24581c895672d2c0e44aa18af6383254ec57b19c12a0e2bd8c0894ef15ec7224a5f95fa072252ccbc50391295670581c8948f2cd40e44a3f9aa2072251ecdbf0391) (q (ReplayFast.packedGroup 6 0x264448382b11211022e2568a730c8a100c2eb8b00811307041b388ef04d20bbc1768e7f011607e40ee80490112014c04682c50502011c2a78b1505fe0b0c2ba89c507320c6420d8419082636bc29d86ad0d7a1c7c5248c4706c60da45208999123a0dd635786d11cbd0da63a283c306c21f7443b8bd30d5e23f21b3c8ef04d20bbc2ce85a90b4a36f40e08e7f011607e44f581dd011a1d3c14080470a9e1a042ba89c50e3e1c6c20986ac86c709a454581f8838f0704568406d8c42094432b406b84d20a7412d850317fe000a034c931134a27741b4806900da0d8c1b3806b038e27c41ba845b122e313c2d4896f07560e9c1d281c1086228146d2826b039a39542c58049149e210a1baca31141223b44fe83a9140a1cfc1ba81c710c227c23e0cc9105210ea60e389f110c223b44fe81c713e228c41d383a513ba16bc190835b0faa2a8c1d4887f14190ea61d288ed13fa27742d781c713e20c841d3835b0faa20141d4864112b224e41e785510f810ea60e389f10752270a3e0c7c109ee368462e899292b327744ac88ed13fa1f040e389f1146228245148733134a28342a88abb126125662db8930927328c450481c713e2127c3a08939172a207a4a8c7df05e2243e27d872a91db27744b781c713e2116c24b88ed134a24c42da81c1138a10c4467826b140923060e081908f83071c4f887c110c3116c4ee47c193ba1f044b78731038e27c41b4836706c601b403580691452313c4608a0510c210c2460c759134910c62d884308f8328c450481c713e224e440e882115462a7c43f898d141a28143a789a4838f28c450481c70e821abc1d383a50f8227f44ee845d0b5e25bc363890f10ee0c6464943759462282435785ab1cca0dd23e0c96f0f82230448789dd0b3a16a424b8c95126123060e3836906ce0d8c036806b00d2112422988c11b6223b2487ca311412071c3a086af07520e9c1d286c710da21dc40288230a22123c253890f0192108c1ee83eb085227d23e0ca311412071c3a086af074e0e9418c833513ba11744c58a0d0f8225444ac47db8fb61b1a4a8c9dd0b6216a45028951069222c23e0c2830f81262e0e389dd08ba0cd45188a090e820ea41d583a50d962adc253890f019224c447681c103220a443e0c2810f81071e5188a0907520eac1d281c70e6226943a88759141a28143658a9d154a2abc4b7495187d62acc24b8c4c86eb28c450483ab074a178c2d58650838f25bc1ba89fd038e16bc4ee435f8d02078c2ca41c7838e0dd44fe8a3114120d7c27b8a0d0e6621fc4478a85134a0b0457a895086bf2b2c4fa8a3114120dd44fe86b5074e0e944ee8455134a0b041588951131617bc3688b1b0faa21f41ad86fd0632123c1af842496370ea41d38805085e2ed44764aff831603da218ca3114121cfc35783ab074e0e94363886d10ee21d453e87dd0fee316c1ad8b690ca10dd64988acb12de07041af8ad2838f10c45658b3712de071c4c983ed0962107c1afc0c711d9071e565835f086225bc1ba8a3114121abc0e38a0d0e6621fc4488a9f0d8e16745dd8861838224c21bac9dd12de0da41b3836300da01ac0348455118223b41f588c3165a2bf406e81b70f81071e2a685f712de18c4372872b0baa071c2dc8930838f19ec58a8c67038e08fc485820686bf27f41ba853f159628c41b4836706c601b403580690b42218441f889110fe28344ee835f00ee23041f58be086bf168429f88611086202c3ee83a9074e0e9422a842f06be2694069804911da062c07d437593ba27f456584311462282435a8b3706d20d9c1b1806d00d601a458d88c10c820dd41cdc3eb15fd0dd62188acb166e28c4504848f0962264c62e8a0d0e660e6c1ba888e966f0f3c25d853096372b2c21885af1462282458d8e350e6623b44d28a0d03161544010872b166b0f544774b1b88aa25bc51883a9074e0e944368877100a2a8c3ee842910fe0d6c1ee8b35141910c62188acb88ca23b2218c9a5140a2a744b7843115962832218ca311412281458d873f13ea1abc54e896f07520e9c1d2843113ba1154363886d10ee20143ee842906b60f7459ac319166910c65188a09140a2c6c39f89f5153a25bc1d483a7166e21644028a7d10c21a444768431176b062c0638bb8966f28145188a0907560e945578650966b108420e80cb017612ec25887c113260a045594b1b934a25bc22f88ed0316031c29a802101fa12ec7104acb9462282439f83a907560e943658aa5155f17a41608950953b16c44ee4a578a6a02442984a4d8d7a13dc62e4a3192de0b144d24a2f897a14c4300865f07661a743924a2d9676108428284649453116c1d383a50b5e0c841ad87db1a55287e27b8724845b31441164a138d6a30da0a8c16b02a12006368880084671b5c11941498dae05224fcc3711c5127960c38b36938f1ad473349ad8e9e2b2a4d0c07516691d762dc8bc28eb71bbc6e9450b8a161d6a233c50b08cd11b6285846c89a3142c26844cd8a161332235c50b08d514e6285875c87b3142c1ec43d78a160f5a283c50b0a0d14162858504899f142c26740218a720082299c533004114de29b80208a6b14d401045318a62008229dc53b004106260c48020831b0634010417582ea00820bcc179004105ee0bd802089e313c401044b5896a0082259c4b3004114be29780208963) (ReplayFast.packedGroup 6 0x235e233809b126a070424584970b6a15d41cc8435149e19044e0859103b2172c46b8615113e1bbc1d483f109fa37fc223872902c22b8417b49f58ade0e4433c44359352026c21a89f5143a2abc49a8b018b7209ac0448306955f026c49a85b91b4a09ac47881c1119e2c3c0c881d510d5292e35784531cbd27d649a89a901360b1450d87330d5e10d438681c10b7236941358a4b0bae27d45938883153e278403b85a90d8e112422a845d11e2284446783f109e235e421e4a4b8ae219ec1258a4a918f075c435443b89e6264a21ac8f1013624d402281c1142606440eb886b119e09ac4d4409b813626a20ddc993118e141204dc935149e255450a8aaf03762acc47886ef0b6e09ac158898f0136287435d85511156365430b85cd0b9e317444d8a0111de0bf4029843508760d2204dc6d104ee17bc35886470e660b7c57a880110fa1ed43dd8aa3046609ec15285f502920804314884f0f161e9c0e98d0f0136036464c89e0941b0b144d449bf8966130444f484582f613e401041bb837627820fbcb0503ba07da11fc23f0476350c64141bb942a168429f86b1155e293c4aa88bd137e01dc4228a11135224d413588f115c20ac437785ef131e09dc3688b0108c6062c18382d90586244c58d8a0d143a1ccc5ba86f7100206b40d5887d0206041c0dd8a9296370b6450a85a10d622c6c29a8021091e0f5472d88ef0e66287258dc4d709ee28743998d8917652c064d48ae10562263c3688a150b421ac422e8e5f0586244a568c5350726008248bc4c10e15211650a8a4f12aa211450e89a919322b82422c9350682115448b884494df06b41928560922f07342138a150b421ac45578a4f12aa0a6c4d488f104d62b8415885ef0586263c48986d11cbe062c18388ef05e20f5402989e503e200ac0d4806716060e844178a6f0cfd211650a8935068211542d0853f0d622abc5278955117a3944422883d14fa26a447887bf15ca21b41358ae1056217bc439898f1ac6062c36882770efa06b418383bf05b22e9c48b4acd8a7e245c6658db8955f2abc55bc98f056226a2557ca19142a16ac3588a4f12aa2abc3a28ab715971b1c22e89e095770b6417e82fb01f603f4069828f19e60a7a55bc86f150a2644559cae1135104a614880ad02512abe49a8a19142a1ac452789550bca2abc4d482c514361cfc4c8887d15461cfc36885ab0d6221e4478844903160c1c127829d16c60ed401084d709f60a2c50e4aaf926a28544d482d9054228643588a4f12aa0b0c16282fd1226286c368873f132221f45518aaf143a1c5443c84d70892008429a839317820f6a558c28f03f12abe39f86b1132222243ba887d0f761b4416c85e5117a26fc477807f04ee2004152887911e2040408381ff040207f42248ce10f061dfc3e580ad0f3a12bc0b88128954b040c083887e953b0d242c84a918e661c4a545c4f7087929be30c8cb8949f0b044d448bb917619fa524c17b031a01f2388cbe70e2128c61d48c44945303d407e846301c9284e24b81c10b6a2d1c4e24a0d8d7a2784224845d11e2062c27b843d0a6a008416183f11bf128261ea8020940b1af427b872893fb244434049f58bee180c44f49f18966130454449dd818e03da4e1c0c71bea03f46d18b76934b2eec54847d18fa22152038c62f00e1264e35d8bc8809b01343e4c7c90ecd262e4668a951add25be30c859087570f7c226840487530ea41d58959925207044b3493980ea0d2c33f406980d22e42498c069196d19de0348676922f01a450948ed80d2389a3c3c0690f0d1d8e03487628bc301a42f0487f80d229ba187c069061d05be034816e90c301a468b484780d232f20a3c069028d182e034860a881301a4204484380d231b23f3c06918751f8e0348ab086d701a41b5475f80d21d7a3e5c0690f951e5603487e68ed701a43b5478380d21e0a3bfc0690efd01be034806e8ee301a43b8476780d21f8a381c0690ecd19160348b6e8c4301a45b8412980d204a223dc07307a214dc29d84630a1110c61e7853a87530b1449282c5187a2d34380843105920e041d486e30d921a644b28973128a25f44b6845b0e7216c4695886d10ea1eec55182df08f6273c2da447b92fa306c454896904ee0b7c14585f50292273c153847b19c63614129887088631c0c35085b904d62d7c2b743ab969a1b8435083ab181615c421887390c4225f2218c3ab0dc21a846058571086216d4492443187561b843508c0b12da0ea44b98b4d0ae21674695886d0dc6259436484310c4316e4492443195460b7c4e7441988b610621d5c3a9058a26a416286a1075618345a686e30d921acc49489a31306326c245845b1366106616f884a87571b8436f86a10022004c004831107550ea637086df0d42283c1d583a90dbe1b8450786a3086210642638423124a06dc05d836e88331b7c3708a0f08620044009841888631b8436f86a300620024263842288332144209c2c515b10ea636f86e1141e1a842ab83a9159a25b42bb82c50c1a2a221d4c6df0dc2283c35083a90e0615ba1d4c6df0dc2283c35083a907571c0c2bb43a98b7216d40e181b3038223841d484c718790ea636f86e1141e2d343518e1b0846119423080b71bc2211a1d3c5b90f290da6056873f0d5e001c2a781c107f227142da8bd310de2a145fb84ad06d20e96618890886d3))) (q (q (ReplayFast.packedGroup 6 0x1b0c39d814712fe0adc4b28d2311222a7c4b684530e761b1c2498e350b6225e45a3897c8927123c26384b7071a00445cd897c871b114c39d85b11bb2383a0a3c9670d86137c39d8bb3112e223c3dc87bf150a1b2c4b4873b16fa2c9c63b8c31120a0e342498931056a1eac4b28277163e051c0fe8e888f0f1b0c39d878712520b0c15882c51202249c4a08b7d1612348a3c3c7870fa60a0c05d82910372070439d8829135e252468889b5057a260c6918891153e38d44d14829850602ec14881c10d86137c39d82c305620b144148a371336348c4488a9f1c6a27b2414cbb3111e2a145be8b27186217bc48c47d391e226a41608ae1118225546888a148f0f1b0c26f84530e76109c5af8897111e225444887bf150a202c4118a9f061a00ec363878715ce1f4c4d48a1b05862df448947d38e761f4c47288fd0562238c5bf82c311b51f4e2ce80c7145606d40df8d7500a22ce413f81f915d209941358e5c836b06d4148828110be22042478c76836b20940da803f036220a436588810bde1f4a573c73b128224a415882c31b891e1e13a8763858a24a213ac73b058a26a46ee8b1b18660b3c14889f3129209d414086d704f60a9c1528851020e04040818201002e1e1c3b18ae696bf348c6ce89f311ad2c6e06382c511c927ce15e82c51305235e4da82b113351b0e26f84530e761a1434486af0d621acc361888b112a224c3ee880b10461fdc215842901a60cfc46b894111fa286c51b897f1636125c2da88c103ae393a46bc8d712f225cc470892512ce125c2da8b3912da2d7c42483ef016e25b44bc85b5092e31e44f9897d18822e6c4fc875504d60f6434149f389be332470783c302d2123c07a8423009227ca5afc9790b6a1b0427185d7188218646cf48d7858a26bc49488e51352125c2da88c10382031c59c88d710a12d4e4bf82c313692d1e3aa8a30967f08040fe87e29637250447e8a1b146e25fc4e080c703822ab2573cab5010b02142884ac18eb2062c183436f8176032c1b74a8788ba1b1a52cc66d0e151d7e3af87788e871d0c5c74a458eb22b0251cc3cf066d28762da818d02f601f431b81d90b2a29641a44a0d85062a1a4f7c4970b2526763a0845d0b5e379247fc6af0b52397a325c1c11775171624b85748b33166447f4237868214fc19086b910da21bc43b880514fa2b943ee8cf917262bc42c28acf16420d6c0a682370b8a192c31545998b3227ba404c3e310fd1da62f885df1419007622d85af06421ae42ad84070abe31843488543003a02bc2008769093212ac3ca45998b32287422d8809147216bc4db82c5148a0ac4160899d0586258c3688bed1241293e35c8a7315ca100420183e107c602c45c38a0d835621fa487ca7315ca31d2187c55b016202bc18748d785020a422ccc9b70b32031c58e880914720b1415882c3148a267449086d113de209e35885af1bea112472f84648b33031c4048a3903220a4413f8281133a209c02889ef0b3207e412789b7058a0a741358a4502aa290c5ef86d119be0f0c232459991ae031c0c882910502209c4f7805104fe26744048a390da216642db8a4310f2112422e80fd031626da2ccc80914721ad4063829104fe2674368859d163a0644140882713de014429f80770b320c6448786b508ba1d0472f86c7124221bc1668ae512c617bc2ad490f88ca107c72480fd0a3a35522ccc0c7052209fc4ce86d103220a04413859916ee00dc22484650276397c4904809838223044878a1d018e2b4c4048291089211942ce827f0502267441387cf066a01442cc80370e1204ec52283751241243e5a98a45121e2834521490f921e0fe452788c1038207d44138aaf8a9e27120fac1c1000e014446781f504ba0772527c8d7038216d44048497138a233c50e8a0d148609ac4db4a0d941a267415889b6941b28344b188c513dd283616089b6921f23040e0859d0b72290c4f786b308b6243c4138dd504fe26745a98a45118a2f7c36889631bca0b342568920921f27bc22d85b9148607041408291017e0da446bcb531489202646081c1018e0a4435482811672209a236c4bd0e1510d635a8ae6813726a457084351432026c52789550e7e1abc158898f1322220c54f846d11ea2782236c6af086a286404d873f149e2554158898f1322220c54f8bd3089222143fb887d15461b442f485a51012235c50e846d076a194430c890f14ae23bc395490f89ee284422a89e088db1124236853a91af187c60b865109ae0ed429848098d5e10d450c873f0136293c4aa82b1131e264443e8aa31012348450e48098d5e10d450c809b0e7e293c4aa89350562263c4c88883153e2f4c224887d0f6a2024477827711e2014c55d48098dde10d404d8935058629ac11e830708db062c478423d9012243c14e409b91e210d450c89e10b62293c4aa809b142211545068a1b0e7e1abc363886f150a264455b409b813608f423188d7143a1aec27b8ba9092e24d4412846c91af10d450c89e10b62026c24b8a4f12aa1ce45068a1b0bd21abc5938883153e1b1c22488f1126a0704236c5b5011e271211ec93508da026c0e084970b6a2714478808f892e16d40e08575005200cc4678a1301fa055411e808e88db10d450c87450136125c22488d7067e278423685b1078624d40e085b5091615d44e285d70632233c1ad824f167d) (ReplayFast.packedGroup 6 0x1abc4a5826b0eb2235c183894505b20ac46188b27127a16044a384ad10fa220c44782770bea0a2c5b387bb0ffa0f7c58f81490806171c2758811129e0c6c3e545dd9292177446bc18b11bd1776491894904d617744ab83df0e9a002c18382ed186234a44a345dd92921d3427b892304d626b4524830711be23bc23183d5026d002e005892289530ac416189471502240a005c00b0bc6256c39f85d70d5e25144a488d705862f4c481858110dd002e46f85d712be002c2ee895b128a248c46b85b9162a07d41b5c8c1103109e613c8b108017002c36587330d5e252c4a289490562253c4a38c57127a2a0425688831bca1ff42d784a906d523fe2d7894e80171abc47f874100161ff4441894512920ac44ae8946801723fc357894b001612a46c68dfb06d523fe4b1895f0e9a237c2eb89451246252456a82b103160c1c4a388ef04ee1b441ea8a790d0604dc4ad8dfd0b6e118c431895691af071c24544a9895230aa45bc3a918011bfe3a789ad149214da1a7c53f0c3e33542ad834f0ca11b360db8c6e82df136c36a8c351b0e02140a1816e8c371b3430d87c48b13201453e86ff1716162406a8644876712dc37083ed0765225625b8b329017119457f447d8302119425f8534824b1b4435a855d105e20e441987bb0f62220c154821b024a1bf223bc7590c72292444588ef0e46282202dc7351015016602d805900d309dc034447388e60a9c23b847d1cdd11ce3de87bb0fda21f423986fc90431d44410488b8eb220865248306903f149c2948306819b0f24066841e9017300c4c847ef860e061416b47d3806a34fa3e8c60d0bfa00423afc4f3096614da324c03909321d7a09bc18900a6025407e8649026e14ea3e1c10702021f8a3d5c16919911d8e05b8ac68d8701445d8402d805a22da324cbe50a75170e18e85f1181917060c5846501f9160e1c588808b0312b45fb457f88be0fac35e8a8a8717070c19a8c5e870f0e2c1c3835a8ae306240bc807c89bf0fbc18a444b8d7a118c502872514ae112c29a42d3841e0b4a249c7250e52112e485824d1c850ebe1ed8536871b07342ce86190b0619044f74369816e38221aac3d505d10d162848536852b236c14a890885cb119425e8a94852b241416289050076247c399890912020a4c14a80c3016a20ac0568913089e24341728a1712310b960d8891306d2153c4e285b912390a56484829312260b04481890d052a01441de8c99118a246448e826b1ca90a561608903008e20ac4608c9912310a4e0c58465018e2c7407e804717e2014441541b587ce0354215414b84be16dc0ec81f2817702140b78512807706d405d82df075e00ec3578493193900ee1d780bb05be0ef41d780bb05320a4c0a581b505ca0b9c16f88d709be114c39d86cb094e00ec40e881f104220145518a85153e10bc6a286f50d8e17043248581068a1f44314403b894e1b2c26f84530e7602142888355100a2a8c60e803b085610bc6a2877107ca2d0c3f782950b020f2c363838717ad0d5643e8c7682970e340a58354871b06d405d82df11ad0d5622581b501760b7c2298ab706aa260c4cd86cb094e23fc72f838d133a249c2ce8999132a0ffc471849711822ce45624355889606d405d84df08a61cec15889b50d96129c5be8e5f10fa221c14c8354889702ec16f83bd877a0aee15882ba877b32144c143af92da06d44bf80bb12ce0b7c4b28dd305321b2c26f84530e760ad448284a716fa397c43e888706ab2014411842f06aa14421c1c2b7057a259a196c1d706f1051e0a38964810b0214289430d892e15c214ac61d19c60ef41d78511094a05ba13ac5b5008a24fa0dac0bb05be06d44f98964836b27cc0a3c2b712cd02ee26f873b028e02ec342888b1b8225b453d86af13d902ee0a384530e7602ec36586d7036a1b1c4368aa316be0cb44bf41b58b5225b45fc82bd092502ee14a8427028e137c229873b1116212c44b888f112a22446e087bf150a202c4118a9f061a00ec36385a112da06d43b1827505061f4c05d82c5052207044d741b58e762b9c47585a10b3a27844f589e7018e07d446081b4852b114c39d86b30706112c4bf86cb19f60a546e1444b87061acc229873b08961b1c4368aa31a46367446b4493856226d2225c3830f0e0a561ef86b3028e137c39d888b111e22544058c7108960a542bf87ea87071acc229873b07060cb60a384530e76259c249832d10d9124e36385a912d90cb65518d230f55051e249873b0d86051c2e1897f12ce0cb436b87ab856e2592196c4930e76114c36181470b8625fc4b383df09be222c67d888f112a1fe440e886d10161b1c638844b052a1fac19684a1059624122e1c4df1766127c2e1896c89271eac24987868f57051c1ef86c309be114c39d888b19f6223c44a87f9103a21b440586c718e2112c14a87eb065a0e0c3d5432d87be170c3e1832c90530b144a047ab893e12845a9891e8f0f1b2c36b88d689271cec22986c3028e0e0e1628492865b101420085110ab20e0c196449387be137c457899f029626d461982cf057a12844a489830dae09dc6918cfb156a225c3fc816d0f7e10140588068828f1b0c229873b0f0e25cc4928967028e25b424986c71c6a16742d8897912fa125c59c826b1092075c0d986be8927259c39d886d1546348c6ce8965056e25fa0a3c967124a)) (q (ReplayFast.packedGroup 6 0x15863b087e68a1b0c442ba412d8a1a04b2164c2c9001514e6462890c88f30b144824147828e25fa195c3090f920caa1f2c80507ca2a4c23c8db88a2b11b436f86e1151112a622f8a96894723c422f88f288fb177c2f887ca88eb1ac42d78a6e87170e2c28b446b88f211d4288441589b632ca1c5c4710a2908e62488400846b08e411a436b8be2177c53986b10b5e0c846298a4e866b1b5c153827b154908561f08499080104ae190845b0806200c3ff877514ea37dc56781ad035617c410a8aa502550b9619a83a906d60cd438382e486d71c2c10882cf12cd0cd638485fd0c1a2a241f6838b06d617f43068a8907da108c19a896708d60a421c5caeb0ada108a172c3a90e16277c2a682e512b215da172c95905c9024e04983d885cb0ea4385841b082a2b4c4b34211842226bc4b387050e021c1c172838b08f911ae140828311010e2e49481c10716122c03b84a9136e2b0c251841f0a7211ac46082910502160a29cc4230d7a23347188aa7141e0a04141837a8953191c386853915a6119447242118e0e1cc415f8909133e22bc00586b112ce27cc1b5847d0bca16ac13b84a3083e108c22483190d8e21b443788750f762a8c57287f70abe31842ad81ab035a1a2c29f84a905be052458f8233054e084408389a31b0a1962254c731133e22bc56189a3078619643288251042213bc1548e63109d128e58e892888fb26cc6128753007626ac46688e486d7259c172c0c711c90afe16582d112cd06ee1298b28833f0304265847d0302119417281191c22322a0adc03b12e900660ec81f08017251400c895503762584005894e81ff09dc16f86d7054e03fc14540199292251400c82c512c100660ad894f11ae25144a486af033e128c4a386d111be0afc06380191206123c72f899d0b3a256c491804715aa233c1b544a3928a0ac44a4419f929e056c3a086af0b622a1c4a2886f150a1d04357819f1291056e4a788d7128a2524254895f0b620b144b086af0e7e056c24784a31bc9056e0ad894e8953253c2b084a902b515864a7815b0ac20f544a789490aca2584247851b0ad6258c4778d8a8ad71abc4a788d7128a1b2c3998de50b3a16bc491864b12b515864a2856111bd159625e815a8ac325243ac894f018e0064232818b101612ec258802113b6058c3ef840f0842270c56985f70ad61a0a207c3ef07d603920cfc19f16fe103a251c6d1081f0ac44a343ad87d6117c20f43858e9a29321aece2510fd0afe08d8c308487271c37a85ed0f2907263d3870282b7006446f414d892e15d42bb80450c29020e0ad88c28033235c00c895f0b6207244b0873f0d5e1b1c4378a8515ca1604041895b0bc621e437d868b0da216b44a38319084a119425382be810707244b0801912be235c2d8873f0d5e1b1c4378a8510ee1f742c088ff12ae020c18c8335029a283c1f68adf08ca00ec1e1896306b60d0424b86bb188622344a38b7f033f30c44a4414d810600644af81c912c2160447f834912ae235c0a6835d033e107c232803b12c6226c45189f70b6a090a0cfc3350b020d244ab83ef081e158440c848b070a00ec4b188a3033e27da1c2c98b00ae01cc0c483ac86bb235c47f89570032257c0e4896101060c642d8873f0d5e1b1c43b87dd0b020d046b5835d08ca01244c5414d863216c439f86af0d8e21bc5428ce510ee1f744368a7d100a252c45285d70ace2c9c37d86f712c61a2c34686cf1136294c1a08db906b62c84216814d070a1f8a041c1c912c200644af88d70b621cfc35786c710de2a1467288750fee21dc3ee886d100a160447f895712962294212842308ca1a9c1ee83ef078615842bb85d71ada1d0c32884a3045e19dc6dc8cd90106332a2b0c6cd128911062eb85670aca25bc32841c992920b144a241c78ab6318429f84ee8033251400c81bb858a252200cc8ff12ae25140638019127a258a00cc945018e071c4ad85af12c21abc47f895711ae252c45285dd10e621b44378877100a29f457287dd037614fc578834103a2073c2c28923163a108c18c85610ab60d7459084410bda006456641bb928a031c1a488ed1246072435086a70d5206ec2118d75198d23b63a789488bbb031c49841c792c2191c47f834912ae235c4a280c713de258c45881c7128e1b444768465152a1772476c3410b52155c357894b0e8221cc436886f100a29f45428b8b11d9071e063855704fe0a440e3892293df031c49ec03b1263119420f86ab0f12248a485c18704de025247fc3eb08c223fa46bc8df08aa255c22e844907d616044a2892312922fc40c588d691ff160420f48d7928a270c2eec6cd15a516060638944895312ec25889da8017116c4a289231292315c15884ad001612a435785dd1cb5002e254895b0e621d04399873f12be2b54158894704ee1b4446f88ff12c6256c00580ad0d5e2b0461888ef129e37f425683d519c234e423185d712ae1a0c1ef83bf0b6d12a600580ad0d5e07041588291008e30c44a38283103212b436888df129e01442548de50e7e257c56a8e54895316742d88ad5119d002e357800b124616043a0849f19d621bc363859d11be25144a485dd0382230425488830ffa100c18c85750d52153c6ea88188bbb23fc4ad4581928a17744af873f11ae1604437898d129d235e4a482c3120517764a485dd12c61b2c39989230016) (ReplayFast.packedGroup 6 0x2a2d9c609001515ae1078ae2843f087c005425984b2002a033c20f00cd15161078614844f089c00542218442002a1b4c5ff00150cce10786168603083c309426184c2002a032c20f00c9018e107806284e3083c1384273841e09ca103c20f040d082e107820a845308a4005406180c2002a16bc6110015072e10781ca85ab083c16a42cd841e0b5a160c5fb00150896112800a85730ae400540438086002a0d7c1af0015088e111800a84cb099400541b98372002a144c2cd001508f624f87fa833b000c49f416d8d7a287a052c45b0b5e0c843fd8d2a800725f400182b1136500561ed8020800725f400a816d000626cc4cc8791123a0b1452086af0da2129c47d80c70522070451a899d13d5005647d82c1014a06744d9816d0d4a1a7c00a829d01be058c0b08a250076290c1818728833b30e40ce4015802a0b0405289b302da27ac22e89990f2224740f881f90342167414482c506ea290200ac2c1014a014411e8014858308f44d9816d13d6117400189990f2224741b482c1002a0a240df8051058a03d452083010d5e1b446f68e5e85830a0c4be423d850225f20b6c00312fa05b44d9897d00060b14520823d146a26643688791123a2c74160829113d6209c47d42c19366000c4be80470506005447d80510b8108f64be8003047a022c23288fa847b25f4001816d818e23ea050cb1d1385022e0e08ad28007000c4be406b88c614d2001c8fb000626cc0358a1913320b1452086d1014202d4061801503ae284c045894481430b145208a190582002c04581c1091609d424b8291138a15d434f808f119e0ccc231809f9aa62a72045c9eb08b61e4448e8a3515d22fb2001c9b300d6266450c8791123a022c52182c514821b443a08a81110623ec50c87410f22247425086b308b237943fe809f015a16745748047038223045098291002a0764352808f119e013c181800308cd027e2ce8791123a102c18c8ae903821712045c9990e76286422c8791123a01ac35989b313a623440448b7f16890226250827710fa221c3dd8aa318d2208c3668233029217d42e386291b96215c28b816d0ed501ae4be806b011226cc4cc8a430dae2864162884308b627aa035c9b300d61a7c352809f12fa0a0c1408c39002a02842b5825b0115028647782ef03ba2fca04fca1913662664050809f1481033e12685ba814311643598791123a1b440448e5e80d7286435989b313321e4448e806b08b225f41628a410da21d0472f8b7f0b3a16cc44188fb038223043fe8d7505220054056854f1a9e102a035c06b1366027e162897c80d701ac044c5a913d501ae4be87911482266436889b30ea209dc035808911f6062c3838b41053a08f427d837314d60eba045c70711f50226160800b14321e4448e88ef05f6022451286bd09ee27ac22d8bed146a07041488bf303e2014c067809f014229da044c791123a12b435983df011228d45a5853f1cdd02260e081f100a623ea035c9b30582002c50c8791123a12b44cc86d10e1a09dc35989d311a207344a48a3503820a4405689eb08b601ac16c88ef05de022403f81dd03ce301404587b7107a0a7c55d8463144a07141a08e5101ae1fe42c585450f76391c315406b88b6070414880ad0f222474256806b144a0f7c5b388fb0bae23046ba8707002a079458a406b8ea213dc035872b049620824a4c4ad0d6614fc2f786fd10fa220c53e8a930ffa20cc00e8b03035606b45ce48438d661e4448e8a41129226c23e3c6a914791e464be82c313651cf60e0827f05211c4642181510e051b5601086b7972e14d2102c0dd01ed07562aa81d5040a069a289c07b02ee2c1a1b2c46107d632fc54a83c9062108e603c81f282130c44210409987c21acc26d86d506ca1cf438886c70c4621b4437887715463084539882302861adc60a823912ae021428987030f8e1e4400f811d01321d94631810892b3187c2d2871092af117465546d38da631620dbc0c707d610840c589dd15a603740db8b3092ab1e0c409894f89da02124a5c0c7075922b6456899a92932f7c520494781f6027c07e49458582002a167c54d0ea62d3431885d5057a0b3c73c820705c208ec395851b1b1d24f604d8972926312c454445c3876e170a214cd410851248e2788534920716e465648ff91ca0b1447048ed808a237e30189f484cf099c00548d78bf2181c54448cb8ea63112452c2cf00151816302800a8fcb23943cfc2b111c508be32c822f0ca11e7623288e0889713dc22547118e221b1a0b8c7830f3a05c2131c4ad05862462085c46303160fac4e1409d8076117416f82770e661b443578bbd1bca21f444385a90b621eec551882304f60a94153814915da1c4c11982010fc218a4131884f109a215c3f287910ed62a4c0b6810b013a1e7a451c4490a69206625a88189137232c5188cdd0ced2236009800900220c4a18bc553062d06f60de800a91031a046ca83b187b20ec403a808d160a077240cc8190982307a40ccc49098a2742329c73f0bd2194a2e4c5450b9115ae3a888210ad61ca23e4c7331bb62bd23a1c5b1150d0ace00582b312c91c1e0c58751060d1c064bc85af12d91b3613b82df163d1ade6c380850efd19de1d48a328c97127c35b86f48bbb1ba417687268b0717e46e44581898e2e022bbc2b3001515ae27d829c8acb0d041ef8cf10b09))))) (q (q (q (ReplayFast.packedGroup 6 0x220c3fe88d1110e208c44487b110fa1eec3da86d1114224ac38682771cbe0a643c282d905b60b7400f82a9020e0a8c5468511010a38e408e811f0ed61a442058c2f0fe617841ac87e304320f2c32687e885471c3426b84ed102a1e0c1b6819d0e9e134a00fc4ad12ba220c3fe88d111121dd444386d1114224ac0ff82a304021e343c583e118e6308c52d801f0ab220b23c5c4ed102620443b2878b0f951e3641184ad114224ac3d08085137a1f8c3c5c0b11c311e1613b82a5054e0a7c0ff81fd020e04040e987a9101e253c037429984ee0a640a080d9054a0a9c3c6878b03fa041c4aa457d8d661164256874112ba220c3fe88d110fa20143dd86d107f22284495842707be292c5b6897708021674058831904ee296c29e8559127615d455c833f17260a6415281ff040220b2194c34910550a5646e8929058a25041588927058605bc4a28abd052a166425687330d662ef444187fd10fa2a8c3dd88870da22284495827705be17d4366828b029208cc02c82a704f6080426b8107020621043238759038a18a42be893709d6118c409881100421d943e583b5065217cc3c2457d8e661acc22783df1bca15f452d41c5909e21543b2880f016207142754841833a1916462892e869b1f7c5604295858a250415889270da20b0c0b7894507f2236c14a834d0cd224dc1ef844f04ee1d4436884ad0d66228449582d911de0bec03f88410ffa2a643f68e8511a21004058892f06920c8418d882b127622c46c78645068233e4237866509ae306430c8bd50a6d210636887bd11060a9415386fd03fa041c08089608ccb113c54c883f17122e4a1a6c669126e113c3a883f9060e1f7c4a884fb0aa2198433288410a6e0d34415892f17da24cc49d46698ea20f5447783070cd2254214ac7510d7a13dc23180210a6a26b41ea83cf0529236e4a0816f095a067439f8e6911062a7c4c6892e9157115c5728a73114a0b440b784a106d70dac00e489d815a02fc0e284a102dd20ae49785af10ca16c449d88b103391d263a680208df32094148443b887616620c0c18102dd1b1602989471ad117764f68a9b144d0306060816e817305bc26f80b88b3316644c044bf8966248a228c4bf02dd0dde2288376830b06140b745998b32250a2bfc18d141114e635e8be889a71544395444180ee15fa170c31910ea1fdc43b87dd175611020d2c1a505c10e963ab846c85270a04501416f92020a4c1d28905077a30cc48f86af0e8205bc48c85ef14ce220c54f890d08f316bc543416f921211e448e826b120a05bc48988db018e011c2dc88c1119e20aa23cc293120a30cc48f87410d5e0ef41d2899111062a7c3a1890c87fb1abc2f785a10eda299a149c16f1226242448289010526236a1b3c74908d905be484816f120e0ac4482416f920a05bc23c891f121214e44a242958df2134a0b7c90906ce247448085b708f2247c135816f12421aec2a8874f115617746ca86810bae241c36286d111de02341ea8d91121a16bc1fe81f882df240448e8367052a245446d816f0316118c48283ff0f4e20ac05a82048f4f030c02880fc82df24141de836708b211e448f849f052a1b2c39986b3113a09dc16f895d10fa221c3da87bb1546208c36682a702de17d460982330b8e27643148d0f109e1e9c0ca47078d96186431b8a9105b2222a1fec3fd12091b166048a010dce274223cc47912110ff60e0891886cf24241fe86b308f2247c1b387330d8a2c9c4418a9f1a562432362c90508f2247c4a285e90bde247448c86c50e0e236c48085b9008e07d441547078d8a241423c891f128a17bc48c82830522070448046c5920a0a3c38386c50322236a383c0c311b51b164828479123e25142f789190bd224742eb882b162a16e44804367920a11e448f86b312420d9c24f874108b20ef43688de507fb16a44864367920a25141b3891d120a11e448f82b10a72241a1b3c6c50ea2241423c891f0d661c1c17682f111de241c3ef83d5031a1b444a2827712020d9c580891907fa1b1c46d8449026d1c1e480826b0e0e236a362cc3111b611e448f873f123a1d4448286b30562062c48386d104ee1b144808b0104d6246438388ef07aa04dc4868463122a26661ef83be87fb21bc5428ae510da1acc2d0853f0bde156c54983fd0df9262e126857092ef335c4a1496f8c6e07645114963879e39324adc45f09620e6a20ec95b083925863b585e092bf2fac2ba495b87920ce41b883cf166e328c29d495784920c1a02bc00500ae251a4a6c5b917750cf620d80330679252630684c115f124fe49f8a710e7226dc3a284f30e7e26d425983710dba1cc432389491cb21a7424983db0ebd252639f89b505a224fc59288e5118224a249fc7310e7e26d439c89b70dba1d14259870b09e6191c394872b0d3a1aec72c8a8300f624a44b382d1022a230447248fb89662a22468c3e3015e101245dc0c71b991b0e1cc839d0839002e361800a842337c4005420f841e08423f7c20f0fdd04de1078136829b083c0a648439176002a1d3c3a70015095e12b800a904f25dc005482193d2002a2b9c57300151e46505800a8ebb083c72542e1841e0b82315c20f1975185e1078cfc8c2b32d40054613841e3972308c75d0015183e307800a8c13253400545ff841e34ba104c20f0411091e10782468bf7083c5ad45c595de) (q (ReplayFast.packedGroup 6 0x2c405788ff06fe26ac1ac8b0d04ee0d9c12e8633105e20e441b88330cfe1eec3d883b5163e0cd402c802304260e3a1bfc6d7064214fc1ef8ca5194e10040d585f10ed21fe455284e508fd066e4d78dbd00ee268c494845b064222bc4cf853f0d621b7c2fc85bf0ea6066c2d986830cf2097430c89670e16123c4f98c33025602b447f83590aca26aa1acc57108c62c1a0cdc3210d621b7c2fc875306b219ec488870b076a116c24785250a36066c4d583df068235c21acc3d5076a116c190853f0dbe17e43a986190c66330403e8341135613e43858525033710fc06f88fe80d3066c0348b9b010f0b14492406983360b2c16485f90dbe0e940b6859902de0d64162896d1bd222a44b485bf0dde24940a3832904ee0b7c4bc832106ce20bc41c883710661eec3d886cd00b20dfc01181ad00d20cd41dd804a804709dc16f86cd00b20dfc19086d7043a008c0348335010e012e255838e80470c8405880230256012c25582be86ff0c8436b82130be20cd415f80b10096008a1b3c3210a7e09dc36b845b1bee11d456781ab042617c436687bd0ffa1fb410a880886b30b144b943298bf20dcc2a68902859f15042ef855c857f0a9415381fd0f85097e1278cfe83370b140cd816d0ea62b641e7892504d61a0c33f85b70af62b0447f423f8d4a1c2a0cdc6070825062625e846506fd05b60b68189058a066c27985828337066c0b687530dfe2cd411f419b8e1206260b6819b058a06241e7880d09662b620c4c16d11fe062c0cd87530ebe0624260841283131d4c0b6818911fe1b7462286ff09f61f7c03e867f0d0615443918b410b79062612f8bdc82db05b40c484c1101906260cd8a8902da12cc406416d8312066c36e87530c0e0afc4f88a8909e628bc298853514ae26a44d183b502da08fa15fc60703360afc27b84f314c211544ff42bf8312066c36e8753145e23fc331845508b626fc2258a1082db05b424941898c8e062427989fb03121464406418988921b743a98189076a149447f84650cc608fc4d4816d0e4a197c406416d8ea61b7462289930e3e2be40b685d7068226bc155c53f0b461ae41908c0c847f1cac32f8af883131d4c0c4872b0c721d4c0cd89f10a6e15c447f41898ea6066c11f89f10a6e062447f423f8ea608fc4d484bd08ca14dc0ab82bf031d08fe36e8753132611240cd823f135e27c429b84930f2e1af438f867f1356175c4d182a396aa0a6c53f423f83361b743a988cb129223ea0cdc6dd0ea618c42fc8367047e2be415185250cfe25444d4819b13450a8e3188753047e1cac151857f11dd0a8e4b3823f0dba1d4c318872b0bf21c9434d85d5055635ec72188ff0cc60d9c4d482f702c22be4262816f091e264c2df870d114a0b3c5d18294847f13ec3a986310bf208fc33f87df122224a211fc5f90a3620320cdc6dd0ea617e433f823f0b7e0fe44c987250e561a6c34f89510baa2be4155821f040e123c2628007033605bc1698d7f052202b414ac99f115e27cc09589ae82db1d4c36e816d05461cac4d588ef031a0f5413785370cfe17e414a42a389e613ec3a986dd02da0ca45308607079e0a8a194c5f9101a17e43a986dd02da13ec28d82a38cfe244449b4295896613045304275823620620dbc051023b03f407a843719d90326354802717490226064816e80e314dc1ca8300803f007c49a8929058a25141588941124e1abc0448071033a1cfc4c88883153e24bc2d886c7010b24bc22e81b680e309d42cc8329011224a41588927058a250436886af128a007c49a892f010a06dc03887c9023a0a5449d41b7925e115449b88dd036e042a038c2750b320ca404489290562249c16289410da21abc4a2801f126a01c43638de510de123c5428a6715ea175c49d88d3051e2a3c4124071925e022400f89350b5e24ec0388295891e23740638a95104a2b4a038c92f125202143ac82750b320ca404482b1124e0b144a086af003e24d4579887d154601c414588dd09ae2af429a4071925e16bc49d84970b3a1d6425d84b1134a3064412807107aa14b402b88dc810b09d42cc89290562249c16289410da21abc4a28085114224ac253899d013909d6194808912520ac449382c512821b443578085003e24d449788dd04ea21941e0892f12521d3c1518abd126e19a422a853b091e047213ac01f126a2374063892f12521d3c1948089058a250435782b1124e25140428275127617bc5338883153e0d6414a84fb157a202c20789c286b316bc22e84a710e6334c735893684eb1544494874f0c8e022416280850236007c49a88b1092e09d41a48da111da0fac15189a509a20a3c20f432992520b144a087330b321d040448329135a29243348748865324a416289410e6616643a084fb12520b144a087330b3202243a087df08ee1cc400f893511ba031c55e80f70cd2103c340867f1386159c21042958d76264c62e8294854713dc1c2844113260a5659b89a6823f1abc39f89910b621db2044c01f126a02144948945058a250415889270112237208ec6af10ca3792044c4490da21abc450892b08ca11842538741125e37944ce8329013a1662042c16f058624a200fc929058a250415889270da20b0c0b789450d660a5422c801f10ca397a00fc9290afa007c2cc84590d661d044ae88a112561914044401f8d661164256874112ba) (ReplayFast.packedGroup 6 0x5ba09ac13502dd04e609c816e82fb05f40b7417f82fe05ba265c4cb02dd0ad615a816e85970b2c0b742c3858605ba059c0b302dd02fe05f816e80bf017c0b744c9899205ba097c12f02dd142e386850a85f31c3417c40418e1a0102283c70d0a0d0d2e386834a8bc31c3432145098e1a14222ccc72f0b31176639285988b7b1ca42cc45b38e4e16622d1c72b0b3113ee27d85988aff1d442cc457d8c761662280c5010b3115ee31e859885e70bcc2cc42f585ea1662178c2f10b310bbe177859889fb13f42cc45038a0616622b3c63f0b310bb617685988acb1c842cc45598e3a16622a8c6390b3114e631885988a6315442cc45158e3e166227bc7230b3113d638d859889e71d3c2cc44e38e8e1662269c74b0b31131635d8598897f1b9c2cc44b98dca1662249c6bd0b311246374859888f72a1437d44738d9e11ca092c5ef024911e635c8ca684871ad412144778bb2186a236c6b11339112e3578de488871abc72f44418d5e1f221afc5b706bd06860d08d3c883b068471e416d875205b2209c6b108f10c2635c8d4a809b0c24026440f8e8a1d0a0fac5b903e9101e3658a9087df0fbc5f843cb8e72306a1e0c6af18ed0eee06587ce8463099430a419584620652163c2c9058d0dbe4d483ad02de0a241b789a2875b1ccc2568385814a268a1b7c36f0e761ce4399837f86ce26d21b7c5af1352267c4578d2b10de29cc5728a8515ea26d445583671866179400e42ab936a26ac45789af13460f7c6de844f06420d0411b82ab06b638d43eb86f319dd0dae1b788b8814f039464480a686cf008c0ce434589e6166219dc37313f10ca62dc8328810302046a6432992e624f40e0832903ea233c33988d2865325cc0e088c1155e21aa169c74d0b310b4664b86f6854313dc2cc4299858605bc14c845d13cd0a662cc8a210d7a0a8425386af0c2e221c4118883153e21f43dd87b50da22324363893b0b3a09ac14c853910762f645a08ca90f3601f46ca871913590a6613b859905b218d4153878502060a62151ca350892047c4f340998922026213aca1507be113c16c89e7135e09d450a8df312f209f60118a370d9623244e582b1128a0b0c131899502de185c5f78b6504ee02c443e831b0f762a8c15283350b8e1c4a13ac73b0e66008c51b42718e061f8c3b2820104fa3042049c0930cf109b61f684650962107a12cc321089a218a10ec6370492165210bc21d042e017459f423f818e1194569423b8aea0a4418c80ad1b19087e13a816e83ff12e40b741898d661cfc36889b082db11b430685fd0311020e27880830919054e25d8b3c80d713c4035406992f2101c4b6402391fe01a4165816f02a6008c370875309661c2a0a9c023096601a416486e10ea60b1411d8965146225e44b685af043e118c4ba81ff127a22a44b4846f02da175c09381a9124a067c135814b0b6e2b040f981f905f2075c02884f502ba054c424423b856e01a210fc069056e1d4c01184b3146201a416281ff031612fc29a84f50fbe14ec1ea807d069237a40b68599158209341248979127a25944ba896d0dae113c1ef8277077e2efc49241ff8ea6008c2598a3111fe11941d9419b84022182034c06912cd054e1fa848c80d31d4c01184b3146205b447f806907da11944a5841c80d323fc01186e10ea612cc38585d705a20af40348a31135e026c00f81531356066c0d481911346067c2db81f903e60144196419f889e0a8a0a9c4f107e2118c2b1848d0a6a054c08a419b8ea6008c25986e113e61c2c2eb82d102de229423789ab134622bc4cf85af024f0f7c358832108b6157c41c88370f621dcc56e8d4b080202c40578127043605660ff820110fd01a63a9802309661b8403489670e1619d429b84f51222007a034c8ff12ce15c412e801e804701a401188e481cf075c0d3402381ce008c03488d70ea6066c23686e3097a0564232819f0ae226ec12c80c705a5039e03488d70ea6066c25e8515079e039c29d40238ea601a446b819b0a2a0f3c011823a833701a4011875303362a241e7821f04771a0c2db8928843f01a40ac819b151227c410f875311fe0b44452823f12520f3c6ba826d00c60cec1d1421f80d2259a0cdc023033616dc03489288427116c5398ae506d5066e0348753004618bc5d0867b18ce08ec10f827112ce0af4103818f947e138c320834882b3008c3a98a310c02125c02284c1097a32b2011c06900461d4c51889f1097a0ca44944131915e267c29f85a10d622a842ad80cd835a1da2011c16d00d21d4c03b8023151227c43038b83033626a423686a302b2033420e80e788ca23fa066c45f075a2aa4218813101ce03320acc06902da008c54486070ea6066c4d4846d0dc61a8c35083cf12d616f44f8823f114a0b44109867f069601d403d818f16d6117c0ac418f80d205b43a9841d08ca063c1a2421383d607942fd8291034e0dba0cdc75300d205b40118a890c0e0f3c4b585bd13e208fc03b83f912ce2294168819b084e084c6ba833b0746018c4d0847a842711a40ac419b8c0e1d4c4f8870b0d4608fc5c1819b11fd05661e7860702da27c43a984310a6205644888939031d066e4d584631cfa10c42218ddd0f81008e0b685991b7a1d4c1b985bf0bf21b7c28a89af0d6226a40cd899f115e268c2de832108b6259c452870b091e27cc6198295015a))) (q (q (ReplayFast.packedGroup 6 0x375c1ce85d7091e26a45d7814d05760a8471b822486bf16741ce85d7091e112423289a91be62ebc15d8225936a11ec45689af1ce6268a0f1c02303160b0c0f18465175d04ee2c1839d0bae123c01189671582062c112844908ca2ebc09d872d04ba198c4bf425d85e20bbc03e422585b2062c010813709ae059403e82ef12fe1ccc32640b38b0617dc160837d005a0e7401180b30eb209ac560818b0d020f5429282e903c60b3409c80f702c201f4177824903e606a46de897f12f21ccc31e41e385862ebc05ec0c7014102ce2c185f700f600b42eb848f0046259c059867305a6149c2978dbd017a0534065c0c70ced02ce2fb8967073a01ec2c1837d005a175c247802301660ed428d852501960dec1f785631be626a40b1cdbd055605364d485f91345032e14081b105221e245d780be817b251c582837a8167160c0a5807b0ba217342e785f706fa0e742eb80230d022444059851908ca0dbc5d785a30bb205840ae869f0d3a02f407a80bf12cd02f60f181e901e6069c055837a816700840b180f701f60d7c0f181e906f6069c140896680f7053433580050bee0df40168583073a175c011807700f6239402880cb01661464232846306de2ebc2d180bd01ea058407240b381662392065c8e500a2001428e81810a522ebc0628d6f1aaa32344b3407b805a01dc0a6866f0cd6167400285cf06fa160c1ce85d7091e008c03d817b0a3a0614294818b01c22ebc21f88e1019606fc148869f0bb223a4112407b800e160c183807b03ba097402881db03e2058447c425d800e07742fb837d0b060e742eb848f0046238416181bf175e07c45f980cb163a01f46d3825d05e101ee2fb837d0b060e742eb848f004601ec177824903b6238416181bf175e07c40658b1d1b4e097622482258cc623f20edc00500a207c40188a28829b001c0168583029a1d6413586811a5a14b44ab81dc829b17dc1be8583073a175c01188e500a2053429485250a32149c232836f0d02168c5d78911017a058407a414b82f2052a0a6c8e5016605e4297814b8a5a27f2059c7a712cd00b62c185b703b602cc3ac86710ce6149c29788e50876052c029802d03f1052e472818f08760dec02989468167076c16085cf06fa05342c185b7073a175c011822504ba19d429683d50a4a063c21d830705d21aec1bd86bd11c2072c166814b01662eb403e46bd85860fbc5d746bb9a5a076403e8161004a238416181bf175e07e40658677963a369a21dc18f11ca10ec1bd805101fa00c40fc443b86be03dc06d80dd00fa0d240ec859486bf02d44b3425d8b6e008c340826b04ba2444472857106de00840b184f901f60d241af436f891e11244d78e61136a268c2d78486844b16dc26285d90b66146c0b289fc83b7160c2db839d044a0b4c22b843b03b600240088316844b160c0a68023073a0ccc13285b7044a07cc0ec836f0eb215dc524888b0d020be44a2852502c2238407b80ad073a175c4bf86770cf312c456c4677891e0f04441806990661ff4380806912790dbe4b38931135e0dbc4da414d8b0616dc1ce80230c0a17dc0a681c112ce1d641358a1d060e1a041ea82e9059a12d456c414d873a160c2db85f70c0a008c33c81f903e6075c33b8759029a00a418889670322239233bc5b703e6075c0ec81f9092e008c34086770a3614b41ea8525060e01f40b0815d0d76164434f814d005219a44e2876306211aee44683490906230a0edc2d308ae10ec26281da8cf317dc3028583073a09ac33bca89004612c425a896711ca053408d833704fe3752331c6af0cc519a634081f907aa0152331c6cb0e663342326cd07078119162d4856a8c8715442d1463d8a7e2dd22fcc6b31cc234ac4da886f0d9635722c1c01f124915ae39986cb0895121e357847b88f62bda097c02102ce11940978487175d1226199894488af131435084bf0972076e4468590806b00d42db8086806b115c2628755169a14c42d982c505960b2417887df05de01f432182ed0bb219ec6ca86810bae17e4046897108de122427e83490b2a160c0ed856b03f206a401a8031167624f44b68965115225a44bc8701024e25d2087c011021e1e4a104c209048e164a2c1c5531799115e01184570e761d5432182b7058a25944b687011cee2a1c436863d1546160c3228924894b17c4252805d063a1e62322c5b704d619ec30c85f48c87008c1d4889b0c02011452f862f0125115e3aa893d14ba19dc6f98457058a1c0222bc2cb0046115c250873b0d8e21bc5398c53058a22a44bc8213059118fe2db8b488c7b21b455184b70dc20adc4b283ed00461cec3dd80fe8c7726bc39f85af0d62116c57b83210bc616bc3588ae5150a156c3458e808c7311940608451083d18de06088cc8c6b12c456f4633868a033a0ffc1ff15bd18c606084510849163e2e5875c8a0f163c283461b8c32135c2ec46158af61762266c4cd0e15016e16f805a819f176406785bc82eb14d452b817500f9060e0c184b50a6d181e160884289a315442d942d58aa201f208dc11b05a9133608d84cc899f046c26842cd82360b32068c11b01a105be08d84ce80cf046c033406582360192031c11b00c5045e08d8116822b046c08a413d827a05ba144c28902dd05d60ba816e8307060c0b744c3898605ba25ac4b502dd05ce0b9816e827704ec0b740bd817a) (ReplayFast.packedGroup 6 0x9540d48216826f26bc2728137058513964d78ac1096b09ac49d4137935e062c4a284f304ba0bc413783d512761cb409b84630056019c1d0839f0cfe129627b8536891314dc016867e890b1abc2d2861f17a62e1432944478a621a046ca83d5043d10fe44e829088771b1c24788a2883709741ea879d0a750e2639982d91766135c3ce8534848724940f783891ba6212c001897f0e6622a44b4896d0b520d04363886d10de21dc5518ae5150a1f746ce84070e2a1864312862709ae106c4bc853f04862c84190897308ca259c0c587590a6a123c1e0441b8e6616e44b3840d948a175c5934389924a00ec01180030e72187c38988930fea169442586870b0a0d044b6424389d213945e5876b0bda0e2412141ef88aa25b20f4c57f0316014c12e830704d60a7412d81ef03d213ec2d18a830b76357c25c85bc843f1314298825d08ae087a1cec46309f638121b7c28314d10d7e1db84a4869b21fc55286db054d0d2e15085bc848f14e42ea4207850209fc352869f040e091c12285b2850b0a1c1428848867b14c42d9430d892e131418685450afa12e4175c59102c60d2210fc53109e616ca0f1c5b113d9015e20d8d46804b062c3ac802d004609ac1838025001a16e41ea8525148a233c12e82e9049a0be40b080f70272015c51c85790c220704166405788362b242b74025804a008c4f6805703c6116c50d810b12fd078e02b8023146e20f410f87d70f6e27b42d7818b0eb209ac183897f128a0ac408581e31336286c175827706420ed4163ce2f1575015e0118a37107a015c10fc023005a27b413587590a4a118c33f863f144e18641a0815e804b008c51b8dd713da123c5398025089211942318a1b10f6289a012c023146e009402bc05703c606be4a2897e804b008c51b818b0eb209ac18381af02ca05840f18513004a230c163894507d60fcc06841af804628dc6eb818b0eb209ac183802d05d6146c1ea807d04ba0ba41268249048a266c33d81db04ee1b5c2db853f00ee1fac21f8d5507ba037421e885f0d3635ec0d3821f03620b340d742eb869a1f7c0c58759005a008433f82a1049a01f417c8577026e089a02bc18b0eb21f7c183805704b300b4010867f0902142427b405783160f5412c8d0900ae039212cc7df005a1d640c5830707aa01f4126867b04ba008c174899b0dae09dc12483cf144e0d242dc8bbf03b60ce451b8dd713da11544bf85271332286a0f1c18b0eb2089c1358307004627b42ab816505e20bac0b08021133603dc01283cf04ee1b5c0568139067a0b340f18527016a120c1bc8a1b11860ffc12c8a26844f008c4a041ed805a19ec295867c83cf2b0416682e907aa04da0eac2cd00ce0ba41ea89e481c31a8c25f84b901c104be52482ef025d0386008888d0542124c21e844708c6168c0b080e082c70a8424985d882970a8424984a8825f1d6428e86431491042622d88ea81e7062c23289c281db12c423280c70012004c0088315021100b6016865b0cc2160c011839d0b96058c07981f3049607e432e865f02960ccc4a288e500a601f42b889310bae0a245d78481090a120c010836f01da14c409781dd0a2a0a040d186ac829707e40f9814b00f633d42ba80291389058e01686610b96196c30c8583091e008c470896715820b64021853112fe101c059cb090781010e126834b03ee0106029825c805b010c470858300460e74020896704d62b04059802d091e25fc33c8ad9096a04ec39983c114c605364b6893d0b5234aa09dc02305da097416683d5044e2792059c75912cd010e020802d0046010c3ac814d05a5010e011839d0b06010407980b30276010c4a283330b72052e11f88cf1182052a021c023073a01040168043029a168c2408a88829b0e742eb848f126226a44d185a90bf104ee011839d0b06010407980b3005a0994337833303ea23046258575047e0cda021c13b00460e742c1804101e602cc016804304ca19bc4888675066605940fa88c1004211940a5cc4b1389010e011839d0b06010401685d7091e052c2ce85b90086073412481dd1262004c0a689a9090212142ec8493135e268c53f89aa829700b4059858300460e7402080f300ee175c247868103e607e41da851b07aa1494124805100fa07740b081a3002610fc25889a9138a37cc0b140f383820ccc0dc4043827602cc020802d0b060e742eb848f0046167433685b90666010c0f88931029a2a242408485004217640798aac827702cc020802d0b060e742eb848f004614740c0818b029615c42ce866f0b720ccc0218931029a2ebc2d18485049217640f8869f1a0502ce020802d0b060e7401188e50eb209ac059852d0d0216e424440b384d61d640118307128a0ccc2dc81c11b4a19a4124800703b901ee2588d0c808300b42c1839d00460df42e782c10b9a01ec05988e111ca1d6413582c300ce2ebc09d85290a4a207c22f8417081a1a04023837b05060a4435681ed0082025412e413b8b0602cc472826b0eb2238403d85d10b9a0b041ce845107de019c1bd8281036219a40d381d50cda079c4458a49012a00840b2807c816717dc1ce807b0b060ce4160837d004602cc2ce866b0cde19b409d835f030214a42938bae86bf0e742c1837d0bee0b04059859d0cd619bc336813b03c601ec19c802306be008421d8527818e2c746fa8cce8877)) (q (ReplayFast.packedGroup 6 0x20cc2c38b03039a06a40f88053059a04d403dc4bb00f503860088061014217bc02f801504ba063417685830afe1cfc2d582cd01c60384224846308be04d604d822511d5038e14c80a080c3004402f801504ba06342c182f1053a0bbc176857f01c609d41ea8489004214dc27a85150a72251409c8135053a018417b4139896212ec4b84061831a014c3968061044625c40f88483179e0772071c01100be005412e818d05da160c2bf80a100061cfc2d585e301c62514070813588c62382070c49314ae2b44010848f076a1bec44287f70ca2186407085d881c7251409a82f511c1004602f801504ba06342c182f1053a0bbc176857f0142038c09c800302320f5424480210a6e060c29c8449091e130c2288009113e275400980110da2360440b413985e60b0c470812588c60d6409c817481c730c400a405f802a09740c6858305e20a7417782ed05b202842bf84d705420d142b284f70ab2017c08b813b059a0a64001827502320f5433f825908920c2407184690d1e14fc2f7807f0d6a239c44c88e311e623ac368827706822edc239877d08520f741f3830f05021ab42aa81a31a1a07c41c08049024a06b443f876104021fc415283cd0fb21ef2092c6b5024a066c607430f83ba2fcc4294309853a1cb401583a100cd0a6616685ef031a0a6404d82f511c623a408f88ea85eb063417a42998b561cfc14c84ad11e6099c243413b80be160c27b8345054204ea17bc18d053a04d423483d504b104ee00a825d0afe25140c682ed027604d447082f588ca1b12133c4490d8904ee178829d04ba15fc1ea867f04ce181c09d8d0c826b000c574897512ca25b449e84550311017e00a825d0afe160c178829d0586156427b85650542063417682f300060f5433f8259005a106c618829d08d21cb402f8135066631e42e680a685e730c4161818d11c21b14232896512da231449e41c983160c1c1358b4108c61adc4224195854a0a9c0fe819502020722147c4c514aa159c0ec859a823316742d08118851b131425c857d0b6508de25d84308453062c23289dd00e6042c072419f88a2022420f4181889a0c841ef86b914e62b9456d821506120c3a0bcc7c50d1610d2076c5310b6e1a0200ac8e5002a1194494896707de00544948ddd01d901c622d85ab0d620d0411b864f0d8d00564d180a1125206044da8023000616ac11485e515862d344d4899f115e259c61982bd13e600544d5819f098a0bcc146817909f617642be89f100e21c2a146c4c5014e0bd42b3857d0ae201f4105805301ea371c147828d01cd0bd626285b30b36092417b42f387be116c190853d0f8e11e40c884990352049a00ac02315862d3424982a108c60bcc0b185bd098209347218a71002906064d4892903020b4c2748002853316ac17a427d8542124c2488163053216f20c0c9a9045202844d185af08b60604112c4ad17da1a3422341819352268c31d89b312ce028411485ef125206044d58349033e13142db85310b2a16440ec86a10bb216cc15d84fb05ed06064b380bf030226a44d1863b1366116c05085af045217bc37789290d62124c1508463160e14d413e848f044913464378a7315ca0072114c229080726d4155c8a512cd08a6494822912ce06e447280ed88ca031c0c88aad163a0a44703841f0d4a35bc07e80ed05420d64297861484530aac472420d841a08a2155c50913660b4c4948ad5014226a42728967037212b437786b1134616bc190845b0572260c3688d390bae134429f807708060d0421383df055610041da87f9196219fa201c9ab09260a8423182770a3602b420187731c2a1a5a28dc2d306b20a442a886a502c514264d484e98c76268a1fdc3fb0ab51396144896689a314c43c840ed897603b225ac0a512d90bd625682f4888f17bc1908d810d1611e217ac44f0e7e178c24342f395862d3415081630a6a262c2de42a391fe23f214cc24d05ea01f213ec49105e6134213ac26b0b6e04662bf84468147028c08c853284df073c3c042638956017418d8c2907721ff41c7421785da16ca09bc4b3031601aa050c979014228dc16289ae814326bc09b8a350142085c4378a85128a39ec1614255928a0ac430b4217814204dc51a86af081e279a050c0a110de0952050c21711ee02840638a15095a04dc51a873f135e2a14734894484ab23dc05080c7142a04dc51a898d13cd02864d788f7031604dc51a873f0d5e251415889951322220c54f82a31276279c4c680a11429085e16189ae826f26bc16188f704aa085c09b893b04c6288413a80c708ca2c747244263935e23dc12a82b1132a09dc4a2821705b204dc39986cb0c8e1abc4e588c913ce042c50a826308b62a0413e844b10fa220c1f083e31b7a1eec55187fd0d9a09ec1198715080e052410081c50c51096612c853a84ab26bc16189af128a129c09b89af139623244f3809d0562265210bc13711ee26bc4e588c9042e2b044a282b105862654253809d13cd085e25a89ae826f26bc25a821711ee04dc3a089af09e60ac44ca86af05862dfc4438823094e0c1c0b48b0f128a154414c85a308a6272210bc8f7026e1d044d784f30562265435782c316fe220c54f88890f6221f43dd86d10c8e272c46482d904ba01fc1378277128a24ec15282a70532014c10081fd020e040443982bf00de16742f987b303f2) (ReplayFast.packedGroup 6 0x208c52988d1064e0db43b087cd0efe254c07084dd06860d72093c2c50021048e249819d0022028429f85b30b7a18642818e3f053a073411c4073830e1b12010c493169a134c134829d04ba04e2008c007014224a401081271346004403988e5098a0f0c3a285e508ba16bc358899f115e103c049886f10ee21d44da8a7315ca208c3fb8b4d003a06ec328822f135218644b380c7163a083c03485d902d6135c3b5851110ae123c67381c680e7268c1e1874501421794323845d0b5e1ac403c88f5027621bc43a81a915ca1fdc56786591352093c4728967018e08e40fc829100a2344a008c8e51252000c00389a308ba02842d781270042024c4da8b4d09c601cc00884c50b6e14c42ec8165122203b46ca83d9070629c2049c6b102ad01ce4948003000e268c0508021169a138c09189a912ce031c15e8b1d02c626ac09885d70e16131c4ef8539012605cc6ba8291067207ac33f83d900e628b453885a282e71aa410385d48263031c58e89f308ba16bc358899f115e04c44178ae510de2a1c0b8ca7d15e220143dd853f0682170c13b83e505360a5c216842f0d1a0f9c28782a5181a0c940ac413189c62d3429f86b11606156c0d48319052204c4211416389c62d3418f8b6b02631aa410389df0e12091a091c9a3024e0084003896713e6267c05088af0942084c3eb883d064214fc22e85af0d6209dc02e85f10bbe0a5405880af01020334098887f04de20ba040c3e1042a1b6c709405d8642128429f8acf08f220bc41c883710661a341f083e30f761ec43b98b4f016201740ac82a9054a058c0918101046a06ac10c808104e1017602e83b7071d058e10d81230551055e2f78741094e11ea0a0c459090d04fe58e8d3282771ac42d08b588273140c2de413582c2055c07a4129963207da093c1271866259a093c007136a1d0405086b10042259c15d86130233220c54f84131345038e0e6829e80430aac01040e182821384591409582fa05cc03e4071864e243a034c3c3199200ae30d86508043001c05089b512ce0a2415c84a713061b4400ac46d13450046262833c800f00840088023169a00542bf88ff0316001c23283a5097a14ec1ca853505421b141ed4007802a008400888ff058a0284011857f0006062c16485e5169a001c0268307053a13ec2de84c5115224f44ba807112d9001e0088015004223fc0c582cb058a2d342bf82f105de0bec015813709260a842318ba906b2058c56880d115b2001c0ed81dd0af900ae00a857f01420044010802315d224f416288a905f6097417882d911fe0adc165896500060b242f28b4d12ea25b403884c500c200ac09785d907a215f4180870a8057028449e85e5115225b40c0880703161b14224827712d2014c26b851f036a31c404a80d3005631e403380ad070201a438b8b730f7a06ac0d68541069901860c586c50a4a146409740218022021c00a4011814200542c180110042038447e80610afe062c5a08307049e09ac14e8003027e13ec0e48a2712fe0ac44cd82770b4618642f285ab0d62275c46a89ed0daa11542328a1b07be0604190807110b6131432a85bd076a0f1c1dc86a50d9214dc247840108f21fe440187ff0a82150c3dd877514ea0afc5a882db035205c409440e1802a00440d74021814200542c180110afe0bb412e899b04ee0184070802109260a8447e8945031a275c46a80a100a6118c5d48abb0a6a08a44f687b7091e084c50d40218afe09744a2806105e20a7401082ed1336063415180530d8a0bd44f683491436038c09783d102320f540014119944e275c46a85e500e204642be8c4908de049c0d481f10b1a07e2097c18d13ca14dc015839f00cd046626285d90d421a942cd85911aea075c0f0819110bd038e5138a1b07be11244a282f1053a008412e818d11aa15fc26b83450aca13dc2ac851f13ca0c24015867f06de000c2f2818100e2201c21580d318f202d41fb87c70d590386008897e80c30b0c4bf40218b560082026c4930695008608c8002802300442c180150afe0284010800304d609d408c804d11162b041838551030a04bc2d182a10a42148c474867f00be1fbc05086b511e6238c47582770da208941df809b07ba1b0c647405f928a2382026c26b05622b0447040218022160c00a857f01420084026805f00c2062c0bd8a49053a1fbc07185a30c32159c2bd80e1092616f435186c91d0221e443e844914fa10f419f815e81c304d422480e0826b1cfc1fe88e281c315fc5f180e100f6026a071ca49031615fc150851d0a42038443c86d111c503862f185ab0e7e1ad45f1809b051e14fc47182770da2299c168888307ba20cc6664061814216ac39f80110d6a160c00a857f060e093c14e82cd09f6168c30c865310b621745428a9f0876095202fc261128a017a026c0210afe0ac42bb804d00bf0c1c0c588e0809b12442bf82b10bc616ac39f86b5049e09a414e827d09f6168c2de8619098a194c3e2817908ee216c42e86cf12ea2b945428a9f1c6a346c73485e7035a12b402640218bc616ac39f86b50afe00841278261053a13ec2d182b50c32194c42d82c3150a299c4b24021830a0c1a008c0a10d6a160c00a857f05da0bc412e829d031a017c00880610bde0384001827502320f54244853f004214dc30c85390892123c23d88ad0da21bf443e888314fa)))) (q (q (q (ReplayFast.packedGroup 6 0x50c3dd88850bde262463482df0d9a17d40fe85c70fc222d402c8dcb064e1e62093c0c3016a205a090c123015e0044000873b01420b1446a89d7024227b2091c001015e1cec050899f115e268c090c4a10826084c43740af80220b0c057811980021cec050811915e903ee05085a10a7e00042f78441003e112409f40af80220b0c0088c331369004600880af12fa23840508001004625fc3998af511062a7c35887010d8e11244b3892501e31d64011826b03cd038e166870715820d5434040af802202bc05080010d96129c04840af814200044b3897d12fe00d429f896911521cec008814705be09dc4b6841310da21bc43a87bb15462b941af86cd0bea11d404bc5c70669004e2638012802325f404b80af0002028435885ef0e662c9c4418a9f0e021b1c4b38759030a00444b9845b12d902be4708097014217bc00086cb01c200ec4ba87011b22198c4b9848f0c6d025e4b382cb12fd01c624e85f100e102063e587e6802311444708465018208dc212844501f9001e24984bf09fa16f2000c011000225140034017816e031442440078102000400882b3002e028400384a70da20246236896c811b0c1c16c825d00a607c407180fa810300046188010802f000400b8945002101a6262854b0afa164a00bc01712fd017624080ce802f00041648010800301a400f8081000e005c0ce87450142020400b819d01e21ac4003800111fa39ec4418a9f007f103c475401780d2004400b84c509e60ffc29885b704d619ec6ca86810666087c22b808d148e152c0fc8349037e28341bd400181e2004400b806901421ac4040800700ba067457485e5000239ec4418a9f10e602bc56580c7163a006420789e2803311846fa8e070a2603f414e8019161d00062f286b1098a024455980c713da0f0c543886f10ea2b943fb822f0ca2196430c824f00020a440c886a506de014400c8b0f114e06dc17885988003275c46a81a9007e157c167855d012e0c94000409193ae235435884a108b21b1c437821313d901760348011002e13cc29885b704d63654340821f01220234558805c81e30044161806881db09dc0ca829e8103049c034c00700d225fc3a080a10bde020425386fb11062a7c3588017002203345748a8712d901a604080170022001c050803515d200d44be87450bca2d3426988a90d62131415b80e112ca1b1c13b886d10ee21d43dd88230fee25b40dd83c300d21944117816b0c321dac2d985d910ae0b6426b84ef0a221b6409082a681ab1d0407080d50d8d038622e896c81ab21bc542899100f10206003808112fe1d0405085ef0d62004415a896512da1c04533845d0ed9033626284f30a620b34248821681030b2c00840018a86000202ec017098a004400384f30b6e14c413580ed1b2a19ec18383d908ae18ac1788c7919c2176421b8504806f001406288a6802f028402e8037002e00440408006815f127c0a0409384d62bec61f888081030b0c2d088fd11b2024a032c5c9107e389202ec011058a00de4708017802e007c05085a10d620204008801700ee001c01b819d0bca1d1402e845d081e0f0c09d886d10de21d40d48a7d15ca1fdc5678659049e08e40e68af10586024c50d80f1144d01760038037033a02842d08081002e01dc4f6813101c2024c4f08449018e2c7407883ef1c0e35ba01bc011014216843588081002e01dc29f80070c8e13cc16182b104d602bc22e809311aa275c4cd805d04ee026c063804701e2289c1a085c30efa00dc2ef8065105e11d430583bf0db621fc04b80d5007e217c64f8ca080cb177c1a086b10a7e29f41f28e5102be11f40e88de2806f031c58e80a10b42117404986b10a7e0334091882f1606156c0d483190322108c42f8051006e07c41cf81dd00ea0192091c9d711aa11742d086b102e103c6003849308c22dac6d684fd0a4e0e5c26740cd88ba02842d086b10a7e104c09d886d10de06a453e8ae50322156c42f831900a2149c0f88461039a2bc451340af8d6227b44c485ef0e82024c25382770da2112422c813914b5020600882c5002f004400380a1002e16844b6897f08ba1d0404983fd00f30ad44b2401781421684008800709a62d3400b86470bca1d1403c896d082611741e1886d10ea04ec53e87f7124a06a432c824f03e607e40e6805315e209740918974802f2d3400884d30dde02842d086b10a7e001c0ce82cb12da117449288a912d2051c135805d12e6160404089750682170c05781750d3a033441d8b4107b201f42a885a30cfe28b418c8339002e1f4c0e685890bae0f12066c163002102be0088b4d0b0209ac2698007018a019c19c80af10762d04183815707b201f40788b7b0aa2265a057c26b169a134c12e82ef05fa014c362890b03ee105c52c408180222d342c084d300ee124c2308dad0736055c0ba83b309ee1c2412e817915b1017613b845d0b421ac429f84a10642084c040883d0fae01742f885df025602bc05880cd10fe05646fb81cf032e20e20bcc0b7018a105c208837b00e615542498cf70d5905d6008826b02ae058e178825d05de0bf402988a7000a003c0e581dd03e1055e5a684d310762d0416a85b28273026c1ee80c71a6504c6161801081c7034c07140e18e8a1ac42cf85e50a7e128422c8bd30276024c436886f10ee06ac0d688d513ae201453e8a73121e) (ReplayFast.packedGroup 6 0x417380a100221794358864715d200743658e81110620cc6f7887d0e722dd40128d990d220c941ab8cdf18f6094c38787e719c61d8424d810508fd01be0508001003a1b2c0088e81110a1fdc05585e50d62191c5748883106637bc43e8aa30f6a01c422480270e721b4c38a84d71186034c06f80e9053a07c40d48b75004a36643498357053e337c0e982530f4a1ea43e584e700dd028e0c58451018218c4670880b140e359415a80a3027902f60508001003a1b2c0088e8110fa2a8c53e86470e72273c14b8bfc815f009c000801d0d960044050887908b625ca044c089163a067a013c8eb00e225b4013801f018e2c7407980a10022000400e80c70d620ac44c4803b00b604b2013c96d003e01c400080110c8e02842f28ae9003a25b405289e1031626e445a8001003a1b2c00880a11d0221e4013887d0892113c3dd80af050206c40eb8553034e07ec36680b585622622057c9e30f4e049c1028816814b1b2c3778d910a16026a038c929134623940528071003a1bbc0578966814b0074008863b135101c608c801d803a02d447e401d81f2029400e801100021ce43238ae901421794038818b016a23544eb894101f602f450d40fb81f60b0a038c0f9003a029400880010e72191c57480a10d621794209886f021e2b946f780b511aa2504038812b156502d605a80f88157004400087390c8e2ba405580a0821f21d43fb886f15ca21b453e801100021ce43238ae901421ac42f2834e81f3000405080110c8e2ba439c80a5125203e42f2801d136a2394457899f186603ec4d484bd08ca031c37840fb89a234aa07cc0110002191c57480a5078602842f28739082621d43fb86510c3a08bc0dd8877104621b455187bb08ba22bc4cf89b5003a30cc4f9835f092a0b8c589822c814b02944f640b5858a0072055c6231ab5029653d801d92da25fc4b388e1115225a4055801d12e612f43ab801100021ce4050818b08ca0adc29d853512ca029426b897505162f9c71a401d8022000439c864715d202842f28d2b10de29cc572801d059502ae000803b12ea2384454896900e225cc1f580a1002217940008739082621d43fb8b170c820f0c492864715d219440dd8877104621b455187bb08ba00640608017092a0d7c51d8ce305c62592038c0110002191c57483c30142179439c841310ea1fdc328861d037621dc3ee886f08ba1ac405a809900e20c840d6876706c21dec01c40a5997e0e441cd404b89560ee41c7403d8dae1ef4152820103fa0a9c0808107112221746c2865904a6012c15f402780021b2c00880a10e6a2d8443e8aa30d6a14fc63f8c8116f209e40d581ad04a61582008c0110339009635a84af063a20d437e401181f2237407c802500021ccc01e80ab0eb200440c582c3014a24f423280c70216270c11b85c10c6a0d24355869d0d4603ec1488c2d130e009c0cc84de814b028401280010e6612b4052892e81f300940008733007a02ac3ac8011014209ac15882c315ea21f455180f911c6043c49e88eb1932128c47983eb022e16dc1ff870703da2cba08bc0010142009435a873315ea220c2d788e7113220cc43e8aa30f7617bc29f84750ab60c7404b410f802202ac07c88e71132028401280010e660b0c57a888310661ff42f7801d11d503e6055803d00221d6413582c30562062c56082d901f202f449e40f980020284012873315ea21f45518bb3080e1ad44c2888310661ff43dd86cb0bde00f425680a5116a262413d82770d9a0a9c0a482330402040c08381c50c5214fc2d083fd07f61fb205ec465017902ae05588e4816b0c844188d2a815724a401286ef007a004405589a9015f11940638789163a09fc08d8638815700940008733014217bc35a89a30b5e34ac66d886e804b067401e837f00220a8c0c580250246119406380fd0196089a012c03d00460dfc00882a31282000401187590562266c36b818b0142009413582c3158202bc2db83ff016a0d2410e82f902ca05840ae8537079e385c09a805106de217c08780ab0d3a291a05ac46300d614d43d384f906de217c08b80b507e62d72057c02313da116c158899b04ee1ac40578999144d02be0128077004627b4190845b0b5e1d64158899b04ee09ac560818b08c601ac29d84310a6a1e9c1da83d5189213e41b7807d015e20bc41b87b50fba0b1a057c249048a09341908acf0c5a175c0d48d7b17b636cc148403d833a0044057812101f2007c09880a10002129c365846d13c200f41ff88bb007604b658e88eb0032278a01ec0a10d6200045be8883106622243ba887d154629f43dd84a70bde1cec29f85a108822c0c01e8def0ab611240d483190562333c5bb88e3015a0b7c1458059025904c625380010142005636580148247026c3aa8a1a81f3004407c8829024503e60088121000202bc5598123058a23f407c812b818e2c7401d8019144d03e600088fd018e2c7401d8a2716d611842108e07072e03e426780dd0902323403b8d548247000400880af0e7602844cf89b513e6268c209886d10ea1eec551835f02460a2c13b86cd0bea136c11989cc82470284000873b082621d41af886f15ca21b455187bb115e267c29f8475012f09dc16f86cd012e17d2090c121002202bc250800101421b2c236845908821cec09182b10d622df444187fd18a6221c411887d1546)) (q (ReplayFast.packedGroup 6 0x46008809c8117022c000419f837a00020cdc60f000106662b98000832b1cf400041918fa200020c6c8b70001060e008832a83030b94000417d871a0002047c08f000105ee1d4800082f3237c000417583ea00020b8c9a50001058e460800082bf284c000415d874e00020acc8cf0001055e2da800082ab288c0004153891600020a4c4970001051e36080008283297c0004045808a000209fc3e9000104f61dd80008277395400041398462000209ace7f000104ce3088000826332b4000412d938a0002095c1330001049e596800082471354000412195fa000208ccb570001045e4968000821f2e64000410b98160002083c0111881041600887a281f721c400040f997ea000207bcb39000103ce2e2800081e3004455f40ed8bee0002074c3690001036e2fe800081ab15d400040d38ad20002066c1b30001032e0e18000818b29b400040bd8c06000205bc2d7000102be3068000815715b400040a58ade0002051c54f000102862a680008123181400040898b720002034c6010001017e0e08000803b0004593801d0bae2c54597401d891e2bca00ac01512fe23f40128940802b005400e801f004b000406384970b6a2ce40e088c1008e143200ec8dd0002125c2da8b39038235640eb88bb10a60a0c148401591c21d6c4b3801d002a017c49280010afe119424b85b5167209d401281b3002e137c31a85c102a62b640ef806880bf24943a0896d08ba017c25380cd12fa01be2f485b108f5017e000896d0b6a131424b805f06921644298897d0b62035200ac01d124a000400887330d96125c1fc85b512da0224232809101e225f469385b110fa220c3dd8aa3153e1b1c22a897507d619040a9801512ca09dc16f82a704f60524145806f0da6041c275880f0a91024600084970b6a2ce431c805f0d3a137c1a481d713810226008800112da16d436588a9092e00ec22e897507d6190402f84a7088602742d88965033a0cec00a405f8002190423080c102fe144c07b8b07053a03740ec84d4803b017c00e818b0afe2494020c0010b6a06f413081f900820c1a00ec4c50e8200744924085897e12e456c401d800218244b6897d08ba0074207405f924a000424b85b5167206f441382611042084435f81f903b2075c0298b0f00fa005c18880db01ee09b4230815a804b000424b8024804f00046cb836e804b15d4198830c803b0004492896d104e20842d883c305c100560008b3905620a1445f86ad0dda2b62008c5570003000400e89a90022009a000c085004a000402f8967007626ac5b5848f0002009400880a1002a100a02fc011128a017c6ab407188c2005c6b3884880bf017c01284a700021b2c00889450122028202fc05f0022139200ec01d004b01c44b3802500bd01c6012801105110096044802500e225ca044c08900e301c405140898146000400880890e66355a044c0a1014a12d404480a2814b028c00884ad1aad028e01289a90002028405183ad06fd028e01289a9002213a420140258b060094323801100020284042846515d2028c39c80a50bc6259c063852701962c7407e81551a6234cc2b882570fa614fc0ec40a58022100a051c001010a1194052805f004a0fe400880a10d621ce404486cb0bc625b4051896514ce0b7c13b887d10f22c2c40087bb1546115408381010d9a1b4c1e5806f09d6150c40887ad0405028e0088576811300446ab408591c22394038c01112890096012801112522514492405f802230c2012c05f08ca0094008819d04ca01c42db89670372032c0fc4071804a017c232807700e2259c1f780c7019635ba038c02500be11944b3878916d6149c0658d550a3a25ea037c7330d960b7c13b808480bf2394012c19d00be00940008011128a1d64232818b046e099418380a10d6a25b43808071011211544ba895b15b20b04037408981421d640088c31128a15dc4b2827700021ccc132818b060e0b6423282370d961ad41fc853f048625d4042887d0782123c1cd40858f762a8c5498149054e1c5408181071c4501c639987590d961b1c225886d091e2a8c1c4406f8c5e1e4202fc19d06fe008c00881ae804f25144b940258022017a00ec025003a1164000873b0142009c190823d0825009e008894512d9009600e849f00021cec1c280a0803b004400cc403059206ba008c001003a1b2c00880a100e2009c00c802510f2112422d808512690096000801d0d96004405088790032028c03880270002007436580110142112422e80891d0201bc05288e911320fac01287e4814b1e2408580c70d563922051c001003a1b2c00880a110f201c400c8449004e116c22a8a110002004432380a10bca2ba400e80a511e2062c16187a7117a1b2c740806f156e0284000801d0d960044740887d0f760064366802503f61a9c35583f315ae039c18a406f910620cc43e8a7d003a004400080a10a7e33541a885ac80332494000801d0d960044050887900322382012c0a10002007436580111d0222143fb80ab0bca1ac43238ae9110620cc6f7887d15461eec3da80270e722c2c16f827709ae20040a488c3020e36140698cdf04a603b200cc071004e02bc05e845512ea0fac00c80af004e11540088647003a25d41f588a90dde01c4224845d01460b3405e80b7018a005c18b82850326075c03780250352069c156891a804b) (ReplayFast.packedGroup 6 0x21bc4b28a851cd215dc4b3400b924a00ac4bf801512ce1ccc4b984ad1bd200440ab800b177a21f44418aa3153e23844b6898d033a1d6413580e28017055c00a8967029209840cf800b11c100ae0158924806b011401a402b8056259a01ac035029214c4169817908ad00d626281490a620b4c175402b802200ac00a8275000630c4017c97312fe01e4462896c8057259c00a8de900220ad401588e08017002c096402b830a055c00a814912e625fc4b689650e661b2c61888c5033a1d641358307035600ac4ba83df005e21f453385d7026100be16f82770f762a8c54982a5046609ec2fa82010c520414426402b8c8206b417c8165024900460158929006a00ac01788e5057a004400a81490336055c08b805f00c600942ff8163027e02bc06d81d706220024047815908ce09cc3828a71000d00d60158929005e00ac00884c5004a23940ab814900be0354031801502be058c0eb8311011e01440ac8467006a35d413f803b8236088201ac14901aa0e6405f809501ea354c21c8590805f259c015c02b058a00bc00f802a805f00ac0088157017a055c0a4805f01aa0b0c03183990632005455585d711fa1abc3a084a70df623c444187fb0ffa06ec14082830622013c01f821f033900ae008802f09a600d40bd80151bd213140a4897312fa11643a282cb094224940ab814112da04c420785b10786175c43b887510461fdc0158510805f24940ab80151bd20044262814912fe23843a0897308b2127c01d802f069225b42c8853100cd00ee4bf801512e6127c22c874111c237a4008896d005e00ec033c06f000501062f4847a8077055c262853109e609ac6ca867b010a0724033402f804a2c3c2bb804112ca00bc27986d10bae01f2012c4c50ace0552008c011004a021c494801513521acc22c873b0292055c08b805f00c603540ce803b135619044d185b10366103a043c967004b00441628011002a37a449280350006055c0cd873b002a00ec4ba896d12e625a4454864108ba16c420783c3013221b443b8875038e2a8c3ee80fb019a032c128825310920fcc0c6828512ca0b7c60983471c01004600a8149004a26a44da88e5093e267c457892902ae259c02f8063025a268c6ba815904fe08840088982804b009405580871282055c05e4087802a009405580b7010e175c3658d910b3a007c05ec0150292057c0b1805f03b2075c06a8b0f06221e9c061815900a2119c14e80df01e902de49e89350372142a055c0870bae005447888fd05621cec35786cb0c96127c43e8985128a2264475801111c5021e00f806380be054a012c15b004a018c2eb892512fe1b2c033807d800600544b9896d0b623642033c0bd01da2b62031c067002a25fc088897f0d9624940ab802511c2019c00a8de9029225cc4b68459093e0ad40b78b7d088621f444488830b622a8c3fe819d11a2021c03180ad08160c6405240638c8206b4587826b060e055c0ac828500c6014c63c8b0501ba2122031c641035a2c1c0ab8159002a37a45be887d1546018c03e80df015602dc30c86671a8a0e8c26b8167021a072c09140b782ae19040a48591031e0c4c21988b281572b641ec862f0cf9021e492826b02b211643658443093e22a44b4873b05b20ba42038aed00a618640be8b0503f219f442481a907a6037456c8c790b7e1bac2ea80ad03f62d9420586950d220c8c18d819710fd019e0128067016e03a456c406791c215dc492802f802a055c0cf82610332019c0f9802f06e60832012c0151bd20dc41be88e101ee00942a2815b0e760054320892512fe021c0888015050e0ad40b780aa810f09ac043402591c224940ab826102b20092088c97312d222a44b2896d093e004207bc371002a05244928157026102ae36581570dda0fc4320837d029202ac14e8087001e044c15a8209091a2df415784d70eee21f2055c6ed07e22cac0bb80df09fe04440b3408782ae0564196812280cf00540ab82610332056419b4025802a05240ab819f0259005e2658636802b005c00a8928802f073400a802512cd005600a81cd002e134c0338465031601ae0e7816c80cf0054162801700d6249400a84d3098a00d40ed817b039a0524012815701ee0adc16583490282165c033859107ae092c4f2857d04ba01f44b885010b7901ae00a801709a613140bd81cd0292118448d82c503be01ac05780db12e212dc27e8007152a18dc43482f1022901ae26281db002a05ec0a4870b18fa131c4b8857d051a06942ea4017802a00d40e68017097a11943ab82c5031605b429d806b112a35943628924802f0054043801502ae0734012803502b61184320801701b6042c25b889506ca02ac51f81d70bc209040f940178c8207342308157004a05240a98147014a2cc400b8ba90a26141a0efc2b70029076e00a81d3914a066c492415583b205520e7c345096214d200ac015125607340128968839b23fc0e688fc838f055c0a481c6839b239c37780148113022400141cb83ae0c420e4c4fd0bb106ce1e181b2838f054c0d980d4800333d400041c583d200020e1cc4b000107065a38000837f0c3400041bd847e00020b6c16d000103260648000837708ec00041b9865200020dac93f00010036006800083670b8400041b1929a00020d7c6f9000106b64b780008357258c00041a392be000204ec2930001))) (q (q (ReplayFast.packedGroup 6 0x1ce430f85a91ba625fc01586cb1a4e17a443e8c7b14fa2a8c1a98b79052e162a015c8a91ba600ac4bf4037800600dc4ba80090592374c4bf88e1007200144b686cb1096116c4b986470e72273c4478a85112e1efc3dc897512d215dc1e08ce50bce2fec4b2848f0f2a1b3413b82a706ca1e3c3d781030202064c06c820303a2343a01cc2df056500de0028975001225b42d488a90596374c4bf8c310056116c470897308a218da015c0050bd21b2c39c848510962564331825104a6053c238876b1aed0026492819d0112008c01b800900562382004c005004625fc3998dd30eb2061401c88e1029a0024436886f12ca2a8c54285f50c32103201cc45f07d611441e48535017213c405180cd02e100de0028925033a09ac0448091033e29144708ac10362010a003c2dd000d008600283410b4e2e246b0400781ae0542001c925000a000c02082c9007a16943a288a912da0b2c22e83c311c20adc4b280450d0e1a246f486b3000e0bc412e829d00fe014c0c38037004225d41a080130faa21641bb8cd900da006c01c87790ef61dc406b8710804305ec24983eb00e203345e781f0800f001426982b712ca25b41e1845d05960b242d28745000e25d41a0806500261f5440e885906ee336418c801b00420c1c0b48a510716060a010c17b049e195c32c86190bae16cc34d80f903d60292009c0050682201453e842d05363942003c00509a605ec03b84930042001c23083eb0b663194183810b024e03ac587870b00e215ec0094045800a000c020803d12da0b2c47082b712ca0f0c22e88a9059216943a28647081e21b443b8875153e1ed440287dd10461fdc2e4806d008a0bc412e82ef00fe014c0c3804f12ea1b14233837719b20d041fc801b171600e40c1877914a205ac3b8404f800a134c15b896504ee0b2c0bd8493009e25cc250851109ae17640678a8306e60df4266404f853a00dc2308071019a0232022c00510ee208c3ee886f14e621b453e880512da0f0c22e84d3059622a43a2804512ea0ddc66c834100362e2c025818309422344310404b800a21d43fb887710461f741e1845d0b4a1d141c38a5104be1962022c4d302f6124c01085bd060e135c3d540419ba600f44bf896d081e21bc542845d0e8a010408f8e7b00f1010661884a715e60aca01ec97d00062384492800509e60224135803d11021544587403d800a13cc044826b060e220429c8042802f04c41cb80a4800700f400b86b30006001439d861f08b22f4c4368aa30b4a29f418588750fee22a44b680450591000e01e8003124900f600b800508b225fc4b6849f0c89005e01e801711c1000e002800301121d5403481c104d61a0c1c983b0802f00144b488a912e625b40ad89250e7611742d480170082187c1e182c90096207442c8495162e195c03685eb0bb6094c58987e302d63322025c0050c3e191c2d4873b115225a453e8aa3008a217454f88f50d0a1a1c4e782970b0d0116002861f082a0f0c58b865700da17ac2ed82530102211a020c00502f6041c00180890eaa09ac2c083b1001900f6492897312fe00144b685a901c21abc3a086c710ee208c3ee886f150a21b455186cb02b623845be800508c20fac4b685a9115225a4060817f0c6e07fc21080fd160e123c2648ad90632012411581430b7e0d845e380ba806300c4068403b856e00544b24035800a0df402e40298572238a008c01100090096249809c802b348400240118b4a0102005c32f1725002601582b4800b001400582c512520044002800b058a008c0bd81490336017c031813f015e036c00a84c51586009415e820b005200d4188800909660d142de8a711c860eba01ac17b18d60642014c05f02920a040734015800a002c02f813f0632018c2eb819b002a004416289a906ce1ce44cf88af186627cc13b82df134616c401d400b92ce0044002800b00522492019c17b015e245a014cac3098a05ec00a814902ae050415b803304ba00a409880db12e212cc1a2813506f20fd4054818c80672b0c262817b0b7a0a341a289708017002c4b34029819a043a005c925002200143ab81d3002a008c0bd814902ae000c0a082b70262175c39c82cb002a25cc4b488a912da25942d88d2b04ee0b7c4368a9f0f762a8c02c8029064600f2002c00b003e0014262800b002200540a4815700be018c01280d5073200d40af816303ae0c440198044806b0044005800511ca018c0ab814900be03541cc80350afe06fc4a2402985be025c02c831b0bd6012a002c005003e002a002c00b000a26d401489d711aa005450d805f0292055c06a831900c6175c158806f133625140ce827705be1ce44f681e3007734ac4368a9f0f76016401e4029858626d2002c00b0022013c00a806302ae0014472815f02c6075c6e38851032a00ec0ac40058d5e1b2c39980630bae019c25686f511062a7c02f814902ae03541cc8015128a01bc0ce8545131a0df41b18baf025a23ac06283db000a00a40ac818b023a0c0c29b406f80be05240ab80d5002a09ac09680290275019e0ab8015135224f4478830302be058c0ac88c6809f002c031805f0292055c06a83990022005416188e5017e057c55681d9025a01161ac809f02b100ae3ac826b03562b040ac81d480172494005802b002a25cc4bf84ad002225b401a845b00061cfc2d8898d0312) (ReplayFast.packedGroup 6 0x40c08001002626d200bc0011369004e00280130b4a003400b80070002031c494800f032a11741ba8982802f004c00680070002031c494800f032a0a2422e811f1305004e003800d018e06740028007000224a40b181751ce206ba007c001134500360008966800f00044724003800a0df431940018006003400f81630562017c00e8007031615fc4a281bd058a005c00086a10d4a12e425f8d751892217c0968119001e0c1c12e83d113c9003e2fd81e5034d00060028007002e01dc00e857f001a000c00f805f05860b140c581bd001e07140b1802d0c8e008c178825d05de0bec07281f118f2174c0ee8001015a004c2dd851506fa0682009c0050006007c0e2805f00460bec0f882c300ee15fc162818b037a003c4a282f104ba018403f81630562045416c899b005a16945328a270682019404d83df08b6275c46a86b3004e1a742b2812f091a0ed41e88c490baa175c13180130faa1fe466c835b0756006c324401384ee1eec009868b057d009e20e85d880470014001801f00be06f42bf818b005a191c183829d04b613ec2d185bd150616ec55680f906e6351a00bc005003a15fc001800d003e017c0de809b0d6601dc16182c50316003c4a2802d0e7e00bc256825d04ce0042003c00d0006007400b8023058a0014001801f128a00b43a282c3056216944f688d513ae266c22e83c304ee0084513834100ca001c0138ab308ce128469583df00e621dc43a876f04ba208c3fb84d900960db403687e2804f000c00f805f0586058c0168647018e011c5568b1d0522217c3528027027a00d41b584ce8047001400b800d005a1d14001801f00be0b0c15885a5003a134c4f688d513ae25144cd830504ee008451380231566119c69587a710de0dbc539843e8047000c00e84d305fe0c144a2801f02c6017c0168647018e011c556829110be1a94013813d036e163c2cc4021800a0f0c22e874500be1694213812115661acc2508d2b10da21bc43b8875153e29cc41187f70b9223441b685110a2e01b40a284090ed61c0c058881b0eca13b42a383e108d62a4a00bc00d005a1d1400182c30d5e129c00b845d002200aa00bc0050d5e003401687450006007c02f82c30b4a00e43688b7f0886220c2298459153e278c0908aca801b0a8c00e800d000a1cfc3578003002e008c5e9886f150a008401b879f0005008600180391322251200bc73f0d5e00fc4378a8500422dfc00b40218006005c73d8028801b00740ce802111ba13cc001805f011209ac09d800d11160c1c03a80ef00aa0324148400d85fa0032010c005033a1abc3a088d911d616a4543886d14fa2374002801d09e6000c02f82c30112024c3458442803b0084018801d0006007c158805f007606f455982c5000a1acc00189ed0f0e10644cd403b80060b140028003003e0ac402f89ed0f0e17744cd845d02420b7c55986b3109500e605a8002806300b4010c01d00060b1447e401d80060074010801f00be06f400286af00060ac401687350056349c02d88831312263c54f898c803b00c400e4037823e2512018c0050d5e000c158802b00b6238a00ec005033a005c47585a90062237400280210eb2000c03b805f011206c413581ab11c6343400e844911d200ec27883f1095201ec01b401d8d5e1ccc2b586c7091e12b4436886f11e21eec5518a8507da03fc00e86a10d4a068a018c2b1000500b60028003003e058c02f819d011205d40e180d5025a0c44063808b0502068a010c017094e008422e8645000900ae4a2800280430014001892f00be00844f580f111d605d40628163008e205a010c01700060ac44c484a70e6e02cc00a40178586000a007c2a10926118c29a8ad1173e2eba005c00b1985002653e802080072494001800911c200b40158647031615fc4bf8d57001e005c6f4846500d5003e00282cb02f615fc15b81c503160bc412e82ef05f600c409480610e16042c54180d3068a17640f8869d03ba12340078114802f00142bf803302f625b40e2864703162d04026830707b625d414e825b03de13ec2d185bd0daa14dc30c8a830d361194247801712e607ac1ef80f90632351c20080f5171a1fe2018c005006605ec03b814b0542124c2318b0714ae033c73e803100ae04aa016c00311c20024016402f800a1cfc2d28647031615fc5a08307049e0a7427d85a30daa18642248e650ca500b60158925000a1cfc37781c5005a00bc01c82ed059900e6002864712da16a40c5857f00ee2d04183824f053a13ec1ce85a30daa25d430c84650682194c4b9866510b900be01780c10b8100b6002818b0afe01dc6188261033e15dc183896504ba00b40a6814b05e900b613b818b0afe21b443787b5150a0234540846512e500ae4be892503160224135800d1581008e002807711d2052c01d400d84d615fc12e83d5001a1a0401684a4801300244708023000a25fc15b89650dae0b7c121402380060024470875b004600ac002873903de2f4c4378a851a4d008e0ce8005004624944bf826b0d962b0416c824280570b2401580051ba607bc4bf80390d96212a015c1ef000a06741648dd312da24944bf85a900561ccc3ed403b821223c201bc699010500ae3ac813302720c641da8361009203ca004c005000625b44ba80090e7200dc470802b0eae04dc01d816d11222a7c0a6402b800a)) (q (ReplayFast.packedGroup 4 0x67402182df0dae00840294007801a00442c18c3313e6005c0ce802702f6010c01e874500821b1c436886f154629cc00a8007015a006c0304007801a160c0088017033a1d1402f89f3004e010c01e86c710da2a8c00a8277186600d401b86ef00b600641488281008a00e400780070026015200bc05b00ba070c08b40118032005c00e873f0086009400f80210021009600c800d077a0164007401d801a160c02f805b033a022402e81c3009d006e032802d00520f74012401980360674013800d05120ae400c801d00d60086017800e803700342c1805b02ba04cc02e8310800f0084003400b8016006a002c0cf000901ae0c4801a80d30474003406786b2001a032c01b113a001a000c0010369018e2b8800680c3001c0008dc680bb001c0ba800480b7058c00340138026119a02cc8c5003501566b7800680a7212c00240519a56006a027c013025901362e480048097309c00d404980022a22023cc2900350116000885080871acc00d40418942006a01fc3df003500f622c801a8077113c00d403980a2001a01bc001133d00d600088ae8063004c19b402f88b6006a016c405003500ae07a8006805300044d540278b4a0012011c3410009007e256801a803b00044c1401b802600044d44013800200344948007018e004c232808a8027) (ReplayFast.packedGroup 3 0x1a160c0088017033a0af40bd805f00b600640038013158600cc00180010092028406d812b0e16015c0188aad052200e40b9857b00ce018c034802b0b7a058405340038026001c00680110b0630cc4f98037002e067401380190086000c0568061000a00a401f803b0d8e21b44378a9f100a29cc026804700961f2c408800b0046003a002cac30066005c0bd805f0542124c002809d10ce04aa001c011000e004c5618033001a160c00b819d004e05ec02f8019155a0a44001804901b605cc2bd861900ce003c014802f00a200244364013801a160c00889f3002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2483064 : (runProg 6 (evenMask 217) (s2483064,get4 s2483064 0) p2483064).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  intro h27 h28 h60 h91 h94 h100 h122
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u26 := (R u60 (R u28 (R u27 Z1398 27) 28) 60)
  have u32 := (R u60 (R u28 (R u27 Z1401 27) 28) 60)
  have u20 := (R u60 (R u28 (R u27 Z1403 27) 28) 60)
  have u12 := (R u60 (R u28 (R u27 Z1404 27) 28) 60)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2483064 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3713,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1032,Z4122,Z1032,Z1032⟩,Z2138,Z2790⟩,⟨⟨(R u7 Z340 7),Z3875,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 Z1270 121),(R u101 Z2304 101),Z2910⟩,⟨⟨Z602,(R Z3960 u20 20),Z602,Z602⟩,(R u94 Z1646 94),Z2424,(R u94 Z3188 94)⟩,⟨⟨Z797,(R Z4033 u26 26),Z797,Z797⟩,Z1905,Z2600,Z3385⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3760,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u94 Z1117 94),Z4141,(R u94 Z1117 94),(R u94 Z1117 94)⟩,(R Z2167 u122 122),Z2813⟩,⟨⟨(R u65 Z422 65),(R Z3899 u20 20),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1447,Z2342,(R u121 Z2939 121)⟩,⟨⟨Z656,Z3979,Z656,Z656⟩,Z1726,Z2468,Z3256⟩,⟨⟨(R u65 Z851 65),(R Z4066 u32 32),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u101 Z1941 101),(R u60 Z2649 60),Z3479⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3789,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1165 71),Z4163,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2219,Z2855⟩,⟨⟨Z479,Z3923,Z479,Z479⟩,(R u94 Z1537 94),Z2369,(R (R Z3050 u91 91) u124 124)⟩,⟨⟨(R u7 Z710 7),(R Z3997 u20 20),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1773,(R u57 Z2493 57),(R u60 Z3276 60)⟩,⟨⟨Z905,Z4086,Z905,Z905⟩,Z2027,(R u37 Z2703 37),Z3613⟩⟩,⟨⟨⟨Z289,Z3830,Z289,Z289⟩,Z1219,Z2253,Z2889⟩,⟨⟨(R Z540 u91 91),(R (R Z3942 u12 12) u26 26),(R Z540 u91 91),(R Z540 u91 91)⟩,Z1568,Z2389,(R u121 Z3137 121)⟩,⟨⟨(R u71 Z748 71),Z4015,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1844,Z2565,Z3319⟩,⟨⟨Z1000,(R Z4105 u100 100),Z1000,Z1000⟩,(R u57 Z2070 57),Z2762,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1072 u69 69),Z4128,(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z2142,Z2794⟩,⟨⟨(R u71 Z365 71),Z3879,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1282 u91 91),(R u101 Z2313 101),(R u57 Z2917 57)⟩,⟨⟨(R Z620 u5 5),(R Z3965 u32 32),(R Z620 u5 5),(R Z620 u5 5)⟩,(R u37 (R u1 Z1666 1) 37),Z2434,(R u94 Z3204 94)⟩,⟨⟨Z802,(R Z4053 u100 100),Z802,Z802⟩,(R u37 Z1910 37),(R Z2618 u59 59),Z3424⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3769,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1125,Z4147,Z1125,Z1125⟩,(R Z2191 u59 59),Z2829⟩,⟨⟨(R u65 Z430 65),(R Z3903 u26 26),(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1472 u30 30),Z2346,(R u121 Z2943 121)⟩,⟨⟨(R Z675 u30 30),(R (R Z3984 u20 20) u32 32),(R Z675 u30 30),(R Z675 u30 30)⟩,Z1730,Z2474,Z3260⟩,⟨⟨Z864,(R Z4070 u32 32),Z864,Z864⟩,(R u37 (R u7 Z1973 7) 37),(R u60 Z2655 60),Z3505⟩⟩,⟨⟨⟨Z141,Z3805,Z141,Z141⟩,(R u71 Z1172 71),Z2223,Z2860⟩,⟨⟨Z485,Z3927,Z485,Z485⟩,(R u94 Z1541 94),Z2373,Z3105⟩,⟨⟨(R u7 Z720 7),(R Z4002 u32 32),(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1813 u100 100),Z2511,Z3293⟩,⟨⟨Z910,Z4090,Z910,Z910⟩,Z2031,Z2722,Z3635⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3840,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1225,(R (R Z2273 u100 100) u124 124),Z2895⟩,⟨⟨Z574,(R Z3947 u12 12),Z574,Z574⟩,Z1581,Z2401,(R u121 Z3144 121)⟩,⟨⟨Z758,(R Z4020 u26 26),Z758,Z758⟩,(R u37 Z1880 37),Z2580,Z3327⟩,⟨⟨Z1008,(R Z4109 u100 100),Z1008,Z1008⟩,Z2086,Z2768,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3752,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1077,Z4132,Z1077,Z1077⟩,Z2150,Z2798⟩,⟨⟨(R u71 Z369 71),Z3883,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1338 u92 92) u122 122),Z2330,(R u57 Z2926 57)⟩,⟨⟨Z641,Z3970,Z641,Z641⟩,(R u101 (R u65 Z1692 65) 101),Z2456,(R Z3232 u59 59)⟩,⟨⟨Z808,Z4057,Z808,Z808⟩,(R u101 Z1932 101),Z2641,Z3443⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3776,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1141 7),Z4152,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2196 u59 59),Z2834⟩,⟨⟨Z458,(R Z3910 u32 32),Z458,Z458⟩,(R u94 Z1527 94),Z2356,(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨(R u94 Z690 94),(R Z3988 u20 20),(R u94 Z690 94),(R u94 Z690 94)⟩,Z1755,Z2482,Z3264⟩,⟨⟨Z892,(R Z4074 u32 32),Z892,Z892⟩,(R u101 (R u71 Z1999 71) 101),(R u60 Z2664 60),Z3534⟩⟩,⟨⟨⟨Z181,Z3822,Z181,Z181⟩,Z1186,Z2228,Z2880⟩,⟨⟨Z491,Z3931,Z491,Z491⟩,(R u94 Z1545 94),Z2379,(R u57 Z3112 57)⟩,⟨⟨Z728,Z4006,Z728,Z728⟩,Z1820,(R u121 Z2525 121),Z3300⟩,⟨⟨(R u27 Z935 27),Z4094,(R u27 Z935 27),(R u27 Z935 27)⟩,Z2052,(R u101 Z2736 101),Z3649⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3860,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1229,(R u37 Z2278 37),Z2899⟩,⟨⟨Z585,(R Z3951 u12 12),Z585,Z585⟩,Z1589,Z2409,Z3161⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z4024 u26 26),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,(R u101 Z1891 101),(R Z2589 u122 122),Z3336⟩,⟨⟨(R Z1017 u92 92),Z4114,(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R u121 Z2102 121),Z2772,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1100 u30 30),Z4136,(R Z1100 u30 30),(R Z1100 u30 30)⟩,Z2158,Z2806⟩,⟨⟨(R u1 Z392 1),(R Z3895 u12 12),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u28 (R u27 Z1347 27) 28),Z2336,(R u121 Z2935 121)⟩,⟨⟨(R Z651 u69 69),Z3974,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1712,Z2462,Z3251⟩,⟨⟨(R u65 Z840 65),Z4061,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u101 Z1937 101),Z2645,Z3463⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3783,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1149 7),Z4157,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2205,Z2841⟩,⟨⟨Z473,Z3919,Z473,Z473⟩,(R u94 Z1531 94),Z2362,(R u57 Z2954 57)⟩,⟨⟨(R u94 Z697 94),(R Z3992 u20 20),(R u94 Z697 94),(R u94 Z697 94)⟩,(R Z1761 u100 100),Z2486,(R u60 Z3269 60)⟩,⟨⟨Z901,(R Z4079 u100 100),Z901,Z901⟩,Z2023,Z2686,Z3579⟩⟩,⟨⟨⟨Z261,Z3826,Z261,Z261⟩,Z1212,(R u60 Z2235 60),Z2885⟩,⟨⟨(R Z515 u12 12),Z3938,(R Z515 u12 12),(R Z515 u12 12)⟩,Z1553,Z2383,(R u57 Z3123 57)⟩,⟨⟨(R u71 Z740 71),Z4010,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1830,Z2544,Z3310⟩,⟨⟨Z950,Z4100,Z950,Z950⟩,(R Z2059 u100 100),Z2755,Z3654⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3866,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u57 (R u27 Z1251 27) 57),(R u37 Z2290 37),Z2906⟩,⟨⟨(R Z596 u92 92),(R Z3955 u12 12),(R Z596 u92 92),(R Z596 u92 92)⟩,(R Z1605 u91 91),Z2415,(R Z3181 u30 30)⟩,⟨⟨Z791,(R Z4028 u26 26),Z791,Z791⟩,(R u101 Z1898 101),(R Z2593 u122 122),Z3351⟩,⟨⟨(R Z1022 u92 92),Z4118,(R Z1022 u92 92),(R Z1022 u92 92)⟩,Z2117,Z2781,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3715,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1046 u5 5),Z4123,(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z2139,Z2791⟩,⟨⟨(R u7 Z341 7),Z3876,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u121 Z1271 121),(R u101 Z2307 101),Z2911⟩,⟨⟨Z605,Z3961,Z605,Z605⟩,(R u94 Z1647 94),Z2427,(R u94 Z3193 94)⟩,⟨⟨Z799,(R Z4050 u32 32),Z799,Z799⟩,(R u37 Z1906 37),Z2601,Z3386⟩⟩,⟨⟨⟨Z61,Z3762,Z61,Z61⟩,⟨(R u94 Z1119 94),Z4142,(R u94 Z1119 94),(R u94 Z1119 94)⟩,(R Z2168 u122 122),Z2815⟩,⟨⟨(R u65 Z424 65),(R Z3900 u20 20),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1461,Z2343,(R u121 Z2940 121)⟩,⟨⟨Z657,(R Z3980 u20 20),Z657,Z657⟩,Z1727,Z2470,Z3257⟩,⟨⟨(R u65 Z853 65),(R (R Z4067 u32 32) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1957,Z2650,Z3486⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3791,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1167 71),Z4164,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2220,Z2856⟩,⟨⟨Z480,Z3924,Z480,Z480⟩,(R u94 Z1538 94),Z2370,(R u60 (R u28 Z3067 28) 60)⟩,⟨⟨(R u7 Z713 7),(R Z3998 u20 20),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1787,(R u57 Z2497 57),Z3278⟩,⟨⟨Z906,Z4087,Z906,Z906⟩,Z2028,(R u37 Z2710 37),Z3620⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3833,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1220,Z2256,Z2891⟩,⟨⟨(R Z544 u91 91),(R Z3944 u12 12),(R Z544 u91 91),(R Z544 u91 91)⟩,Z1569,Z2392,(R u121 Z3138 121)⟩,⟨⟨(R u71 Z749 71),Z4016,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u37 Z1873 37),Z2567,Z3321⟩,⟨⟨Z1002,(R Z4106 u100 100),Z1002,Z1002⟩,(R u57 Z2074 57),Z2764,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1073 u69 69),Z4129,(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z2143,Z2795⟩,⟨⟨(R u71 Z366 71),Z3880,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u94 Z1319 94),(R u101 Z2317 101),(R u57 Z2923 57)⟩,⟨⟨(R Z621 u5 5),Z3967,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u37 (R u1 Z1672 1) 37),Z2435,(R Z3205 u122 122)⟩,⟨⟨Z803,Z4054,Z803,Z803⟩,(R u37 Z1911 37),(R Z2619 u59 59),Z3425⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3773,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1129,Z4148,Z1129,Z1129⟩,(R Z2193 u59 59),Z2830⟩,⟨⟨Z436,(R Z3904 u26 26),Z436,Z436⟩,(R u94 Z1475 94),Z2347,(R u121 Z2944 121)⟩,⟨⟨(R Z677 u30 30),(R Z3985 u20 20),(R Z677 u30 30),(R Z677 u30 30)⟩,Z1734,Z2475,Z3261⟩,⟨⟨Z871,(R Z4071 u32 32),Z871,Z871⟩,(R u37 (R u7 Z1974 7) 37),(R u60 Z2658 60),Z3506⟩⟩,⟨⟨⟨Z154,Z3816,Z154,Z154⟩,(R u71 Z1174 71),Z2224,Z2862⟩,⟨⟨Z486,Z3928,Z486,Z486⟩,(R u94 Z1542 94),Z2374,(R u57 Z3106 57)⟩,⟨⟨(R u7 Z722 7),Z4003,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1814 u100 100),(R u121 Z2516 121),Z3294⟩,⟨⟨Z915,Z4091,Z915,Z915⟩,Z2034,(R u101 Z2729 101),Z3642⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3854,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1226,(R (R Z2274 u100 100) u124 124),Z2896⟩,⟨⟨Z577,(R (R Z3948 u12 12) u100 100),Z577,Z577⟩,Z1582,Z2404,(R u121 Z3149 121)⟩,⟨⟨Z762,(R Z4021 u26 26),Z762,Z762⟩,(R u37 (R Z1888 u5 5) 37),Z2583,Z3328⟩,⟨⟨Z1009,(R Z4110 u100 100),Z1009,Z1009⟩,(R u121 Z2093 121),Z2769,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3753,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1083,Z4133,Z1083,Z1083⟩,Z2152,Z2802⟩,⟨⟨(R u71 Z370 71),Z3884,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u28 (R u27 Z1342 27) 28),Z2332,(R u57 Z2927 57)⟩,⟨⟨Z644,Z3971,Z644,Z644⟩,(R u101 (R u65 Z1698 65) 101),Z2458,(R Z3233 u59 59)⟩,⟨⟨Z811,Z4058,Z811,Z811⟩,(R u101 Z1933 101),Z2642,Z3445⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3778,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1145 7),Z4153,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2198,Z2836⟩,⟨⟨Z467,Z3914,Z467,Z467⟩,(R u94 Z1528 94),Z2358,(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨(R u94 Z694 94),(R Z3989 u20 20),(R u94 Z694 94),(R u94 Z694 94)⟩,Z1757,Z2483,(R u60 Z3265 60)⟩,⟨⟨Z894,(R Z4075 u32 32),Z894,Z894⟩,(R u101 (R u71 Z2000 71) 101),Z2674,Z3550⟩⟩,⟨⟨⟨Z184,Z3823,Z184,Z184⟩,Z1198,(R u60 Z2229 60),Z2881⟩,⟨⟨Z493,Z3932,Z493,Z493⟩,(R u94 Z1547 94),Z2380,(R u57 Z3116 57)⟩,⟨⟨(R u71 Z733 71),Z4007,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1823,(R u121 Z2529 121),Z3304⟩,⟨⟨(R Z940 u20 20),Z4095,(R Z940 u20 20),(R Z940 u20 20)⟩,Z2053,(R u101 Z2742 101),Z3651⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3861,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1232,(R u37 Z2281 37),Z2900⟩,⟨⟨Z587,(R Z3952 u12 12),Z587,Z587⟩,Z1594,Z2411,Z3172⟩,⟨⟨Z785,(R Z4025 u26 26),Z785,Z785⟩,(R u101 Z1892 101),Z2590,Z3337⟩,⟨⟨(R Z1018 u92 92),Z4115,(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R u121 Z2106 121),Z2773,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3757,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1101 u30 30),Z4138,(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2161,Z2807⟩,⟨⟨(R u1 Z398 1),(R Z3896 u12 12),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u28 (R u27 Z1349 27) 28),Z2339,(R u121 Z2936 121)⟩,⟨⟨Z652,Z3975,Z652,Z652⟩,Z1723,Z2463,Z3252⟩,⟨⟨(R u65 Z843 65),Z4063,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u101 Z1938 101),Z2646,Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3784,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1158 71),Z4158,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2214,Z2843⟩,⟨⟨Z476,Z3920,Z476,Z476⟩,(R u94 Z1532 94),Z2366,(R u121 Z3036 121)⟩,⟨⟨(R u94 Z698 94),(R Z3993 u20 20),(R u94 Z698 94),(R u94 Z698 94)⟩,(R Z1762 u100 100),Z2487,(R u60 Z3270 60)⟩,⟨⟨Z902,(R Z4080 u100 100),Z902,Z902⟩,Z2024,(R (R Z2694 u100 100) u124 124),Z3589⟩⟩,⟨⟨⟨Z264,Z3827,Z264,Z264⟩,Z1213,(R u60 Z2237 60),Z2886⟩,⟨⟨Z520,(R Z3939 u12 12),Z520,Z520⟩,(R u27 Z1564 27),Z2385,(R u57 Z3124 57)⟩,⟨⟨(R u71 Z742 71),Z4011,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1839,Z2562,(R Z3311 u124 124)⟩,⟨⟨(R Z964 u91 91),Z4102,(R Z964 u91 91),(R Z964 u91 91)⟩,(R Z2060 u100 100),Z2757,Z3656⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3868,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1253 57),(R u37 Z2291 37),Z2907⟩,⟨⟨(R Z597 u92 92),(R Z3956 u12 12),(R Z597 u92 92),(R Z597 u92 92)⟩,(R u94 Z1634 94),Z2418,(R Z3182 u30 30)⟩,⟨⟨Z794,(R Z4029 u26 26),Z794,Z794⟩,(R u101 Z1899 101),Z2594,Z3353⟩,⟨⟨Z1023,Z4119,Z1023,Z1023⟩,Z2119,Z2783,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1062,Z4124,Z1062,Z1062⟩,Z2140,Z2792⟩,⟨⟨(R u7 Z343 7),Z3877,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u121 Z1279 121),(R u101 Z2310 101),(R u57 Z2915 57)⟩,⟨⟨Z606,(R Z3962 u26 26),Z606,Z606⟩,(R u94 Z1648 94),Z2430,(R u94 Z3199 94)⟩,⟨⟨Z800,Z4051,Z800,Z800⟩,(R u37 Z1907 37),(R Z2615 u59 59),Z3388⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u94 Z1120 94),Z4143,(R u94 Z1120 94),(R u94 Z1120 94)⟩,(R Z2169 u122 122),Z2817⟩,⟨⟨(R u65 Z427 65),Z3901,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1469 u30 30),Z2344,(R u121 Z2941 121)⟩,⟨⟨Z661,(R (R Z3981 u20 20) u26 26),Z661,Z661⟩,Z1728,Z2472,Z3258⟩,⟨⟨(R u65 Z854 65),(R Z4068 u32 32),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u37 (R u7 Z1962 7) 37),(R u60 Z2652 60),Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3792,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1169 71),Z4167,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2221,Z2858⟩,⟨⟨Z481,Z3925,Z481,Z481⟩,(R u94 Z1539 94),Z2371,(R u60 (R u28 Z3071 28) 60)⟩,⟨⟨(R u7 Z714 7),(R Z3999 u26 26),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1788,(R u57 Z2499 57),(R u60 Z3281 60)⟩,⟨⟨Z907,Z4088,Z907,Z907⟩,Z2029,(R u37 Z2712 37),Z3632⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3835,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1221,Z2262,Z2892⟩,⟨⟨(R Z545 u91 91),(R (R Z3945 u12 12) u32 32),(R Z545 u91 91),(R Z545 u91 91)⟩,(R u27 Z1571 27),Z2394,(R u121 Z3142 121)⟩,⟨⟨(R u71 Z751 71),(R Z4018 u26 26),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u37 Z1875 37),Z2573,Z3322⟩,⟨⟨Z1003,(R Z4107 u100 100),Z1003,Z1003⟩,(R u57 Z2076 57),Z2766,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3733,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1075 u69 69),Z4130,(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z2144,Z2796⟩,⟨⟨(R u71 Z367 71),Z3881,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u94 Z1320 94),Z2325,(R u57 Z2924 57)⟩,⟨⟨Z637,(R Z3968 u100 100),Z637,Z637⟩,(R u37 (R u1 Z1677 1) 37),Z2442,Z3211⟩,⟨⟨Z804,Z4055,Z804,Z804⟩,(R u37 Z1913 37),Z2627,Z3427⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3774,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1137 7),Z4149,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2194 u59 59),Z2832⟩,⟨⟨Z440,Z3908,Z440,Z440⟩,(R u94 Z1482 94),Z2348,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z678 u30 30),(R Z3986 u20 20),(R Z678 u30 30),(R Z678 u30 30)⟩,Z1735,Z2476,Z3262⟩,⟨⟨Z883,(R Z4072 u32 32),Z883,Z883⟩,(R u101 (R u71 Z1988 71) 101),Z2659,Z3519⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3820,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u71 Z1175 71),Z2225,Z2866⟩,⟨⟨Z487,Z3929,Z487,Z487⟩,(R u94 Z1543 94),Z2377,(R u57 Z3110 57)⟩,⟨⟨(R u7 Z723 7),Z4004,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1817,(R u121 Z2519 121),Z3298⟩,⟨⟨Z917,Z4092,Z917,Z917⟩,Z2035,(R u101 Z2732 101),Z3644⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3858,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1227,(R (R Z2275 u100 100) u124 124),Z2897⟩,⟨⟨Z581,(R Z3949 u12 12),Z581,Z581⟩,Z1583,Z2406,(R u121 Z3150 121)⟩,⟨⟨Z773,(R (R Z4022 u26 26) u100 100),Z773,Z773⟩,(R u101 Z1889 101),Z2586,Z3331⟩,⟨⟨Z1012,(R Z4112 u100 100),Z1012,Z1012⟩,(R u121 Z2096 121),Z2770,Z3677⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3754,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1095,Z4134,Z1095,Z1095⟩,Z2154,Z2803⟩,⟨⟨Z386,Z3885,Z386,Z386⟩,(R u28 (R u27 Z1344 27) 28),Z2333,(R u57 Z2928 57)⟩,⟨⟨(R Z646 u69 69),Z3972,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u101 (R u65 Z1703 65) 101),Z2460,(R Z3234 u59 59)⟩,⟨⟨(R u1 Z823 1),Z4059,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u101 Z1934 101),Z2643,Z3449⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3780,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1146 7),Z4154,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2201,Z2837⟩,⟨⟨Z469,(R Z3915 u100 100),Z469,Z469⟩,(R u94 Z1529 94),Z2359,(R u57 Z2951 57)⟩,⟨⟨(R u94 Z695 94),(R Z3990 u20 20),(R u94 Z695 94),(R u94 Z695 94)⟩,Z1758,Z2484,Z3266⟩,⟨⟨Z895,(R Z4077 u32 32),Z895,Z895⟩,Z2011,Z2677,Z3572⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3824,(R Z189 u100 100),(R Z189 u100 100)⟩,(R (R Z1207 u20 20) u32 32),(R u60 Z2231 60),Z2882⟩,⟨⟨(R u27 Z509 27),Z3935,(R u27 Z509 27),(R u27 Z509 27)⟩,(R u94 Z1550 94),Z2381,(R u57 Z3117 57)⟩,⟨⟨(R u71 Z736 71),Z4008,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1824,(R u121 Z2532 121),Z3305⟩,⟨⟨Z944,Z4096,Z944,Z944⟩,Z2057,Z2748,Z3652⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3862,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1235,(R u37 Z2284 37),Z2901⟩,⟨⟨(R Z593 u92 92),(R Z3953 u12 12),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1595,Z2412,Z3179⟩,⟨⟨Z788,(R Z4026 u26 26),Z788,Z788⟩,(R u101 Z1895 101),(R Z2591 u122 122),Z3339⟩,⟨⟨(R Z1020 u92 92),Z4116,(R Z1020 u92 92),(R Z1020 u92 92)⟩,(R u121 Z2109 121),Z2776,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3758,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1102 u30 30),Z4139,(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R Z2164 u122 122),Z2808⟩,⟨⟨(R u1 Z405 1),Z3897,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u27 Z1358 27),Z2340,(R u121 Z2937 121)⟩,⟨⟨Z653,Z3976,Z653,Z653⟩,Z1724,Z2465,Z3253⟩,⟨⟨(R u65 Z845 65),Z4064,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u101 Z1939 101),Z2647,Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3786,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1161 71),Z4160,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2217,Z2847⟩,⟨⟨Z477,Z3921,Z477,Z477⟩,(R u94 Z1533 94),Z2367,(R u121 Z3037 121)⟩,⟨⟨Z700,(R Z3994 u20 20),Z700,Z700⟩,Z1763,Z2488,Z3272⟩,⟨⟨Z903,Z4083,Z903,Z903⟩,Z2025,(R (R Z2697 u100 100) u124 124),Z3593⟩⟩,⟨⟨⟨Z267,Z3828,Z267,Z267⟩,Z1215,(R u60 Z2240 60),Z2887⟩,⟨⟨Z523,(R (R Z3940 u12 12) u20 20),Z523,Z523⟩,(R u27 Z1565 27),Z2386,(R u121 Z3132 121)⟩,⟨⟨(R u71 Z745 71),Z4012,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1842,Z2563,(R Z3315 u124 124)⟩,⟨⟨(R Z969 u91 91),(R Z4103 u100 100),(R Z969 u91 91),(R Z969 u91 91)⟩,Z2064,Z2758,Z3658⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3873,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1254 57),(R u37 Z2294 37),Z2908⟩,⟨⟨(R Z598 u92 92),(R Z3958 u12 12),(R Z598 u92 92),(R Z598 u92 92)⟩,(R u94 Z1635 94),Z2420,(R Z3183 u30 30)⟩,⟨⟨Z795,(R Z4030 u26 26),Z795,Z795⟩,(R u101 Z1901 101),Z2595,Z3382⟩,⟨⟨Z1025,Z4120,Z1025,Z1025⟩,Z2122,Z2784,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3718,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1070 u69 69),Z4125,(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z2141,Z2793⟩,⟨⟨(R u7 Z344 7),Z3878,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u121 Z1280 121),(R u101 Z2311 101),(R u57 Z2916 57)⟩,⟨⟨Z609,Z3964,Z609,Z609⟩,(R Z1657 u92 92),Z2432,(R u94 Z3200 94)⟩,⟨⟨Z801,Z4052,Z801,Z801⟩,(R u37 Z1908 37),(R Z2616 u59 59),Z3390⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3767,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u94 Z1122 94),Z4145,(R u94 Z1122 94),(R u94 Z1122 94)⟩,Z2170,Z2824⟩,⟨⟨(R u65 Z428 65),Z3902,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1470 u30 30),Z2345,(R u121 Z2942 121)⟩,⟨⟨Z670,(R Z3983 u20 20),Z670,Z670⟩,Z1729,Z2473,Z3259⟩,⟨⟨Z859,(R Z4069 u32 32),Z859,Z859⟩,(R u37 (R u7 Z1971 7) 37),Z2653,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3801,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1171 71),Z2222,Z2859⟩,⟨⟨Z482,Z3926,Z482,Z482⟩,(R u94 Z1540 94),Z2372,(R u60 (R Z3073 u59 59) 60)⟩,⟨⟨(R u7 Z716 7),Z4001,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1791,(R u57 Z2503 57),Z3292⟩,⟨⟨Z908,Z4089,Z908,Z908⟩,Z2030,(R u37 Z2716 37),Z3633⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3837,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1224,(R (R Z2270 u100 100) u124 124),Z2893⟩,⟨⟨Z573,(R Z3946 u12 12),Z573,Z573⟩,(R u27 Z1572 27),Z2398,(R u121 Z3143 121)⟩,⟨⟨Z754,(R (R Z4019 u26 26) u32 32),Z754,Z754⟩,(R u37 Z1879 37),Z2579,Z3325⟩,⟨⟨Z1006,(R Z4108 u100 100),Z1006,Z1006⟩,(R u57 Z2080 57),Z2767,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3739,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,Z4131,Z1076,Z1076⟩,Z2145,Z2797⟩,⟨⟨(R u71 Z368 71),Z3882,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u94 Z1331 94),Z2329,(R u57 Z2925 57)⟩,⟨⟨Z638,Z3969,Z638,Z638⟩,(R u37 (R u1 Z1678 1) 37),Z2443,Z3231⟩,⟨⟨Z805,Z4056,Z805,Z805⟩,Z1931,Z2630,Z3430⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3775,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1139 7),Z4151,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2195 u59 59),Z2833⟩,⟨⟨Z447,(R Z3909 u32 32),Z447,Z447⟩,Z1499,Z2349,(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨(R u94 Z688 94),(R (R Z3987 u20 20) u100 100),(R u94 Z688 94),(R u94 Z688 94)⟩,Z1737,Z2477,Z3263⟩,⟨⟨Z891,(R Z4073 u32 32),Z891,Z891⟩,(R u101 (R u71 Z1997 71) 101),(R u60 Z2661 60),Z3525⟩⟩,⟨⟨⟨Z179,Z3821,Z179,Z179⟩,Z1182,(R u60 Z2226 60),Z2867⟩,⟨⟨Z488,Z3930,Z488,Z488⟩,(R u94 Z1544 94),Z2378,(R u57 Z3111 57)⟩,⟨⟨(R u7 Z725 7),(R Z4005 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1819,(R u121 Z2523 121),Z3299⟩,⟨⟨(R u27 Z932 27),Z4093,(R u27 Z932 27),(R u27 Z932 27)⟩,Z2051,(R u101 Z2734 101),Z3645⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3859,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1228,Z2276,Z2898⟩,⟨⟨Z583,(R Z3950 u12 12),Z583,Z583⟩,Z1588,Z2408,Z3158⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z4023 u26 26),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,(R u101 Z1890 101),(R Z2588 u122 122),Z3333⟩,⟨⟨Z1015,(R Z4113 u100 100),Z1015,Z1015⟩,(R u121 Z2100 121),Z2771,Z3689⟩⟩⟩,⟨⟨⟨⟨Z35,Z3755,Z35,Z35⟩,⟨(R Z1098 u30 30),Z4135,(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2156,Z2804⟩,⟨⟨Z387,Z3886,Z387,Z387⟩,(R u28 (R u27 Z1346 27) 28),Z2335,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨(R Z649 u69 69),Z3973,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u101 (R u65 Z1704 65) 101),Z2461,(R Z3236 u59 59)⟩,⟨⟨Z833,Z4060,Z833,Z833⟩,(R u101 Z1936 101),Z2644,Z3458⟩⟩,⟨⟨⟨Z87,Z3782,Z87,Z87⟩,⟨(R u7 Z1148 7),Z4156,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2203,Z2839⟩,⟨⟨Z470,(R Z3916 u100 100),Z470,Z470⟩,(R u94 Z1530 94),Z2361,(R u57 Z2952 57)⟩,⟨⟨Z696,(R Z3991 u20 20),Z696,Z696⟩,(R Z1760 u100 100),Z2485,Z3267⟩,⟨⟨Z899,(R Z4078 u32 32),Z899,Z899⟩,Z2022,Z2680,Z3574⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3825,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1209,Z2234,Z2884⟩,⟨⟨(R u27 Z512 27),Z3936,(R u27 Z512 27),(R u27 Z512 27)⟩,(R u94 Z1551 94),Z2382,(R u57 Z3118 57)⟩,⟨⟨(R u71 Z739 71),Z4009,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1829,Z2541,Z3306⟩,⟨⟨Z947,Z4099,Z947,Z947⟩,(R Z2058 u100 100),Z2753,Z3653⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3863,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 (R u27 Z1248 27) 57),(R u37 Z2285 37),Z2903⟩,⟨⟨(R Z595 u92 92),(R Z3954 u12 12),(R Z595 u92 92),(R Z595 u92 92)⟩,(R Z1600 u91 91),Z2414,(R Z3180 u30 30)⟩,⟨⟨Z790,(R Z4027 u26 26),Z790,Z790⟩,(R u101 Z1896 101),(R Z2592 u122 122),Z3341⟩,⟨⟨(R Z1021 u92 92),Z4117,(R Z1021 u92 92),(R Z1021 u92 92)⟩,Z2112,Z2780,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3759,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u94 Z1104 94),Z4140,(R u94 Z1104 94),(R u94 Z1104 94)⟩,(R Z2166 u122 122),Z2811⟩,⟨⟨(R u65 Z415 65),Z3898,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R u27 Z1367 27) u59 59),Z2341,(R u121 Z2938 121)⟩,⟨⟨Z654,Z3978,Z654,Z654⟩,Z1725,Z2466,Z3255⟩,⟨⟨(R u65 Z849 65),(R Z4065 u32 32),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u101 Z1940 101),Z2648,Z3477⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3787,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1163 71),Z4161,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2218,Z2850⟩,⟨⟨Z478,Z3922,Z478,Z478⟩,(R u94 Z1534 94),Z2368,(R u121 Z3039 121)⟩,⟨⟨Z705,(R Z3995 u20 20),Z705,Z705⟩,Z1765,(R u57 Z2490 57),(R u60 Z3275 60)⟩,⟨⟨Z904,Z4085,Z904,Z904⟩,Z2026,Z2700,Z3596⟩⟩,⟨⟨⟨Z288,Z3829,Z288,Z288⟩,Z1217,Z2250,Z2888⟩,⟨⟨Z526,(R Z3941 u12 12),Z526,Z526⟩,(R u27 Z1566 27),Z2388,(R u121 Z3136 121)⟩,⟨⟨(R u71 Z746 71),Z4013,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1843,Z2564,Z3318⟩,⟨⟨Z999,(R Z4104 u100 100),Z999,Z999⟩,(R u57 Z2067 57),Z2760,Z3661⟩⟩,⟨⟨⟨Z334,Z3874,Z334,Z334⟩,(R u121 Z1268 121),Z2299,Z2909⟩,⟨⟨Z599,(R Z3959 u12 12),Z599,Z599⟩,(R u94 Z1636 94),Z2421,(R Z3184 u30 30)⟩,⟨⟨Z796,(R Z4032 u26 26),Z796,Z796⟩,(R u101 (R Z1904 u69 69) 101),Z2597,Z3384⟩,⟨⟨Z1028,Z4121,Z1028,Z1028⟩,Z2126,Z2786,Z3712⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2483064 ok2483064)
