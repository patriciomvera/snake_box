import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2446910 : Store4 := (node (node (node (node (node (lf 57349) (lf 11437512784544503578662) (lf 108203214782563847118798918) (lf 3178861)) (node (lf 10035389081661512712200) (lf 12819292319) (lf 1958121) (lf 10200875032)) (node (lf 85837127663781805736230924) (lf 6241787981) (lf 17114710206) (lf 13893009460)) (node (lf 125356406513796) (lf 136904298930377) (lf 3440941) (lf 16643981398))) (node (node (lf 4630814725) (lf 12416622745) (lf 57731273269289) (lf 3539321)) (node (lf 10268876933) (lf 811075) (lf 13651140118578578866226) (lf 10469310492)) (node (lf 14966579355) (lf 909391) (lf 3285391) (lf 126456051843126)) (node (lf 10920940888539839889416) (lf 12839366271999406604316) (lf 3391803) (lf 139654620758136))) (node (node (lf 1368199) (lf 1548349) (lf 1925227) (lf 10201653272)) (node (lf 100066162565254) (lf 98530627489893313900199942) (lf 7986667575) (lf 12080021544)) (node (lf 10805813401) (lf 1777861) (lf 3490065) (lf 15033172035)) (node (lf 11068532865973856010252) (lf 123160269275294) (lf 3490121) (lf 11068532865973856010252))) (node (node (lf 24740957921293) (lf 12685058205) (lf 139104127639781) (lf 1695879)) (node (lf 32437673631771) (lf 8560262142083443769480) (lf 2072701) (lf 12482723884)) (node (lf 29140078338083) (lf 53332287348809) (lf 3490077) (lf 1695830)) (node (lf 11363716799950764785700) (lf 7181475939) (lf 3359067) (lf 11363716799950764785700)))) (node (node (node (lf 9518817198302440767492) (lf 855785096552431766) (lf 131407277777063) (lf 3309935)) (node (lf 1220629) (lf 140200551866527) (lf 1941713) (lf 102264782405656)) (node (lf 8117414157133615939732) (lf 14027432133) (lf 8523849849) (lf 126455917625396)) (node (lf 30239724216359) (lf 1117015867454455960) (lf 3375413) (lf 126458870415456))) (node (node (lf 10000375941) (lf 1116994424628740248) (lf 66527500509225) (lf 3391869)) (node (lf 12147925125) (lf 55530505150469) (lf 8389566565) (lf 102265050841116)) (node (lf 8191210140627843104918) (lf 1958095) (lf 3350935) (lf 109963645616186)) (node (lf 32438747504683) (lf 139103322218701) (lf 3277119) (lf 32438747504683))) (node (node (lf 22541129293829) (lf 33539064438813) (lf 16040943787) (lf 1105960)) (node (lf 10330573015638421454868) (lf 126457663250566) (lf 136904835801273) (lf 13422362664)) (node (lf 1008894837821505688) (lf 1613973) (lf 3178773) (lf 16912449603)) (node (lf 11142328850567594852390) (lf 53332689952801) (lf 3260747) (lf 11142328850567594852390))) (node (node (lf 253969) (lf 1564735) (lf 139104127590605) (lf 15033491552)) (node (lf 10404369013426501148690) (lf 876621) (lf 16980476124) (lf 1695788)) (node (lf 55528357437477) (lf 48934106505241) (lf 3457315) (lf 15302516836)) (node (lf 11363716799950764670996) (lf 1876069) (lf 3514795) (lf 11363716799950764670996)))) (node (node (node (lf 10872733828) (lf 855785096552431766) (lf 127558852591782) (lf 3506547)) (node (lf 15944596496389) (lf 1564857) (lf 1007733) (lf 13892780056)) (node (lf 4228112411) (lf 15906480325) (lf 211114689232992) (lf 102266795671606)) (node (lf 88858040197222780681601030) (lf 6376087579) (lf 3506485) (lf 126459138850916))) (node (node (lf 13221798021) (lf 94905178124558541550665770) (lf 16712016103) (lf 3539325)) (node (lf 30238650343447) (lf 125907840344261) (lf 8121147495) (lf 10469687324)) (node (lf 18143888220177) (lf 12396576851988690042896) (lf 3547567) (lf 125356808634426)) (node (lf 10994736881380318601250) (lf 14832738461) (lf 3227973) (lf 10994736881380318601250))) (node (node (lf 22541666230281) (lf 68723570810925) (lf 59930565189677) (lf 12080701492)) (node (lf 119309428007061) (lf 99135164195684672269221896) (lf 136904768684216) (lf 15033172008)) (node (lf 11208532131) (lf 14832672917) (lf 3408153) (lf 13422477384)) (node (lf 3557187603) (lf 123710025212121) (lf 3211601) (lf 3557187603))) (node (node (lf 647215) (lf 69823216705583) (lf 69826438291503) (lf 15436144742)) (node (lf 1286173) (lf 876635) (lf 139104060407996) (lf 15435874348)) (node (lf 29140078338053) (lf 66526963769369) (lf 3375401) (lf 16644694136)) (node (lf 103366442524820) (lf 107598678058756990325784612) (lf 3457381) (lf 103366442524820)))) (node (node (node (lf 2483101701) (lf 136901614297269) (lf 57731273498697) (lf 3424633)) (node (lf 10182728842672787832836) (lf 1548449) (lf 974899) (lf 126454038577176)) (node (lf 12819112095) (lf 8707854109071898083468) (lf 3219847) (lf 13893025846)) (node (lf 126455045701766) (lf 53332555816989) (lf 3473719) (lf 136354877866086))) (node (node (lf 319495) (lf 104466222637210) (lf 15638241481) (lf 3211649)) (node (lf 84022336846697872777953286) (lf 15369543813) (lf 8523800663) (lf 136349911810076)) (node (lf 10625756950164884652048) (lf 15101206733) (lf 3211535) (lf 139650460008506)) (node (lf 59926403964965) (lf 53332690034775) (lf 3342663) (lf 59926403964965))) (node (node (lf 110511187370117) (lf 12685107357) (lf 68726792233005) (lf 13422362631)) (node (lf 7969822186296669536392) (lf 114912455598217) (lf 8389615707) (lf 16912449576)) (node (lf 1351717) (lf 12618104422856315822102) (lf 3195163) (lf 136352864600136)) (node (lf 3959840803) (lf 1013431976714698912) (lf 3424599) (lf 3959840803))) (node (node (lf 13825720454) (lf 11732696719070832476190) (lf 17114718443) (lf 16912539772)) (node (lf 33537319477269) (lf 1925327) (lf 8523604031) (lf 100067638165556)) (node (lf 125906229436549) (lf 15101272217) (lf 3522857) (lf 17047347326)) (node (lf 34638307680279) (lf 127558718357668) (lf 3408231) (lf 34638307680279))))) (node (node (node (node (lf 155653) (lf 11437512784544503578646) (lf 108203214782563847118798886) (lf 3211631)) (node (lf 1543675923) (lf 17114325175) (lf 1958097) (lf 10200907800)) (node (lf 86322065875085) (lf 6241755205) (lf 17114579134) (lf 12080300084)) (node (lf 1368103) (lf 123709622395033) (lf 3457325) (lf 16912449622))) (node (node (lf 10000343173) (lf 16711622837) (lf 66527500738633) (lf 3187075)) (node (lf 12147957909) (lf 1613893) (lf 8389599349) (lf 10469343260)) (node (lf 12819095703) (lf 1712335) (lf 3293443) (lf 136351656640566)) (node (lf 1333122667058085896) (lf 15101305037) (lf 3440955) (lf 139654889193596))) (node (node (lf 1630343) (lf 33539064504365) (lf 7315742763) (lf 10469212167)) (node (lf 1253401) (lf 98531217785703672605851654) (lf 2039929) (lf 12214255656)) (node (lf 123705863938201) (lf 1777813) (lf 3391763) (lf 15301640259)) (node (lf 4228243495) (lf 139652943691934) (lf 3162443) (lf 4228243495))) (node (node (lf 24740957888517) (lf 16980091061) (lf 16980484325) (lf 704519)) (node (lf 32437539397651) (lf 8560262142083443753096) (lf 8389615725) (lf 548908)) (node (lf 55528357404707) (lf 66526963769431) (lf 3522845) (lf 15033172047)) (node (lf 11363716799950764785684) (lf 6778806307) (lf 3277149) (lf 11363716799950764785684)))) (node (node (node (lf 1106053) (lf 104465954168998) (lf 130857454854342) (lf 3482023)) (node (lf 15944596496403) (lf 140200551833759) (lf 1908945) (lf 10201096216)) (node (lf 8117414157133615939724) (lf 15906513101) (lf 8523849825) (lf 136351522422836)) (node (lf 56628003282983) (lf 6376104027) (lf 3391797) (lf 136354475212896))) (node (node (lf 11074117765) (lf 1531963) (lf 15638257893) (lf 3416479)) (node (lf 1237015) (lf 11953832472922519257092) (lf 8389566517) (lf 10469531676)) (node (lf 1318945) (lf 1712209) (lf 3449251) (lf 13893058618)) (node (lf 32438613270563) (lf 123709890863261) (lf 3547567) (lf 32438613270563))) (node (node (lf 40133315338245) (lf 68723570860077) (lf 130857723322538) (lf 360455)) (node (lf 10330573011789929414664) (lf 1646665) (lf 16712007896) (lf 647208)) (node (lf 1335331) (lf 14832836805) (lf 3211543) (lf 17046683715)) (node (lf 3691421747) (lf 6510321697) (lf 3293515) (lf 3691421747))) (node (node (lf 385041) (lf 34638576148527) (lf 1135037413930598604) (lf 15301640199)) (node (lf 102815008792731) (lf 745551) (lf 16980476092) (lf 704556)) (node (lf 29139809902597) (lf 66526426882073) (lf 3522851) (lf 15435874383)) (node (lf 103915996881045) (lf 107598678076773038304280644) (lf 3375461) (lf 103915996881045)))) (node (node (node (lf 1089541) (lf 104465886920854) (lf 130857387475110) (lf 3252619)) (node (lf 29139004497941) (lf 1564833) (lf 958563) (lf 10201251864)) (node (lf 4228112407) (lf 13758931085) (lf 3162371) (lf 12214362166)) (node (lf 88859811084653856798556166) (lf 12765696389844770185242) (lf 3522869) (lf 136354743648356))) (node (node (lf 1105927) (lf 94905178124558541550665754) (lf 15638257865) (lf 3359103)) (node (lf 47830836387863) (lf 15369576645) (lf 8121147479) (lf 123155772080156)) (node (lf 53328528777241) (lf 12396644407632502292496) (lf 3383707) (lf 126456320278586)) (node (lf 129205167022243) (lf 16980353181) (lf 3342661) (lf 129205167022243))) (node (node (lf 40134926016521) (lf 68723570810909) (lf 68726792478765) (lf 12214255623)) (node (lf 6789122479188201341064) (lf 99135754527523827993837576) (lf 136904768684216) (lf 15301640232)) (node (lf 11476967587) (lf 120960776175764) (lf 3473689) (lf 123158724870216)) (node (lf 3959873587) (lf 123710025212113) (lf 3342673) (lf 3959873587))) (node (node (lf 9961593105864873607174) (lf 69823216705567) (lf 13503516619794991923246) (lf 16643981319)) (node (lf 15944730714125) (lf 12175328519692063703106) (lf 2089087) (lf 16643981356)) (node (lf 55528894341157) (lf 66526426767385) (lf 3408169) (lf 16912449615)) (node (lf 101167217803412) (lf 107598678076773038304034852) (lf 3506533) (lf 101167217803412)))) (node (node (node (lf 4630585349) (lf 12416639129) (lf 57731273498665) (lf 3449251)) (node (lf 99516339658901) (lf 104466222612640) (lf 1007715) (lf 136349643374616)) (node (lf 14966595743) (lf 663631) (lf 3227907) (lf 12214517814)) (node (lf 1333088032240467976) (lf 68725718605853) (lf 3506487) (lf 138553901154406))) (node (node (lf 581639) (lf 855787295844155546) (lf 136904835899593) (lf 3244417)) (node (lf 84023517438318590189256710) (lf 1026932878649892996) (lf 8523800631) (lf 138548935098396)) (node (lf 10805829789) (lf 15101206729) (lf 3244303) (lf 13422362691)) (node (lf 11068316684945203691532) (lf 69825498701911) (lf 3375433) (lf 11068316684945203691532))) (node (node (lf 83572078723204) (lf 16980091067) (lf 13429788191944845590604) (lf 13422878792)) (node (lf 7969822190145161576584) (lf 8560262142083443769540) (lf 8389615675) (lf 17046683688)) (node (lf 24741763391523) (lf 12618104419557713690646) (lf 3244315) (lf 138551887888456)) (node (lf 3959840787) (lf 1013431976446263456) (lf 3473751) (lf 3959840787))) (node (node (lf 2214731785) (lf 12819325111) (lf 17114718439) (lf 17046683655)) (node (lf 51129505521685) (lf 15705161932) (lf 115457101795695841518534718) (lf 102266661453876)) (node (lf 98967120789636) (lf 16711885001) (lf 3195179) (lf 15033172054)) (node (lf 30239992635415) (lf 129757741613220) (lf 3457383) (lf 30239992635415))))) (node (node (node (node (lf 286725) (lf 11437512780695877238806) (lf 108203214755541699262988326) (lf 3244399)) (node (lf 1812127763) (lf 17114325151) (lf 15906709713) (lf 98966247473176)) (node (lf 6936696433977169445004) (lf 7315497029) (lf 140203706269886) (lf 123157382692916)) (node (lf 30239321546787) (lf 136904298930329) (lf 3522861) (lf 17046683734))) (node (node (lf 11074084997) (lf 136901614280857) (lf 66527500738601) (lf 3219847)) (node (lf 10537312389) (lf 55530505183301) (lf 8121131109) (lf 98966515908636)) (node (lf 14966579351) (lf 1695943) (lf 3318163) (lf 138550679928886)) (node (lf 1333122667058069512) (lf 16980386013) (lf 3506491) (lf 1333122667058069512))) (node (node (lf 1122313) (lf 33539064504349) (lf 16040960235) (lf 10470088732)) (node (lf 48929945346057) (lf 113263121064070) (lf 8121131097) (lf 12482723880)) (node (lf 15100813469) (lf 1810629) (lf 3490067) (lf 15435874371)) (node (lf 7449468967) (lf 1843297) (lf 3195211) (lf 7449468967))) (node (node (lf 42334217805837) (lf 16980091037) (lf 15906676941) (lf 1106006)) (node (lf 50031738724379) (lf 647245) (lf 8389501021) (lf 13422362668)) (node (lf 29140078370853) (lf 53332287348761) (lf 3178785) (lf 15034081376)) (node (lf 11363716796102272647188) (lf 7181492323) (lf 3318163) (lf 11363716796102272647188)))) (node (node (node (lf 1335429) (lf 104465954168982) (lf 130857454854310) (lf 3359091)) (node (lf 29138736029715) (lf 12819341497) (lf 130857723298000) (lf 109961363914776)) (node (lf 8117414157133615890572) (lf 14027432077) (lf 8523817057) (lf 138550545711156)) (node (lf 56628540153895) (lf 6241869851) (lf 3424565) (lf 138553498501216))) (node (node (lf 13221601413) (lf 34638576050203) (lf 136904835916005) (lf 3441021)) (node (lf 30238247673875) (lf 11953940561512599404548) (lf 7852564533) (lf 109961632350236)) (node (lf 18144022470681) (lf 53331750395977) (lf 3482023) (lf 12482953274)) (node (lf 58827831877675) (lf 139103322218653) (lf 3178821) (lf 58827831877675))) (node (node (lf 22541666164741) (lf 68723570860061) (lf 1941613) (lf 1105964)) (node (lf 10330573015638421454856) (lf 40136939708425) (lf 16712007864) (lf 1695784)) (node (lf 2617548835) (lf 14832836757) (lf 3277079) (lf 13422420040)) (node (lf 3959857203) (lf 6510223393) (lf 3342667) (lf 3959857203))) (node (node (lf 647185) (lf 34638576148511) (lf 1957999) (lf 15301927012)) (node (lf 10604478619) (lf 876623) (lf 16980345020) (lf 15033172012)) (node (lf 55528894308389) (lf 66526963769417) (lf 3211559) (lf 15436734566)) (node (lf 846777897163456660) (lf 107598678076773038304280612) (lf 3391845) (lf 846777897163456660)))) (node (node (node (lf 872488965) (lf 12416639157) (lf 1908841) (lf 3375481)) (node (lf 29138736029701) (lf 1548473) (lf 958515) (lf 123155503644696)) (node (lf 10805829787) (lf 15906611405) (lf 3187075) (lf 109963377180726)) (node (lf 127005875298467) (lf 1810525) (lf 3359031) (lf 138553766936676))) (node (node (lf 73735) (lf 94905178115550791936065562) (lf 136904835915977) (lf 3383707)) (node (lf 47832447000599) (lf 13490495621) (lf 8121147447) (lf 125354795368476)) (node (lf 53328528777233) (lf 123709085556937) (lf 3211529) (lf 136351925076026)) (node (lf 12483649698) (lf 139103053652125) (lf 3211591) (lf 12483649698))) (node (node (lf 40134926082057) (lf 68723570745373) (lf 68726792429613) (lf 12214919222)) (node (lf 7969714099905612644488) (lf 99135754527527676485877768) (lf 8523849851) (lf 15435874344)) (node (lf 11476983971) (lf 48934106488855) (lf 3490073) (lf 125357748158536)) (node (lf 3691405347) (lf 1013431976714764496) (lf 3359063) (lf 3691405347))) (node (node (lf 1302663) (lf 69823216672815) (lf 13503584176538449985582) (lf 16644104312)) (node (lf 51129237069845) (lf 1695949) (lf 8523735135) (lf 16912449580)) (node (lf 55528357404677) (lf 15101272265) (lf 3457321) (lf 16913129596)) (node (lf 103366241058964) (lf 129757943210180) (lf 3539301) (lf 103366241058964)))) (node (node (node (lf 2483200005) (lf 16711622839) (lf 66527500755017) (lf 3473785)) (node (lf 10537345173) (lf 565315) (lf 1007667) (lf 138548666662936)) (node (lf 10671579287) (lf 647239) (lf 3252619) (lf 123157516910646)) (node (lf 1333122667058085924) (lf 68725987057693) (lf 3522871) (lf 139653412798566))) (node (node (lf 1122439) (lf 103366643761306) (lf 16712016073) (lf 3277185)) (node (lf 100615985504407) (lf 1630279) (lf 7986798679) (lf 139648446742556)) (node (lf 10805829785) (lf 1008921229322191048) (lf 3260687) (lf 647235)) (node (lf 11068532865973856059428) (lf 53332690001951) (lf 3408201) (lf 11068532865973856059428))) (node (node (lf 109960357789828) (lf 139100906021045) (lf 15906726117) (lf 647175)) (node (lf 7969822190145161560200) (lf 7969930299079227113608) (lf 8523833403) (lf 12080021548)) (node (lf 29139809902627) (lf 103367511432038939215052822) (lf 3277083) (lf 139651399532616)) (node (lf 1482805) (lf 1013430876934635680) (lf 3490135) (lf 1482805))) (node (node (lf 5435957257) (lf 12819325087) (lf 140203773485287) (lf 17046757502)) (node (lf 85835946946058649289785356) (lf 1679437) (lf 140203773386943) (lf 109963242962996)) (node (lf 125356406513826) (lf 14564270233) (lf 3260715) (lf 15301640278)) (node (lf 65424633159703) (lf 1062977070777794724) (lf 3506535) (lf 65424633159703))))) (node (node (node (node (lf 548869) (lf 11437512784544503480342) (lf 108203214782563847118569510) (lf 3285391)) (node (lf 10109040946669330530323) (lf 140200551866551) (lf 1941737) (lf 100065759117336)) (node (lf 8117288054694580748428) (lf 7315628109) (lf 140203706269886) (lf 125356405981236)) (node (lf 56627600613411) (lf 136903761928345) (lf 3359023) (lf 125359358771296))) (node (node (lf 13221568645) (lf 16711622809) (lf 57731139051561) (lf 3375485)) (node (lf 12147990677) (lf 55530236715013) (lf 8121131061) (lf 100066027552796)) (node (lf 14966841503) (lf 1827023) (lf 3326211) (lf 139650191573046)) (node (lf 1400875) (lf 15101304989) (lf 3522875) (lf 1400875))) (node (node (lf 13745036271621) (lf 68723570860085) (lf 15906726059) (lf 327687)) (node (lf 84628054144109948558278664) (lf 1035941177416278150) (lf 13872496543863466164312) (lf 548904)) (node (lf 15100813465) (lf 1810581) (lf 3522835) (lf 16643981379)) (node (lf 7449600047) (lf 6510338129) (lf 3244363) (lf 7449600047))) (node (node (lf 13691363460) (lf 1135011022429913244) (lf 16980484301) (lf 15033171975)) (node (lf 10404368998033204142098) (lf 745549) (lf 114852565098911132447113276) (lf 647212)) (node (lf 24741763391493) (lf 66526426882121) (lf 3359011) (lf 15301640271)) (node (lf 93091568025196665124454420) (lf 6913024035) (lf 3490145) (lf 93091568025196665124454420)))) (node (node (node (lf 1335431) (lf 101167352037526) (lf 1071984270166769830) (lf 3473779)) (node (lf 29139004465171) (lf 1564861) (lf 974965) (lf 10201194520)) (node (lf 2080595991) (lf 14832738501) (lf 8389599329) (lf 139650057355316)) (node (lf 56628540137507) (lf 8255168603) (lf 3473717) (lf 139653010145376))) (node (node (lf 11074183301) (lf 67623924883483) (lf 128108608659657) (lf 3473789)) (node (lf 47830433718291) (lf 13758963909) (lf 8523817079) (lf 13892812828)) (node (lf 53328528793625) (lf 53331750363153) (lf 3514795) (lf 123157785346106)) (node (lf 10994736874783114616866) (lf 16980353229) (lf 3195205) (lf 10994736874783114616866))) (node (node (lf 40134925950981) (lf 33538661785629) (lf 68726792478821) (lf 12080021511)) (node (lf 10330573015638421438472) (lf 99135754527527676485877828) (lf 16711876792) (lf 704552)) (node (lf 87650737709102135901454371) (lf 14564237461) (lf 3375385) (lf 13893173320)) (node (lf 3557187619) (lf 106389051217826615441096736) (lf 3178833) (lf 3557187619))) (node (node (lf 647199) (lf 69823216705591) (lf 69826438324327) (lf 15435874311)) (node (lf 12483543195) (lf 876611) (lf 139104060407996) (lf 15301640236)) (node (lf 55528088969221) (lf 53332287234073) (lf 3260711) (lf 16643981391)) (node (lf 103366442524836) (lf 107598382910851810972958756) (lf 3424613) (lf 103366442524836)))) (node (node (node (lf 1409359877) (lf 101717107974297) (lf 66527500755045) (lf 3408249)) (node (lf 29139004465157) (lf 12685090977) (lf 974947) (lf 125354526933016)) (node (lf 10805829783) (lf 15906480269) (lf 3195139) (lf 12214460470)) (node (lf 100066766635142) (lf 68725987057755) (lf 3408183) (lf 139653278580836))) (node (node (lf 188423) (lf 104466222637226) (lf 16712016101) (lf 3441023)) (node (lf 47832446984211) (lf 15369609413) (lf 8523800679) (lf 126454307012636)) (node (lf 53328528744465) (lf 14027432137) (lf 3162383) (lf 138550948364346)) (node (lf 15704875170) (lf 1826911) (lf 3227975) (lf 15704875170))) (node (node (lf 79790579942186610048679940) (lf 12685107381) (lf 59930162339885) (lf 12483354682)) (node (lf 7969822190145161576596) (lf 128107132035269) (lf 8389615723) (lf 16643981352)) (node (lf 93469629776035) (lf 12618104422856315822150) (lf 3522841) (lf 126457259802696)) (node (lf 3691405331) (lf 1013431976714764448) (lf 3408215) (lf 3691405331))) (node (node (lf 1695903) (lf 69823216672799) (lf 16040943847) (lf 16912449543)) (node (lf 51129237069837) (lf 1925325) (lf 8523735103) (lf 17046683692)) (node (lf 125906229436579) (lf 16711950553) (lf 3506473) (lf 17046683727)) (node (lf 1499191) (lf 129757943210148) (lf 3359079) (lf 1499191)))) (node (node (node (lf 4630683653) (lf 136901614297241) (lf 66527500754985) (lf 3506553)) (node (lf 99516071190661) (lf 581699) (lf 811059) (lf 139648178307096)) (node (lf 12819095707) (lf 778319) (lf 3260675) (lf 125356540198966)) (node (lf 10920940888539839889416) (lf 68725718491165) (lf 3359035) (lf 138555109113976))) (node (node (lf 1237127) (lf 104466155389082) (lf 1117020816129425608) (lf 10200743943)) (node (lf 86871620378758) (lf 56630687899719) (lf 7986798647) (lf 360488)) (node (lf 15100813471) (lf 1810649) (lf 3293455) (lf 704579)) (node (lf 90673421238057828838834188) (lf 140202833862815) (lf 3457353) (lf 90673421238057828838834188))) (node (node (lf 1155085) (lf 139100906021021) (lf 16980484331) (lf 1105999)) (node (lf 1269787) (lf 8560262138234951729288) (lf 8255266875) (lf 12214255660)) (node (lf 55528088969251) (lf 1777753) (lf 3440925) (lf 704591)) (node (lf 11363464594523139899412) (lf 6913040483) (lf 3539287) (lf 11363464594523139899412))) (node (node (lf 5436088337) (lf 17114325179) (lf 1958125) (lf 85772107743256)) (node (lf 85837127663781805736280084) (lf 5436448837) (lf 17114710238) (lf 12080242740)) (node (lf 125355399856260) (lf 16711884953) (lf 3309867) (lf 15435874390)) (node (lf 11437260579116744491030) (lf 1892455) (lf 3539303) (lf 11437260579116744491030))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e961b183710d25 0x1e9e3bd83670ea5 0x1e9c1b1836d0ea1 0x1ea6315858a8f4f) (w 0x18ac30b47ab8c2e 0x2429485268f5b 0x14a6295858c8a4f 0x13a23d7c26309d5)) (q (w 0x184c2e347b1874a 0x1ece00482f30a36 0xbea3dac3a905f5 0x72c0f147b7875e) (w 0x1eee3db84e88f73 0x17c23dec46705f5 0x1f062c787bf8c16 0x2428dc51d0a35))) (q (q (w 0x145c31285388a3b 0x3843e1c00900e6 0x40407f806301c6 0x1f1e31a85948f8b) (w 0x17ac2fbc6350bed 0x6341f684030f93 0x1f2e25f83df02d2 0x133a3e6c7c70c29)) (q (w 0x87e10f87cf86fe 0xbea314c62b0c51 0x7340f147d18746 0x1f56294862c8fa7) (w 0x140a3ebc16d03c1 0x8943e747d98506 0x131c29886208fb7 0x4fc03c47dd8b26)))) (q (q (q (w 0x1f860b981e08fbf 0x5940f047e384a2 0x100c24f82048fcb 0x29c0fa47e7897e) (w 0x1fae07582388fd3 0x11fc0ce815907ed 0x183425047ed8902 0x89c26647ef8a66)) (q (w 0x162c31585508fe3 0x162e1b587508aa3 0x422c9c5310b25 0x100a3f9c17702f2) (w 0x113427547f5831a 0x124c24787f48fef 0x1fee23482fa8ff3 0x176631b861b0bb1))) (q (q (w 0x18523fdc4610ff5 0x118417d47fd8bee 0x186630d86188fff 0x1672319c6350c65) (w 0x98c0f8459d8a62 0x17a42f348018146 0x200e21684cc8bcf 0x132a402c3b309d9)) (q (w 0xd041fc4807886e 0x14e431285c48683 0x153a404c07305e6 0x3b2405c5950c6a) (w 0x1f1c2b8480d8242 0x132a408c205101f 0x8642674813885a 0x1534303856e902b))))) (q (q (q (q (w 0xc00080b90322 0x110c1794191800a 0x4040e08307071a 0x1634295855f0b02) (w 0xbca2b7c24f03be 0x1c00180e9035a 0x17142ac806d00d2 0xbc407281b08ab3)) (q (w 0x28c1be80d8902f 0x206611086c901b3 0x1b0240dc1470da1 0x36240cc6811032) (w 0x28c1a940d98442 0x207e13184ec903b 0x160408083070381 0x77c2c6852b0abe))) (q (q (w 0x181c2be48219032 0x92407481b10aba 0xc17382e91042 0x5c00a8045000a) (w 0x11c03580690032 0x6c603d80490096 0x1b4440d838301b5 0xba632b801085cf)) (q (w 0x20622bec61b0bdd 0x11c024804b008a 0xcec1ee45ef8156 0x116a410c37d1033) (w 0xacc1fa44e589ca 0x12b41ef84a09047 0x110c074822f09ca 0x4040e08193102e)))) (q (q (q (w 0x18042b6855d0afe 0x1494306855f0b02 0x14ac28a85190a42 0x17142e485cb0a66) (w 0x15bc2c4858d0b86 0x1c00285ef03be 0x1b400c8017002a 0xc0d881fd00f6)) (q (w 0x1240c881fb0002 0x2ac034806b008e 0x6c611e86c48327 0x142bd88170ab1) (w 0x9240d841fd80d6 0x12406f81930482 0xacc1fc4193834e 0x8be32680108363))) (q (q (w 0x64e0c980490d7d 0x36a272c6510021 0x186c2c0455986fa 0x15ee33a80108adb) (w 0x77c0dd856d0b19 0x364360456d849e 0x51c06a45ef8ada 0x1142f786be8c1b)) (q (w 0x2ac00c8017002a 0x1a4035819103f6 0x11c340804b0d92 0x10e40d841918092) (w 0x6460c981908bdf 0x64e0e9822d0401 0x3a230dc27f0471 0x2e440b8201045a)))))) (q (q (q (q (q (w 0x16542a5855d0afe 0x14cc28c85210a4a 0x16242e285c90b96 0x12542b681df0ade) (w 0x140018001091e 0x6400b8015000e 0x11c036806b00d2 0x16127819100f6)) (q (w 0x2ec07484c10325 0x14842a5855d0172 0xbcc0fe85c90a32 0x6ec1c683070886) (w 0x157c2c081010382 0x1634299852b0b2a 0x93c00281e90b12 0x5400380030002))) (q (q (w 0x1b40348019002e 0x60c8807b008e 0x17b2001c62b0bd9 0x182c2c140058f5a) (w 0x1a62988562800f 0x1ae191832505c1 0x1e205cc52d0b1d 0x9f403c40e98232)) (q (w 0x64e14185008323 0x6ee0a3838501b5 0x7f61ef841707e1 0x131a116c1cb03c9) (w 0xdec268430786be 0x110e305862e871b 0x1872268c2830419 0x11ec28045198a5a)))) (q (q (q (w 0x14ce1bd84ca8a4b 0xc3e188830f09d1 0xbea188c46307ed 0x435f455d88be) (w 0x11406c80490d82 0x1a0402586c90156 0x133a000c049008e 0x15be1c38563844e)) (q (w 0x1e22c1c27b0419 0x119c2ae4595850a 0x172e13284ec8abb 0x18be34e85ed8766) (w 0x3523d6c43d0995 0x205e0a0837d013a 0x12c36480ab008a 0x11c34080010d42))) (q (q (w 0x14a42af40018092 0x209607e81df0abf 0xecc413c25f09d9 0x45407482389053) (w 0x156409e80789057 0x79c2af80fc8ab3 0x1cb207ec1cd048a 0xa2403c455f86c6)) (q (w 0x1c4412186de8513 0x14be2978560905b 0xbca2b0c44d09d1 0x15bc36b482f8b8a) (w 0x12c36480470d02 0x1b342ac48318092 0x205c35045598c92 0x69c2b686be902f))))) (q (q (q (q (w 0x96c36182370396 0x3f4362821b0322 0x205c25386490d9a 0x5c00a80450ab2) (w 0x4055807b0032 0x11c340804b0d92 0x3f641880490d82 0x1b0a173c50f05cd)) (q (w 0x94c412821b0396 0x3f436c82e7102e 0x5c00a80450d82 0x4055807b0032) (w 0x11c340804b0d92 0x362000c8310092 0x12c36480ab008a 0x402480470d02))) (q (q (w 0x561b186ce8003 0x11e25d826f0405 0x8c2024c7c103c1 0x1f416740d989ba) (w 0xf7c1f6407d85a6 0x12cc35840fd894a 0x14542e182f285cf 0x1abc32280788a2b)) (q (w 0x1ac41b186b3077e 0x51c1ed4559898e 0x19fc35685590676 0xd8c1b583670d66) (w 0x1566263835f0d62 0xf722b6c3670d61 0xcec1af8147074a 0x1ac22b6c56d0d5a)))) (q (q (q (w 0x1aec2b6867f06d6 0x1af428685090d66 0xb9e17384c70ab2 0x16522acc2830a49) (w 0x15b628086af0c8a 0x105c35a84630f75 0x15b423d84790d6e 0x143435e456d8d5e)) (q (w 0x1aea2b6c2e70ada 0xb7a2b6c56d0a1e 0xfd202cc059056a 0x11dc20645c388ba) (w 0x1f0605e80788f77 0x123240bc4770815 0x1aec3da845f08ee 0x1adc1df86bd0a12))) (q (q (w 0x4fc20f83db07ba 0x1abc32280790d42 0x15b4359833b082a 0x15b4359837505ce) (w 0x1ed623184e88adb 0x1a82412c5090d75 0xb9c2b686ad0852 0x11ec162840a85cf)) (q (w 0x20c621781b08adb 0x128c35d86af0ff5 0xfec17384a50d6a 0x20ce17384a50d6a) (w 0xb9c25184e90d75 0xd4413181f4906b 0x129c35284a30d76 0x20d241bc2e71066))))))) (q (q (q (q (q (q (w 0x20cc15b88370ffe 0x1ad425186bb0d5e 0x1ad43f982e7094a 0xb9c25384a50d4a) (w 0x188c2a442e78c8a 0x26600480990a26 0x152629e86070b51 0x7822d4c25703dd)) (q (w 0x6023ffc4ab04a2 0x8e20bec17d001a 0x18d42ea418184f6 0xe941bb83528bab) (w 0x20d63d581e09067 0x68241bc4370999 0x67241cc18d0842 0x131a41dc41b031a))) (q (q (w 0x1e1241ec4b506da 0x634100483f816a 0x7343f24841897e 0x126c1f648438486) (w 0x18b42f8884589ce 0x16342c7852b0a5a 0x15562f485548a57 0x16360c4826b0401)) (q (w 0x178c17985210b91 0x59e0b381a48a43 0x1e722e4c41d098d 0x15406745e38962) (w 0x15ca424c133108f 0x171c179484b8006 0x213625a87268b8f 0x1332427c42b07ed)))) (q (q (q (w 0x1f3426348518446 0x14b6296857490a7 0x132a28cc5190ae9 0x4840774855886a) (w 0x129c41a84c690af 0x216605181f0906b 0x33a42dc2270f9d 0x14e4039485d8aa2)) (q (w 0x14c629885568a73 0x17c22abc36f1091 0xafc20244438886 0x2d426082028be3) (w 0x2e605c85749093 0x1f4a2bac183041d 0x5b411647d3848e 0x2c405687c2845b))) (q (q (w 0x21860e587fe90bf 0x218e21e838109a5 0x127c273844307d9 0xb52432c4a9093a) (w 0x12cc3c24867865e 0x20fe41f80cc90d3 0x1e12435c4631045 0xdac3c2486d86c6)) (q (w 0x21c60e5820490df 0x21ce067855103c5 0x106c41d884b07d9 0x864106487587be) (w 0x17362e682f290ef 0xd4a439c09310e5 0x17dc2b843898712 0x1c9c260878490f3))))) (q (q (q (q (w 0x21f623384e890f7 0x102a43fc5d50b75 0x2ac1ad488188f6 0x221605a80ca9107) (w 0x222d8c6130b61 0xd5a289c6230a26 0x195c03c48878772 0x222e21c83f49113)) (q (w 0x1852446c0450341 0xa2c03c488f8baa 0x1b2420f87568517 0x10a420e86d49123) (w 0x72c3f248919122 0x22561df80789127 0x220402083250ad9 0x15b623d842b081a))) (q (q (w 0x225e0b981650da5 0x2266432852b03c1 0x141444dc2691081 0xc9c38c86cd0eda) (w 0x964353489d8652 0x22861408078913f 0x1e22f1c4af0bc5 0x2e40ce48a38246)) (q (w 0x10940b68834914b 0x1cb2453c1cb096a 0x22a639787390776 0x22ae25984b50e35) (w 0x1bba456c1cb1081 0x12bc42648af82da 0x14f6303853c909b 0x9e613c854900e5)))) (q (q (q (w 0x1526193832307b5 0x1592458c47d0a01 0x159603985370c46 0x9643f5c7eb00f1) (w 0x9fc28248b384fe 0x22de21184c6916b 0x140245cc4450a01 0x1cac44448bb88f2)) (q (w 0xfc02082089113 0xfc0208212917b 0x17143128602917f 0x156a179c2f308e6) (w 0x39e07380090a36 0x1412239c1830409 0xefc1ec851b8906 0x171621484c68ab7))) (q (q (w 0x167a301c49f07d9 0x16ac2d3459f8c6a 0x23060c681a08b4f 0x1cb228bc5170011) (w 0x2d410248c3816a 0x14f629e8072918b 0x231e399841d0e51 0xf02464c3df0805)) (q (w 0xc9c1e143c1864e 0x65e02081968787 0x3020ccc0410331 0xfc05f40c1807e) (w 0xcf6191833c817f 0x17202dc03d00b5 0xdc05d405d807a 0xcce18d83328177)))))) (q (q (q (q (q (w 0xb0a160c03b0581 0xd402b42c38076 0x15e14e82aa806b 0xcc2155c29d0559) (w 0xc8423a42ad8636 0x7f625281fc8663 0x11a0ddc2270375 0x105c07e404783a6)) (q (w 0x1661be805881fb 0x208223ac4ab0fa5 0x12a43f147d3828e 0x20f6253883c8fc7) (w 0x20aa3e5c41b0f95 0x12a4295407780ee 0xbce19082f28a57 0x2252415c03710bd))) (q (q (w 0x9243e2485f864e 0x147e28f80088f8b 0x1ca004c5230011 0x14dc03945238a76) (w 0x1ce29f80728a6f 0x21a040c5410101 0x1514043453b8a86 0x21e2a380868a7f)) (q (w 0x53a2a0c569029d 0x15ac0a745438ace 0x7262c381c8829f 0x12821c9c5e10725) (w 0x183c25045458c22 0x150e31a85428943 0xe4a0e4c6350391 0x182c2df43938c6a)))) (q (q (q (w 0x159e30585fa8a8f 0x17022a0c60b0a81 0x17a42ee45698bd2 0x2062f480808ad7) (w 0x168229fc5e90a7d 0x18ac29d45878c56 0x16162d585848a77 0x21a2bcc5ab0af1)) (q (w 0x16ac0a740878b56 0x14de3118536829f 0x145a2d0c6250b5d 0x189441745178c4a) (w 0x16be30985b68b57 0x2228fc6070a3d 0x179403940098bca 0xb0614f82c080e7))) (q (q (w 0xb02161c29f0585 0xc7416142c1863a 0xb1e19282c68587 0xb22162c3250589) (w 0x198417d42c9864a 0x16fe32d80108b6f 0x422e0c6490021 0x19b400845dd8cfa)) (q (w 0x179632280108bc3 0x422f4c6710021 0x195400845fb8cca 0x182e32080108c0f) (w 0x42307c6790021 0x1d403b46118cd2 0x184e0e5820080ef 0x1ad2311c1cb0405))))) (q (q (q (q (w 0x34a312c6a102da 0x74428e462b8182 0xa1c11f4635839e 0xdc41b6868c8c8b) (w 0x1a541b987528cc3 0xdcc34946618cc2 0x162c346482f86ce 0xdcc3ae458b905e)) (q (w 0xdcc343482f8d3e 0x1ea42cb48958e2a 0x72c31181e31197 0x1dec1b58694919b) (w 0xdc430548cf8f4a 0xdac2fd48d18c22 0xdb43b248d38c16 0x109436848d58e9e))) (q (q (w 0x88c0f848d78f0e 0x12ec10048d984c6 0x23760b481a491b7 0x206030832f0101) (w 0x682197c4310995 0xd6a46fc18502b6 0x20aa470c59b0ad6 0x6a43e148e3830a)) (q (w 0x238e0c488e291cb 0x203e420880f0339 0x6ba473c4310999 0x1ef2004c0090afe) (w 0x1840e041af8dd2 0x23a623687ca8aff 0x150a475c04d0341 0x20aa476c1ab07ce)))) (q (q (q (w 0x23be06780c900a2 0x106c478c3df0809 0xb0a479c4bf031a 0xd5a2d7c5230b5e) (w 0xa8c1f845d98bb2 0x23de2ea854e91eb 0x1c6417d48f986b2 0x83c09180be91f7)) (q (w 0x23fe0c188fd8416 0x240604480ab0195 0x5640c181f3041e 0xfb2481c1a50346) (w 0x1c0417d490582d2 0x15e42988902920f 0xfc400185bc9207 0x106c1f645bd85a6))) (q (q (w 0x159c2c7490987be 0x22be0b288ae9217 0x1332486c52d0349 0x244636f890f843a) (w 0x244e0c180ab0425 0xfd248ac4b90f01 0x222a48bc2b1085e 0x1b3417d42b18562)) (q (w 0x4e62b281389233 0x6822b2c21503e1 0x640d1491b80aa 0x8540f74019833a) (w 0x57e0af83ec923b 0x247e13b82750a71 0x1bba490c4630d69 0xcec1ec492388c6)))))))) (q (q (q (q (q (q (q (w 0x249e2318706924b 0xf623dec7690f79 0x118c3de49298672 0x24ae3ba82fa8f7b) (w 0x24b610a82830415 0x68a497c26d0405 0x80a0a6c1a5029a 0x1e2101c20111c6)) (q (w 0x1340b3455b8ab6 0x854450829a82cf 0x24ce2ea835a9263 0x8ba0afc3e302bd) (w 0x14841d0493582ee 0x112622485068743 0x4be09780b10199 0x10cc290c1950819))) (q (q (w 0x171c1f1851c926f 0x24ee23c84fe9273 0x2c60e980b1125d 0xfaa2c6c1d30b19) (w 0x7140ce492f87c2 0x24f61f08904838b 0x24fe136826b0a45 0x81249ac1791269)) (q (w 0x115448248e191c2 0x10840c681a29283 0x14b441c494380aa 0x25163f281650b1e) (w 0x21fe1ab887f05a9 0x251e2cd856b06b1 0x252605a836b040e 0x7560ea81d70a2d)))) (q (q (q (w 0x252e05980af0f85 0x24f20abc1b302ad 0x1f0410641b388a2 0x78a3e0c21b1142) (w 0x24f60498245094e 0x25360268091019d 0x253e1d1833907b9 0xb724a8c223099d)) (q (w 0x87426749538546 0x10c421e82c692ab 0x16d416042c78996 0x153405d42c18a2e) (w 0x814100851f0226 0x153623184ea8a3f 0x128c39b85b584c6 0x129c37d84a50e62))) (q (q (w 0x5e40bb82e892af 0x256e1d287b492b3 0x255c39a822303e5 0xafc470495992b2) (w 0x238624a848f031a 0x23823fdc72b0ff5 0x216c3888689016a 0x1cb41b084cf043a)) (q (w 0x1b1439484e9067e 0xfd4216843b0e66 0x1cd4419872f0ff6 0x1bec255873712ae) (w 0xd14274483392b2 0x1bec25587370ff6 0x1cda419c83312b2 0x255c39a84a911b2))))) (q (q (q (q (w 0x20cc39884ad0df6 0x23862b585fc9067 0x1eda4acc1330191 0xd0c41947b78e56) (w 0xdec39443438996 0xd6447b80c892bb 0x1bec0bb831091ef 0x129425387370e62)) (q (w 0xc461a187350946 0xd0e395855d09d5 0x1cc425686fb04c6 0x133a4afc311086e) (w 0x10dc398496186ee 0xc444af87370952 0xd243fd83fa8623 0x5dc25187371066))) (q (q (w 0x129439884a70df6 0xba2188c3110e6a 0xd2618888330152 0xba415c802f07f9) (w 0x1cdc398843708c6 0xd2437d84ab095a 0x255c39a83111066 0xd263f785888623)) (q (w 0x24ca1fec48507b9 0xddc2654485857e 0x13b414b83fc8ff7 0x132c1d2896109d2) (w 0x15ac2c8429786ee 0x1b14213895c87fb 0x59437048338996 0x2576132854c92af)))) (q (q (q (w 0x1ca42ab895f8d52 0x7942c8855506f6 0x204c14b872f0622 0x1c440e582270d12) (w 0x88c37d8957121e 0x20cc39888030d8a 0x794049895e83cb 0x89c11186890df6)) (q (w 0x79641987311006 0x1ccc39484210d89 0x1aa20f2c53303ca 0xdfc1d986890126) (w 0x3341e4835c9067 0x151c2aa856b05aa 0x2d410285990b36 0xf261b784bf057e))) (q (q (w 0x255e102880b0195 0x63402a83c90e59 0x133411386890d8a 0x79414b872f0e52) (w 0x1c4442886fb0396 0x10420f2c533121e 0x72c4ab83c98306 0x24c2e586a892af)) (q (w 0xb1402a89571066 0x130405a837b0e52 0x1bec48787110cae 0x1a24265835f10a2) (w 0x1ccc26686c5044e 0x155a0f2c72d03ca 0x225c39481e90aa2 0x24c21b843d0d8a)))))) (q (q (q (q (q (w 0x99437d86a90dc2 0x1cbc188824104c6 0x216c34481e5052e 0xdec42a41e58686) (w 0x172e0e587d6852f 0x13fa3ebc5270b65 0x49c1e04833876e 0x100242ac4ff0a02)) (q (w 0x17541ab4957857e 0x258e3e7868892bf 0x1134484c16d1211 0xc443da84e90e62) (w 0x259e049855692cb 0x14ca4b4c5f70801 0x1144a9496b887a 0x5940d2495387e2))) (q (q (w 0x2386470835c92db 0x8324b7c47b0825 0x142c39b4971822e 0x25541bb872f03ca) (w 0x25ce240819283cb 0x79648781e50e72 0xcc2301c60303c1 0xee44044975838a)) (q (w 0x4940604977877a 0x20e416684048183 0x1a224bcc4bf031a 0x14724b1c963044e) (w 0x9c02d497b8116 0xcec4bec2db05c2 0x22024c0c38112ff 0x127c20249838862)))) (q (q (q (w 0x176c2ce8567040a 0xafc1ad84bf0bbe 0x261625f80b506d2 0x258c39484210e5a) (w 0x25ac0f28711031a 0x261c4738732930f 0x1c440e586fb0446 0xb141e4498983ca)) (q (w 0x261c39982970cae 0x262c4a382049317 0x1fec39783651312 0x1c4439684c1016a) (w 0x1f0a0f2c96303ca 0x22a24a3c189030a 0xa5c16281e51102 0x261c39986570ff6))) (q (q (w 0x1b144c387330862 0x1fee3fe840683cb 0x1ce43ef885f07b5 0xdd432b872b0a12) (w 0x1cd4287872f0676 0x1426348a983ca 0x5a44c3c0fd12c7 0x1ce42ca85009313)) (q (w 0x1cac0f287350a12 0xa0c109498b8cae 0x6341ad87110156 0x262c23684070306) (w 0xafc1b388c70962 0x1ce41ff872d0e52 0x17540f287350a12 0x22a436286150bee))))) (q (q (q (q (w 0x231c2588311098e 0x1cb4454872906ce 0x22a60f2873507fe 0x1ccc463c5950a49) (w 0x1ce439586571152 0x22a60f287350a12 0x21040c6849f0805 0x263615f83569317)) (q (w 0x22024c7c4b30e59 0x117c27549918856 0x265609d80789327 0x265e1da846709e1) (w 0xfd24ccc16d07e5 0x5cc41a499b8856 0x78424f83f0933b 0x268604781e2933f))) (q (q (w 0x157e0f2855f0e69 0x263e0f2898f0e69 0x141a4d1c8a90e6d 0x11ec206450788f6) (w 0x51c1d28820934b 0x1b82410c8a90e6e 0x141f648a9849e 0x144c2d68056934f)) (q (w 0x16b623c81928a27 0x259445387b70e22 0x131c30b80031152 0x231c39984b10abe) (w 0x143428787390e6e 0x1cac32b88210e5e 0x79439a84250622 0x229c3e087108abf)))) (q (q (q (w 0x195c454872d06ce 0x157e2af87290e56 0x14660ce8519098d 0x79439a855f0d89) (w 0x164c45481e88abf 0xdac39646578c42 0x79439a855f0d12 0x1edc32b84c68f6f)) (q (w 0x157c3448093131e 0xc44362842502da 0x842188c1e50e6a 0xf8449c4211817a) (w 0x195e16288808abf 0x12d40e5824f1339 0x127c4d384c68f6f 0xdd440c48218932))) (q (q (w 0x72c25a88349033 0x24e60b286c29153 0x92411949658dbe 0x26760bb81ee931f) (w 0x269e39c824d0d79 0x26a602a836f019d 0x1e22aec7710ab9 0xc40084115822a)) (q (w 0x1abe35782fa9357 0x8e06b802301b5 0x104a4d6c05d01b5 0x47405f49af88ee) (w 0xca419384fe823b 0x26ce13085649363 0x26d6123824b0db9 0x1c344dbc2430de9))))))) (q (q (q (q (q (q (w 0x47410649b5936a 0x7cc1a783f89373 0xfc020820e869f 0x26f615f86929377) (w 0x26fe128817303cd 0xafc05a88e10801 0x11b441949c1897e 0x1512419c40106ba)) (q (w 0x270e1ad85458ad6 0x1eca4e2c7c90801 0x17c24e3c2a5054e 0x23c22f8c41907be) (w 0xed427748f18832 0x26e40c049c984ca 0x97c27849b984b6 0x273613d820a9397))) (q (q (w 0x26e2162c0430589 0x118427549b984f6 0x77c24a81e8939f 0x7a61b0878083bf) (w 0x33400f80830a4d 0x26a602a836f1352 0x27461ef841907d9 0x26124e9c77905f5)) (q (w 0x13c3e149858842 0x6344c247c380a6 0x275622184e6930b 0x275e05a836512b1) (w 0x7824ecc5790339 0x5540cc49db8172 0x1cd60f2873493bb 0xbea164c0430591)))) (q (q (q (w 0x1ba417d49df8ee2 0x266e231899a93c3 0x23b2158c4650561 0x73449e48ed83b2) (w 0x25062548940927b 0x2602163c043058d 0x12b42e54981887a 0x26fe25589be8b97)) (q (w 0x144a040c1350101 0x12544104135853a 0x208625e89328a27 0x25224a5c0371295) (w 0x12fc4c549498982 0xe601c89469317 0x25da4a3c4c106b1 0xda44e04977863e))) (q (q (w 0x271e14e89c69383 0x25e24a2c1cb1289 0x10c20749798842 0x12b411649e38082) (w 0x24262568908845b 0x10124f2c447047d 0x12fc0c6822d1216 0xfc24f3c41b07be)) (q (w 0xc296856712f2 0x63410285970b32 0x12b41ef81cb097e 0x109c46e497982da) (w 0x27a610d820c91bb 0x24aa4c4c4a51311 0x14724f5c46508ba 0x25524f6c16b02ba))))) (q (q (q (q (w 0x10f41c649ef86ee 0x27c602a80cc871b 0x228e01e88a30535 0x265c4f9c45f11f5) (w 0x119c4f9499789d6 0x265a4fac4eb13e7 0x92c36f49978482 0x265e4cb87250e22)) (q (w 0x8a24fbc447046d 0xec447d49f9813a 0x27f61d9872493f7 0xfea4ffc45d07ed) (w 0x165445d4a0188ba 0x142c32a87190e4e 0x27f41d389fb0e3a 0x218c113898093f7))) (q (q (w 0x27f6285872690c7 0x1c52501c5950535 0x1cc3044a0580aa 0x182602880cc80e7) (w 0x26545014137826e 0x282623c8504940f 0x1c9a505c45f09dd 0xfec38f4a0d8a12)) (q (w 0x1c0e0844d08aa 0x73425587e50b1e 0x1c8c11186f912ca 0x1b0c5058725141a) (w 0x282438886df0536 0x3ac08f899711f6 0xac084805f0242 0x265e4fd810d005a)))) (q (q (q (w 0x283638c865500f1 0x27ec0868067132e 0x283e21b83f4932f 0x1c0e084550e3e) (w 0x12ac42189650b1e 0x143c39182230df2 0x4841ec871d0d86 0x17c08486df01de)) (q (w 0x265c18683170626 0x92c38889fb021a 0x272439286df0e22 0x265c4fd810d062e) (w 0x265c0758078932f 0x27ec08486550e32 0x283408f829a932f 0x265e4fd8109132e))) (q (q (w 0xf64392850b0e39 0x19c18b830d1392 0x47c093810b0052 0x265c4fd80790536) (w 0x1c6432a8a070e4e 0xc360e689be8053 0x13ba4dfc0a70df1 0x6443f54a0793e6)) (q (w 0x181a3f5c6550e32 0x26fa052c997014a 0x7042c0852908ea 0x1b0c0b4824b0112) (w 0x15446e460788aa 0x34438a8687137f 0x1c9a492c3d7124a 0x249438e850b0a0e)))))) (q (q (q (q (q (w 0x14b43df89090e42 0x42c090830d0b1e 0x27ec22a860700be 0x1c6432a80790112) (w 0xadc18c405f8d86 0x282423f848311f6 0x40c09089fd0a0a 0x1c7438c865500f2)) (q (w 0x27450782288207 0x42c0338313062e 0x1be402f871f0206 0x345038725014e) (w 0x1fac38880a513f6 0x29636f89970052 0x204c0d284210e41 0x8a438a837700aa))) (q (q (w 0x29404e88190d0e 0x77c38f858f0a5a 0x29c37c805f12ca 0x1b0c50387250496) (w 0x1fac388808913f6 0x17e36f89970052 0xa602f82910051 0x42202fc7bf01f9)) (q (w 0x19544ca40a5814e 0x1c92014c0290e32 0x9fc11b41038a16 0x35602e80d4861b) (w 0x236a18cc0970c69 0x14c433450784de 0x13ac18a84ec8c0f 0x219e28586d88fd7)))) (q (q (q (w 0x212246dc0b513e1 0x125c10049258396 0x8744e64965893e 0x273625c8702932f) (w 0x7fe103849903fd 0x81e3c8816d0e11 0xca419384ff0ef1 0x5b4024890893e3)) (q (w 0x27f62c3859693f7 0x14244f84a078462 0xca4192840a941b 0x28462848770941f) (w 0x2b60eb80ad0409 0x22d619383291169 0x1d82509c22303dd 0x14343b24a15930a))) (q (q (w 0x286602483ec942f 0x1dd202fc05f0b1d 0xbe425184a50f7a 0x1de44c8876c9437) (w 0x287619284af0962 0x1412041c0830409 0x14243bc8a1f8506 0x24f2510c3270652)) (q (w 0x27bc38c47dd8fba 0x28960b681a09447 0x88c43a84ad0e01 0x1c64507876d099a) (w 0x1ba40b4844d121e 0x13740e687ee944f 0x1b342438a269453 0x28ae21b890e944f))))) (q (q (q (q (w 0x1332516c43710a1 0xc9c19485050522 0x1d3c4318764945f 0x14b40ce84210a16) (w 0x9440e581e10b1e 0x28b438084ab02ca 0x1c640c68a2f0ef2 0x283c374876d1456)) (q (w 0x1da43de89eb086e 0x1b3419282f9144e 0x28b60a38548944f 0x1d9430a83070a91) (w 0x74c44e850f0f8e 0x107c14982830e32 0x22d43b685050e56 0xca428487791322))) (q (q (w 0x1dd450e8325064e 0x1dc450d86cd08c6 0xe941ea4293944e 0xc8c193835f060f) (w 0x11403588d48a93 0x131c0d2835f0a92 0x17d400185790c2e 0x283c3b684b101fa)) (q (w 0xbd4374846b02d2 0x1da4212844d05f2 0x1dc450d86cd0526 0xca450f406b944e) (w 0x74c3954293864e 0x11ae38c88b5113a 0x4ac3b088db0d21 0xf541ec837906be)))) (q (q (q (w 0x28422a4c323064e 0x22763ba89f1144e 0x131a2a4c3a50a91 0x1d842aa83670c3e) (w 0x1a422a4c4b50a92 0x28b40ff81a1018a 0x13dc1af87c70af2 0x1f2c4c485eb0bea)) (q (w 0x10cc3b6818d01fa 0x1de450b85490e9e 0x1dc438c84b51362 0x15263b48169082a) (w 0x14341af83070ec9 0x12bc19183271312 0x672183c2930ef2 0x15e420988db8306))) (q (q (w 0xca446a84c70c42 0xc960b484af064a 0x15446ac57911b9 0xde426386910c42) (w 0xe943b083d506ce 0x1db4219874f064a 0xa4c3bc84af060e 0xc9c44e81af0a92)) (q (w 0x1b3422682f90646 0x105451387711436 0x27c2183c76900d6 0xd7c1ea4325895e) (w 0x185427384c7072a 0x1f1c26d824b0c52 0x22d4235872b0b2e 0x143c51087790eca))))))))) (q (q (q (q (q (q (q (q (w 0xc9419183270a12 0x118c21586e90eea 0x286c0358415060e 0x1ae2268a270ee2) (w 0xc9c277829907b1 0xc1e3ba83a50646 0x13aa192c0a71365 0x74c283432784b6)) (q (w 0x26c4286877888d7 0x283418345078ee2 0x1dc403585070eca 0x7fe0c681fe860f) (w 0x272a283c09303bd 0x5940ef43ad875a 0xca421b848c8a93 0x1ba6183806b0646))) (q (q (w 0x1dc61838431141d 0x21ca44ec7cf060d 0x1abc25681cd0266 0x90413182650e02) (w 0x1cac27582f905ea 0xdbc37487691372 0x1a444c2871900aa 0x1b343a784310eda)) (q (w 0xc8c035848d087a 0x1dd444e83070652 0x1c6414987790a16 0x10c43b686cd130a) (w 0xc1c246843d0e9e 0x1a44191806b0652 0x288a149c761113a 0x1d943b086cd130a)))) (q (q (q (w 0x1d3c218876d0526 0xc8c035848d087a 0x28b217ac3070652 0x1d9417a8691070a) (w 0x1d3a149c3070526 0x1a4421e876d142a 0x123438c87710d9a 0xc8c194821d044e)) (q (w 0x1ae149830700d6 0x8b2149c155032d 0x23f217ac0cb0aa2 0x89426742f982a2) (w 0xc1e18c81de844b 0x207a18cc22110b1 0xe41024323874a 0x23404a85268653))) (q (q (w 0x16e629385b88aa3 0x2082348c24f0f71 0x1b3615f8369016a 0x1ba61d983af0d5d) (w 0x1ba435d83b11255 0x1ba649186f48763 0x126424789db0349 0x1c6c218890e8e03)) (q (w 0x1cae21e84d28e33 0x1dfa3a7c24109d9 0x12e425d84b70e32 0x1d8615a82da8e33) (w 0x12e425787190f01 0x1d961d789de8e33 0x1cd2013c0270575 0x1ac17d4769848a))))) (q (q (q (q (w 0x1dc638c887a8edb 0x9fc03588b905f5 0x87427587eb0ee2 0x130437542fb8482) (w 0x1cd441682430eeb 0xbee261821d05f6 0x1de639284c10f05 0x412416c21d0ee1)) (q (w 0x9443d1410581de 0x1dd436f48598dee 0xbec10e877904a2 0x1e6035807885f7) (w 0x1f7a0c8c06b0321 0x1ac459477580d6 0x165603585948ef3 0xa2a144c06b0511))) (q (q (w 0x1ac074428b80d6 0x1f7e03588a081d3 0x156a439c06b1261 0x1ac3e0455b80d6) (w 0x21ee03588c68f83 0x45244ec06b1329 0x1ac3e8411580d6 0x22860358a028fa3)) (q (w 0xcba035c06b1145 0xadc3b648a386ee 0x1c5426087509167 0x225c45786be916b) (w 0x1e6c25e8782918f 0x24c625e871a9247 0x1bc24cac3af0ed9 0xfd24d8c6eb097a)))) (q (q (q (w 0x13043bf49b38696 0x12fc49849cb8e42 0x276e25e877a9263 0x12f436749f18f12) (w 0x106c3ab4a038daa 0x106436a4a0d884e 0x1df2506ca0d0d92 0x1dfa507c71f0982)) (q (w 0x1d42508c75706d2 0x1ada50ac757097a 0x22d250bc6b1097a 0x130436148b5843a) (w 0x1c7250dc6cf043a 0x8745074a1d843a 0x24c649889ca941f 0x287e19789cb843a))) (q (q (w 0x15b64e5837b0ad9 0x163c29683c90341 0x5b4247849903c2 0x1542b68a0f084e) (w 0x22d450d82fb105a 0x272c264837b058a 0x5440cb42fb943e 0x82c20485008793)) (q (w 0x123e17d88e68813 0x13ac0d7c45f035d 0x123c4b089f08adb 0x1da64dc8768905b) (w 0xa6c281813b0781 0x26e4498413b84fe 0x201450b82450e6a 0x90417d84c30186)))))) (q (q (q (q (q (w 0x4ec50b48b5891e 0x248c12382530e6a 0x1c6445a88590482 0x123c1e282fb0986) (w 0x22d61bd8a148277 0x15438081651361 0x4ec45a84cd082a 0x280c24782fb099e)) (q (w 0x4ee17d882d091e 0x1c6409d88690f41 0x119c19b848c85f7 0x1e6425e8780891f) (w 0x20b62ae87b08e03 0x1e0245ac19511f9 0x14943cc492386d2 0x13043918283097a))) (q (q (w 0x4ec38c87a10f02 0x12cc38c87848277 0x272e159899a8e33 0x64a4f8c0930d45) (w 0x11a42744a0388fa 0x15644554a0f875e 0x12cc258877f142b 0x1d5209dc2fb0276)) (q (w 0x3ba17dc429084a 0x285e086810704b2 0x286e39184c10f01 0xb3a50fc3af13a5) (w 0x12cc3bf42cf8606 0xfea181c7010962 0x91c396470188c2 0x21343d04a218f06)))) (q (q (q (w 0x178e2f187a09447 0x289e34f84b90d25 0x28b634f84b70d31 0x28be10f813b144d) (w 0x1e82518c4b90f05 0x24563b88a2f122a 0x28be34984bd0d31 0x372416c82d0f15)) (q (w 0x13043494a3386f2 0x1fac3b64a358d0e 0x28e62168410946f 0x28ee232845d13bd) (w 0x289a518ca310f45 0x1dc609d8771043e 0x289e3d184bb0e49 0x87414184090999))) (q (q (w 0x216c09d8771146a 0x4ee42d813b145e 0x245209ec13d00f1 0xc0c09d8a1b0ab2) (w 0x102638c813b8276 0x4ea1dac3b50ed9 0x1a72204c409142a 0x143c3c147198a1e)) (q (w 0xb4c03e80348ee3 0x130c2048302806b 0x2734387407d8276 0x5e42bd413b80fa) (w 0x9402e430382ee 0x34e08c80d300bb 0x102622f8467120d 0x1c32183c30703c1))))) (q (q (q (q (w 0xc742d749158a12 0xc1e4f683068b5f 0x8da4e6c1990425 0x1e24f6c21302aa) (w 0x117c3b64a15807a 0x27364f689cc9437 0x27b60bc81770c21 0x1c32517c4671435)) (q (w 0x1e5251ac4a3094e 0x4d251ec4a3094a 0x10e44114305860a 0xacc231888a947f) (w 0xacc21c82da9117 0xf7c20d89409483 0x2916445877c9487 0xc1e18381d11341))) (q (q (w 0x2686158845d0ed9 0x26844114a47947e 0x29264f687869343 0x17c41b082bf11c1) (w 0xafc1b0835691c3 0x127424d8a189497 0x1504250449d895a 0x15062a3861c8943)) (q (w 0x5cc0ef4a1985a6 0x293e22e89d2949b 0x19a179c18905e5 0x117c48c4a51862e) (w 0x29561e4841094a7 0x22443cc84210eb1 0xb0e2dc82c294af 0x17a2016c02d0575)))) (q (q (q (w 0x11aa15dc17702f2 0x63446445b9831a 0x13ac22f89069193 0x47e08f80ec94b3) (w 0x7742558a350f3d 0x297621d882294b7 0x47e11b811f0479 0xfca11ec4ad1331)) (q (w 0x22321f7c3ef0926 0xffc16443f382b2 0x266622f89d2911b 0x1fcc4184a5f88ce) (w 0x27c0bc81ec9063 0x70e0e1840294c3 0x298e02a84290349 0x29961ef841b1209))) (q (q (w 0x299e14f82a10801 0x29a620e84210dad 0x23c62fb857511e1 0x13a2535c55d09d5) (w 0x1540d143a98752 0x29be05a86ea94db 0x2602538c9850e05 0x286a163c381058e)) (q (w 0x29ce27589818fd6 0xafc2ea888311e1 0x244e48980cc91e3 0x78a04fc09f0c1d) (w 0x97436e4a7583a2 0xb6189802c84bb 0x1ba2189c46313d5 0x1f430946e987d2))))))) (q (q (q (q (q (q (w 0x188e03e86228c27 0x17c20f4c36d03d1 0xec2d745f1897a 0x16be21089788077) (w 0x20d2464c41b1191 0x1f4466483580fa 0x25e625e8484919b 0x34a4f5c4ad13f5)) (q (w 0x12f447040d38246 0xa86150855e8247 0x292a2afc41b1311 0xa744d448e1897a) (w 0x232625f88c89313 0x1a8a2afc4b10abd 0x22cc1fa425f84be 0xaee15d81f29353))) (q (q (w 0x27ee2e588cb1159 0xd4a3dec45f0f79 0xd5a525c2b90142 0xda43bd438b8716) (w 0x2d44994a7786de 0x10b452a834094f3 0x1c744c2878894ab 0x1d4253dc7530ef6)) (q (w 0x29dc3a98a7706ca 0x29f6054861094ef 0xcca53fc46507e9 0x173229bc5370b9e) (w 0x15ea2e7c45908a6 0x21740ef457b8152 0x201c19f87b490bb 0x1ec651787b09503)))) (q (q (q (w 0x217252cc7eb14b1 0x261435b4a838126 0x22ca542c6b10d4e 0x2a1e21b899b102e) (w 0x14ca544c95f0b11 0x23d416f443b8876 0x6c247ac0450006 0xacc16f805b004a)) (q (w 0x2a362ef83569517 0x1852547c0b50f01 0x2c305496992d2 0x18d40b087fe9523) (w 0x6ac06c46358a3a 0xa841f84a9383b2 0x1cfc3318808952b 0x1cfe42f85028cc7))) (q (q (w 0x290c0b489d90be9 0x1d7c33149d98836 0x191409083c08cc7 0x23b60c388ec8c8b) (w 0x11143b6415b82b6 0x2a5e28087eb09d6 0xfd254cc5131069 0x24a2187c30f08d2)) (q (w 0x10e424649298756 0xa1c1054a9b88ca 0x29e62608a78953b 0x1c420e4c1a90391) (w 0xea254fc1cb039a 0xa2c39f43a988ce 0x1cfe3fe84c68517 0x21223fec9850df9))))) (q (q (q (q (w 0x2702550c4c70f9a 0x271a551c3b708da 0x2742552c1ad0356 0x29e2553c45502e6) (w 0x13843744aa9857e 0x2aae0d784e88dd3 0x2a8e2808aa30a05 0x166c2b3856b1065)) (q (w 0x22cc53f48338b32 0x2ac1db835c94ff 0x2abe04987b8955b 0x1e52551c3df1545) (w 0xcc2558c4ab095a 0x17c2039c32100e6 0xd9c25884a50e7e 0x1cfe10a820a8663))) (q (q (w 0x12cc15f841d0809 0x2ad60a8820a9567 0xfba519c0a31465 0x105c2f044438886) (w 0x11941fd45e18bd2 0x4340158066956f 0x2ae61b988348057 0x109c4a04abb8846)) (q (w 0x2af61b384c69283 0x15fc3e281a90379 0x139c31880690b0a 0x924254845509b6) (w 0x1f16099839d00d3 0x77a55fc5791075 0xdcc45b4ac18f56 0x2b0e1b884c6916f)))) (q (q (q (w 0x2b1610c819911f9 0x26da563c05510b9 0xabc3b649b7848e 0x5cc12181e09593) (w 0x59441a4acb839a 0x1a0c34281cd159b 0x2b3e340824104c6 0x1ffa568c3bf1411)) (q (w 0x5940e5818d114a 0x1174232876c914b 0x2b561dd835c95a7 0x14da563c165158d) (w 0x2cc152807f038a 0x100406582d305aa 0x17dc2aa85690a5a 0x77c2c485910b1e))) (q (q (w 0x1f420c83df10ba 0xafc1b4805502da 0x20e416683f095af 0x5b425683df13ce) (w 0x163c3df852d084e 0x9bc46649e7845a 0x106c4e2890895b3 0x4e24e2c07d07be)) (q (w 0x48411c4adb80f6 0xa2614480790a06 0x9d405b83e70f85 0x814202883904ee) (w 0x1f1c2fb852d1082 0x1f40f085890b1e 0xafc210818d0396 0x9de2108a6c84eb)))))) (q (q (q (q (q (w 0xca60e980b10651 0xab62e882ad079d 0x1f821e7c425098d 0x21e40d045d1895a) (w 0x275a3e1c4210be2 0x232c02347e18126 0x220c10749d79596 0x29b62f686b49107)) (q (w 0x13b41d884450825 0x79256ec4e109d6 0x2b7412d86a313ae 0x12b42f686b1016a) (w 0x1c1a4ebc09314da 0x78256ec4a7094a 0x2d43be4adf953e 0x2b8e3e3820515c3))) (q (q (w 0x81410081130175 0x93c54481e68177 0x2742089c4ad02e6 0x23823e4c5f10f92) (w 0x27461dd859b0ad6 0x25044eac45513a9 0xafc03e81129513 0x8c4d64113839a)) (q (w 0x38407188e48047 0x239626e823301b2 0x290a2ecc5d909f5 0xfea4d6c4a913aa) (w 0xb5215cc2b902f2 0x14e41968517009e 0x28a2196c6071012 0x23453a49d580fa)))) (q (q (q (w 0x71c05b832c9453 0xf9c1f28965040a 0x221c20383bd093e 0x63415f88e11566) (w 0x2112196c4290966 0x2a0a1dec0030c52 0x2bc16148458266 0x1dfa161c35906ae)) (q (w 0xd8c3bf488786d6 0x29d644384c692cb 0x9443784ae5884a 0xe4a574c79b15cf) (w 0xfbc4e383b901ca 0x18b4034857d0116 0x139c1f183e10c4e 0x12a422a81691512))) (q (q (w 0x1d5c3c884150efe 0x19bc1c68837121e 0xe7426d876b0e8a 0x1a62034c2190266) (w 0x1adc37880690f9e 0x1b5412b82610e66 0x98c3cd82410432 0xe4e4b0878880d3)) (q (w 0x17a2034c21900d2 0x7c401780a305f2 0x864034896183de 0x2bae51784e880d3) (w 0x1f12576c7b10f11 0x1dd414d47c582d2 0x1e74145878895df 0x1e6433885090a1e))))) (q (q (q (q (w 0x98c4b0406980d2 0x1a603482150f36 0x1e6c3e28aef0f11 0x54c11b873314e6) (w 0x26740f787910de2 0x17a435b86990296 0x22405480a70146 0x1dac3a286710cde)) (q (w 0x6ac2a141ef8daa 0xe211bc3e3030a 0x7bc0f845438116 0x1e743ba88a083df) (w 0x143c3c486710a12 0x17a451b879a8bd3 0x17a43cd84eb08be 0x142c2ca879c8bd3))) (q (q (w 0x1e6a0f7c1ef0ce2 0xe4c0f7896194e6 0x150a0f7c5e90f32 0x2c43e28137129a) (w 0x1f1c11b8531040a 0x5a427386270c62 0x136c0e984a908aa 0x1e422a1c39d0266)) (q (w 0x2d41b28543106e 0x1d14337877f1262 0xe4c39086d50ed6 0x98435b824100d2) (w 0x1ccc131879b0de2 0xfaa1c9c1ef04ae 0x3d41508235154a 0x18a4273839f0736)))) (q (q (q (w 0x185430b859f0006 0x128c26d8423116e 0x3d6048808b08aa 0x25fa2a1c7751031) (w 0x18b430c84c7082a 0xdd42a1839509ce 0x19c433780f50eae 0x12d406181d30ed6)) (q (w 0x11541b582c90946 0xb8207ac4db0efe 0x32c2638045082a 0x18c431685310c32) (w 0xe5414c88188a87 0xdd419d854309ce 0x1b522a1c4a30482 0x188429880cb00aa))) (q (q (w 0x3d42a18757116e 0xb243bf80b506d6 0x136c13086b70482 0x1c8425a82570e66) (w 0xe4c3cc84a300d2 0x1bc4131879b08aa 0xa3c50440f583de 0x150e1d183d10eda)) (q (w 0xf622f4c6710b29 0x217c28287750906 0x150e33885430bd2 0x19c442f829907ad) (w 0xd4450087d08bd3 0x150c15d81eb0bd2 0x165428d42bb83de 0xaec3c8451b87b6)))))))) (q (q (q (q (q (q (q (w 0x1e7207ac78901ea 0x98c3cd80f50a12 0x143c1c9879903de 0x98c3cd83930f32) (w 0x143c3cd40f583de 0xe4e0f782630577 0x1a641c987cf0f31 0x216c3cc439381ea)) (q (w 0x142407a86990a87 0x7be0f782630f36 0x51c28dc85f0a35 0x3d434c83930f12) (w 0x7bc3ce83790ce2 0xe4c3c480f50d32 0x7be287879881eb 0x1e6411088870d31))) (q (q (w 0x18221c9c0f50446 0x2d43bf45e98262 0xcec1ba8a408c13 0x109444887910c33) (w 0x1f1c30a84c70f8b 0x128c25a86d51092 0x2b443b647d183a6 0x5142ad80790756)) (q (w 0xeae07a82910ce2 0x88c3cc87c50da9 0xd6a3e2c0f50592 0xeac35b403b8076) (w 0x1dfc05a86d50bd2 0x3d411086990726 0xca21d5c0690e42 0x32c09c808b0122)))) (q (q (q (w 0xeac01d8055019a 0x18843e385d50a62 0x9b43e284c70c2a 0x1d1433787d104d6) (w 0xf1425a86d50ed6 0xe4c11187990946 0x1a643bf80b50592 0x1a439080f50442)) (q (w 0x19c4144403b8f3a 0xec39982570f3a 0x3d411187990a12 0xec191879a8077) (w 0x12942128ac28077 0xa261318a7280d3 0xc8e186827f0891 0xec3c482890575))) (q (q (w 0xee07a82230f32 0x1e6a07ac4250da9 0x15454143939052 0x59437843ab86de) (w 0x4cc01d87090756 0x112621b87f10d32 0x1ccc3cd8463064d 0xec38481cd0a1e)) (q (w 0x1f463f286f08f8b 0x131c31085930f8a 0x1e6452b84a706da 0xec384807d0892) (w 0x1d5a224c6d50596 0x1e623e2c4490876 0x10e443587c50576 0xaee3c884490eae))))) (q (q (q (q (w 0x112628785ed0f35 0x1ada3e2c1cd0469 0x1b5240cc2bb0892 0x25743cd84ab0fa2) (w 0x10dc48787210396 0xe23e8c03b0e12 0x32c1028095011a 0x4bc0e5807d026e)) (q (w 0xdbc36a80550c12 0x1c243b587450eae 0x243c39086990076 0x1f1c2aa843b086e) (w 0x1e643e885890b22 0xaec35b87911032 0x7bc21b87f08c13 0x1e444ae879b0c12))) (q (q (w 0x1c220f7c2bb0d6e 0x1cca15dc03b15ce 0x257419386b7048a 0x1c2415d879b08c6) (w 0x7be3c881ef0076 0xaee0e681731575 0x144e21185131575 0x1826275824f035d)) (q (w 0xec38488290d6e 0x143c4b047d18482 0x1bc240cc96b0f32 0x1b540b683ab049e) (w 0x221e01d870903de 0xdb43cd87d11151 0x89c39087990a1e 0x1c2436a816d0436)))) (q (q (q (w 0x7bc50687570076 0x1a6409988868fa3 0x1e6a3e8c7570fa2 0x6f42268455064e) (w 0x1c84116858f000e 0x1a6410681a70126 0x45409e81170476 0x7bc36a816d0536)) (q (w 0x93c338807904fa 0x45601d87090de2 0x1adc08a88190fa1 0x6f64b58756822b) (w 0x8ee287896b0f31 0x9f6432852b0fc9 0x5b4256823b141a 0xe7401d87090daa))) (q (q (w 0x1a6211dc1ef08aa 0x8ec37847d190b6 0x454120825b0f36 0x142c1c941158d6e) (w 0x45433887790f3a 0x22740c8829a822b 0x262434c423b84b2 0xa941cb85cd10b6)) (q (w 0x8f40af84e70796 0x1d1433784550366 0xec38484ad0ed6 0x1bc40f786d5084e) (w 0x1efc2c8855509b6 0x784294862d0b1e 0x1ccc0e684ad048e 0x7bc36a816d022a)))))) (q (q (q (q (q (w 0x1e6c0de803b0e12 0x11243cc41bd8bda 0x259c3e841bd837a 0x12b40f085910aaa) (w 0x7340de86b7048a 0x1b540b681150e66 0x1e6401d870903de 0x1dfc3f087208727)) (q (w 0x10f42b7890f0d32 0x15543cc83930eae 0x91425681e10b22 0x1ccc0e681bd0d6e) (w 0x7bc36a816d022a 0x20d21c9c03b0e12 0x9141c9842512ca 0x1ccc0e681bd0d6e))) (q (q (w 0x7bc36a816d022a 0x78208ac03b0e12 0x13b20dec1cd048e 0x1ec16a41ef84b6) (w 0xe4e13f88b880f7 0xd621cbc11515d9 0x2d450881e107fa 0x1c8416b83b70396)) (q (w 0x5144f783dd07ae 0xe5c3cd84ab00fa 0xddc265877f06a6 0x1e2404986b7074e) (w 0xec3848089022a 0x201c10342d78d32 0x4543c4837705ae 0x284444242d78076)))) (q (q (q (w 0x1542c885550efe 0xb1c39087570f72 0x1a6408a878913de 0x1c241cb879b0956) (w 0x1c2457482d70076 0xb1e36a83970076 0x1bc435b81650a0d 0xec38485ed05af)) (q (w 0x1e241d2874f0d32 0x256c3c443cb822a 0x2b943c843fd822a 0xf2c3d4861707fa) (w 0x1e64253869900fa 0x1b5401d8709058e 0x1a6403e8a748797 0x1c241638799094e))) (q (q (w 0x8ec35b44498076 0x77c0de80930e66 0x109422486210b26 0x1a643388791040e) (w 0x1b541638799094e 0x1c241e58ae90f36 0x210c37842078076 0x129c338823b0e66)) (q (w 0xec38482c70f32 0x1b5434c82d70daa 0xec38483cb15d2 0x186216bc6210b26) (w 0xb5c22488910592 0xb1c3cc81150f12 0x19c42ad4207840e 0x2822164c1150f12))))) (q (q (q (q (w 0x19c41d1876d10be 0xb2216bc1150f12 0x1e2433882d70eea 0x81e1038291022a) (w 0x1e741e585090f35 0x81e1638799040e 0xb1e281880d0471 0x9f622a84ab04f9)) (q (w 0x1e72164c85b040d 0x51c33885090a36 0x81c08a878906f2 0xff43cd82c90f32) (w 0xe543e987568593 0x2184454852b06ce 0x1db423c81930e42 0x14243ce80f5129e))) (q (q (w 0x51c3cd8ae908aa 0xde401d870902e6 0xe5c10381150f12 0x150c164877f0f22) (w 0x1c2a01dc6f1040e 0x199207ac4ab146a 0x84a08ac7c71092 0x222401f804104f6)) (q (w 0x26ea103c65500ea 0x19f2109c655042a 0x82430882830a16 0x2c01f821d13de) (w 0x22fa104c041001e 0x19d428485dd0506 0x3c00586790412 0x117c2db42098caa)))) (q (q (q (w 0x8241d284e90752 0x234420f87dc8593 0x129c10d86491522 0x22f42f2803b00fa) (w 0xa0c2f685590ca2 0x184428685dd0426 0x1954007800b0592 0x83a103c209040e)) (q (w 0x19d4020803f043a 0x16da103c655040e 0x1544604209875e 0x51c1108a32841f) (w 0x3ee07d80cc8427 0x24c32083790c19 0xb26044803d007e 0xcc0648adb0195))) (q (q (w 0x96418640338cbe 0x19f4284867885af 0x19c18b82d7075a 0x6dc0058259021a) (w 0x107c45441b7801e 0xec32482d782ca 0xc3610380431322 0xc3433688a70c91)) (q (w 0x4241af82610ca2 0x1d419c80ef07ba 0x1774174824b040e 0x16dc007800b0a12) (w 0x412186c1b70c9a 0x19e413284ef14a2 0x6dc03a800b061a 0x2c0338a16820b))))))) (q (q (q (q (q (q (w 0x41608282f700ea 0xca0dbc145013a 0x1994469826b016a 0x6dc54880b1022a) (w 0x16242c887c70aaa 0x128c13086510f72 0xba40e982650cf2 0x81c25a800f0016)) (q (w 0x41404483c501e2 0xce12c8241028a 0x107c45280a70ca1 0x17744b7803b0c92) (w 0x104007800b0a12 0x51408282070086 0x20a433c41158c9a 0xcc4024115822a))) (q (q (w 0x3440538228836f 0x41426181f70536 0x5141ee82070066 0x294566865081a3) (w 0x13f424684150c92 0xf7418b835f01a2 0x3bc19c89290216 0xcc0a280750b6e)) (q (w 0xba4125820703a6 0x14242ee864d022a 0x6dc33c800f0016 0x42c17b8066814b) (w 0x2c08a80ef014a 0xce019814500ea 0xca052c45d0919 0x11ec4f14033874e)))) (q (q (q (w 0x17b433c40d18bc2 0x2c01986110a1e 0x25bc3384033801e 0x72c021804113d6) (w 0x17941278561040e 0x1934005800f0066 0x207c32887b50cda 0x109432441058c92)) (q (w 0xd9c3e9865a8217 0x3c005866511a6 0x19f428681158cd2 0x118c4d441b7820a) (w 0x131c20a810b0cda 0x1ee43d48617036e 0x1944164824f094e 0x1434334864d103e))) (q (q (w 0x81c25a81050cfa 0x2c00780330bca 0x2c20a80d0820b 0x82408240d1801e) (w 0xc9c0da844a820b 0x14342ee845f08f2 0x42e082800f0016 0x42e08583a50cd1)) (q (w 0x4140dbc45f09d1 0x5cc02f41058216 0x192202fc1cb0ba2 0x41433c84a314ca) (w 0x10c020896e8217 0x3c00585090bba 0x42a104c1050cf2 0x34422a84c7000a))))) (q (q (q (q (w 0x128c10384b50cda 0x3c00585090bba 0x1902002c1050cf2 0x19a401e89850426) (w 0x81c08286790a1e 0x34430c865a81a3 0x192416b86510cca 0x19a41038043000a)) (q (w 0x41433c82550a1e 0x2c00780330bca 0x143c08a40058076 0x12068c1050cf2) (w 0x2c11780d10412 0xe8c3344005801e 0x41433c80050a1e 0x34612b861a800b))) (q (q (w 0x142db845d0895 0x6d40c689d90cda 0x81c452865101a2 0xec324841f0c9a) (w 0x1d401980ed0412 0x19e400585090bba 0x16da019c00f020a 0x17740198479000a)) (q (w 0x19e4007800b0a12 0x26143324005820a 0xce103800f1522 0x28e203ac3af09d1) (w 0x1433a80430082 0x3b6401803a81a3 0xea082c4310075 0x11ec01d410b8856)))) (q (q (q (w 0x826205803a822b 0xea109c4110075 0x103c01d426b881a 0xba6209803a8593) (w 0xea0ccc3ff0331 0x10bc01d430d8866 0xe5e21a803a862f 0xea1d4c3ff087d)) (q (w 0x11dc01d43ad885a 0xff623e803a8797 0xea0cac1950075 0x220401d440b9026) (w 0x103e1ff8890881b 0xea197c32f0075 0x24dc01d44118a42 0x10ae48b803a8827))) (q (q (w 0xea216c9910075 0x260c01d442f90f6 0x10ce4cd803a8863 0xea21ac5250075) (w 0x213c01d4297852e 0x11263dd803a887f 0xea23bc6570075 0xffc4ee447b935e)) (q (w 0x13be4e5803a88fb 0xea27ec5590075 0x22c401d45079406 0x14861ff8a2c8a37) (w 0x26c2292c3ff0bc5 0xffc506454387fe 0x156e45a803a8ab3 0x27322b7c8e70075)))))) (q (q (q (q (q (w 0xffc52b45b787fe 0x1786418803a8b9b 0xea2f1c8a30075 0x2a1c01d45e5902e) (w 0x186e52a803a8c1b 0x29ea320c3ff1509 0x269401d464987fe 0x19464b7803a8c9b)) (q (w 0xea1ffc3ff1589 0x34401d465593ae 0x1433a403b8cda 0x81c4c285e2800b) (w 0xf40dd860b0b82 0x1443185bf007e 0x17ec007800b0086 0x17ea01ec00f0016))) (q (q (w 0x2c01e861106c2 0x216c305403f801e 0x1774218898501a3 0x170410380050086) (w 0x6ee007800b0bf6 0x2c01e850b0c21 0xbd201ec1bb001e 0x15bc11184e50caa)) (q (w 0x261405a860d0076 0x81c021804100aa 0xfc2fd80050b82 0x3c005803d0c1e) (w 0x3c005800501a2 0x10c442d80328077 0x14021803b0bba 0xce007800b0b82)))) (q (q (q (w 0x14019896b0b7d 0x44002c00b001e 0x24c12987b88017 0x460498958801f) (w 0x2ae2014c0290d4d 0x7340b280338852 0x90c15d403b8486 0xfe1278548807b)) (q (w 0x1722020c24911c9 0x1403c404386ce 0x346002819080f3 0x16520c8c0050ef1) (w 0x1407441bb800a 0x81e00287de81d3 0x1f0215dc00510e5 0x142174361800a))) (q (q (w 0x11de0028476885f 0x4f2272c0051141 0x142f0413d800a 0xa2e002828a8a93) (w 0x1fca2cac0051355 0x1411d45bf800a 0x8ee1108800800b 0x45e14d811700f1)) (q (w 0x137413884710bb1 0x11c605780ca84e3 0x170613f825b058d 0x21522ecc78f1052) (w 0x13ac2768995088a 0x1e1c15f80ec8bc3 0x166c256856b06b6 0x2d44928753119a))))) (q (q (q (q (w 0x1c741af877b06f6 0x9a41468283099e 0x232421a40ed80fa 0x1c74368850108da) (w 0x1d4c08984348b37 0x25541af877b06f6 0x17442c485f70b36 0x3b40e68a810f0e)) (q (w 0x17b435980930bc2 0x44e1db86950486 0x1acc281809301d9 0x1a542f685e10226) (w 0x17640f286ed0486 0x3b63c7878d10b6 0x14b441c8a1d106d 0x59401f80550b1e))) (q (q (w 0x1dea089c0930da2 0x1b44333876315ae 0x24c12781130f0e 0x60c08284488227) (w 0x163c29684270342 0x26ca2cdc17303be 0x1e1c230840b075a 0x44c36880550b36)) (q (w 0x93c42d86950126 0x1d4c37685ed0d66 0x264c12d87348227 0x166e26189fb04de) (w 0x1b422ecc46114b9 0x1c742ec87870b36 0x93c1bd829712aa 0x166e37685ed0d66)))) (q (q (q (w 0x44e2cd8113036d 0x1dec50e80b5008d 0x2b2c2c487c70ade 0x79442d8695095a) (w 0x44c4ca86ed03de 0x15862b089ea836f 0x1bb412181cd036e 0x44c4ca81ef03ca)) (q (w 0x26543da87870da2 0x3b63c680ed0226 0xa6a089c24503cd 0xc9a0dbc21b040e) (w 0x93c52641e7889a 0x176606882388b37 0x131a2f0c8290d65 0x21522f1c617119e))) (q (q (w 0x182e3c785fb822a 0x33c06581311055 0x195e50d84e88cab 0x178232dca930081) (w 0x210c3f2872f049e 0x129c2b987a90bc3 0x1e3420f818d033a 0x1bb40b280ed0f16)) (q (w 0x2604193465f8396 0xf2c225466584b6 0x116c21281a48cd3 0x2024300857f0002) (w 0x1acc07287b30a2a 0x19a43b682fd1392 0x69c0d68085021e 0x13740c280d90466)))))))))) (q (q (w 0x182c235804704de 0x59433387410ec6 0x1c296859f0396 0x163437682430b1e) (w 0x1e3432f86650e5e 0x1e2c03e85890f8e 0x1e343688a2f01da 0x129c38e81cb0bc2)) (q (w 0x3b4000c6d10f16 0x2652003c6ed0f1a 0x9ec19384ed13ee 0x216421872f04b6) (w 0x107c46b84ef0ea5 0x43e36884c70b8a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,626472621544179594438013001773),(1,3416421),(2,12550865053),(3,1008906380411404341),(4,2150098839976533167854894152990724),(5,1327236),(7,93091900318792670742028313),(8,84628386437720248095547414),(10,66526963769384),(12,1333122667058085893),(17,7969894260933808824470),(19,1026932878649893001),(20,103366307266588),(21,66498447197154128499548308),(22,125357748953229),(25,299603554617118000623965732889),(26,54503702640835042062978554688285376516),(28,1582191373794258791636246970105860),(29,36572699533718812222627865),(30,36573732614440633812492313),(31,11363433064927097757716),(32,28683385836118142332270315980964047803659843584004),(33,113643491687329514750926921),(35,1396185707433091094),(36,13171497719174300844068),(43,1459208065542299652),(44,1044945627757355141),(45,10201669764),(46,13423124617),(47,299614134304675797248877436973),(52,113643491687321268010688537),(53,846777895754064009),(57,38085258972452033805811718),(58,16980476109),(59,103366643687583),(60,158),(61,812120101089506725772310880273),(62,974901),(64,129660873150806792396218376),(65,93696104699460626340290579),(66,6247608623291190822215400722636841),(67,15975105562108967944211),(76,163418362088262686699541282820),(79,9297974253752878801020),(82,1071985919501574352),(86,11437512780695071825939),(88,11437512782895235981337),(92,2531625),(93,6288235307460345269194200354848786),(95,10604445847),(96,14966767767),(104,1564859),(105,60453338465720667601051796),(106,65289373677479522341126276),(108,94905362591999278646181930),(115,1825580282690812405835944039596036),(116,1564833),(118,1121519460839850037),(122,1135043457619828853),(125,693274532771876569179268227080),(126,13134626775416653520932),(129,1135007170179113014),(130,16712015974),(133,15638241382),(135,931007382365382937475203989592),(137,762606125225517592552111579156),(138,17114718310),(139,104466222612631),(142,10403119255),(143,103366643761308),(145,255046177048825342514161827862),(151,84628386437721347741392904),(154,22972247214591635689095172),(155,84628386437713650757320721),(156,237708063293524588113074192390),(157,17047126135),(158,1319065),(166,1333122667058061320),(167,130869835760325128897200163),(171,1058448727910678691),(173,15237474508084322050083),(175,107598678076773038303813667),(179,10920940890739064381445),(190,15302295717),(192,103366643867802),(200,17114292381),(201,17114710199),(202,100616522457190),(203,12215181474),(204,11208507495),(215,16980484140),(216,127558718398628),(217,107598678072269438676475945),(219,103366375243929),(221,2089151),(222,11363757363134139375652),(225,886400735498763035597200678959),(226,10920972448372451778596),(228,124825649438162294034243622),(234,14499438109751106387972),(239,1387141674136010772),(242,16711630906),(243,16980074605),(244,136345952133193),(247,16980345019),(254,13134626772667739963428),(255,11437445230550092947478),(257,421969742677092898114105378711087295365124),(259,1564855),(260,130857454583910),(263,732891939128613175295111102489),(264,7010591510957521100953),(265,127556637737062),(271,16711606425),(274,136903694655641),(278,11363649243207575085076),(279,10872717356),(283,8376885248029760738274355913719843),(285,16980025497),(286,107598382910851808959569961),(302,1139514622123343916),(303,1139514622123278364),(309,130857454321766),(312,2576158204646341732913336413544495),(314,11601962829746348797473473618429316482522079854598),(315,10920936402532599906329),(316,311984466277949301900057903110),(318,2535558722513401578514652368019492),(324,2072757),(325,17114603703),(329,12215214247),(331,16711753830),(336,250093812170447533423001124868),(341,1459221259950268420),(342,65139311441830143932997760618265313296),(344,15369609417),(348,129757741490309),(349,103366375415968),(352,212947450041573385342862540804),(353,3813588059175486950821526881412918122066788356),(354,1638599),(355,1148522371202113692),(356,1071984267951915110),(359,812120101274010199155186147398),(363,299612622593814306417486962729),(371,206718655995932),(372,130855172620390),(377,2251609940124593074092594436579367),(378,2048741264040418498981349084528648),(380,828762947824410776),(381,1026930674324283433),(385,1117018613817319544),(386,32945885226412326380421124),(387,8052879218775196961843489800429574),(390,15638012006),(391,139103792046285),(392,837725059920863261),(393,15906676860),(395,128108474212454),(396,12617949337),(401,1148547112495448251),(402,12282405021),(403,16980476091),(404,3456776132010745013923110694575492904293367812),(406,2194789559266896381096805518462250216257772711245125066758),(407,16711876710),(408,36573843430036156917030950),(409,1513262256791060496),(414,123159329734856),(416,127558718529700),(417,139100838903866),(420,11400637341586013569074),(423,8560320693825260920996),(432,1499289),(452,74961665948353913049776276),(453,103367511427536988922372166),(454,16711753912),(457,140203639267515),(459,136904835670118),(464,262472305979671133941301526556),(468,1117020815994978407),(469,1967574488935790530401647559155737),(470,136904835899494),(472,128657692524572),(474,139103926198429),(478,8458074324795401645828788655194148),(480,15034212510),(481,17047478430),(484,12215181477),(485,16040943718),(487,113643491687329514616717353),(503,13134568226422339960868),(505,10921215660898096848934),(510,140203773485158),(511,9187302806955840700519),(516,139104127189044),(517,136904567357542),(518,140203303420006),(519,109959283810407),(520,1071984266945257574),(521,1071967224515027046),(533,1062975419899781222),(534,140203102093414),(535,2089062),(536,140204444270694),(537,139103590449254),(538,17114316902),(541,16711983305),(543,129757741351014),(545,14056905430107817541668),(548,129208186880102),(565,1396185707433091110),(568,84628054391807927929430024),(569,11437733491712570310678),(570,1387177408666705940),(571,140203303436390),(573,129205905178726),(574,11476983911),(578,124825944770731003712446486),(583,1139541563179376841),(590,37178453918299658996064292),(592,2474746160557239697332207651946531),(616,140200082071702),(626,140200350515360),(631,139103590490214),(638,17114259558),(643,140203504623718),(649,2454438987618961664459116862799897),(651,14499438098204019703812),(652,299617157098853705929367797796),(653,140203504681062),(654,14647012050793696116740),(655,3456776133339972999802994985281808532812906500),(656,1143997876222615576),(657,14610172612439680614406),(658,1144050653250642023),(659,15089733908562725355524),(660,3449141),(661,765084727195193116863389728804),(662,3481897),(663,3514653),(664,3547417),(665,16712007881),(667,237708971168674583382570696710),(668,14462598659850004201478),(669,15384809751750262292499),(670,14794640053176776130566),(671,15827531609519291531283),(672,3088713),(673,7986798636),(674,12655015938598263078962),(675,3481929),(676,125907571744870),(678,16980418748),(680,123615100264523036400721926),(682,3514649),(683,84628386370159656615223316),(684,109958210052197),(685,828762947690102886),(686,139104865853560),(687,36573991003988746660323369),(688,626464154598965399439003762729),(689,16711876761),(690,103366375415956),(691,3481959),(692,3514697),(693,3514711),(694,16980082732),(695,16711614566),(698,101167351906343),(700,3547433),(701,1116992224263053432),(702,3449189),(703,90673421238057828436123665),(705,102816686727318),(706,3547437),(707,3416379),(709,109961364316249),(710,11437512782895236112425),(713,3547445),(714,13221798050),(717,11363649242107526488084),(718,3547447),(719,3383611),(720,3219781),(723,3547451),(724,102816686710948),(725,14499618272979467206722),(726,17114685623),(727,31133566426172603503026198),(728,3252549),(730,16980418741),(731,7010609527556194615399),(732,11437553339481406758953),(734,19275915559573569796012425065751937032),(735,15369412773),(736,140204712616092),(737,129208187396292),(738,113643491687329513744179241),(739,14610298737421724516418),(740,113643491687329514750935113),(741,11363649245956488470569),(742,1117002665797935145),(743,123315045777652445849600045),(744,11363649245956354228269),(746,3383639),(748,12617998490),(750,139648849444990),(753,125736550065880127782158440),(754,129208187142246),(755,3514721),(756,84628054184644544429211665),(758,2072733),(759,15369576612),(760,13208332683068834390054),(763,3383655),(765,17114595430),(769,7221300425027028199148617258672164),(771,812120101421584147896101838865),(772,1139514063911821341),(774,1139547610291945574),(775,138549337817212),(776,123156175028320),(777,1396149973036736550),(780,125909182521542),(781,9187509992332325208166),(785,1396149973036736534),(786,1026906480504512540),(788,3416445),(789,55617303037778584380014728),(791,86321864343576),(793,3383679),(794,8052879221495280024446808461721604),(800,55011880640527521374502937),(802,9408848406516499669162),(804,67707225415760481077239833),(806,140203303157862),(808,140201021456486),(810,3122224120148755144278218659919299570659557380),(811,16980345036),(813,28683385836118142332272794581310229677458281512964),(816,1008916277895307353),(817,32039855021072293331976208),(818,2072763),(820,129758144053350),(840,93091568002678666652000276),(855,128656551936028),(870,15237474523479364001817),(884,139104127590444),(896,1139539913710534820),(908,1134990677102043160),(917,136903694819512),(922,12483231802),(927,104465887043750),(944,8560262142083443769477),(946,1139547060871864440),(948,626453277218297636136841289757),(950,1917132),(952,138546586067030),(978,83571004678233),(979,123158725075033),(980,3416373),(981,3088693),(982,16711876809),(983,16980476085),(984,2072801),(985,2150158270771006118228631549427716),(986,16980418780),(987,299612925305010656780795355165),(988,11363716799950899027988),(990,16980484196),(991,3481957),(993,255046176679795860156679749640),(994,94905178115550792137392154),(995,3383607),(996,287234733911822009344501006372),(997,287235338559208272290812108841),(998,3088695),(999,16711614617),(1002,3121461),(1003,11990680904179520684036),(1004,17114579127),(1005,16711590041),(1008,84628386433217749590450201),(1009,11363757354887399489581),(1010,93091568025196665124528169),(1011,886458763938104537794700689430),(1012,103366241058973),(1013,16980222140),(1014,10921548977848057143334),(1015,15237560108917600305202),(1016,16712007833),(1018,886400735498763035597200613417),(1019,16980082797),(1020,108203177889075699699343401),(1021,113945612425733335698423846),(1022,495230421176455890864320094233),(1023,11363757328498919055396),(1026,16980082845),(1027,16711983320),(1028,2150158270771006118235229424582662),(1029,2547993),(1031,257522660298858164490298769444),(1032,10957897434779428896790),(1034,136903694672053),(1037,88520954478632),(1038,990910678432129177),(1039,16980345013),(1040,15237474524030059462678),(1041,129757943210185),(1042,1134992876528148508),(1043,139102986395805),(1044,16980074653),(1046,139104864895072),(1047,9371846792941266739289),(1049,51678910642772820878224011584212615190),(1050,36573843362459620236214308),(1051,16711983288),(1052,89464311009554755215458312),(1053,10920936417926702243876),(1054,113643491624268672593748021),(1055,693323193438334336476836470792),(1056,11437445230550093021225),(1057,11363716799401008930857),(1058,240186966203243294590826127368),(1059,84628054328766330044620820),(1060,11437373172956055093273),(1061,2924841),(1062,139650191532151),(1064,16712007861),(1065,11474419814281224454232),(1067,14966800539),(1068,1144052852273422389),(1069,2039961),(1070,217895582757038166813528195080),(1072,11363757329598632009764),(1075,138546988720168),(1076,139646433435767),(1077,139103792046281),(1078,1143983582705623129),(1079,1143983582705557529),(1080,11437512780696078565398),(1082,35062833729470457977315364),(1083,1121500773102297238),(1084,2941225),(1086,16980345037),(1087,2393581853172072248880866102132744),(1089,846806604211158374365969178694),(1090,84628054391824420939399176),(1093,16980418761),(1094,1630311),(1095,3088727),(1097,93091568025197764837482537),(1098,7379517368187006689334),(1099,125347882704933),(1100,2535588435190407518493646237638692),(1101,11437841569857289994281),(1103,851283146124476444),(1106,37782769249625495042367529),(1107,36573732681995178113146921),(1108,36573843362459620370456612),(1109,12214804599),(1110,11437445230550093045801),(1111,125347882672165),(1113,15705350341),(1115,113643491687329514616594457),(1117,17114685630),(1121,837701420219310103),(1122,93696104843578564000661529),(1123,15301255205),(1124,13208364209366676987945),(1125,2548021),(1127,123155503849561),(1130,15975335271530030768136),(1131,1026943868463816800),(1132,139104932503700),(1133,1333157305902243876),(1134,10920927395333613625352),(1135,89464347821972611783745544),(1136,12618036870511575359561),(1137,1582191373794258791633498526580740),(1140,591770401612141241859758727209),(1141,89464347758918368374235141),(1142,124825391170226766234288163),(1143,3122224120148755144278218918196238449356472324),(1144,8377090783555307047928350718484553),(1145,13208332683067693391913),(1146,567629540017501305747884774023191157047305),(1147,292182262275129476396125175828),(1148,10367601645863750524950),(1149,128656552149046),(1150,101167352037528),(1151,101167351922727),(1152,10330856806740603904008),(1153,8782738975630664750657032794873864),(1154,881448370804924729788666847273),(1155,128656552132660),(1156,13134568225872584024105),(1157,2941237),(1158,1914087018988863496),(1159,16712007863),(1160,136904767356972),(1161,693303852728149318016837033992),(1162,1135006070667681844),(1164,15705145384),(1165,89464347903035205851840537),(1166,103366375415972),(1167,118479416146543790589607942),(1168,1139541008322428956),(1169,1116958684258836505),(1170,11437373172956055117849),(1171,1139541009933041716),(1173,138554170245244),(1174,140200014946470),(1175,107598678076774687773073476),(1177,15237542078024470020118),(1178,125906229436460),(1180,819684822552518693),(1181,17114685662),(1182,11363739317399145652249),(1183,119686534117683002794442758),(1184,107599010086637867270250537),(1185,10920936402533539455001),(1186,2353014551736796622497457537097736),(1187,12617996333166656675862),(1188,36573474423075646063558681),(1189,1764762774112797123438590556241924),(1190,84628054184646193965113349),(1192,16711876789),(1193,484597983870541474001862198804141142474761),(1194,16711876791),(1195,886400735498763035597200875593),(1197,16980418785),(1198,16980418717),(1199,15237542081323072151622),(1201,13171520269062503202904),(1203,84628386370166254490329113),(1204,113945612425733335698653254),(1205,2040009),(1206,10920940895137379459080),(1208,855785096552390815),(1209,17114669239),(1210,906261573916629308199628251172),(1211,2150175607069896720337866078683142),(1212,15237474524030059487254),(1213,982944339723124794798035222532),(1214,8560262142083443769496),(1218,3800421132487614603289),(1219,2454463750953957205017653802631204),(1221,886458763938104537795170590761),(1222,103367511472574634463518793),(1223,777463219196379063835288641562),(1226,16980459741),(1227,136901748514982),(1228,1144053409479491710),(1230,1031427681110368419),(1231,7221300425026880611667086758289444),(1232,15571132617),(1233,16912957498),(1235,9371783744745506840637),(1236,129758077452517),(1238,309521885859327508242703425577),(1242,138550545195067),(1243,138542559223861),(1244,1139513522411462808),(1246,684603773108674584),(1247,10920927395333613625369),(1248,2231322579063310946032723608133657),(1249,2474746160557239868493734651248662),(1250,33249445000048515221987369),(1251,2150185509078721673959301611405318),(1252,139104060285085),(1255,139103993372860),(1256,11474446827631376261193),(1257,139653681873022),(1258,15237582625815017250869),(1261,123153289109600),(1263,136355146989688),(1264,15705145388),(1266,1067482317055287450),(1267,31133566426172603503026196),(1268,104465886814358),(1269,32644797613770723155132457),(1270,1031447472118210656),(1271,16711950519),(1272,702590681880928277),(1273,139104127205430),(1274,139100838871094),(1275,1067482317055295675),(1276,9150418326558640152725),(1277,31133566376635756515336233),(1278,2580791),(1279,129208187396260),(1282,7379517314305567694857),(1283,93998483759847569669636138),(1284,140203504943294),(1285,139103993299132),(1287,16980418765),(1289,136901815607460),(1290,1294473),(1292,113945095817803035383988232),(1295,1144053409278304382),(1296,1135009366450610229),(1297,1144050657008795767),(1298,89464348029142592689324040),(1299,1144052856032034935),(1300,11363716799950764580883),(1301,16711983287),(1303,2072813),(1304,139654889177207),(1306,138550545686645),(1309,136355348521080),(1310,138553766912117),(1311,15839568073),(1312,1031443075883933894),(1313,13134644787066249257001),(1314,139101710614614),(1315,1876169),(1316,1008905833407086688),(1317,1031445275443667077),(1319,1144044612849598590),(1321,139104127385640),(1324,139100838854708),(1325,138555109056565),(1327,139654957211774),(1328,8449455563656138006661),(1329,10921017467325892558873),(1331,13208400242012188368963),(1332,136346489118793),(1333,139104865452152),(1334,139103522553884),(1335,30239522758679),(1336,54405462240730509887217689),(1337,2072764),(1339,123158724812825),(1340,15237406969484752117785),(1342,1008905833206161504),(1343,128658431582413),(1348,20771662175343574125043409793786945577),(1349,8560320693276646097048),(1350,15938518356124035113030),(1351,1116958681976741911),(1353,94905362591999278646140963),(1354,3969690553638714926067063953873865666218475524),(1355,140204712640700),(1356,299614134341569300789794873380),(1357,1071982619355881673),(1358,1148520721666203814),(1359,102266795630643),(1360,20106967047813607907317115926545317913),(1361,5172484897581976196781949474758681),(1363,881451091183162264282357735469),(1364,124825391300854247319855129),(1365,16980344876),(1366,103371385505016089722675270),(1367,93091568025197764837351449),(1368,138553766879285),(1369,108203325431499792375685158),(1370,855785096552423587),(1371,125907840303268),(1374,113643491687329514818035785),(1375,15975344294123119386660),(1376,1697890048424574996),(1377,113643491687329514818117657),(1379,1785032802502925514603269586100244),(1380,15705120965),(1381,11363716822491155832877),(1383,626454787231734401470587953176),(1385,1941733),(1386,846789374619841371450957676566),(1388,314471831041130445533731799060),(1390,125356406153333),(1391,93094151118840774288384036),(1392,1026875694313054231),(1393,1022607385575324132527751610393),(1397,2072796)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2446910,get4 s2446910 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2446910 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b4420f84ef11ad 0x236c10d820a84f7 0x81c36887a704f6 0x1ea42968617021e) (w 0x59400380850b1e 0x1e2c253807d0da2 0x1e376878d01da 0x1ea430b88cf021d)) (q (w 0x1e2c253807d010a 0x1db2042c6ed0da2 0x2087c99510fa 0x3b43768007010a) (w 0xc5c41140018f1a 0x41448704800f 0xbe40bf40018f1a 0x284c46c802f0446))) (q (q (w 0x1f6c34a408584c6 0x82e32486d081db 0x201c1bd88370432 0xeb42df834084f7) (w 0x15ba13dc80704f6 0x10f410542f98446 0x88c17c881509a6 0x60c2ea88828417)) (q (w 0x5a452187c90bd6 0x425486ed08aa 0x192410c82bf13b6 0x1d4c13d878706be) (w 0x82c3bd82f906f6 0x87c38e420b8da2 0x3b610580ec8433 0x1e3a011c0bd0045)))) (q (q (q (w 0x82e00085090376 0x1ea410fc7e50da1 0x9440e584ab0b2e 0x1e3a13dc0010dda) (w 0x12ac10f42f9886a 0x1dea10fc00104a2 0x13341138695124a 0x1b4442083ad062f)) (q (w 0xc5a1a0c1cb0f16 0x1b44521878b020a 0x87c2c787bf0002 0x9ec1a087870396) (w 0x42c326421f8dda 0x4541058500862f 0x1b4442085090f1e 0x87c13d81cb0002))) (q (q (w 0x87e284878e8417 0x9ee128845500bd 0x28941a0c1830425 0x1d4c2138055058a) (w 0x1b445218105052e 0x1f8c2c7852d0f7e 0x1a540e580010f0e 0x2d42398212875b)) (q (w 0x15441c877b058a 0x1b4434a843b0ea6 0x16242c787c70a5a 0x1f436881651126) (w 0x72c00082510956 0xeb63f883ad086e 0x10dc0828a430f0d 0x224c2c787bf075a))))) (q (q (q (q (w 0x412884ab0da2 0x1e3c13d8434875b 0x1e9a22dc0010a12 0x131c22d87870872) (w 0x1ea430b807d082a 0x412884ab1126 0xacc44682de88e7 0x684022835f0f4e)) (q (w 0x59420f818d05ae 0x12ac449858f0a5a 0xbe216fc00104a2 0x11cc00082df0a12) (w 0x82c13483ad0f16 0x116c3c342df8dda 0xeb43c5826905be 0x82e36886ed0416))) (q (q (w 0x1cbc04981910d65 0x944255884303be 0x13f216fc1650002 0x1ea430b84c7083e) (w 0x1b44284878f05be 0x4255807d0dda 0x233c34a820b0e3a 0x132c21e8a7685bf)) (q (w 0x255438e42f986be 0x17ac478877a875b 0x1e1c3688a430ea6 0x10dc082843d0992) (w 0x1e2a22dc00100fa 0xbe41d6845b121e 0xbe638e86950f16 0xbe21d6c1831539)))) (q (q (q (w 0xb7e10586ed05be 0x86616f820b0431 0x101217cc4ab154d 0x6f424f872f075a) (w 0x164c30a85f7106a 0x425584c70c42 0x59436843ad80fa 0x1dec3d382bf075a)) (q (w 0x1d4c20e800104a2 0x1e2c105871d0dda 0xafc3bd43ad8432 0x1c7410d83ac88b7) (w 0x19121d6c2df0416 0x11ce54e850308fa 0x113422a8a3f0f0d 0x1640bd44c98002))) (q (q (w 0x1e1c21c81b1156a 0x1cbc0e684c913d6 0x86c14186d108e6 0x4376825103ba) (w 0xeb4105871d05be 0x13f438e4059911a 0x77a02cc0590416 0x114044819b0172)) (q (w 0x87a05cc0db01ae 0x410c878b00b2 0x85c268821e80b3 0x16438280ed0f16) (w 0x2f403c40db8002 0x1dea06dc0db02f7 0x87c000419b8966 0x16438280ed0f16)))))) (q (q (q (q (q (w 0xc5c1e483f68363 0x85e158876c8417 0x7ca10ccad30415 0x164382822113da) (w 0xb7e3f685048563 0x21d210cc10b0431 0x1e2c06d871d0946 0x115402c870501da)) (q (w 0xac43c381690002 0xb1206dc6ed0da2 0x36c21a42b1861a 0x28c0d881bb0362) (w 0x7ca06dc0590e0a 0x233c3c5431794fa 0x16438280db01da 0x3b40cd878a875b))) (q (q (w 0x1d4a0cdc0590e0a 0x36c34a89430bde 0x1c121e4c6210af2 0xf241fbc05913da) (w 0xf2638e86d10432 0xf2410a89ed062d 0x85a18bc0590e0a 0x1d4c20f82190a0e)) (q (w 0x1b4418b85c5098e 0x3b43c584a30336 0x85e02c87050002 0x1bb4368855f09f9) (w 0x1c143c380ed0f16 0x235c263421980b2 0x128c10c871d096a 0x3b43c585090f1e)))) (q (q (q (w 0x86600080590e0a 0xb2c02b80130c21 0xa8c2e383890b62 0x6cc1ca839f0736) (w 0x235c0b483bd07de 0x86430b80030da2 0x1d8c3a082170f0e 0x1bb412a80db0946)) (q (w 0x1e2c284878f14fa 0x402c870501da 0x36c076878b119e 0x17ea10bc0590e0a) (w 0x3b43c586d10abe 0xeb402c87050dda 0x1e3a0d8c1b10f0e 0x1d4c2e285090792))) (q (q (w 0x85c0bb85ef0cc2 0x6c40cd86d101b6 0x3b43c580010946 0x7ca10cc0590e0a) (w 0x86410a84d11202 0x1542e286210a62 0x128c36885090f1e 0x1d4c000819b0d2a)) (q (w 0x85c0bb85ef0cc2 0x1c14076878b0362 0x29220d8c0db00b2 0x6c400086ed08aa) (w 0xb4a10bc0590e0a 0x171430f856908b6 0xa8c3a9866100aa 0x107c10b83fb0bde))))) (q (q (q (q (w 0x1e1c0cd844d0946 0x1b4400086ed08aa 0x1e2c06d86950362 0x85e02c870501da) (w 0x1714310857914c5 0x28fc0ac87530cc2 0x66c3688217087e 0x6c422684550f0e)) (q (w 0x3b43c584a30dda 0x1c1406d86950002 0xfdc3f4419b80b2 0x1acc13080590e0a) (w 0x6c602c87050336 0x56407e80030bc5 0x98401484b50946 0x36c0cd86b3064a))) (q (q (w 0x105c00086ed08aa 0x3b43c581b10f0e 0x9843f480590e0a 0x164382819b0d66) (w 0x3b43c5821f0bf6 0x600080590e0a 0xb1a02cc21503e5 0xb1430d40db8322)) (q (w 0x20e416688f281db 0x66e14b82c481fb 0x6c618e83210801 0x85e379896b0dc9) (w 0x1d3210cc3570ebd 0xd9c4c6421f947e 0xc5e4ad8000859b 0x131c3af8367043d)))) (q (q (q (w 0x87e20f807d094e 0x43bb828b0e2d 0x143c284816510c2 0x87c23187730dce) (w 0x17fc2fb85930c2a 0x87e03e841f0362 0x1722145c88d0c31 0x14243b9438986e6)) (q (w 0x87e10f86ca875b 0x1d7a1e4c24f0ba1 0x131c3d8800106c6 0x6c42fb8615094e) (w 0x1f410f8767082e 0x11540b983ec87ef 0xc1fb87730dce 0x1f40d884a70bf2))) (q (q (w 0x87e10f8767082e 0x10a1fbc7b10001 0x1d7c22dc2cd111e 0xc7c03e84738e9a) (w 0xf7c3b3828b094e 0x143c3b9428b843e 0xf7c3b38a3f08c6 0x11cc1458001043e)) (q (w 0x87e18f807d094e 0x175418f831d0431 0x154210887e8433 0xa2e18f831d0636) (w 0x1f4145885b0d1d 0x1d32239c21f0ede 0x87c3b7847312d6 0x1dba239c6cb0ebe))))))) (q (q (q (q (q (q (w 0x1eb43b744c98996 0x141e239835f043e 0x1f3c10f82270edd 0x1d7a10fc21f0ede) (w 0x1d3410f868f06d2 0x232210fc4730a0e 0x2239c5cb1216 0x87c197450793de)) (q (w 0x87c082451586fe 0xe061c080008b93 0xa5a2e4c5c90999 0x1f5c15545d1843e) (w 0x23404a8185084e 0x32c10282d105aa 0x176c298859d0a8e 0xda405a835d0bbe))) (q (q (w 0xc7c18e831b00fa 0x72c39e82e50cba 0x17443a680550e2e 0x1d7c28a868f0d96) (w 0x1032168c5c9043a 0x1504263419b8336 0x10a41b9805505aa 0x1dbc1b3875e86bb)) (q (w 0x86430a440d85a2 0x1dbc253807d098e 0x1dbc214840d05a2 0x1dda10cc6cb05a2) (w 0x10361fb850d085e 0x1456168876f043e 0x21bac3750001 0xddc0004145828a)))) (q (q (q (w 0xe161c2800086ef 0x21d2c3a50001 0xf44000437986f2 0x50e0a1800087a3) (w 0x21d3c3a70001 0xe8c0004335866a 0xce619c80008747 0x21dfc3bf0001)) (q (w 0xcec00043d387a6 0xe0e1c180008677 0x20a3c1470001 0xf74000413f827e) (w 0xf561ea800087bb 0x21ebc3d70001 0xf6c00043d987b2 0xf061e283c08003))) (q (q (w 0x52219ec3c50679 0x12dc2924149878a 0x3d627080f4878b 0x2b2a19bc3371535) (w 0x12ac0de43db895a 0x46608c8970837b 0xcc2292c4b915a9 0x12f402143318832)) (q (w 0x150625e898c8087 0x2a3206dc27f01b5 0x12a41de45c9897a 0x58e0b18236877b) (w 0x116a107c421041d 0x12b44cf4237897a 0x17462548a8888b7 0x9c213ec16504f9))))) (q (q (q (q (w 0x42c1054271897a 0x1786124865a8417 0xf541ee811b00f1 0x178e1d284ec8237) (w 0xe5c42845fb84c6 0x145437f840d0ede 0x10360828476872f 0x1d3410c82630dfd)) (q (w 0x1bfa10cca73072e 0x17542a043978512 0xc7c18e895e88ef 0xddc4a84515897a) (w 0x86410f83968c03 0xe5e3ed868e8433 0x10b4305c5090eed 0x10a308c2190ee6))) (q (q (w 0x128c30885150c2a 0x22da28ac2190ee6 0x12cc10c87730946 0xb5402a86ca8c23) (w 0x108c308861f0ad2 0x1d3416285150ece 0xdd43b7875f0d1e 0xc6c1af837706f2)) (q (w 0x6ec282431b863a 0x1dcc2848777022a 0xc6c197876f0432 0xce41d183d4863b) (w 0x11e407485048a2b 0x145419d80010eda 0x8641d687770636 0x1dcc254804281d3)))) (q (q (q (w 0x6c42fb86150432 0x198c20b83df0962 0x1bc03680e90e9a 0xbb417582e500e2) (w 0xe5a074c767063a 0x1d3420c875f1382 0x1d9c1ef831f0642 0x87c37f88150e2e)) (q (w 0xc74074876f12d6 0x201c3b740e98636 0x1dcc49d860a8363 0xc6c07481b10432) (w 0x3a618d85150eda 0x1e20d8c2190759 0x8840a380d7024a 0xefc03c421f8146))) (q (q (w 0x35a18ec7770637 0xf2c3b6431f828e 0xe5e1d183dc8643 0x3a607481b10639) (w 0x1c5c34789850ebd 0x1b2c21e87db0e9a 0xb4437f8815065e 0x3a43b783770992)) (q (w 0x3a610c87730a1e 0x1bc03684bd0cc5 0xbb417582e500e2 0x15bc1af875f0516) (w 0x2544347874d0d96 0x1bfc3ed896b0446 0x1b6074876f05a2 0xb6a037c31b0001)))))) (q (q (q (q (q (w 0xefc28240718676 0x127c0fd840481d3 0x6de09e81b68363 0x11ac10288c30d11) (w 0x866131891c83f7 0x74c137818d101d 0x5460a881988517 0x148a0ccc06d11dd)) (q (w 0x1b42e342d180da 0xbae03688e285cb 0x14f2176c06d0a71 0x1b42d5431d80da) (w 0xe8603683a0875b 0x247a264c06d1011 0x1b4101451580da 0x4e603681388407))) (q (q (w 0x252a291c06d127d 0x1b413c453980da 0xe6036803884f3 0xa8229ec06d138d) (w 0x1b454a42a180da 0x14de03685368b57 0x173a2e3c06d0f65 0x1b402045cf80da)) (q (w 0xca603683288083 0xcb213ac06d04e9 0x1b432a432d80da 0x1b603685e08c17) (w 0x1a1c349824504e9 0x1a3431f868b0cfe 0x132e1bb84ca8bc3 0x11a6234846113a5)))) (q (q (q (w 0x23ea112c3850449 0x16c417243858746 0x5dc005461180ae 0xe8c52788228c33) (w 0x2961e580a48c8b 0x1926049803f0ded 0x1054212886b0f2d 0x185c2e284c70eba)) (q (w 0x129c03e86490f52 0x1e5c21288348c93 0x9043da8165039a 0x20141d986f70e72) (w 0x21bc32486bd1052 0xe9452f84e88c93 0x13ac131870e8cab 0x131a324c4630c92))) (q (q (w 0xf16261841f078a 0x196e1b585090f09 0x432ec13f00f1 0xf72330c33b0cbf) (w 0x1e5c1ba833b0c8a 0x171420a84250eba 0x128c32e8869098e 0x196e287865b0a12)) (q (w 0xcec1ee830d0c89 0x1c3c42c827c8c8b 0x19143cb8425043e 0xf7400083950dee) (w 0x138419d8383028e 0x198e287865b0d3e 0x1714333c3670f09 0x288c25186630eba))))) (q (q (q (q (w 0x10c3c246638986 0x198c251866d8eba 0x19c64468a408cdf 0xd7c33786758676) (w 0x143c33184a3078a 0x19e626d89ac8cdf 0x27ac0f084e30691 0xf7c0e5816d04a6)) (q (w 0x28c11080d68693 0x4941a4870f09c7 0x41d386bd0786 0xd7c251833b07ba) (w 0x1e5c336869f028e 0x288c33183c50cde 0x196c25184c30e4e 0x199c3ae43c58a1e))) (q (q (w 0x35c05e83c28cc7 0x51c330821b0146 0x1c3c13e86f68cc3 0x9041ee83950cc2) (w 0x1a7c0a381b70676 0xd7c1e2850f0cb6 0x19863cb84250cc6 0x10943308869098d)) (q (w 0x1912330c4a30f2e 0x19160a383830cea 0x1e2331c3c30001 0x19b610d80238046) (w 0x1a7c3228379028e 0x19841e2850f0cb6 0x28c2df81f28c8b 0x112c0a985948cc3)))) (q (q (q (w 0xf2c4ff85c308ba 0x19be1af80008b2b 0x4a400480df0f89 0x81420180ab07ca) (w 0x14142368115031a 0x7342fb859f077e 0x1722004c7c70b1a 0x204451241298b26)) (q (w 0x25f21f2c1cb00fa 0xb1410444038676 0x38c07285c68413 0x19f64bb85408ceb) (w 0x1a3e0ce88790be1 0x692198c18d0661 0x185c2bc800312a6 0xa3c07446958c42))) (q (q (w 0x46403c40e980f2 0x46610a82570576 0x25a2147c39507b1 0x1a6620e8043057e) (w 0x13a2359c1731151 0x7c0ef46b7874a 0x92c27340218042 0xe9c35e46cb89b6)) (q (w 0x1b561bb832e8da3 0x23aa373c07d10e1 0x14ac2e5416f82de 0x1bb609780388a57) (w 0x22c066812d0071 0x6160c2860b05d6 0x144a305c4e110b1 0x83a378c17308aa)))))))) (q (q (q (q (q (q (q (w 0x1bfe0b48a431096 0xd62382c7eb14a5 0x88434041f983f2 0x1c5e49384ea8e13) (w 0xd6238ec3150ed9 0xcec2464721816e 0xe0c19d8a408e5f 0x42405389f88e67)) (q (w 0xe9c0a2807901d6 0x142439b473d800a 0x7dc286873d0686 0xf621a1c2410986) (w 0x1fa442b802b0672 0xe9c0a280a70212 0x1d0427689b48e83 0x130c39e8343074e))) (q (q (w 0xd0e0fb850d0482 0x1d061ba833b07b9 0x20d23a2c3a51555 0x13c23a6c1650852) (w 0x28430744f1874a 0x10654980408143 0x1622089c1cd0225 0xde406e474f93aa)) (q (w 0xa041084753828e 0x1d5e1fb87828423 0x1d7e07280e10991 0xc343b1c2c505d1) (w 0x53a326c64d022a 0x19433a414f8356 0x1d9e285879e80cb 0x1342032c06300c9)))) (q (q (q (w 0x74c020476b824a 0x18603180610083 0x8d40df80f709cd 0x15f42cf85850c5a) (w 0x12a41f685eb0bea 0xf5a07bc24b09b6 0x1dbe0a18379074e 0xe9218fc379063d)) (q (w 0xff427f81270782 0x216c37947738a36 0x49c1e047758d06 0x1de64b984cc8eef) (w 0x1b923bdc5070de5 0x1bcc082843d130a 0x1dec36f84cb0eea 0x1dee37586bf0de6))) (q (q (w 0x994374c6e909d5 0x1e1e51586f28eff 0x102c3da834b0865 0x259c2a9852d1286) (w 0x1dd4379877b0dca 0x1a8c21d86bf0dbe 0xd2e3c386f30efe 0xd2c36e82630dd1)) (q (w 0x15543f086ea8697 0x24c35f822d0b22 0x1dd41a586ef0ef6 0x1dfe2f686a28dd3) (w 0x1da41d546e98dd2 0x1a8c099843d0dca 0x874488877b0186 0x231c37986e90dbe))))) (q (q (q (q (w 0x17b43ba86bf0696 0x13b41a681f08697 0x98c379822312a2 0x85a1a5c34b0dba) (w 0x4140cd42178596 0x1ba60c686e68337 0x270a3b4c1d30dc1 0x265c37084db039a)) (q (w 0x26143e186df0306 0xd9437982bf07be 0x1bd4255807d0ef6 0x5b43ba80550696) (w 0xd061a083e48f0f 0x109c3c381051222 0x1dd437586f300aa 0x102a3c3c2c50dca))) (q (q (w 0x1e264c2861b8c36 0x1bac3ba890f1222 0x85c16286e50d7e 0x1e1c37786f3086e) (w 0x1f0a3c3c6bf042e 0x41437788c70aea 0x1b7c4878a2b043a 0x1543c380ab016a)) (q (w 0x1bcc35f82170dca 0x1bda10bc7750dd6 0xd2c37a82830a16 0xf1c16a434b8ef6) (w 0x60c09189330b76 0xd2c43b873f0156 0x261436f8a2b0dde 0xd9402a82bf0842)))) (q (q (q (w 0x150c3bd87750dd6 0x85c36e82230ade 0xe34372434b8de6 0x1b7437982230696) (w 0x1bd210bc6bf042e 0xecc1d3834b8a1e 0x19c42a44543842e 0xc12338c33b06ea)) (q (w 0x180c0e781d10042 0x2782010c1e108b6 0x7462e18a3f08ca 0x11e40d7807513c1) (w 0x1a6437240758326 0x19741d187410dd6 0x1baa0d7c435042e 0x129c51f86e5046e))) (q (q (w 0xedc21a8465042e 0xc1637782830a06 0x64c1ef846d035d 0x85c253807d086a) (w 0x19741ec41af8506 0x143c0d7830488b7 0x1d437a85ad13c2 0x96c54b4075842e)) (q (w 0xc162848216835f 0xe9c3a046f38dee 0x1d43794775828a 0x85c28687448de7) (w 0x1bdc379877b8dea 0x51c3a0407580ea 0x1bd413182ba8de7 0x85c28685090cba)))))) (q (q (q (q (q (w 0x1d436e82830dee 0x14640c1873e8577 0xdac37784a5084a 0x83405e8683126a) (w 0x1bac25986bf02b2 0x1d436e821500f2 0x1bda15dc2170576 0x1bd449687878a12)) (q (w 0x1d436e82bb0432 0xd4416e478b842e 0x1b941ba833b0e82 0x15e43c5818304ee) (w 0x2234263850f0c42 0x16c1b5855b083e 0xa642518683045e 0x247437a80a30152))) (q (q (w 0x12cc15d821900b2 0x1b7410a82170dd6 0x141203ac6bf00ea 0x86608a8079024a) (w 0x1592117c65d0535 0x10a448d429984c6 0x12d420f87f48577 0x15960c886e085bb)) (q (w 0x27823c5c0b50dcd 0x45419d8337014a 0x10a420f86ef0dca 0xcde10b8415084a) (w 0x682041c1d70105 0x159200bc017003a 0xefc3b741d7936a 0x51427280790452)))) (q (q (q (w 0xedc39086ea8acb 0x192c061876f0132 0x1d436f84b50dc6 0x1e2390c0f1042e) (w 0x1c843418a290012 0x20d4310801d0b26 0x192c35f83370b8a 0x72c25184b50dc6)) (q (w 0x1b940a280750dbe 0x1b8426d850f0eea 0x262ea82170322 0xc7c37580b50d05) (w 0x9a414686230156 0x1baa00ec0750dbe 0x10d40c783e71566 0x17dc2b2801d0012))) (q (q (w 0x1b7c0ee84c30f8e 0x1dd4372808900ea 0x1afa004c2170a1e 0x1b9400486150b8a) (w 0x128c25a850f0eea 0x2603a86df042e 0x1a0a00ec2690869 0x1b7c1bc86eb0d9a)) (q (w 0xd9c375418f80ea 0x94c0eb86a2851b 0x27820ebc4e103ba 0xa3410b41dd8746) (w 0xf5c1db8540851b 0x85c2878379028e 0x18542ea86eb051a 0x85c25186eb0086))))) (q (q (q (q (w 0xcdc2168786866f 0x1bd416582c5042e 0x15962878378866f 0x8da311c50f042d) (w 0xcc42174721876e 0x1d436f82170d7e 0x1e1c19b86ef0dd6 0x1bda19bc2170dea)) (q (w 0x94c0eb86a30686 0x1bd403a86df042e 0xcde555833683af 0x1bd21a1c7770a01) (w 0x1dbe10b85090f6a 0x97412f84a7155d 0x96439e425d8482 0x27842df8ab684bf))) (q (q (w 0x1b3430a473d9166 0xb1421683890eef 0x1cf436e84a70dd6 0xcdc34182cb096a) (w 0x1cf603a86df042e 0x1cf639e876f0ded 0x18842c9893d0efd 0x12d437784a5116e)) (q (w 0x1b7c10b83370d06 0x207c36e476f80ea 0x13b23b7c73d0ede 0x164c3b786e104ba) (w 0x1bbc25288b70c42 0xcdc34184b50e7a 0x97603a86df042e 0x81409c80910309)))) (q (q (q (w 0x1f1c0e980b10b1a 0x14c406680cb0c2a 0xd8c37541858c42 0x1bd428787748edf) (w 0xcdc37282170bda 0xac0fa45438a86 0x29c1d38353055e 0xae36e814506ea)) (q (w 0xabe20b896303f9 0x15c00f801b019d 0x85c21286be8037 0xacc1ba8070803f) (w 0x85c20e888d0dca 0xc143bd4071882a 0x1dee32e8740819f 0x10a435f477f874a))) (q (q (w 0x1dcc4f0478d842e 0xcb435f4773875e 0x1d436f86e30c96 0xe943b986eb042e) (w 0x1ee40498683066e 0x17542fb85930ad2 0x1854310861f0f8e 0x17b4351878d098e)) (q (w 0x1b7c10b84a7096a 0xa3406786f700ea 0x85c1a5864b8dca 0x129c39084fe8ee7) (w 0x278423c86eb042e 0x1bdc37287730746 0x27c43414773819e 0x1bdc3b983370012))))))) (q (q (q (q (q (q (w 0x1ee432586f5019e 0x107426386210b26 0x129c25a86e5051a 0x10bc03a86df042e) (w 0x742004c0cf0dee 0xd220e8c2b30872 0x1b7c35f84a7096a 0x1a8c0e886ef00ea)) (q (w 0x85c37a850f0eea 0x33c37b842f0012 0x1afc3b788a68693 0x1d436f82170e8a) (w 0xd2400481d10dde 0x197418d83d68013 0x9fc3b4884883a3 0xd2603a86df04d2))) (q (q (w 0x192e10b850f06e9 0x1bd43a2c2630ad9 0x2436e864b0ed3 0x1b743a2834a8c97) (w 0x6621a5c2170012 0x7e41024199929a 0x25243e385d50edf 0x7fc1db876e8ee7)) (q (w 0x10d4282876f831a 0x11e43e385d50692 0x142426386f70c2a 0x1bd400f89e10d7e) (w 0x12943bd83a50746 0x19c41b580b50dde 0x1d436f84b50dd6 0xd2c00486dd042e)))) (q (q (q (w 0x51c10f80008f1b 0xcec3c686830f1f 0x2436e864b0696 0xc7c06080008697) (w 0x8840518379028e 0xc6c37b40c180ea 0x1b742da86f50a12 0x10d218dc2170012)) (q (w 0x1bac36683498692 0xe9437a85090dee 0x18543e3865d07ba 0xc6c37784a5116e) (w 0x30434186e5096a 0x85c00486dd0696 0x251a18dc0750dbe 0xa3403a86df0baa))) (q (q (w 0x22da325c6eb076e 0x1cf412e86ef147a 0x1d436f8217096a 0x1bdc21686ee84bb) (w 0x128c2848043116e 0x1d436f8217096a 0x1bd41318a0a8e7b 0x192c30a825d0e7a)) (q (w 0xf4416286eb016a 0x30434186e50636 0x1b7c00486dd0696 0x63c1a4425d80ea) (w 0x1f1c10b85090dee 0x17ec37a873d0c2a 0x30434182c50dd6 0xd2c37280090dba))))) (q (q (q (q (w 0x1bda060c25d0cbe 0x1bd41e983051276 0x30400486dd0bf6 0x10d43bb873c831f) (w 0x1b7c0dd86eb058a 0x1a0c3c386e500ea 0x17ec37a818f066e 0x2436e834b0dca)) (q (w 0x30419c89e1042e 0x2436e87690c46 0xe0c0a380dc8013 0x91c01586a28183) (w 0xae0048241049a 0x9144f083930dc1 0x13ac2f687eb0d46 0x85c2f1850d0dee))) (q (q (w 0x1d1436e80090482 0x9361a184fe831f 0x175428d876f0d7d 0x185413f83230f8e) (w 0x2d406784c70dee 0x1b7418c868306d6 0x7741d386a304a6 0x90403a86df096a)) (q (w 0x85c25186eb0012 0x63c37a802b0dc2 0x1e1c1ba81d08057 0x63c37a82170056) (w 0x15240eb86dc8057 0xac00f86ef00e2 0x1bd4287818f0012 0xaea00fc217031e)))) (q (q (q (w 0x7d4066815905d6 0x904044809101f2 0x29bc065402b80aa 0x15e429880550056) (w 0x128c25a85c50c42 0x94c36e83190d06 0x90400f86e5051a 0x85c03a86df0012)) (q (w 0x29bc2f4402b8dc6 0x171431085310056 0xa3403a86df096a 0x85c251801f0dca) (w 0x1b7412083190d06 0xae35f800904a6 0x1a8c015818f0de9 0x1fa40ac8a628057))) (q (q (w 0x1afc2e286210af2 0x1d436f84b50dba 0x85c25180090482 0x1b942a18683051a) (w 0x97a00fc02b003e 0x1b8410b80750986 0x1bd4004801f136e 0x9fc28040098056)) (q (w 0x1bd42878008803f 0x1a6a004c18f042e 0x39a015c36f06da 0x137c3e282310222) (w 0x1c60e682f1035a 0x1b0203ac3b707b1 0x143434f40918abe 0x6542098762819f)))))) (q (q (q (q (q (w 0x263c549867481cf 0x24ea07cc24909ba 0x70a088c4790686 0x115c1d6418f838e) (w 0x12c4166419588a2 0x1fbc1c785408387 0x29b43ca41d18baa 0x776049859a83af)) (q (w 0xb1a12ec377099d 0x1f2c004425f84fe 0x5bc0ea8514851b 0x177c2988579026e) (w 0x63410281ff03f2 0x106c1dd8365016a 0x7fe3d686fc83f3 0x7fa163c3af10f9))) (q (q (w 0x1ada178c6fd06f6 0x255437c43058812 0x1be218dc703130a 0x1a1410e832394e2) (w 0xdec3fe819a866f 0x89c34286c10e06 0x14e21a1c21d0df2 0xf1c2a04349854e)) (q (w 0x17f42b4856b05aa 0x1be40c9846d0802 0x261402a84bd057e 0x1a141bb86c10e06) (w 0x10641ef835f06fe 0x20dc383837b0dfa 0xcda0c9c3430ade 0x64c0ff832f0ac6)))) (q (q (q (w 0x64e0c984cf0d82 0x7fe3ec876b0781 0xcde2fe856b0a81 0x201a1a1c0ab0ae9) (w 0x2614076434b86ee 0x201c37c82f10596 0x3b63818a2b0d82 0x10dc07687f10d09)) (q (w 0x14c41e680cc81db 0xdbc2a382d50bbe 0x106410e834300aa 0x176c2b385f1057e) (w 0x261437c80ed0e0e 0xbc442d86850d82 0x64c38783bb0a82 0x216c34282f106de))) (q (q (w 0xddc18d40ed8e06 0x1b0442d868501da 0x142c38640ed85e2 0x33409986a50bda) (w 0x1c0c1dd80b511f2 0x12ec197835f06ee 0x154082890f0df2 0x1b042b782270d0a)) (q (w 0xbc40c9870f01da 0xbc612d85e281db 0x3b4385836b0e05 0x74c13780d88637) (w 0xd0e0a3800081b3 0x1ba03dc07f00f5 0x2814361406f8676 0x23409b86ec80ff))))) (q (q (q (q (w 0xbd447c83e5012a 0x8740768725016a 0x109c02a87490446 0xe3e4c2856e86ff) (w 0x1b6451587890e49 0xe4e3c182cb058a 0xf1e1f288f50b2d 0xcec07681f91562)) (q (w 0x10f4395897d0446 0x6340b4841b07be 0x10ec14b8795111a 0x1b643a48677016a) (w 0x13cc51887830186 0x1c920fcc75b06f6 0x1d6c1bd81f912aa 0x1f0a1c9c39303f3))) (q (q (w 0x1e540b4856f11fe 0x1e0c0fc80550726 0xe4e06186d9043a 0x1e0c1dd837f071d) (w 0x13cc513872506de 0x1b640fcc1f90f2a 0x1840e0437f8726 0x135422a84e680c3)) (q (w 0xf2c4ef41c18952 0x11c4fe8232871f 0x13540e9826f0496 0x8ce53c8588808f) (w 0x1c321c9c8b30865 0xcec1a14305860a 0x28d45078906879b 0xf46076870b15ba)))) (q (q (q (w 0x1f41dd80b511ed 0x1d441e9c0930266 0xed441344098d5a 0x104e15f8606876b) (w 0x1a6225dc7410b15 0xa0c1ef850108da 0xedc11b869289bf 0x128c141850309fa)) (q (w 0x1a742d6810e846f 0x14341fb410f846e 0x47608e85b6846f 0x1a341fb810f019d) (w 0x14342d6869e819f 0x43e276899507ee 0x96c34487a5159d 0x1a0421283f7021e))) (q (q (w 0x43c4458696821f 0x15141ab40cf819e 0x13f625681cd021f 0x1a2404284dd0d0a) (w 0x1a4c4dc82bf0776 0xf7c21e868d06be 0x148434f8a2b0d2e 0x874267890f03fe)) (q (w 0x7fe067869b07ee 0x1a6c0ff821d0add 0x60c16440cf819e 0xc521800883ff) (w 0x146e46485f90593 0x162a290c2890d3a 0x150629086970ce2 0x15021aac3550d25))))))))) (q (q (q (q (q (q (q (q (w 0xa2438c45418f4a 0x147e041851e8a87 0xdd42a2c4391515 0x15264de868c8a8f) (w 0x101c15e85430a8e 0x150426386150bee 0x1a7425185210d2e 0x63420f84b50512)) (q (w 0x107c3d284c68a43 0x150625a83f7094e 0x5222a1c8430011 0x273c14d83b500ee) (w 0x130c114825b07ee 0x72c420826903ee 0x232434b85430d12 0x18842c986150bee))) (q (q (w 0x148434284a70a82 0xd7c2a2868c80ef 0x131c41e8697057a 0x159c30a88c9080e) (w 0xfdc03b85990f8e 0x129c0c6841f096a 0x26203bc5210d0a 0x2200bc0170106)) (q (w 0x1a74342808384a2 0x5642f785488133 0x8142038355106a 0x107c25a87c70bee) (w 0x26434281cb031a 0x220a4c0770a42 0x5242c482bd8fca 0x26434284a70396)))) (q (q (q (w 0x11ca0a4c52100ee 0x1dc0a486970132 0x1df203bc5210d0a 0xb0204cc4c706d6) (w 0x1f9a00cc2770032 0x1f1c2fb88c915c2 0x26457186148293 0x107c25a849f07be)) (q (w 0x3140d042c1831a 0x18541648098818b 0xb0416e85f90bee 0x1dc251841f096a) (w 0x81424a84c68583 0x167425a80b506d6 0xb262fb86150bfe 0xf9c00c43558efa))) (q (q (w 0x101c01b80b5076b 0x2b43f38a6705ba 0x18843e385f70af2 0x63420f84b50c2a) (w 0x15063de87ae8a43 0x1a451e854395ba 0x107c25a85211586 0x12941aa87f88a43)) (q (w 0x63420f84b5098e 0x63420f814886ab 0x1134146414980ee 0x1df425287830d6e) (w 0x1dc290835506d6 0x5260a486150582 0x17dc30e87f9098d 0x107c25a85710a5a))))) (q (q (q (q (w 0x1e0c18b8148851b 0x15e401b80188583 0x162a00cc41f031a 0x621aac35f0a8a) (w 0x299c16e840707ce 0x1f1c2fb80ad0fce 0x107c25a86150c42 0xd5200cc077031a)) (q (w 0x128c00c84c7111a 0x52420f84b50582 0x1f9c3fc88528033 0x12d405a836b0592) (w 0xed2160c18d083e 0x299c16e8407006e 0x1f1c2fb80ad0fce 0x63420f84b50c2a))) (q (q (w 0xb0400c8371051a 0x249c51f40ad80ee 0x129c1f485b50dfa 0x2b0c28789430f06) (w 0x641b8828d015a 0x12d403b81490582 0xc4c51f4019883e 0xb7c1db82cd0eb6)) (q (w 0x1de20f87a30f06 0xedc37e82cd0e05 0xf444938a09147e 0x12d403b85b50e1e) (w 0x1de25284a7031a 0x9a403b85430f29 0x17f42ce856b1082 0x12943fc850d0bfe)))) (q (q (q (w 0x12d428784c7092a 0xa6a03bc28d083e 0x98c11080ad827a 0x17dc4c582690032) (w 0x1dc30a87c7083e 0x107c457819c8293 0x524383828d031a 0x1dc30a85f71192)) (q (w 0x52428787948293 0x1dc30a85f71192 0x232438b870c8293 0xb0603b86150bee) (w 0x26742a68a610c1d 0x52400c82c10442 0xcb438142c18a1e 0xb2451f86fc8593))) (q (q (w 0x15a42ea8263124e 0x12d44648a670c3e 0x107c0c687e7006e 0x1dc30a85f70f8e) (w 0xc4c0a442c98292 0xcb451f875a859b 0x175416482cd0f06 0x12d4533861f0ad2)) (q (w 0x107c0c687e7006e 0x1dc30a85f70f8e 0xaf4160850f0292 0x107c3fc86210b26) (w 0x18542fb82dd093e 0x594160403780ee 0x67401b80090482 0xde20f818d051a)))))) (q (q (q (q (q (w 0x139203bc2210cc1 0x4f61108263027a 0x15b422687cb0ef9 0x29120a4c4eb0a9a) (w 0x1c0c0a4824108e6 0x1d443c18785027a 0xd8c28784c50a1a 0xde00c803706da)) (q (w 0x1fec021413d87ee 0x1c0c37e8149857e 0xd9c14681a0857b 0x1d4c3ad8159008a) (w 0x107c051867103e6 0x641108783031a 0x1143a942c1806e 0x17fc2bc81a10146))) (q (q (w 0xb043ca88c902d2 0x63420f82210012 0x17fa160c0370032 0xb26464816d157e) (w 0xcec1648a410f29 0x1c340a4875b0706 0x4f43c182c1146a 0x640c6841f096a)) (q (w 0x229209ec88d006e 0x5ac28f42c1883e 0x5ae0e581e10f72 0xb0609e82c10011) (w 0x1394166c7ed01d1 0x14241e281470442 0xb760fb85710c2a 0xefc241866f0519)))) (q (q (q (w 0x14243c280e9059a 0x51c110822f00f2 0x1f1c2fb898b04d2 0x63400c803705ba) (w 0x146c3be428d883e 0xb0409e8703051a 0x1d541af806e851b 0x290c2638509078a)) (q (w 0x17e42fb80030c2a 0x634251814903ee 0x51c00484b5083e 0x1e5a166c0370032) (w 0x1d541c1806f0a12 0xa340a482cd1192 0x107c0c6813d0946 0xdc00c8147096a))) (q (q (w 0x52403b80188293 0xa3439982bc851b 0x63420f84b50292 0x128c44680370032) (w 0x78200cc2c1027a 0xde0e5816b02ba 0x4f633f80b50d61 0x1e0a0a4c31b0d09)) (q (w 0x290c3be416b86ce 0xd8c38d41e18f06 0xaf61b18750851b 0x972160c0551289) (w 0x177c1ad42cd8a16 0x76c071808b010e 0xb763bb8042810f 0xb7e2c487c70dcd))))) (q (q (q (q (w 0x7140c5818f0391 0x1440d2418f8bee 0x4144c28784838b 0x1d6a0e4c69f0e4e) (w 0x19fa18dc783130a 0x1a72196c6ad0c82 0x1df218dc7250636 0x12d45504355930a)) (q (w 0x155409b832886b7 0x2342c485910f8e 0x5b417a81bd012a 0x10dc53f88fa811b) (w 0x28ac39381111456 0x15ac303867c8223 0x27142fe844f0ad2 0xafc1ef807d0802))) (q (q (w 0x27ac22a86de85eb 0x7c39a8a9f048e 0x62c15282f508da 0xf7c15f87c30b7a) (w 0x1a1c38a855900fe 0x12ac42d896b0336 0x1b0c0b686530e26 0x1a1c38a871b06de)) (q (w 0x1c7c393885b12d6 0x7344f5401f8222 0x2400284550e72 0xdbc02a88450d7a) (w 0x160b6860b043a 0x87400287cf0d3d 0xe3410e856f0eba 0x1610e86db0f2e)))) (q (q (q (w 0x1403fc21d0ef1 0x1a02002c111003e 0xd5434b401f90b6 0x156455141118e3e) (w 0x20cc492419b8596 0x2d41b4819b04d2 0x15641ef82bf00fa 0x10c4367801f0596)) (q (w 0x1b0a0cdc2cb058a 0x13220cdc19b00fe 0x744228812d0262 0x2a7c2c489eb10ba) (w 0x1f406d859b049e 0x16f415287c30316 0x109c256836900aa 0x74615f816d07be))) (q (q (w 0x22123c90d0b1d 0x194c389802903a2 0x32c03d853883a3 0x21742c885550ad2) (w 0x1c4c0e8824103be 0xa9c3e1818b030e 0x12b41b480550b7a 0xafc0b683df084e)) (q (w 0x2a7c22a89ea83a3 0x9940c882410e4a 0x24c35380290dbe 0x10c438d868703a2) (w 0x87416582c50336 0x28842e542a7844e 0xcb43d485ed0322 0x2d40c8c0930ae6))))))) (q (q (q (q (q (q (w 0x89c10e816d041e 0x10c415389e70b5e 0xbd60cd82cb058a 0x63417a868f0d25) (w 0x109c0b68227054e 0xb2c162819b0862 0x109c0b6868e854f 0x64410742f5831a)) (q (w 0x279c17a885b0d26 0x66c218816d03ee 0xcb20c8c2cb058a 0xc6c0e885ed0126) (w 0x97403f80050e36 0x10c427984c30186 0xa9c16582c50336 0x1fc343419b8322))) (q (q (w 0x1fe42d819b0322 0x14040c8c4810999 0x444369419b8376 0xc6c452800483a3) (w 0xa9e27984c3077e 0xa9c282847f1351 0x10dc45d82cb0842 0x10dc45d8a7e854f)) (q (w 0x7442a682a71232 0x2414a88bb081a 0x1fc165829100f2 0x1fe0cd8227043a) (w 0x1fc0c982230321 0x6460dd850080ff 0x1e2c0c9407f80fe 0x74611382230d1a)))) (q (q (q (w 0x1cd43ad87a90379 0x36c3f5859702ca 0x88c14a81d10326 0x1d4438a818d0336) (w 0x1fc26186c90eda 0x243c004811508f2 0x1fe4b581910902 0xe5a06dc4550011)) (q (w 0x10844ab41918672 0x66e08887548327 0x2d40c682df0b95 0x74638a87550ea2) (w 0x2b2094c2bf0251 0x722056c25701a2 0x1d7436d885b010a 0x93c422422780fe))) (q (q (w 0x1540b4822701da 0xd7c00486bd0eba 0x17b43cb896b0db6 0x1e8c41b84cd099e) (w 0x89e42d807f0d3e 0xa56099824f0755 0x1f40e684dd021d 0xa9e15f83df095a)) (q (w 0xeec15389b903c9 0x17b414a832d0d62 0xdbc16583e906fe 0x216c2b7800902da) (w 0x54c08f41e5844e 0x16a40f8802f02fe 0xa2418d402f84ae 0x15bc07682cb10b6))))) (q (q (q (q (w 0x181c1a4411f83ca 0x48c2fe856905a6 0x23f40a581830be2 0x109c02a836f07fe) (w 0xeec15f8271057e 0x47c04287490f06 0x216c261802f0e6a 0x3b41b783e9044e)) (q (w 0x47e07881e50ade 0x48e18d83250d75 0x98c40280850659 0x3b42b7811f0246) (w 0xfa442d82cb03ca 0x17b41c686ac823f 0xfa4004822706fe 0x5a41454123823e))) (q (q (w 0x21438a41538836 0x1d6c017873502a6 0x48c07884cd087a 0x216c26180090ade) (w 0xbe08f83e9044e 0x15c0c785b105a1 0xfc439a80b308ae 0x1444dc80111212)) (q (w 0x155429687bf009a 0x16442c7884503a2 0x130c2cd824f0b12 0xf7c256816d07d2) (w 0x1d441b286590836 0x17b435640118126 0x216c3ad80090022 0xbc09d80ed023e)))) (q (q (q (w 0x461c6856f00fe 0x3b425680cf0bc1 0xe3433287350512 0x17b42b7800902d2) (w 0x216c26180110d3a 0x7e00f8011844e 0x13aa017c0110db1 0x1f84076826314a6)) (q (w 0x3b2026c5ed0d42 0x272440f86a10fc2 0x14c402683af08ce 0xd9405a85250bbe) (w 0x207c27e80ec809b 0xeec26e84b707be 0x44a028c365057e 0x12b404981730252))) (q (q (w 0xd3414c800901da 0x17b439a86a100a2 0x13436189551372 0x216c26186c9057e) (w 0x1b3c1dd83650ade 0x4400f802f071a 0x20dc3694011844e 0xbe0b28294803f)) (q (w 0x24275826301da 0x20dc34b81d70eaa 0x4400f885b0f7a 0x10dc0cd404d86f6) (w 0x134269872b12aa 0x442b7885b003e 0x7c41b8794803f 0x4626783770022)))))) (q (q (q (q (q (w 0x1fc3ae801f859a 0x136c2e8404d871a 0x1af439a89a7073a 0x3b400483250232) (w 0x1b6c4c281c9000a 0x1e142b784cd07be 0x1a7c02680110986 0x1fc41b879710b6)) (q (w 0x100a002c01f04ba 0x216c34140118702 0x3b41fb869d04a2 0x7e002885b0446) (w 0x1a7400f80db13d5 0x1a1c0e5868107ee 0x1411180ed043a 0x7e42d8377065e))) (q (q (w 0xddc00f88070d2d 0x62c09c401f90b6 0x4642d8010809b 0x442028c31b0db1) (w 0x15e12881d11486 0x290c3aa820f0e3d 0x2182042c7bf0a5a 0x1b0c1b482bf0466)) (q (w 0xd5a06dc6c90d9e 0x64c1b482bf09ea 0x25141ef85f70e36 0x4440e485eb0bb6) (w 0x74402b808500aa 0x1fc265843d01b6 0x2ac403e801f10b6 0xd2c44b825109c2)))) (q (q (q (w 0x3b202bc005043a 0x1b5400280570446 0x1b6c4c2875c80af 0x27cc35b40858e4e) (w 0x1410e801f130a 0x93c2f6832c81b7 0x3b400f80db03a2 0x15c028834b0446)) (q (w 0x216c002821d0daa 0x24c56c873481b7 0xe9435081ef049e 0x1b0c25680b50bda) (w 0x14404280db0da6 0x7c42d807f0986 0x88c076821d00ae 0x14636a834b000a))) (q (q (w 0xbc40fd40578d9e 0x1f1c00181e10f0a 0x63410785710ae6 0x7c42d807f0396) (w 0x88c076889700fa 0x14436a834b000a 0x1410e871b00ae 0x7e028875100a2)) (q (w 0x7c21e888d0021 0x1a82008c0090daa 0x88c07683d30bda 0xdbc361807f0db6) (w 0x1b3c34080110d92 0x144b5885b043a 0x1fc36d801110ce 0x2a7c44f8028803f))))) (q (q (q (q (w 0x106c1e340518396 0xf7c0c686e9111a 0x7c21e837b052e 0x1411180ed095a) (w 0x154213834080af 0x1ab416280db820a 0x189409e8057065a 0x3b433f86a70d6a)) (q (w 0x1410e801f0446 0x142c34e411190b6 0x155c3a8411f8d3e 0x8b42c885550fc2) (w 0x11b40ff41238126 0x41431984fb0c26 0x162426e826f0f8e 0x93c1e4873504ea))) (q (q (w 0x47c1dd80090cca 0x18fc34586930d1a 0x12b40b681230d3e 0x4442d807f0986) (w 0x72c162801f00fa 0x416002822301da 0x1d54091c02f0011 0x3b400881050d2e)) (q (w 0x216c002801f0446 0x1a1c0918714820b 0x3b400881050253 0x1410e801f0446) (w 0x202c374410590b6 0x41209cc0b50fc2 0xc6a082c11112d6 0x27440fd86650a16)))) (q (q (q (w 0x1a340e5807d031a 0x183408f41118d26 0x4403f869f0222 0x7c11180ed043a) (w 0x1442d843b058a 0xbc204875c8223 0x1fc205835f0012 0x7c11180ed0022)) (q (w 0x41408880050876 0x4e409187508277 0x3b400881110276 0x1421d801f0446) (w 0x8740088129020a 0x10ec00f822301da 0x446082800510b6 0xb14088832d0c35))) (q (q (w 0x87442d81050876 0x42082c01f000a 0xc6c30d41118a16 0x257400f821d0222) (w 0x216c21d82c5020a 0xb7c3ff4129800a 0x84c004818302ca 0x1e143d180b5010a)) (q (w 0x14400f807f0252 0x87411180ed01e2 0xb14082895d086e 0x1fc08f80050876) (w 0x216c082895d0022 0x2140818726810b 0x414008807f12ba 0xdfa042c005043a)))))))) (q (q (q (q (q (q (w 0xa436f82650a16 0x40e07886870e4e 0x7c00881f90d39 0x216c002821d010a) (w 0x4428581050bda 0x41442d862e823f 0x1d6c18d80da8253 0x1e0c05a8057058a)) (q (w 0x216c008821d0206 0x2140eb816d00fe 0x88c076810501e2 0x444094801f000a) (w 0x15c1d98aaa80af 0x9e202bc105023e 0x624492812f026e 0xf9404687c70aaa))) (q (q (w 0x109c02a85890b22 0x2d4305875d0b96 0x1e8c3cb896b06ca 0x1d2c34f85ed0f0a) (w 0x21408180570cf6 0x3b403e801f020a 0x216c03f8223043a 0x1e82002c011000a)) (q (w 0x10aa008c00510de 0x170c4e9888d08ca 0xcec21c82b31482 0x5cc004401f86ea) (w 0x1b441a9405790ba 0x11402b80890126 0xdd419d801105c6 0x2a02bc01f0f2e)))) (q (q (q (w 0x1b6a03fc3cb01ce 0x2b2403f8727114e 0x143d08057056a 0x15e00f87970022) (w 0xa8c157816d0db5 0x129c03e888d05b6 0xcec00880050f42 0x15c00f879706ea)) (q (w 0x164c001802080af 0x1b6c310861702da 0x1f433d8415098e 0xb2c00287a1094e) (w 0x4400f879700ae 0x96c22684f080af 0x1bc439c8a990f46 0xf6211803d02e6))) (q (q (w 0x1fe3cb8465149d 0x2161fa83cb1165 0x1d740088ac70db5 0x1e2046c00900ae) (w 0x51412c810901d6 0x22404986bd074e 0xec36d408d811a 0x1d7400287a10e72)) (q (w 0x15e02b8009011a 0x1e5c0b68ac100d1 0x17b435e80930c92 0x1e8403e850f0f46) (w 0x15e36d8057000a 0x1af2046c50f0f41 0x182c3d185ed0c12 0x1d7202bc0570482))))) (q (q (q (q (w 0x2d406680550eea 0x1884298878506d6 0x1e842f687a30cb6 0x1c9a06dc6db000a) (w 0x15c38780db064a 0x1d7402a883e81b7 0xa8404588468207 0x1e141b5894d0036)) (q (w 0x24141f782e50b62 0x19ec21281690366 0xe6c03f81058e96 0x128c22684e7073e) (w 0x14c406d86bd04aa 0x188430b86290006 0x19543d180090cb6 0x1fe00287a10db6))) (q (q (w 0x1c9c02c82b90c31 0x3340448785016a 0x20bc088c055108e 0x14c4061801f0eba) (w 0x1c3c36d865b0c42 0x1fc00287a100ae 0x47e32a87a309b6 0x139c1cf839b0209)) (q (w 0x136c08f879708aa 0x36c35e82550946 0xc31085310012 0x1e8c32d86170c52) (w 0x1b6c00287a10caa 0x7c088875c823f 0x139c1cf81050f2e 0x36c35e82550946)))) (q (q (q (w 0x185c31480030a62 0x196c00486210022 0x143d086550f46 0x1fc02b870f0db6) (w 0x237c04585c680ff 0x1d742148055108e 0x114c082c797003e 0x19ec03f845508b2)) (q (w 0x444a685790e96 0x47c39c81190e4e 0x196c31085310012 0x36c35e86550f46) (w 0x1e8402b870f0db6 0x7c081407f800a 0x139c22a87970207 0x954251807f0736))) (q (q (w 0x18a429880db0d7a 0x46439380110c2e 0x24310811f0e72 0x1e8432a87a30cb6) (w 0x15c38786db000a 0x115422c810480ff 0x25342bc874b0cf6 0x1ce408c87270022)) (q (w 0x18842988009023e 0x1b6c06d86bd0cb6 0x143d080570e1e 0x1e8c03f84d709b2) (w 0x14c408140db8caa 0x1ce408c87270022 0x1e8c32d8621023e 0x1b6c00287a10caa)))))) (q (q (q (w 0x2412008c0570e1e 0x36c0088797084a 0x185c001807f0936 0x19543d184a30cb6) (w 0x1b6c00287a10012 0xbac14c87268023 0x211c15d80cd0112 0x10940e2874b00aa)) (q (w 0x1eba03fc6db02d2 0x184417e89d308be 0x19ec3c282c30772 0x1e8400883710e96) (w 0x1fc02b870f000a 0x17542988579129a 0x125c26386150c42 0x6cc48283ef02be))) (q (q (w 0x157c0b48425094a 0x1e8c2f686bd06e2 0x143d08011011a 0x23602b870f0db6) (w 0x185c06dc86900d1 0x1b6c008808d0006 0x2132046c0050f42 0x40e36d80690532)) (w 0x16841cc83b90559 0x32200dc01b0c22 0x41605780c98116 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,999917878492004448),(1,3416421),(2,249),(3,129757741654118),(4,44),(5,1327236),(7,93091900318792670742028313),(8,1143983581027368985),(10,66526963769384),(11,28319894894206185061824719219466296211005377781766),(12,544996034964021289),(13,2157963252097429324064116915072944234765721407832593661956),(14,17113595967),(15,1144040212923400288),(16,59156893081820205970794789122416607238),(17,7969894260935352385689),(19,1026932878649893001),(20,103366307266588),(21,1116976276981882953),(22,125357748953229),(23,29319144589005041095122969),(25,299603554617118000623965732889),(26,54503702640835042062978554688285376516),(27,28320028698679370493232678304507892700293030412294),(28,163424709428498568361369796612),(29,36572699533718812222627865),(30,345747822587028746251041230728857725018137),(31,11363433064927097757716),(32,3501389870579092293152167917558535875079487492),(33,13872496542763081982025),(35,38388006724525521289560086),(36,13171497719174300844068),(38,2089325886056593492402328156897286),(40,100059115315228),(43,1143983578141687833),(44,100617461989524),(45,10201669764),(46,13423124617),(47,299614134304675797248877436973),(48,28685314917280137675790937545422346363087966412806),(50,2150098843905578934555441568522246),(52,113643491687321268010688537),(53,846777895754064009),(54,427415755685924351888863206407067406483460),(55,1148536665725468768),(56,3501362647989698050778189707964489325845987332),(57,38085258972452033805811718),(58,990906277969002591),(59,15369412761),(60,158),(61,99135754527523827993550865),(62,974901),(63,221519075251965325905725824808251680761895219854778372),(64,129660873150806792396218376),(65,8389107765),(66,1076490068884758630),(67,2393542236974530723470984396062739),(70,76771438611479815514226713),(72,445694988133740887710345101357),(76,930999822778967554959495430169),(79,9297974253752878801020),(80,1134996176808091772),(82,1058473471150522470),(86,102816686710937),(88,11437512782895235981337),(92,35892888245746859993976211685775818788),(93,6288235307460345269194200354848786),(95,10604445847),(96,7416419864085248671840),(98,732891938611960216696983330839),(100,84628054144112147782877203),(103,139100503080984),(104,1564859),(105,60453338465720667601051796),(106,65289373677479522341126276),(108,11585127268431583174698),(109,931007680981275993338301194265),(115,130854165962854),(116,140203705999456),(118,16711581748),(122,136351522463861),(123,170159130148033020384540397581077353627677),(124,3501389877225516240667385718849260093448437764),(125,693274532771876569179268227080),(126,7261835529744121383076156460572708),(129,62478868160382742783310361402423386137),(130,84628054391811776824156179),(133,15638241382),(135,2474746160557239895515883312300082),(137,93091568020693064557502484),(138,17114718310),(139,104466222612631),(140,12550856885),(141,120960776274016),(142,57430913249740346625294439),(145,3578997142212260896793),(154,22972247214591635689095172),(158,702645108444725271),(159,10805829728),(161,88521223381088),(162,10805813344),(163,10805780576),(164,98966247776308),(166,1333122667058061320),(167,1072085694880660881898079551523),(168,11208532071),(171,1058448727910678691),(173,15237474508084322050083),(175,107598678076773038303813667),(177,1022569000003632902621381337123),(179,10920940890739064381445),(181,1134975283939188809),(183,89464348029135995418124293),(189,12282175639),(190,15302295717),(192,103366643867802),(194,34437948204259165061318805912681984205672243331078),(200,118761014427744),(201,886400735498758529248056123433),(202,14499631789826468495405),(203,12215181474),(204,381130873798179934303072853734262124519444),(215,140204712640699),(216,886400735277397584968231051287),(217,107598678072269438676475945),(219,12617965721),(221,2089151),(222,1387177408666705956),(224,114852638899389978756218925),(225,12618117938603402911817),(226,10920940888539705581585),(234,14499438109751106387972),(238,11363649242107526488089),(239,1387141674136010772),(243,16980074605),(244,136345952133193),(254,13134626772667739963428),(257,51509978324425546537373823031492870148),(259,1564855),(260,130857454600294),(261,1148547662720974950),(263,89464311009554755215458329),(264,828762947891486873),(267,983084),(268,140200484462694),(271,1004421476307378272),(274,136901345615968),(279,104466222612576),(283,16979583097),(285,16980025497),(286,107598382910851808959569961),(291,1391669462213885960),(294,17114710113),(303,140200350539932),(309,130857454321766),(312,314467903286725916983684456495),(314,1416255228240521081060069900640596089167446022),(315,10920936402532599906329),(317,37783396438949290068844589),(318,309516445619311716127276900393),(324,2072757),(326,819721659145199670),(327,999913477223743581),(329,12215214247),(331,16711753830),(336,30529029805961730265759748),(341,1459221259950268420),(343,299617157098849209479720370212),(344,15637995622),(349,89464975092333711976595481),(350,900786452437868616),(352,2353014551736796622497457537097753),(353,3813588059175486950821526881412918122066788356),(354,1638599),(355,2072781),(356,4058747622506749141033),(359,812120101274010199155186147398),(360,1783450743219552262),(363,299612622593814306417486962729),(366,36574286151886228425203737),(371,206718655995932),(372,130855172620390),(374,1765436344710070278),(377,2251609940124593074092594436579367),(380,107599010095646715792498733),(381,1026930674324283433),(385,1117018613817319544),(386,98964368785460),(387,8052879218775196961843489800429574),(390,15638012006),(391,139103792046285),(392,837725059920863261),(393,15906676860),(395,16980418656),(396,12617949337),(398,1805968741356404742),(399,828746454143238240),(400,16040689766),(401,55012766084243060171284505),(402,12282405021),(403,16980476091),(406,60453006298219400678154268),(408,36573806527533112722120745),(409,1513262256791060496),(410,114912724066400),(411,13245226167368030019657),(413,14027399264),(414,114912656949345),(417,999917878491947104),(423,8560320693825260920996),(429,2454458795566284658305981558964249),(430,299617157098745611293919879193),(432,1499289),(442,14564270176),(444,14563876960),(449,119310501748832),(450,1053963821054165046),(452,113643491687329514750812185),(453,103367511427536988922372166),(455,1117024112918593638),(457,139103926263910),(464,32040076413534073833144348),(465,14832738400),(466,16980353120),(467,14832345184),(468,1117020815994978407),(470,1769972933713297474),(472,128657692524572),(478,1032479775680835256241600561188),(479,140202699120736),(480,14966571105),(481,17047478430),(482,113648398809488996678180905),(484,11363649242107862163485),(485,16040943718),(486,999917878022185056),(487,113643491687329514616717353),(490,999920078052524128),(491,999920078052130912),(492,999920077515260000),(493,1387164214527172653),(494,990910679237263456),(503,13134568226422339960868),(505,10921215660898096848934),(507,2072672),(510,140203773485158),(519,109959283810407),(520,1071984266945257574),(521,6652887872659338177943479205044241),(534,140203102093414),(535,2089062),(537,139103590449254),(538,17114316902),(543,129757741351014),(545,14056905430107817541668),(548,129208186880102),(557,122060556337248),(564,1144053409479696510),(565,1396185707433091110),(568,84628054391807927929430024),(569,33249260523578037876727849),(570,1387177408666705940),(571,15237474527328661594185),(573,129205905178726),(574,11476983911),(578,124825944770731003712446486),(583,1139541563179376841),(590,37178453918299658996064292),(592,2474746160557239697332207651946531),(605,8117288051943586660441),(612,262470491963644309505084358662),(616,140200082071702),(623,5172467571559914404705278548959305),(625,972877036053012630),(631,139103590490214),(643,16711606368),(649,2454438987618961664459116862799897),(650,14462819345579271913478),(651,14499438098204019703812),(652,299617157098853705929367797796),(654,14647012050793696116740),(657,14610105065593773359110),(659,15089733908562725355524),(660,3449141),(661,20771378191898561837303293966025039908),(662,3481897),(663,3514653),(664,3547417),(665,16712007881),(667,29017208385589903601303558),(669,15384809751750262292499),(670,262473817026188621641226010630),(671,15827531609519291531283),(672,16980025444),(680,123615100264523036400721926),(682,3514649),(685,828762947690102886),(686,139104865853560),(687,36573991003988746660323369),(688,626464154598965399439003762729),(690,119307280294009),(692,3514697),(700,3547433),(701,1116992224263053432),(702,3449189),(703,90673421238057828436123665),(705,102816686727318),(706,3547437),(707,3416379),(709,109961364316249),(710,11437512782895236112425),(713,3547445),(714,129208187396198),(717,11363649242107526488084),(718,3547447),(719,3383611),(723,3547451),(725,484581366410975943123347069784183116185604),(726,17114685623),(730,16980418741),(732,11437553339481406758953),(735,15369412773),(736,140204712616092),(738,113643491687329513744179241),(739,262470491963644302907209203716),(740,15938450802129624555590),(741,11363649245956488470569),(742,1117002665797935145),(743,15053106174029839482925),(744,2535603288355037357259617449910313),(746,3383639),(748,12617998490),(750,139648849444990),(753,16980082784),(754,129208187142246),(755,3514721),(756,84628054184644544429211665),(758,2072733),(763,3383655),(765,16980025440),(768,16711589984),(769,7221300425027028199148617258672164),(771,812120101421584147896101838865),(773,1143983582973763637),(775,138549337817212),(776,32039854976034099578814468),(777,1396149973036736550),(788,3416445),(789,55617303037778584380014728),(794,8052879221495280024446808461721604),(802,13873095527012557070377),(804,76776124629423841647861785),(806,17114120294),(808,140201021456486),(811,16980345036),(813,13873095526462532165657),(814,1319008),(817,9371918881323912249440),(819,1143983582705557577),(820,129758144053350),(822,972887482957037721),(823,999913477223743577),(824,125907571744864),(826,2150123604822501335320604474130436),(828,309516143387856812470385877033),(840,93091568002678666652000276),(842,513181702691900304932785665828409672278052),(844,299617157098880735777294835785),(855,128656551936028),(857,299612925305010659529708707885),(859,16980476000),(869,114852565071885135562367021),(870,15237474523479364001817),(884,11437445226701668032534),(889,120959769190496),(895,309516143387771241327747211289),(896,1139539913710534820),(898,139104127254568),(900,101716972601368),(910,15906717917),(912,8227792856207959187529),(919,1071986469257158752),(922,12483231802),(927,104465887043750),(928,120959769247840),(934,299608088568588428247082311721),(935,11400659858483430514741),(937,828746454008922208),(939,8322285654),(943,2150123604822501389363800002658310),(944,8560262142083443769477),(945,130855306838118),(946,1139547060871864440),(947,1135043454063018081),(950,1917132),(952,138546586067030),(953,68623849746140586065909826145759731734),(954,13490167904),(957,14765596768),(959,16980189280),(967,972891880869273696),(980,3416373),(981,3088693),(983,16980476085),(986,16980418780),(987,299612925305010656780795355165),(988,11363716799950899027988),(990,16980484196),(991,3481957),(995,3383607),(998,3088695),(1002,3121461),(1010,93091568025196665124528169),(1019,16980082797),(1023,11363757328498919055396),(1037,88520954478632),(1038,990910678432129177),(1039,16980345013),(1040,15237474524030059462678),(1041,129757943210185),(1042,1134992876528148508),(1046,139104864895072),(1047,9371846792941266739289),(1050,36573843362459620236214308),(1052,89464311009554755215458312),(1053,10920936417926702243876),(1054,113643491624268672593748021),(1056,11437445230550093021225),(1057,11363716799401008930857),(1059,84628054328766330044620820),(1067,14966800539),(1069,2039961),(1070,217895582757038166813528195080),(1072,11363757329598632009764),(1076,139646433435767),(1078,1143983582705623129),(1082,35062833729470457977315364),(1090,84628054391824420939399176),(1094,1630311),(1097,93091568025197764837482537),(1098,7379517368187006689334),(1099,125347882704933),(1100,2535588435190407518493646237638692),(1101,11437841569857289994281),(1106,37782769249625495042367529),(1107,36573732681995178113146921),(1109,12214804599),(1110,11437445230550093045801),(1111,125347882672165),(1117,17114685630),(1122,93696104843578564000661529),(1125,2548021),(1130,15975335271530030768136),(1134,10920927395333613625352),(1136,12618036870511575359561),(1140,591770401612141241859758727209),(1142,124825391170226766234288163),(1149,128656552149046),(1150,101167352037528),(1153,8782738975630664750657032794873864),(1154,881448370804924729788666847273),(1155,128656552132660),(1156,13134568225872584024105),(1161,693303852728149318016837033992),(1162,1135006070667681844),(1164,15705145384),(1166,103366375415972),(1168,1139541008322428956),(1169,1116958684258836505),(1173,138554170245244),(1174,140200014946470),(1175,107598678076774687773073476),(1180,819684822552518693),(1182,11363739317399145652249),(1184,107599010086637867270250537),(1185,10920936402533539455001),(1186,2353014551736796622497457537097736),(1190,84628054184646193965113349),(1192,16711876789),(1206,10920940895137379459080),(1209,17114669239),(1210,906261573916629308199628251172),(1212,15237474524030059487254),(1213,982944339723124794798035222532),(1218,3800421132487614603289),(1219,2454463750953957205017653802631204),(1223,777463219196379063835288641562),(1228,1144053409479491710),(1230,1031427681110368419),(1232,15571132617),(1233,16912957498),(1238,309521885859327508242703425577),(1247,10920927395333613625369),(1255,139103993372860),(1257,139653681873022),(1258,15237582625815017250869),(1263,136355146989688),(1266,1067482317055287450),(1268,104465886814358),(1269,32644797613770723155132457),(1274,139100838871094),(1275,1067482317055295675),(1277,31133566376635756515336233),(1283,93998483759847569669636138),(1290,1294473),(1292,113945095817803035383988232),(1295,1144053409278304382),(1300,11363716799950764580883),(1303,2072813),(1306,138550545686645),(1309,136355348521080),(1310,138553766912117),(1311,15839568073),(1313,13134644787066249257001),(1315,1876169),(1317,1031445275443667077),(1324,139100838854708),(1325,138555109056565),(1329,10921017467325892558873),(1332,136346489118793),(1333,139104865452152),(1337,2072764),(1343,128658431582413),(1351,1116958681976741911),(1353,94905362591999278646140963),(1356,299614134341569300789794873380),(1359,102266795630643),(1364,124825391300854247319855129),(1365,16980344876),(1366,103371385505016089722675270),(1368,138553766879285),(1374,113643491687329514818035785),(1375,15975344294123119386660),(1377,113643491687329514818117657),(1390,125356406153333),(1391,93094151118840774288384036),(1392,1026875694313054231),(1397,2072796)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2446910 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ac1f183b90585 0x71400d81fd07e2 0x21a43c281050af2 0x187c2ea80030bce) (w 0x40c30a86210c2e 0x1094252874b0cf6 0x1b6c1b8894d02d2 0xee42ea82c28037)) (q (w 0x4d42e38615055e 0xdc42598105098e 0x17740a58785094a 0x1d2c33d801b0152) (w 0x114422b8169084a 0x1af40088371129a 0x23422a87a30bda 0x1e8402b870f0db6))) (q (q (w 0x1874081401b800a 0x211c03f80890a5a 0x1c3c36d894d0036 0x1e84008837100ae) (w 0x1e8c2f686bd000a 0x36a00dc08d08aa 0x1b6c00d85550c3e 0x6e00287a10022)) (q (w 0x143d086490db5 0x1d7200dc01b0f2e 0x10fc003815914c6 0x42003c0050f42) (w 0x1e8400d87a30a1e 0x5dc2ee4011800a 0x4600880088037 0x1d74120803d0e1d)))) (q (q (q (w 0x178c25d881f0f2e 0xe9400483170e82 0x4ac00287a10186 0x442f686bd0266) (w 0x18842bc8006807b 0x1e8c00287a10cb6 0x6a003c45d007a 0x854481401b82f2)) (q (w 0x1b6c0d180390e4e 0x274a01cc74b0af2 0x2614085800714fe 0x7c3ae86db0f0a) (w 0x240b28a62800f 0x1c39383250e1e 0x1e8c32d86210af2 0x1e8400f875d007a))) (q (q (w 0x22c2384007800a 0x240b3803880af 0x15c098812d0af2 0x10a43c280070d7a) (w 0x196c31085310022 0x1d7402a803d0f46 0x143d0801f105e 0xfc004401f8186)) (q (w 0x1af400f870f0126 0x196c3108593000e 0xf43d180050f42 0x237400440078db6) (w 0x4ac3a0875d00aa 0x196c31085790f2e 0xf43d180070db6 0x4600287a10022))))) (q (q (q (q (w 0x5a422a82550779 0xe9c35e8009003f 0x196c30b8797084a 0xf43d180070db6) (w 0x441ca80050f42 0x1e8401e87a30a1e 0x11943574007800a 0x5740e788348023)) (q (w 0xe8418082ce8073 0x63400b403d8716 0x16fc02c40178f72 0x23653f86ae80ff) (w 0x18543e3813d0dd1 0x2a600286b905ce 0x1a8406dc4a71085 0x16d419386a50d52))) (q (q (w 0x18842c980091242 0xfa400286b905ce 0x20c01c80168207 0x19fc03b86a10d4a) (w 0xd9c216841d05ba 0x22ac35882c50d5a 0x11742d68a3f0d4e 0x18543e386ab0c86)) (q (w 0xb9c31085790b26 0x1aec28486bd0946 0x5e00286b90206 0x2402880830fc9) (w 0x18842c980770d4a 0x40c35d84a305ce 0xe600286b903ee 0x2a435286710659)))) (q (q (q (w 0x143c0fb820b0072 0x40c35d85090d7a 0x1aa201cc0050d72 0x1a94004884304be) (w 0x1a9c141822f042a 0xb9c31085930072 0x142435e850f0946 0x1435c81030d76)) (q (w 0x4600b80108073 0xe600880390d41 0x82c00c846d01d1 0x142435e850f0d4e) (w 0x1435c81030d76 0x4635080390022 0x5c00889730119 0x40c35d85090d7a))) (q (q (w 0x10d2008c0050d72 0x19743a086ad09be 0xa0c00886b5094a 0x12cc2d686af0746) (w 0x5e00286b90d62 0x9041318adf0d49 0x242e085e302d2 0x129417386210b26)) (q (w 0x1435c80110d6a 0x4542824017802e 0x1e452181bb077e 0xc00b86bb0012) (w 0x1435c82e70c2e 0x5e35080110d6a 0x5c002850f0d71 0xf6c3d786a48073)))))) (q (q (q (q (q (w 0x18842c9800908be 0x1ad400286b905ce 0xf6c35240838022 0x20c1d8881f1556) (w 0x18842c980838d76 0x1ad400286b905ce 0x236354850f0022 0x9fc0d780390d75)) (q (w 0x1435c8017011a 0x5c28486bc802f 0xec201cc0050d72 0x1aec27584ed08be) (w 0x164c01c8082811b 0x1435c82e70c42 0x2092008c0110d6a 0x1af400286b904b6))) (q (q (w 0x4600886a9002e 0x1af400885090119 0x4600286b9002e 0x1e8200bc4170229) (w 0x1c34f4039800a 0x2360a280108107 0x2a600383190d3d 0x98c054410384c2)) (q (w 0x4161ca877a8153 0x95430b83bd0a1e 0x2a43d184550c8a 0x240b481030022) (w 0xe436d8797084a 0x44602e81f28207 0x143c05182210ea6 0xe408180070d3e)))) (q (q (q (w 0x287a054c0a90f46 0x29c0084103939e 0x7cc00d80a8814f 0x6e04180a30442) (w 0x13b2054c10b0b29 0x24c00841038206 0x1c1b0869e823f 0xe9c00840078e4e)) (q (w 0x4ae2f680108253 0x108c359412f849e 0x164c4498008826f 0x7dc1e2860b0c42) (w 0x1c00d870f094e 0x11a451f41398db6 0x1d3209dc1390f46 0x2409d875d0cce))) (q (q (w 0x1c00d870f0396 0x904081413b8db6 0x40e09c87a30276 0x51c1ee830b1331) (w 0x229c1af83a50d6e 0x4e43d18009025e 0x1c36d81030f2e 0x229c436801b0e1e)) (q (w 0x40c3cb8009025e 0x1b6c003801b0e1e 0xe404181390f46 0xe620a85328037) (w 0x35a041c09d0021 0x50c008406b80d6 0x12b403e83ce813b 0x40e3d5859a81af))))) (q (q (q (q (w 0x1b6209cc4350035 0xc34171413b8a12 0x103c21686d2827b 0x6a0a1c6c90846) (w 0xe1c4a841458a12 0x54e24180e88297 0x420a1c2c50285 0x143c36c415d84c2)) (q (w 0x13420c4c26302ef 0x142400382830432 0x8540fb82630db2 0xefc1a6845a800f) (w 0x5440a980bf00b2 0x51410a84d1125a 0x98c36c8565000e 0x741ad40078312))) (q (q (w 0x142400d814305ba 0x1b2400386c303a6 0x1a040c483750d9e 0x95c362835f0aca) (w 0x1e13186d90946 0x1a0440d815307b9 0xe543288183118a 0x10b4369845509ce)) (q (w 0x136c25180090482 0x142400d850f000e 0x18543e382630db2 0x74c16286170c52) (w 0x200ec2570d8a 0x206c18f8153155a 0x1b3434087090146 0x143c003801d057e)))) (q (q (q (w 0x98c36c85090036 0xd9c30a85d50596 0x2ac2428218803b 0x1b0c10a828309a2) (w 0x142400d8367003a 0x131c30a82630db2 0x128c165814306ce 0x142400d86cf0966)) (q (w 0x3a200ec2630db2 0x206c0374017802e 0x414273406f8d02 0x128c26386170c52) (w 0x1bc1b584550966 0x1b2433886d3002e 0x143c00d86cf003a 0x136c00482410a12))) (q (q (w 0x95c36282630db2 0x1436b4007800e 0x1b5a003c007002f 0x7636c80050a1e) (w 0x5a037c50d0035 0x25b436c40e98a12 0x3b438541058e1a 0x12c4252898681db)) (q (w 0x47c3dc4143882e 0x20d208fc24104ca 0x1d7a0a8c8af153e 0x54e118898f0352) (w 0x6261f0845107d9 0x63e20b841f0da5 0x7640d581870941 0x1c1c0a480908337))))))) (q (q (q (q (q (q (w 0x5262118abc8123 0x184c4fd81830c99 0x16243e388bb04d2 0x18d20d5c01b0b96) (w 0x94451481df012a 0x6ee061858a835f 0x1d6a0e4c2511125 0x74621481cf87ee)) (q (w 0x6c1fb85090f29 0x7ca037c42500de 0x208a0ebc0a30442 0xcf405241e18626) (w 0x7442198393056e 0x1bc0a281e10eb6 0x1be20a8429083e 0x143ac84270f25))) (q (q (w 0x5161258734814b 0x2940e8c0051475 0x21410441e180de 0x105400285cd03c2) (w 0xe4042c06f014a 0x78612b89f68073 0x167c2c2826f00c1 0x279431386310e6a)) (q (w 0x5a412a848d09ce 0x277c00483cb08aa 0x48409384d50952 0x443cf83950746) (w 0x1dfc3a086630002 0xdd432e833b0eea 0x18633987470036 0x7962e588cb08d5)))) (q (q (q (w 0xf2c33484110369 0x794391855d0eda 0x1cd4120801b0f26 0xb1c13180ed04b6) (w 0x1bc01c841514d6 0x277a0f2c08509de 0xb1c0f281830892 0x1d9c0378039082a)) (q (w 0x79600d803900de 0x1c8c4d080610f25 0xe420a836100c3 0x7be04281e500de) (w 0x2140f2841500c1 0x3b2030c03900de 0x85410641f183ba 0x139c318859303e2))) (q (q (w 0x95426a84a908aa 0xe540048281024a 0x4008879f0f26 0x1dfc4d087410cc6) (w 0x1054030865d0eea 0x2140f283750036 0xe403781ef0d36 0x18604281e50676)) (q (w 0x106c3c98a3b147d 0x1bc042803900c2 0x854103822e8073 0x1be11080ac80c3) (w 0x4201cc42f0071 0x106c01c4085821a 0x2b619e848c8073 0x43600d81150499))))) (q (q (q (q (w 0xfa0f2c3630ef9 0x24c09541ef8126 0x7ee1b6874c83f3 0x29fa0fec5090f25) (w 0x72436b41ff85ee 0x86c110872301da 0x21843ea81c0840f 0x832104c17304a2)) (q (w 0x19208bc215022e 0x1d9407f81010882 0x1963a38673072a 0x1943da85610f25) (w 0x16242c888ed0a5e 0x1a6c049813303de 0x14535824107ee 0x143a34065839a))) (q (q (w 0x406002869a81ff 0x1e7a105c36b0f05 0x26143c04213800a 0x87600286728433) (w 0x1e4a111c0050eb1 0x167401b4227800a 0x207201bc07d0b26 0x1184225422d86f2)) (q (w 0xdac05a87728463 0x29617d80a48467 0x842126c45f0cd1 0x1453542118436) (w 0x58e0ec816284bb 0xe220ecc4a70fc9 0x12640d8425f8962 0x9861c183cc8363)))) (q (q (q (w 0x64a13cc29d0c21 0xdcc2894193897a 0x9f6128827c8503 0xaba145c4bd0d31) (w 0x2bc0434295894a 0xa661b5835a810f 0x3b2153c4ad0c05 0x130411940918122)) (q (w 0x87e1be821e8467 0x8207bc45501ed 0xbbc0384021895a 0x106124804080e3) (w 0x6a0a9c24902a5 0x45400d4287850e 0xab623c801a822b 0x6a141c2830035))) (q (q (w 0xa1400d427f84fe 0xabe1fe801a850b 0x6a159c3bf0035 0x140400d42b58a0a) (w 0xae6281801a856f 0xf0a00dc4ff0035 0x3ac00842c389e6 0x26e04d801081d7)) (q (w 0x42132c2650021 0x504008425984b2 0x42608480108283 0x99a008c1070021) (w 0x45424640f181e2 0x4541ef828a820f 0xabc3b1426788da 0xb3623682b4855f)))))) (q (q (q (q (q (w 0xb3e1ca801f0251 0xd4a16dc3691109 0xada16ec0830252 0xda41694287850e) (w 0x5b429542d3857e 0x5b4024823c85bf 0x164c00180208093 0x1cba010c6210c2e)) (q (w 0xf041fb423d861a 0x13240ca892e85c7 0xf2c056419585da 0xe4c231810b061e) (w 0x12c04042e587ee 0xfbc22b85ab032a 0x38c07080e50a7a 0x263c54981890352))) (q (q (w 0x163c2cf87bf01b2 0x9bc26e85890b22 0x12c44986d68097 0x14339874707ee) (w 0x5cc1328241095a 0x96c39a81cd0012 0xd8434d404b84ba 0x241fb86d7005e)) (q (w 0x12c391825d04ca 0x1417287930eb2 0x29436b404b846e 0xb9400282370096) (w 0x206131825c8097 0xfdc025850d01da 0x9340aa826a8097 0xebc186876d0796)))) (q (q (q (w 0x9343b640d98096 0x29cc12d80d9036a 0x38627480d9875e 0x38607084670641) (w 0x364070848f0cad 0x1a22025c04b061a 0x366340868501b6 0xadc14282e30035)) (q (w 0x3b200dc04b022a 0x1e7a025c7350486 0x14343b340e1828a 0x39619d813c81c7) (w 0x18209ec283056d 0xa0c15c414582ba 0x409284e28313 0x12241bc8195828e))) (q (q (w 0xa1403c423780f2 0x936222871c8487 0xb8e36c80190e49 0xb14172c4870bc9) (w 0x7cc005802501ca 0xd1c1a2833f01ce 0x2e38e824d042a 0xac4012c2e50e39)) (q (w 0x16e10f805a81cf 0x65c006834501ca 0xcec32e83750002 0x94073826b058a) (w 0xb82005c00b049a 0xcec1ba800100b6 0x9628481d0801b 0x85c1ef82550ba1))))) (q (q (q (q (w 0x9428487930eb2 0x157a012c00509aa 0xc4c3ca80090376 0x14012869d0f3e) (w 0x4a436c8025889a 0x16e1fb83950016 0x9402d85090dad 0xe541fb80050252)) (q (w 0xb0a012c2370016 0x51c1c18001032a 0x1d84006405b8676 0xdd419d865d111a) (w 0x1c8a006c00b090e 0x984159820906c2 0x34076821700f2 0x141ca83f70f3e))) (q (q (w 0xacc31681c081cb 0xdd40f880010a52 0x197407281010252 0xe5410b825100f2) (w 0x1e7c00680ed0676 0x744002879307ee 0x39e01f86d681cb 0x22640cac4270dad)) (q (w 0x94076825102e6 0x11341ca80e50eb2 0x7443c984a9042e 0x65e1fb80050f3e) (w 0x39444c81950eb1 0x11341ca825102e6 0x7443c984a9042e 0x6561fb80050f3e)))) (q (q (q (w 0x5a0e0c27f03c1 0x1cd407084db0ba2 0x2c3ac83df0382 0xfdc3cf839501ca) (w 0x1e4c18a89df042e 0x3b40cb800503a2 0xfdc36c400b832a 0x3960b9889881c3)) (q (w 0x1e412182b30569 0x65e1598078832b 0x11fc0ca41c1856a 0x744284800a83a3) (w 0x14a42be82a683c3 0x87e0b584c6842f 0x1d6c2118a3d095e 0x8de1fb83130f2a))) (q (q (w 0x127c1e480250e19 0x185c2c98003120a 0x74436c82370c42 0x1d6c2118a3d0012) (w 0x78418981290f2a 0x8de1fb844d0016 0x34403c8121047d 0x40f0892b088e)) (q (w 0xc541ba833b028e 0x54a068c23707ee 0x1c9413780410552 0x3c40e681b70092) (w 0x11043a480d11346 0x28f433b85a3093a 0x85c2c0857f03a2 0x1e540b4800b084a)))))))) (q (q (q (q (q (q (q (w 0x34386824f0626 0x8dc36c844d0012 0x7841fb83151256 0x104105869c8083) (w 0x34386824f1532 0x5a40058425089a 0xc4c3ca82370db2 0x4a40f0800907ee)) (q (w 0x3610880788017 0x6740c182c508f5 0xfdc002879f084a 0xf2c11e857902d2) (w 0x104310821e8083 0x1d6c21184af094a 0xe8c49583cb047a 0xfdc002879f0016))) (q (q (w 0x6d2020c3f70db2 0x112c1498155050e 0xf2c020823d055e 0x2c1fb83a31256) (w 0xdac34a84c68083 0x1e7c20b84b1094a 0xdd419d83df000a 0xfdc3c186d902d2)) (q (w 0x1e3a068c041111a 0x55c07841218676 0x2e411780a10306 0x1c341278147063e) (w 0x13dc4fd40a187ee 0x2e636c872505c6 0x49405c821b0141 0x93c0cb82c3024e)))) (q (q (q (w 0x4090870d02fa 0xfa4068869d028e 0xcec02080050f3e 0xe8c49583750252) (w 0xfdc36c81690eb6 0x18842bc81a48143 0x1d6c0dd85c500aa 0x2e60b48425094a)) (q (w 0x1a7402084b10db2 0x3441fb80050f3e 0x282068c3f70d3a 0xcc43c140a18596) (w 0x1b643cf87250243 0x19b400283f70eb6 0x51c02080a106f2 0xb4042404181a2))) (q (q (w 0x15448982ba8143 0x49e1b3877c81a3 0x131a050c0a105b9 0xab415b415380fa) (w 0x80c4bd852282ab 0x16340b181c50332 0x14c430a87c702d2 0x4e20abc6210af2)) (q (w 0x90c15b41638486 0x666286817d855a 0x24520cec50d01d9 0xa643be41a587ee) (w 0x74600281fc836b 0x45a101c22f0486 0x143c10141178506 0x1e4a101c0050f26))))) (q (q (q (q (w 0x702108c0050a1e 0x2fa10fc41f022a 0x30c117c1890566 0x1424141820d0422) (w 0x8de38f80050f26 0x14243a0800b020d 0x143c9865d061a 0x1f34102400b8676)) (q (w 0x12d41b580b5098e 0x63c0c6877d020f 0x1e4c0e984a30016 0x17a40c2400b800a) (w 0x1884298877d016a 0x1d540dd80550b8a 0x128c3a1866b0016 0x143c98731096a))) (q (q (w 0x57410882370da6 0x1e2005c20304ae 0x80e2ec818581d6 0x8de23680190229) (w 0x143c9823f856e 0x85438f86d30a12 0x93600287930016 0x9fc39881d30369)) (q (w 0x1c7c00287930946 0x2c1268269042a 0x6d600287930a12 0x1b4c1488509043d) (w 0x143c9800b036a 0x2e00287930a1e 0x1e4c11b850f0329 0x5ec4f44195800a)))) (q (q (q (w 0x2c34b817b8506 0x1c7c0ca86d28017 0x90c14d400b8016 0x8840ae8141032b) (w 0x2e0e8800a836b 0x51c1c1806b0181 0x2c2a0879480d7 0x3060c7801a8017)) (q (w 0x185c06081e5098d 0x1cc436980db0f52 0x2b7435b83270012 0x2c383807d044e) (w 0x215c00840c18f7a 0x20c0504011805a 0x1e52016c12906f2 0x1db2050c0c10422))) (q (q (w 0xb741ee830902fa 0x5060a083790252 0x96414d417d8142 0x1d520f2c08d04fe) (w 0x143c980330e82 0x1e5412886d3112e 0x2c38381cb0182 0x1a5c004808d0252)) (q (w 0xce38f817d0142 0x5f606081d10f29 0x6140c040338066 0xec39881d184b2) (w 0x141c3c987410eaa 0x2340a081290d2e 0x2400587070da6 0xca0a0c0a10066)))))) (q (q (q (q (q (w 0x96400840338a0e 0x7f2008c2dd07ae 0x50406087950066 0x2b8437440338142) (w 0xb6c3be4141852e 0x24c369875500aa 0x1e5400785910aaa 0x304558871f0066)) (q (w 0x1f1c0a0800b0e0e 0x216c34b800f0b12 0x1c1c0608ab10f2a 0x1c7c36980330016) (w 0x24093874c801f 0x72c01982530eaa 0x2c383800f0f26 0x1c7c36980c10f2a))) (q (q (w 0xdd40cb8342824f 0x78408d41418676 0x1ba208dc33b047a 0xb5c20f818d018a) (w 0x14b40a086970236 0x7242c4858f0f8e 0xdd411b8009112e 0x1c7c0078793024e)) (q (w 0x1c1c01982531562 0x1b4c06087950016 0x160a062c507001f 0x6dc03c80f1017a) (w 0x185c04c40f18436 0x3c434b81ef0f52 0x3143c9821f0012 0x1f4369800f0506)))) (q (q (q (w 0x2c38380c11562 0x8a005c17d0066 0x284005400f86f2 0xce1fb869c8017) (w 0x2a04cc4a504cd 0xa8c02440398072 0x286416879e8093 0x3060e982990f05)) (q (w 0x46a062c4a50291 0x1743154127822a 0x7b4035829b01a6 0x574046809b0442) (w 0x1ae0ae820280bb 0xf7418481ab13bd 0x4a434d837905ba 0x2940e2831c8137))) (q (q (w 0x2c428887410c7a 0x8a40f287350b1a 0x1f1c296809b0186 0x7dc0e485890b1e) (w 0x12b403e8129011a 0x94433986d702e6 0x9a04dc00b01da 0xf743a9830905b2)) (q (w 0xde4041821b05ba 0x2372058c129011a 0x6bc069c58f0a5a 0x1d6402a85110c76) (w 0x1c8c058869b0e82 0x1d1c339879f0136 0x12b40b980050dae 0x24046800b01da))))) (q (q (q (q (w 0xc4033409b8252 0xf741a9833503ea 0xa14077403186ea 0x1d6437f806b0272) (w 0x1e7c391869b0062 0x42404286010dae 0x574053811700ba 0x23400481290136)) (q (w 0xeb431c40318016 0x14441cd839f07c2 0x94c25682df07da 0x3ea02ec0ff02da) (w 0x19e05a82db06d2 0x172042c9090271 0x4543df811b014a 0x72c3ff89eb0b1e))) (q (q (w 0x2c22a86d702d2 0xa8c116405d84aa 0x5a400182cf07de 0x6340b1409b88aa) (w 0x11404d8573033e 0x884051803901ba 0x1b5c0b4805d01da 0x1a6c1bc81470016)) (q (w 0x2f450a80dc8073 0x86c07884e30146 0x51c1bc80390e46 0x143cf80310d36) (w 0x155403340398012 0x1542b98577003e 0x60c08a82e8808b 0xb1402a80450342)))) (q (q (q (w 0x2c0b48759014a 0xdd4093405d8f02 0x18e4288405d80ba 0x15e4102816f03aa) (w 0x106c2f585f50f8e 0x17425f8a43031a 0x19cc3a386d7151e 0x1efc042405d8016)) (q (w 0x1b5c07681f10b1e 0x1c8c141800b08aa 0x1e7c004803900ba 0xad2033c0050062) (w 0x83405f82b3022a 0x1472042c283042a 0x3dc0df81db00c6 0x18ec31c83ad035a))) (q (q (w 0xe7c0ad85850a22 0x26b42f585f50736 0x2141ef8a430836 0x19c08c873509b6) (w 0xe4061805d0e46 0x240b4845504aa 0x1b5c3a386730f3e 0xc60058031000a)) (q (w 0xc401cc243047d 0x6440aa891880bb 0x19e1ca84ba80c7 0xd7c1c181370d91) (w 0x1b2406286ce810b 0x185c08a80850236 0x5cc43082510f52 0x21625a86c104f6))))))) (q (q (q (q (q (q (w 0x21411080070329 0x2c02e8681028e 0x1b62042c0090062 0xe1202ec08500ba) (w 0x120c1a14085855a 0xde403c81c10566 0x120c1ec409b8486 0x2f603c81c10566)) (q (w 0x2fe1ca865d0975 0x129412888991532 0x1a040b4842508aa 0x120c14789ac818b) (w 0x1e415982b5022a 0x90434484db0cba 0x31434281170232 0x26c34086870506))) (q (q (w 0x2402e80310016 0xa0c02080bc8137 0x26c0198725028e 0x176005805d0012) (w 0xdac04dc55f0271 0x90c22a80390e36 0x19c07240bd8016 0x24432e855f04a2)) (q (w 0x115425281190272 0x26b2033c00b084a 0x92c26d8127017e 0xd7c1b581bb0e5a) (w 0x2c12180bd00ce 0xc402e80c30012 0x2c12184550136 0x9e2033c0310012)))) (q (q (q (w 0x26417e84d909ae 0x954367891909ce 0xf641ca82ad00d6 0xfac314814302ea) (w 0xd7c26386170006 0x9ec36084830002 0x4541ef84550cba 0x129425a8197056a)) (q (w 0xc36586c48007 0xd7c26386170c52 0x120c1ec8001072a 0xad408a865d031e) (w 0x129425a81970486 0x45a000c00b08aa 0x19bc0a14003800e 0x65c15a81150cba))) (q (q (w 0x94414086c90676 0xa0c00186c102e6 0x115403380010d86 0x174018800b0012) (w 0x9fc06087368003 0xae421284a504d2 0x65c0c486d90e4a 0x2c018805d0002)) (q (w 0xc615f810e8003 0x202ec3110df5 0x14391400187ee 0xebc0cc890680cf) (w 0x8601084c680d7 0x2460df80f30469 0x27ea04cc50f0e19 0x3b4134827f0096))))) (q (q (q (q (w 0x1c8c164846d056e 0x140768265036e 0x26e0bd87228097 0x2f62fa85930392) (w 0x1b5c025879f1486 0x12e07684ad000a 0x5cc13287f70285 0x1b3c3fb89ea817f)) (q (w 0x14405f8363025e 0x2fe13280010016 0x1c92060c26514b2 0x115431086d9157e) (w 0x105c2528143098e 0x1e0a062c1730962 0x3141b1828d04f6 0x2c0608099018b))) (q (q (w 0x2c025817b0002 0x163c296883a8097 0x19a060c1730b96 0x93c00b80c102f6) (w 0x543db40e581da 0x2c20b80010d86 0x12c072817b0d82 0x30400540158016)) (q (w 0xa3432980208183 0x1294000824f0182 0x2c0b484b1082e 0x8401c86f88043) (w 0x39400a817b0596 0xc6200ac00b0096 0x20400a404b82ba 0x9241ce86788183)))) (q (q (q (w 0x394060879e81cb 0x2c36b806f0e6a 0x54025814b0002 0x1c38287ae8183) (w 0x3040008177002a 0x1134252887481df 0x98c08b89f50f5e 0x50c1b1877081e7)) (q (w 0xd8c28c40f782d2 0x63407b84550f06 0x5a42588417094a 0x1c94072871081ef) (w 0x1bc07b817b01f7 0x304077816901e6 0x54000800b0096 0x12e1328a6a802b))) (q (q (w 0x9b4029845100e5 0x11cc4a289eb038e 0x26c0e684ad13f6 0x93c12e825b00ba) (w 0x3b4111821d0096 0x2c00b8015000a 0x1e7c05e82f880bb 0x3b4111885b095a)) (q (w 0x54005801700ba 0x5cc097883480bb 0x1b24360805106da 0x1b0a039c265036e) (w 0x1b241b687b702f6 0x2c00a841700e6 0x1ce360800100ba 0x26e13281b7017d)))))) (q (q (q (q (q (w 0xdb42af81e702a1 0x2c20b824f0042 0x26c0bd80218002 0x113416380ac8137) (w 0x5ec37c855f046e 0xea404d86fd06da 0x54000800b00e6 0x1c92039c05d0986)) (q (w 0x17dc2bc80fd02f6 0x35c14a86150c42 0x12c4287875b06da 0x1cc04c817702d2) (w 0x54000800b00ba 0x2039c23b00bb 0x1cd200ec073003a 0x1e7c0da806f01ca))) (q (q (w 0x2b6287875a8137 0x1bc0bd812101f5 0x26c056850f036a 0x174039801d000a) (w 0x560058001002a 0x97200ec26504b9 0x5cc032873504b6 0x3b400a800b003a)) (q (w 0x964101401d802e 0x9444f581cd0e6a 0x176002879f08aa 0x143cf839d04f9) (w 0x5c20d801d00ba 0x76000800b01da 0xa409787f700bd 0x77a02ec265019e)))) (q (q (q (w 0x1884097859303f2 0x5cc02e8ac300bf 0x1762588417094a 0x17602e826514b1) (w 0xdc40498103098d 0x12c420b84a50d02 0x5400e805d0d82 0x2fa02ec00b0002)) (q (w 0x1a2032c015019e 0x17e0b484b100be 0x17c067802100c9 0x8600a80010016) (w 0xab402fc2c7120d 0x8401c86f9027a 0x602010c01d00ba 0x96403c80c501d6))) (q (q (w 0x164c1ed873703ba 0x143c34e8ac30c42 0x2642588417094a 0x4005801d0042) (w 0x86144801d802a 0x57408b887500cd 0x23a415b403982d2 0x1cd413f811900ce)) (q (w 0x115400b803901ca 0x2c002879f0952 0xe6010801d0002 0x401c802102ed) (w 0x1a741b8851880bb 0x5a42588417094a 0x45c014850f031a 0x74c0ab402982ba))))) (q (q (q (q (w 0x2ac064813480cb 0xa0c10a820d01a2 0x8ac0ad806501f6 0x18540b48295082e) (w 0x25342bc855f08ae 0x12c403486210a62 0x1c92032c13306e2 0x1cdc13f8119047e)) (q (w 0x19dc34e874900ca 0xe402e850f0052 0x2c00a801d0042 0x43400040158002) (w 0x1c18c4001802a 0x60008008800f 0x200ac27f047d 0x61411c401d8a16))) (q (q (w 0xa609582128043 0x2c416e80510091 0xe600584ad06f2 0x1f92024c8d50be9) (w 0x12b4128805501a6 0x127c024894080bb 0xe4080805500ba 0x4a43a08223014a)) (q (w 0x115400b801d011a 0x3b401482510016 0xf7c256874e8053 0xb4201cc00b0002) (w 0x15fc0d4806d04e6 0x56c2c280910a3a 0x24242f585f50b3e 0x1374127800b02e6)))) (q (q (q (w 0x23c04b81cd0002 0xb2c0cd81348093 0xfc44ea85ea80bb 0x23c024845700ba) (w 0x1f401c8113012e 0x13741ef8173095a 0xe6005841b0002 0x7a43c083bb0061)) (q (w 0x73436b80390446 0x96c1ef873509ba 0x453583f70036 0x12b403e821d01fe) (w 0x84c07680290016 0x13e41ac401b800a 0xde410380228063 0x1a6c03386f3028e))) (q (q (w 0xe742c981ef0392 0x290c4d685f5072a 0x1354005824f095a 0xe3c08d40238002) (w 0xbcc27d40398322 0xedc1d685150c26 0x1efc1eb857f0366 0xe7c2c086370f8e)) (q (w 0x16242c783950736 0x1f40e482df042e 0x11541278173095a 0x29400084d50016) (w 0x8241ca877b06f2 0x2c0a380f100ce 0x8c270821d01fe 0xa400d8017003a))))))))) (q (q (q (q (q (q (q (w 0x88a011c00101da 0x139c1ca877b137e 0x163c294852d0c5a 0x74011810103e2) (w 0xa412784ad002e 0x1354005845501da 0x6e00280010036 0x6c00ec50d0001)) (q (w 0x6da014c0e10047 0x44016404984ca 0x10437983790106 0x178a008c09d0016) (w 0x74008402d84ca 0x1d0405c40118036 0xcc04683f70082 0x2c014801d0022))) (q (q (w 0x1424000801b095e 0x229a008c0010036 0x1bcc3ad872502d6 0x1041fb86d9049e) (w 0x6c1fb80f10016 0x428480230022 0x82c06b401d8036 0x1ea430b83f70db2)) (q (w 0x6c019800b03ba 0x142400e80110046 0x8c0d2801b0002 0x204008c0010036) (w 0x6c28582128037 0x143c0401b8002 0x4286801a803b 0x442fd82128037)))) (q (q (q (w 0x9c11640238036 0x64406e80410de6 0x51c11083790146 0x6c008800b0066) (w 0xf5409f82c2804f 0x1043bd40298e82 0x12bc05c801b0016 0xfdc36c80270046)) (q (w 0x8e00d80010016 0x442013c21511f9 0xde405180dd00b6 0x434d81470442) (w 0x142400d80050022 0x1d02020c0010046 0xa202dc08d0252 0x135400589ad072a))) (q (q (w 0x5c1ba833b0002 0x8c00d805b04aa 0xa432e80388053 0x6c002802306ea) (w 0xa601180010a12 0x2d402382030e69 0x19c084878101be 0x2340ae8129014e)) (q (w 0x1040118001028a 0x6e00880050036 0x64c043846f0a79 0x1e041b482bf05a6) (w 0x17dc2b4873502b6 0x17ac2f9839b0232 0x15452189ad00ce 0x12dc20c80170dfe))))) (q (q (q (q (w 0x426a800b07be 0xa4111821d0082 0x6c12a8011000a 0x110c27340398046) (w 0x11e254839f054a 0x2c02a804511b9 0x7c2b9819e808b 0x23f40c1816900aa)) (q (w 0x11403382150186 0x294020801b0f02 0x4400280170046 0x7e00580290446) (w 0x16942eb803101f1 0x22c057853f0a76 0x19d400f839b0542 0x25040d9815f093e))) (q (q (w 0x11c1b484b90952 0x426a825502d2 0x46439a800b08aa 0x15ec02c817f0026) (w 0x19c06182150ab6 0x5c0528781008a 0x6c00880050072 0x3fc10e80290446)) (q (w 0x67a009c0230082 0x5a400985f50af2 0x23f40c180550016 0x11403382150186) (w 0x1400b80a50f02 0xa4111801b0022 0x428480230082 0xfa4000c0090046)))) (q (q (q (w 0x461db82328017 0x2009c0770001 0x2c155401b87f6 0x7e0bc80008017) (w 0x2011c3f90001 0x1c040004029933a 0xe618180008063 0x2020ca4b0001)) (q (w 0x2a400040458216 0x16e5238000808f 0x202ec07f0001 0x8c40004065869e) (w 0x60ff800080d3 0xae0dd802b0d19 0x171421480551431 0x4023876c80df))) (q (q (w 0x6ec0374001808a 0x11614e829f0e76 0x27c0f6801f0c1d 0x1cda00fc2210052) (w 0x96401040299086 0x57401c891c808f 0x96408e818080df 0x9fc01040738002)) (q (w 0x185c0a9402184b2 0x7bc36240778f52 0x9d43c040798df6 0x48c025407f82ca) (w 0x25c029806c8097 0x161c296803f1072 0x16e42cb85990f52 0x2439a816504de)))))) (q (q (q (q (q (w 0x29ac0e5826504b6 0x1d1c3ac87230dae 0x67402d850d0ce6 0x2baa01fc00101c6) (w 0x24f403c405380d6 0x1e6091826480d7 0x3b43ac804b0dad 0x38c02d850d0d36)) (q (w 0x1a423e800c8097 0x11dc000400d8002 0x61c1f3814e8103 0x9cc17640878002) (w 0x25c047806d0a2e 0xcdc0c9406d839a 0x21c03681130926 0x169c04085bb0c0e))) (q (q (w 0x3423685c90b26 0x1cd40b281cd04e2 0x12412d80090eca 0xafc1dd8a6b15d6) (w 0x1b5c3c081e914d2 0x19cc3a380ed0eb2 0xfc02d804b0a1a 0x83a006c00101c6)) (q (w 0x1a7439286d902ca 0x131c31085790a1e 0x28d400480ad083a 0x26402d802b0962) (w 0xa0c023403f8002 0x1cdc01d86d8808f 0x2b4287869d008e 0xfc004805b0132)))) (q (q (q (w 0xbc0bb403b801a 0x264056850f0d3a 0xbe02d80090076 0x164c28780290db1) (w 0x425884c70c42 0xa41b680ac8053 0x2402d840f0042 0x860008a350132)) (q (w 0xc1c01b84130a45 0x164c2b482451082 0x188430f87370f8e 0x72c0c680150c2a) (w 0x1c9436c836d107a 0x143c33b87490eb6 0x30c51a805b081e 0x3401780990042))) (q (q (w 0x34017817b0002 0x94416086d6802b 0x16c3ac80ed0012 0x1c8c34d879f01ea) (w 0x6f2010c001002a 0x11c0b28735048e 0x3b43cf800d0012 0x8436b80550b9a)) (q (w 0x5434d805b0eb2 0x1a6c36b81230002 0x5402d875901da 0xa645280088043) (w 0xbe000817b0e46 0xafc1db82cd080d 0x17542fb80bb11c2 0x226c000818d0f8e))))) (q (q (q (q (w 0x145c2a580010f8e 0x1d64534802e806f 0x3b401086d700b6 0x400a879f001a) (w 0x47a010c053002b 0x24e431086810b26 0x103c41a84c702ca 0x12c401084a7153e)) (q (w 0x904193805b0056 0x540048a2f09d6 0x164c035402f8002 0x129c2078ac30c42) (w 0x33c09e82ad00be 0x16c5178327005e 0x54006812b0012 0xb5a017c0010962))) (q (q (w 0xee00086c9057a 0x14d401a82bf0d9d 0x23c01885170546 0x15a416386911232) (w 0x5640b881610b26 0x188430f86470d8e 0xdb441e81fb106a 0x103c06180090076)) (q (w 0x129c275824100b6 0x45178327153e 0x1c540fd86c28063 0x9040108a9f0062) (w 0x16c517832709d6 0x54017812b0012 0x86006802f02f6 0x1d6407680790dad)))) (q (q (q (w 0x8451784eb00b6 0x2dc3c0402f802a 0x1f1c0ad80370dd2 0x224c4a28589009e) (w 0x93c03e87470ce6 0x22b2018c001039a 0x69c15b8269140e 0x12443b282ad00d2)) (q (w 0xbc36b8a690062 0x93c02d87590e46 0x734575812b0012 0x5451783270e6a) (w 0x401080ed001a 0x5ec03c80ce805f 0x28bc275802f0dae 0x5401080ed0eb2))) (q (q (w 0x1ca006c00d00b6 0x86436b40158506 0x341fb813a8043 0x12c4022868a805f) (w 0x7bc02840318002 0x15e408240358d0e 0x28d438681530c42 0x1540dd841f005a)) (q (w 0x24019805b039e 0x7ba016c001001a 0xb418284a700ee 0xcc0dd841f0012) (w 0xb6000805b001a 0x1e0a01bc02f0a12 0x22b43e386150086 0x129c171872509ee))))))) (q (q (q (q (q (q (w 0x13d40e1403b8002 0x17542fb849f0326 0x10c1b386150e9a 0xec0db87830482) (w 0x2400084a707ee 0x142402d81cf060a 0xbe006802f006e 0x1b0c01bcaa90d9d)) (q (w 0x103c26386150d92 0x1a0402d858b0962 0x8d201dc00101ea 0x173c0dc81c30722) (w 0x149c038803d09ce 0x11d40de809502c2 0x5436281cd09b6 0x17542cf86c70c8e))) (q (q (w 0x15a430b86290c2a 0x1b3c15f8a290c3e 0x103c26386210b26 0x944340858b0962) (w 0x56000805b0d92 0x127c143846d0515 0x24c49e81e30d8a 0x164c01d86cf002a)) (q (w 0x1b2434084c70c42 0x1b040048251081e 0x34017858b0962 0x5600080f500b6) (w 0x437e83230d09 0x72401a81d88077 0x164c01d800904a2 0x5420f84c70c42)))) (q (q (q (w 0x3d402d858b0962 0xedc04040358002 0x16c37e812907b2 0xd741958703011a) (w 0x131c30a8703057e 0x342c584b1083e 0x4342805b0dfa 0x149c2d9800a8077)) (q (w 0xd7417f8167029a 0x1c0c15f805705a6 0x1a1402a80090076 0x14c4018864f0dfa) (w 0x187c2b486210af2 0x12c400a841f098e 0x407a805b0b16 0x36c0e889a28017))) (q (q (w 0x18842c984e10012 0x162c258841f098e 0x3d400a800100b6 0x1a4a018c00b006a) (w 0x127c143846d0516 0x7bc0ec868d01b2 0x107c26386210b26 0x24000858b0962)) (q (w 0xd4005803104a6 0x3d402d802f002a 0x2c01680e08017 0x1c8415a400b801a) (w 0x17dc0d8820104d2 0xd9c30a88210f8e 0x10742588043057e 0x8dc38180158002))))) (q (q (q (q (w 0x16c37e86c1031a 0x2016c0010df2 0xde40314031914a 0x16c2078031028e) (w 0xb400482430002 0x181422089748063 0x127c18388fb0516 0x164c2bc83790322)) (q (w 0x10c1b386210e9a 0x4389865304a2 0xd4028874c806b 0x1b0c49c871b06ce) (w 0x2412880310e2a 0xb40a3805b081e 0x2c01780f50002 0x543ab402d801a))) (q (q (w 0x40c6801908da 0xc41fb87248063 0x73c18284a701c2 0x34017802d00b6) (w 0x2e017800b02f6 0x1a6c02d80210eb1 0x86000800b0e46 0x7142e982ff0665)) (q (w 0x14b42a882d305aa 0x16442c7815b0ad2 0x74439a88430b12 0x5941b482bf00aa) (w 0x2cc026402d8002 0x14b4065807b0342 0x16442c785550ad2 0x594016885d03be)))) (q (q (q (w 0xafc1b4800904a2 0x17343a386730f02 0x16c3ac86d700aa 0x1a6c076800d0002) (w 0x14da016c00b01ea 0xb540d082ff0316 0x4c42b4852d05a6 0x21742c8858f025a)) (q (w 0xda4004816501ce 0x17343398781057e 0x16c3ac86d700aa 0x94c34d8093001a) (w 0x400580ed005a 0x2c00680a10042 0xb0c09280d48043 0x1040a3805b07ae))) (q (q (w 0xb61bc80830252 0x94c004807f0dad 0x19cc1fb879f14b6 0x1c8c02d87590e8e) (w 0x2c0768021005a 0x3a004c001001a 0x86c006814700b6 0x1e7a004c0210012)) (q (w 0x1b5c53483f70052 0x4391805b0eb2 0x5ec00580ed001a 0x2600280090042) (w 0x261400e4007800e 0x88c03381010017 0x4074805b0a12 0x340eb8008801b)))))) (q (q (q (q (q (w 0x3411285090072 0x1b62006c50b0012 0x1d6a007c0090512 0x76004805b0512) (w 0x143401989850ead 0x4006801d001e 0xa614487248043 0xa24109402d8012)) (q (w 0x3401680090042 0x24144801e8043 0x75c1f98752803f 0x16e42cc852d0146) (w 0x10840c682210a1a 0x2413182570e6e 0x7c13182130002 0x740168021000e))) (q (q (w 0x1b22003c00d0012 0xdc30a400d80b6 0x34340825f0002 0x4251805b0b16) (w 0xad40088750801b 0x1d42008c05b04fe 0x4439481d3020e 0x64236818d0d1a)) (q (w 0x16c2c584c70c2a 0x4600084b1083e 0x5434989430001 0x131c31085790022) (w 0x107c0c6846d0b16 0x1c02d800d0032 0x3600084a30962 0x197403a40118d86)))) (q (q (q (w 0x1c6c38a80850102 0x90a00ac00700b6 0xcac00a82b7000e 0x143c38d82bf06ba) (w 0x171430a8687000e 0x1c5425884a3112a 0x4008805b001a 0x1e0a006c00f000f)) (q (w 0x744c280090512 0x24144869d0002 0x1c0148007001a 0x4c00440078012) (w 0x5c003c007001b 0x40402d82230016 0x1c0338001000e 0x28c01c81f28017))) (q (q (w 0x2c00380090442 0x1e7a003c00b10b6 0x24286850b0512 0x22402e400b800a) (w 0x1e044bc854f018e 0x1d641b7813300aa 0x143c03786d70d36 0xa0c10680ab00b6)) (q (w 0x1c0058009042a 0x57408b400f8002 0x68a008c0070012 0x15406685530a5a) (w 0x4cc0018001083a 0x45c131869d0eb6 0x1cfc0c1805b0056 0x854141820d0156))))) (q (q (q (q (w 0x3c00880070012 0x98c08b40038016 0x2400780030f3e 0x5ec002800b000e) (w 0x1d62001c0070016 0x192002c05b0a12 0x8541eb83d90916 0x2e0018009000e)) (q (w 0x2c01283510035 0xedc01c80590cba 0x12dc02d85d506ae 0xafc0048003000e) (w 0x174003400b8002 0x121c011400f8012 0xa8c00781eb0036 0x108400585bb05a6))) (q (q (w 0x24030869b00aa 0x1c36b87810006 0x248c00285090002 0x141c00285090d36) (w 0x832002c003000e 0x2410a8283045e 0x14005c003000e 0x9c0034005801a)) (q (w 0x124c2e2400f8012 0x14b42fb861d080a 0x3c0c182770ae2 0x1e7c20e81bb096e) (w 0x1b6401980070a0e 0x17ec3ad8757057e 0x16c00280030012 0x6800b0002)))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h64 h73 h88 h96 h105 h107 h109 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u88 Z1182 88)
  have u87 := (R u120 (R u96 (R u88 Z1217 88) 96) 120)
  have u86 := (R u120 (R u96 (R u88 Z1223 88) 96) 120)
  have u84 := (R u120 (R u96 (R u88 Z1226 88) 96) 120)
  have u72 := (R u120 (R u96 (R u88 Z1228 88) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2446910 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1363 u28 28),Z2615,Z3810⟩,⟨(R Z360 u24 24),(R u96 Z1585 96),(R u120 (R u88 Z2892 88) 120),(R Z3940 u84 84)⟩,⟨Z678,(R u37 Z1907 37),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4024⟩,⟨(R (R Z916 u84 84) u86 86),Z2266,Z3530,(R Z4144 u107 107)⟩⟩,⟨⟨(R u1 Z45 1),(R u96 Z1432 96),Z2657,Z3864⟩,⟨(R u106 Z481 106),(R u37 (R u1 Z1678 1) 37),(R u57 (R Z2929 u41 41) 57),(R Z3960 u84 84)⟩,⟨(R u71 Z746 71),(R u37 (R u7 Z1974 7) 37),Z3324,Z4045⟩,⟨(R Z994 u28 28),(R Z2351 u42 42),Z3591,Z4166⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1500,Z2700,Z3896⟩,⟨(R (R Z545 u73 73) u107 107),Z1787,(R u57 Z3015 57),(R Z3981 u84 84)⟩,⟨(R u96 Z796 96),(R u106 (R u105 Z2145 105) 106),Z3397,Z4089⟩,⟨(R Z1102 u24 24),(R (R Z2430 u107 107) u109 109),Z3658,(R Z1102 u24 24)⟩⟩,⟨⟨Z261,(R u96 Z1538 96),Z2784,Z3920⟩,⟨Z602,Z1869,Z3158,(R Z4001 u86 86)⟩,⟨Z869,Z2228,Z3456,(R Z4117 u107 107)⟩,⟨(R Z1310 u28 28),(R u57 Z2493 57),Z3733,(R Z1310 u28 28)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1388 u89 89),Z2627,Z3824⟩,⟨Z440,Z1595,(R u120 (R u88 Z2901 88) 120),Z3944⟩,⟨Z701,(R u101 Z1932 101),(R u64 Z3265 64),Z4029⟩,⟨Z922,(R Z2274 u107 107),Z3563,Z4148⟩⟩,⟨⟨(R u65 Z66 65),(R Z1444 u84 84),Z2667,Z3874⟩,⟨(R u106 Z486 106),Z1731,(R u57 Z2951 57),Z3964⟩,⟨Z754,(R u101 (R u71 Z2000 71) 101),Z3328,Z4053⟩,⟨Z1025,Z2369,Z3610,Z1025⟩⟩,⟨⟨Z153,Z1508,(R u101 Z2742 101),(R Z3900 u84 84)⟩,⟨(R Z569 u28 28),(R (R Z1817 u97 97) u107 107),Z3098,(R Z3987 u84 84)⟩,⟨(R Z806 u72 72),(R u106 (R u105 Z2152 105) 106),Z3412,Z4099⟩,⟨(R Z1151 u24 24),Z2444,Z3666,(R Z1151 u24 24)⟩⟩,⟨⟨(R u7 Z304 7),Z1553,Z2796,Z3926⟩,⟨(R Z625 u5 5),(R u37 Z1876 37),(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4007 u86 86)⟩,⟨Z877,Z2232,Z3483,Z4121⟩,⟨(R Z1314 u28 28),Z2541,Z3763,(R Z1314 u28 28)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R Z1392 u123 123),(R (R Z2644 u113 113) u123 123),Z3840⟩,⟨Z451,(R u96 (R u88 Z1637 88) 96),(R u57 Z2915 57),Z3950⟩,⟨(R u7 Z719 7),(R u101 Z1937 101),(R u64 (R (R Z3289 u32 32) u56 56) 64),Z4034⟩,⟨Z938,(R u37 Z2291 37),Z3569,Z4153⟩⟩,⟨⟨(R u65 Z71 65),Z1469,(R u120 Z2678 120),Z3879⟩,⟨Z499,Z1750,(R u57 Z3001 57),(R Z3972 u107 107)⟩,⟨Z769,(R Z2034 u56 56),Z3339,Z4059⟩,⟨(R Z1049 u5 5),(R u106 Z2373 106),Z3635,(R Z1049 u5 5)⟩⟩,⟨⟨Z158,Z1518,Z2760,Z3904⟩,⟨Z588,Z1840,(R (R Z3102 u122 122) u123 123),(R Z3992 u84 84)⟩,⟨(R u65 Z840 65),(R u106 Z2161 106),Z3433,(R Z4106 u107 107)⟩,⟨(R u57 Z1245 57),Z2462,Z3690,(R u57 Z1245 57)⟩⟩,⟨⟨(R u7 Z316 7),Z1568,Z2824,Z3930⟩,⟨Z652,(R u37 Z1885 37),(R (R Z3209 u122 122) u125 125),(R Z4012 u86 86)⟩,⟨Z881,Z2242,Z3508,Z4127⟩,⟨(R (R Z1337 u89 89) u122 122),Z2565,Z3780,(R (R Z1337 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1424,Z2650,Z3860⟩,⟨(R Z462 u42 42),(R u96 (R u88 Z1646 88) 96),(R u57 Z2922 57),Z3955⟩,⟨(R u71 Z739 71),Z1957,Z3320,Z4040⟩,⟨(R (R Z966 u84 84) u87 87),Z2333,Z3577,Z4159⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1496 u89 89) u125 125),(R u120 Z2685 120),Z3888⟩,⟨Z514,(R u106 Z1758 106),(R u57 Z3011 57),Z3977⟩,⟨(R Z782 u32 32),(R u120 Z2051 120),Z3384,Z4064⟩,⟨Z1083,Z2383,Z3651,Z1083⟩⟩,⟨⟨Z182,(R u96 Z1529 96),Z2773,Z3915⟩,⟨Z596,Z1857,(R u57 Z3111 57),(R Z3997 u84 84)⟩,⟨Z864,(R Z2193 u41 41),Z3443,Z4111⟩,⟨(R u57 Z1253 57),(R Z2485 u128 128),Z3719,(R u57 Z1253 57)⟩⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u72 72) u87 87),(R Z1577 u32 32),(R u120 Z2834 120),Z3936⟩,⟨Z664,(R u101 Z1896 101),(R u64 Z3221 64),Z4017⟩,⟨Z910,(R u106 Z2262 106),Z3515,Z4131⟩,⟨Z1353,(R (R Z2591 u113 113) u122 122),Z3786,Z1353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1364 u28 28),Z2616,Z3820⟩,⟨(R u1 Z389 1),(R u96 Z1586 96),(R u120 (R u88 Z2895 88) 120),(R Z3941 u86 86)⟩,⟨Z683,(R u37 Z1910 37),(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4026 u107 107)⟩,⟨Z917,Z2267,Z3531,(R Z4145 u107 107)⟩⟩,⟨⟨(R u65 Z63 65),(R u96 Z1433 96),Z2661,Z3866⟩,⟨(R u106 Z482 106),Z1712,(R u57 Z2947 57),(R Z3961 u86 86)⟩,⟨(R u71 Z748 71),(R u101 (R u71 Z1988 71) 101),Z3325,Z4047⟩,⟨(R (R Z995 u24 24) u28 28),(R u106 Z2366 106),Z3593,Z4167⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1505,(R u37 Z2710 37),Z3897⟩,⟨Z546,Z1788,Z3052,(R Z3982 u84 84)⟩,⟨Z797,(R u106 (R u105 Z2147 105) 106),Z3403,Z4091⟩,⟨(R u7 Z1146 7),(R (R Z2434 u107 107) u109 109),Z3661,(R u7 Z1146 7)⟩⟩,⟨⟨Z264,(R u96 Z1539 96),(R u120 Z2790 120),(R Z3923 u107 107)⟩,⟨Z605,Z1870,(R u64 Z3160 64),(R Z4003 u86 86)⟩,⟨Z871,Z2229,Z3458,Z4118⟩,⟨(R Z1311 u28 28),(R u57 Z2497 57),Z3746,(R Z1311 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R Z1389 u89 89) u123 123),(R (R Z2641 u113 113) u123 123),Z3830⟩,⟨Z441,Z1598,(R u120 (R u88 Z2904 88) 120),Z3946⟩,⟨Z702,(R u101 Z1934 101),(R u64 Z3267 64),Z4031⟩,⟨Z924,(R u37 Z2278 37),Z3564,Z4150⟩⟩,⟨⟨(R u65 Z67 65),Z1447,(R u120 Z2674 120),Z3875⟩,⟨Z493,(R Z1734 u42 42),(R u57 Z2953 57),Z3966⟩,⟨Z758,Z2011,Z3333,Z4055⟩,⟨Z1028,Z2370,Z3620,Z1028⟩⟩,⟨⟨Z154,Z1509,(R (R Z2748 u113 113) u125 125),(R Z3901 u86 86)⟩,⟨(R Z570 u28 28),Z1818,(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z3988 u84 84)⟩,⟨Z811,(R u106 Z2154 106),Z3424,Z4101⟩,⟨(R u57 Z1239 57),(R u64 Z2451 64),Z3668,(R u57 Z1239 57)⟩⟩,⟨⟨(R u7 Z305 7),Z1564,(R Z2804 u86 86),Z3927⟩,⟨Z628,(R u37 Z1879 37),(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R Z4009 u86 86) u107 107)⟩,⟨Z878,Z2233,Z3486,Z4122⟩,⟨Z1331,Z2562,Z3775,Z1331⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1393 u89 89) u123 123),(R (R Z2646 u113 113) u123 123),Z3854⟩,⟨Z452,(R u96 (R u88 Z1640 88) 96),(R u57 Z2916 57),(R Z3952 u107 107)⟩,⟨(R u7 Z722 7),(R u101 Z1938 101),Z3317,Z4036⟩,⟨Z940,(R Z2299 u41 41),Z3570,Z4155⟩⟩,⟨⟨Z88,Z1470,(R u120 Z2679 120),Z3880⟩,⟨Z500,(R u106 Z1752 106),(R u57 Z3002 57),Z3973⟩,⟨Z771,(R Z2035 u56 56),Z3341,Z4060⟩,⟨Z1067,(R u106 Z2374 106),Z3641,Z1067⟩⟩,⟨⟨Z160,Z1519,Z2762,Z3905⟩,⟨Z593,Z1842,(R (R Z3103 u123 123) u128 128),(R Z3993 u84 84)⟩,⟨(R u65 Z843 65),(R (R u106 Z2169 106) u122 122),Z3436,Z4107⟩,⟨(R u57 Z1248 57),Z2463,Z3696,(R u57 Z1248 57)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1569,(R Z2829 u56 56),Z3933⟩,⟨Z657,(R u37 (R Z1888 u5 5) 37),Z3211,(R Z4014 u86 86)⟩,⟨Z882,Z2243,Z3509,Z4128⟩,⟨(R (R Z1338 u89 89) u122 122),Z2567,Z3782,(R (R Z1338 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u96 Z1426 96),Z2651,Z3861⟩,⟨Z478,(R (R u96 Z1655 96) u128 128),(R u57 Z2923 57),Z3957⟩,⟨(R u71 Z740 71),(R u37 (R u7 Z1962 7) 37),Z3321,(R Z4042 u107 107)⟩,⟨(R (R Z991 u24 24) u28 28),Z2339,Z3578,Z4160⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1497 u125 125),Z2687,Z3889⟩,⟨Z515,(R Z1761 u97 97),(R u57 Z3012 57),Z3978⟩,⟨(R u96 Z787 96),(R u120 Z2054 120),Z3385,Z4079⟩,⟨(R Z1097 u24 24),Z2388,Z3652,(R Z1097 u24 24)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R u96 Z1530 96),(R Z2774 u56 56),Z3916⟩,⟨Z597,Z1865,(R u57 Z3112 57),(R Z3998 u84 84)⟩,⟨Z865,(R Z2194 u41 41),Z3445,Z4112⟩,⟨(R u57 Z1254 57),(R Z2486 u128 128),Z3721,(R u57 Z1254 57)⟩⟩,⟨⟨(R u7 Z339 7),(R u96 Z1580 96),(R u120 Z2837 120),Z3937⟩,⟨Z665,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z3237,Z4018⟩,⟨(R (R Z911 u84 84) u86 86),(R u106 Z2263 106),Z3519,(R Z4140 u107 107)⟩,⟨Z1355,(R (R Z2592 u113 113) u122 122),Z3789,Z1355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R Z1365 u28 28),Z2618,Z3821⟩,⟨(R u1 Z398 1),(R u96 Z1589 96),(R u120 Z2897 120),Z3942⟩,⟨Z699,(R u37 Z1911 37),(R (R Z3262 u123 123) u128 128),Z4027⟩,⟨Z919,Z2268,Z3534,(R Z4146 u107 107)⟩⟩,⟨⟨(R u65 Z64 65),Z1436,Z2662,Z3868⟩,⟨(R u106 Z484 106),Z1724,(R u57 Z2948 57),Z3962⟩,⟨(R u71 Z749 71),(R u101 (R u71 Z1997 71) 101),Z3326,Z4048⟩,⟨(R (R Z996 u24 24) u28 28),(R u106 Z2367 106),Z3595,(R (R Z996 u24 24) u28 28)⟩⟩,⟨⟨Z141,Z1506,(R u101 Z2729 101),Z3898⟩,⟨Z555,(R (R Z1813 u97 97) u107 107),(R u64 Z3064 64),(R Z3983 u84 84)⟩,⟨(R u96 Z800 96),(R u106 (R u105 Z2148 105) 106),Z3408,Z4093⟩,⟨(R u7 Z1148 7),Z2435,Z3663,(R u7 Z1148 7)⟩⟩,⟨⟨Z267,(R u96 Z1542 96),(R u120 Z2791 120),(R Z3924 u107 107)⟩,⟨Z609,(R u37 Z1873 37),(R u64 Z3172 64),(R Z4005 u86 86)⟩,⟨Z875,Z2230,Z3469,Z4119⟩,⟨(R Z1312 u28 28),(R u57 Z2499 57),Z3756,(R Z1312 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1390 u89 89) u123 123),(R (R Z2642 u113 113) u123 123),Z3833⟩,⟨Z443,(R u96 Z1633 96),(R (R u120 Z2906 120) u128 128),Z3948⟩,⟨Z704,(R u101 Z1935 101),(R u64 Z3270 64),Z4032⟩,⟨Z926,(R u37 Z2285 37),Z3566,Z4151⟩⟩,⟨⟨(R u65 Z68 65),Z1461,Z2675,Z3876⟩,⟨Z496,(R Z1737 u42 42),(R u57 Z2955 57),Z3968⟩,⟨Z759,Z2022,Z3335,(R Z4057 u107 107)⟩,⟨Z1032,Z2371,Z3632,Z1032⟩⟩,⟨⟨Z155,Z1510,Z2753,(R Z3902 u86 86)⟩,⟨(R Z571 u28 28),Z1822,(R (R (R Z3100 u122 122) u123 123) u128 128),(R Z3989 u84 84)⟩,⟨(R u1 Z814 1),(R u106 Z2156 106),Z3427,Z4103⟩,⟨(R u57 Z1242 57),(R u64 Z2455 64),Z3670,(R u57 Z1242 57)⟩⟩,⟨⟨(R u7 Z306 7),Z1565,Z2806,Z3928⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),(R u37 Z1880 37),(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z4010 u86 86)⟩,⟨Z879,Z2240,Z3500,Z4123⟩,⟨(R Z1335 u89 89),Z2563,Z3776,(R Z1335 u89 89)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u96 Z1421 96),Z2647,Z3858⟩,⟨Z454,(R u96 (R u88 Z1643 88) 96),(R u57 Z2918 57),Z3953⟩,⟨(R u71 Z733 71),(R u101 Z1939 101),Z3318,Z4038⟩,⟨Z958,Z2329,Z3572,Z4156⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1472,Z2681,Z3881⟩,⟨Z503,(R u106 Z1753 106),(R u57 Z3003 57),Z3974⟩,⟨Z773,Z2048,Z3352,Z4062⟩,⟨(R (R (R Z1070 u69 69) u86 86) u87 87),Z2375,Z3644,(R (R (R Z1070 u69 69) u86 86) u87 87)⟩⟩,⟨⟨Z161,Z1520,Z2771,Z3906⟩,⟨Z594,Z1843,(R u57 Z3106 57),(R Z3994 u84 84)⟩,⟨(R u65 Z849 65),Z2179,Z3437,Z4108⟩,⟨(R u57 Z1250 57),(R Z2482 u128 128),Z3716,(R u57 Z1250 57)⟩⟩,⟨⟨(R u71 Z327 71),Z1571,(R Z2830 u56 56),Z3934⟩,⟨Z659,(R u101 Z1889 101),(R u64 Z3219 64),(R Z4015 u86 86)⟩,⟨Z883,(R u106 Z2260 106),Z3512,Z4129⟩,⟨(R (R Z1339 u89 89) u122 122),(R (R Z2588 u113 113) u122 122),Z3783,(R (R Z1339 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u96 Z1427 96),Z2655,Z3862⟩,⟨(R u106 Z479 106),(R u37 (R u1 Z1666 1) 37),(R u57 Z2925 57),Z3958⟩,⟨(R u71 Z742 71),(R u37 (R u7 Z1971 7) 37),Z3322,Z4043⟩,⟨(R (R Z992 u24 24) u28 28),Z2345,Z3579,Z4161⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1498 u89 89) u125 125),(R u120 Z2690 120),Z3890⟩,⟨Z525,Z1765,(R u57 Z3013 57),Z3979⟩,⟨(R u96 Z790 96),(R Z2059 u72 72),Z3386,Z4081⟩,⟨(R Z1098 u24 24),Z2389,Z3653,(R Z1098 u24 24)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z1533,(R u120 Z2780 120),Z3917⟩,⟨Z598,Z1866,(R u57 Z3118 57),(R Z3999 u86 86)⟩,⟨Z866,Z2195,Z3446,Z4113⟩,⟨Z1288,(R Z2487 u128 128),Z3722,Z1288⟩⟩,⟨⟨(R u7 Z341 7),(R u96 Z1582 96),Z2843,Z3938⟩,⟨Z673,Z1905,Z3257,Z4022⟩,⟨(R (R Z912 u84 84) u86 86),(R u106 Z2264 106),Z3522,(R Z4141 u107 107)⟩,⟨Z1361,(R Z2593 u122 122),Z3791,Z1361⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z1366 u28 28),Z2619,Z3823⟩,⟨(R Z410 u41 41),Z1592,(R u120 (R u88 Z2898 88) 120),Z3943⟩,⟨Z700,(R u37 Z1913 37),(R (R Z3263 u123 123) u125 125),Z4028⟩,⟨Z921,Z2269,Z3536,Z4147⟩⟩,⟨⟨(R u65 Z65 65),(R u96 Z1439 96),Z2663,Z3873⟩,⟨(R u106 Z485 106),Z1728,(R u57 Z2950 57),Z3963⟩,⟨(R u71 Z751 71),(R u101 (R u71 Z1999 71) 101),Z3327,Z4049⟩,⟨Z1023,(R u106 Z2368 106),Z3596,Z1023⟩⟩,⟨⟨Z152,Z1507,(R u101 Z2736 101),(R Z3899 u84 84)⟩,⟨Z568,(R Z1814 u97 97),(R Z3076 u28 28),(R Z3985 u84 84)⟩,⟨(R u96 Z803 96),(R u106 (R u105 Z2150 105) 106),Z3410,Z4097⟩,⟨(R u7 Z1149 7),(R u64 Z2443 64),Z3665,(R u7 Z1149 7)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u86 86),(R Z1551 u86 86),(R u120 Z2793 120),Z3925⟩,⟨(R Z621 u5 5),(R u37 Z1875 37),Z3183,(R Z4006 u86 86)⟩,⟨Z876,Z2231,Z3477,Z4120⟩,⟨Z1313,(R u57 Z2503 57),Z3762,Z1313⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1391 u89 89) u123 123),(R Z2643 u113 113),Z3839⟩,⟨Z446,(R u96 (R u88 Z1634 88) 96),(R u57 Z2914 57),Z3949⟩,⟨(R u7 Z716 7),(R u101 Z1936 101),(R u64 Z3276 64),Z4033⟩,⟨Z932,(R u37 Z2290 37),Z3568,Z4152⟩⟩,⟨⟨(R u65 Z69 65),Z1467,Z2676,Z3877⟩,⟨Z497,(R u106 Z1749 106),(R u57 Z3000 57),Z3970⟩,⟨Z765,Z2029,Z3337,Z4058⟩,⟨(R Z1046 u5 5),(R u106 Z2372 106),Z3633,(R Z1046 u5 5)⟩⟩,⟨⟨Z157,Z1517,Z2758,Z3903⟩,⟨(R Z572 u28 28),Z1839,(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R Z3991 u84 84) u107 107)⟩,⟨Z833,(R u106 Z2158 106),Z3432,Z4104⟩,⟨(R u57 Z1244 57),Z2457,Z3689,(R u57 Z1244 57)⟩⟩,⟨⟨(R u7 Z315 7),Z1566,Z2817,Z3929⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),(R u37 Z1883 37),(R (R Z3208 u125 125) u128 128),(R Z4011 u86 86)⟩,⟨Z880,Z2241,Z3503,Z4126⟩,⟨(R (R Z1336 u89 89) u122 122),Z2564,Z3778,(R (R Z1336 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1423,Z2649,Z3859⟩,⟨Z457,(R u96 Z1644 96),(R u57 Z2920 57),Z3954⟩,⟨(R u71 Z736 71),(R u101 Z1941 101),Z3319,Z4039⟩,⟨(R (R Z964 u84 84) u87 87),Z2332,Z3574,Z4157⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1495 u89 89) u125 125),(R u120 Z2684 120),Z3883⟩,⟨Z509,(R u106 Z1755 106),(R u57 Z3010 57),Z3975⟩,⟨Z776,(R u120 Z2049 120),Z3382,Z4063⟩,⟨(R (R (R Z1072 u69 69) u86 86) u87 87),Z2382,Z3645,(R (R (R Z1072 u69 69) u86 86) u87 87)⟩⟩,⟨⟨Z162,(R u96 Z1527 96),Z2772,Z3908⟩,⟨Z595,Z1856,(R u57 Z3110 57),(R Z3996 u84 84)⟩,⟨(R (R Z859 u89 89) u113 113),(R Z2191 u41 41),Z3439,Z4109⟩,⟨(R u57 Z1251 57),(R Z2484 u128 128),Z3718,(R u57 Z1251 57)⟩⟩,⟨⟨(R u71 Z331 71),Z1572,(R u120 Z2833 120),Z3935⟩,⟨Z661,(R u101 Z1892 101),(R u64 Z3220 64),(R Z4016 u86 86)⟩,⟨Z899,(R u106 Z2261 106),Z3514,Z4130⟩,⟨Z1341,(R (R Z2589 u113 113) u122 122),Z3784,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1430,Z2656,Z3863⟩,⟨Z480,(R u37 (R u1 Z1672 1) 37),(R u57 Z2927 57),Z3959⟩,⟨(R u71 Z745 71),(R u37 (R u7 Z1973 7) 37),Z3323,Z4044⟩,⟨(R Z993 u24 24),Z2349,Z3589,Z4165⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1499 u89 89) u125 125),(R Z2697 u84 84),Z3895⟩,⟨(R (R Z541 u73 73) u107 107),Z1773,(R u57 Z3014 57),(R (R Z3980 u84 84) u86 86)⟩,⟨(R u96 Z794 96),(R u106 (R u105 Z2144 105) 106),Z3388,(R Z4087 u107 107)⟩,⟨Z1101,Z2418,Z3656,Z1101⟩⟩,⟨⟨Z247,Z1536,(R u120 Z2781 120),Z3919⟩,⟨Z599,Z1868,(R u57 Z3123 57),(R Z4000 u86 86)⟩,⟨Z868,Z2223,Z3454,(R Z4116 u107 107)⟩,⟨(R Z1309 u28 28),(R u57 Z2490 57),Z3724,(R Z1309 u28 28)⟩⟩,⟨⟨(R u7 Z343 7),(R u96 Z1583 96),(R u120 (R u88 Z2889 88) 120),Z3939⟩,⟨Z675,(R u37 Z1906 37),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4023⟩,⟨(R (R Z913 u84 84) u86 86),(R u106 Z2265 106),Z3524,(R Z4142 u107 107)⟩,⟨(R Z1362 u28 28),Z2594,Z3792,(R Z1362 u28 28)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
