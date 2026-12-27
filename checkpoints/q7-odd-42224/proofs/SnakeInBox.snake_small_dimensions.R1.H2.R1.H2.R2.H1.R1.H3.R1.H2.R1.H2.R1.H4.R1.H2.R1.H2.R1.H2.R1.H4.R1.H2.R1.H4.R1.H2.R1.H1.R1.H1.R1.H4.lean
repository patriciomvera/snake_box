import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2226918 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 6376054867) (lf 3162383) (lf 15436734566)) (node (lf 120956816408716) (lf 123710025195735) (lf 3309933) (lf 120956816408716)) (node (lf 11216124826914795126800) (lf 68727060930605) (lf 360472) (lf 11216124826914795126800)) (node (lf 1646665) (lf 17114783959) (lf 983094) (lf 1646665))) (node (node (lf 13691388045) (lf 8120885273) (lf 3359011) (lf 139652204838996)) (node (lf 14966841503) (lf 9445746397716005126304) (lf 3424633) (lf 14966841503)) (node (lf 1126004372998013082) (lf 132507192090855) (lf 16912449560) (lf 1126004372998013082)) (node (lf 1925327) (lf 17114816731) (lf 1695808) (lf 1925327))) (node (node (lf 82209907429036952849055752) (lf 14967070931) (lf 3277119) (lf 983140)) (node (lf 10699552943005631823907) (lf 1108016365720846534) (lf 3441023) (lf 10699552943005631823907)) (node (lf 69823350956087) (lf 1153054011731837136) (lf 131951865233436) (lf 69823350956087)) (node (lf 778319) (lf 2089087) (lf 14362894422) (lf 778319))) (node (node (lf 1677910025) (lf 139103053766813) (lf 3178833) (lf 1677910025)) (node (lf 11068532865974057410572) (lf 7449960491) (lf 14227767303) (lf 11068532865974057410572)) (node (lf 565315) (lf 2023635) (lf 15435874348) (lf 565315)) (node (lf 6107603027) (lf 141304359002353) (lf 116561655005256) (lf 6107603027)))) (node (node (node (lf 4630585349) (lf 1108007568553951382) (lf 3293455) (lf 1695864)) (node (lf 4228128799) (lf 140202699612375) (lf 3342703) (lf 4228128799)) (node (lf 34638307581975) (lf 110016382146554406048989228) (lf 548888) (lf 34638307581975)) (node (lf 13960290502) (lf 8523849851) (lf 12482895930) (lf 13960290502))) (node (node (lf 9961593105864873607174) (lf 5704851481) (lf 3326247) (lf 131955757547606)) (node (lf 53330676293663) (lf 6913040483) (lf 3187075) (lf 53330676293663)) (node (lf 68723570860077) (lf 132507192058031) (lf 102265050841116) (lf 68723570860077)) (node (lf 6241787981) (lf 2072701) (lf 819264) (lf 6241787981))) (node (node (lf 10403111059) (lf 68725718605853) (lf 3440961) (lf 15436021862)) (node (lf 1400875) (lf 135255904018630) (lf 10469212167) (lf 1400875)) (node (lf 69823216705583) (lf 140753663541456) (lf 442412) (lf 69823216705583)) (node (lf 1827023) (lf 14093884496544365527102) (lf 1597540) (lf 1827023))) (node (node (lf 10404369013426501148690) (lf 139103322218701) (lf 3211615) (lf 10404369013426501148690)) (node (lf 3154468903) (lf 15906726059) (lf 15033491552) (lf 3154468903)) (node (lf 1728707) (lf 137455464104146) (lf 17046683692) (lf 1728707)) (node (lf 14295916691) (lf 141304291786976) (lf 126457259802696) (lf 14295916691)))) (node (node (node (lf 1237127) (lf 6510272597) (lf 3522841) (lf 17047347326)) (node (lf 4228112407) (lf 1843297) (lf 3482023) (lf 4228112407)) (node (lf 11437512784544503480342) (lf 138554371817676) (lf 1695768) (lf 11437512784544503480342)) (node (lf 745551) (lf 8523833451) (lf 123157785346106) (lf 745551))) (node (node (lf 1302663) (lf 8120967193) (lf 3178801) (lf 15033204832)) (node (lf 35736342700049) (lf 13134568226422340206660) (lf 3416479) (lf 35736342700049)) (node (lf 68723839311901) (lf 1974385) (lf 109961632350236) (lf 68723839311901)) (node (lf 15906513101) (lf 1711436585126035516) (lf 16912449600) (lf 15906513101))) (node (node (lf 46730922074117) (lf 68725718556701) (lf 3547567) (lf 138554572243056)) (node (lf 15704899755) (lf 57731273498697) (lf 1105974) (lf 15704899755)) (node (lf 105015844126878) (lf 974899) (lf 1597484) (lf 105015844126878)) (node (lf 62128917192777) (lf 140204578693311) (lf 16107724912) (lf 62128917192777))) (node (node (lf 981886983952621714) (lf 121510330736797) (lf 3342687) (lf 981886983952621714)) (node (lf 12819226795) (lf 9224444023324234498218) (lf 15436144742) (lf 12819226795)) (node (lf 97926681079912863791333380) (lf 8121147479) (lf 647222) (lf 97926681079912863791333380)) (node (lf 6241820741) (lf 3252619) (lf 139651399532616) (lf 6241820741)))) (node (node (node (lf 15944059559941) (lf 8120967255) (lf 3391773) (lf 126458065109076)) (node (lf 14966595743) (lf 123710025212113) (lf 3424627) (lf 14966595743)) (node (lf 105015911211163) (lf 69826572574767) (lf 819224) (lf 105015911211163)) (node (lf 1695949) (lf 16980599019) (lf 138550948364346) (lf 1695949))) (node (node (lf 927837191354318982) (lf 6376087579) (lf 3522871) (lf 138553498501216)) (node (lf 123705863938193) (lf 1892455) (lf 3539325) (lf 123705863938193)) (node (lf 35738356244511) (lf 13577312605488510795824) (lf 117658213859356) (lf 35738356244511)) (node (lf 15906611405) (lf 140754468946156) (lf 1597519) (lf 15906611405))) (node (node (lf 47832447000599) (lf 139103322218715) (lf 3195211) (lf 139654889193596)) (node (lf 59926672416781) (lf 62129454227529) (lf 13422878792) (lf 59926672416781)) (node (lf 1441187619047702576) (lf 811059) (lf 14227767340) (lf 1441187619047702576)) (node (lf 123709085524113) (lf 9445881521099733975230) (lf 17046683715) (lf 123709085524113))) (node (node (lf 85837127663781805736230924) (lf 69825498701915) (lf 3424613) (lf 85837127663781805736230924)) (node (lf 62126769446959) (lf 68726792478765) (lf 16912539772) (lf 62126769446959)) (node (lf 127008023060679) (lf 8523800631) (lf 15033172022) (lf 127008023060679)) (node (lf 14295908548) (lf 3482023) (lf 15034081376) (lf 14295908548))))) (node (node (node (node (lf 1204359) (lf 6376054807) (lf 3211535) (lf 16107044943)) (node (lf 120957017759884) (lf 140202833862875) (lf 3211631) (lf 120957017759884)) (node (lf 3959873587) (lf 62129722466349) (lf 442392) (lf 3959873587)) (node (lf 114912455614661) (lf 16577781975) (lf 16912449590) (lf 114912455614661))) (node (node (lf 647185) (lf 8120967253) (lf 3211559) (lf 123159664394326)) (node (lf 1318945) (lf 1153045214564843680) (lf 3449251) (lf 1318945)) (node (lf 35738222026797) (lf 140203907735787) (lf 17046683672) (lf 35738222026797)) (node (lf 1925339) (lf 17114816699) (lf 14227767360) (lf 1925339))) (node (node (lf 10805715085) (lf 9224371956933029675162) (lf 3350935) (lf 16912449636)) (node (lf 56628540137507) (lf 135255904018658) (lf 3539327) (lf 56628540137507)) (node (lf 69823350956079) (lf 140753663541484) (lf 10469965852) (lf 69823350956079)) (node (lf 909391) (lf 14093884496544902529118) (lf 15033172035) (lf 909391))) (node (node (lf 10330320810210796666888) (lf 123709890928845) (lf 3391829) (lf 10330320810210796666888)) (node (lf 3288719399) (lf 16040960235) (lf 14228185172) (lf 3288719399)) (node (lf 811075) (lf 2056419) (lf 16107044908) (lf 811075)) (node (lf 5704933395) (lf 141304359002337) (lf 117661166649416) (lf 5704933395)))) (node (node (node (lf 73735) (lf 1108003719927611542) (lf 3326223) (lf 16912449615)) (node (lf 6375612447) (lf 8265145767599913156766) (lf 3408241) (lf 6375612447)) (node (lf 11437260579116744491030) (lf 139104396091627) (lf 1597464) (lf 11437260579116744491030)) (node (lf 13960290500) (lf 8389615723) (lf 13893058618) (lf 13960290500))) (node (node (lf 1187975) (lf 8120868889) (lf 3195179) (lf 14362280022)) (node (lf 35736342732825) (lf 6778806307) (lf 3219847) (lf 35736342732825)) (node (lf 68723570860061) (lf 140203907735727) (lf 10469507100) (lf 68723570860061)) (node (lf 6241755205) (lf 1711436586065690716) (lf 15435874368) (lf 6241755205))) (node (node (lf 115459056910483) (lf 68725987057749) (lf 3473729) (lf 138553901154406)) (node (lf 32438747504683) (lf 1108016365720846534) (lf 10470088732) (lf 32438747504683)) (node (lf 96114251522628260181950494) (lf 140753663525072) (lf 12482723884) (lf 96114251522628260181950494)) (node (lf 1958095) (lf 14093884494345342271550) (lf 15435874371) (lf 1958095))) (node (node (lf 102815008792731) (lf 123709890863261) (lf 3244383) (lf 102815008792731)) (node (lf 7449468971) (lf 16040943843) (lf 819207) (lf 7449468971)) (node (lf 1859779) (lf 2023543) (lf 524342) (lf 1859779)) (node (lf 14698602707) (lf 141304157569248) (lf 131954818023496) (lf 14698602707)))) (node (node (node (lf 1630343) (lf 5839167561) (lf 3195163) (lf 117661971955796)) (node (lf 10805829787) (lf 6510321697) (lf 3539313) (lf 10805829787)) (node (lf 1531963) (lf 1957999) (lf 14227767320) (lf 1531963)) (node (lf 876623) (lf 8523833435) (lf 126456320278586) (lf 876623))) (node (node (lf 1433735) (lf 8120770585) (lf 3359031) (lf 126458870415456)) (node (lf 53330676293657) (lf 1603340847951945826) (lf 3441021) (lf 53330676293657)) (node (lf 68723570745373) (lf 62129722695729) (lf 10469629980) (lf 68723570745373)) (node (lf 14027432077) (lf 141304224768221) (lf 17046683712) (lf 14027432077))) (node (node (lf 1237015) (lf 68725718491165) (lf 3178821) (lf 139654083887216)) (node (lf 26941055131661) (lf 66528037642343) (lf 12483354682) (lf 26941055131661)) (node (lf 139650795946142) (lf 1007715) (lf 13422362668) (lf 139650795946142)) (node (lf 101553901283135817486237712) (lf 140203773386943) (lf 983107) (lf 101553901283135817486237712))) (node (node (lf 1286173) (lf 139103053717661) (lf 3490145) (lf 1286173)) (node (lf 16040452267) (lf 1941613) (lf 16107233392) (lf 16040452267)) (node (lf 117111747322053) (lf 8121147447) (lf 1695798) (lf 117111747322053)) (node (lf 12544200348022960848916) (lf 3285391) (lf 14227767375) (lf 12544200348022960848916)))) (node (node (node (lf 24740957921293) (lf 6510272537) (lf 3440925) (lf 131955623329876)) (node (lf 10671579287) (lf 1153045214564942032) (lf 3252619) (lf 10671579287)) (node (lf 137451705688234) (lf 69826438324327) (lf 15435874328) (lf 137451705688234)) (node (lf 1794253) (lf 16980599003) (lf 1597504) (lf 1794253))) (node (node (lf 1187857) (lf 6107586587) (lf 3359035) (lf 139653010145376)) (node (lf 88521290514576) (lf 61029942616103) (lf 3359103) (lf 88521290514576)) (node (lf 69823350956091) (lf 13577312605488242360368) (lf 123155772080156) (lf 69823350956091)) (node (lf 1695823) (lf 140754468946140) (lf 14227767363) (lf 1695823))) (node (node (lf 86871553228934) (lf 123709890977949) (lf 3260747) (lf 86871553228934)) (node (lf 11068532865974057410602) (lf 66527500738633) (lf 1695751) (lf 11068532865974057410602)) (node (lf 1441187619047702560) (lf 13651140118577370775602) (lf 14362001452) (lf 1441187619047702560)) (node (lf 132505178546321) (lf 9445881521099197104318) (lf 17047249022) (lf 132505178546321))) (node (node (lf 87971467575436) (lf 69825498701855) (lf 3457381) (lf 87971467575436)) (node (lf 35737416605713) (lf 68727060930661) (lf 17046683655) (lf 35737416605713)) (node (lf 7896134315035445444742) (lf 7986798647) (lf 819254) (lf 7896134315035445444742)) (node (lf 120960574963908) (lf 3547567) (lf 819279) (lf 120960574963908))))) (node (node (node (node (lf 1597587) (lf 1108007568553951430) (lf 3244303) (lf 16107823216)) (node (lf 2214846491) (lf 140202833862871) (lf 3285391) (lf 2214846491)) (node (lf 3691405347) (lf 68726792429613) (lf 12482723864) (lf 3691405347)) (node (lf 114362699792580) (lf 206716307161192) (lf 17046683702) (lf 114362699792580))) (node (node (lf 647199) (lf 6510256153) (lf 3227943) (lf 14362116182)) (node (lf 35736342749213) (lf 1153045214430625952) (lf 3473785) (lf 35736342749213)) (node (lf 35738222026781) (lf 132507192090799) (lf 10469343260) (lf 35738222026781)) (node (lf 1053962173398220994) (lf 16846250171) (lf 14362001472) (lf 1053962173398220994))) (node (node (lf 14027071633) (lf 1810525) (lf 3375425) (lf 17046683748)) (node (lf 56628540203047) (lf 130857387704518) (lf 196615) (lf 56628540203047)) (node (lf 34638576148511) (lf 132507124990160) (lf 138548935098396) (lf 34638576148511)) (node (lf 1712335) (lf 14093884496544902529086) (lf 15033983072) (lf 1712335))) (node (node (lf 1269787) (lf 139103322218709) (lf 3424597) (lf 1269787)) (node (lf 4228259887) (lf 15906726115) (lf 14362001415) (lf 4228259887)) (node (lf 1614019) (lf 2056403) (lf 983084) (lf 1614019)) (node (lf 14430150867) (lf 141304358904033) (lf 123158724870216) (lf 14430150867)))) (node (node (node (lf 188423) (lf 1108007568553853078) (lf 3490065) (lf 16913129596)) (node (lf 2080595991) (lf 9371954918371161129118) (lf 3441009) (lf 2080595991)) (node (lf 11437512784544503578662) (lf 139104396091597) (lf 13422362648) (lf 11437512784544503578662)) (node (lf 647245) (lf 8389615707) (lf 116560715481146) (lf 647245))) (node (node (lf 1302673) (lf 8120967241) (lf 3391789) (lf 138552827412566)) (node (lf 35736342732817) (lf 15772475619) (lf 3375485) (lf 35736342732817)) (node (lf 35738221912093) (lf 140203773485287) (lf 10469531676) (lf 35738221912093)) (node (lf 7315628109) (lf 1711436586065690684) (lf 16107044928) (lf 7315628109))) (node (node (lf 46730922074131) (lf 68725987057693) (lf 3506497) (lf 139653412798566)) (node (lf 10994736874783114616866) (lf 62129454243941) (lf 360455) (lf 10994736874783114616866)) (node (lf 140200551866543) (lf 1007735) (lf 524332) (lf 140200551866543)) (node (lf 1712209) (lf 141304358887647) (lf 15436636262) (lf 1712209))) (node (node (lf 102814874558611) (lf 139103322218653) (lf 3277151) (lf 102814874558611)) (node (lf 7449468967) (lf 16040943787) (lf 1106020) (lf 7449468967)) (node (lf 1613893) (lf 8523817079) (lf 1597494) (lf 1613893)) (node (lf 14430134419) (lf 3195139) (lf 13422755912) (lf 14430134419)))) (node (node (node (lf 9740205138888510980100) (lf 8120885333) (lf 3277083) (lf 123159530176596)) (node (lf 10805829783) (lf 53332555735073) (lf 3359091) (lf 10805829783)) (node (lf 94905178124558541550665770) (lf 69826572574827) (lf 14362001432) (lf 94905178124558541550665770)) (node (lf 876635) (lf 8523833403) (lf 131953878499386) (lf 876635))) (node (node (lf 1695903) (lf 6376104027) (lf 3408183) (lf 131956428636256)) (node (lf 87046200935750735069642768) (lf 1603338648727339076) (lf 3473789) (lf 87046200935750735069642768)) (node (lf 1564735) (lf 13577312605488510992464) (lf 13892812828) (lf 1564735)) (node (lf 14832738501) (lf 141304224653533) (lf 13423370312) (lf 14832738501))) (node (node (lf 30238247673875) (lf 105180088500219139439820828) (lf 3342661) (lf 16912449656)) (node (lf 59926672416811) (lf 66527500755017) (lf 1105984) (lf 59926672416811)) (node (lf 35738356162593) (lf 1007699) (lf 647212) (lf 35738356162593)) (node (lf 132506252353741) (lf 9445881521099734106334) (lf 1597560) (lf 132506252353741))) (node (node (lf 85837127663781805736280084) (lf 139103053652125) (lf 3514795) (lf 85837127663781805736280084)) (node (lf 16040583343) (lf 68727060930667) (lf 983047) (lf 16040583343)) (node (lf 112163609419970) (lf 8523800679) (lf 14227767350) (lf 112163609419970)) (node (lf 120960574963908) (lf 3350935) (lf 14228774996) (lf 120960574963908)))) (node (node (node (lf 24740957888517) (lf 8120885321) (lf 3522845) (lf 14228062292)) (node (lf 12819095703) (lf 1013431976714698912) (lf 3375481) (lf 12819095703)) (node (lf 137451705688218) (lf 69826438291503) (lf 16107044888) (lf 137451705688218)) (node (lf 1925325) (lf 16980598971) (lf 13422362688) (lf 1925325))) (node (node (lf 3288604689) (lf 14967087323) (lf 3391803) (lf 15435874404)) (node (lf 123156108132496) (lf 108203214782563847118798918) (lf 3383707) (lf 123156108132496)) (node (lf 35738356211759) (lf 13577312604388730732592) (lf 10469802012) (lf 35738356211759)) (node (lf 663631) (lf 139105000063196) (lf 14228676692) (lf 663631))) (node (node (lf 117658348609670) (lf 139103053766869) (lf 3293515) (lf 117658348609670)) (node (lf 11068532859376786292748) (lf 66528037642313) (lf 1105999) (lf 11068532859376786292748)) (node (lf 1441187619047604256) (lf 2056439) (lf 15033172012) (lf 1441187619047604256)) (node (lf 132506252353681) (lf 9445881518900173848766) (lf 13422420040) (lf 132506252353681))) (node (node (lf 120957017759898) (lf 69825364451415) (lf 3359079) (lf 120957017759898)) (node (lf 62126769446957) (lf 62129722662957) (lf 17046757502) (lf 62126769446957)) (node (lf 8486430125394151096454) (lf 7986667575) (lf 15435874358) (lf 8486430125394151096454)) (node (lf 14765695172) (lf 3178761) (lf 1695844) (lf 14765695172))))) (node (node (node (node (lf 13020315782) (lf 999917328870719638) (lf 3260687) (lf 983119)) (node (lf 2214846487) (lf 140202833862815) (lf 3309935) (lf 2214846487)) (node (lf 3691405331) (lf 68726792233005) (lf 524312) (lf 3691405331)) (node (lf 114362699792580) (lf 2056315) (lf 13087752250) (lf 114362699792580))) (node (node (lf 647215) (lf 8120868937) (lf 3260711) (lf 126458199326806)) (node (lf 35736342749209) (lf 1859683) (lf 3539321) (lf 35736342749209)) (node (lf 68723839311931) (lf 140203907735783) (lf 10469425180) (lf 68723839311931)) (node (lf 1679437) (lf 16846119099) (lf 15033172032) (lf 1679437))) (node (node (lf 1812127763) (lf 68725718605909) (lf 3408193) (lf 131956831289446)) (node (lf 10847144907794593103878) (lf 135255434215622) (lf 1105944) (lf 10847144907794593103878)) (node (lf 69823216705591) (lf 1153054011731837136) (lf 139648446742556) (lf 69823216705591)) (node (lf 1695943) (lf 14093884496544902398014) (lf 819267) (lf 1695943))) (node (node (lf 10404368998033204142098) (lf 123709890928797) (lf 3277149) (lf 10404368998033204142098)) (node (lf 7449485359) (lf 16846266603) (lf 14362402902) (lf 7449485359)) (node (lf 1630403) (lf 1859795) (lf 16912449580) (lf 1630403)) (node (lf 14698586323) (lf 141304224686305) (lf 13422592072) (lf 14698586323)))) (node (node (node (lf 319495) (lf 9076798001593970114710) (lf 3424537) (lf 17046683727)) (node (lf 4228112411) (lf 9371950412022486253726) (lf 3457393) (lf 4228112411)) (node (lf 11437512784544503578646) (lf 131957302051020) (lf 647192) (lf 11437512784544503578646)) (node (lf 876621) (lf 8389615675) (lf 117660227125306) (lf 876621))) (node (node (lf 1433745) (lf 6510157849) (lf 3522861) (lf 139652339056726)) (node (lf 53330676293661) (lf 128658297348290) (lf 3391869) (lf 53330676293661)) (node (lf 68723839311917) (lf 8855513644349823500462) (lf 13087506460) (lf 68723839311917)) (node (lf 14832771277) (lf 1711436586065559612) (lf 983104) (lf 14832771277))) (node (node (lf 46731190542357) (lf 68725718556749) (lf 3522881) (lf 16107110512)) (node (lf 10994736881380318601250) (lf 66527500755045) (lf 1105964) (lf 10994736881380318601250)) (node (lf 140200551866527) (lf 974947) (lf 548908) (lf 140200551866527)) (node (lf 62127843418129) (lf 140204578824383) (lf 16107044931) (lf 62127843418129))) (node (node (lf 120409073885339) (lf 139103053717709) (lf 3318163) (lf 120409073885339)) (node (lf 7449600047) (lf 15772442795) (lf 15435874311) (lf 7449600047)) (node (lf 55531042021381) (lf 8121147495) (lf 13422362678) (lf 55531042021381)) (node (lf 1744981) (lf 3227907) (lf 138551887888456) (lf 1744981)))) (node (node (node (lf 1155085) (lf 5839167513) (lf 3326235) (lf 14227898452)) (node (lf 12819112095) (lf 12986944728738600452128) (lf 3391859) (lf 12819112095)) (node (lf 94905178124558541550665754) (lf 69826572574823) (lf 15033171992) (lf 94905178124558541550665754)) (node (lf 12175328519692063703106) (lf 17114833147) (lf 12483231802) (lf 12175328519692063703106))) (node (node (lf 1695919) (lf 6241869851) (lf 3424567) (lf 15033368672)) (node (lf 123705863954589) (lf 1603340847951945796) (lf 3506557) (lf 123705863954589)) (node (lf 35738356244535) (lf 13577312605488510992432) (lf 116558702215196) (lf 35738356244535)) (node (lf 15906480325) (lf 1153060609606910172) (lf 1695811) (lf 15906480325))) (node (node (lf 30238650343447) (lf 123709890978005) (lf 3162443) (lf 17046683768)) (node (lf 59927477755949) (lf 66528037642341) (lf 1597575) (lf 59927477755949)) (node (lf 11806208975238779502624) (lf 1007667) (lf 1695788) (lf 11806208975238779502624)) (node (lf 132506252353737) (lf 9445881521099734106302) (lf 16913031292) (lf 132506252353737))) (node (node (lf 85837127663781805736280076) (lf 1826911) (lf 3391845) (lf 85837127663781805736280076)) (node (lf 35737416622125) (lf 68726792478821) (lf 1106040) (lf 35737416622125)) (node (lf 116561924366530) (lf 8523800663) (lf 14362001462) (lf 116561924366530)) (node (lf 14765695186) (lf 3416479) (lf 14362001487) (lf 14765695186)))) (node (node (node (lf 42334217805837) (lf 5839069209) (lf 3178785) (lf 138552693194836)) (node (lf 14966579351) (lf 1153045214564941984) (lf 3408249) (lf 14966579351)) (node (lf 137451504222362) (lf 110620845065368920025317422) (lf 983064) (lf 137451504222362)) (node (lf 1794255) (lf 17114816747) (lf 647232) (lf 1794255))) (node (node (lf 5436088337) (lf 14832853203) (lf 3522875) (lf 16107044964)) (node (lf 2886000675) (lf 131407143526599) (lf 3408255) (lf 2886000675)) (node (lf 35738356211743) (lf 132507192107217) (lf 126454307012636) (lf 35738356211743)) (node (lf 647239) (lf 140754468831452) (lf 14362001475) (lf 647239))) (node (node (lf 2214797335) (lf 121510733455517) (lf 3342667) (lf 2214797335)) (node (lf 90673421238059478307651596) (lf 7315742763) (lf 1695879) (lf 90673421238059478307651596)) (node (lf 1441187618913386528) (lf 2023651) (lf 819244) (lf 1441187618913386528)) (node (lf 1728595) (lf 9408965512754617893054) (lf 13893173320) (lf 1728595))) (node (node (lf 990879889489084556) (lf 105784551419033653416149022) (lf 3424615) (lf 990879889489084556)) (node (lf 62126769446929) (lf 68727060930637) (lf 10469212184) (lf 62126769446929)) (node (lf 8486466157489704943750) (lf 17114783975) (lf 16107044918) (lf 8486466157489704943750)) (node (lf 1761367) (lf 3326217) (lf 15435874383) (lf 1761367))))))
set_option maxRecDepth 524288 in
private def p2226918 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x59e0b3800682d305a4003416582ca001a0b5c16b000d10a62218428882f110c20b43ff88860ffa0cbc46f032d00a62378028884b126c212443d89561162000c4ab000110062548400885f1144217435b89460d6a204c4b108111086258843c808311d4020440d8922123a060c4bd01810d6e24c835a8813125c1ad419788ba065a060c421018101062068040805310240144401880200a2202c40500510f7638783dc87e300341f846cd825e1c0201ac0350d990b1e1c182c68dcf0f8437f4673859e19ca18fc1030dcd031e00780c683a706f40e9417182c205c213fc1c3063d00560e0827e8017002c00a405b8022016a02ec01100b90cbe0e5832e851b0724146417582ca05d2157c16b055d0a3e0e4828e85170724145417f82ce05fa0bdc16702f505f60b3817c8e1b03cc3864049802201220ecc1d900711ca6142829e8e4f0e0c0bc82c0880f101c01443ed86260f7a000c3ed000110fe228843e887712f421d436386c60b0a392c28503ae0a6a391c3a502351c8625d849c8e3f085411585148e3b0a141ef44d38b16134a38dc3130669107e01484010952107a106c1c9038a0a8a103c20706c2083238cc389075d12161c181790419114e2298196880f1214203446786da119a38bc2230456145a388c37106e615da1eec3dd0e2105de0b281768e2b0c9c1a446d387020a1436983d88e2705e4102471186920d2c0dc82e3034908fe11f823d040906be0da81af03090f760b2816703090f6e0ec82a286bb0f741ae83da8e1f072c0e2834889a7134c01c470d85da0342385c06d00f91c261c483c688bf117c0cb46ad85c60d2225ac1e909691a0e1b081f48bb70b3c3224157826e040c0ab868306f90fc602b805507e112d627e85db000d0df602c837d021d11ee25a847a8d4f0bec1d6440f8946103a33dc3970c220e642ed87070c4219ec35683650d4e10460db81f487f70fec2084403880600a2383c3970cae0e5c11585228e0b08ac32b4703824a116a233c3730b09116e055815a80ff0194051807e87e7119c0cb83f308b51c0607e83010e011b2636483ac8e030e3c09b83ad0def1a040ac46f3842a189a363c3c70d8e0eba220c2b306a60eb20a5c0290296101c24284408a631bcc29886f30de21bda37fc32306160d0237bc53b0dee1bf429c81790df21a842a046fd844213fa297c14102b1132e29784cb000d1bee0f381f48df30b5c29e46f78a7e0b3c29e45318a7a0b6c29846b9872e1ae2379c6f307091bd60ed80388de70dcc293445786da0e12229c17108ae12a422946f1846213fa1e5c38907590b1e0bc86b706ce0b1a1e4c3cb069a0f22377c39502291bb61a88357078d1bae30d83e70c291ba6195834888cb128c23246e786f2051c08746e583c2091c0f946e3862e0cd2370c12f0a01116622c81968dbf048c2cc46dd8c7204bc2ae46db825e14922b6c56d000d1b660a6814f00711b5e1f186d5850a0e041ec46d386ca0822368c2730d9f07940fb46cd81261b1608e811f012e1b12365c36703ed142e263850b000d1ab61cc839b03490fe61fc86ac8d930f1c363c4bb09591b160788038883312c420c46c3825a1402360c29b054a026405d46bf836e06d41db46bd872e0eda35dc37f0d730c9c1eb43f988f60e141fc84a48d6f05e41c1820a8d6b19fc0af46b387121ac618283ac8d5f113c0af44b5892212d2356c2a9059e0ad220ec3fb0839122e2458477896211da355c0c9023d1aa60f381f68d4f0ee41df83990cf51a9614286a387020822346c2d7070a19fc0ae444f889e1a341c244138956104a216c4b1085910ae255842a8b7b16f400346a183ae062234fc2d307091a7627185f500711a6e0eb82a48d3307a40254479894611e22c3c58709a6001a213c485084d1a5e0a383c68d2b00a40cb8403095611622dac4d90b6a001a349c1e502da07e2348c26703ed1a3e13983ba8d1309940fb46798d02057a239c47508e519960f2820a88ff128c23f443987f610e225dc4bd0975128625184a08093026c024805a8bd3079410444378982128c21b45e78442178a2efc1e504090fde1fb85ec892b0d6c1d78495097a12b21fbc665064e19e41fb440b84a20eba1fbc5df0bde199419385e90ade0dec2f68385093e0fdc23b85e90aa6179c154868887eb00a41fa840a8d1b0fec253468b822a0eb406a81588d130c14159468581661a12343c68102b51a160ad83af0d03111c257c4b1095d19de0ee82a08bbf19942ef83ba88fb12f423e45df8b6a177c191867b0bc219dc34085e48d071114219c4bd08651a0611185ec8cff1284251844887e3000401483ed0956100a1f7c00107e20fba33ec3fb089d19ee12e826f034919e633785e888c712c4231467784b209a40d2466f859e179a332c3d50bda0e0433786648ceb00b401781508ce70aa4159466f87aa17b433785ef0702178c1b085df0b6a19cc185830d034a096410a85e102ea07d2339c66f077217ba337c3d50bda154c1bf85e906d619bc2f3467183ba0d22337c305055219b616783850cd7127c1fb8477056519a61d68385086312bc258849e820300a40808401095210c2333c0b9016e00e2332c665043208b42f146658c4608742f24663843208c428a46618afa0b4c2bf465f8cbe18f4169863e8cbf0b5c16786468cbb165c2b2864f0cb7048c09b80fd02b1) (q (ReplayFast.packedGroup 6 0xdc2b981990b16196c2ab4199837618340cc83a703420ef201bc19f0b42129c33e80370b16155c07e81230ae6144609b8158806f129c33e85a10aae067c07e81bb0c1a06641d38037026a05640ae812d0a6a09b42fc80b30a2116de2db819e8343067c19881a103320c3a0ddc1bb0b4116de16b85fc89b708ac28841bb8c1218042b985fd033e0bec2db84db03760b5c1b987970cd2129c24f84a506ae0d4c1c5838d0cfa11dc257840d05621e641d881ab027a04fc10686950e7a057a3ccc19f05f615cc2db84db03760b5c3cb849d094e127c219867d08ee12bc087815902b61d8c1d8808701fe03e40d586948f2f0b5c3c342ff85fe0ec23a7c2ff0cdb094c1d8460586020eb2060c2ab0181072e3a7833a833f067c30281c503960d1201bc0370342034408d4479860a1df4168c4b308f20b42311c0a30541180609785568adb040c2b64051870201422eac2650535071e07d8694833f06840cc8311038e1804179819f03421754304848b85520dbc3364351825e1d7434086b28223122c311410b82220d44085434f86b20d3c08644318862115a3cac6410c9e0bec32a468f873a1a3a14ec26705391e4e17d82b684e305cc13881f48f230ee40dc83ba8f1f0d341d6478d8cae18dc1f2864e8f1701f40408043004115b60a3856c89170c5c245478984da1c1c1dd41b1869206c41a1472385d21c8a20fc1410af502d620f80b48d1309741db45c583ca1a22238c3a3073e0e842e241c7838e072c162420d81fe11c20ecc20d03b109e60e082788e87183c3a144818a6612023c3c37307091dae1c0876a806b00b401a44e9873e13a2196c2ad065917462ab85d08b8b162c2e245c18c1217021d3c3a5074d05fe009817e82fb004c0be478585e60ec23c1c61d03ca18aa168c2a905a20aca0bdc01302f51e060f481688ea301b434c447b83f207dc0b6824508f60ac21e5c75103f10c7618083ca82870dd40a1831d07891dfe280877d825e1aca0bbc1b702ed1dee2d180fd0ab11de62d580fd0ac1188e15482cd0565084610886230c2a086c3094623844a085c31142118a26145c1088514899714d426547358c120c3418585c0874f0e741d387348eef0694002816902ce1dcc23742f787160bdc1d6476584921d92218c43107951dd621284048ee70a143b8c38104091ae61f0837f0d711dbe19082ad0e4d1db619082ad05851bd638a87690de91d8e3b183ac8ed70a141f283d48ed30c9c1bf83d501420f5a21bc38b05f20eb202dc0b302bd01461428205040e0d940f6805b013a0f62026c3c5086e0442000c04d00a200023b3c36103f11d961c683ae8ec70d4c15842f585ea1d8a238c0f908e21a543b1c38b07591d8622384af076111ee23d83b08ebf0f2c0a086868ebb04bc0ac475b83ca07d23acc2ad06d11d5e12e81f68eab0bf419b475387320ee23a8c1f7036a05d235fc6bf02e902a609f80a902b51d3e206844a8e9b01b408e41d9853e0a9414381d88e970d5c1e24107820a041c0004749850a177a3a3c67907611a161c4814106f20f1a033c115022e0b7c0338417882e117a125c24b0d0904e62f281790c45021609c808502b5120e215848304fd02160428116828b040c02b81448e8b0c8c1cf83d48903132429686948613051c1e241978612065c240474389f6176434a47418162057a39fc63f0c620f9432243f38466178212ac3f304a91cf601f833c8e7717ec2e384eb0d2919fe33f81588e7302c42024737814e056a0a2c145021d1cd6306800509211cce1898726895317d4254473183aa0a82397c605000a001a2eac63f0bfa0c342ea45c98a220e641cd85c88e5b1cb432983e70c751cb61f183e10c6905ae0b4816b06d1022e044808b078d109e0e181c1078510561ca814906320f1211cc39506f204dc081815b088a10cc21d84bb063e043437781170bce0f1c1e2805500ae03b405f823900ce031c21384148bcf04ec2f3472b8c120efc1dd830b061a0e6c2e0470f854e0aca380c3770c551bfe09d870288eb168423a45f1816602ac29d449b8ae6001424d448b89160cda2f3c39504f70dd418b83c484f309e413d86948baf155c2b1830d0ba11756002845888eb001423a45d1800a11422e6c17905830b041b382048b93001428545c5800a161a265c00509951706002848e8b7b03f419e45b98b36149409185288b370494096854a8adb0de4086432d86fe0cb4160455186ca07da238c0f905ea1a5211ac389093a129c24f84bb0cfa12bc384815b02b20ebc0458235002a00f41fa847089d30cb415682f089c717e4118851089bf142c110846e89bb15e4118850289af125c118850a899f198c31182210a2d12f62b782330a0512c629182330be112ae25585e70a1912ae10e82330a2910461af8517046617921afc231045a1432164c1b908210b16162835f059112a60028498894705940fd4035806200d2003c4f3000d125e2748496892313e4248448f89ee123a24dc4d10ad911d626a84748933138c2de446f89ce11ba22ec4f108b91166276845888a3133c22841a589be0692221c4dd0885059e009816682ff071c0bf417b838e05ea0bec1c702f9069626b81a4800b00140d240078ba2001a24bc5c5000d12462eb8006891f175400344758b36001a237c5c1000d11762e6800688b3172400344518aa2001a221c5b9000d) (ReplayFast.packedGroup 6 0x19f42328489078a00540ca824703c209fc1548495020a041c000816f0dc90fbe3dc851e872707d40b9c1730b4109ee18b87548473075c25186c08053147c2f6827b005208e42e2851f0bda08a430e439185d2047a107c20f0092090a00ac3890496056c0ac80a7016203dc20383f508da0c0c00a86c886070c1c17c845e85571604076856484f708bc31b4029805218dc2f6822f0a3d08e62f68235846a18aa026c5ed0452147a014c5ed0b020a4432a86410aca0de40a0851f0712181c27a812f0efa03b418e8351095a029c05880f7097600a42038709078a121c2368479009a09fc0ca8014846b087c28f41cf814611140ad400783d2001a088c6910a8103b6097875681cf095c30840df861a1722045c6e101cd01860818433087612ec2b686ef078a03b4170830304fe10a4244403f85560aca00cc03f04560062020c06d08b90066198808b0b021c5c06f80610222010401f808b0b020de438b80df003201840888597057210542b285970282181c27a83310246197411c84450e7210cc21d8425060504462a184f7073a044405c84cb009219ba088c26d01ff1c2c2474061807e02ac00c80df0b020de40a086f702ba111421984bb045217b430082c104ee0d9c39983c88033160432483310032165c2f38041898619f432e401981161c5c00c854304da19241ce83bd0aca03f417981110c81006601f80ab0c9216040a08019098619f411a4019807e02ac18b80df03fe16041bc87170522050430385d309ea09ec1e4835707220e4c361810f021a015c02a80610186031400a846b08d211b41f7843d080e00640e780ff0f9a010422646c38866111411ac6f702b9037e06f862a831f0de421984bb0e960df206fc217007d022e198823506da0de42c0403f807e0de4281403f81be1f1c01f850101fa05640918504807f140c28f803f089212843cb8518807f14041988235031e13fc38b826d098a140c3e3851f073a0a4407e815d077a0bcc3e58457093a1294206833709760c6422b849d094a10cc206808b007e0cf2045c08701160d5c087430382060e543df856c831f1b0c06fc4490942147c3e58384819f063c181801f019e037a361c6c30f8e056407e8500838f03dc0e343b3872e0eca0e3c12f038d18061bc8600807f06f401f47a387ce1f0a395c3e70e551a3e34787a286c70e041b14609872e18223d8c2910f61003e132800e8deb0e0437a46c587021b121d9c3b30cf51f1e0a08502880b09a420247b7815a057a11ac2350caa08ac29082358f6e1f1c32740e78712127425d83c5094e19f438b8291042a056407382348f8f08ac28e47b78f6e08ac3e347cd816203fc0ae47c78f8e1edc11587c98282160237bc0fd0ac90c7609780fd0dee0c723dbc7b70f8e1f243e5c2d70a311f263e38385093e12bc18e85008f8f19042b280fd06a11ede0a0851f0f8e0e1424f84af0f6d1f1e16b857a809b0c1402680a70ebd1f1621e8423018d1ece05387b28f870e741dc83bb0f220c2c202c2590d7d013602c814107120d443be804d01f612b42028433084a0df40858105018d1f0605c84ca8e73029c39c47bf822a058e05f80c682c305840b182b08f7b1a042054111859a04423ddc74d091d1ee610b862a8ea709a41db472b8e5609a412c85c10e6a1d4a2e6c3830b991ede18e85488eab03f43aa431d825e0c72205c131081508ee12383ae83c708ec0f180688f5314ec2f887a88f6702c4201404d81c6039c02647178f661c5c31b47b3844a1eca3dac2ef01a119be337848e8f67145c111851e838f10dc0e3414382861bb23d1c39d0f451ec611887170a251ebe0d381d28eaf0c143af44bf897e12bc38c85bd848a07da16cc1e70ead05d60ba875a83a30b6417e81d10b791eb60e181c107911eae05787a9825a056a3d3c0af0262056a160c6b702f20b023d2c567024e152a3d1c3bb0f220ee413087a1861612a23cfc0e301ce1d2c0864021805a0082300c4bb086605e424282c180a60e0c08783570dda0f1413b83130581003e12e8600801b0034007810a8f3b0d4c335403f807e02d22dac0050b691cf621280c68cdf07b439e44a383b6062218dc2a90c810b5616a866e84f305a42514143878a050c18d827881ab0354159479b814a02b42024799825e1592187c2c9061d1dde1cc87588e031c0432b473d80da012a37ac3a105120f7a36cc3a30e991b161d0828907a91afe002850a81f304f407c81588ccf001422c461184c617021f6c3ed067118361cb83e307a90d8e193836287e708ac1f945f984ae17e21b1c3630ed5119e23386568c130f841dd460184de16da0e4c205065a0a240e481f68bfb01f40408095008602f2138c1e504e117e6131800502ce177a2fac17900a11756002846e8b6f001424b45a1834a00140b2420b8022004c105458b865600e20ecc3a703b115ce30a826d0a6d14d60b6853480b703f402d455781d21a5229ac24503f90ece38383b30aa2188201bc0370eed138e01b86f4800b00dc00244db806e1b62265c0370d8900e601b8038874f00dc33341cb84ba072613785c0838b1afc0fa41bb83ae06120d0c61d0a8609cc32a419f84e6097413784ca806f182401b84db0be900de3048037037618340d0819f07c618442db84568343138c304419f837618340e281c90ba906660e5815c806f129c33e819f0b42))) (q (ReplayFast.packedGroup 6 0xf9400a405583b60d2a027c0df009e08ac3dc404f845601440bb800907020a1430680c30e0e078c0724009845602ac00485810c0e174c32a825102b606cc222844706ae0d341c5838d071e10cc20c84af021e013c0a1805700aa105c034403783be0e04142874503fe00dc0f1c2590775077e186875282ef08ac0bb41b1864e06c20bbc64f03de08a42f681d7069605dc0c541b38f7a056a0d2c1eb0512083a0a8c5b7061618d2028c05101bd052e393862a812f025c0a84051818601441f187890456150a060c3e50e4901fe1f281d7050a0a8a00fc01f075901d634383ac80a3085c03f822b001201d41c7824b00a2030c2c0814b0f190146028807f84561952028c0df00ea01441d0839f01820f3c1e881a5001208ac081838f0a86170403f83ad05e61e540ea834680ff09ac25c807f0cfa06cc311815a818301440d28075045603040a5c6cd0ac901fe25684b9087619f408b807f02b5014603a814b00a20696115858080a308ac081838f022613dc2a1862b07020a141ea80f502a20e9c04e822900a20a7c10485ed02f209140ef8649075e0dec259831b06b5052e36a822b0c5501d603a83a3029501d603a814a81bf08ac00a407580ea053411582250452195427b85430b0218ac31b85ed09b60a141d383db0522002406184f70c0e174c27a878d09b600ec2b280fd060205642228447086610b4257878f01be050c17a83ad06ae043c08680db00ae155a0cac26b0e6102461d3867704b60244191803680eb047408d804904560894114862b056a18dc2f680f305da1b5414283e5090a0cba004c00901861c12027c0ab009e01d20b8c1790cbd05ae2c881370af1052e115859682430bf4387836881cb1e441dc82e30b8103660d280e48013085c00481350186036409b82250b061c1c2bb86d70af104261f1878881cb00140b540d9801204d40f780d9045608942cb86550212039410841098dae18da083c6d9092d039631683e30f220ee41dd811b05d209642ea40d9872e0e8c2cc40c1873e0e84327862b0a8603042e04079871a0e2c03c40d38bee0072060c3e5050a030400886d281830754135835d05420cac1d34091874e09ac33b400984560022047c3e507b20f5c143858a80f31a541068740801300242cb81370b010026004822b0c0d018e3868120801701cc13e4009801204bc061800b001204bc0988525026a00243a680ce801308ac004401f860a18c200ec5bf09ca1a52005c3a30ad100260048135018602ac13e4009842e08941558251009e08e409a80c30012057c1278747088e0c0418282f90832118c257807901be102c00e838706aa06540f9822908a50026115823901f60aac128804f0226030c27a85d30016037c20583b104760d5406c8303012201e41ff841b0452103c2328063001207ca005c0e504a2013c25684b909660fec20e846500ea01e404780d3003a007c1fa84030802052c22a8413020e0ff40f181f3045205c40058063021203041f842b58c6e18ac1c0871c849f093c1838746855708ac061813504fb09f414ec7bb0a8508ee06f823b060e0ec213fc3df070218aa13ec3a30cad08ee2e984f5038d06562e185d90b7e06542e740098012002a11cc22b0ac906561f286d48287093c17f40df871a08ea06ac4270712182a067c12f08a103161d28390818708ac00040ad8f4a04bc36f408b844e178a032c0190a25012e000836d05ae03f433f8384803314643e38018801b00043d6800d06da05640ad80ad014a1e7c08040198032012c281851d01160f9c03284ff04da0eec06f83be80cb012c000836d00321474045807300ca127c23b84a70cfa127421d87a30a0a166c28083950206018437782a9059e03540ac406587ce0e1416782db0e3e146c032850c81171484000836d098a143c04580190a3a00041b68385059e0b6c38f851b0a1a05e435040b180da1f0203bc0030a1501960bc876f080a08e2025c7170a2500a60a08582800319042b281950052147c2c081410002033c1328637043607bc3c182730be20ea40d08245025a1eac2228447086612ec20c847704fe1924061807700ca07e40b682a9091e012c02980b10569030e014819503de160428f814106f20004132863704360ea40d087ab088a10cc25d827f0c92181c27a85d30036007400f80c306ae050a061c10d021e031406183f0819f065428f80cf0c6e086c0f7818f8f0607da058c379021e042c1ab82bb0161033e0ca80cf031e05be0b78542831f1a440f4848e819f1594000819500521cac32785810282147c0f780fd0a5e111422584330976103413e86490d9609fc0c780cf0626150c16183610d2109fe1bc862b0f060b0213ec2cd04f5033e28f80ab0b0203f42978447085a111425d84330282181c2e9805902ae063c1be810b062a0c6418b81050dda031c13e84230856033c21e4247843618aa0f0c39d0779065630e80190c9e1c5c395800082df04b42b240018c82195428f80010c6e02cc15540018c8200042b240b187820f141e4836b06ea0ddc38082770c921e0c38940018caa00a4000851f025e1acc25684bb0b0205041bc80ed063a1c2405180ab0c9e09dc2a181d705390056112863680031874320865507de07fc3e485810aca0de428f80190712181c27a85d3025e03b4359835101ee029c05887b3095a12e425983f50976) (q (ReplayFast.packedGroup 6 0x2c1b9801504621044105855d0dba02a400f815b0f5200ec00e81f704be0f7424b81db09b61b6200fc447095e02f42c8838f003d02f60f2838107460da431883050762091436540a983ca0e0409a816b07460f5c1b4832701cd02762928369019e01b436c811f029a1ed204ac2310c6500761188590802b007402a80150016014e110862c803b002c02a801500a6007403f80578e22015c04e80ab014600ec04a80a904ce01f403684de80af027402b84a70cfa057c07e80b1844218a202bc2210c521e5c3124053815a015c09781310746149413380cf0162014a00ec00b003a01fe110855a80a71c2c228401d80161c4403f801d013a00ee081813701b6017c087401d8e2202741c78103026e056c06d8445088e0df40a2843b095e17dc2738115022e10dc1d783ad019608dc1228307095600740eb805300761b0203fc00b00fe028c05580a904ce1a6c255408f827a03dc3ae407f8016023c03f809d844215da047c2210956139c2c783a3029a136c271817f094501fe005871100fe023c04ac2210b1d023e38883a3012a023c04e815b089212841c282210c4a0b3c35d8626813b04f409f809c811f0e8c01d80fb02be112411084a109ce0e14047862506fe0b3c313409d886e0274182830701521d9439d409d875a0ec41c6809d0153088429c409d8442094c06940958746099c08d86d90e1a059c22c8279058a0c1424584f080ff12cc2508385044212ac0eb8625059e1c54313401580fe0a140f286a30702082c3a48691015200542fc839f0daa0f5433a809d01ea00e200ac28503ca1a8c394829b012a0052054c28507020e8c36a83d506d2053417582bf065d01fe14283810e921d142fc80c106c605f202ac0090c3e01540048575001600242ac82310c2a0f9430d877b0442184c00486cd0b1a0e8c180812f07020a1403f83df026a1d741f9844909421e1c16985cd0c3101fe00485bb09c217cc189807f094e127c252867d095e103407c815f075a0ec419c80a7012306a403c407f80121e5c30b40558016002430f8559025e15d4118861500aa1dec366858d00fe028c02d83a300120e0414286d501be053c34e83db07e501fe004857502be112411083f30942184c2fa878705a6186202ac0090c2a15d430f8559025e186c02a858d071e040c09b80db06fa184c1c0828506c61d14048870302b614dc051819500fe12a40be83a104b60692048c447095e0ebc12280c107e50156004861b0c2a187c2ac812f00aa016e110861280ab07fc1d18009050a1b543b58135029a053c34e802b03ba024429b80ab02b6111c25783f305360154122878480a7075c13380c28037086c31b4015808a02ea005c015001615942a1801b00a618dc12380530c6e04b402d844b081a111c23b80090c3a079432082fd03a217b405e8649059a02a205ec38103ca05e40e440a983f201660b682b680a7002430e839700870f8c13283ba8037002430e864f07c20e5c1dd825d03961cd41918342802b002c2b285810a8619543208043060a04b405585d30c0e13d400480fd02be1d1c223824d04a6092421684af0c6e0bdc3c7805308be005409e813f07ea006c07040438caa19042b283050016150c09680ab0b02181c27a864f008609341d88747097212dc07d80f70cfa11cc05487a7080204d409b84610b2e0e8c02c864906fe0c9c1eb83df045e086c2f680e5029501662c0800b0aca195432080430a860c14126812d076212e433e87a7026e165c055874701ee03ec27a8607015210042308135096e11cc00482b900b2086c1d1864f0c561e0c1c08369017a039413f80e786460aba072c277079a0a5c0e681d3068a069c1728310817b0e0432783d907ae09dc1448323052e1ebc2e04059860a093409682d10761010e32780090c3a13dc1e086370f1a010c32483270ce2016405e817b03ae1ba4360803901ce0e7c3b440bd864e0b1202cc32706fe0a14362874503621702021c3c10f1a18dc32780090c3a0ae402185ed00b205fc350405987020a14060874501cd010e15c80090c6e06040be821f0c561e0c3b9403583520952005c00b072e0ea403980090aca068407280590246165c07f848f006a010c05e405981ca18dc05980090c3a01cc1d481a10b020e5c1dd83e1077a193c179805b01fa111c21680590b2e055c368862a81cb002403983a903420e5c1f183ba8017002c2b285810caa04bc004861d01660a440728597026e0e3c0ad8447095e1ac432040e5825e01cc1d1848f053a01b434c8641026a17f4182815b048a1d82005c5810c6e19542b2800b0b2e040c09b800900a61b3432780db021e0df41bd862b06c6192206dc38f025e10d42198421095e1114345400b801218dc30e82670016028c07f400b8016165c05680090c3a160431b81370206099c0ad844508660df40c740c38dd2076202cc48f01b601b4355405380a6016431587830d49002e004861d078218dc13384f70016123c26d804380da010a004c22b0186002432b408182621b6a021c081008601f2067c0cf09210026115800881bf053408d80f307bd01a62a4812f0b05015e00180cf09f101462eb830b0ac50026004816f0186014408480de80a319543cc80098456030c0048656809f09041474015888a111c21984af021e0d5c35340098456014402780150c9e00241f180de802b) (ReplayFast.packedGroup 6 0xdfc00c405987060062021c2c5003100ce15c865e80630c9c00c402b855a0062009c2b902fd004615c817c8007000c26b8031005613e4268837300260044001807709be08cc332820709b20e0413b84fd00c20e1424e84bb0e12050426a4031800600c2015c003005600c624c822b098d00ae01584d90466131a015c09509da0184031809500860994252840d093e11dc24e84bb086613441b98003017a139c01584f1006207842c380d704060c7a018c26505e60164009868303ea06ec0c3836709e6073438d82ca8057127425d849f08ee02f4273804307820994252840d09a200cc018802b00260aa406784d303c20bcc158816d03ea061c04c81cd0dc613ca067c49d0976127c081839501ae080420440bd808609942688033006200ac009801103ca081c3ad86b704ee05b400c80d70552134c15882f303c1025600184d680c713441b9801100060e1404a8497043208b427384d9058e018a04ac4d106e60e1403084d905b613b2030c0130d4213b416b84f280af0e3c067404184ba014200fc14700c100662d580950082006400f864b0b5615f402b8079017a18cc1f183e70ac219343238141009618f205ec5ab017a02cc28d40bd8032007c325805703c201042d586490afa02f418686470c7a1de435a8796817b007c325801900ae078406c839d0179036600c801f0c9615f432483730b561c8c185863d026a191c3bc868c80af007c325826500ae18ca020c01f0c9616ac06d804104e60362020c0db0032007c32584f103c20104042c7810591010600c80850a7e01043c5406f833601bc3c54085810a16aa06cc0850a7d007e06c801e81b716ac04ac0950c31036628d85ab0c7a02ac2b083a90b5615f407680150c99007e06c861900ae18cc324853f003e036a06cc5ab012b002428d405f893e12bc253867d0262025202bc0570c91006600c8648806f0f8435e40198b5615f42c9805f0c96015c31980dd0c32002431e80190c9a1c1c1f180d90c8e00dc37940d98b5615f43cb84a70cfa036206ec5ab0afa017c32585c501b7189c110851a81b3196c2b040d7872a1a5a067c1290c09005e00b80dc819b0c1433440b5825e0c143b1408780120062042c12d0ac1017e2ff85cb09de040c09b805f007a036c2b0405f871e049c04284a6807b0e3c0938373070a021425c83ad075e06b409b8103021a00f4222843b022e045411b80e9017e0b7c3e2403d826e040c1b9810d021e0e3c09383ad075e06b4288815b01c60ccc01e805f010e0a4c08080b50eca071a042c13702060dcc33e8439087e14440ad810d022a0214071803d0eea058a065c483019900d61c284a5081a127c257830105ea19a41d8833d071a0a5401a400d801a146a04ac0f90e9e030409f809481830bd43b2874f0d2a08343db40438766010c06040c38abe02442b040c184ca12d40fb40bd85b207dc1b080d88017002c32b40ad872a0c22053c0f105e102760ed8348801b003424f84af0a3202743bf8520813b0194000809d04ca0292006c50300020db41c280a70a42146416d87970a1a1b841c48065028200041b680a5048a003436340a583ee07940f484de801b14741c48141013a0ae4032850f098a091412b826704c60ebc35f84ff095a12e43b78433097619f428a800d02b6080c052808f0216041439e879a814f14640008065013a09940a082b906da0b6c3cb850d0a3a1e8c1f385010a0a1a6c1ca812300c2073a052c14100020db421984bb021e080c384409984ca075c1f3869b0536013e04c804e813b027403283c10037006c1c181e502f21adc2ef809f051a08f40fb409d8822000204ac76502b2056c052820c81270b5c3c94091859e0fe2041c2fd091501fe16b838480fb052408a80eb078901e61ce83ba80770c14220402180fa020c010803a80e31e743344069812601c2031c45d059e116202bc2310a35006e267862b0036147a024c39f0eb100ee0f481e700e1007e0f28690803b035c3394015802a0154005801d003e0dac1b787110afa12f40f28179065a081414481f903ee06d424d401f80d2152426e83e500ae15fc1c081e501fa1d2434885270156057c25e844902f212843308384803b007400f807f0015007e00e800b002a015409784cf07ca015a00ec0550702079400e80ad025e04c41d1809c803b01540058015003a007c118855c803f15542a784cd07020f943a485630466154c0bc856105a61e1c253849f0cfa11dc25780a901f2157c35382fb055201e41d881ab0561007602a800b002a00741f5800b003a07941c0837304621044119801f0be200ec138859103ee11c412f8369092e036403682ef023d007e005801f02b604d40b583a30c620c14024848b012901261c081e506d207fc1938139065a1b2c37a81af01b100760f283e5050a1a8c0248233050a07941c083730d22018c05580a7007614c408885330a5214b426484a7093e129407e8301074619f4257840d0eba0eb41d8801d011e0242031c28507021d241b98063089212841c280bd03ca03f418085bd0e8d02f60b885ea80c7056c0af8135026e03f42ca83a300c60f7a00ec13502aa0fb200ac00b002a00741188638803b002c00a84dd0016005400e84ce815304fc39b401d8016005402a80a90462157436e8635003e03f4366875d02be007409a81070be102a602a81e50702)))) (q (q (ReplayFast.packedGroup 6 0xebc34f878705be06b4167811081a304ac3b240c982a20812062c13108b501ee00d87088047008c3cb402f8002187c032807b005e08841f982310c26058c041c16f02ed01ee03d83b70c3d01ee30f839b077e00be18687a0805b186c37583b907761e441858104802f00bc0168153074603242ac812f0ab2047c01780d1005e187c01680c50772185c0a9861f00e601ec00b80830c35032624c806d0b1a048c2ac407b87c21a3a00bc61f07c2005c00c839d077a187430d81650e46185c09a857506e61a340598512802f187430f83e10c360e7429b83b504c209d425480d70c2e156400c80170e9a126200bc2fd019204d408c857506e61e5c34684a7014610bc00b807a82cb04a40c8407186e601c43c3414b8296059401c84a9064a0c2c1a14195870205441ec419387a60d220c8c17f077506360b5814701a504160b584a881ef12c4317865301df079402c8095020a0812060c06101ed022613b805f80b207940d94035825e057c0448301093e1294257840d0f1e0cdc01a80ef0181008e011805e807b008c01e4035804600d2060c0230181062e0118302830b008c39c40678046019a088c023032d0426011825481cb008c1fa40d584de07ea069c475017b0014072406384721402013c1630309008e30380230be608ac28740238046181a012c0250d95008e0d48022804b016404a80df047e05ca011c60700460dcc2b8402380c602f430781450c0606c4303838500c602f430781450c06181c0c98191031a009c0128023094a103439d81950c16070c0de82fb05ae0cd205ec59f032a181c1b680d50c16064c0c8818d004e0094011850f0442034c0f281f7097e050c098848080c7181c2fd80bd03620b6c16786030bba058c0848063069104260b18109031605cc11e824103ed04160b1816f012a037c0b98184817b042408880bd02a2066430740bd8bee06940cd8603021204442fd8163070a066424e860f08fa02f415481048337042408881950c1617ec0e181bd05f606d20ccc19501aa1c8422b4111832606440c68027004a008c1b683710336183a084c6070bf604241548195032606440c68027004a008c1b782cf020a11fc26080d50c1e04442ee821d0022034c0f2877082230654084836f0bf60b3c154810508fe130406a860f033206fc0b1817702d20444191834882130664084816302ee05a41ee4109833206fc0c98191031a009c01280230c0e04241b5836d06e2183c069874500621b1408841098bba17ec0cc860705b606540df8193032206340138025004606ec069805902ea05a40e08111093a1d1408441c1833206fc0b481110e8a115c30741bf829605240bb41bb843a181a0ccc5fb0c0e0654305860305f606c40cc85f7038606f41b881b5866a12342508384836317ec16b86068333180c2cf81950c16181c0f281c103860664307838900360f0c26084a108ae1a7c0d88059040906ce04a82048333181c1c085df0362066428741b185a60b7404a85dc833306c41c081b303310116001804502ed06ce07e85548333065430581c3037a0cec0cc8493026a19f41ec815f0746049c2c441b1814602ac00181430a6506be1c081510e89042e007810b06160eda0d4c2310a1d069e09e817702c60cfc0e2836107a9069610e85dc8343058c1a5419b82a2034a0cac19b0be6167c004850e819f02540f280cf0329066e303850f033604f436782210bed066e1188606832b05cc0fc418f82a20f520c3c13d077503fe17d80fe819b0e24066407d872a01f2037c25f00dd02b61bc80ac82ff04f42b9417d85220fa20bdc291051905e6148828a80070a7c00141778536000a0b8c2a5000502de05b800282df0a04001416b84b2000a0b4c257000505960ee800282c7075c00141578532000a0aac28300050546142800282970754001414984c6000a0a3c269000505161f280028287099c00140b98172000a09fc26d000504f6132800282730f9c001412987c6000a088c0050885042e1b283990736003a084c60f09760352082c1bf03860af200cc77b0c35000e28b85a700060ea400c80150c75006608280190c61041e1c4836f059e0332082c637000615743188101860a122a00cc0030aba0c1428b85a70012185431b812f07820db408082db00321792080c3890cd103fe16b8071070903e607681f68007000c31b40f780620f52001c55d01ee18c42d3851701fa000c29d85f1025a057c22484a10f2e15e2001c63101ee169c28b80090c2a18e413985790f2e129c33e865b0b22078424b800300da1e2a07bc4cf0a2e03dc29d85a70be2002430a85790c721574318812d01fe1cb433d80f881ff0dcc1e0814102b61124250838508220b3c00c40f98c6a18e431d872d0c120ee43c8825d02a103de2d38517001218543688638803f0dcc1ca86ff088a112400f84a1059e1e1a007c00f072503ce018834281e3079402c8368810b09bc12e872e8007000c04240ed80061e02075c00302c903a6001816881cf000c26d4039800600e2072c50b0006002424c816902ca07e2001c00309ed006e1b680008033006c00c404980920062061c2b90185038e3bb801881c31c9c00c40df8ede006206ec76d0031036e35c801881b31da400c40d789d20062067c32d003102f638a801881331adc00c409582f2006203bc3290031018e190801880c3) (q (ReplayFast.packedGroup 6 0xce30b80510b51007e1c0818e800f16b42bf851d0012186c32780070ca201a42a08033002a194c0a080c5088a08cc11084bb0bd618a4044807a800f16b428e864f0012186c003813d00c5001e035851d003e002430d803302fa018400380e3010a0c3c0f0406b803e193c28e80090c360e7411881868067147431f864f006619440808020806700cc32985ad0c9e08c403540338b5a01a42a080ab0afe0504327836f00d21504010812d0065007e00f864f0462147200fc64f0b5a01a42a08595024a01bc329851d003e15fa037c06b0ca2005428e406b872e04a40c3861b0012147200fc01f0c7d00ce01980e680d3193c28e85ad0012186c118814300c71b3c0584047827a0794023402781fa0b5c3574013804e006c33d852307720eec0c380130a260b8c28f806307aa054438f40638a3e0e0410a8514804f04a4291801b801a141a009c16b028e1afa006c0630a3a00340008065003605b400981e503f1006e000800d0a32006c04840138956004c331802680cf03f401040638a32000400682d308ae129420683170eaa008202bc151012d014600485188093058c0a28176808f058c041810a8083060c0bb403d80ae0e641cd80d2805b02dc016402180421532011c07f05f60b5c24f866908ee12bc1a983b103e20ac2010c06b00460084024854a80471594049806b0232154c02884cd0a9215942af803d0ace153c29280230ac60dcc0b180ef059e0e14253867d008215a40a08046808305140a88041037e04540bb40518ab615941108500808f00f42b380c50a0101060a281ae807b018c2ac803d0082158c09c80930ac90106010854b0ab2010417985490aca157c3cb849f08ee127421982d7073a140402382b30a920a9c1ac82a906fa03c42ad40478a9215942ac803d028215a41188128808300842a5856503c2024c09e403d8042152c1ce85650126061a010c03d0226011c01085b8807b15242b28099099a153c01e8567008e044c2dc8051008201bc2b440418aca0e5c034804104461562028c5650a92026422484a100a1011e2b2854901321124250804700a31e5c2af4047808e13342a785650a92026401e8567026e040c1b984450866043425d843b0ac601f42b4839707c200c4060806700a20554362810480fb040c056807d0dde0b8405f80ca80cf0f8407940478a92159404c8373089212840888384807b0dcc09b8103088a10cc08784490942111c257843b071e049c01e8117075a0ebc046804701a208dc0d68066813315942a4806b026e1404118870301521492049c2310a0101be0438558804307bc010406b80c61562034c13f01e9008608c85530ab20124035856704e60b6406a83bd03fa07dc0db81e90f1601a4010406b8ab2157c024854b0aca15241b9838f0126158c035809903ca01bc0fc409385f601fc24f8477095e03dc04940998ab201ac0f280ef012a016404c80cf047e07da035c06b0ab104662b282330a0104560b485d082230b3c2af41058432156a075c16d01da07ea06ac36507320e6c0b980d50ba1039609e80f880830e5c2b183e10c1201041dc409980b207dc12f8095013204142ef40498092030e07683ca80931594024836b0ece05b4061805900d703942ad40498092157c2b2836f00d607f4037c16d012101ae2b2836f00d6156c34980c2809301bc02480e50ab6079404a80990bbe03e404f817b0285039607c806b8aca08640a1404980de012408886d900d501260f2827100921742035c3a30222047408d806b01d61c340fe83df01ca050a088c14f00ba1d442284105813e05ea07dc25d0df503de29a83aa8137026c12140f582520eea073c44f02b5039611e817881b707941c080c8812f0e040ca83d5008a000c07380f5012d03660b1817081730c141d8408f8172023c32b85230c4208840fb81e50c5d023e2d98657017218842918569011e036432c408f8cae02e431085230462023c0a1854681b308c409e40a9828603e2047c5850a46195c23380b90c4208c4047844909420e1411086450f2e0b3c07b408f8b0a148c32b8231025a02ac23380b90c42057c054808f01fa03ec06c84b309420e1411085db01ed036627d80e50bb210dc3b2818b0cda1d0a05cc7050a45015e09e83b680970e14253867d006a1d72016c0b90071005e2ac801700ae00b41d485a30096015631080550a25012e30e812f0c2e0db403280cd05b6178411881630442184c04a8188805f0db4066402d8c3e015c00b833100960364310802d0b460e640c6802e81b30e5c06d80c101b205540a5819281af05ac0a384a880af168c30e87b100ae0f0428980550cf6005c198802c80af18743d886210b46187430b82cf06de005c1988559070a127c257877d0c3e00bc0c683990059012e3d8861c802f187430b85590c36015c2c6857506e6005c31085a300320504032835100961a3430f812d01660e740c840178c360e8c2ba82d70ab20bf42d180190f0e129c252867d081a0cdc06b813501ce056409680170a6d035e189855905fa0f5c245806080af1ec430b861b0b46006402b85130ab2035c31080550cf6064206bc1230276012a02bc6170ab2144c09182d7015608840af8613088e112422584af0942103402b8457070a1d5430f862107660dac189818e81a304dc1b98103071e11142238449087612bc250811501a2) (ReplayFast.packedGroup 6 0x1340b481490cce04f43218245004200a428c806700de02440f785c709d600ac110862503ca012402f836900960bac39f801080df00a428c804d027a190c0108245025a01ba033c519025a019c037c719097219f420f80c480cf146402d805784421892026c2310a3100a622c86410a3200cc118806300ad007e03d80d2801b00c4041400180020034037801a801b0394006401d80c61b3a000c01d000200ac290401d80020db404b8385093e11dc253867d0c8600340148583028201340ae801d00ce001a00ec181003e000400e8020805300041b6802901ce01360268094812f0004321800d05ae0b3c16d801f000d025629080b30127018c07c401f8bde007c000404d8156148200fc01f007b08c4290401f81de014c2904005807a001400f802b0035007e00f8063000a00f4179824507120eac25984a108ae013416785a90262006c055875f0af50136077804d0b4a088400d404d81de0bcc00d803f826202ac110875f0aed007e0dc803d000a024c179824507120eac25984a108ae01541138215007e003400f84750b4a0b3c06f403f801a1672002c097000a058c0278348807700ec1c24005800a00fc02685e0807f00f4002802b044e144a008c04900b60212002c00503720c4417182e7007e025404d8011013e169204ac03d03fe12aa01fc00503720c4417182e7007a013c01f85ef012a004404f821d0c59027e024805b0bbd00fe17182e7007a0bcc01f84b30942026c1b782d50709026e0278094807b06e401e80930b820b9c171806b013617b404f8085009208d204fc09b0bda01ac02d82348137058c04981b90b820b8c01e83488127068c049404d809a0fcc113850c8133147c00485ae812f0b8c049409580c202140ab8348812700140dc8310812301dc0328666811f060c07d408d813e026a045c05b009217a2044c06303ed021e0b486a88033058c0bb80190d5a05ca039c07301750056139801480db01b400a408587aa023a041c3d7011d02060a6808e80ff053c047407b8646023a018c031011d01e61f0808e80c3018404740778742023a032c39f011d016e1c0808e80b30e8c047405783d207da005c001001500ae119802a801b021c0064055801a168a01bc0370b6100fe122814301020ec201bc005000d00b601680148033055404740178252023a006c61d002e003402a4017801a023c3d88129002d0036010800d0002019430b836d025e1df40668107095a0b6c25d85e1006e016404a849903da08142ba82770d09003630b861f001a016c02b800500420064000800706da138416b82fd0d1a0e1424e849f094a10cc23b840d066e09ec18c8575030a109403b803f018d01de1a782b280df08c4000405780ae000202dc1410ae9015e1188064809f0514047404982a2023a021c077008500ae2ce823107e6015c02481690b6a12ac0f2804f011e0e0406d839f002200ac1b4404f84620fcc02785ef00ae09140a180150ade04c40a087190d02031202bc4ab009205d41f9404f809212ac1f98231027a05d2024c23109560fcc0f2814903ed011e1c2822105ae189201ec33100d61e3201bc22b00b500160098139000a023c03580370456005a01bc03702d61aa201bc005027200dc0b1803d027a03640858177008e013a01ec005011e04e400b806b0456004a01bc139006e034c186818d077d00de002808f00d604e40ce830b007a005c04382270b39007e2d480870c2d003e19280a6800b00140078147006d003e03c80d3000a05ac01b4005800a0e5c09c873502aa05ac0d3804902ee18742f6833f0426007a002c30d00f20e5c09c8057001e069c024816b01ae001410a806f070211ba007c15102aa00142ea80e9042a003c2544057861a01e402b815102aa175410e85b480af01e41cb8139034e0fdc10e822701ae015c3094079872e04e418583b8803f04e41cb801f0c56022c0b186e702720e5c00f807b0092058c09c8397003e055403c85d480f705ac0a385d480f304e4186834680df03a40b38215019211ba035c0010b5d00ee24f84af08ee00ea031c143002b14ac29e806b0a8e00842a1806f093e12bc3be854500f6005416784a5081a09ec2a0813900fe127425d836f00c614dc03c83c7070e061a03cc01500d6151c03d8079014614ac29e80210a8601bc24f84af0efa151416784a5081a09ec2a0813900c605fc13b800280f314ac03784a70cfa01e40ae807f80d6151c29581410a4d01e6031852b0a7a01ac2a380210a8601bc24f84af0efa151403d817f08ee0054167836f003a03f40738541027604e403c852880f713fc118854280d7150c378807b0042150c29e801505520b3c295806300de127c23b84af00fa15140bf806a80fb04bc05c406b80d60aca03dc24500d6150c29e801505520b3c335806e80d7008429e82fd00d61502037c5310a8501ae010853d05e60c1401b854480d306ac084404b86de0b4c01ac0fd00950056010852b006a01a427f80630a6e150c298849f095e0374076853d00d6151400a877d0a8d01ae0318537033e07da01ac5430a62127c23b80630a6e14ac2a0802100de14a401a8545073a01ac076853d00d2048201ac0fd0a8614c4253867d00c614b4264875d00d600d2037c5430a62129c33e865b0a4d01ae37c854280d3150c02c86fd0a71018e295800909fd014628680090bc1))) (q (q (ReplayFast.packedGroup 5 0xe0048003003216ba004c00900060d7c00540098006002c0148009004204b4057800d0462140c1b98026801b000c00580290042001c006800f00aa00d4080803c801f07bc3d8400d800e0ecc03c822300aa003424582f300660edc1a1826f003d003603c83b300c200c40068085013a028401c80250692010c04781788013002400780030f6200540524009801e16bc28f800900aa005407c400f8042000c0148017001e001c011803d060a04bc01687b1006a0aa416780ed08f500d601880250cc500b60618055044e0142012c1e501c200940fc400f8052005c0108003004600f416b82fd066200b4097800f0166140a016c12f00e1008e00b8003003308c428340178042000c01485af0caa1604182812f0132147c02a80b30032165c02c848f01da01b434c8017023a016c03f805c803304dc1c78074802f01640368369023a047c04087b48023002c2d7400d80c20032002c02905ae001a001c02300060ecc00b81868007000c2c18005006a00a40208049026202ac010800f00560404026400f860a001c02f80fd0cf21e3a002c0350092008c0f7804100c600843678019000e00ac027806301b2004404481fd0aa21b2c016807b06c200140078082803300a416b804b093e1c4402340038082012401a802900460dcc01d8021003204b4055805f009e000c029405f804e001a00cc0210046010401d80490052018c02f8007009e01942f7801102c607f403d80190681019602482330069017e17e82d70f2e127c23b80eb056d00ee0248373008200d40148021025e017c0558027000e00ac02682cf007501360b1804f0099017e0498022809704bc18284af075a0e3403e843708ee058403480b4806b140c29080290092008c0208035004100ee097803a806b07bc28484c506e600d4003804f0096058c008807b0691012e09783050a1a0b6c038403585ae00d2024c0410017002c28f4005800a0062011c04100aa00a4010805f044e014403280490012004c2818023000e013c025402386e604bc01140658082015438f805f8012147a026c0310691012e0b1804b034101062a680290ad6017c0208017009e16c4033800680830134032813d00de01cc024809f00821d6a039c5af00ae141a037c5af0056141a032c05f009a15ac283854d005216c403385ad00060192033c1330b5e0dcc07f40658b4a08842d7405f809a018c2d785070d9e015e11085a4809b141c2d7804584560152008c087017a05cc0a481fc8007012404581e5037e0044069807702d20234001804500e50046032807b0021004e0098520809700140bb403387361a22014c5a90c8200cc28c80570d9e) (ReplayFast.packedGroup 2 0x39402a4009802200341158012800f001c004800300d600ac0078003001200a4182800b002a015400c80ef002e01ac01f80568033003c001806b00520b3c00b8133005d005e00580150126015200ac00300d608ac004400f8016000c0008036801b003400180010a0d003611880108017004411880098036)) (q (ReplayFast.packedGroup 1 0x2c0018001000e0cc4008800506da00a417e801b0012003411085a5003a04cc07f400d825e10c2004c003003601140084001800600042d8800d0012) (ReplayFast.packedGroup 0 0x42)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2226918 : (runProg 5 (evenMask 217) (s2226918,get4 s2226918 0) p2226918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h44 h58 h64 h82 h84 h90 h92
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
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
  have u83 := (R u92 (R u84 (R u82 Z998 82) 84) 92)
  have u88 := (R u92 (R u84 (R u82 Z1007 82) 84) 92)
  have u68 := (R u92 (R u84 (R u82 Z1010 82) 84) 92)
  have u116 := (R u92 (R u84 (R u82 Z1011 82) 84) 92)
  have u89 := (R u92 (R u90 (R u82 Z1316 82) 90) 92)
  have u94 := (R u92 (R u90 (R u82 Z1325 82) 90) 92)
  have u74 := (R u92 (R u90 (R u82 Z1328 82) 90) 92)
  have u122 := (R u92 (R u90 (R u82 Z1329 82) 90) 92)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u84 Z1422 84) 90) 92)
  have u96 := (R u92 (R u90 (R u84 Z1431 84) 90) 92)
  have u76 := (R u92 (R u90 (R u84 Z1434 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1435 84) 90) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2226918 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u44 Z2171 44),Z3382,Z4123⟩,⟨(R (R Z703 u74 74) u94 94),Z2409,Z3816,(R (R Z703 u74 74) u94 94)⟩,⟨(R Z1205 u20 20),Z2768,(R (R Z3941 u76 76) u86 86),(R Z1205 u20 20)⟩,⟨Z1818,(R u121 Z3037 121),(R (R Z4047 u91 91) u124 124),Z1818⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),(R u44 Z2233 44),Z3477,Z4139⟩,⟨(R u71 Z751 71),Z2485,Z3860,(R u71 Z751 71)⟩,⟨(R Z1499 u89 89),Z2833,(R Z3958 u76 76),(R Z1499 u89 89)⟩,⟨(R u101 Z1896 101),(R u121 Z3143 121),(R Z4069 u96 96),(R u101 Z1896 101)⟩⟩,⟨⟨Z360,(R u101 Z2313 101),Z3610,(R (R Z4155 u114 114) u124 124)⟩,⟨(R Z833 u18 18),(R Z2641 u116 116),Z3883,(R Z833 u18 18)⟩,⟨Z1560,(R Z2906 u116 116),Z3976,Z1560⟩,⟨(R u37 (R u7 Z1973 7) 37),Z3211,Z4088,(R u37 (R u7 Z1973 7) 37)⟩⟩,⟨⟨(R u44 Z555 44),Z2365,Z3689,(R u44 Z555 44)⟩,⟨(R Z1102 u18 18),(R u37 Z2716 37),Z3921,(R Z1102 u18 18)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R u121 Z2937 121),(R Z4012 u86 86),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u57 Z2070 57),Z3292,Z4105,(R u57 Z2070 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z2219 u108 108),Z3388,(R Z4127 u124 124)⟩,⟨(R u7 Z713 7),Z2420,Z3825,(R u7 Z713 7)⟩,⟨Z1358,Z2776,(R Z3946 u76 76),Z1358⟩,⟨(R (R (R Z1869 u68 68) u108 108) u116 116),(R u57 Z3106 57),Z4054,(R (R (R Z1869 u68 68) u108 108) u116 116)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u44 Z2238 44),Z3506,Z4143⟩,⟨Z768,(R u57 Z2490 57),Z3866,Z768⟩,⟨Z1509,Z2839,Z3964,Z1509⟩,⟨(R u37 Z1907 37),Z3158,(R (R Z4073 u96 96) u114 114),(R u37 Z1907 37)⟩⟩,⟨⟨(R u65 Z424 65),Z2339,Z3616,(R Z4159 u124 124)⟩,⟨Z1023,(R (R Z2645 u83 83) u116 116),Z3897,Z1023⟩,⟨Z1568,(R (R Z2910 u88 88) u116 116),(R (R Z4000 u86 86) u91 91),Z1568⟩,⟨(R u101 (R u71 Z1999 71) 101),(R Z3235 u64 64),(R Z4092 u114 114),(R u101 (R u71 Z1999 71) 101)⟩⟩,⟨⟨(R Z625 u5 5),Z2369,Z3752,(R Z625 u5 5)⟩,⟨(R u7 Z1141 7),(R u101 Z2736 101),Z3926,(R u7 Z1141 7)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R u121 (R Z2945 u89 89) 121) u122 122),(R Z4016 u86 86),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2100 121),(R (R Z3315 u96 96) u124 124),Z4109,(R u121 Z2100 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u44 Z2224 44),Z3439,Z4131⟩,⟨(R u7 Z722 7),Z2435,Z3830,(R u7 Z722 7)⟩,⟨(R Z1366 u28 28),(R (R Z2804 u86 86) u114 114),(R Z3950 u76 76),(R Z1366 u28 28)⟩,⟨(R u37 Z1879 37),(R u57 Z3116 57),Z4058,(R u37 Z1879 37)⟩⟩,⟨⟨(R u71 Z327 71),(R u44 Z2242 44),Z3545,(R Z4147 u114 114)⟩,⟨Z775,(R Z2562 u58 58),Z3875,Z775⟩,⟨Z1516,Z2859,Z3968,Z1516⟩,⟨(R u101 Z1934 101),(R (R Z3184 u58 58) u64 64),(R Z4077 u96 96),(R u101 Z1934 101)⟩⟩,⟨⟨Z455,Z2348,Z3620,Z4163⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),Z2650,(R Z3906 u91 91),(R (R (R Z1072 u69 69) u81 81) u86 86)⟩,⟨(R (R Z1600 u91 91) u96 96),(R u57 Z2922 57),(R Z4004 u86 86),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2028,Z3253,Z4096,Z2028⟩⟩,⟨⟨(R Z651 u69 69),Z2373,Z3757,(R Z651 u69 69)⟩,⟨(R u71 Z1169 71),Z2748,Z3930,(R u71 Z1169 71)⟩,⟨Z1735,(R u57 Z3002 57),(R Z4039 u91 91),Z1735⟩,⟨(R u44 Z2128 44),Z3322,Z4113,(R u44 Z2128 44)⟩⟩⟩,⟨⟨⟨Z258,(R u44 Z2229 44),Z3452,Z4135⟩,⟨(R u71 Z740 71),Z2463,Z3837,(R u71 Z740 71)⟩,⟨Z1487,Z2815,(R (R Z3954 u76 76) u114 114),Z1487⟩,⟨(R u101 Z1889 101),(R u121 Z3136 121),Z4063,(R u101 Z1889 101)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u37 Z2291 37),Z3579,Z4151⟩,⟨Z799,Z2594,Z3879,Z799⟩,⟨Z1556,(R Z2883 u64 64),Z3972,Z1556⟩,⟨(R u101 Z1939 101),(R (R Z3206 u94 94) u122 122),Z4083,(R u101 Z1939 101)⟩⟩,⟨⟨Z503,Z2358,Z3663,Z4167⟩,⟨Z1092,Z2659,Z3916,Z1092⟩,⟨(R (R Z1628 u28 28) u64 64),(R u57 Z2927 57),(R Z4008 u86 86),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2055,Z3260,Z4101,Z2055⟩⟩,⟨⟨Z678,Z2385,Z3778,Z678⟩,⟨Z1191,Z2762,Z3936,Z1191⟩,⟨Z1799,(R u57 Z3012 57),(R Z4043 u91 91),Z1799⟩,⟨(R (R (R Z2167 u74 74) u108 108) u122 122),Z3335,Z4119,(R (R (R Z2167 u74 74) u108 108) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u44 Z2177 44),Z3384,Z4124⟩,⟨(R (R Z704 u74 74) u94 94),Z2411,Z3820,(R (R Z704 u74 74) u94 94)⟩,⟨(R u57 Z1248 57),Z2769,(R (R Z3943 u76 76) u91 91),(R u57 Z1248 57)⟩,⟨Z1845,(R u121 Z3039 121),(R Z4048 u91 91),Z1845⟩⟩,⟨⟨(R u7 Z306 7),(R u44 Z2235 44),Z3500,Z4140⟩,⟨Z758,(R Z2486 u108 108),Z3861,Z758⟩,⟨Z1502,Z2834,(R Z3959 u76 76),Z1502⟩,⟨(R u101 Z1901 101),(R u121 Z3144 121),(R Z4070 u96 96),(R u101 Z1901 101)⟩⟩,⟨⟨(R u71 Z362 71),Z2325,Z3613,(R Z4156 u114 114)⟩,⟨Z932,(R (R Z2642 u83 83) u116 116),Z3886,Z932⟩,⟨Z1562,(R (R Z2907 u88 88) u116 116),(R Z3977 u124 124),Z1562⟩,⟨(R u37 (R u7 Z1974 7) 37),(R Z3232 u64 64),Z4089,(R u37 (R u7 Z1974 7) 37)⟩⟩,⟨⟨(R Z567 u28 28),Z2366,Z3708,(R Z567 u28 28)⟩,⟨(R u7 Z1135 7),(R u101 Z2729 101),Z3922,(R u7 Z1135 7)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R u121 Z2939 121),(R Z4013 u86 86),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u57 Z2074 57),Z3293,Z4106,(R u57 Z2074 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2220 u108 108),Z3390,Z4128⟩,⟨(R u7 Z714 7),Z2430,Z3827,(R u7 Z714 7)⟩,⟨(R Z1362 u28 28),Z2781,(R Z3947 u76 76),(R Z1362 u28 28)⟩,⟨(R (R (R Z1870 u68 68) u108 108) u116 116),(R u57 Z3110 57),Z4055,(R (R (R Z1870 u68 68) u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z319 71),(R u44 Z2239 44),Z3519,(R Z4144 u124 124)⟩,⟨Z770,(R u57 Z2497 57),Z3868,Z770⟩,⟨Z1510,Z2841,(R Z3965 u96 96),Z1510⟩,⟨(R u37 Z1910 37),(R (R Z3179 u58 58) u64 64),(R Z4074 u96 96),(R u37 Z1910 37)⟩⟩,⟨⟨(R (R Z436 u74 74) u89 89),Z2341,Z3617,Z4160⟩,⟨Z1025,(R Z2646 u83 83),Z3898,Z1025⟩,⟨Z1579,(R (R Z2911 u88 88) u116 116),(R Z4001 u86 86),Z1579⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z3236 u64 64),Z4093,(R u101 (R u71 Z2000 71) 101)⟩⟩,⟨⟨Z628,Z2370,Z3753,Z628⟩,⟨(R u7 Z1145 7),(R u101 Z2738 101),(R Z3927 u114 114),(R u7 Z1145 7)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z2999,(R (R Z4035 u91 91) u96 96),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2102 121),(R (R Z3316 u96 96) u124 124),Z4110,(R u121 Z2102 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u44 Z2225 44),Z3443,Z4132⟩,⟨(R u71 Z733 71),(R u44 Z2448 44),Z3832,(R u71 Z733 71)⟩,⟨Z1447,Z2806,(R Z3951 u76 76),Z1447⟩,⟨(R u37 Z1880 37),(R u57 Z3117 57),Z4060,(R u37 Z1880 37)⟩⟩,⟨⟨(R u71 Z328 71),(R u44 Z2243 44),Z3572,Z4148⟩,⟨Z777,(R (R Z2563 u18 18) u58 58),Z3876,Z777⟩,⟨Z1520,Z2872,Z3969,Z1520⟩,⟨(R u101 Z1935 101),Z3187,(R Z4078 u96 96),(R u101 Z1935 101)⟩⟩,⟨⟨Z493,Z2349,Z3632,Z4164⟩,⟨Z1079,Z2652,Z3908,Z1079⟩,⟨(R (R Z1604 u91 91) u96 96),(R u57 Z2923 57),(R Z4005 u86 86),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2034,Z3257,(R Z4097 u124 124),Z2034⟩⟩,⟨⟨Z652,Z2374,Z3762,Z652⟩,⟨(R u71 Z1171 71),Z2753,Z3932,(R u71 Z1171 71)⟩,⟨Z1749,(R u57 Z3003 57),(R Z4040 u91 91),Z1749⟩,⟨(R Z2142 u58 58),Z3324,Z4114,(R Z2142 u58 58)⟩⟩⟩,⟨⟨⟨Z261,(R u44 Z2230 44),Z3454,Z4136⟩,⟨(R u71 Z742 71),(R Z2482 u108 108),Z3854,(R u71 Z742 71)⟩,⟨(R (R Z1495 u89 89) u94 94),Z2817,(R Z3955 u76 76),(R (R Z1495 u89 89) u94 94)⟩,⟨(R u101 Z1891 101),(R u121 Z3137 121),(R Z4066 u96 96),(R u101 Z1891 101)⟩⟩,⟨⟨Z334,(R u37 Z2294 37),Z3589,Z4152⟩,⟨(R (R Z805 u76 76) u96 96),Z2601,Z3880,(R (R Z805 u76 76) u96 96)⟩,⟨Z1557,(R Z2884 u64 64),Z3973,Z1557⟩,⟨Z1958,(R (R Z3207 u94 94) u122 122),Z4085,Z1958⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z2359,Z3666,(R (R Z540 u76 76) u91 91)⟩,⟨(R Z1098 u18 18),Z2661,Z3918,(R Z1098 u18 18)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R u57 Z2929 57) u58 58),(R Z4009 u86 86),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2056,Z3261,Z4102,Z2056⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z2392,Z3780,(R (R Z699 u74 74) u94 94)⟩,⟨Z1196,Z2764,Z3937,Z1196⟩,⟨Z1813,(R u57 Z3014 57),(R (R Z4044 u91 91) u114 114),Z1813⟩,⟨(R (R Z2168 u74 74) u122 122),Z3339,(R Z4120 u114 114),(R (R Z2168 u74 74) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2217 u108 108),Z3385,Z4125⟩,⟨(R u7 Z707 7),Z2414,Z3823,(R u7 Z707 7)⟩,⟨(R u57 Z1250 57),Z2771,(R Z3944 u76 76),(R u57 Z1250 57)⟩,⟨(R (R Z1865 u108 108) u116 116),(R (R (R Z3074 u28 28) u58 58) u64 64),(R Z4049 u91 91),(R (R Z1865 u108 108) u116 116)⟩⟩,⟨⟨(R u7 Z315 7),(R u44 Z2236 44),Z3501,(R Z4141 u114 114)⟩,⟨Z761,(R Z2487 u108 108),Z3862,Z761⟩,⟨Z1503,Z2836,(R Z3961 u86 86),Z1503⟩,⟨(R u101 (R Z1904 u69 69) 101),(R u121 Z3149 121),(R Z4071 u96 96),(R u101 (R Z1904 u69 69) 101)⟩⟩,⟨⟨(R u71 Z369 71),Z2329,Z3614,(R Z4157 u114 114)⟩,⟨Z935,(R (R Z2643 u83 83) u116 116),(R Z3895 u76 76),Z935⟩,⟨Z1565,(R (R Z2908 u88 88) u116 116),Z3978,Z1565⟩,⟨(R u101 (R u71 Z1988 71) 101),(R Z3233 u64 64),Z4090,(R u101 (R u71 Z1988 71) 101)⟩⟩,⟨⟨Z599,Z2367,Z3710,Z599⟩,⟨(R u7 Z1137 7),(R u101 Z2732 101),Z3923,(R u7 Z1137 7)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R u121 Z2940 121),(R (R Z4014 u86 86) u124 124),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u121 Z2093 121),Z3298,Z4107,(R u121 Z2093 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z2221 u108 108),Z3397,Z4129⟩,⟨(R u7 Z716 7),Z2432,Z3828,(R u7 Z716 7)⟩,⟨(R Z1363 u28 28),Z2793,(R Z3948 u76 76),(R Z1363 u28 28)⟩,⟨(R u37 Z1873 37),(R u57 Z3111 57),Z4056,(R u37 Z1873 37)⟩⟩,⟨⟨(R u71 Z320 71),(R u44 Z2240 44),Z3528,Z4145⟩,⟨Z772,(R u121 Z2525 121),Z3873,Z772⟩,⟨Z1514,Z2843,Z3966,Z1514⟩,⟨(R u37 Z1913 37),(R (R Z3180 u58 58) u64 64),(R Z4075 u96 96),(R u37 Z1913 37)⟩⟩,⟨⟨Z444,Z2345,Z3618,Z4161⟩,⟨(R Z1046 u5 5),Z2648,(R Z3901 u86 86),(R Z1046 u5 5)⟩,⟨Z1594,(R u57 Z2919 57),(R (R Z4002 u86 86) u96 96),Z1594⟩,⟨Z2011,Z3245,Z4094,Z2011⟩⟩,⟨⟨Z631,Z2371,Z3754,Z631⟩,⟨(R u7 Z1148 7),(R u101 Z2742 101),(R Z3928 u114 114),(R u7 Z1148 7)⟩,⟨Z1712,(R u57 Z3000 57),(R Z4037 u91 91),Z1712⟩,⟨(R u121 Z2106 121),Z3319,(R Z4111 u124 124),(R u121 Z2106 121)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R u44 Z2226 44),Z3446,Z4133⟩,⟨(R u71 Z736 71),Z2450,Z3833,(R u71 Z736 71)⟩,⟨Z1469,Z2808,(R Z3952 u76 76),Z1469⟩,⟨(R u37 Z1885 37),(R u57 Z3118 57),Z4061,(R u37 Z1885 37)⟩⟩,⟨⟨(R u71 Z331 71),(R u37 Z2278 37),Z3574,Z4149⟩,⟨Z780,(R (R Z2565 u18 18) u58 58),Z3877,Z780⟩,⟨Z1553,(R Z2880 u64 64),Z3970,Z1553⟩,⟨(R u101 Z1936 101),Z3198,Z4080,(R u101 Z1936 101)⟩⟩,⟨⟨Z496,Z2351,Z3641,(R Z4165 u124 124)⟩,⟨Z1080,Z2655,(R Z3910 u96 96),Z1080⟩,⟨Z1614,(R u57 Z2924 57),(R Z4006 u86 86),Z1614⟩,⟨Z2051,Z3258,(R Z4098 u124 124),Z2051⟩⟩,⟨⟨Z675,Z2375,Z3763,Z675⟩,⟨(R u71 Z1175 71),Z2755,(R Z3933 u124 124),(R u71 Z1175 71)⟩,⟨(R (R Z1761 u66 66) u114 114),(R u57 Z3010 57),(R Z4041 u91 91),(R (R Z1761 u66 66) u114 114)⟩,⟨(R (R Z2164 u108 108) u122 122),Z3328,Z4115,(R (R Z2164 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨Z264,(R u44 Z2231 44),Z3458,(R Z4137 u124 124)⟩,⟨(R u71 Z748 71),(R Z2483 u108 108),Z3858,(R u71 Z748 71)⟩,⟨(R (R Z1496 u89 89) u94 94),Z2824,(R Z3956 u76 76),(R (R Z1496 u89 89) u94 94)⟩,⟨(R u101 Z1892 101),(R u121 Z3138 121),(R Z4067 u96 96),(R u101 Z1892 101)⟩⟩,⟨⟨(R u7 Z342 7),(R u101 Z2304 101),Z3591,(R Z4153 u114 114)⟩,⟨(R (R Z809 u76 76) u96 96),Z2615,Z3881,(R (R Z809 u76 76) u96 96)⟩,⟨Z1558,(R Z2885 u64 64),(R Z3974 u114 114),Z1558⟩,⟨(R u37 (R u7 Z1962 7) 37),(R (R Z3209 u94 94) u122 122),Z4086,(R u37 (R u7 Z1962 7) 37)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z2361,Z3668,(R (R Z544 u76 76) u91 91)⟩,⟨(R Z1099 u18 18),Z2664,Z3919,(R Z1099 u18 18)⟩,⟨(R (R Z1631 u28 28) u64 64),(R u121 Z2935 121),(R Z4010 u86 86),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2057,Z3262,Z4103,Z2057⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z2394,Z3784,(R (R Z701 u74 74) u94 94)⟩,⟨Z1197,Z2766,Z3938,Z1197⟩,⟨Z1814,(R u57 Z3015 57),(R Z4045 u91 91),Z1814⟩,⟨(R (R (R Z2169 u74 74) u108 108) u122 122),Z3351,(R Z4121 u114 114),(R (R (R Z2169 u74 74) u108 108) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R Z2218 u108 108),Z3386,(R Z4126 u124 124)⟩,⟨(R u7 Z710 7),Z2418,Z3824,(R u7 Z710 7)⟩,⟨(R u57 Z1251 57),Z2773,(R (R Z3945 u76 76) u96 96),(R u57 Z1251 57)⟩,⟨(R (R Z1866 u68 68) u108 108),Z3105,Z4052,(R (R Z1866 u68 68) u108 108)⟩⟩,⟨⟨(R u7 Z316 7),(R u44 Z2237 44),Z3503,Z4142⟩,⟨Z764,Z2488,Z3864,Z764⟩,⟨Z1504,Z2837,(R Z3963 u91 91),Z1504⟩,⟨Z1905,(R u121 Z3150 121),(R Z4072 u96 96),Z1905⟩⟩,⟨⟨(R u1 Z398 1),Z2335,Z3615,Z4158⟩,⟨(R Z940 u20 20),(R (R Z2644 u83 83) u116 116),(R Z3896 u76 76),(R Z940 u20 20)⟩,⟨Z1566,(R Z2909 u88 88),Z3979,Z1566⟩,⟨(R u101 (R u71 Z1997 71) 101),(R Z3234 u64 64),(R Z4091 u114 114),(R u101 (R u71 Z1997 71) 101)⟩⟩,⟨⟨(R Z621 u5 5),Z2368,Z3746,(R Z621 u5 5)⟩,⟨(R u7 Z1139 7),(R u101 Z2734 101),Z3924,(R u7 Z1139 7)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R u121 Z2942 121),(R Z4015 u86 86),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u121 Z2096 121),Z3304,(R Z4108 u114 114),(R u121 Z2096 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2222,Z3434,Z4130⟩,⟨(R u7 Z719 7),Z2434,Z3829,(R u7 Z719 7)⟩,⟨(R Z1364 u28 28),(R (R Z2802 u86 86) u114 114),(R Z3949 u76 76),(R Z1364 u28 28)⟩,⟨(R u37 Z1876 37),(R u57 Z3112 57),Z4057,(R u37 Z1876 37)⟩⟩,⟨⟨(R u71 Z321 71),(R u44 Z2241 44),Z3534,Z4146⟩,⟨Z774,(R (R Z2537 u81 81) u114 114),Z3874,Z774⟩,⟨Z1515,Z2855,Z3967,Z1515⟩,⟨(R u101 Z1933 101),(R (R Z3181 u58 58) u64 64),(R (R Z4076 u96 96) u124 124),(R u101 Z1933 101)⟩⟩,⟨⟨Z453,Z2346,Z3619,(R Z4162 u124 124)⟩,⟨(R Z1049 u5 5),Z2649,(R Z3902 u86 86),(R Z1049 u5 5)⟩,⟨Z1595,(R u57 Z2920 57),(R Z4003 u86 86),Z1595⟩,⟨Z2027,Z3252,Z4095,Z2027⟩⟩,⟨⟨Z635,Z2372,Z3756,Z635⟩,⟨(R u7 Z1149 7),(R u101 Z2745 101),Z3929,(R u7 Z1149 7)⟩,⟨Z1732,(R u57 Z3001 57),(R Z4038 u91 91),Z1732⟩,⟨Z2117,Z3321,Z4112,Z2117⟩⟩⟩,⟨⟨⟨Z247,(R u44 Z2227 44),Z3449,(R Z4134 u114 114)⟩,⟨(R u71 Z739 71),(R Z2459 u64 64),Z3835,(R u71 Z739 71)⟩,⟨Z1470,Z2811,(R Z3953 u76 76),Z1470⟩,⟨(R u37 (R Z1888 u5 5) 37),(R u121 Z3132 121),(R Z4062 u124 124),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨(R u71 Z332 71),(R u37 Z2285 37),Z3575,(R Z4150 u124 124)⟩,⟨Z788,(R (R Z2567 u18 18) u58 58),Z3878,Z788⟩,⟨Z1554,(R Z2881 u64 64),Z3971,Z1554⟩,⟨(R u101 Z1937 101),(R Z3205 u122 122),Z4082,(R u101 Z1937 101)⟩⟩,⟨⟨Z499,Z2356,Z3661,(R Z4166 u124 124)⟩,⟨Z1091,Z2658,Z3914,Z1091⟩,⟨(R Z1627 u28 28),(R u57 Z2925 57),(R Z4007 u86 86),(R Z1627 u28 28)⟩,⟨Z2054,Z3259,Z4100,Z2054⟩⟩,⟨⟨Z676,Z2382,Z3776,Z676⟩,⟨Z1184,Z2758,(R Z3934 u124 124),Z1184⟩,⟨(R (R Z1763 u66 66) u114 114),(R u57 Z3011 57),(R Z4042 u91 91),(R (R Z1763 u66 66) u114 114)⟩,⟨(R (R (R Z2166 u74 74) u108 108) u122 122),Z3331,Z4116,(R (R (R Z2166 u74 74) u108 108) u122 122)⟩⟩⟩,⟨⟨⟨Z267,(R u44 Z2232 44),Z3469,Z4138⟩,⟨(R u71 Z749 71),(R Z2484 u108 108),Z3859,(R u71 Z749 71)⟩,⟨(R (R Z1498 u89 89) u94 94),Z2829,(R (R Z3957 u76 76) u124 124),(R (R Z1498 u89 89) u94 94)⟩,⟨(R u101 Z1895 101),(R u121 Z3142 121),(R Z4068 u96 96),(R u101 Z1895 101)⟩⟩,⟨⟨(R u7 Z343 7),(R u101 Z2307 101),Z3596,(R Z4154 u114 114)⟩,⟨(R u1 Z823 1),Z2632,Z3882,(R u1 Z823 1)⟩,⟨Z1559,Z2888,Z3975,Z1559⟩,⟨(R u37 (R u7 Z1971 7) 37),(R (R Z3210 u94 94) u122 122),Z4087,(R u37 (R u7 Z1971 7) 37)⟩⟩,⟨⟨(R u44 Z553 44),Z2362,Z3670,(R u44 Z553 44)⟩,⟨Z1100,(R u37 Z2710 37),Z3920,Z1100⟩,⟨(R (R Z1632 u28 28) u64 64),(R u121 Z2936 121),(R (R Z4011 u86 86) u114 114),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2064,Z3263,Z4104,Z2064⟩⟩,⟨⟨(R Z702 u94 94),Z2404,Z3787,(R Z702 u94 94)⟩,⟨Z1202,Z2767,(R Z3939 u76 76),Z1202⟩,⟨Z1817,(R u121 Z3036 121),(R Z4046 u91 91),Z1817⟩,⟨Z2170,Z3359,Z4122,Z2170⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2226918 ok2226918)
