import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s1568694 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 102816082649251) (lf 121510599237843) (lf 68726792364093)) (node (lf 1204243) (lf 105015777091751) (lf 53332555816989) (lf 3391773)) (node (lf 102814874558611) (lf 34638576148511) (lf 1612349146718330918) (lf 3440993)) (node (lf 2886000675) (lf 14362935495) (lf 139104127639725) (lf 1572928))) (node (node (lf 11074183301) (lf 8707709976289488486540) (lf 1540279456911376406) (lf 17114718431)) (node (lf 10182981046450943836164) (lf 12416639145) (lf 9298167940976811278492) (lf 3359031)) (node (lf 121506572230805) (lf 9371810785588751483038) (lf 62129454243913) (lf 3441009)) (node (lf 10773348923201055662084) (lf 8560226109437932765320) (lf 69826438324327) (lf 126456051843126))) (node (node (lf 110512261177481) (lf 62126769446959) (lf 48933972287513) (lf 3195139)) (node (lf 47832447000599) (lf 9224227824150619963546) (lf 1843297) (lf 3522881)) (node (lf 12819112095) (lf 12953575585) (lf 128108608430249) (lf 3408255)) (node (lf 10847144912193109418018) (lf 15906513101) (lf 13577312605488510795824) (lf 131955623329876))) (node (node (lf 11678236816) (lf 132503030833297) (lf 8265118743802991411352) (lf 3326223)) (node (lf 31338296188949) (lf 139100906021021) (lf 15504007331) (lf 3178833)) (node (lf 35736342700049) (lf 117111478853765) (lf 16040943787) (lf 100066832859176)) (node (lf 97318121824421) (lf 123709085524113) (lf 1024085) (lf 139654889193596)))) (node (node (node (lf 10872832132) (lf 1417261) (lf 117112149942421) (lf 16980484317)) (node (lf 10403094675) (lf 855785096552530086) (lf 68725987057741) (lf 3227943)) (node (lf 120409073868947) (lf 69823216672815) (lf 128108608413863) (lf 3539297)) (node (lf 11476983971) (lf 44535120437257) (lf 132507057627309) (lf 1835104))) (node (node (lf 1122313) (lf 7449468967) (lf 999917878962176198) (lf 2089213)) (node (lf 86321931657349) (lf 12416524441) (lf 69825498701911) (lf 3522871)) (node (lf 8117414157133615939732) (lf 35738356260913) (lf 62129454227497) (lf 3539313)) (node (lf 95119098552453) (lf 876635) (lf 140203773485287) (lf 117660629778496))) (node (node (lf 900812294115631236) (lf 35737416572945) (lf 14564384981) (lf 3350935)) (node (lf 100615582834835) (lf 35738222026797) (lf 12986944728738600517712) (lf 3227975)) (node (lf 14966579355) (lf 1613893) (lf 15638241449) (lf 3539327)) (node (lf 100617059377319) (lf 15906611405) (lf 16175194289) (lf 131955757547606))) (node (node (lf 5435957257) (lf 8855301943827497287824) (lf 14967087323) (lf 3211543)) (node (lf 84628054252200188107210760) (lf 1135012671898615964) (lf 13134568226422339960868) (lf 3391829)) (node (lf 106113677910173) (lf 125907840311429) (lf 62129722712165) (lf 125355600674856)) (node (lf 101716168319113) (lf 1080987069898653840) (lf 1777849) (lf 101716168319113)))) (node (node (node (lf 4630618117) (lf 103915460059301) (lf 990910679573217428) (lf 2089087)) (node (lf 14161240211) (lf 855784546461073558) (lf 139103053766813) (lf 3424553)) (node (lf 51131384569877) (lf 106115691405471) (lf 1071984270166999206) (lf 3457383)) (node (lf 8338730055520019054755) (lf 99135754527527676485877768) (lf 139104127393965) (lf 2064508))) (node (node (lf 40133852274697) (lf 12819226795) (lf 999917328870719638) (lf 2072817)) (node (lf 702645114753925252) (lf 1414164371881811994) (lf 69825364418591) (lf 3522875)) (node (lf 1302559) (lf 11806208975238779568176) (lf 15638257893) (lf 3219847)) (node (lf 774711505958748292) (lf 1925339) (lf 1144046262788341934) (lf 116561655005256))) (node (node (lf 95118293082253) (lf 91882494582086001678942224) (lf 123709622493385) (lf 3178761)) (node (lf 118209782145171) (lf 68723839311917) (lf 12986944727638820388896) (lf 3424585)) (node (lf 1318945) (lf 46734143692805) (lf 15638012073) (lf 131951596797976)) (node (lf 819750800968704162) (lf 53331750395977) (lf 2056419) (lf 131956428636256))) (node (node (lf 10805715085) (lf 12550824099) (lf 14967070931) (lf 3408153)) (node (lf 7969822190145161576596) (lf 35738356244511) (lf 130307497435301) (lf 3424599)) (node (lf 123705863938201) (lf 1026937276696404100) (lf 62129722662989) (lf 1409068)) (node (lf 8560118009301034123400) (lf 14698602707) (lf 16980599003) (lf 8560118009301034123400)))) (node (node (node (lf 11074084997) (lf 130303739076749) (lf 1761367) (lf 210015244501054)) (node (lf 46730922074131) (lf 31339772715033) (lf 139103053717709) (lf 3195179)) (node (lf 88521223397525) (lf 140200551866543) (lf 1908841) (lf 3391851)) (node (lf 55528357404707) (lf 119310502125705) (lf 69826572574827) (lf 109963377180726))) (node (node (lf 92918464454789) (lf 16040583343) (lf 53332287348761) (lf 1974465)) (node (lf 30238247673875) (lf 102816351084699) (lf 1008928926708973726) (lf 3408193)) (node (lf 4228112407) (lf 11806208974138999439392) (lf 132506789404873) (lf 3473789)) (node (lf 30239724216359) (lf 6241787981) (lf 62129722695729) (lf 131954818023496))) (node (node (lf 148437157003280) (lf 106114751783081) (lf 14564368537) (lf 3211535)) (node (lf 963870386419859607) (lf 106115557187757) (lf 15504023779) (lf 3162443)) (node (lf 18143888220177) (lf 117111747322053) (lf 1630363545496281130) (lf 116558702215196)) (node (lf 57727112224777) (lf 62127843385361) (lf 1859763) (lf 139653278580836))) (node (node (lf 11879587985) (lf 1396149973103861798) (lf 9224371956933029675162) (lf 3522841)) (node (lf 1269787) (lf 69823350956087) (lf 1062975421309026468) (lf 3359067)) (node (lf 8265006124671624741008) (lf 179226167279687) (lf 132507057873125) (lf 126455380754476)) (node (lf 10994736874783114616866) (lf 1744981) (lf 17114816699) (lf 10994736874783114616866))))) (node (node (node (node (lf 1204357) (lf 129205167022243) (lf 119311307530437) (lf 1711436585126035516)) (node (lf 1543675923) (lf 105015777091735) (lf 53332555767885) (lf 3522845)) (node (lf 120407060603027) (lf 69823216705591) (lf 1612345848116068390) (lf 3473761)) (node (lf 11208532131) (lf 15436677319) (lf 139104396091621) (lf 1638472))) (node (node (lf 13221666949) (lf 8707709974640019669132) (lf 12617996333166656798742) (lf 17114718399)) (node (lf 86321931657363) (lf 12416639129) (lf 1826911) (lf 3424567)) (node (lf 121508719730837) (lf 9371810785588483047582) (lf 62129454243881) (lf 3457393)) (node (lf 95119098552483) (lf 8560262138234951729288) (lf 69826438324271) (lf 131953610063926))) (node (node (lf 110512261243017) (lf 35737416605737) (lf 53332287234073) (lf 3227907)) (node (lf 47832446984211) (lf 9224218816401005428890) (lf 53332690051153) (lf 3547567)) (node (lf 14966595743) (lf 12953559225) (lf 16175145189) (lf 3441023)) (node (lf 96218610196643) (lf 14832738501) (lf 13577312605488242360368) (lf 123159664394326))) (node (node (lf 1187857) (lf 106114751733905) (lf 1794139) (lf 3490065)) (node (lf 31338296188937) (lf 139100905906333) (lf 15772442787) (lf 3211601)) (node (lf 53328528744465) (lf 125907571875973) (lf 15772442795) (lf 109962437656616)) (node (lf 97318121824393) (lf 132505178546321) (lf 827477) (lf 97318121824393)))) (node (node (node (lf 1089541) (lf 33538393350181) (lf 121510599237829) (lf 16980484285)) (node (lf 12013707411) (lf 855785096552530070) (lf 68725987057693) (lf 3260711)) (node (lf 981871590655615122) (lf 69823216672799) (lf 131407143526599) (lf 3391845)) (node (lf 12013854883) (lf 99135754527527676485877828) (lf 139104127590605) (lf 1867876))) (node (node (lf 22541666164741) (lf 12819243183) (lf 999917878962176150) (lf 2089201)) (node (lf 117108525703317) (lf 864792845495894168) (lf 53332690001951) (lf 3359035)) (node (lf 8117414157133615939724) (lf 35738356260897) (lf 57731139051561) (lf 3252619)) (node (lf 125905692598437) (lf 181426532859980) (lf 131407411994799) (lf 123158187999296))) (node (node (lf 900812294652502148) (lf 62126769446953) (lf 119311441764505) (lf 3449251)) (node (lf 118207768879251) (lf 35738222026781) (lf 12986944728738600517664) (lf 3342663)) (node (lf 12819095703) (lf 46734412161093) (lf 128108474212521) (lf 92369177608216)) (node (lf 127005875314855) (lf 14832738445) (lf 16175177937) (lf 138552827412566))) (node (node (lf 5436219409) (lf 12550856883) (lf 14832853203) (lf 3227927)) (node (lf 84628054252200188107194376) (lf 1564735) (lf 128108474425541) (lf 3539285)) (node (lf 123705863954589) (lf 125908377182341) (lf 68727060930667) (lf 126455112319016)) (node (lf 8560118009301034123428) (lf 14430150867) (lf 15638143161) (lf 8560118009301034123428)))) (node (node (node (lf 4630683653) (lf 130303739125925) (lf 972894631594852500) (lf 69826438225983)) (node (lf 7748434236364146507923) (lf 1515577) (lf 123709890928845) (lf 3457321)) (node (lf 85837127537679366701088780) (lf 105015911309487) (lf 1044962122311188646) (lf 3506535)) (node (lf 1351717) (lf 99135754527527676485861384) (lf 8855504637150434525356) (lf 2080894))) (node (node (lf 40134926016521) (lf 16040452267) (lf 1777753) (lf 2072801)) (node (lf 954846693886673028) (lf 1414164371814563866) (lf 123710025195735) (lf 3195197)) (node (lf 4228128799) (lf 11806208975238779568160) (lf 128108608659657) (lf 3375485)) (node (lf 1026915284114751620) (lf 15705260236) (lf 1974385) (lf 117661166649416))) (node (node (lf 95118293049477) (lf 97318524526761) (lf 15101272277) (lf 3326217)) (node (lf 118209782210711) (lf 68723839311901) (lf 15101321437) (lf 3457353)) (node (lf 35736342749209) (lf 55530236715013) (lf 8855486620552901755048) (lf 138548666662936)) (node (lf 1035923583082487970) (lf 62128917192781) (lf 2056403) (lf 138553498501216))) (node (node (lf 10805715081) (lf 12550824083) (lf 16846151899) (lf 3424537)) (node (lf 7969822186296669536392) (lf 69823350956091) (lf 1062977070778040516) (lf 3473751)) (node (lf 106113677893777) (lf 1026937276964839556) (lf 62129722662957) (lf 105564659515436)) (node (lf 8560118009301034107016) (lf 14430134419) (lf 16980598971) (lf 8560118009301034107016)))) (node (node (node (lf 13221568645) (lf 6936768500368374268044) (lf 52232641372183) (lf 1720444884026638398)) (node (lf 15944596496389) (lf 35737953443865) (lf 121510330736797) (lf 3391789)) (node (lf 88521223397517) (lf 140200551866527) (lf 62129454243941) (lf 3285391)) (node (lf 24741763391493) (lf 119310502109321) (lf 69826572574823) (lf 117659958689846))) (node (node (lf 110511187370117) (lf 1450033) (lf 48934106505241) (lf 1843393)) (node (lf 47830433718291) (lf 7010609527555859234970) (lf 1144037465621479582) (lf 3440961)) (node (lf 86441664369572614550798358) (lf 106115691389089) (lf 132506789404841) (lf 3539325)) (node (lf 56628003282983) (lf 5167947789) (lf 62129454063665) (lf 138551887888456))) (node (node (lf 1302673) (lf 132503030849705) (lf 15101272265) (lf 3244303)) (node (lf 963870386419851410) (lf 106115557187741) (lf 15772459235) (lf 3195211)) (node (lf 35736342732825) (lf 125907840344261) (lf 16040960235) (lf 123155772080156)) (node (lf 89464347826477860678582308) (lf 62128917192721) (lf 1728691) (lf 131956831289446))) (node (node (lf 14027071633) (lf 1396149973103861782) (lf 1810525) (lf 3195163)) (node (lf 10404368998033204142098) (lf 69823350956079) (lf 1062977070777794724) (lf 3318163)) (node (lf 8265006124671490523280) (lf 179227241021511) (lf 132507057873069) (lf 138550008840236)) (node (lf 102816082665643) (lf 51132995510293) (lf 16846250171) (lf 102816082665643))))) (node (node (node (node (lf 1335429) (lf 1053937981860438178) (lf 119311307530389) (lf 16980599021)) (node (lf 1812127763) (lf 101717107859607) (lf 68725987057749) (lf 3522847)) (node (lf 120409073885339) (lf 69823216705583) (lf 13208364209916567142438) (lf 3490145)) (node (lf 11476967587) (lf 15436792007) (lf 132507057823949) (lf 1736788))) (node (node (lf 13221798021) (lf 8707709976289488437388) (lf 119311441748167) (lf 17114587327)) (node (lf 117108257235091) (lf 12953526441) (lf 53332690034775) (lf 3473719)) (node (lf 6936696433977169445004) (lf 1581121) (lf 57731273269289) (lf 3482023)) (node (lf 125905424130211) (lf 8560262142083443769480) (lf 69826438291503) (lf 138550679928886))) (node (node (lf 756688309946753156) (lf 62125695672361) (lf 123709622509781) (lf 3252619)) (node (lf 47832447049751) (lf 9224227823600260169882) (lf 53332690018337) (lf 3178821)) (node (lf 10671579287) (lf 12953526433) (lf 132506789388489) (lf 3473791)) (node (lf 100616656707747) (lf 15906480325) (lf 13577312604388730732592) (lf 125358687682646))) (node (node (lf 3288473613) (lf 132503030800529) (lf 6376087579) (lf 3195157)) (node (lf 84628054252200188107210772) (lf 1135012671898730668) (lf 1053968771944571042) (lf 3342673)) (node (lf 53330676293657) (lf 125908377247941) (lf 9224444023324234498218) (lf 117659019165736)) (node (lf 101716168335497) (lf 1080987069898653896) (lf 1908953) (lf 101716168335497)))) (node (node (node (lf 2483101701) (lf 90673421238059478307651620) (lf 119311307415701) (lf 16980353213)) (node (lf 10403111059) (lf 828762948696850582) (lf 139103053766869) (lf 3375401)) (node (lf 1286173) (lf 106115691405495) (lf 127008828350631) (lf 3359079)) (node (lf 15235080355) (lf 99135164195684672269221896) (lf 139104127590573) (lf 1884262))) (node (node (lf 40134925950981) (lf 16040468655) (lf 972895731106496662) (lf 2089185)) (node (lf 117108257235077) (lf 1531963) (lf 69825498701855) (lf 3391803)) (node (lf 8117414155484147122316) (lf 35738356228145) (lf 62129453998121) (lf 3449251)) (node (lf 125905424130181) (lf 1794253) (lf 1080995317913796782) (lf 125357211287616))) (node (node (lf 1155085) (lf 62125695639569) (lf 14564384969) (lf 3547567)) (node (lf 118209782161559) (lf 68723839311931) (lf 12986944728738600452128) (lf 3375433)) (node (lf 14966579351) (lf 55530505183301) (lf 16175145161) (lf 1245208)) (node (lf 127005875298467) (lf 15906480269) (lf 16175177905) (lf 125359358771296))) (node (node (lf 82209907429036952849055752) (lf 12282388643) (lf 16846135515) (lf 3277079)) (node (lf 101715094462601) (lf 35738356244535) (lf 130307497681093) (lf 3359063)) (node (lf 106113677910169) (lf 954875284611965060) (lf 62129722712109) (lf 131952670539816)) (node (lf 8560081976655523119240) (lf 14698586323) (lf 15571026104) (lf 8560081976655523119240)))) (node (node (node (lf 4630814725) (lf 130303739125901) (lf 990909030104334484) (lf 210015244632158)) (node (lf 1220629) (lf 35737953558569) (lf 139103322218709) (lf 3506473)) (node (lf 85837127663781805736280084) (lf 105015911309471) (lf 1071984270166769830) (lf 3539303)) (node (lf 24741763391523) (lf 128106595147973) (lf 1957999) (lf 102266795671606))) (node (node (lf 40134926082057) (lf 12819226791) (lf 53332287348821) (lf 2072769)) (node (lf 1237015) (lf 105015911211163) (lf 140202699612375) (lf 3350935)) (node (lf 2080595991) (lf 11806208975238779502624) (lf 128108608659625) (lf 3391869)) (node (lf 1368103) (lf 1679437) (lf 62129856946225) (lf 123158724870216))) (node (node (lf 112711552966797) (lf 106114751783085) (lf 14564368585) (lf 3195149)) (node (lf 819742003801809042) (lf 68723570745373) (lf 15101305041) (lf 3490121)) (node (lf 53328528793625) (lf 11953868503918762827780) (lf 1925227) (lf 94568469331996)) (node (lf 1035927981531652258) (lf 62128917192777) (lf 2056371) (lf 126459138850916))) (node (node (lf 11879456905) (lf 1499191) (lf 14967070875) (lf 3473689)) (node (lf 7969822190145161576584) (lf 35738356211759) (lf 1062977070778040484) (lf 3490135)) (node (lf 123705863938193) (lf 1630279) (lf 68727060930637) (lf 116559775957036)) (node (lf 1400875) (lf 14698569875) (lf 17114816747) (lf 1400875)))) (node (node (node (lf 10000375941) (lf 8707709976289488486564) (lf 1540282755513507910) (lf 17114816751)) (node (lf 46731190542357) (lf 12953526455) (lf 139103053717661) (lf 3178801)) (node (lf 86322065875085) (lf 140200551833775) (lf 57731273498697) (lf 3375473)) (node (lf 55528357437477) (lf 8560262142083443769540) (lf 62129856897071) (lf 123157516910646))) (node (node (lf 110512261111941) (lf 35737416622121) (lf 53332287332425) (lf 1144052859925168320)) (node (lf 30238650343447) (lf 9224227824150620029098) (lf 1144037465621446814) (lf 3473729)) (node (lf 10805829787) (lf 12953575609) (lf 15638257865) (lf 3359103)) (node (lf 56628540153895) (lf 14027432133) (lf 13577312605488510992464) (lf 123159530176596))) (node (node (lf 1433745) (lf 97318390276241) (lf 15101272217) (lf 3260687)) (node (lf 1253401) (lf 103916399599773) (lf 15369789603) (lf 3244363)) (node (lf 53328528777241) (lf 112713432342661) (lf 15906726059) (lf 94569274638376)) (node (lf 89464347826477860678582280) (lf 12396644407632368042000) (lf 137454121795762) (lf 138553901154406))) (node (node (lf 14027202705) (lf 1396146674501730326) (lf 53332555817045) (lf 3244315)) (node (lf 87421711769747) (lf 69823350956063) (lf 1892455) (lf 3375457)) (node (lf 2617548835) (lf 179227241136199) (lf 139104127639781) (lf 1490998)) (node (lf 102815948431523) (lf 6241820693) (lf 16846119099) (lf 102815948431523))))) (node (node (node (node (lf 1335443) (lf 1053944579064430763) (lf 121510330785989) (lf 16980599005)) (node (lf 10134659219) (lf 105015642742935) (lf 53332555767837) (lf 3227941)) (node (lf 120407194820755) (lf 69823216705567) (lf 131407277777095) (lf 3514795)) (node (lf 15235063971) (lf 1646665) (lf 132507057823917) (lf 1753174))) (node (node (lf 7231862348606289805445) (lf 7449485359) (lf 119311441649815) (lf 1148555359906676926)) (node (lf 117108525670547) (lf 12953526425) (lf 69825498701915) (lf 3506487)) (node (lf 8117288054694580748428) (lf 35738356260921) (lf 62129454227529) (lf 3506545)) (node (lf 125905692565667) (lf 8560262142083443753096) (lf 132507192090855) (lf 105565599039546))) (node (node (lf 900803498022609028) (lf 62126769446957) (lf 119311441764553) (lf 3326211)) (node (lf 10256777044239291965458) (lf 1548349) (lf 53332689952801) (lf 3227973)) (node (lf 12819095707) (lf 7121298999747529801888) (lf 15638241481) (lf 3506559)) (node (lf 127004935774371) (lf 13758931085) (lf 16175194349) (lf 126458199326806))) (node (node (lf 2214731785) (lf 8855301943827497320592) (lf 1558297154291458074) (lf 3227925)) (node (lf 84628054252196339615170568) (lf 1135012671898730652) (lf 59930162274341) (lf 3375445)) (node (lf 53330676293649) (lf 117111747289221) (lf 1941613) (lf 123156577386536)) (node (lf 97318121808009) (lf 1080978823225868432) (lf 1908921) (lf 97318121808009)))) (node (node (node (lf 4630585349) (lf 103915728511147) (lf 990910679573217476) (lf 1139548160517701820)) (node (lf 14161207443) (lf 855785096552431766) (lf 121510733455517) (lf 3408169)) (node (lf 33537319477269) (lf 106115691405487) (lf 1071984270166999238) (lf 3424615)) (node (lf 15235113123) (lf 99135754527523827993837576) (lf 130307497500845) (lf 1966192))) (node (node (lf 22541666230281) (lf 11745452199) (lf 999917878962077846) (lf 2089153)) (node (lf 117108525670533) (lf 1414164371881812010) (lf 69825364451415) (lf 3506491)) (node (lf 8117414157133615890572) (lf 35737953509409) (lf 132506789404901) (lf 3187075)) (node (lf 125905692565637) (lf 1925325) (lf 1144046262788374702) (lf 138551351017536))) (node (node (lf 9887797121270329483268) (lf 62126769446929) (lf 14564384921) (lf 3383707)) (node (lf 100615985488019) (lf 35738221912093) (lf 12986944728738332016672) (lf 3408201)) (node (lf 14966841503) (lf 55531042054213) (lf 16175145129) (lf 105563317338136)) (node (lf 127005875364007) (lf 1712209) (lf 8892402629997261095088) (lf 126458870415456))) (node (node (lf 9731940489) (lf 12282388627) (lf 14832853147) (lf 3375385)) (node (lf 7969714099905612644488) (lf 35738356244527) (lf 130307766132901) (lf 3408215)) (node (lf 88521223381137) (lf 1026932878649892996) (lf 68727060930661) (lf 138549740404776)) (node (lf 8560118005452542083208) (lf 14295916691) (lf 16980599019) (lf 8560118005452542083208)))) (node (node (node (lf 10000343173) (lf 130304812884133) (lf 990910679573102740) (lf 210015244632126)) (node (lf 15944596496403) (lf 35737953558553) (lf 123709890928797) (lf 3522857)) (node (lf 85837127663781805736230924) (lf 140200551866551) (lf 1071983720075411622) (lf 3359083)) (node (lf 55528088969251) (lf 110514274869385) (lf 62129856929895) (lf 105565330604086))) (node (node (lf 9740205152083120300036) (lf 16040452263) (lf 53332287348809) (lf 1974497)) (node (lf 17044108140563) (lf 138001528610971) (lf 140202699579551) (lf 3375425)) (node (lf 4228112411) (lf 11806208975238511067168) (lf 16175145191) (lf 3416479)) (node (lf 30239321546787) (lf 5436448837) (lf 62129856716849) (lf 125357748158536))) (node (node (lf 918828891648401540) (lf 132503030849709) (lf 119311307448473) (lf 3162383)) (node (lf 963857191877664914) (lf 11658900734477227884572) (lf 8302034753247350751392) (lf 3539273)) (node (lf 53330676293663) (lf 11953940561512800755716) (lf 7449976939) (lf 1277980)) (node (lf 1384489) (lf 53331750363153) (lf 1859795) (lf 131956697071716))) (node (node (lf 14026940553) (lf 34638307581975) (lf 16846119067) (lf 3490073)) (node (lf 7969822190145161560200) (lf 35738356211743) (lf 1044961022799544484) (lf 3539287)) (node (lf 8265006124671624773784) (lf 56630687899719) (lf 68727060930605) (lf 125355869110316)) (node (lf 58827831877675) (lf 981902380739747986) (lf 17114816731) (lf 58827831877675)))) (node (node (node (lf 11074117765) (lf 8707655931444491223180) (lf 1540282755513507862) (lf 17114816735)) (node (lf 46730922074117) (lf 101717107875993) (lf 139103053652125) (lf 3309873)) (node (lf 103914386186389) (lf 140200551833759) (lf 57731273498665) (lf 3408241)) (node (lf 55528088969221) (lf 7969930299079227113608) (lf 69826572574767) (lf 125356540198966))) (node (node (lf 110511187435657) (lf 62125695688745) (lf 53332287332377) (lf 3187075)) (node (lf 47830836387863) (lf 9224227824150620029082) (lf 1144036915530088606) (lf 3506497)) (node (lf 10805829783) (lf 12953575601) (lf 15638257833) (lf 3383707)) (node (lf 10847144907794660253730) (lf 14832771277) (lf 13577312605488510992432) (lf 125358553464916))) (node (node (lf 1433759) (lf 106114751766673) (lf 14564270233) (lf 3293455)) (node (lf 31338296188951) (lf 139100906021037) (lf 15772475619) (lf 3342667)) (node (lf 53330676293661) (lf 125908377215173) (lf 16846282987) (lf 1376296)) (node (lf 89464347826477860678565896) (lf 12396716465226405969936) (lf 1024101) (lf 138554572243056))) (node (node (lf 7674638256168252833928) (lf 1396149973036613654) (lf 68725987057755) (lf 3277083)) (node (lf 102815008792731) (lf 34638576148527) (lf 1612349146718330950) (lf 3408225)) (node (lf 2885984291) (lf 127008023060679) (lf 130307900350637) (lf 1523770)) (node (lf 129205167038635) (lf 12544200349672429617172) (lf 2072701) (lf 129205167038635))))))
set_option maxRecDepth 524288 in
private def p1568694 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cc432a46578e5e195a09dc6c302751a5e36186968da31cb4368465b8e6e196a356c7370d5901b6383806c8dab1c1c37a46d38e0e1b52342c7250e45198e39287108cbf1c9436945598e7e1562233c73f08cd156638b85588cb71c642ac44678df2119a09dc685027501b6331806c80b3197c02c46578cae0162323c65b00b100063238000928f188c2ad85c70b5d237629688dc912f09ac44b47e7889a1f9a446c26b1119247e119891e928b166c280494386fe143a2eac5d500b1215e2ca86268c83190400046b18d861ac2355c73f0d5501e603c885692830974030493f8ace088a12bc26104ae018249ec1b504f924ee0fe82bc8cfb17ec15e464381f60004321867c92730ad410d493781a60a2a1e5c3c907960882258c26b05ba12c249ac26b096317ec0ff82bc895f12c425788469267161c38dc1ab09f51b160de859b0a0919761bf842e8c7f18fc36245d58e361972160c3bf07d10aee16085d5057511b6236846f057d24c60288124925f02d413e492d819610aa495c5950c2d0c7e18e831f00c124a61ea85c4924f136428749258a8a13ca45bc03d116d248e05a842a924302d4251842a923f1584102491d835a13d248dc1a303fa086a48cc4a50839245e028816f025d1b1e39586c6922b13842ee49138a420ddc1c5841d0dda1b32378c4cb0c97192c3784911885a10bc1f884ba8dbf1fc419943ab8dbe0eaa487c8ff0fee0cca2a6c5ed0a9a18f2486c58709f5242e24e841083cb0a2c0f2829088a3125c228841692130f5c1c8470b851a0a2c11a870a920f117c2a88043074524163fb88fe920702f405c87f29203071442148ff818209ea47ec25f04aa018234ec69d00b123ee0ae84d08cf3110c47246738e5a19ca326c64d0cf1196632c80588fd30ddc27f464f8c9e03043f448f98d761a8c45f48f780aa088a47ac0590dc21cbc32b48f383960a22478c7f503bd1a46396869091df14bc27a48ed90761342475c1df066e1fd63fa869091d30f540b28393066e239e3fa86d091cb0f5426848e386ea144a470c0d10519237e165815b066523760b2824b053600d40ef80eb0d271a4c392867491b7033421648d9887e0594072434f890e10f41a783fe91af0bac14448d5888200d407548d3838a0a22468c36509f1233e0cd81de919b0b2419848cb836a140a17fc1b905fe09e233bc7070ced23263fa86729157136429a88aa918f22c40d681ef09ea13dc1e2801b06d9231629683d50721230e066828c918313641bf85330a251f9e29e87e6917f06f413c48bd8a621442376c73f0dd922ee237810a9173152445bc1ad03dd22d603c8060916713641af853309ed22c60d6836b09ed22be25983f1085122b617c83309157069427a48a98abe177212dc25b00c1229e26d84f2914b072c28946d9815a104a31fc63f0db20eaa451c59b0952186a450c24f07b6171244fc55b0b5e08e411982bc8fcf0dfc43385d70a2505ee2cd85230fcd05de0bb805b02f522760a484750975226e11b822d03e12266181827a912f2234030889581fe0c5415f488d83f62232449c35f09e522462cd85bc911f040442a46db8db60eaa446c3130579222e18c831b00c122260fe82c2910f02ac188c49d07d61042187c30f06212216254861890e704f415f82c3028221ca441c317051522062eb841090ff07c40c181f290fb1214268487b861a0a2a43cc1c900c121de3c288758bc61e2a439c23100c121c626c84f290df163427a46818e6e1a02436c31f051521ae1d183a506b60fa2434c5f90589219e1bf842c90cb17f4162485d90ba0dca431c4550bd921861af84f68387068c12981c303d9217e0e2826d051921761d283a306b20fa2188c31100c1215e115870b82820182341c64d0d050ef639b870a86e70e941d183bd06e5192e3258700906f175c26e8857082519ee398867a8d371cdc34d46e989a220dc374485b8a8e17b234cc7310d3121662eb84f68fff1ffc3404857814a002242ac3ef0125214e3c088518c6a1e42345c71b0d15213e30a884d904e1bf2425c5d909ed1aa6354841f0c9a1bda424c59d0b2e211e02c83ab0cb21cc436d484587621282421c289051a052c06b48418692104a41fc5d7080613da41ec49708211ff63fe833890771afc382c7070e0920e622c85ec8e6b1cd441bc7370dfd20d61f5842c906716fc30a8831904e1c72406c6170e7b203439e481989521b0636088190c311c3e396870e905f1934354482d8a9213d2415c48702be132a414c15f0669209e39f873c904b0a6c19b48238e1e1cb43a1482189b214d4288481f828a023406a481d8c9e1bb420f481b82b60ce240cc64d0e91205e3a186a38e5a1a8a40ac41f10271d0c408c72d0de1203e1f685dc901b1cfc35b480b87d610a2404c0a507de1042403c059006e195c39786508d97014411246618d96192602c86490cc1201602880609007122c26548018b0e13d23ffc7370d711ff635c87fb8e6e1cd23fcc3f50bb91c3639f870c8fef1adc350c73f0d411fd639686ba8fe7000402c86410e621962322c0010c87191432147f18c9a1b023f7c0b504f51fb639b86e88dbb00041d586430e561b723f5c10505851fa6350827a8d3b195c397869c82d705d40b580608a7714ec0e581f08fcf06f428040c5818a12ac20f44818902129426547e586be103a3f1c2970e99) (ReplayFast.packedGroup 6 0x20c630d8831144128fe41386c88b6f16dc30b4a3d8dda204437e8743135128ee36a841e947320ec2674911885e10b448885db029e24da40ac289051a0bac05a88150c3528de1c2844d070528d626c83af0afa28964bf8a2509e528ce1a484f2945f163451749df85f6167c12089df0c3528c61c584ff0e1a1b32517c1ab12fd28b617d8241066d1ace1f5840e85af196435982d69457137c2ee4a29815a104c00d80f292b30f6c4ac481d887226fc40e86b6944f144c0c18236944b00941b647f78fee09ea511c83b066d28861ea852d0b85287e2b985be904b05944124a1d89fe1c4c36a841c9437030401a80e694330dac01084fa8c270a6c3094a0d890e0f5421e815f1419184e0b2824b006a0f5429680eb0cea19cc34286bb0e02170c19b8613099d261e20f898701c9285e1f585dc942b06342f681eb03de115403a8046942705740724a1192ce1d124f4c37713d1283e36a87128d27077c34980e8941b13444c185c491d3110c4744a0b8cbe1c0a504c29b0496256a503c2930bd928160d381af00111a9e1bb86a68feb1fd40ee4a0389b2144a478c8f1067128060ab833293ff0b343bf49fd848e15dc19a85c513f71a1435e47a793961e9a4fcc449101509961178264927709c449d49f784e6040415f42658312081212dc26504b521ee135887a826f045408b8137009e195432c48d7836a235a4f9c50109fe06ec4f949f58cee1c140728921099527ce330837893e3008c1b749ef8056026c07549ed84da27ae1378008817702fc05d87f293d314940de82950e2b140c38a882f117d279e1af84f713cb175c20949e38ce61c024f0c4a90c2926663768827083a266430a42378a26143c11b81d08d4f1a9c13e49df9062170a427c84f0991206e125881a909317142df83db07a621224eec37f0a1e144c4c28237076216ba4edc30313b3221440b88fe93af1e0c4eac53d0f19274e18189d1917e273e40b86c8860302f4180427784ee077211ec23d05f60cc229cc539139b13840e6851093970b343c045a38b46185a0b0c24902c20ce200ac01506ad27261f885dc938f00c407549c58dda1082467c9c50c8a00ac46749c5832a06dc0ed490384f2240c13d49c382c2191a47ac8f501d1270626e8008833f00ac0cf81de9337014c013417d83be05f40ee41c18382077247ac99b03b90c06180827a87bb23d41ee49bf82ca0cca0acc02f02b203aa4dec1b50a0117c62f785f1076526ee2c88581076526e60da819303b519fe2e2867f07b619624dbc2cb02be0cca4dac2f3119926ce23e84ca876f0ee41db83fe802b00ac00a81de92ef14cc4bb49a5847a0bbc198406d82c601b2233c47d094e119a4b4c4a90f0d01b6017824d07b601b2345c4ad134919fe2e285bf07a625a2232c3050b3e185a114c5950a2106fe17683330d6e1a843558827113209e415782b11362186430b80b9017a08a40c0846501f606fc345867e93630bcc36443fb84960a6c0b283fb067126be22d8962935b151c22685ec9357166c30a49a9899e16dc30d49a78b3215a42df49a5860e1862492c35b1249268e38286949067148c2cd8832934320c42df499f805203aa4cec5ef0afa183a31fc2f311bd0d5631f8354933706d405a8290930b2614216499986ea165428749978d6e209c30d499585f60bf432349938a8621da4c8c54710ed263e2c5857d0765263617988849317021c06b475b82ca056c3ad49898536092c0b283fb066d261e376866e930b034c25d842893071c143934981846a074a4bfc4d90a6213d21fdc6bf0e0a1aec368867305360fea460c53109b22594226837f1182143c14281cf039a219c2d783f30012156c4bec36309e525ee442879a92f3143c28982370b5d25de1bf84d91182143c11b85af03a2156c0c184f492eb1854409841c92e711f424183aa92e3159c2ca85be92df0bcc4b6c3310e7a1b224b5c3d707a2257a4b4c5990d85259e26c865f0d0a17142e185670b2a13cc287834906ea0e2a4b2c44d12c714f42f646c98b36185a1bdc6470d920dea00fc01f025d258629e851092bf129c256884692bb00bc0b180ea92b700d429681de91d300d4125852d11d10d4632f8674805b14b41ea802d06a20e4a4acc3d3108d255e47f878687f705941fd49558fce1e0a46ac5d708510fee21f80350a5a0f5446a839307f613424a9c6a1117d233612188cc92a300d422188c4920706e448146e78dce1bf44a7c3ff09a20d241e783a6920706dc48146a78d4e1b54210494d848a17124a5c6910e410df6330837c9293091c2e249478a62237626c84f709ea0f141b648978b52143a06dc145011a036a435c2dd00a2086a434c5d308212176120856b108d1b2e16e86ca8e7f07f433e83b28e6f17f423c473189b61772397c26b062e21a2383c2730e0d0f2e39783cb04420f1c20a472f87920f1420a472d8bfa1c4415f472b81fe0c5415d42d984d60c5c2fc82bc84bf00e403f425585b2095412f87228e4b09cc42a4723861e018407f82ba8e3309c416147178ba6104a388c10900111c1e13880088df708842bd83b28df321ac42e46f58886237236dc2dd112d1ad611c894680031ad400046538d6a194a02cc6fb00b11a2639586888d0f1cac343466b8e5619aa333c72b0ccd1b2639586c88d871cc436d46418e621902359c7310d65199639886648cab)) (q (ReplayFast.packedGroup 6 0xc84145435b84da234a197c8b1015e175c20a432187de021c20a422986ee0d241b5838b13da1b3414586ed016a10820f1c3d509a21bfc38087fb0da2180c2b385770ade1dc43c581ab12fe13ec3c683490a420ddc1c5403d807a078c0f3c6290f25078e1498a6110d900f63f182930e261d3419088510f020594197829314c21e141cc843f0aa2106425485e10f2217b4318878f154e1e2c114878d070a166c4f087490e8e1fc436a8705083e132c26780b508f60f3c01e81e303ce0e6c4258814807b00f43c083a113da0d6c146828b0be207240e281e105d6002419a82c7133a29141d98abb0ff100f601e836307412a9e1498a6111c7178c3c242298396136411488e287332a9c3bf85e107311c4e52c878687330a4c52c8787095209ac21f85510f021e440b286310be60e643c7878d0b361c4c4f088150f161d1c0e481c5156a1c1400484cb08f6121c55c8756954f10fc2a882930bc229642f687870f021e444c686310e921d143f883990f1e198c4ba878d0592166c3b88aa7035606a40d1878b001209bc3894aa783d607cc0da839b15522a9c3c5497585e6059419a4937811a035a190c2930aa22ac43c4414b83961444144828d02960c82471c81512ea1764471487980c6059c19a82eb051224dc43c45a585f6169430b4abb8b1a13b4133807d07412ae617081010c1e26741618ab78b1a081255ac03d035a07ca556c3c107d12a1e2b78a868f5b18c43e0471389521c4c2cd81b5102914063d682470eed0cbe3f1832f0a011c4e2cd8aa90e261c3c05a874305160bac45143998aa217b40e581f1073214540478a9c865f0a4c5308785065e1e3c51ec631104717843c8432f85261544556879110a618a4319832d065e091c2f68a590f261e243b884330f0e06ac0d481a309521e2c0048a3d083e09bc05a828d036a072c411878c956728ec42947e38fc62ab44294a3b8bbe1e2a06fc4a90872221453d874701be28ea118c2310409208e2cd88231145075643f81d4954f163427d4501852614045308aa58b7621b655587908b7718c43c745018aa20a4c428823b154a07ac0f9886d0bda116c553803d036a27ac0e281c90396018400480cf04de0a2c1758a590f0e1e243c0878d09522214197859b0e8e1d143828663099e16ec2804ab188b617b2428caad10a12abe060830304fe205c4424aad85262984555c5e10f0921b63c9855104760a4c0f9803d03d62a9431789eb039221b403049eb8fc61e02436c1c513d60714149886d019e0022389c4a90b362aa451d871284ff0c0c13f482390462aa628d85008fc71f8c3be4aa7886615445034aa58aa201040f94a9f82ca0a6c54c40d7828a035a52dc0ab08ae105a07ac04901e922e6078801701e914ee2848382884f016c02e85130a2a2a9431c8320867f07ac03a81ee8367072c29f85ed084e06cc12d82890bb209b4289800907022a6c53088b910ed096e29f85ed04b6072c11c853b0a260e0454d845f03de07c442185c9067d14ee0e5853f0a162a9454e85c903e1096e0e5853f14b614441c085d908be210a0d9c4270a7e17b40e58003000e09bc14682890296096c52d8511153613640f781f1036608ac4a0425b839609bc144828d0296109c29f85ed011e18c412d853b1536144c26c88e18f1622a62ef8790811f09bc14482390c460a340478aa5115216ba213c1cb084e09bc47044278a7e17b455181cb153e07bc0f8889b0b92072c5528513084e0a34147833f84da09ac19f8009064206a402d8266954b176426f82890c4616ba551c1cb0a7e296c28884270bb20a32550c1ad034a002254fc9650a7e17b422481cb153a109c14685d904da00244638876953b072c29f8a5b0a261764270828d051200240a582390072018254dc3990701024613584d90a62144c4bc850f039a17ec2ad85610bba25fc27982c5012200960128008943b14fc2f648b586ee10dc2548a1c827b04f445a4a99806a110c0754a97846208d40c849c98bee2722353c1bd0d4d2a561ea84c8952703342258834821f043c08884d082d305cc0b4806080cf01a403384ce95231adc4df4a8f889217b2546c3eb08921042545c16506712a260f881eb003229640234a878a3629d2542c5a1108d2a0e32680e89503112453085ed0c5e14fc53fc38314f129f639e89be90bb093c2ba885c8fe7058c12680e90b8a1a1433a41b9837206dc3f949e393c603a2353c0c108761a9a53dc619109a132a53cc3eb089227e441a8a41029a104453bc469097526864d086168c83026404f864084ef0a64326869704ee03a253ac6c90b362682539c0ab082d29c62a485ec94df14c42f64a5394a61322536c4ab094a211a535c65f14a929a6141842a914b13644524a6785f60bf44234a658dda1072531c5230b3a170a530c55110c5167e2cf8599108d297e413861894bb0ccc46480e88037006c01281ee900705744014a5b8a7e1452190c62304720c8252cc44d0aa217b252bc59b05f606ec36488230a09266626c899894ab14841bb839091b7033446d842f0bb618941454a538c961072528c42b051a08d40a783208a6f14dc2f64a4f8a36166c27f49458a362512526c28d046a0c82525c6191026108a524c2d10661291e13681cd0521283e507842286db0db42c583c3148b183c2e884f494870f542674a41885a10a40a6808701a9) (ReplayFast.packedGroup 6 0x29c42a48326860f0784070875f05261524538838d070e16cc2b383070f1a0c9e0e58aa309b222ac463808f00110c1e2b381e101c21d7c1498549151e1e142f0885302ca1e441c683d50886166c07184cf09a211ec24384830eae0c1c3b882470ada170c38e8729104e1fc436489b10b4a0c9c3bf895f04d621e2183c1ab05c62912071c59b0dfa1c0c41386850d920cb42e140e1871a110c1498035053614b43c084290c6a1e4423b80e1048a1dc418383d5070e16cc308841902ba0e043c684bd09b21d1c4bc86d30afe28cc1c940e188ee10a41c6852d07aa110c1c384ed01c21e1c1c0815d097a28443c640e18526078414d8781085218d43c885770ee2159c23b85ed071a14b401a83d508862a3c3c2848501c20d2427980e309b228da070c48507aa110c1c986cf0da21fb438080e081c713ec2798187035e1364004878d01c610c2276c47705260a6c3c084290c6a1e441c6852d006a0f5422185c50e3a1c8441386d1118a0dd418384bd82ba27843c68595124d11de14d8ab288c702bc0044429897a118c1c6844303c20a4c2f28477085113ae20784110046021c004442983ae0f541c384c10b6618442a9878d0706166c0ae87871222034427685d709d610a44c284a308d2213c20784850f0913b61ea84ed07d62aaa276c4c10c221774214898504da128c2348009109e12143c2836b081d12f6231838d070e078426086110ba6179425e878d070605743c3842908e6261225ec29308ef29bc51d44638536214a206c8850f0d0e6e38689bd05110e361c687830ebe0a6c1cd84550f0a102e2f0885287370e343c1875f05360a4c1cd878510c6151c559439b8f060fe44c88a06871b037401e8782869f2a3c1f584490a9214fc1c1832193f226141d68469060b2a344f8840e83c303740f0803d0f060e1c0f080dd13d6130414983050c6a1e443be83210bc21e145408787070216cc51d861109b222c428989790a1e06d40e380090abe2abc1f785dd04e61dfa190c0dd052627ac18286350f221e340ae83078f0e2a3c555430583c214fc3c6815d0f0e152406e89eb09820a4c540887683c31df414c875e82bb14842cd88b4824f057424386e9013a0d3a071c59b0946213a06fc4e1038e144200dc63913d61d3431b86310a9e035c01e82930fc61e243c387930f221e0c22185e10f0a17b4083801b081a037c0048021002e20540f940df8bc21e14254829304de029c043828b05d622143a3870510061d5a00dc2930fc618e4083874d01ae1e4c3188791007a1e0c31b878908861e1c2f087850952153c00d81b30f1a0ddc06f81b503c2049c00483ef083a0ddc22185e10f0a12a437986ed1022197c33186fd0e8627842ca83050f16038c20a847b099605943c040e388860d2427885cf079e133c071838c860b147428141278c621e44093801a81bf00f43a687830fc61e1c14980d70f2618c43c886370f12110c083801b03661e341bb80df04de0024093c1ad1475037e254828d051202d417584231026221200dc2930fc6041c01e83810a9e037c00d878c820f001c19040df839614542e481ea803718c43c8803d0f061f8c3c3837714761d3431c80d70f2618c43c8803d0f0618dc3c484430fc61e1c2f08785003600241f7826f0a9e0a4c183841506ca041c2ee84f50b9a15e406f81f30766122c023806f00e611dc0938756820f0fbc13785d109b60ecc18288550516041c3888a4c860b24dc06784bd08f1037e2f0878506ca0fbc13784a90526159c2bc84ed01be0ecc2ee82eb0bfa0c14145430784de0a4c2a786310f2218dc3c485e10f0a17b4254847b081613dc27d890d0ba2136c2b385cd0b0a037c0f583b305d60994237828b058a0c1605a877f0846272c37781f78ff6180a00dc74d0c72035c3c986310f2200f43c186370f12110c3f187870bc21e141c0854f0526000c3fc878d0036212c197836b116213ec48682e90ba2175c2ec84db0ace161420a83b304ca0e6c23d846308de0b0c1e883d701be1dfc182830705e6272c3b98603108e1ccc2d081f70ab1212e31888e080370a4c2a786310f22006c0f588158b9a13ec51d47f983962a740f747e38a9e0a4c5478a3d0f0910c61f980d108611cd655185ec8e4b0f5c0b384d08dbb0b74080812c8c97192c2114353869a0d4c36e471386ee030450784fe8be3110c1ea831c84cf122c0af826681af035c3a6446182021c92197c8b106d60cbc26d842789360e8624783b281af18a406b854911c10e6e3c0875705a60c721ccc41308220f0c1b740e190fa03841ff431d82ba122c133c4d10e6a180a12dc1eb067e099a114c1c9063a0a2206bc62f01ae1e020f1c02914a9035e14985ed0c521e4406b84491555035e317862d0f1200f43c1862b0f1e0f54314879102ca0a4c2f6843313d60e043c3846101ae0c5c18f89ff00c6078c23d848b09121d5c11483ef014e10541a4825b0f1a072c213425b87aa14841bb8a310716165c2ce86d114da1c04521422985d6096c3c6852113fa1dc41148009064309b4480422984ba00e40d481f281af18a43c8862f13d60a4c11482c713fe0b4c2fc826b057e1d5c145810101ad08a6149862f13d600f43c186290f2218ac3c7862d0f120f543c385ed08c2059421981e308f6122c3ab8a3b06420dac4f6828903961e34290822886430d6c197800904de))) (q (q (ReplayFast.packedGroup 6 0x11e0fe804704aa1e0416e821903fa01fc11181a70326011c03c812b028e095c115806104ba095411d82eb080a18f418b89eb056e012c3c442b78d761a4451d876f0f761f7c5048752830f1d343c7878312b61d7a03fc047043201e4095814704ae07f412a840505ba01fc16c863c82e71f4c2ef87cc80ff00140f581690ace011c10c80790256051c12b822b00c209740fe825504760bac0e1840500fe02540c381730f11061e3d581870f51070e1f58449100905ce4f5804b0d761af4339868503861e0c1ea81730b89070e3b68751153e1ee20c3c78f13d61e0c21b83d502e6171439487f10c9a0f1c025874f14361e5a025c04b066d05ce2d9881d0a4e1da2095c1fd000a07ac16e812b0e32126c1d941698afe210203fc56703fa011c12a822b00f208ec10c82eb04e200140f582dd025e049423d849b056e051c1d9806104ae138c12e85dd05560fac20085ed0a321e1c3c4878f0f0627ac21b83d50b8a1c7439386a10e0a1344025874f11fe1e5a025c1650e99011e10c82eb080a09c40fe800503d60b7402381c30096088410d858909de064c0c181870aa6145c1d9849b078a0c3c1e0805d00b601fc0b485eb0586046420b81730ebd17ae13885d30bf2201420a8323089217ac4c5828c861f0c3c445833b056e04ac0a081788677177444f833a8a2f17ec2ad85dd0677145c1f58380843307f400281eb05ba09c402a805107660c3c44584e30e3217ec0a386db06462a5c11c82190ac9070e0fe800503d60b7413881a3123621ac02a83b309c61c6454b86fa808f07f400281eb05ba0cec0d1891b10d6015402383b303861c6437dc14700c10cee20281fd000a07ac16e833b05b21cac186831300c201442c4863c82bb0d0451d87d30f761f843ef815d0fb90d063e585df0f890cee002804b080a07f40f582dd06820aac19d830f00a208842c4884500fd101600281eb05ba17cc24e89bb0c1d0d062f6800500960bac13881fd05ba1bec1a0863d0bf2222c4358193034e061c2ee8401080a1d7c028812f02e728ec0b9434185ba0d04187805100fe0884422c3c107c91bee0fe800503d60b7431c862b0b1201541d984e30e3217ec2bd81470aca08e419145898442162437d474b8ece1d8c3b287610ed61d2c25483770182292a420c58f0765201600281eb04e2048440d83b309c617ec2ee451f8f1e1b243c6451b92f61e721e3c7690bbe1dba1ccc399078e1f5429187d6878f147c29487da87331da43b6851b0ed504860fe800503d60b7413888410242069c26e8a9707320d941d9857f0e32088c0a38804873313740d3840f09f2126c2bf83b2824321040fe800503d60b741cc83c7081e126c090871907650f1e0fe82dd04e200141b783c507860f1c47b8221030e01e409582b70bb9210600281eb05ba24ec37c85f30936103c1b288e0903b2074294852d0f6d20763eb852b0f711bd63b787530f761bd43ef481b86b2126c207481586c202bc2094813836200641d347f9889e117c1c047f38f2615863168788806700cc4844541825204b40388056875f0c0c13c4259875e21120f5c2dd020a17f438388888323071c2a0819103d6144412c85610b5d1f8e02982248e3317ec38c47d983f6086a3d7c5fd020a0afa33ec55d0cf91e9e1f9892c8f3f11543f2466d8bbe1e922eac5d50cda031a3b9c7d905f21e7a39fc6c1137d05d6245815f095210dc53d41738fbe05cc48b81750f5e1d4c3e9824b104a1aec22a869114121eea38ac1bd0a3e1c52001c3eb101629040a683990006035239bc1050e6d1cd62eb84f28e5b27942794297805e1cb20dfc297037d13ae00284ea8c27110c3094733853623a2379c53f0de51cb61ed87f285330a6446747238532240a389c4a9103913ae0c38a1486e310ec389436d86da0dc2220c5d709d5049e220812684cf0b4c133471185b61c8a37cc2710e7d0cfe19f88c68de70a8439a423f847e298a0b0c29b02c11a9e14c86a6821317f408446ef854228720d9c2a103651ba606e89ea8d9f1364477465f93fe1e9a302c5851249173e16687908b9b016c43945c989be225a2b6c18903a51566291824b03b50d461a880e88a3b01cc0244503812a2102278c1ff058513b61548551008603dc37c807b074912f606084391425124e1ea8521071511e646480e488ef124c1d941f78aee07da238c78302ba1e1a218c6bb066d10a614d881a8463053c23884ba82130424139800700060ec4396823105850e361bb89c483c3072c0f0434f861a09ac144433f8a9622da196c35f0a96229a183c0af03df029c00441e18a6a280a071c4d90a1e25e41d7855b1449038619f804703dd023e070838d070e07842d980dd05261d7c18380e30a3214842938a8f0f1a1e2c0e584d90e6a231c0478aa111b9038e071829301ba07841c680e10ebe0c1c1c384c10c220d3c43b432784d607241898288860f0e1c2d98787070205743c6853f03961454289808f0bb2210a071c0e10ebe0e341c381e10a92038c3c3838102ba22943c640e3852603843af8549151e1e141c683d508861784429879102ca0c1c07186090c0a263c2c683f10ee2091c50685c50eae1ca439387f10e0a133c2518479020a1dfc164897481c705941c683d508860e1c0f085b305260c9c3c6889101c61c74268882708f6121c4d887570efe17cc170860e864f) (ReplayFast.packedGroup 6 0x1dfc16487708fa7055c26547cd93fe1e42024c05b00911f2e22c87f908be1e142f087c58f22038e31888770a62038a39ec9b70e7a263239bc3ed0e6d073e0e78313052117be2f78a2a81ef138407b47a98f520a6c3b247c18202024a225c0cd089628a4004433f8bb2072c19f89ec8db30dac36c47bb8bee12d431347b98152266a3dbc1ab10dd1eae24783648f2f127453941cd90ae170207bc1cd0a2500fe01f80f68ee700fc03040f782de03da3a9c24b14411d46227837f0fce145428980cb01da137c2708009074a0e8c2d7835d0e9f01741f4433f8a6a0cfa284c53f0aa20e0a0e1c0cd151e0fac5498a290a1227b40e1458987d6162239ac49f07951cae5208412827f04a4096813f00e205e238cc2e1057d1c461f5844710351bee1f985dc888b1114359836586ca0eca37cc4dd0bb9163e1b2858f09f50d9e24d83668deb09ac44146b5810e02c2354c0b501d104e609c80e88cdb13640d584f68cd724dc15f45eb830607422f3c2471515173614085128b7b252c0ee45b182ca28e4199400387d6000c21645ab86be1cd43cf458b83561364400458985c612743078425081e16441b74571892e101e1f584068aa713642c388928a8317e4138891486d3163c1b44367815e0d9c20b4369835e0da427d451788da0eca280c935076513be24e83ab03fe1d52276c4a30c3513ae00b841688d703944908a42884b103c0118410881313644ce897883e301dc03e81f0850b0d1c1bf8284879b0fac22483cc880f111c3f24285906a0a14289440587e21cda200c30715190f9622a835f082d0f361a389dc8773132c1dc84ce879717cc30743c78cd6031a1d5c48d09320eca1cfc26b05190d1e27085d706fe111c433880b130a11a422043418a7e0aa441c430f89521aa216cc2a10bd906460c88336856f0b7c307427d82ce093c19c425b801a201a11cc959099d080e1bb841c8403092c19841e785a610a20f2c1bd128907160c481d0832327ec2e1411d8ae20eaa08dc1b50fe902ce0d487e280df00a4538843301d202d40f2404b817209f2020c791008218d43c040418f2206440f38611064a17cc17082710b660104307849f0402138c101856500960af202bc4dd056d01063198040809708e42d840418b660c9412d82010afa21dc2d9832504b608042be820305c21c6407f82710be60af427185dd076204ac3088005000e12741f5804100ae01bc08d811d00ba0c8c15081c51086116407b404187d60e142b385b301662ab41f2804100f6154422a804b074502ce1f5838502560c942d9800501660dbc204804b080615441d284ed008205e212dc12b05c217cc13883ad093e18cc30785670b160f341e283c10166177443b840f0bd2179422c84ea8167001c059825b14c229641fb425b8c220c9412d83eb11c614043ea87b70a4229d4175835b0ee502ce308832505420aa42f385e901660fac1c2839d04b71e342388788816709c4002800701660fdc097812d0b9a05e444e881f00e610bc1d38382840304ac17085f304e2001400383b3020a1244161860f0a820624100818f0b26096c40782a90165079e0f3879084b706942a4825a856f069441641918b6613840e3853f0a22064415b82a10f22095e27082710be6177431482e10be609c412b42b78b66064427081c70a7e144c2888271000e1e442f982e10bda17743fc84250c52210c12bc89f04ad098e5478863070108b61ea85bc83230a9427081c70a7e144c28882710c5e17b43fc8191084a17742fd822d04320174544419189c2071c289851104e20e0454d819110fe226c0c282630e21095e27082710ba6183c235849f0766080c38c85650b560af407f832284ab05743af41fd88b614f41d341eb8fae178c3e0415d8f020a543be412b808e0b7400281eb03fa05740958876845b17ec2fc85ae8457248430c4219845a16ba0e1c2a31185057600281eb05ba015410c86f8824314f435a851081b7125c26b404785ba011c22a880504e207f42e982bd043200140f5812b080a238203ac3a7073e14f41c2404b8812101c097404783fa0b74138804708a604842eb85d3057a0b0c10c81470096068c48d825d152e0182025c2dd000a07ac0fe8271008e114c09085d3057a0864095804b0bae125c0e184050c5a036c03a412b834e05a411140db84e207f415e82c3028e12fc06d80790456135c03e806081b707f413882210436060c19d40758c5a18ec3c0875f05d61e3c03a87dd0bbe1f5203ac24b0f261e2c5438790808f070c202827103fa00140f582dd008e02ac22c81210ba60af4161821900ea08840b488e080ff1e3c125875e80eb051c03c822b00c201d407780f70506036a025c27103fa0b7415e82c3028e086400281eb00fd011e0fe800503d60b7402386f90576015407f804b00ff095c2c4404b85ba00140f580470df224ec2e882b704e2070c0fe82bb126e174c07f880500fe095402a85f9080a1e04095815d00950ade0d3858f11a1012e0b9804b14761f82025c04b0ee60be4336404b80961adc41388850681057652382910306088c0b4815c84ab0a4c14589ea8257101402382dd127607f415d85d3100a00140f586f901fe01fc3c0805504760f2c48d8221043602540b4819304aa04ac37a42558ece092c3e8412b8256092c2ef87d68257177c3b4407f91fa0f2c08c85e9068d)) (q (ReplayFast.packedGroup 6 0x143c041b184f206260da892b0a21055e187827a80d7167c30b401f8e861b22002c75f0a320014035886d0f0a007c25484a3052a057c243863102ae0be43c687870b7601fc19b86b70d7e1974382878302cf10f44724157852a0be44e8878e803f0a5417c801f0d82171200fc63102ae1e3c14a82f902be092c19b86b70d7e1a84382807304f609e405a81b5003e1e1a0abc3f70f1d04960a3810a8213092c21e8a2113062392076c59b049612a4256833703221adc1ea83db0e1a27ca054c24b0b36265c19b40058eae1e14002882280f70ebc40b861880eb15bc3c540058f0a01ac28c803f000a01ec2dd84a90f0e21dc3bf829513a6092c2d984a305f203b403a86a50d421adc19b84c5098e00b63c687830a6200b203ac77f052a0be403a80a90b2a203446640ed8b061e32054c03b0efe226405a842b07e210bc03a83830a0e28d41d982190b5e263c3b880550466088203dc00500d6146401f887709521e1c318807f0f1e128c14a82f900f61a9435086b7066e131426389cf0f1a14c42c1802d0f0501ee17085f3052a0be43ca807b0f1a136429885830bba28d41f883b3131e1cd203dc29505f222fa03ac899075e02d40da842f08560e0c2eb88bc805b14b44b3400580d600143bf802d0b7500ee1718770805b0a5417c86190e9220bc1d781b5113202d445f82ff0e8e1b5436987f104960cdc0ab8167003e1e1c21a841d037200b41bd401f8f1a007c3f3843d0f05007e125878d079e2552002c06b0a3200fc17086310f1e0fdc3c6800510ee0b8431884d901da007c01d8125000e04240d8898f12fd00ee17085f30c620624004401f8a6213640548363007621c403a84f70c122ab403d801e81db0e0419a40058be616dc2d9824b07ee13c43c6878313ae0dfc118869f12ca03b41b983a5074600141ae874f03a116de318878f00fe0fdc3c685830f0613c621e83ce87ef0be42cd861b0e8a198c0bd43cf852a0be429686ef07aa20c40ab816713be166432489730b6e2a52092c5f305c2028c139810113ee0b0c0ff81fb079e0494094805509220eca12bc273020213c41d9418984e2095c2ee896107ee06243f5469f92ca14f43a845b794be1bf2035c03f0ef9016603580590b6e1a7c1284073895201ca32ec6a10cb91e562ed892304f519763f7865c84631974433889d0bb608c2066c03b01991dce03484d08b070dfc29984d912ee289c2c141af814606ba377c24b1446290a2e2c15f066e092c3d6454b8c6201fa28cc4590ebe00fc3c0851910d90cd629883348a331df43fc845f089e17fc17c87870f0627a43e2878c835f09cc06581ae889709cc0d743cf82820c8a1cfc24314910e5e08287f4866b136411b8513000a060c4a341b984f209ec06181b8853f0be41798794835f0fcc3e0403f807e1e4a066c363035e1ee201fc7cb007e1bbc3c4803f0f960cd414f883914c203342a780c8866b00fc3e58785053e29c443a428f8a1217b2143ca7110ed033614f80cd051e0fac42f80a50895070e1af854b0745050e055890a8193210c3c6403f807e1e22039c435105500fe3c082a310a220e401f863d0a86238201fc75f0f9621440a18631054620e428c803f09fa29bc3c389d700fe1e3c3c584a9086e0f54039870b0e8e1d143828685148617140af85670ae61d5c0c6877080e718c43c784fd054620e44eb83d502861e1c21b8a6f0f1614642f980730eae057c52187030d0a1d4c2e285950ace15cc3b882df0796123424c83b309be2002039c2e1054609ac2f988390a7a18c4055849d0f2e22542088881079601cc1f683c506760a1c33e83b2807f18c415188390f1a1e1c03f878f108612a42a3878b007e1dfc38582f30e9220cc3f885670ae61dc40c68757108220a201fc2a3107218c43c688430a8e1e2c3c7859b00fe1e1c28c826b0be600fc3ab815f0192070c35b871d066a16fc175857310360a3616f87708387166c38688271552235c45140c9854618c43c68843007e1d5c2f9826b1072151c3c5878f0b3601fc3c38519058e0b3c40d877105d60c4c18a88a30ee61d143318685155216fc2e181b50ace0f3c146860f00ea032445d83611112002201fc26b0be602ac1708895007e206c1898060831b02ac1cb4143854603341f581c3028628a4052818d073d14de29b863c90a31f2c15185ed10a2264c31e48518f960a8c4288a6f10ed2146428878d054618c42f688770a8e210a42ac24b12dd214615185ed10a226441c1485185460334488470b8efe26343c341a7834e00221d5c3f90bde0eac208423184620afa147c0cd12221c2c079828f07050e7e06683eb13da2944145418d84d603341f5839f001206343ac454586be15141ce428f807627b2039c26b01e603c4147807300c11c2e06680f301e201cc3854397893a0b8c434860e8287033441a83eb070610ac208841308d20e5c25d814301dd1d662f985dc87570eac3ac414f829e29da0e9c26b03a5212e25389b2908b0d24249484388e21e3a420c2cb0ead1f2e3c487cb0f261e34227845f08b211c4552481f84d60e7c4c0828a903709ac15e82890adb08bc2b6480183fe15920e9c80103a50a3e189828f045e0af2402c101126201822c1c5830a8a13d2400c29103120af23fac4910251074e14882bd045e074a3f2c2fd14011076254841c8fc31e4416887708593) (q (ReplayFast.packedGroup 6 0x186c2cd878d06ce1022147c789067e05643af863100ba11ec3c78165087e290c43b81b98f1212a43c384a3021a1e3c047875f02ca152401f877f00821dc41648247037e25bc3be878d0542052a020c1ab051d00fe2a485ff008206e401f405d821a1e3c0478165087e17fc14b86fd0e12209c3f883370476091c127877100ba0e1c0b082ad00d20b0e2568a7a80bb21dc02e858d03561f8a14bc08f02ca10fc42581f90996134418288e5094612a41ed878304321e1c2a8844d05421df411e86b7066e085412387490ee2178c417827b0f1602d41ae423d904e01aa034c165137e0cdc516824705ad00fe2f9898f0c1e127c1d984db007e002413986fa802300440344215866e093c16141b9892210120acc33f0f12059421f81d7053606e4163863100fe1e3c19c83fb0d6e1ae435d86bf0f06209c34086730e0a05841708757013a121c0ac807311b203b408a81f905f2265404283c682c31e0c3c7877f0e160bcc364844d0c2e147c30c89d70b2a0dfc4a184a311a904de04e829b0ce219cc34087ed0d76045c1ff8339066608f40b080110776090c09b41b9867e0a6c0eb878902ca00140dc8757090e18c41b180ed05d60be4179877d0efe17cc43b826b057e1e240b281d70536121c1b1807f013a10fc2a382150f0e24dc254807303a6266437e42158a8e1e3c0eb8789087e1134460878d03a6148c05a869301ca00a433886730fda1c044a740ed85361e240b2843f01da21da0dcc33f0536075c3c4843f0c6201fc3c781b908f6120c23e836d05d60be417982fd05f61df43bf85f306460f2c13585670cfa1c6415e810503ea09944c782910f1602d429482970cfe085438f436d88f61e3c0eb807f0536059421f882513121adc35d87830dda209c34880a90f1a275c1b384090f1614a40ed81b50a2a16540c884c30c350d9e1ba837f083a1e1a0dcc631067e0a6c0eb878902ca10fc002836310ee03b417582f905e61df43bf826b0be627dc38c82bd020a07b2076c3870f1e075c3c48a7b095203b43c3878d118206e20f6c547131e183c0f6849f030a0ecc004856312f90d8e3c7807f0f06061c4d18166867f00143a6414b89b20cfc0a54069887e0ffc26880eb00d20edc1c483df006e194c372428f8a92163452242618c2e0a3c30c41d18a86161c27a85d10db60984365402b805603aa054c0ed0151055e060815682f304140e8812d00a205e21aec42b0bae1eda076c52301d908762c081ff04390d662a882d8823b192419d867f134e047219dc5270a52201a191c5f3040609ac38c81050a01094634e8250860b120c1e984d085870cdc03584ad13510a3e256859e850f16543794215908e167c32d4203893e16443074141820a07440968051042a05e40a082ba80b3016430b4005800a1e4a0f6c54709f613d41b189c0838f02b441b40e3837a1562002c0050f1101f60d181c703d901762a4858d0356080a01fc4db0afa2472002c07d000a00fc154863d0a9e20e2021c0e3151d00fe03e8005007e116415483410c620a3c0f880c9055211640218551120e0e941ac805c83e30a3c1f58a5913f220d4538814d09760eb4246830483ab1374430407d80fa1e12071c54f0c7901f6071882280bb0fa402e807d03aa07c2113c5270ae60f544a442198f0e29643c140e3800a038c154828681c7113c22f87f90c62038c064420386da13ea0fcc4ad0fa5016619b84d1044e01620c6c771031a1d5a0e8c2e1072d06de1548a70835f094c3ec418d82be0b3c1994005800a1e220aec29505f22742077c6a10fdd0016002878080931d1c36a804881872a34209835f070627e4216814d14ed029613985dc809310dc1014047895210dc54a40058ebe00fc0ae80a5000a146401f80470efa0be4061807b05f20122061c03f0efa0be41f5814700931e441108756808f00fc3be82f90092011c03dc6b7104e1032023c0a5007e00143be82f900921e44086839f008e1dfc16689a506621f9412482f90f0e1c2c25486590e9201ec33d8699105e1ac40db8899055e0ac406180ee808f1e1c3b88885008e1d244178a3b117e1e3429884d9046e18f42a98380809300fc28c8005014a1df417c83eb0f2201240a3c2190d6d01260558a8d091e126c1d983eb08260be41cf8771028e0cc4199807f02a215ec51d86d90a860d7c024414787d627fc0d7804700121b6451d4143808e0b742ed85d307da0fbc00482bd06ce07fc1d940ef81f60ea40fc404989b613d450280cb0f4e03bc02484ba814b1d7c01f815d014a001428c803f028e1dfc14f81430f0e1cf43ab41438efe050c1f6870b0e921fc44da8771137606320a3c7870efa12a417c814710320c3a0a3c77d0be6050c3cb849d05c207442eb85db07da18c4307878f131e227c1e283f70b261e3433e855d0586051c191823512c20cea092c2df0be6176c1f683ef024a13bc0ff860f0b220eca092c2bd024a0b0a19ac3c50b2507460a1818d07da26ea052c03f02ba001428c888707d600fc3be875705f2057c18786b70d7e1a8441389530e0a1e342dd81d10f060f5419a8a8d084a029400482ff0efe08ae1158898866b0fac23d848d093213341d984a30f2a17ba187c75702be152c19b42ff89c208ca171c547112508ce13887588443057c169833284331a84413822b04f507463f7886683731e342c18782800b) (ReplayFast.packedGroup 6 0x1e0c254859b0f0e1e340b086110be603ba016c5670ae6183c3c585d1105900061928611000a1d3404f809902ca10fc12485e1007e1e4400a802b002218c43c7800d02121adc35f8705001e11ec35e8685048e00b43ab803707b617042678599037225cc3c58199000100de1928611000a1d340b2843f0492178401f8791002a18c43c7800d02121adc35f8705060a212c4138260801f0c144258037009d00363088325000a17843c8874d00561d7c01f8015002218c43c78249087e05943b8803b00b21dfc007847b08fa120c020878b001a1adc35d88270ce605844e38260801b1d7c0b28337145a093c13087490e8e1d14326882f0e0a1a1407280eb001a01742568301017e290c3be82a104310176423859f100e0cec2b4822c801f10fc0b2800e80b300ec308832507f21dc401f80050e9a09242f08791002a00ac3af80110c621e3c01682ad00b211ec020887680b310fc0b282c302b200dc034403b8c220c943b8803f000a1d3412485e10f22005401586310f1e00b404a803b0efe0ff421f8165006e016435b86bf104e1c1408a4059887e059453d84a7095a00dc04c8a2d0cb219ec32080fb02fe0acc35786ad0e0a1d0402c403b8c220c9401f80050e9a09242f08791002a00ac00886310f1e00b43ab85f3040600ec23d83cb0b0205041d9403b8bc218441928791007e00143a68249002a00ac00886310f1e00b43ab85f3040610fc0b28193006e00ec35b86bf0e0a212c182804f83f208f201dc2ad0eae09243a681650f220c9419b8069047604c410e83b3092205e2016c43f02ca0274243800f8586003a015c3250c22001401f85e10f220054124874d087e05940168757005600ec16382e103360654084877f0d6e1aec35f86ab104e19cc382868b1096013c54c863102c1013e04c8643056100ae308832507f217843c880050e9a092401f801503ae10fc0b286310f1e01fc4c480a9104a1e0c3c689d70d6e1aec35e80ed0dda209c339868508f611f4241836702c200ac1e584090ace1e2c0cb8529134e22844b9806b0002026405b81be805b075c21f810d013a121c187818d00b90056124874d05d60bcc17c877f0efa09ac00a875f05420a2c31880b50f1e00b416382e105be1d5c3b8809d0bce232446c402d85f21df43af82a10c621e3c179877f04d60bac14481cb0f1a166c145835b064e17cc17e82fb0e9a059415f82bd028a24dc030841900c608644ca864907aa1484343802d0412091c10285c30aaa1c9c4b9870502cd00b63af82a10c621e3c1ea835b04d60a2c2f982bf011a0024005877103420c8c0938756802b0bcc3bf82fd05f60be421f8165002a0b1c17082df0eae1dc404e8487026e066c12181950216257407280850176175200ac2f90efa0bcc3bf826b0be60bac21f81650c220afc15e80f9113a0054121819d0f1618c43c7804f0eae27dc082898f03da0f2c23d802c809f059404e84870215005617582f30efe17cc17c877d04d60afc07c81d705fa0bec21f81650ee20c8c49d86310eae1e3c03f809d090e184c02786fd0e121bfc38184670c9a1a0c34b87ed0d0a00ac4ae80eb02260ffc4ca81d9023a0eec3638014809f02743098783090e0be43be82fd05f610fc0b2884b00e60c14268878707b6256422689950cb208c436386550012013c00586eb0e520ffc1ab8529134d056621f816502b104260b289bf04160cda007c43f02ca00dc02e8a2d0cae194419b8a7b094e042437e87090dfe209c32687ed0c2e03ac00783fe8213059421f803700ba28b40b38305042a1d24326825b01d500b63c1816707aa0424381859b00590926124874c807f184419283f9007e208a143c44d0a9900ae04f802a8493023c14d878f00361d7a118c3f301a210aa02cc1f900b106fe23c833682b3056402ec6bf0e0a059421f82c300b906360b2895d049219cc21841598d761afc33987050ee603aa01bc24f07b623b419b400f801e092c2cf834b006d045653d84a7060a098202ec43f09a2212c35b86b90d76209c3f68673087e03ac1ff83b700b9042e16783390ffe0452027c64d0d0627bc027811280bb0e2413083df0dc61b8436185a30cad00fe19f80050f1205643af803f058e004417582f905e61df43bf82a104d60b8416f863105161d5c3b8878f016a0274123808f11b223245454011858e1d7c0b2805d0eae00443c7808f046220ec1994011890e02740b2843f0b66006c19986b90d761afc34087ed0ce61c1408b801107fd0176163875f02ca0434170803b0efe18c43c7808f048e179c0df896f0d6e1df43c688270c2e0a1c385403f82b21d7c3c4833f000a18c43c7805d05d60be4179877d0efe0a8413585f3057a0a2c193835b057e0514046889d126e106410c83d5007e1d5c08588bb024e0ec41e58ab70f1500fe01f887480bb1e2419f81590ebe18c43c7808f087e01743ab809d090e08c438486ff0fe21fb40c683ff069221dc2a4858d0e3508c6243809d011e059421f884b00e607e4268830511ca1e1c1ed8783089a154411e866f133e1b9a02ec789067e05643af86310f1e023c0b2805d090611f411886fd0e12209c3f88337049e0982118c789067e05643af863100ba11ec1478783052e21da077ca59089a0a843be80ef04610a5e3af85510f121e3c0478165087e01040dc8771048e0cdc35b86ed104e))))) (q (q (q (ReplayFast.packedGroup 6 0x37c3c384a9110a1e0c024878c81ef04dc21c87b281bf0bec17e878902ca1e1c3c1878d006a0032005c00f026a2384002844900161dfc039c0730ebd01f6413870a80e70a6c16682f30f1225a439f400b88920e0400580730866037404c807d0e9501ce29884d90a1e289c11b84f509ee20fc138807280fb002c04c8449025e01e403e80a5910a1d2441788ff0ef901f6224878680f31ed43e1879d0d4e1f3a039c55b0bba00962fe8364801b12a41bb852502f205c445a83d107ae2a12005c26b08920e0421980dd064a01cc29884d901ee143c2ca800b00f21e240b2875702261e0c3af87870c2e12a43a4873f14f61bbc32682c70fc211ec3c78a9f0b0e0254006802480f3056c1698079101a0cca005c26b089210cc1fc807d0f1205943ab81130f061d7c3c38035095227843a487470c9a1c1454f80e9099e025404180b507ae265433380a10016223c004407d8f121e1c25489e1109a200a039c44900e601f408987890f061d7c3c3878d02ca00d4254873f02ce1f8203ec073089210cc3ad875705a601e419986b70d721afc3fd87050f12209c30b861905a6122c442860309a21f1c3d985570b4a25aa03cc32505361ea43b181750ecd01ce21984490f1205943c1875f0f0e1e3401a852509520ddc45a817902e216841e8819880cf0fac45787310889003e09a845311c20014308832500ce152416c86e900e61dfc4ff829f0efa01e426c86370f1e003c35b88ad0c7e0ccc11d82470eae05443b884970356163c05b897f0afe25e41b2838107da12cc0b084d700fa01dc1f3407988a60e0c03c86a30e8618dc28f4079913223fc05a88350f0d01ce03c82d300e61f8203cc4530a920b643be82f903620c9437481870f1a136431b88b10f1e01e435b88270c2e165406f800907de029203cc2f900f1061e229854905b21df419286e901f2047617c86c90e921fc403cc8ad0666091c0ad877100e71d5c16e807880cf01cc3bf82cd05e6238400280dd0c6e1e0c089875f0f1e01fc01a88550a5a0cc43c686bb0d7a14c426c86910d0a061c0ee8193036a019a039c13508a6238400280dd064a04743af877d055618dc53780730f1d04be19286e8823b04d422988e1023a0b1c16987e103621d5c446849702d604ac183805c823b00142298637022609ac308875f0f1e01fc08e81b1025e14c426c85dd07d60e042e68090825f1e3409782eb007d06c62fd802b8bfa11dc015412f8f0614b401a826b08a60e0c3c6812f0ee206243ab815b08521adc35d88270ce61a444d588f5094610ec0a5c9f90f0d04be2cd852d0aee20cc2df84a30e3a27e438687e90f0d04763c184530c6e1e3c296803504d6037453783830f1a00fc08e82eb02961dc414581b5016a04bc0ee87870d1a10ec1c641a1894627e20acc1590821059e09584a908860ddc2f4816683370d24359419987ae299a0c4c1430311065622180350ce61b4454f8503071d063e41386a10455063612188f0828305940a040798256114c24b816107de050c00480af0352014c02e812d00f224e20c4c12b02c105fe125895111ce20920bec12b080224d42134179923211fc3784171899e282c1c8416789fa299440f866f0d51058624b883d02b310940f741538f0e1df43c482f901821c4a0a2c2ab0a6d050639f892114b9000e2248002827f11241f58320826f110c21d87c2826321840e389e6815b17cc15b404186d602b420b402589b214bc36784f301ee0092002c611064a1d340988141036e050409a80050e9900ae2e985fb0bfa0d942074005864a184400280410f1a00ac31b8293054618cc03f877d0f2204fc09b87e0827f0be426c8531115a1adc3508827036101063088325000a04fc3088325000a1d7c02080f98c6e1e3a020c4fd0c220c94002859b04960574291877d054601041c1878315261e1c1bb80f9028a13fa0a5c2eb05e60a24135877e828b166c386870f0e3a1d0c2df85c3135615ac2ba83d9095d05063a683250c221e2c00285df027f18cc3c8413793fe0b4c3ab81710156125c02e413580021e12098c45d000904be1f5880b115e03442698a8d088a109425880b0824f126c027c48f009d047612185230b3615dc2df89a10e3a0bac1cd41158c661e22089c29b0ebd01ae2b1818f09c901a613a829b11ea01a4344806a82171a8409a827a80ab0a6c02a406f854201ba084c4470509041629a814a80bb0b7402e40fd889207c207dc2dd100903e62918a5681df0b8419140e3852a038a01dc26f0075013e16e804e81db17cc38c40cf8a5e162a05fc5470b5502de29a866c815314bc2a9409f84d6073a04ec22f0389026617c877c81270aa43a6408588b60d62000c8230c660002039c15d0f1901ae0a989c280d305f40e0406792fe25c4288405d825604bc09480530202002202ac523049615640ef81bb00a90166112822303f609a202ac02f006a0f72027c2570bf60eca020c45b10b500fe125896c8077033c07e8092806f09fc3bf402d848e287a015c45d14dd00561ba88ca80230224162400180021e22007c6a1104e06241d7400d820204fc36e809300aa174c1fa825680030c94308800504921d3421f81650bc21e4401f8193002a00ac3af80110c621e3c0068109048e1adc35d86bd0d7e209c33986850e0a212c182800f08f600b400080eb04c20f6c01880670b82) (ReplayFast.packedGroup 6 0x174405880890462053c1624055801604d44708055000a0374192835f08aa151c3c78069070a02a426c887105d218142bc842707660fb43cf406986be15141d183e30b96011450c872c80cf14f408440558c2200fc19285b30c7901263b787dd02ba1e9201fc63301f20b1c09a88e10016001406e83250b6600fc01e80850efa0be4024878d0a3e04743a482e7105e15c44ab404986be116c45980b7035a0694174800907de058201fc00b026a23842a384c1000a0c94089875f0092125c01f879f017e0b942eb821710c101262d9807f0ebe002c1af8791058e0014192875705d210a435b882700aa1e3428f82fd009101561af88b3042e21c2024c6bd0d0a1aec348859b0a4616fc2e185670aea13ec0c98054807f116c0d8835f0a8e0b1c24b84510f3e02fc057811f014e175c2ed800910c206140c182c505d6048401f878c80370bcc033400d84860674475400b8016001406e8611001a006c09a809108920fac31980fd054229e41c1850900d2136451788b100fa1dfc16480b90f121df402489be80fb0bfc0764069800a0374005801b026a024431984490c2203f41508a79070618c41ba800d00d21dfc05c83eb0f161e0c3c780a50f121df429383d5031e01f43668757071612740cd406980d21d6c1f582ff0be602e43c1878f014a1e243be875701a20b3c3b880ad08f61264246860911ca0ecc37e84df03fe15942f786a1104e16542768794815b0fac35980ad084a0f141b740d187aa0fac19985b10d6e1afc25186a10e0a10ac3ca88e50bba11ec22040c987aa16c2048c01b001a002c00280910c6202e406f80c90366034407b87c90fa2055c3d140d181a21e6207bc1b301721e1c3c481650952290c37e88270c9e146a068c0df0f66055c3da40c981921e2205cc0dd04921e2203ec52707aa110c46f82cb0d6e1aec2d886a10d56209c36884a7075e22641578617071602e40c0859906a5006e00d875e8093063c35b401b80fa006c006800b000a03743088325026a112431980d100920dd43c186310f1e05fc3c440d188920aac06840ef94de0e0a03ec75f001618c4002801b001a002c048878f00fa1e0c22480ef06220254309878881df1d6c14d824b066e1afc3828789088605fc5218375034101f640e807d03d600d414d800104961efc3de882502ca110c1ea87330d7a23ac3778191069a139c34284ad094e22842cf407d80021ec200dc00d0016006c002406794fa263200dc6310c66037c3c1878f0ebe044c3c3878909520594377400d8016001406e861105d60bcc17c877f001a01f42a4801b026a18cc1f5806714f20e0c26c82ff116203b63ac80eb84e6002203ec00500160bcc3bf800d01ba1844192807d026a112403382ab0c6603465378a7e80cf0fac22485f304d61d6426c838301ee1254033407d800a002c179877f001a0be4175807c812318cc005407d8efa18cc3c486310702184404880c8801b0be4308800d00fa04d431980fd05421df203ec00d05f20bac00dc77d054209ac31888f301920452006c78300fa006c17d82f905d604d422486330c6201a400683eb089218443be875f0f1202943c78757027e20741ea861306ea043c0ca8700801b04d41f5800c80d30fac2f9849d0b120b840ac860f0d6608cc2718334801b17cc3be875f0f16003413580350a561dc41468759127603bc318893509ca1d5c3c7807f09fa10a435d86730d2201a431980a480fb01f400d82f905d60ca419587830002037416385f30efa1d7c3c587870f0a09ac02180350a5610ec31882bf0eae1e3c49b8291036a077434a86770e0a03ac08888e50229033e167877d0f0a010c3ab407d80360be4175807d019e1e0a021c0ef0085033e2f980dd0efa1d7c3c58771051a09ac01a852b01de18c415f87570f1e01fc49b842902360a4203ec7830036003608a81650ebe1e2c29580350019010e13585f3093a0b84076860f057a24dc33e82650521006e06e82490229003e2fd8730801b06740c6400b8f2223840028325026a003c005800d0efe27fc00d86e9008611241f5814480870c94068401b85e600344ff80dd0c220c94150863d0086006c3c489bf00fa1ada006c0dd0c220c9400686e9026e11241f58a79070618f406787e1028b1e243be814185f2051c4df4137864a0034068c6e901be1e2403cc77d0f0e01ce17c8156801b152406e8611064a0a8416c863d0086098c219801b03c21e2400680dd00361e1c3c184a902ea1cfc3ab87e103560742006c16504d60bac17e82fb051602d43c387830f1a12a41bb817908461bdc37688110c9a1bf43a180e9077227840188a848017003c09a88e1000a002c006877f00e601e4052c78308861e2203cc3eb02260b34179875f0f061e2401a814080930fac41a89f9130a03442348473084a00244f686f8801b037430883250092003453c8145070500360248611064a0e04006853109b2143c513863d0b8e25fa006c0df01ba00343a58079025e02943c3400d81be0be417e82fb0ec21e643cd879d0f4200d40b2800c80931844192826b00920fac07b853109b2177431e85fb0bfa0d944388585076503de1f5826b0706030c41a89f9130a021c23485fd084a27042ee40498c220c941c080f700921d7a07bc26b0a621364287863d0b8e169c43883650bfa203a06fc13701ee1ed2024c78901ee)) (q (ReplayFast.packedGroup 6 0x1e42002c78d06fe1e1a000c00b0002006c09a801f000a101c24c848d0c120cb41d940058016006c00280dd0002113409a83590c22007c3198a7906fe0dd4318878d0f161df43c782f90019007e01586110016000400d844d026a0fac00280dd11c20d7c2a8803d064a007c31e8789028224cc3f0401f8002006c005844d0f2200ac17c813507d60d6400280dd11c20d7c2098a4106fe00f431b85710a3e1d5c3a4815b05a61b7a00dc00b003618cc000800501ba00f401582f9005a1e2200dc001003e002c09a8a610036001406e803d00421e24470835f116606b40d281e9001207f41f784d50f3d007e01582f9003e002c00280dd000200f4016c9d90f0d00ae00d877c803f0454005801b000a0374000803d003e1e24010c787087201e200fc00b026a11541c280010aa223841af81c3073a0d7c22a85510bda13540f488590f3d006e00580850003002c00280dd0c220c9400d8021026a00b4318803f14f20dd41bf80010ec20be400f82ab1359007e3b6876b0ed20036527870f003d0006005802d000a037401081350c2200fc53c837f06ea04bc00d863108aa0004192802b055626b454783950d661274021800d0efe210403440438f460be4021400d82ca026400640438fae1e8c38a87da801b0e64192824b104a1adc35d86bd0d7e1a8451f86910d0a1e843ea819f0e46018c017806d11420034475804d0ace1de40c98058805700ac3e8403f826a00b400580210c22010c01f875e8087019c4b2403f826a00b41f5800b08aa008400d8611007e151c20380c309321234304860714320ecc4f68730807f0014010801b005a18c409a83eb000200fc3c4878f0496209435b88270a3d00fe17582f30efe17cc135875900d60af2016c00b026a115400280dd064a00fc15589630036001401f86310042044c016809900e500fe3af801b0c621e3c01f8043000a092c03d8824808700843c4403f8016015429e81350036000400280dd05d60bcc3bf85f3007e0d7c459804910e100fe002800b004204d400d863100aa037417582f30efe010c3c4826b000217cc15f8937052206d4523875b057a09d408984550f1e1e1c3c5843904960bec17e82eb07f203740228a8b019e00fc3aa84ef024a0eac2128089001100fe29484390952092c17d82fd007e067c0ee81db005e065c4ca80bb0c8a025c4c3403f89521a5434887050e4200fa022c529008a1d5a02ac021003618c400080550ebe01ce3c4878f000a092c41286b7104e221436487c680ab001406e82eb05e61dfc2f9826b057e24dc0e9404589521af435f86850e0a00fe4d38481047100b63b387650ec210e4039401988aa151c00c402b8f9e05743ce40218c66006e3c8800b00361134000800501ba18441928021026a0fac14382ab00ce00ac4ff82d30fc21d5c095881502fa002414180a7089500ae192800b003600843088135005628ec1f5844d102a1c4420380c30c7a123c053800909ba0ecc2bc82e2805728ec00280210eb60c9406e800b003618440898135050e0aac1f5844d0002151c20380c30c7a11ec01583330d721fec30187890ace1cfc50c84a3046202c2015c00b000a037417582f30efe09ac23684a10c0a16142e88a19057e074c04680b08043002c00d800501ba0c9409a8a3b07d611342a389ad06be101c2b882ab0826134c26a8231074e005c058401b8f220c94308800501ba002c00d8135147611542a3835f00320e1413188b310e20aac31e85c70b0e172c29c881280330d7c1d1839d00ee011400c801713cd006e002800b01ba0c9409a863700420aac4d78385003628ec22d802c80431e4409a800b08b6184401089ff05a61f843ab818902560c54189816100c205ac1f683e1097e036a010c00b000a04d431b845b0226000401f853d14760d7c438802b004201fc19840218a7a0d7c438856711661adc35c88270ff6185c301859508f627343cf841707de0084004402b801622cc00280dd05d60bcc3bf826b0cfa00ac024c26b0cfa0afc15e8937030a084c04f8204807f04d4005845b000a03741c28a3b005b151c1af83a3073a01dc02284d509d5006e02487de8003002c00280dd0c220b1c01f8055003611340168551007a0b6400086310f0a29e41bf878900d31df43c6878f05f228fc548402d8016006c2268055007e001406e8611064a00043c28069005a0aac53c8a8f0c1a0e54359402d8016015400d803f00021e14318807d000a02e41638611005a1dfc179878f137e1adc41389b1070e1e344eb83cc805b0fac00280b9001618441358759068e0e64163878b051a1e343c785e713f6166c016401b807e0b1c005800501ba006c01e81530016006c042c35908aa04d200dc055001604d400d80698c16183405f401b801604d403e800502ca01a41fc8055058e0e1c3af87870f16006c21c84a90efe0b841468757033a090c19c86b90d761af435f83bd0ce61a1438289ef09020ee4318878f0a5215cc4d3835509d101f601f878880d3044c00240558f22002c02a8551007e001406e8611064a04d422a82d900d20fac53c863d06fe28ec1af84070186048c49982e880d3002c02a8551026a115416c800501ba00f401f82c702a5015600588e10a8e00fc00280dd0c220c9409a845506be01544d6840707d618f4209812305560b9c174826b0b0e24341718a190422) (ReplayFast.packedGroup 6 0x32c216403b891600ea027c8b901e901362ce81bb0a09011612681dc80870c0c0c740318062058c074403d901e0d92012c5fb004900ee2bb82d50c0500b625484228053165c27f4027823e1cba011c70d02f500762fa8a2a8037189c31684b8802f04cc09c400f8e220fac00783a1080d001e3148006802709ac09582dd0962056424d8516800f001c3af401188261eac2084007807e010c06e8007054218b4530862b0022041c06f80170efe173c3c887870f121e0c3c7816507aa006c00981b30eae1e34245801d0be20ddc47285670ade1c043c586d10356211427d401b85420c94175831f0666097435d86d10bbe1e2c0d58549020a07cc0f1878c80270a84315878f0c5a1e24530878307aa0594192801b0046032425585df0f160414009878d0482167429081908047006c315878f0c5a1e240b282ef05e228ec009c307021a0a84530878300560c9406e81ab0a920414538883f065e1e3400480e10a420ddc040826f007607241458061016a018c12e865903e6199401480a1002600b200dc2a10c561e3c316878914c21e0c1ea8165064a28ec18382a114c21e0c06e81ab0a920414538883f065e1e3400480e104de00ec0e4828b00c202d412e80e503e619d40148a6a802f037c15080dd0bf209ac18b86f500ce1e443c487830f1e24dc3ab875b07aa1cbc15f82d30916099c108820f003a23942b781f30e121e2c326806e80230a842248a7111c1001e01f8043002e0254003877f00221f34013401188920fac546862b082618b423d877d0f221f343c7878905da059419986b90ff6180c2ef85670f1606ac2a4835f09ea015c3c180a50ba20342003c017012a00fc02180dd0f22001c008875701361e1c3be862d0f12006c482822080371e1c02182f5007a11543c18023003500f617b82f508720b4c0ad80c1008618ac3c7801d00461e0c01e856f0f1606ac4f3403d89160c7430183db0e76201c541402385a6122c21c815b0be223942b385750ade15ac384878b0fe206ac4bf833904fa1e342da85b914da0dc200ec5510a920072008c5f902560b74008831b1116036412e80510046086c0d484610011008e16e81ff056a109c01e40078f2203740228006802f00fc0218791002e008c175804301ba1df402287870ac203040b2843901ca193c33740458efa0c6c175844907d618b43128789085602d406a8087151a104c1e1804f0eae1fdc1104017807e010c00b80238efe27fc01180278c5a009a01cc48b11c9009e3be87890f0e0bb402a402393fe18ac31680230eb60c943be878905ce1d5c176848b11be1adc35c8a3b0d561a043fd81ab055e045c30181f5009a24fa011c3eb0892008c546847b0efa1e2421382ed02ca0ccc35c86bf0ff627d42ef8603014a1e2c2b3832c80470fac22480dd015e2904053877d0f1e1e24284800905da05940d183330d761afc33987050bbe01643c581d50f05005e01f8043041217e43be80070f0e00443ab815b05a618b43c48439097a122c33786710ce61bb434087fb0d761c0406281170c06088419c848100ca0bd442e8250802304ac16e89f700d20044013800900ba06a402981af025a0ae409e821a800f17e4192844907d6001c16382d312761d5c0088158800f1124315878f0c5a1e241f585f9000e2a3420983c300221d5c12c84a1096a1eec23789f90a12005c2ec870711620d8400ec78b008a1e0a00bc5dd058a142c0fd85ac802304ac16e89f7084e00240ff81a900a60aec10d81af01fe2502003c4490c561e3c06e862d0f120fac2fc8a410a1201a43ab8177000e02c4212801700460964008805f00b612dc1608627074e16b43c180b700ea17c2008c0b1003a0fac212806b01aa018401c825d04be0efc25040078bf201a43ab83eb0892001c1398087011200442ee8039057e08440ff83b30b1e1e2c272856f0a1a1f9c2f8878280d70fac2fc825303f6004405880d50352109400e803909420f2410f401184e60042034c12b05ba27dc23140678bf209ac18b86f505ba19aa022c56f0be1010e3148043003615843ab80450f210166221846a808b0b4c24580490ee1010e31480670ef60374192802b008a1d7402182a100b21dd2033c75f008a00fc03382a10c56298403487e10f061e3c3c585e713f6089a034c045007e019c316817280cf0a8419280dd00b315241978a8f020e0c1c004806707de09bc01d85f90bee17d41148061040e0ecc24d805880cf0c1c00483ef04de00ec398822900c20814213805987de10541b281030e5e0b9401e40458c52011202ac165121d01163be87710ac21f843c88045007e28ec0b283330d721fec35b86a104f209ec47f875f036a02d43c3844907d618ac216842b0c421e3c41085770706180c23d8406808b00fc51d82ed0efe17e417580450f0e030421c80590c561e3c2f38577048e1adc35e86030dda1a1402a40598e761fc42f3801a80ab107c25184c30399011606e84490c56011423d878f0093179c0fb86b8808b101c1f5841102b229042a083828087177c3bb403f80561e12013c0270ebd00f609680710251009e09589f7057a1ebc15f800903f607fc1d980ff00a6018412e80b307820f1412f8119004d00e61f884b50855009e01c81a9004d00b61a8838e805700043c980218bc2007e3148790803718ac3c7400d81ba035c089400b85a6))) (q (q (ReplayFast.packedGroup 6 0x18c03280670b2a06d42de8752802718ac3c0800700fe1d7c06e878f000a14b400c86290ac21e4422183d5005e020403780770d7a016441287cd05560bac009402f82ca001422180070ebe00d41c3862b00fe00ac3c2800d0f1e0174013878713f220d425180b513c6290a013c16507aa110c01a852d06ee29540b880b10dae1b4425584a50fe21c84424860100b1007e22c8aaa8037112401f40178016003c3c785e10ade149c2ff832502ca02fc003875f00fe005a00cca3b0015005602d816d029a013a007c6390c5602843c0400b8f2218a40508852800b1e0c017878100021e4c025862b0f1e003c05986290fe61e4400282ab0016188c51d82eb0efa1d7c0008793002a011403e82350bd61ae403d80750ff6159c3c284850c05005603c89fe801700bc3c080010f2618a43c88aab005e1e0400087930c521e4451d8783005e1e0400087930096003c0598005055618a43c882930fe618ac03f806b06be159c00a80190eae002c0af87fd0c0500663c1800f000a00bc3c080010f26012c01e807300ea0d7c03180b305561fcc52d80ab084e1c5c20980710bb60114041805f0bd5005623d848b14b61d5a002c02f0f0200043c9800f0c521e443c180b305261fcc025862b00fe0a8c3a6802b0f0a0054470806b0032159c1ba80050872006c32f8a8b0d6e1ae437687fb0842180c05a847b091602141f283070ead006e0078783005e1e0405982a30e9a00ac3c280010f26012c3af862b0f1e01fc31487f305261e4400a88e100ea064c00c807300d6159c031826b0bf2203c00986b90d361fec0b487710fc2012401d820d08f61d5c0fa83e5004e006a009c02b0f0a1e440f380590eae004c3f040158f0200043c986230502177c022878a801f1e0c017878100021e4c025801f00aa1e2c2a385ed054600ac3c2801900c20fac007862514d1003e017878100021e4c2b086290f22007c3c180550f16151c2f682a30e9a0a4c315878f00561e14025801900c2101c23d80490ee20d7c1f580ad0ebe148c03f800f0cbe2a2c35b86b90e1a1fec301856709f6286400a81a6801f00ac3c28061080e11ec1f587910a4609ac2fc800f018e1d5c00581e70d6e1ae438687fb002a180c004856714310156017878100021e4c31488a8803f00bc3c080010f2618ac3c7801f0f0600bc3c080010f26012c2d9807f005e1e043be878300021e4c025875f01961dfc12a85df0f16151c2f687f3055601e404985770ee201a43ab815f06721aec34880e303260154555409380f2148c2f080c90f0a0bdc02a819301c61a3c34887fb0e42180c23f884880f317fc16987e10eae01a6066812b00d20022025c551000e024c2f6402f8c721e3c04c80df0f161e0c2a380db0b360364152875f0a46035c3be81bd054e1d34149832510a6022c1a1833d13a61dfc011868d005e012c35286a30cc61d0c052861513c202441bc84ad06121982025c78f00961dc42cd81bd02f61c3c3a1861513c2128c3c38079125e10aa03cc5db0ba60fc41f982bd127600240ff83690765012e2cd8523037a15dc12280790b7e0c24185871d0e521a8434b804b016d037e19285df10a5026604c80db8c5e1e4a04cc32513ae214c06c82a5054e1d3414980d70efa1e0c30885df0f16018c046808b06ea001425484390182108c37b8811105e1d0c4f08595127a026206cc78301661e3c31787930b360c94429808b01ae1df43c180d90f061e1c4d68a3a81b327843a286630bda15442a3875f03ca1e2a06bc7830c6a1e4406b85471475035e14e85ec81ab03c428e80f2817b055418580bc81a3122c47d40bd817a042c256813a818b052406240c789ba09c42ee40b984da1be200dc5f9057e0af407f8185123e006a052c5230d8902360318065011a02942ad807a802f005c49440a3884a1ad420840a180021e4a041c5dd0c4e0fb405c40698bf20b7405189f711160c6418d816f01f5005e14d8443006a092c1ea85270e521c8439387f10c9a1a5c3688705104a0ce454f80e9033e2544267801704ee043c20d8083018e19a433280a0808b01bc0318068805f00bc02240cf88fe211a065c2cd05da032614a88f90401031623a80ba816727542f6401d87d6007403180b280d701ac0318892815318bc054404985a2012202cc29b00b10136291804c8063110c018400781ba001a061c48f0e6d02fe260863c8177130425d40b9898212e2045c63b0f1102262298788810f0194046855b01110056043808b0522005421640578202015a05bc29903ba00bc32340af8546113c07780ae816727241b2407d852a080203cc5230aee091453a403d80c601bc03280a500f2019c03e861d09ee062c01e400783ae001a009c143002502c633c8a0b12a102be151844f11b502b622a8412815318e42f2808c803b00743c640a7943a1e32052ca270f19027e1a0878c813713f42b6409992c21e3204bc5410f19024627e851e811b25e43c6408990e21e32042ca470f190206537878c80fb08dc3c6407b92fe1e3203cc5c90f1901de4b3878c80eb22cc3c6407386fe1e32038c5a90f1901be298878c80db14fc3c6406b8a661e32034c5110f19019e289878c80cb143c3c6406389b21e32030c4fd0709017627e83828073057c01c405984962a2a02bc127025101561af84570261014e2bb894c800f035c003405187e6) (ReplayFast.packedGroup 5 0x1e1c4ec84a9005a0c2c00686ed1022058c37e8743008e2784244847f0b3d005e2d98005070e001c3c9884300ba124c1a4801a800716cc06e8275000a0e1c003879300021e041ba80170ebe0a940108843089229c40014021800e1e4c0008781054a0dd4053806d003a100c2ef878b00c622c401287070bb900762d980070bbe1e2c0318086802f001c3c9800507aa110c2d980dd04ea0e1c0eb80350a5a0e4c1a4801b08e2005c51d401b88920fac395401780de0232002c783000a1154009c7850023001c3c980010815001e3148561000e1d3400d83870c5e1e04315878f002210cc21e843700321e143c381b7015e0fac3af807f0efa095436c852d0026018c00b877f0f9a0bb403e86bb0d7a1a443428753125216542b38045137201ea00bc3eb0bf2025c0758a168027001c3a680110866006400d83870ac210dc3c380af0efa06dc3af843d0f0a18a43c8862f0f0218ac3c7805d019627e43bf861f002d00463178781000e1d3431580210f0a116400c8011036e00a43c3801300fe0072009c01100521e1c003874d00360ddc010878508b200640db875f0c561e3c290856107aa18a43c883870c5e1e0423d848b00821d5c055841700260d243bf838b01961b343be86ed0546108405a80d4802711ec02088090012122c3ab847f09120ddc29083d5005612ac009812b00a61dc200ec0070e9a006c1bb87850c561e3c290856107aa18a43c8801d0d0a24a42ba802714a500ae1ea847b09161d5c05584170692244a014c0070e9a00843c28459003206dc3af801b070e004402e86290f2218bc3c0862b0f1e2a4c4fc877d0c3e032c00b877e804f001c3a68459003206dc3af801b070e01742b0862f0f0218ac3c784a3004e052a00ec0070e9a116400c81b70ebe006c1c3805d0c561e3c290856107aa18a43c8862f0f021ce43818039099223943ab84a302a227e43c38377004e001c3a680ab003218ac3c7801b0ac20f5431487910c5e1e041da85751252180c39082c70fc21f34368805701860e2c1d981690692136c50284f88023001c3a680210f0a116400c862b0f1e006c2b083d50c521e441c3862f0f0201bc04f80810ebe01fc151852d007a01dc1c0870307d600e436c875701562a34209801108f6007403884c9008a128c0c587a70011009e25284ab06ee14841ea80130ea608fc2cb8a6d0e4a282c01940138a421c74390870d0da200a4009401b8f06117c002401780a20fac36c80c70011004e361804d00661962003c62f000d00363258a42800f1e04003875f00561e1400984550f0600d4315878f0a5a022400d83810f0e01fc00685e50c52005c3c8878b004e)) (q (ReplayFast.packedGroup 4 0xe009800300361df2001c00d0f0e001c3c9808f0182276c001877e8037001c3c9800110a60034002838708e20e043c0829d002e179400e8a3b08061794031836b015201944f6855f0e61005e0408018801b001422180dd000e1e4c1ea838700021e0422483eb002e00343bf801900361df414e808100ba166c4fc88350946053442780bb08f611cc05180b902b1006e00387930832023c2d9800500021e0444c830300861a8c33786cd0e8600c4048868b08ca02041be82a512a21d7a00bc3eb0892001c0028387016a10ac41a84a3018a0dd402e80070f26023c00280010f0200640408343067a0a9414e875f0efa25443668043104e1dfc30a82bb0b2a0274022400d8892001c3c9808f000a0e1c0008781000600643be829d061a21ec1a7826b151e020453880d30a76026c4fc80c510ca02ea001c0070f260014000885300061b3436b86d1104e02f43268701006200343c389d913c2011c18485990912033a006c0050886001c3c9800110a60f5400186d10e0203443ab87210dae19343668449003200340408a7100461d7a006c44900320fac003879300021e0416d8853000a0f542218345054a1d7c01a852d01ce014c04a8771082604ac02b836b0011000e0038793000a110c06e827500021e0400189510ebe0a9400b80a70892) (q (ReplayFast.packedGroup 2 0x1e4c0008781011616cc0028387000e1e4c001874d0016210c2278019036e000c3a680070f2600141c385b30016210c227801900ba01440008781054e1d7c008878513f20fac54988350946005436c877d016a26ac05d8009037a1d24239882f018e00da005c00b000e1e4c000878100061d34153801f002d) (ReplayFast.packedGroup 0 0x2003c3c74001800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1568694 : (runProg 6 (evenMask 217) (s1568694,get4 s1568694 0) p1568694).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h58 h90 h123 h124 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have good : Claims4 f s1568694 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1060,Z2144,Z3178⟩,⟨Z387,Z1372,Z2333,Z3452⟩,⟨Z631,Z1565,(R (R Z2616 u49 49) u59 59),Z3760⟩,⟨(R u1 Z823 1),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2788,(R (R Z4019 u26 26) u90 90)⟩⟩,⟨⟨(R u65 Z69 65),Z1126,(R (R Z2194 u41 41) u59 59),(R u128 Z3245 128)⟩,⟨(R Z465 u26 26),(R u124 Z1429 124),Z2379,Z3572⟩,⟨Z685,Z1603,Z2653,Z3828⟩,⟨(R Z890 u26 26),Z1867,Z2817,Z4045⟩⟩,⟨⟨Z186,Z1191,Z2238,Z3319⟩,⟨Z503,Z1497,Z2435,Z3619⟩,⟨(R u71 Z739 71),(R u128 Z1642 128),Z2683,Z3882⟩,⟨(R Z943 u3 3),(R u101 Z1934 101),(R Z2883 u64 64),Z4136⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1224,Z2271,Z3390⟩,⟨Z558,Z1536,(R u121 Z2529 121),Z3689⟩,⟨Z775,Z1753,(R u101 Z2742 101),Z3982⟩,⟨Z997,Z2055,(R u58 (R u57 Z2952 57) 58),Z4167⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1076,Z2152,(R u128 Z3198 128)⟩,⟨(R u65 Z418 65),(R Z1389 u123 123),Z2343,Z3501⟩,⟨Z644,Z1571,Z2630,Z3764⟩,⟨(R u65 Z849 65),Z1831,Z2795,(R (R Z4027 u26 26) u90 90)⟩⟩,⟨⟨Z141,(R u7 Z1148 7),(R Z2217 u123 123),(R u128 (R u124 Z3291 124) 128)⟩,⟨Z477,(R u124 Z1440 124),Z2388,Z3579⟩,⟨Z701,Z1608,Z2660,Z3832⟩,⟨Z902,(R u37 Z1885 37),Z2843,Z4071⟩⟩,⟨⟨(R Z190 u67 67),Z1199,(R u124 Z2252 124),Z3328⟩,⟨Z522,Z1502,(R Z2456 u64 64),Z3645⟩,⟨(R u71 Z746 71),Z1712,(R u124 Z2688 124),Z3886⟩,⟨Z948,(R u101 Z1939 101),(R u128 Z2894 128),Z4143⟩⟩,⟨⟨(R u7 Z341 7),Z1233,(R u101 Z2304 101),Z3424⟩,⟨Z571,(R Z1552 u90 90),(R Z2564 u49 49),Z3708⟩,⟨Z787,Z1757,Z2754,Z3993⟩,⟨Z1010,(R Z2061 u103 103),(R u128 (R u124 Z3097 124) 128),Z1010⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1107,(R Z2166 u122 122),Z3211⟩,⟨(R u65 Z431 65),(R Z1393 u123 123),Z2365,Z3510⟩,⟨Z671,Z1582,(R Z2642 u123 123),Z3789⟩,⟨Z859,Z1843,Z2799,(R (R Z4032 u26 26) u90 90)⟩⟩,⟨⟨Z159,(R u71 Z1169 71),(R Z2222 u123 123),(R u128 (R u124 Z3301 124) 128)⟩,⟨(R Z487 u90 90),(R (R Z1470 u25 25) u61 61),Z2401,Z3596⟩,⟨Z705,(R Z1628 u64 64),(R u124 Z2675 124),Z3868⟩,⟨(R Z911 u90 90),(R u101 Z1901 101),(R Z2857 u103 103),Z4105⟩⟩,⟨⟨Z287,Z1205,Z2260,Z3351⟩,⟨Z535,Z1515,(R Z2461 u64 64),Z3654⟩,⟨Z758,Z1727,(R u124 Z2693 124),Z3956⟩,⟨(R Z964 u67 67),Z2022,(R u121 Z2939 121),Z4149⟩⟩,⟨⟨(R u71 Z362 71),(R u121 Z1279 121),(R u101 Z2313 101),Z3433⟩,⟨Z595,Z1556,Z2586,Z3719⟩,⟨Z797,(R Z1762 u97 97),Z2765,(R (R Z3999 u26 26) u90 90)⟩,⟨Z1021,(R u121 Z2102 121),(R u121 Z3137 121),Z1021⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1121,Z2170,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z444,Z1402,Z2372,Z3519⟩,⟨Z679,Z1594,Z2647,Z3803⟩,⟨Z871,Z1853,Z2808,Z4038⟩⟩,⟨⟨Z179,(R u71 Z1175 71),Z2230,(R u128 (R u124 Z3308 124) 128)⟩,⟨Z496,Z1490,(R Z2430 u103 103),Z3615⟩,⟨(R u7 Z722 7),(R Z1632 u64 64),Z2679,Z3877⟩,⟨Z922,(R u37 Z1907 37),Z2872,Z4110⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1213,(R u124 Z2265 124),Z3384⟩,⟨(R Z544 u67 67),Z1528,(R u121 Z2516 121),Z3661⟩,⟨Z769,Z1749,(R (R Z2722 u49 49) u61 61),Z3971⟩,⟨Z986,Z2030,(R u121 Z2943 121),Z4157⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1363 u25 25) u59 59),Z2325,Z3439⟩,⟨Z599,Z1560,(R Z2592 u122 122),Z3733⟩,⟨Z809,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2780,Z4012⟩,⟨(R Z1046 u5 5),Z2117,(R u121 Z3144 121),(R Z1046 u5 5)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1067,Z2145,(R (R Z3182 u61 61) u64 64)⟩,⟨(R u1 Z389 1),Z1373,Z2340,Z3458⟩,⟨Z632,Z1566,(R (R Z2618 u49 49) u59 59),Z3761⟩,⟨(R u65 Z840 65),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2790,(R (R Z4022 u26 26) u90 90)⟩⟩,⟨⟨(R u65 Z70 65),Z1127,(R Z2195 u59 59),(R u128 Z3246 128)⟩,⟨Z467,(R u124 Z1430 124),Z2382,Z3575⟩,⟨Z697,Z1604,Z2654,Z3829⟩,⟨Z891,Z1868,Z2821,Z4046⟩⟩,⟨⟨Z187,Z1193,Z2241,Z3321⟩,⟨Z509,Z1498,Z2437,Z3620⟩,⟨(R u71 Z740 71),(R u128 Z1645 128),(R u124 Z2684 124),Z3883⟩,⟨Z944,(R u101 Z1936 101),(R Z2884 u64 64),Z4140⟩⟩,⟨⟨Z334,Z1225,Z2276,Z3397⟩,⟨Z563,Z1546,(R u121 Z2532 121),Z3690⟩,⟨Z776,Z1754,(R u101 Z2745 101),Z3987⟩,⟨Z1002,Z2056,(R u58 (R u57 Z2954 57) 58),Z1002⟩⟩⟩,⟨⟨⟨Z35,Z1087,Z2154,(R u128 Z3199 128)⟩,⟨(R u65 Z421 65),(R Z1390 u123 123),Z2345,Z3503⟩,⟨(R Z647 u69 69),Z1572,Z2632,Z3776⟩,⟨(R u65 Z851 65),Z1839,Z2796,(R (R Z4028 u26 26) u90 90)⟩⟩,⟨⟨Z155,(R u71 Z1163 71),(R Z2219 u123 123),(R u128 (R u124 Z3295 124) 128)⟩,⟨Z479,(R Z1441 u90 90),Z2389,Z3589⟩,⟨Z702,Z1609,Z2663,Z3854⟩,⟨Z903,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2845,Z4072⟩⟩,⟨⟨(R Z191 u67 67),Z1200,Z2253,Z3333⟩,⟨Z523,Z1503,(R Z2458 u64 64),Z3651⟩,⟨(R u71 Z748 71),Z1723,Z2689,Z3940⟩,⟨Z952,(R u101 Z1940 101),(R u128 Z2899 128),Z4145⟩⟩,⟨⟨(R u7 Z344 7),(R u121 Z1274 121),(R u101 Z2307 101),Z3425⟩,⟨Z572,Z1553,Z2570,Z3715⟩,⟨Z788,Z1758,Z2755,Z3994⟩,⟨Z1018,(R u121 Z2093 121),(R u124 Z3098 124),Z1018⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1109,(R Z2167 u122 122),Z3231⟩,⟨Z436,Z1394,Z2366,Z3512⟩,⟨Z674,Z1590,(R Z2644 u123 123),Z3791⟩,⟨Z864,Z1844,Z2802,(R (R Z4033 u26 26) u90 90)⟩⟩,⟨⟨Z160,(R u71 Z1171 71),Z2223,(R u128 (R u124 Z3302 124) 128)⟩,⟨(R Z490 u90 90),(R (R Z1473 u25 25) u61 61),Z2409,Z3599⟩,⟨(R u7 Z713 7),(R Z1629 u64 64),Z2676,Z3873⟩,⟨(R Z915 u90 90),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2859,Z4106⟩⟩,⟨⟨Z290,Z1209,(R u124 Z2261 124),Z3359⟩,⟨Z538,Z1516,(R u128 Z2464 128),Z3656⟩,⟨Z764,Z1728,Z2696,Z3958⟩,⟨(R Z966 u67 67),Z2025,(R u121 Z2940 121),Z4151⟩⟩,⟨⟨(R u71 Z365 71),(R u121 Z1280 121),(R u101 Z2316 101),Z3434⟩,⟨Z596,Z1557,(R Z2588 u122 122),Z3721⟩,⟨Z798,(R Z1763 u97 97),Z2766,Z4002⟩,⟨Z1022,(R u121 Z2106 121),(R u121 Z3138 121),Z1022⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1123,Z2188,(R (R Z3236 u59 59) u64 64)⟩,⟨Z451,Z1411,Z2373,Z3528⟩,⟨Z680,Z1595,Z2648,Z3823⟩,⟨Z876,Z1859,Z2811,Z4042⟩⟩,⟨⟨Z182,Z1182,Z2232,(R u128 (R u124 Z3309 124) 128)⟩,⟨Z497,Z1494,(R Z2432 u103 103),Z3616⟩,⟨Z728,Z1638,Z2680,Z3879⟩,⟨Z924,(R u37 Z1912 37),Z2878,Z4112⟩⟩,⟨⟨(R u71 Z320 71),Z1215,(R u124 Z2266 124),Z3385⟩,⟨(R Z545 u67 67),Z1529,(R u121 Z2519 121),Z3663⟩,⟨Z770,Z1750,(R u101 Z2729 101),Z3973⟩,⟨Z992,Z2031,(R u121 Z2944 121),Z4158⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z1364 u25 25) u59 59),Z2329,Z3443⟩,⟨(R Z621 u5 5),Z1562,(R Z2593 u122 122),Z3756⟩,⟨Z810,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2783,Z4015⟩,⟨Z1051,Z2135,(R u121 Z3149 121),Z1051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1072 u69 69),Z2147,(R u128 Z3186 128)⟩,⟨(R u1 Z398 1),Z1375,Z2341,Z3467⟩,⟨Z635,Z1568,(R Z2619 u59 59),Z3762⟩,⟨(R u65 Z843 65),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2791,(R (R Z4025 u26 26) u90 90)⟩⟩,⟨⟨(R u65 Z71 65),Z1128,Z2198,(R u128 Z3247 128)⟩,⟨Z470,(R u124 Z1438 124),Z2383,Z3577⟩,⟨Z699,Z1606,Z2657,Z3830⟩,⟨Z894,Z1869,Z2824,Z4048⟩⟩,⟨⟨(R Z188 u67 67),Z1195,Z2250,Z3322⟩,⟨Z512,Z1499,Z2442,Z3632⟩,⟨(R u71 Z742 71),(R u128 Z1651 128),Z2685,Z3884⟩,⟨Z945,(R u101 Z1937 101),(R Z2885 u64 64),Z4141⟩⟩,⟨⟨(R u7 Z337 7),Z1227,(R u37 Z2291 37),Z3413⟩,⟨Z569,(R Z1548 u90 90),(R Z2537 u97 97),Z3696⟩,⟨Z777,Z1755,Z2748,Z3991⟩,⟨Z1004,(R Z2058 u103 103),(R u128 (R u124 Z3095 124) 128),Z1004⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1098,Z2158,(R u128 Z3200 128)⟩,⟨(R u65 Z424 65),(R Z1391 u123 123),Z2361,Z3508⟩,⟨Z652,Z1580,Z2636,Z3784⟩,⟨(R u65 Z853 65),Z1840,Z2797,(R (R Z4029 u26 26) u90 90)⟩⟩,⟨⟨Z157,(R u71 Z1165 71),(R Z2220 u123 123),(R u128 (R u124 Z3296 124) 128)⟩,⟨Z481,Z1447,Z2392,Z3591⟩,⟨Z703,Z1611,Z2666,Z3861⟩,⟨Z906,(R u101 Z1891 101),(R Z2855 u103 103),Z4073⟩⟩,⟨⟨Z247,Z1201,(R u124 Z2257 124),Z3339⟩,⟨Z529,Z1504,(R Z2459 u64 64),Z3652⟩,⟨(R u71 Z749 71),Z1724,(R u124 Z2690 124),(R (R Z3942 u26 26) u90 90)⟩,⟨Z958,(R u101 Z1941 101),(R u128 Z2900 128),Z4147⟩⟩,⟨⟨Z360,(R u121 Z1276 121),(R u101 Z2310 101),Z3427⟩,⟨Z580,Z1554,Z2573,Z3716⟩,⟨Z790,(R Z1760 u97 97),Z2757,Z3995⟩,⟨Z1019,(R u121 Z2096 121),(R u124 (R (R Z3102 u122 122) u123 123) 124),Z1019⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1112,(R Z2168 u122 122),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z440,Z1399,Z2367,Z3514⟩,⟨Z675,Z1591,(R Z2645 u123 123),Z3792⟩,⟨Z865,Z1847,Z2806,Z4034⟩⟩,⟨⟨Z161,(R u71 Z1172 71),Z2224,(R u128 (R u124 Z3303 124) 128)⟩,⟨Z493,Z1487,Z2420,Z3613⟩,⟨(R u7 Z716 7),(R Z1630 u64 64),Z2677,Z3874⟩,⟨Z917,Z1905,Z2863,Z4107⟩⟩,⟨⟨Z293,Z1210,(R u124 Z2263 124),Z3373⟩,⟨(R Z540 u67 67),Z1520,(R u128 Z2475 128),Z3658⟩,⟨Z765,(R Z1734 u33 33),Z2700,Z3961⟩,⟨(R Z969 u67 67),Z2028,(R u121 Z2941 121),Z4153⟩⟩,⟨⟨(R u71 Z366 71),Z1341,(R u101 Z2317 101),Z3436⟩,⟨Z597,Z1558,(R Z2589 u122 122),Z3722⟩,⟨Z799,Z1765,Z2767,Z4008⟩,⟨Z1023,(R u121 Z2109 121),(R u121 Z3142 121),Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1124,(R (R Z2191 u41 41) u59 59),(R u128 Z3239 128)⟩,⟨Z453,(R u124 Z1427 124),Z2374,Z3545⟩,⟨Z683,Z1597,Z2650,Z3826⟩,⟨Z877,Z1865,Z2813,Z4043⟩⟩,⟨⟨Z183,Z1187,Z2234,(R u128 Z3314 128)⟩,⟨Z499,Z1495,(R Z2433 u103 103),Z3617⟩,⟨(R u71 Z733 71),(R u128 Z1639 128),(R u124 Z2681 124),Z3880⟩,⟨Z926,(R u101 Z1932 101),(R Z2880 u64 64),Z4133⟩⟩,⟨⟨(R u71 Z321 71),Z1220,(R u124 Z2268 124),Z3386⟩,⟨Z546,Z1534,(R u121 Z2523 121),Z3665⟩,⟨Z771,Z1751,(R u101 Z2736 101),Z3980⟩,⟨Z995,(R Z2033 u39 39),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4160⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z1365 u25 25) u59 59),Z2330,Z3445⟩,⟨Z626,Z1563,Z2594,Z3758⟩,⟨(R u1 Z814 1),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2784,(R (R Z4017 u26 26) u90 90)⟩,⟨Z1054,(R u58 Z2136 58),(R u121 Z3150 121),Z1054⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1073 u69 69),Z2148,(R u128 Z3187 128)⟩,⟨(R u65 Z415 65),Z1384,Z2342,Z3491⟩,⟨Z638,Z1569,Z2626,Z3763⟩,⟨(R u65 Z847 65),Z1818,Z2792,(R (R Z4026 u26 26) u90 90)⟩⟩,⟨⟨Z87,(R u7 Z1139 7),Z2205,(R Z3263 u123 123)⟩,⟨Z473,(R u124 Z1439 124),Z2385,Z3578⟩,⟨Z700,Z1607,Z2659,Z3831⟩,⟨Z897,Z1870,Z2833,Z4050⟩⟩,⟨⟨(R Z189 u67 67),Z1197,Z2251,Z3327⟩,⟨(R Z519 u3 3),Z1500,Z2444,Z3635⟩,⟨(R u71 Z745 71),Z1653,(R u124 Z2687 124),Z3885⟩,⟨Z947,(R u101 Z1938 101),(R u128 Z2887 128),Z4142⟩⟩,⟨⟨(R u7 Z339 7),Z1232,(R (R Z2299 u41 41) u61 61),Z3415⟩,⟨Z570,(R Z1549 u90 90),Z2560,Z3707⟩,⟨Z778,Z1756,Z2753,Z3992⟩,⟨Z1008,(R Z2060 u103 103),(R u128 (R u124 Z3096 124) 128),Z1008⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1104,(R Z2164 u122 122),(R Z3209 u122 122)⟩,⟨(R u65 Z428 65),(R Z1392 u123 123),Z2362,Z3509⟩,⟨Z664,Z1581,(R Z2641 u123 123),Z3787⟩,⟨(R u65 Z856 65),Z1842,Z2798,(R (R Z4030 u26 26) u90 90)⟩⟩,⟨⟨Z158,(R u71 Z1167 71),(R Z2221 u123 123),(R u128 (R u124 Z3297 124) 128)⟩,⟨Z484,(R (R Z1469 u25 25) u61 61),Z2394,Z3595⟩,⟨Z704,Z1623,Z2674,Z3866⟩,⟨Z909,(R u101 Z1892 101),(R Z2856 u103 103),Z4077⟩⟩,⟨⟨(R Z270 u5 5),Z1202,(R u124 Z2259 124),Z3341⟩,⟨Z531,Z1514,(R Z2460 u64 64),Z3653⟩,⟨(R u71 Z751 71),Z1726,(R u124 Z2691 124),Z3945⟩,⟨Z961,Z2011,Z2908,Z4148⟩⟩,⟨⟨(R u71 Z361 71),(R u121 Z1277 121),(R u101 Z2311 101),Z3432⟩,⟨Z594,Z1555,Z2580,Z3718⟩,⟨Z795,(R Z1761 u97 97),Z2764,Z3997⟩,⟨Z1020,(R u121 Z2100 121),(R u121 Z3136 121),Z1020⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1120,(R Z2169 u122 122),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z441,Z1400,Z2368,Z3515⟩,⟨Z678,Z1592,(R Z2646 u123 123),Z3801⟩,⟨Z868,Z1848,Z2807,Z4035⟩⟩,⟨⟨(R Z164 u3 3),(R u71 Z1174 71),Z2228,(R u128 (R u124 Z3307 124) 128)⟩,⟨Z494,Z1489,Z2427,Z3614⟩,⟨(R u7 Z719 7),(R Z1631 u64 64),(R u124 Z2678 124),Z3875⟩,⟨Z919,(R u37 Z1906 37),Z2869,Z4108⟩⟩,⟨⟨(R Z296 u69 69),Z1212,Z2264,Z3382⟩,⟨(R Z541 u67 67),(R Z1525 u26 26),Z2483,Z3660⟩,⟨Z768,(R Z1735 u33 33),(R u37 Z2703 37),(R (R Z3962 u26 26) u90 90)⟩,⟨Z970,Z2029,(R u121 Z2942 121),Z4154⟩⟩,⟨⟨(R u71 Z367 71),Z1358,(R u101 Z2322 101),Z3437⟩,⟨Z598,Z1559,(R Z2591 u122 122),Z3724⟩,⟨Z807,Z1773,Z2768,Z4011⟩,⟨Z1032,(R Z2112 u97 97),(R u121 Z3143 121),Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1125,(R (R Z2193 u41 41) u59 59),(R u128 Z3240 128)⟩,⟨Z455,Z1428,Z2375,Z3550⟩,⟨Z684,Z1598,Z2651,Z3827⟩,⟨Z880,Z1866,Z2815,Z4044⟩⟩,⟨⟨Z185,Z1189,Z2236,Z3318⟩,⟨Z500,Z1496,(R Z2434 u103 103),Z3618⟩,⟨(R u71 Z736 71),(R u128 Z1641 128),(R u124 Z2682 124),Z3881⟩,⟨(R Z940 u3 3),(R u101 Z1933 101),(R Z2881 u64 64),Z4134⟩⟩,⟨⟨(R u71 Z330 71),Z1222,(R u124 Z2269 124),Z3388⟩,⟨Z552,Z1535,(R u121 Z2525 121),Z3670⟩,⟨Z774,Z1752,(R u101 Z2740 101),(R (R Z3981 u26 26) u90 90)⟩,⟨Z996,(R Z2034 u39 39),(R u58 (R u57 Z2951 57) 58),Z4163⟩⟩,⟨⟨Z386,(R (R Z1367 u25 25) u59 59),Z2332,Z3446⟩,⟨Z628,Z1564,(R (R Z2615 u49 49) u59 59),Z3759⟩,⟨(R u1 Z817 1),Z1799,Z2786,(R (R Z4018 u26 26) u90 90)⟩,⟨Z1058,(R Z2139 u41 41),Z3158,Z1058⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1568694 ok1568694)
