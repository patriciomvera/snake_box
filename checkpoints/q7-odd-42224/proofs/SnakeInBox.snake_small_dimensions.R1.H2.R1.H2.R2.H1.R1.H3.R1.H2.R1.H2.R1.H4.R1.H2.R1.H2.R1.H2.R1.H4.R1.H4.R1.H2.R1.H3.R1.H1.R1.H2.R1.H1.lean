import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2262228 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3285391) (lf 286725) (lf 286725)) (lf 774711505958748292) (lf 106115691405487) (lf 7584194667)) (node (lf 1433745) (lf 129204227498147) (lf 1646665) (lf 9445818464107210014928)) (node (lf 2214797333) (lf 62126769446929) (lf 122060220711062) (lf 3424517)) (node (lf 10805829787) (lf 12416639145) (lf 123710025113761) (lf 3473719))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (lf 127005338443943) (lf 9371810785588751483038) (lf 131957302051020)) (node (lf 11879587985) (lf 90673421238059478307651620) (lf 1794253) (lf 13651140118577370775602)) (node (lf 828750302635262088) (lf 132503030800529) (lf 6107586587) (lf 3260687)) (node (lf 35736342732817) (lf 94905178124557991190806554) (lf 7315726405) (lf 3473729))) (node (node (node (lf 84122371432581) (lf 94568469331996) (lf 84122371432581) (lf 84122371432581)) (lf 57727649128487) (lf 106115691421873) (lf 140203907735787)) (node (lf 1677893637) (lf 3288719403) (lf 14832738445) (lf 208915397312572)) (node (lf 120409073868947) (lf 1351829) (lf 761885) (lf 3375389)) (node (lf 106113677893777) (lf 4362575901) (lf 1071984270166769830) (lf 3342673))) (node (node (node (lf 42334217674757) (lf 1409068) (lf 42334217674757) (lf 42334217674757)) (lf 101716168335497) (lf 598085) (lf 13577312605488510992464)) (node (lf 10256777044239291965458) (lf 12819226791) (lf 123709085524113) (lf 140203706269886)) (node (lf 121506840682637) (lf 105015777091751) (lf 12913288357932668993566) (lf 3408169)) (node (lf 11476983971) (lf 69823350956091) (lf 132506789159081) (lf 3391845)))) (node (node (node (node (lf 1335443) (lf 3408241) (lf 1335443) (lf 1335443)) (lf 30239724216359) (lf 106115691372703) (lf 7315742765)) (node (lf 1140957193) (lf 1053937981860438178) (lf 128106595147973) (lf 9445818464106941382832)) (node (lf 88520954929301) (lf 132503030849709) (lf 794711) (lf 3547567)) (node (lf 12819095707) (lf 101717107875993) (lf 141302345474209) (lf 3359035))) (node (node (node (lf 13221601413) (lf 3441021) (lf 13221601413) (lf 13221601413)) (lf 127005875298467) (lf 35738356260921) (lf 69826572574827)) (node (lf 1204243) (lf 103915728511147) (lf 1679437) (lf 7986798679)) (node (lf 50031738724379) (lf 8855301943827497320592) (lf 14967070875) (lf 3391763)) (node (lf 53330676293649) (lf 855787295844155546) (lf 1603338648525766692) (lf 3227975))) (node (node (node (lf 110511187370117) (lf 1277980) (lf 110511187370117) (lf 110511187370117)) (lf 57728185999397) (lf 141300197744817) (lf 140203907735727)) (node (lf 10537312403) (lf 4228243499) (lf 62128917192781) (lf 69826438225983)) (node (lf 18143888236557) (lf 34638441930791) (lf 123160135155916) (lf 3522845)) (node (lf 123705863905425) (lf 106115557187757) (lf 7047274569) (lf 3473749))) (node (node (node (lf 95118293082253) (lf 117660227125306) (lf 95118293082253) (lf 95118293082253)) (lf 8560118005452542083208) (lf 565253) (lf 132507192107241)) (node (lf 100615985504407) (lf 35737416622125) (lf 712787) (lf 141303419248833)) (node (lf 8117414157133615939724) (lf 104465954168998) (lf 123710025162911) (lf 3195179)) (node (lf 3020202019) (lf 69823350956079) (lf 1925227) (lf 3539301)))) (node (node (node (node (lf 2483101701) (lf 3539313) (lf 2483101701) (lf 2483101701)) (lf 56628540203047) (lf 105015911309487) (lf 7584194637)) (node (lf 2214731785) (lf 26941055131685) (lf 1044949476249747652) (lf 974931)) (node (lf 101715631349911) (lf 106114751766697) (lf 794697) (lf 3326217)) (node (lf 14966841503) (lf 106115288604825) (lf 9445746397716005126304) (lf 3522875))) (node (node (node (lf 7231862348606289805445) (lf 3359103) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1035927981531660455) (lf 35738356162593) (lf 69826572574767)) (node (lf 10134659219) (lf 130303739125901) (lf 7315496973) (lf 1007723)) (node (lf 10404368998033204142098) (lf 3691405331) (lf 6510321755) (lf 3326231)) (node (lf 106113677910173) (lf 35738222026797) (lf 108203214782563847118798918) (lf 3244363))) (node (node (node (lf 110512261177481) (lf 126455112319016) (lf 110512261177481) (lf 110512261177481)) (lf 89464347790445215167578120) (lf 7121298999747529801888) (lf 1080995317913796782)) (node (lf 10537312389) (lf 7449600047) (lf 12396644407632368042000) (lf 115457101795695841518534718)) (node (lf 85837127663780156267462668) (lf 30239992635415) (lf 1826911) (lf 3227941)) (node (lf 1335331) (lf 103916399599773) (lf 7584161865) (lf 3359067))) (node (node (node (lf 112711552966797) (lf 1638472) (lf 112711552966797) (lf 112711552966797)) (lf 32438747504683) (lf 1630279) (lf 141303419363537)) (node (lf 118209782145171) (lf 26941055115281) (lf 6241804309) (lf 3187075)) (node (lf 2214846491) (lf 104465886920854) (lf 1008928926708973726) (lf 3391789)) (node (lf 10773096719422698307588) (lf 69823216705591) (lf 7449960547) (lf 3457383)))) (node (node (node (node (lf 4630814725) (lf 3539315) (lf 4630814725) (lf 4630814725)) (lf 96218610196643) (lf 140200551866527) (lf 7315497005)) (node (lf 11879456909) (lf 33538393350181) (lf 1044949476249747592) (lf 1007667)) (node (lf 720660063086346376) (lf 132504104607917) (lf 1794139) (lf 3326221)) (node (lf 35736342749209) (lf 94905178124558541550665770) (lf 876643) (lf 3350935))) (node (node (node (lf 22541666230281) (lf 3473791) (lf 22541666230281) (lf 22541666230281)) (lf 31338833174565) (lf 11806208975238779568160) (lf 13503584177088541573166)) (node (lf 1220629) (lf 8707655931444491223180) (lf 14832738501) (lf 8523833435)) (node (lf 102814874558611) (lf 1515685) (lf 6510321693) (lf 3522841)) (node (lf 123708011454623) (lf 4094124077) (lf 130857454854342) (lf 3490125))) (node (node (node (lf 1155085) (lf 100067101294636) (lf 1155085) (lf 1155085)) (lf 97318121824421) (lf 9445602264933327044768) (lf 62129856946257)) (node (lf 30238650343447) (lf 16040468655) (lf 132506252353741) (lf 140754603065566)) (node (lf 121506840682651) (lf 93696104730989123407855654) (lf 69825498701855) (lf 3260711)) (node (lf 6644097059) (lf 864795044787617948) (lf 13282160193960348811304) (lf 3318163))) (node (node (node (lf 253969) (lf 1884262) (lf 253969) (lf 253969)) (lf 10994736874783114616866) (lf 127008023060679) (lf 132507057856689)) (node (lf 963870386419859607) (lf 62125695672337) (lf 1761367) (lf 3285391)) (node (lf 2080595991) (lf 31339772715033) (lf 6510338081) (lf 3178801)) (node (lf 11611218085) (lf 69823216672799) (lf 15906726059) (lf 3457387))))) (node (node (node (node (node (lf 141839281831940) (lf 3309935) (lf 141839281831940) (lf 141839281831940)) (lf 1368103) (lf 106115691405471) (lf 7584194667)) (node (lf 1433759) (lf 129205167038635) (lf 4899528713) (lf 9445818464107210014896)) (node (lf 2214797321) (lf 91882494582086001678942224) (lf 14899929238) (lf 3482023)) (node (lf 10805829783) (lf 12416639129) (lf 141302345490593) (lf 3522871))) (node (node (node (lf 13221568645) (lf 3375485) (lf 13221568645) (lf 13221568645)) (lf 127005875314855) (lf 9371810785588483047582) (lf 130307833036972)) (node (lf 14027071633) (lf 90673421238059478307651596) (lf 1925325) (lf 8523800679)) (node (lf 1269787) (lf 132504104607889) (lf 104576584825608357357961242) (lf 3293455)) (node (lf 53330676293661) (lf 105015911211163) (lf 7315431461) (lf 3522881))) (node (node (node (lf 92918464454789) (lf 117658213859356) (lf 92918464454789) (lf 92918464454789)) (lf 57728185999399) (lf 106115691389105) (lf 132507192090799)) (node (lf 1946329093) (lf 3288719399) (lf 15906480269) (lf 1711434935858593852)) (node (lf 981871590655615122) (lf 103366442385556) (lf 6241755165) (lf 3391773)) (node (lf 123705863938193) (lf 4094009373) (lf 130857387475110) (lf 3375445))) (node (node (node (lf 9887797112474236461060) (lf 139649520484396) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 97318121808009) (lf 630853) (lf 13577312605488510992432)) (node (lf 87421443301523) (lf 16040452263) (lf 132505178546321) (lf 141304358904033)) (node (lf 121506572181645) (lf 105015777091735) (lf 123710025195735) (lf 3424553)) (node (lf 93469629776035) (lf 35738356211759) (lf 131957033582792) (lf 3424613)))) (node (node (node (node (lf 10872832132) (lf 3441009) (lf 10872832132) (lf 10872832132)) (lf 56628003282983) (lf 140200686117047) (lf 925805)) (node (lf 2214731789) (lf 1053944579064430763) (lf 114912455614601) (lf 9445818463007429755056)) (node (lf 84122774184073) (lf 106114751783081) (lf 712777) (lf 3178761)) (node (lf 14966579355) (lf 12953526441) (lf 1153045214564942032) (lf 3391803))) (node (node (node (lf 11074183301) (lf 3473789) (lf 11074183301) (lf 11074183301)) (lf 127005875364007) (lf 35738356260897) (lf 62129856929839)) (node (lf 1812127763) (lf 97318390292621) (lf 5436448781) (lf 7986798647)) (node (lf 32437673615379) (lf 8855301943827497287824) (lf 122060556427418) (lf 3211543)) (node (lf 87046200935750735069642768) (lf 103366643761306) (lf 1603340847549022244) (lf 3342663))) (node (node (node (lf 110512261111941) (lf 139648446742556) (lf 110512261111941) (lf 110512261111941)) (lf 57728186064937) (lf 141300197744801) (lf 140203773485287)) (node (lf 86321931657349) (lf 7449468971) (lf 62128917192777) (lf 14093884496544902529118)) (node (lf 18143888187405) (lf 34638441930775) (lf 123160135155868) (lf 3178785)) (node (lf 123708011454617) (lf 106115557187741) (lf 7047274537) (lf 3490133))) (node (node (node (lf 112711552868493) (lf 1523770) (lf 112711552868493) (lf 112711552868493)) (lf 8560118009301034123400) (lf 112713432342661) (lf 141303419363565)) (node (lf 118208171548823) (lf 35737416622121) (lf 745555) (lf 141304291786976)) (node (lf 8117414155484147122316) (lf 104465954168982) (lf 140202833862815) (lf 3244331)) (node (lf 3020234789) (lf 69823350956063) (lf 7449976939) (lf 3359079)))) (node (node (node (node (lf 4630585349) (lf 3359091) (lf 4630585349) (lf 4630585349)) (lf 10846928735012546469922) (lf 105015911309471) (lf 7584194605)) (node (lf 3288473609) (lf 26941055131661) (lf 936859236700815496) (lf 974899)) (node (lf 101715094462601) (lf 97318390276241) (lf 794649) (lf 3178765)) (node (lf 1318945) (lf 864792845495894168) (lf 1153045214564843680) (lf 3326269))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (lf 1035927981531652258) (lf 35738222010417) (lf 69826438324327)) (node (lf 10403094675) (lf 130303739076749) (lf 100344827939109294114897932) (lf 1007707)) (node (lf 10404369013426501148690) (lf 3959840803) (lf 761947) (lf 3375385)) (node (lf 123705863954589) (lf 35738222026781) (lf 108203214782563847118798886) (lf 3260747))) (node (node (node (lf 110512261243017) (lf 131952670539816) (lf 110512261243017) (lf 110512261243017)) (lf 89464347826474012186542088) (lf 9445602264933595545776) (lf 1144046262788374702)) (node (lf 702645114753925252) (lf 11879702699) (lf 12396716473473078722576) (lf 141304358887615)) (node (lf 85837127663781805736230924) (lf 34638307581975) (lf 69825498701915) (lf 3309861)) (node (lf 2617548835) (lf 12953559213) (lf 7584161833) (lf 3490139))) (node (node (node (lf 918820095555379332) (lf 1753174) (lf 918820095555379332) (lf 918820095555379332)) (lf 32438613270563) (lf 56630687899719) (lf 141303419363505)) (node (lf 118209782210711) (lf 62125695672361) (lf 761925) (lf 3195139)) (node (lf 2214846487) (lf 1515577) (lf 1144037465621479582) (lf 3440941)) (node (lf 95119098552483) (lf 69823216705583) (lf 7449960491) (lf 3539303)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3252619) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 100616656707747) (lf 140200551833775) (lf 7315497005)) (node (lf 14026940557) (lf 26941055082509) (lf 1044949476249731208) (lf 811091)) (node (lf 828750302635278484) (lf 132503030833297) (lf 6241869907) (lf 3162383)) (node (lf 53330676293663) (lf 94905178124558541550665754) (lf 811043) (lf 3375425))) (node (node (node (lf 40134926082057) (lf 3539327) (lf 40134926082057) (lf 40134926082057)) (lf 57727112241189) (lf 11806208975238779502624) (lf 13503584177088541540398)) (node (lf 1677893651) (lf 8707709976289488486540) (lf 15906480325) (lf 8523833403)) (node (lf 120409073885339) (lf 1515669) (lf 6510321741) (lf 3195163)) (node (lf 88521223381137) (lf 4094124061) (lf 130857454854310) (lf 3178833))) (node (node (node (lf 24740957921293) (lf 117659287601196) (lf 24740957921293) (lf 24740957921293)) (lf 92919941079177) (lf 9445602263833815416992) (lf 62129856913489)) (node (lf 47832447000599) (lf 11745452199) (lf 123709085556881) (lf 140754603065534)) (node (lf 86322065875085) (lf 93696104730989123407855638) (lf 69825364451415) (lf 3309863)) (node (lf 87650737709102135901454371) (lf 1564735) (lf 132506789404873) (lf 3342687))) (node (node (node (lf 385041) (lf 1966192) (lf 385041) (lf 385041)) (lf 10994736881380318601250) (lf 14362935495) (lf 141303419347153)) (node (lf 963870386419851410) (lf 35737416572945) (lf 5839151127) (lf 3293443)) (node (lf 4228112411) (lf 35737953443865) (lf 123710025212113) (lf 3359031)) (node (lf 95119098552453) (lf 96114251527134608588390430) (lf 16040943787) (lf 3162479))))) (node (node (node (node (node (lf 1204357) (lf 3342703) (lf 1204357) (lf 1204357)) (lf 30239321546787) (lf 140200686117051) (lf 893035)) (node (lf 11678236816) (lf 102816082649251) (lf 5436416009) (lf 8892402629997261095088)) (node (lf 3825475609) (lf 97318524526761) (lf 14430027926) (lf 3490053)) (node (lf 12819112095) (lf 106115288719529) (lf 141302345474257) (lf 3277113))) (node (node (node (lf 10000375941) (lf 3391869) (lf 10000375941) (lf 10000375941)) (lf 100617059360931) (lf 9371806279240076607646) (lf 1957999)) (node (lf 14027202705) (lf 90673421238057828838834188) (lf 1925339) (lf 8523800663)) (node (lf 32437673631771) (lf 7084346957107568115856) (lf 14967087323) (lf 3326223)) (node (lf 35736342700049) (lf 104466222637226) (lf 1603340847951921220) (lf 3547567))) (node (node (node (lf 110510650499205) (lf 123155772080156) (lf 110510650499205) (lf 110510650499205)) (lf 31339370061861) (lf 106115691389089) (lf 140203907735783)) (node (lf 86321931657363) (lf 4228259887) (lf 8707854109071898083468) (lf 208914457788476)) (node (lf 981886983952621714) (lf 1499191) (lf 123709890977949) (lf 3440925)) (node (lf 123708011454621) (lf 11658630518499585654812) (lf 1908841) (lf 3391829))) (node (node (node (lf 9887797121270329483268) (lf 102266795671606) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 6789194545579406164104) (lf 5167947781) (lf 13577312605488510795824)) (node (lf 100615582834835) (lf 16040583343) (lf 132506252353681) (lf 141304358904001)) (node (lf 6936696433977169445004) (lf 105015642742935) (lf 140202833862875) (lf 3457321)) (node (lf 1351717) (lf 35738356211743) (lf 131957033582760) (lf 3457381)))) (node (node (node (node (lf 1089541) (lf 3457393) (lf 1089541) (lf 1089541)) (lf 56628540153895) (lf 140200686117039) (lf 7584194637)) (node (lf 3288473613) (lf 1053944579064422562) (lf 128106595147913) (lf 1007735)) (node (lf 101715094462613) (lf 132503030849705) (lf 712729) (lf 3211529)) (node (lf 12819095703) (lf 12953526425) (lf 1013431976714698912) (lf 3440955))) (node (node (node (lf 13221666949) (lf 3506557) (lf 13221666949) (lf 13221666949)) (lf 819750800968704162) (lf 35738356228145) (lf 69826572574823)) (node (lf 5570224147) (lf 95119232770189) (lf 7315497029) (lf 7986667575)) (node (lf 50029859659795) (lf 3959873587) (lf 1810525) (lf 3227927)) (node (lf 87046201075363972919787536) (lf 104466155389082) (lf 1603340847951675428) (lf 3162443))) (node (node (node (lf 92919001391241) (lf 100066832859176) (lf 92919001391241) (lf 92919001391241)) (lf 89462576903014139050622984) (lf 106115557171377) (lf 140203773485231)) (node (lf 10537345173) (lf 4228243495) (lf 62127843385361) (lf 14093884496544902529086)) (node (lf 85837127537679366701088780) (lf 65425170178103) (lf 121510666272924) (lf 3277089)) (node (lf 123708011454609) (lf 12685107373) (lf 62129454243881) (lf 3359063))) (node (node (node (lf 95118293049477) (lf 1572928) (lf 95118293049477) (lf 95118293049477)) (lf 8560118009301034107016) (lf 13691846853) (lf 132507192107217)) (node (lf 118209782161559) (lf 62126769446959) (lf 679955) (lf 141304291786944)) (node (lf 8117414157133615890572) (lf 101167352037526) (lf 140202699612375) (lf 3309867)) (node (lf 2751766533) (lf 34638576148527) (lf 7315742819) (lf 3408231)))) (node (node (node (node (lf 2483134469) (lf 3391859) (lf 2483134469) (lf 2483134469)) (lf 10847144907794660253730) (lf 140200551866551) (lf 893005)) (node (lf 5436088337) (lf 59926672416811) (lf 8560226109437932765320) (lf 1007715)) (node (lf 88520954912905) (lf 132503030833321) (lf 598041) (lf 3195149)) (node (lf 18144022470681) (lf 1531963) (lf 1153045214430625952) (lf 3277119))) (node (node (node (lf 13745036271621) (lf 3408255) (lf 13745036271621) (lf 13745036271621)) (lf 1384489) (lf 96716463925156082222497824) (lf 69826438291503)) (node (lf 10403111059) (lf 6936768500368374268044) (lf 14027432133) (lf 1007675)) (node (lf 87421711769747) (lf 3959840787) (lf 6241869853) (lf 3408153)) (node (lf 106113677910169) (lf 4362575931) (lf 108203214755541699262988326) (lf 3293515))) (node (node (node (lf 900803498022609028) (lf 1376296) (lf 900803498022609028) (lf 900803498022609028)) (lf 89464347826477860678582280) (lf 9445602264933595545760) (lf 1144045712696983726)) (node (lf 1237015) (lf 11879702695) (lf 132505178579145) (lf 141304358756543)) (node (lf 88521223397525) (lf 65425170161687) (lf 53332690034719) (lf 3211559)) (node (lf 2885984291) (lf 12953559197) (lf 7047028777) (lf 3211615))) (node (node (node (lf 918828891648401540) (lf 1835104) (lf 918828891648401540) (lf 918828891648401540)) (lf 58827831877675) (lf 179226167279687) (lf 141303419347177)) (node (lf 819742003801809042) (lf 35737416605713) (lf 761877) (lf 3227907)) (node (lf 4228128799) (lf 35737953558569) (lf 1144036915530088606) (lf 3457325)) (node (lf 11342749859) (lf 69823216705567) (lf 109412288176133265261609002) (lf 3211625)))) (node (node (node (node (lf 9463472261) (lf 3449251) (lf 9463472261) (lf 9463472261)) (lf 127004935774371) (lf 140200551833759) (lf 132507057873069)) (node (lf 10805715081) (lf 59926672416781) (lf 876635) (lf 811059)) (node (lf 828746454143238280) (lf 106114751733905) (lf 6241869851) (lf 3211535)) (node (lf 18143888220177) (lf 94905178124558541550600218) (lf 7181459491) (lf 3408193))) (node (node (node (lf 9740205143287027277828) (lf 105563317338136) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 31339370061863) (lf 11806208975238511067168) (lf 13503584176538450182190)) (node (lf 1946329107) (lf 8707709974640019669132) (lf 13758931085) (lf 208915397443676)) (node (lf 102815008776339) (lf 12684927125) (lf 6510321693) (lf 3277083)) (node (lf 106113677893785) (lf 35738221912093) (lf 1071984270166769830) (lf 3211601))) (node (node (node (lf 24740957888517) (lf 123156845821996) (lf 24740957888517) (lf 24740957888517)) (lf 128104447402149) (lf 1613893) (lf 62129856716849)) (node (lf 47832446984211) (lf 12819226795) (lf 132505178579089) (lf 140754602934462)) (node (lf 121506572230805) (lf 93696104730989123407757334) (lf 69825364418591) (lf 3326247)) (node (lf 11208532131) (lf 35738356244535) (lf 132506789404841) (lf 3514795))) (node (node (node (lf 148437157003280) (lf 2080894) (lf 148437157003280) (lf 148437157003280)) (lf 102816082665643) (lf 15436677319) (lf 141303419347121)) (node (lf 1253401) (lf 62126769446953) (lf 103367511432038389123694614) (lf 3326211)) (node (lf 6375596059) (lf 1405154423445192728) (lf 141302345490653) (lf 3408183)) (node (lf 11342749829) (lf 96114251522628260181950494) (lf 130857723322538) (lf 3211631))))) (node (node (node (node (node (lf 1335429) (lf 3375473) (lf 1335429) (lf 1335429)) (lf 56627600613411) (lf 106115691372719) (lf 7315742765)) (node (lf 1187857) (lf 129205167022243) (lf 114912455614661) (lf 9445818464107209818288)) (node (lf 84626873552489231146975240) (lf 106114751783085) (lf 122060220711062) (lf 3514795)) (node (lf 10671579287) (lf 106115288719513) (lf 123709890896033) (lf 3309881))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (lf 127005338427555) (lf 1581121) (lf 62129856929895)) (node (lf 7674638256168252833928) (lf 90673421238059478307602444) (lf 15705260236) (lf 8523800631)) (node (lf 32437539397651) (lf 8855234388183685070992) (lf 14832853147) (lf 3358995)) (node (lf 53330676293657) (lf 104466222637210) (lf 1603340847951921188) (lf 3211591))) (node (node (node (lf 92919001325701) (lf 131951865233436) (lf 92919001325701) (lf 92919001325701)) (lf 26940786647049) (lf 141300197744825) (lf 132507192058031)) (node (lf 10268876947) (lf 7449485359) (lf 1712209) (lf 2089087)) (node (lf 1286173) (lf 34638441930803) (lf 123709890863261) (lf 3490077)) (node (lf 106113677861009) (lf 12953559227) (lf 7584161895) (lf 3424597))) (node (node (node (lf 95117487743109) (lf 1490998) (lf 95117487743109) (lf 95117487743109)) (lf 8560118009301034123428) (lf 5167947781) (lf 13577312604388730732592)) (node (lf 118207768879251) (lf 1450033) (lf 1008921229187940496) (lf 141304358772929)) (node (lf 8117414157133615939732) (lf 855785096552431766) (lf 140202833862871) (lf 3522857)) (node (lf 2751766563) (lf 69823350956087) (lf 131957033337000) (lf 3506533)))) (node (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (lf 56628540137507) (lf 140200686117023) (lf 7584194605)) (node (lf 5435957261) (lf 1417261) (lf 128107132035269) (lf 974947)) (node (lf 88520954929289) (lf 132504104607919) (lf 6510272537) (lf 3227913)) (node (lf 14966579351) (lf 12416524441) (lf 1153045214564941984) (lf 3506491))) (node (node (node (lf 13221798021) (lf 3539325) (lf 13221798021) (lf 13221798021)) (lf 1035923583082487970) (lf 35738356228129) (lf 62129856897071)) (node (lf 82814444134824463330082835) (lf 130303739125925) (lf 5167947789) (lf 1040507)) (node (lf 50031738707987) (lf 3691405347) (lf 6510321755) (lf 3277079)) (node (lf 88521357631641) (lf 1548349) (lf 1892455) (lf 3195211))) (node (node (node (lf 110511187435657) (lf 105564391079976) (lf 110511187435657) (lf 110511187435657)) (lf 89464347826477860678582308) (lf 106115557171361) (lf 140203773452463)) (node (lf 10268876933) (lf 7449468967) (lf 62128917192721) (lf 14093884496544902398014)) (node (lf 85837127663781805736280084) (lf 34638307680279) (lf 123160135041180) (lf 3359011)) (node (lf 8265006124671624773776) (lf 12685107357) (lf 57731273269289) (lf 3227993))) (node (node (node (lf 112711552835717) (lf 117661166649416) (lf 112711552835717) (lf 112711552835717)) (lf 1400875) (lf 13691822212) (lf 132507192107185)) (node (lf 100615985488019) (lf 35737416605737) (lf 761939) (lf 141303352131776)) (node (lf 1302559) (lf 855785096552431766) (lf 140202699579551) (lf 3326251)) (node (lf 3020201989) (lf 34638576148511) (lf 7315742763) (lf 3424615)))) (node (node (node (node (lf 4630618117) (lf 3424627) (lf 4630618117) (lf 4630618117)) (lf 10847144912193109418018) (lf 140200551866543) (lf 892973)) (node (lf 10805715085) (lf 59926403964965) (lf 1044945627757707400) (lf 1007699)) (node (lf 6789122479188201341064) (lf 106114751766673) (lf 1549291054145536024) (lf 3244301)) (node (lf 35736342749213) (lf 94902964506261946789871642) (lf 843875) (lf 3326271))) (node (node (node (lf 22541666164741) (lf 3441023) (lf 22541666164741) (lf 22541666164741)) (lf 26940786663461) (lf 11806208975238779568176) (lf 13503521126143666995246)) (node (lf 84672462880915) (lf 8707709976289488486564) (lf 14832771277) (lf 8523833451)) (node (lf 102815008792731) (lf 1548473) (lf 794717) (lf 3424537)) (node (lf 123705863954585) (lf 33539064438813) (lf 108203214782563297027211302) (lf 3342667))) (node (node (node (lf 900812294115631236) (lf 139649252048936) (lf 900812294115631236) (lf 900812294115631236)) (lf 89464347826477860678565896) (lf 9445602264933595480224) (lf 1974385)) (node (lf 30238247673875) (lf 12819243183) (lf 114912724066449) (lf 140203773386943)) (node (lf 88521223397517) (lf 93694038668630720082395158) (lf 69825498701911) (lf 3227943)) (node (lf 2886000675) (lf 12684992669) (lf 62129453998121) (lf 3277151))) (node (node (node (lf 918828892453707908) (lf 131956831289446) (lf 918828892453707908) (lf 918828892453707908)) (lf 10994520702001000833058) (lf 179227241021511) (lf 132507057856721)) (node (lf 963857191877664914) (lf 62126769446957) (lf 1531274456344330260) (lf 3252619)) (node (lf 6375612447) (lf 35737953558553) (lf 1843297) (lf 3522861)) (node (lf 11611185315) (lf 69823216672815) (lf 16040960235) (lf 3359083)))) (node (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (lf 100617059377319) (lf 7084410014100092207262) (lf 132507057627309)) (node (lf 11879456905) (lf 59927477723173) (lf 181426532859980) (lf 679987)) (node (lf 828750302635278472) (lf 132504104607913) (lf 6376087579) (lf 3244303)) (node (lf 35736342732825) (lf 94905178115550791936065562) (lf 7315726435) (lf 3440961))) (node (node (node (lf 9740205152083120300036) (lf 1245208) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 26940786663433) (lf 11806208974138999439392) (lf 132507192090855)) (node (lf 1946361877) (lf 8707709976289488437388) (lf 15906611405) (lf 208915397443644)) (node (lf 120409073901723) (lf 1548453) (lf 761933) (lf 3326235)) (node (lf 123705863938201) (lf 4362575917) (lf 127558852591782) (lf 3293521))) (node (node (node (lf 42333143932933) (lf 131952938975276) (lf 42333143932933) (lf 42333143932933)) (lf 97318121824393) (lf 5167980613) (lf 62129722499121)) (node (lf 10256777031044749778962) (lf 16040452267) (lf 132506252353737) (lf 1153061708313116862)) (node (lf 121506572230797) (lf 93696104730988573316399126) (lf 12913153249393756520478) (lf 3375401)) (node (lf 11476967587) (lf 35738356244511) (lf 128108608430249) (lf 3375461))) (node (node (lf 1302673) (lf 102815948431523) (lf 15436792007) (lf 132507057660081)) (node (lf 2214797335) (lf 62125695639569) (lf 14899929286) (lf 3350935)) (node (lf 4228112407) (lf 12953526455) (lf 123710025212065) (lf 3424567)) (node (lf 11611185285) (lf 106115691405495) (lf 1941613) (lf 3244399))))))
set_option maxRecDepth 524288 in
private def p2262228 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9405347d58abe127c46287d48de71bcc0014a11808609923c8c7a50f211e26419878891cf02844734a0f81e20daa456c83311590c2618d83090109283613f83a4914b013c45247af893e18dc3d788210ff9282e26f858c94130e8c15a4a07809a153c09084c1004a01da502c0f306d5280e25f84c1057528062b386e093ff03b428049fd80a604824fdc3d113f30a0c1d249f7896e12fc34349f582860e9a2aec55d0ab6231a3a5c07d0e36207c3a549f3810201fc21248018d5e1b02390c8010e4127c625f854893df149c1d348a589c622924f6c06902c927ae30f868693d30f6c22b49e78bb6191434449e5828e15324f1c39108b5278623c84fe93bf0314071811a93bb0f6c1d249db81ce140a483c36b06d203a448349d981ca045a4ebc6890d1612fc2fb84a693ab063404249d38a4a13fa4e8c4b9096e124245bc625116d273e2048407010927361ed896c91c70c74471441d8836107404249cb81da047a2a7c04d014d152e2a784a10a95272606a89c78aa2140a4e2c5fb0511270e0f9827f0569270613f81e2937f04e40b349bd864226ee028826a937319142ed85ba936f1abc36749b580d206ec0b6470f90361c3a4d9c6450b710d9e1c283669363027400f811500a926be35a89ad8a7a1b024d5c38b06851ede3db849e9353165c2e589631316169a472c36d06d60b8447249a7843e0da24d2c3d50685268e34c869d0d861f942d349a180a6125a4cfc0d901ae1c5a4b3c3b512cd26262308988933b081c2da499b8d7e266645f8666932f036c356835a932b0c5c18380848ef31de403e48ef8b4a1f9647787e48e73182c35f4737903a1cda384c7090e711c7638e807c828b062c0a247658f3e1dfc4b647038e061d924c9c07d0f76207c38d49918f4610ea4c7c22306d11d8e40e8762931b03c41b647b18f62127a4c5c7e10ec126262cb85a4930f03b4282498588c217442d649838b2e183c2d3498181da0daa4bfc1bd02d925f6076838906d5043e087826492f7086c1b447b3876210da37cc49f0df21eca4bcc2030b6925de03882be92eb08241f6835892e70b6c0f0828c92e31b0c34a85a6915f06dc457496f81da0db24b6c6ab041a0d624b5c6b507e21a9c4b4c90f0d7d259e35a83dd0d7e225421b49658b4e1a5435f49638b9608341274961841a173c12947cd90661f324afc3ff074d2576059895b8a4e050a4acc1c7063a0e4422c495780fa0ff439088010f292556075850292a718fc2dc49518ac613fa4a7c0e9010925361f38436916722cc3c4494b8ef6208a4a4c30d0109251e23c85b8928b0c8c18780848f5b138c04246f18de21eb424f421181da23e2107c35b06b20374108820f0e2d250e1808941899e199a49fc47f0bbe11ea49ec3a70a521b8249dc6af0d7d24e635d8398926f1a4c34c86ce926b01a43a3493385c60b6413549318d6a0f74360889508751f1e40e87c6925f1a9c1f8835a925b1a6436047478e8e0214495c13708260e9a3a3c27d0e8d24a6170826a924f13ac29984f68a0f11e428349258f5e127a491c32d07ba0e6a490c3cd074d1d1e20883a48e0f1c1c3a3491f882e1064042491d8406078a48dc5670db924660f981e2922f07cc132491584fe0eaa201c4010805155e2ab86ce92270e9c1d58903830a240a182c3050109086610c828503c5244620a836a921f1b3c486c8311045242e206840f0109233613581dd04d91fae46687ea92130ffc1b54907843e0212482c27f056d240e16e80849137226c0a94743904e1d0a480c5ff0d0923fe0fc831504d923f620e836a91f7088c13448f988f2141247bc6af0c2e1afa47ac88f0b6923ce1ed83ac91e31ad43604775854e1dd435f48ef901e20aa476c45b030a114a475c21b06d923a615a82b7098601ca201c40301091f263f2880f0f910d9e10f836691cf0b5c472c18501090d9e20383668e931c243a447759056203c3ba48e386160212470c8090fc3209c3f047738c2e0a9c3b985ac896b126424b84b508dd237e23c85be8e77208439d4771904e1dc246ec31103f20e2c132476990421da244dc89b0e85236e2f0887a91b3137c24c48d7872221b23b9c7730fc720743f148d589d213da427c38d071e213a469c38f10a9234618f86888eb320043ac48cf8316050a466c833100d232e1f886ce919318bc31388c780fa127c38e88c590421eba461c36906da063407b48c1912a10fa45fc825101122f641888068fdf20743f747838e121e0a418c833106122ee0c380b501e922e60cf843e916f154436548b5906e1dfe40e877e90271a843608813116720cc41148b18a821b02457c1c9010922b640986a0915701f401f871b103e1c2a454c52d0d79229e03482be8e4b1eac37fc07d0dfe1c92452c069014d228e0f0823291430c84026826a8f971c1c3e5489f857e0aec0ef828c9133069c44c489d912a10e244dc8270f39226621c88978d8222563ce8825904e20922c8c4e50b21224e1c5845291231aac2cb81eb041a169c2d9888f8fbe223641987ea8ef720cc3bd488b800a0024100488982a6053c02e8127024a1c5e001807d0de6208438e46f782a6053c03281270e2e1bd600186f70de9221e40787e4910b10d43d1c7090f451f1641387c49107000c24f86f510361ec2440c6b50d7d1de638d881f0ef106ce0e181b3010921fe108862f0b65) (ReplayFast.packedGroup 6 0x81438b4b0d831e03d245ec8bd0d992c2e41a87e10b492b1e3058ac6961302ec06086f2960f14cc4634b05945e18b445e48118d661b0229dc6671332266c40885310a761ac43d18ad3886e10fc56983e30352231a581c18306d526664cc86c49603169457fc6950d792bf61f483eb118d180e3018afc90330bb440c88c715fb1ac435f4afb8c6218a44634af98c0a231a57bc023005e09a257ac60b0ba2266a579c825127528562e38a1495e324ec1f3889c95df124c576c45d0b492bae1df843695d308a41b84ae78a0a13fc0c780b101e92b9625c846e95c71c14389806295c3048405880fa84ef079c13b4adf8d721b2a50ec4cf14392b76567841e95b7183c331431d863a116a56cc2ef13d52b5e0fe81f500152b56394882895a70f940cd8438932320bc0c9899095a30bdc309843b112a1afa567c2e105c61b6a566c69109d213b42da86f30f4e11d2564c2db15912b2e09c83a695930784144494986422522563c8e10b492b1622e849280cb053c0a9817b00ca1c5438e47258aa2164a105c5b30b62082c39284749587137c24d4ac18e9e1e0255fc387139e2af61b4836b0456253a54fc607153d2aee1c1836c95730a1c0f14ab783d60bcc30789a8956b0cbc19886f293d707ac4d444dd863613744f548c191821b12559c64d0db52ac649d8aaf917e198a556caa90c2e221e443882b0d7d28d61bc8a3495570c641e9845a9553185c51d4aa785c608b22f7c39b015604c61cc839b0bde04c439f87b6954b184c179899a95370f4c54d4aa381e223e245cc2fd117106560928195029d23263338663099e13244644a3587e20cb451a88b5132d226629b889895430fbc1f68700953f166451d46438c861a1a54ec39306852a6e22a845b062e242a54cc179026105c61ef817108712a5e3b487fd0c6d2a5619a84ed0e4d2a4e35a83bb116105c60b8839a952316642d24975865a25d2534c32d01b229a2547c6410db12a36101836895170bac1f4843695131da438e4a878bb62a1611485ba95071f8441285a509e61af2540c32d12d929fe1f886cc8e771cec0984a7d85f6069421f4a7b8c521b3253cc451140a265253bc3d507a6210253ac179073529ce29f86110d79079e2cd81e68c4f189c2d84a7186fe293622d8a4d08a924961ac892506b529be0d2870094db00dc0f6825694d700e410b825494d30fbc1ad4a538c02294c30687b894cf0dfc532c40b06d5298e3318667059e29864c984d087f30b9c22b43f787f20fdc38e41e783ce169a52fc24f0022095252ec0d1001518ae37986f50e3a18ac3d84a5b87c21eca3e9c7b70dfa0ccc3e94a5983320f7c21c452f89d614bc2a9852294af05d40bb86ce94ab1aec1f986310d99294e30085ad08c61ee2528c6250b75293e0ff83428eb31aec35383dd065a10e43cd877b0f1220c4497835912720e6c52786cf0d9a035c06c82cf03ae147c09882150eb21cf2527c3e114652936204894494971d5c10b4a498c5a1a8c36546018c0216642d34a478c52180433144c588ba1312522c6a510e5290e12782030b752906041807f065522f645e8662947f0f6c31286da947b0fa41f58700947707ac2d34a398bee1942470c8e10cc528de170822e946b1aec2ab4a338d7628ba518c4610b51155e3528556945f1a8c31686cc945b1aac10685cb0b2e16d2515c07d0e421db439e827902620e82514c5530ab2231a129c03704a5289e27680d7015d2896178805b054d288e06880c9001528863078984943f17cc03e88030c6d287626488c6943711c42804a1980061db413c4a178ef625b23d9c2ef0f6527e641886cc93bf1b3431285c2924b0824492498384e21c5a492c205133d229e1798666906707ac4c1482780fe0c9a410c6a706b1207e32585b8903b061c05a80fa90370f4403482b490330bb430188c6902f0f4445348158b2a1b542c6480f87fe0f241c38451132a03a41b5480d93f2129a3fdc41507591fe602784e3014d0abe15882af00611fde3cc83a68fe304dc20983a88fbb10541d247d98086029a3e8c3c9060e0c5c3e847d38b3622b23e8c403010a04dc1d447998282002a3a3c3d10e8d1bf63cc86fc8f2f1e643cb47938f321e4a3b7c7990edd1d763cc875c8e7f1e6439f47318f321cc238cc7990e311c463cc8710893f1f6424f407d8fb201f2001c7d900051efe3ec87be8f9f206c3e7475790361d5a3a8c81b0ea11cb640d872c8f53206c3d447b990422492379c8210de51c5641087148e0b207c38247a5903e1fea3b3c7a50ecd1dde3d287768e532074394401b903a006a393c8270e4d1c6e413871a8f17209c3c5471f8fba1c7a259c7dd09651bee3ee86fa8e47203c39147b5901e20323a7c80f0fe117d641985f48a4720cc29141db9066076a057c833015d1a8640c86a08e53205c3504727902a1a822fac7f70be91c8e3fc85f48a471f44291471f8fa6148a259c7b90965127e3da849e83b71d3c0ed40af8e4e02ba38dc729015d01f6391807c8e0b1c6c03e47018e3e01f200dc70100351bee382801a80071bec00146fd8dfa000a107c6a9041d22261db8888920f0e244834931876a24c249ac3d1126922462e5889090ff1aac43f49c5835e277a4dec5e1137924be196892e91470b6c451495d85be27120aec15d12b928563168a138b2e16ca4d0c47913411c86390807c918b)) (q (ReplayFast.packedGroup 6 0x2466508891900152f063478bc09787174c2d34bc18c1e174c51d498b931616a23ddc51510e11e963d287ba8ea71d5c51e400380061d4c0f846118c221b120b5c0d100da05aa5dec2fd086d150e30885430d892eee30986be9773083450a4bb5837a11424d2c0cd13492ece2cd81da975b07841164b8d877e2ab2574c0e506d92906106835693e307e44d54821865a20824e1c28f0c4523d62cb847311ea262248ac2fb0875215e17a88c690a3253444a893a902b2dac5bb80848fbb0efc29b88c08fa30efc575889511ed187e1e8827f171a1f4430f83a50832215c43d83d104fe1f745888bad074a21541ed881510d91fc62e9887a8c3f1f745748bad16221f441e8827f171a07dc15a82bd03c6187c16a8a4117691f761e8827f171a1f4442887f110ae1f741ed8a0c91c323845a348578612187c15d47dd87a22e3413f88510fe2215c3ee887703ee0ad415e82e70bfe21ec43e86af160a21e2428c7d107a209fc5c689f117722144473891503e6215c15e81371765214613f89c30576187c4284bb987a228325d7c0cd02d927c611a891587a209fc5c681f7056a078c16a82308fa30f4413f8b8d175e2e3413f83d103ee0ad43e8886d122a129c30e887b07a22e3413f83ab026e215c4f88854976f03341a1485183ee0f6c13f82b503c62ccc17382310fba21424f8c9f107a22e3413f83ab026e215c50682fd04fe0f440fb81e3166608c43ee836110fa2d6443c49f187a228341ed88158c16174c32b8ae9175a2c441e8891504fe2e340fb82b5057a078c5dc8a410142027c0528bb704062ef41d283ab06ea20544f88bbb06860e4c08c8bab01aa159c27f835708f21df443887e1104a118458049f190ea27c40b680cd177f144c41f48158a5a14dc40a887486bb174c0f6846917450d5e1ae869306ad2ef657488669777057440a4bb7975a2c445c6827f07a22edc0fb8bb9856a078c16a832a976f0f445748bad010201fc5dac42314192ba613f822903ee078a086c22915d204341b44bb3897e05a25d8c69d0d1e0d625d7c1f70579292e5258a3c975b0f4413f8b8d0fa207dc15a4ba781b6157a5c6c3d1174e2832588c21d1719215e4e1830586260c12429c60b10f521464298857162221425d5c18911ce0b5c042809f023204841b1881c97531abc2ab4ba784fe24541e8807100d2129c201891f075606243a3842316660b9415985fc974b0b5c5d24877974e172c2e98876974f214c2e38850974b1f442114ba38c1616b25d0c68d0d7d2e7e43e88750dc621ea410c3f1104124561e8813b12292e7620083a891c318b44704b9b8c3e18742534b998c2e07ac3ba4b978d9e0b443654b9588b61154191890a972704ec1d34b918bf20e924eac45b08aa0b5c04f89d48e5f031c1e781bf137d0386390872f01c12e3e5b5836903c60b74210474b870e0daa0d5c74b035524de49b896c971b07cc4e04a51840629425c5c2830c3a18fc2fe4ad18722013408b475986ee1d62513c3bf15a102ee05d8a2690330c0440c4acd8d362b32492c37912492d9e2e48b66963f1aac58f46a58d761a925a5c333171526be1dd89ae8983187c2604a7d86f629f2513c331144d28461898a10931317244c44b3d8d4e2cf235cc6e5169514be35c852e964f176c5934b8b8d6a09cc1d0462789d613b437e8626845f078411746278f561edc23a86269713173417e824e932f265c350c7830d412e1e13e83a4970b14942ba4a17865a0f7450b4b838ece093a5c0c09d00ad2dfe14183aa81f3063407c4b4d8fca1b0a32fc07f009a03ec08f465d8cbe197245cc37b11711fde2cb85c90b4d05060a08009000a12943fb8b4d07552df61ff8368942307ec50848df8446177c46f4b7b8fde20dc5194b79939e28140424b77843e10441b44b7581ee0daa4c2c8290fc626125b9c90d14652dc610e85ba96df20943614b6d87a204e40b54b6b86da06341b44b69882a1b6a5b3c53713121f943624b65843e106c1b44b638c16221c5a44b6184ce00841354b5f8626010c5aec1fb04d91fae3f5866296b7184c49d40f7816a03da5acc6a30c5a182c2e38b110cc60f6c4038369111a080c59d48b788f2251c45b84fe96af1a8c1f486350d992c46357860b16212d563058ab096a70efc47b4b51897611ba587c60b161e2d225a7c3cb036211425a6c2dd05112d2e2068b1c9693182c5a3c5970b8e169a5a1c60b0d5e2d0a5a2c6a314291a9635280db07e22cf445a855696871af459fc6a3167d2d061eb8342967f18b4411888d16752cf619683f106bd2cee2cb85c70b6504c6098893a9673014c1364a1d80a209b232eca1d0cba17d207bc18701ed2cde114836c93f31abc351862d12762ac4411842d13f1008e011846e966b099c04f8268935b1abc4d645c18bbe11e42e04b3385ba0b840f14b31876e0e6a295c0b30a552cbe35886050d7d2cb634d85a486df03a41b748118a6a204247dc38911f52cae1c480e9023d2ca60908183023906c60e081b0964f18fc4a34b25863e0e2c13349778c7e16ea260c31512ed06c60d8808480eb059c0b284c100e91eb64f38b210f592c8e2b386e30db12c8632286d903221b6a58fc96d041a1a742d948fd81d223f258ec6490db52c6e34b86c296330b9c1354b17840609a258ac8a305692c4e35886090d7d2c462e38b04961f1f9449d47178412) (q (ReplayFast.packedGroup 6 0xf841ed83730d8e109c41f8c5d1842219442c884d03f230d462fcbff068531761b98c5d18b221aa62ec37318ad316e0ff81f70015316662a8343019e0da41d281e10015315e43081ff03ee002c62ac0e506d5314e357878b104a24e414a86be98a3069438e4a518ef620c44108a510d99313e1bd8823189e1dec10288208bdf1e6c3bd87890bde24ba627c32d076a1abc1bd8823105e1dec3c488310f4624bc4ba8a6912720e6c4db86cd14fa02ac515c5f30a3e28aa61ecc3d10e931361bd883e9897288c4244c4990c231144244c3d8d8e109c61e4c4781e2140a480c6af0f361e7441888250d9a1af43128900988b187c5114c4384362e3a620c26f074930fe0438746987b017c5df4c3b84de0a8261ccab5124930de0078ae290af2c4c42b4b898a8230923bcc4ed11590c0e3bc830280bf017c43e4b41819a2d0258acb291291236e1068b888f6711ac01845798c2e2bc202fc05f10e90cf6232820f818613da088cab5041d017e58a811100be21b41d785090a22219c1c7887310e20f9c29b80531002236c19e8823105e218441887a307ae26dc42485790f6610ec173826d0b8a177c2f0887910f6214c4fc4b158222017c58a886c986b09fc50683ab166606242114b1590ce0f9c61a8539034614242888873071e21c435783c100a6236c4d68861104620bc0fc88310f461d241a186cd087602e45ff862505ce054c4668c3100b2177c58a4c3590ce1424288887310e214dc46d8bb710c1236e02983e7077e2004411882f10621e8c4db85510af210e421d837311b6276c56b4bb7871e2eda619c1f906852ede42481f9176d236e17382f711b609b219ec38f15ae0cf45f64c318b8209a443c85e1145e21ea617c37505fa182c4284111822221d2616c92d12d9309e1d28c27075527263bd886f13922902615c1a3078210e23d9c1a30f6530a627484ed01bd309e0c48142949f033c5274c098662037a280c0eb0a01284e35d8821116a1b3a4efc13916fe129a088c11110d9261e1068a12920b0834410411190aa04440d1805f1842309c1f387b38a723092395c1f7120904464248c1510aa033461383e700be03f461087b30d5e14dc4c389b70aa21cac4ed89df076a0efc43588610c3e140c00581ff02220d0a4efc5371002144441189df10e11cae2ac855107ce21e410685cb0b2e1cac3c084ff0e9e11c42da4987819a20ec41a87a3104a2ff436086bd10c20ed42ff885310d6307430f800b03fe01b415f8c0906111cae2cb85cb041a13e44b68a410662035406f85010e5611c455a85b5111e044a49bc4b5005e125a089c1ed130d04460898111126d277e418877b08f2141c06a835706b6080c34c89de984f017c4334c1d818a3072612c3c1113a2002611c7a317f930864368c1f86ea219a60ec0e717f1301e3578a7315f52ff61778aea954f16fc2dc81dd154d2fce04a81aa912f2fe430f800a8f670ebc1e783d710d6218435d87b30a6e225a4c3c4690b5124de036816d02ca00c42938bf290df1dec418893690cb0f9c1f0886480bf21f402f838917fa01344378c190446241c5b58c07010921be02f8bfd00a611f44c3887500a621ba5fec05f0712306c5fe8c1510e92ff61c480ed182623ac5fe4c1b818e039408e4b2b8712252419080e911ca2caa045c6af05de2d4c30b87750fa220bc1f583e90f4610fc04581aa80bf21d402f8879182a30661c180ed18262cdc5ff4c17982621ca604c1371811017e02f8874981f0e0c6094c039516300421c8c03087d017e02f886c981b039400549c78b2e172c554405f80be21ac1f083b50a6e14244008873104603b441889c7136d017e60b80b90706305429b86af10aa16bc076850506da0dac606847d040608941ed841303a212040428bdd010e047c0c981bb10920f044d68823105e20a444688310f461d243e389b7087210ec0a98c0f0496017c2578acd09ed305e1c18c13182b14244394c1381da304608e811b013a23920f9c1f3060a09925f3c04d0376045a0d7c1af17cd303e3668b570c6628a251bca37157530361b68a3706d508be1d2836905b608ba605c43708720bec0d54c09835e0592048c091035527b609c89ed0109301e1728bd8980b2a2413c4c0385f628f2600c19703421c02010c07f030a045c010805697ff031c5fec0cf001529d60668383075e0efc1da834310c221ac0ff8a74972f2e5c3d786ca94eb187c3a3800b037601a409c81648bdf29d42f74bfb8702088c0fa8b8e918700244614a45948a21f25fcc139016d2fde1d283a704fa04dc0424bf5801608a41b44bf38972152200ec01d022d2fc60e381b501092e6e5cd886097df15b436c4bed81ce0472032c4af002e01925f5c11b024203ac026808497d30f8c176843697cf06ec0424be58196031400547c98d221a3c2d287c909ed2f8e3278bd8922f284418989170015229618d81bb11492f8611485be97bf021420e8a049793107448348ef91de2f22437c5090a2221ba55ec41d15792f760278084955f2abc35f48ef88c223ba5edca0f00152f662e1893f0b752f5e32585c296d318945b44bd5882a0dc25e9c6451645230e11488c297a319142ed8680979f107436e86db0ade2f363248084979711f427f426188f223e42df84ff031e03d4130800509692f263468738978f07741164bc58c8a16ea586cb0d09fd) (ReplayFast.packedGroup 6 0x1f8413b44858c161af4417882b0ece1ed452f82550cce121401e45cf89a2199207fc6af14e60f9c4a68be908721b04301830103322c1a06cc20d07ce1abc0778c3d0aee0364545843914fa066437f87ab0fb603fc3ea882312761b0429f88c70bd617b4366883b10721e0c3a78a41163e16dc06d85cf08e91f563bd886f174e290207fc5330d82208c3bd80ff14810366357879b0f3a1dec418886f104a290436686c101b60364319853f0a661f5201dc03900762982489c0691225277e2a2854713bd25ae545843902ee302a470c19f17111d4e2cb8b8c8ddb173447045ab878222e444a88b08853151c0b642398ea6084a077c239085221ec1bb886706f621541b980ef0bba088c5b5894904ce10be3c2898d0e4903be11c842910f60ddc433837b10aa0dcc37688710bc225ac21781f9062a23fc57a82670096086c00580ef016e06241b5442f847221e44b58c3d085221ec43884df06f621542f085970d5e0ddc433837310c2185c5a98823105e20a441887490fc62d5c21786cf0aa22c640f281f50f0a07f42d5846308d227e258ccaf50a1a21cc079850295eb17844a48a1d043e099a50ec5e112922874042442f90c20efc1bb886706f621541b983db07c210bc1b4897b10d62bd442483cf06862c16565878495eb02fc2a0814f0a1a048c43983ad140a2b244ae89490bf21a124fcc45d015220c443888790d5e27e41ed86cd0d9e18cc2a88c4708ba21c4357887308fe13a42ad855d092a1f4c043825b102a21aa4fcc36917b6096c23f849492d708e4214887b06f6215443885e106ee219c1b9834112d60c5447f82670096014410d821f00160214058836b0322140c392496b90c20efc11c842910f60dec42a88710bc21abc1bb886706e630f44308b53104620bc41887a3020a143461a8873110e0f6c367843b0aa20b9c6238ad70016086c133488792f62f6a214c2390dda21c432b837710ce0dec42a8853085221e446f87258a1a21ca214c5c7160a10a44fc46ed8a2a08e2219c5d1110d08e62168239186220fc6328373187a1abc21988710bbe014c596884911620f0441787a30dda04840638bff15ae087413446ed832622bc21d8221163110ce4338c6506e630f4219887b0bba1bb442481bf019a046c5d18beb01ce08841868ad704cd1bb663285dd0d5e0dcc28588b110e6208c41889b70d9a154431289db15ae2dc45ff800b008e2c5413644338d5e31942138c2106e630f436386570c16174437684330c62319c6378849037e03345a0834310c20ebc1e782f710d62bd44b584c70e4931be2e8860b08c222c42a083c11052221c3e387e30b4a1a6c2cd84f7018602f400186f51802289a633c5d103ca07e444383bf10c12cb60df80cd02412bce59684f688671abc36688bd106a10cc5794c31885a319c41f8c3110f131ae2f0805318de09a2618cc6b10e2014c61e8b0506e61abc43d85970bc2236447f8ac308fe218422e8b530c2e208c41488310fc61b342d5862503ca30c4637c26d05aa25244578c6d81d6047a635c48108fa0dcc3578c6910c207e45a088491162208c41886cf0aa2142c27f887298d32d4c30b88290fc62622633c23918cb109c631cc2110a93186026812093230bdc56d4239907e0dcc11c8b2b13220db61be887904460da41b68b6b01ca2f64172808510e22b5c2ef8b34971f306443c49918d5e10b441f823916560dcc61e887910aa2e3c4388c0d04560da420882e510d616ec2e183b50bb6123443d885302420bf44c886be981b22bc08d812101d22f725c7c0cd0d5e0dcc363842706822ffc424822903c60f044588b8f04de20bc13f877710c2185c17781eb05412e8e2858872965721e42858c1910e5221e230860b110e2e8a48ac3bd03420bd421d437d81da304c4758bfe847320fc2168373160a08e41be878691b3178446c478790e221ec02985e118362b5c595826c86fb08e411a86af107e0d14216837d0f0e24544588b53136b2124430897987ae2eda48ac5af090211f43578823105220c43f189b70d9a26242a886330c2a27fc24f855b10e508e6216883f047209162e5885484731abc1b98c3d047222c45a981ff83fe218211cc5970d5e0dcc61e8823105e20a444688310f461f8c4db86cd16ae15443198855138e21844bc8873047207fe42481bf019a2d0408d81ff03ee303211cc3c10472091430a855c848b068448a42398aa2165c2d285a708c608e412285b5087611c40d089ff0aba21ca4bcc0ed13fe2aec238897880af212443081bf019a2d041eb81ff03ee26d4005805713b12c162e3860b160931760fc8b4096b70efc5ad48b1878222c2582c6af13f210cc5824c418a7e1ee2544c5330d8128ee31685c716a927d625289f491c307ac30788e0885b10b4426c3e710cd1e1656b8854885b20fc3c2884d06e60f6c214842d07c221ac62c81e511ee185c417877718820a824adc5970b9628ea3c2c3e110d620fc42683cf12b60f6c41f83eb07d20f9c42a837d120e1e14043872092b70dcc1ed86af085210b41f583e907c230f442485410d8220bc41487770fc60dac1b480e501d207ac5cc86170542016c1378a89075a17542e985cb12b6050c438887b10f214a411588af14152a260f58a9f03ce0a84544827a986b007c0168ac290cb14842768132909b21341f0886b10b30f34430484d87ce)))) (q (q (ReplayFast.packedGroup 6 0xe0c4c088730d5e0f04458882f0f461ddc3b385c1087a21541b48c0305de185c5cc81eb04061c3c512805d049a142c01e45c187c221ac1f38867107e1abc45888290fc60f6c2958383130221cc01c88790b56271c42a45ab8706142c3c3452b870621841e68c57133510b62e285970b610b76216837307b61b1c426883f02f32604522407182722b2c1d582dd050606cc21181690bda0644038852b094d03860bc80ab01c110f61c0898e842b0e041b540398cae00ec35388670cae00ec351868f0e3e1b1c2138a4510f200e442a8223070226341b48b6b15ae08544358bfb08420ed400582e505ae17045b0885310e2171447742158702088c40a8b350bbe1eea01cc65700761c7c17e837b007221ac1f083b5086e1e744128853174100e632b803b0e3e1a342d5884906f60bf43638a450d1e00e410a88611892187c42985d313be002c62d806d0e8e021c28a8871008a00c422e85a50fd21f8c3d18829101610f435e8663033214cc60349df81e22fe201cc71f06f6195c01d86a310a6144c01c471f907e1c7c35386a30d8e23564338b8f14891c7e32b803a82e705cc52b869906b512165f284848c1b13ac38f455b88c6183457945178a2e1bfc3ed88d5118d145e275855b09ee118428b48d58abe118c46a462789d2189a42bc2e910ad1bb617986ec93431a9c4ef48f58d5223d24c3c6ab130d1a462ef89a08c4f1a443134857877e215a2f5c3d10bd50fae1e883ea932f1ab44cb49df87e2284a044c089186d26961e889ec8043063401048f58b9223d22f6c3d10bd9266e1c18c5891b70dd446d49878b96261a4bcc6a3177122f63728b94912f0f444ef48778706315241cc38318351cae1e6872a82d70f5c0b54759838e2b423abc3d313e11cbe1c689a485b70b6c5d64429809a0992130c69b09ed074e0d0843e82ef136c05340ff956a0d6a01dc87b01de05dc0e988e1042a00ec11a86c7084e218442481f907ae098443583b50852219c19687590332069407f877b0f121cbc41081d7127103fe3cd882301fd1cbe19686af0ef61e24418892f073624e44db86cd14aa035c515442987020d0c6218a2284c303bc0e9821510c205dc470884907ae00ec0fc80fd0d8e30f4624842b0702214c1f585eb04c217142e38879085206cc11085f585ca16ea214c3d702ce05b445d806d112d09861c080fd0d5e10a435e85150a1a13cc43888730bea21e42ef82608beb28bc2cb8b0a88531abc4118831145e1b3421488788bd7187c2a2854713be129c005828300da0eac15a818917490fae30f8b93074a2b2c13e8283001606cc1f584a68853189428a88710bbe251c39241d382ee074c01d43eb80da10a20e9c3e707c20f6c357823501de21ac433838107d6263c43c842b077e074a215c849079e21846248c3287d7067c05f83c10a8222c441787a30e9210fc0a782f704ef048c0ecc92110c105de01d80ef187a15dc13b81d902ed0db61c78c5c82ef20fc1b6886b076a05dc1f58b5b10c10fae4bc884886db21241e78bb710c2085617b87d083b31abc11a80ef078215044588c25104620bc0d081970ef620c43d18a2f0d9a10dc31882f710f220fc43087010e5a1d5c1b6886706fa21ac4978821065a30a410a81d910250df60fc838f079a2c4462f436d871e2cac1b6427784ee00ea180c053165909de1f383e107b608d441f886b10ce0e041be8873042e0ebc28581d306d9085e1c08c5918aa2b5a01dc03b10f502564b586ce8077215404a830105fa1abc0778c3d0aee214c2e98039042e00ea01cc5d30d5e16ac42482fd07b60f841f383e907d617d44358867077e10ac430803914e61af42998c3f04ed025642a80ef187a15dc429883f0ba602541d783bf076a0f04430886b1092311453a81bf0c3e219c1f385eb0a5a1cbc242c16d00da002a04ac5d3107e0bf43578b55185e24ec4cd863110ce20bc1c187a3086e10fc1ed83eb012a0da45f98a3d0406150438784848fab29f4583880086030c0443d475b8a7e185435e43018b5e21dc42a860b0b2e18b435782fd0cc62a0c4044239833231420e9c62d0c161abc49d8b0f1476208c18082ed111a20c450a86cd03a60f9c11c47558f3625aa3a7c199118d18a606a8a4089db06645374371904620bc41887a312d626da12ac32d0d5e1dec3c4883112ea0e6c36689b70a3e1eba01dc8bd087a18c40cc81a50076301c29986bc842f0bf42e987a10f6a199c3ce87e103ce1e7c3b186af117a18c401d86bd0a6629cc31480ef187a15dc28a87b70f721ec43ae87bd06e229ac268403b8ba60bf4077882f10521e8c3b387e3087a079c0cc81a50206095403e875b0076085a1b8c5d30f361e743bd87e106ba079c37a80d706620d6a01dc823105e1dec3d18767087a29b40cc81a518721c7201cc5d3105e20a401d87090fc6080c0f38371042e03543aa875b161201f401c81068077174c417882910561d9c3e387e30f6a29b412a81e70cce00e401d871d0a7e118c58486f309da13da2fac60b05fa1abc35f882f0f4610fc53e88290fc61d9c1f483e70ba6079c0818a4b04a905de3578823105e20c43d186cd136e10dc21c863102ee0c040d545ed8272277c0b345eb8d5e1af417e88bd0c62208c417882b10621e8c3da843d0cce295c5f9427787d20fac38e876907c20bf457e8afb148e166440388090bea) (q (ReplayFast.packedGroup 6 0xe443d84df00ae145c43c86a30b2e03bc470884901c221542f08381026621ac080886103f20c541eb82670686086c5114101876a03bc357805711ee1f441748823105e20a43c488310f461f1c4db8439058e08e429984eb0a3e204c5a5833502021bcc0d5c469124d04ce42a8381079e24ac209834115e9038602b86a301de23842cb8577007221ec3578217090209342e581c310d60ed4070879b0f3a22343f08825152a044c3ad8801165e14cc3d887a90dea11d44ce40e1876a172c35180ef0b2e015c53e8a8b086e29640708823165e0faa070c21709021bfc3d584750fb60ed435186af0f122234418820b0b6a26dc31982070abe04cc28f839c8117085c27c803910f6137c1ed83e107ce0fa443588670a2e21e404588550702221c50281fd15e9022e2cb86a303561abc10b848100ae0dec2e5808b02f2067c45880bf0a82208c417888d0f461c243a48a7d087e300c0a787a901c211d4083823f0b69145e23c8aa30bb62f842488499001611ac01144218e4a015a209c38116ee0f3c4958343010a2b5c4de813915960d9405b4411879e21220e1c8611092137c49a8c490c3e1d1c0e1831b014e17b4022800a87d71abc02b875b0fa90dc63578738867b209439c4301879e0f3442042dd8bf20eaa163c6af113210e421b8199034a0ba439086ff0fae05ac2af8968858728bc5ab830282d7186c30487b680e30cb41da83e10d5e2bc421c86150bdd00ee43083cd03f2219c35383e700ae0ddc36384270076238418a88491892187c1f580710bd6002c0b5806d141109562cb8aec842f21c428a805683ff31241a18c5b00e3225c03841ab877e0f040bcc861109231241f541718d4e29420a8c3bf0af100be017800a82670bbc17d8c048223165c350896c812b1a9c21b88510f36185430282548117172c3a940578d8e015c35186a711aa20fa02bc05710ce20fc01c8c3d0aee03bc0bc86af011621ac19683b502a2234c088884902660dc406681bf0d8214b429f821710c20f5c0b38123165e0e6c12a878b0f3620d404a4111822207fa0a8c08b10d60ed402b8867065a1abc41f8c3d0aee03bc0bc815103fe0b0c42a89b50c2e1f445a98af105ea0ba4629882303561e743c48170858730f441f81ff109206fc06683b50d5e15dc077803906e21b04296853f042e21845a083d718b6059c05a811a842f0ed452d8b1304aa1e6a0ffc3b5065a1abc0778039171222c40cb81a1104620bc3bd878910621e8c41089390d9a25341618a1e82a3022c43583b500ae219c41f8c3d0aee03bc0bc81ff109204cc42a89b50602085a099c32d041a25b44d0877b0ea9022e02b8867107e00e443d8c3d01de05e41ca808b11a6054443c8133109203341e781bf049a21845c5861f0bda12142a381738a8a129a0a8c83f10ce022c4698c3d01de1b1c0888849019a0f3c0df824d10c2187c2f68c5b090a17ac1f541118d5e03bc1e08b890a8222c40cb81a1104620bc414877b106221bc3d187c712da29043668b5718060cc4319872d0222037a045c395107e30f42bb80ef011616bc0998849019a0f3c0df8343067a21841df86170fa22d4c57882f505d2208c0d5877b106205ca099c6af187a15dc077803907822e242a088b1032e0684411882f105220c43d187490f8e1b34367894d058e1c8403e871d0fae1cf44018637093a17c42af84e910260cc455a8133018613dc00b8150811720fc01c887b187a15dc077887903fe212406683cf037e0d0c0f282dd08fe0cf443083bf18d2022c438885500a6236219ec5ed18b50b762cb8c1d0f0a316c4e485cb10c21f7c55441ff8d5e20fc01c887b187a03bc1e08b890a8222c40cb81a1104620bc414877b10621e8c3e386cd0d9e2d5c4a686330aa23004396811110e607fc42a830313b61e14635821798d221c20ffc96d18122902088c71d09d2044419e855c80af20fc10b8057070600e443d8c3d0d8e109c2d78b2b10e2176c0ff836916d617d421041ff870608a41158bff1819015e10b883f070630f4363842700ae21cc076898115760b8421085690a05015e43c821710d61aec41f8383007205e416e80570f0e31a44da405790d61aec16e83b5107e0e0c01c887b187a15dc077885506e21b0429680570d9e20ec3d18bfd03fd015e42a883f109206fc43c83830aee15444b58a0b0f3a015c3f089c685bb21e441f80ef00722e2445885ab0342208c414885510621f8c36686cf16ae18cc2ae85970b96118c30a85a4842f20fc1c1803910f630f40bc86c7042e104c20888af05ba16bc59588710bb62f746068c191586033c23784a1097215d450542dd907e30f40bc8217082222bc209808507060b7443985171092033460685c18a1621c228bc83f042e10442098085187a22bc16e887310f2021c35783830aee03bc01c83c11712150445885ab032e208c417882910aa20c43d187c70d9a1b3c5ab8c030c66142c3e7851710e202e460642dd8d5e0e0c076811f1826013c066847d109227fc4588551121d085e35780ef007214ac10b843d10aa093617787d0842f0e0c4c088730a56093442483cf042e08ba126c8b10b5620bc611885482f309341f3886707b61b1c41f838302f1093616e83e110d60f9c1ed8c3d0aee20fc433852b049a0efc42483cf133621dc0f2808b0f0909361ed83e110d620fc1f388670a56) (ReplayFast.packedGroup 6 0x4c0b58101040e20b2009c01302022c4c62086c48027208c41780bb0eee1bd4151801505410006289803907b600dc000837b00ca004c1b9850d0a8202fc0a3828f07b601e430986c5105e1d240a78123075a030442a897b12b901e643e891106d202bc03c83ad030e02d40a18529173e1b7203cc5fb1591004e1b98411074a004c1b481e1189501961bb8866807f01ec16885ce802702241a140018002150401b80130c2e2302009c03705de0bd40008541017e0e5401c803f020222c436280650d2e0a740b5817f02a61c443a285150e6e1f1c083801309ed00fe1628541017e208c41787090e92053c0a9817b05260a6c02e871d0e0a255c55a870b0a2a00fc08383531766267a000c037000210fc3ce882502022c4c049808d0c261f742868039087e1e743b883db08220e9413782a3054200541ca81330f6e1c643cb807900c504ce21f879d0ee20f6c20887a10f6a0f8c1f283a504de0a8c150801515c6023c3328625018321f4057c875140221ca046c50d0119024e29f861b118101e603d807907f9023628983db007221d443e8061973e004648d8872801f21f443a800f173e246a000c50d0001003e20883a7074a03dc43e8093189607845ea88668003018401b82ef058a0bd417b82e7051e00e4000851308220e541ed80fd10fa21d41d383a512ae024c0b7817f017205740598c4b000e0a1414380d3010a04ec0ad8155094e136c0538033020e1cd43e288250d821b1434b85ff098a13da000c411058a0b9c147839507b614dc299853f10fa0e9c1d2895702de05fc049800f16261ee43fe86390a2a13cc277861716261ee43d3847510ea1fd43db875d016602e409180fd17421afc34c86950022003400080d304262e4c0ad8155011a041c3998735111a1f842db85d90b4902360198c4b050a0a1c2538177010900463db8711017200fc0838733015e220c0e88c4a801f0a3c43e8093017220bc41587090eee041c28a861708220e94137808d001e0042046c411074a09bc43e803f0e1a02343dc409388220e9404581df0686219c1c088548117104404583a481132c144244061806e0b1417a82f700720f9404480650a1a144c03040658202215c30d86c480c320b41ed80650dfe0e9c1d287db0f82048c2b0820702d6145426980c10126119403084b28127024c43e40c18dfe21f41ed87db0ac220b4091820702d609bc41587b7011b1ac42cc87230c4a0232049c82307b601941d3812301760e9438e828f0de60744045c95d011902261f2803705de0b1417a82f7007214cc29f8857104620bc414882b0e121ddc286853707b6019404483a7024602ea044c6ff100a1c7429f85330a6e0f6c03283a50f6e05ac13786b10116145427780930b321c8c31d86ab0e520d3c08380890023004415240938e3a2ad437988ab0b3a041c1aa8728811b2e7c36d408b818213c45848ab50b3a1ca439186ab0c7501961ca83cf0116212c4238133108900de1ed81ff017e150401b837306ee0dec430820b079a150401c86c5074a09f428685130a2a21f4433887310aa21d443888530ace28146238ad7143900de1ed81ff00ca1e7401b82c5087d019605f8092806f0e540ff8541017e0f6c01c80930f3a10fc0328037105e1d240a7815302f602344ab403780720f6c0ff80bf072a144c28680930f3a10fc03287350a2a1504458892d0d8a1a5434b86b1042e0bec17e895702a205ec0bf83cd029e041c1d287410e8a091c11f803704de02bc3e381c3095a13da10bc5410d8a040405f839507b6218449086150246053c3a287c709ee1be43d887950e1e0ff403c817f020e004e009803e812715043a18277029d01961f2839503fe150405f809305f61c8439e8217105e20a43a487c7029e054c432806509ed024e0ff8541017e0f6c4308093041720bc3a4820b029d024e0ff88b10d621a5c34a85410d8a0f9428685130072182c2a086c507b602fc1818151012602341e6892102a618541d281230e821d1413780bb0e6e1f1c08384f706a6168c23481c2842f040459788c70a7e1854362420b82462482103c6b30a6618320d5cc49035507fe1ed851302f1070e080892d03b6220a0bcc17910e906ae18081ab08562184424831315960ce430f8b93074a002c40b828300860abc25d84a683570c044308bf710910546431885d10be216c099c6e3123504c629f861082031acc54440ef866609cc49c40e187022bd2064c0c916da244c2f64095871e178404a40d98bc21a2204ac05311fd022e43483cf108501c61c1898080af086c005403980ae00e401dc51310e900e601c887b042e137c02b842109f2022c070886706ee2384424807110aa0254430803b03f20f5c43584c101b221e423c8b2712a2129a06cc32d076a215401c887b10c20c5410b85e100ae0ddc47086a70d5e165c06c879b0f3a24043bd8789104a2a54299853f14d204c206cc32d076a015c1bb86af129a10e452c81a505860c0c41d82c10f220e6204ac6a700ae0ddc01c86af077e054447b87d105d206640d28239104620bc41486ff10621e8c3e388050d9a0b1c24e853309d618dc2cb8813065e2ad458481aa80e3015c433837711c21a9c01c86af01fa1b1c2138235049a0e4c077886b076a313c06c875b10022cbc04a853305d60bec3a7807081df212443083d703fd0386045821709f2))) (q (ReplayFast.packedGroup 6 0x7ac04e42778c1617442d2424d8fc220944b8424780a6177c13441458a520512014c029097a11ba11fc0e70a0908e62058070842f14f40cf41ff83fe271a10ac45b08a6071c20142138d760e6c49c8125024e260a105c47302a107fe30b8b4c83a7180c4088543118e20640e941f396de1df20f8c619054e12bc2d641e18d7629fa0e1c59708c217544c5896083671ad445641ab874e0aa41d641a782760592031c91f00c61b740c583a6834b2b54361419f8c260f0c36241998d62181435e4187874a023436d417f89c61a220bec28b03c505e62008b8682e70fd41cd817d0d9d041e40884370872065c40c410187a206c413e8b9c81ff0fcc1cc82cb0d9903c625084a50c450326063811681170bcc04540c1843607ca057c5dd1365027630b8964812708845f1408987ba2a0202fc1c917e2017a022c37f06d1010e35a886a807f0f744d788951855000601c800110f900ee44f80690109005632285dd0b75003e50e86208003109c00083af07820efc4248861076a21ac0078c4501fa005454e8c5b019200ea007c345082a003a00ac001078221241da886b077e218462283af03f206ac20b891f00d20c4c40d83a302ca06cc01d40118ada140a002c04303f600c2000c03910fa00ec2868577000a004443d885300ca0dcc1bd885516ca000401c887317be159c0438015007e105443586b50e721454414882b10e21f8c3da88df00a2140c623887906ca165c2e389170b4a21840608463144e264433384d1033218bc4c9403f80fe21cc43d8b65042a02bc21e888701e218940228651147207f425285fb007e21ac35a8aaf05ce0224060403f8ff60e941e78142802b159c002806506e60dec42a8b6517be004443d891b0db2105443586b50e7220ac3da803f0c4a21ec42a83730b5e171c3288503132217ec078836512322182008c005007601941b9837b0a1a215400a801110e6159c2818365137a1eea008c6e300210016002872480c7021448f8b1c800b00ec2b38005007f03fc43c4005807e21ec0318853000a00042cb85c7168e16940f2846909e61b1441787a3087210dc5de819f05ee0bb442a884910c213b41c083d70ea20d0c0f881d11445018e00087e90fc61e8c4148106807f00ec00286e31236105459186490c4a159c5478bd3000221e44358bcf0b2e021c272803f1092067c05f8515188e13fc28185930b1621c4238836306ca239c04e8097137a21542e5806301260bbc0bc89c681271a4c2a0886b0d6a218462d81010bfe185404941018a821ad436187c9105e20a423184690e921f8c0f386f680c7172c2a080bf033e1ad42cb800100c616c425387f30fda14643d18749104a10d40a981950d860bac2588af8807f06cc01f81730b21001601d8567000a03fe4f087ba800b00142b3800110a6219c43c887b0b8e1aac2cb850301aa03d421c843717d2066411c8101104620a43bd87e301fe11a42d240f58f361e743bd882506b61a6439c4005807600145e98b230c4a159c000886710f221544c387f30f0618a4281400580762c8c32480fd0dc6246c2b385150a0621c40c684df0bc2252404280f50d1601440028b51158505ee30588c082f322143f4417783aa0e62049c2b904de0a341cc81d10f1a1e3c3f1870702261bda031c6b50a8202fc0cf8001094212e44eb84930bc211c442a842d0fe61fb43d18749104a10d40ca80930d860bac094860500c505760c2841e82b7014424a4015883a00520aac5cd1065032609c8897019105464b68ac11459053e20a83688267165c4cb4131913a1afa083c439086e0664080c13102022062060c86105ee2e7a049c19f017e053a046c5fb05be1942045c5d303d6093a044c067057101ee29c814e80f3223c2d24063894e12a446340618b96271c0f58b830fd100fe0d985470b21005637186dd0db615ac5e64001807221f4000886b07ba0f6c43586b5076a00e443380151092067c05f8a930a8220bc3d1874902a6143402c803b10e615dc0308063015e195c45c885503f210f41c08b6517be194418985f70bf60ae200ac03b10ce21ac35a83b500f21c941eb8577007213e448d801500c21b8c17e88530d7e22fc01f40798d6a0ed401c872500c721842bb84f9015e0184312861305ee1afc41587b50cc601142e98854808b10f42e38878807f13e405786250cc6174c00ac855002a00de0788214802b21543c283810686034444340138a52233a007c3a5050628345658b9314ba002c4338c5b094e01b43a3851510e201143d940018a260f6c00083bf078205e2000c3db0002067c00781a702f1003e0008431034e06940cc819f0072003c009850d072a255c16482d107b621d443e80610c2600dc0808b1302621ee43db87bd0e3200543b888090cc6175c01f403790561ed44178777054600dc33186650bae12ac26880150e321f0201bc06110e9003e0008431034e06940cc819f0072004c07e83db051e003c309839512ae0b2403c8101162604c43dc86f10f7a1c4c00a8771101200da00ac2a305420054031407985920b44309882f10561ddc3da82a30542199400a84ab00c61c543de80378a2a00fa009c3db000210c41f1850d0072067c0d381a5033213b411c86ff0e421f5c2b080370c260a3c20883a7074a048c137801303a225740604037851e104443e83a7074a022c091826f03a2) (q (ReplayFast.packedGroup 6 0x1c6430c84528e33186438c4077814e1a2c26180768b7716ec09e80848e6f030c23482610225094e201845683db07b412940f581ea175a39ac6170d891cce30c8aaa8cb3131c32c8aee8e5b138456247238bc2137c24d405f939603b402f88e48bbb031c07285dc879f0f3c4df471588060e92365c5650b791b262de849d0ae114d636585510b15084e0dc85690b2505ce1dc8880811f163c25b8592802f20c43c483b90d5e183c0f582f30ba62a945568b9917822a7c0f381f10b5a2ac434e869b011e295400b817315f62b8c10987150a6a1b24291471f819e048238cc9cf039a050a38ac1270252220a389c38b08a611540dc88e28e2311ec1bb454d89721532386c3b5065a0f741bac3750eca2ef2385c2bf056e025c4814709819a25fa383ca3f155d128625084a50c4113c621689d2855f0e34278418587fe0f341bf82af08a606144ca47058372073404246f18ac6162a377c4df09311bae27285928c7f178431f46d38d161b4c34246e992921a220d5c30508321b840c581aa8dcf03b41c381cb023e1b8e02789cf1301194635a81fe8ae714a42b9402389be0fac21686370ca2165424c89d1004518de30c81cd037218da367c1cd0646115a35cc4d90b291a860e689ce8d2f080c02244078106209a14fc407053d1a4e34e83510b691a4622a845b08122652346c5670b79199e2b384fe8ccb2de44e7821f0089195627081cd0b25194621684908c9f035427e464b8d12097c1f04647843a09a2322c58f0146162a31fc4df0d1518ee2b389fe8c73159c36c4637810a251421486888c67072c2ca41078782041a317c3b701dd04463558110851b1ad414640ff8d7603fa0b9c6bb02e50a960f482a4821f0e440874407870e101a0c2c185160517961c885e483c31a9c0f042c38d4e0b0a0a1c3850285017e040805e8c531a8c43e45778aee1baa0e7c577039d15262bb85488c4715dc37744e78aee139a2b9c5770ae515c62bb85708a9715dc2a545938b2621d22c6c58d10e9163e2c788748b17162c43a45958b2a21d20e4c1c910e907360e68874836f06dc43a41b9837221d22b1c56310e915162a288748b13162443a41cb839621d22c2c58510e9161e2c3887489cb139443a45818b0221d2270c4e110e9137e26f88748aff15fc43a457b8af621d22b4c56910e9160e2c188748ad715ac43a45658aca21d22b3c56710e915f62be887489b3136443a45478a8e21d230dc6e310e906fe0df88748c331ba443a46118dce21d20e2c1c510e916ae216838082e30fc40b844f1879216aa26ac4d509e1178e1c68a4e88e720bc3b3847286cf0c641c686e50bc5043e5f8821f021e0d9a13bc46109ee1a6c13b460d86220f4c4494609885a2b9a301c38b08b517ee07289108beb01345e445f18bc22ce215cc973057117be0fa821d07ea2c922f6c21d002917ae10e824683670cb40d945e5838e31822f1c8bd08a6071c48544b18d7212744a284b08bbf0b545e345dd87061d644e7836a8bb70d8c36d45d988c217542d687e70fc61f2c4148b1b09ed07560ea80028baf0dd45de45cf86f224122e6c1eb1441101e20385c3836a25122dfc42d047d16f61b186d881df03bc10945bb88060e9a203c29f08a6101c5f845b9939e116214fc38714990a6614f82990cc516de1c8844906de238a2d8c221010916be22a82d50306028404245ab855e08540da89948b47002413f861f184d084e1db821282b71784271815a8a0b2c34282459d8aa21b422c8c3c710d5003e2d7800e853b16bc14e408d8b5e0232057c0af10f1024e0498878830f16bc0c34247848e21e200ac01510f115e65e2887882e305c443c456d92a621e21bec37d10f115865b88878845f16bc117453f954e21e2298cb3710f1145e46188788a0f2af443c44f197a221e2276cbf510f1136e5eb887889a71a4443c44c597b221e2086c10d10f113065c58878897b141c43c44b3916e21e2108c21110f112c63d68878895f251c43c44ad964e21e2255c97710f112a647d8878893b2c8443c447f957e21e223ecaa310f111e6543887888eb2a1443c4473948621e2232c81f10f110f64f38878887326e443c443191f221e2113c22710f108ae11588788443088443c421d843a21e2114c22910f110b623c88788853191c43c44218c9e21e2209c64b10f10ff631f88788447088c43c43f58bba21e21f9c5df10f10fae2ed887887d316bc45142318b5e08c21f3c5af0ca108ce2d7823287c7170c43c43e18b7a21e21c9c5bb10f10e062df887886ef16e443c43638c8a21e21aac5af08fd0d4e2d78654869f16bc2f243038b5e178a0a2c5af08f902ce059814485ff1f9439c42c18d6a0b0217dc4cf05db0bfc33342d18a6e23c2166c053072209b2157c45b08aa0c5c20141b187960b240e081b108060aba164c45508b6055e1918402820306c4080827d02ae0aea163c6b30a621af2162c613114d0b0e35d88ca85830ee45dd40bb824e02ea0cec19d02a50abe1878452855304941cd42a58b36081413981da8287116c22a840911c5003e50288e312f6283c4af83a513ea050c009828909422f2c00782be8547031c4ec429d870600240728a3706d50a6e1c4821b08522f22149c38901ca2f9c5e4428d873622cc35f428b952e09e2143c3c707490a163b387a3086e093c12b8175059a024204ec8250fc2) (ReplayFast.packedGroup 6 0x1aec1f88905116a1b4228ec5370d79146e18c8860898b0f2443044b5906e20a435383f1136e1af42a8852d0b1d11ce3cd879d0ef62094616442187a206bc0348bae86eb14f4262433d86ea175c34c833d0f39107620e83688193126425a849701460322180c2fd0ba6182c20b830103d62adc1df842108e61b12180c86104fa0e941d78301098b068c46040798932126c238842d08ba28b42cb80788953174c20b86db0c4a1084247c7eb130d0b5e324868905ae1b6a0bcc3c902f1122637983f6887b115422d89f3031a0b5c042442f8b2e1184231862684470fc411144098aa62b7a0d4c19b03521c7215cc64105722a3a1ecc11b170204721e6c4890bcd0ec600788668713154406a84bc8517072c09041d78a52062c2b840ff865a078407f89390be6075c1454321831615ca15cc6db032215c2149c3630dc109762a8858c843f0cc43bc421b928a115a0fdc029093506965ee89ca82c7186422a816308a5060e2d7845282fb060c0424163837225120a1c6190c7d03ce30d843c81df0fcc2b640e18c36176a052c98112de1bbc3b2401787720dc4411882f10521ddc3f1801680b7017402d8097865a03ba03bc3db07e216442284037806e0e6c28e8521034900de3c687890e52208c28d86c2801f215405280f302c605f410f82b910fa0c84382800f03ca07e412d825d03fa00dc42a800f03f221840b1817d043e0c84382838501e60ebc1dc8292806f0e140fd8b0f08b2050c43d89cf07aa139403b400f82c621540be8321057221f410d8203014a001441f850d10e6003c4358389006e1c6414d887a806f0e241c2850d10e6199403f887d07a60f544308849152620a43f1829b0c2e21ec4c480e110e1003e42a8163070a19940be821f01e602941ff83c7169e00dc2288785012e003a1c4c3af0776312c4d542b982c6215420580f3070a05f410f82b9064300145df43138e4a20fa15cc6110e0a116214dcb3f06e10a4e22883ff10d5088e5b982c083f7184430c887d161e21ea0bec005107e21540b18385085e058c42a838501e6001441f8265008a14544e7805110e103ce002883f029e02940028855107e05f443e88e3070a299420480f3031e21cc36e850f0c2105f618f887b070a0b9c5ac4163800a056e0a7883e814b001441f80a5029f000443640a590aa053c0528870829f088c1f98045070a10244e788e31375029600280578a2a20fa002c85500ae21ec002822307ea053a002c85500ae21ec00288710bc2053c10f811509f20d54087886d007221f41c488fd01c22524042878503fa138c0ad80e516a21b4c1b5400590aa001402b851110f6043c436803910fa0e245cf80a4829f043c436803910fa0e244508bc88183178434e40a597920c84272816280af2154087886d007221f45e4804d10721e140028855021e21b401c887d022a13e41c480c116ca015c0528223048e2ba423d817d0015029608a84f906aa2184087886d00ae21ac1d8803910fa2f24026838903f6053c14d80a50926117417f414f80ae043c436803910fa0e240058bff05260f641a14057821e21b401c887d071217ec02b814e82fb136c0be40c190aa043c436803910fa03045e441fb90e2195c181860f162e23d2060c855021e21b4060800510c2183c17b8047095217141118007021e21b401c887d022a13e41c48bff0686053c1d784c510d61ad43128aae8183215400282b9018207ea15cc1c910aa07ee02383890e3d032601681208183171c2cb810f10da011c003886105ee195c01c887d071206ec04b8bff00620d0c1ec862308ba2da4563400590aa043c436803910fa2f2400281c90a120452002c0c1021e21b401c887d071200140728bc9009a0322060c10f10da00e443e83890bea0302002c00b091e002c0fd8047021e21b401c887d07122f2448b8313149e00141e682b8891f043c436803910fa2f241c4831300ce2d7c2a7848f00090306004821b01811dc62bc836307d611ec1f1476586ca0b840428bdd0ec91d661c18c108ddf0e0c47e836f807221f20b1c1c9009a029c090836f02c6165234ec0530ddd030e37a80c3111117960948125118d0e7634e869507350e5e1cb8699073904563b8887307121d640768c13022a23ac2f2477190e60e240678c128eb31d6443980ed0712047c029804d12de087c1118085032205144ff47658392047a3acc97d10e50ae623684a3097601ac15c42ff8b8e165c30586b505fe1692002c0cf000903065e48b6b14220304005400580ce00122f2c839001517760e481208b73011c5ae45b7804e1f621b7ca070b29043e11a810f0bba1e12185c5970b9228c2087c389021e0c2c08f836f021e16dc1c4804d04be16e2220c053023d0c2e1b7821f0b6e0c2a1b7c5b7021e050c1c4875911c611041b7430b81d20d944ac8084821f0c2c08745b78b6e086c10f8bff17e20e242f2894f023516de1c485b704ca01344e789068ebb186443d475b8a4a15c23acc38904ca043c02685b88eab07240db80848ea71b6436e841d123e0b940ae4701839213842c9468185ea0ba438040c587a20314565891f082e10640dd89a48adb08742d5444383620f2c2b6847b09be1a04344844317211d460c489448e9f137c2ca474789be1a023a2c391063e11423a1c38d17690c2e1858bf0879f14b41e7473d8c4a0f8238cc385063e))))) (q (q (q (ReplayFast.packedGroup 6 0x184a26ec6110396137239fc0ef0b7e002a067c0cf008e048239ec8250fc22aa430b8afe85470e0c15140a5870602921e2c3c50f261eda39dc3bf0139121630f8be5137e1212399c60b0e721f945e145c3807e219a126c1eb0c2e0f0c12642c9864607044f98456842b100c0e682c883f70b8422c4157878e07ec0ab821483f711542e1821483531ad4098828d0e7606a2053c1fb014d1cc62b5820e8e57013c38084990ace0d522f9c5f304d50ae625282b8805b00b4572442f88d210ba393c1a30a7a226c615470b89f6026415e417b85fa05ea14dc2370535137626e886082e305c443040ff81fe218209ac13510c1108621088608b7316e443041ab83562182062c0c510c10abe1578860830b061443044078e162182147c28f080d1c8652788608bc7178c43045a38b462182182c30510c11a46348886086cf0d9c430460d8c1a218238fc9fb10c11306260886082f305e443040f1851e03c238cc28f111501d614780748e132dfc430436d86da218204ac09510c1121624288608e07316c43046d396822182368c9a510c11ade45288608c3f187c430469f8eae218234eca0d10c1050614781408d272aac430468d94f22182332c80d10c118ce4ca88608c3b280c4304613901e21822fdc28f12b90c2618488608beb23fc43045a191ba21822cfc8e910c101a6034886080cf019c43042b185622182156c2ad10c10aae155886086370c6c4304307860e2182141c28310c10a06140886085670acc430406d80da218213fc27f10c10c46188886084030a3c1004325851e0c92193c28f064d0ca6147832885130a3c14442bd857a218215dc2bb10c101be037886080d701ac43042b7856e218215fc2bf10c1154e30e886083ef07dc4304315862a21820fcc1f910c10c5e18b886087a30f4443043d787ae2182287c96d1482035450d8692845f0ffc11744fb8e5621821bec37d10c113ae5bd8b4484fb09f4430430384ca099c0298302856b0ad443042978d6e29ea14ac3b90d6a0cb4106896d0efa1e043c588250e060e643618297052a093a058c11f0162048226ec38d153512c61c6845a87a70f4c430447383960e34221c73310c10ff601c883c879f0bcc56d43c9885a13fa1d0c4df07d618da1c3c4dd10c10d4630d868c86630fac257416b8e6205aa18cc3c10a7a11cc61542438786027210dc4e3009e126a107c4df0ae506b6390874d03590826438838710e506c637284b082e30c641e4845682b3137c31b823b0a4a164a080c3f10da100ee01d85d310f617d443e803910da056443085d510e21714106820302e20e345558bf108520e4a07fc9c1001502b601187248077174c43d85f510fa00e4436815910c20c642ea88710b8a08341018619007613041e480ff015a14640d884a708a2100c03587f9177d03fe43e803910da186418c844b10fa00e443680ff043502b62fa887d0ba621ec01c886d0c32080c10685c50d4e1754438815910c200ec08083c90d5e0c6410481b100ee11441fe84030c0a1854056808714522e5a0d8c87d007221b41c6821a826b1cac1e48c5b057e0adc09a800b04fa0d0c0378067088e129c042813f124104d662d872b057e009400541018a6e1862056c835104a056443085f510fa00e4436803b07920e542e9887b0d5e186418c86a7040a17fc2cf85a10c0a18543db8793015a1c9c1988883001a1cac005813510920f146248101079e200209ac8350f8a14f410740ff87920e3407f8450815b17d443e85d30baa056401d859f007221b443d80ad10761e0c430861906321a9c121869f06b6144c41f838d00ee03fe0bc8bf0815b20d435786a7041a0d4439380d510e213ec2188872807717d443e803910da174c43d86af0c32056443085d510e21a9c12185c5041a0814104820310d60cb41f880ff007614b41fe859f0c0a185409a87af0f6e078439f876f107620d413c87830f221c9c1d0892f015a2a6209ac32d0d4e154c161883509d61c9a07fc3f10d4e26bc1dd88230f1220c407f403b807221b41e9886b0c320c641068203109216ac4398a35107e1cbc06681bd0e120e4c2558c5b0566059c214813500750566101820d0b8a17d443e85d510e2174c43d8159036200e443686190b5630520d8c87d007221b40d8883f0b5621cc284823b89be18ca0d8c50d036105c62d5831282b3175443885d310f617d412185c5041a08ec424887d007221b41ea820302e20f6c1f8886b02b218641d38137128a1d0c10dc83f0a1e06c62d5887282b300e443683d5074e056409b821a82e3185c29686a707fa06c40b8886a87fb1abc01c886d0c321af4411883117521b344398625085a0f820d8c6af0a5a00e443686a703620e3441f83fd0d7a143c4118873106210b439e86cc87fb15142a38023094e0ff4221417187721a6441186af02e108ee29685f510fa090411d861310d60fc41db86170bf61a62309c6650c251a6635786170d8519962fa887d007221b40a385d310f6152c30c46138bea21f42ea88710ba621ec2e2820d040600e443683c7028e16ac439854b09be18dc164838d0a1a20fa2fdc823105e1e243bb805b054d17d610685c50406174c2bc887a891f174c24745f3919a08ca2d7c613058a22fc36245738eaa164a1c3c0ed070e1d2c532805f009e273a2b6c32d07e224e22a7c91f0dc114a6270858c8a43) (ReplayFast.packedGroup 6 0x21242a080b90706001402f804f042a11cc43e801d10f6214c1b88823105220c43e387e304ee156c43886e710e6291452a80ed021a11fc1ed8087136e0a5c2ae40ed86e220a43f18b5905362d1a027c05f038e21ac03a80cd17fe07dc07488490a820e0c326886d10fa1bbc112808701da2a4c00285cb07062ffc11281c90102033442481d10172208c414888d0f8e1f8c39b810b04060494240804f034a2b341aa872d09ed049643881450a1618ec439410b81720e0c4b78abb10e60d5408584e90a1613dc396887081db1ad42a081d101720014114810d02d6078c1ed887b10a609bc2e982fd0e722abc41188290f121f1c3f18399072e1cdc2ad833502520494315405f80ea2ffc1c1805f0a6203b460a405f80ea06c41c181d3042a18a4284805f10e508561e9838311fa299c2058633021211420e9c0050b9601d40668bff01d206c424081c710d621242a081d101720e0c326886d10fa1bbc0d182d1044a1424411882f1052021c439888d0e921f1c3f1896f0e6e080c37b8acd08c613da0e3c52b082a0ffc3b740e99092001411a8383075e0f041dd886d10d608bc07441b18a2221c20b5c531045203b43b8407582d60e0c03a864d10fa141c0d88509026a17020b6c16d109101d61c183d3068601d4381416b800a08d41c1816b07a60d0c14e870282d7001411a8383053a1c0c369834310920ebc42c854110d61ad40d8816b10521b020d8c383182d05ae2e084f906aa1aa43f787e30706001411a864d10fa0a7438186d3109215041a183af10da1bbc2e585970a1204d40428225083a002c1018acf009216cc5cf860b05fa055e32c8998826b013c2ee40f38d5a0cb439440ad876a0b4201dc4bf0a9100a601487f1003a1714056803b085a16fc24b8049001500ee3f885c5046a007401480ad0436055c01d85bd003a1fc41b185c5046a00a4056821b02ae00ec2a7886b0cae1b1c5cf86e510da05641c18506807721cc32b86c7026a00ec21386c901e6137c2b5830905ae0c920abc01d06c61714257887302ae1424365415790e6055c00e415990ce307c01f40ad86c6195c36380ad02b205ac5cf8509095e21ca0b5c3630d962fbc60a415986c6051c2a684a7095a1194439848702ae0ae42ed868911ce16520abc6570d8e04d62848b9e815b195c36384bb08d6002c26a85bf182a2e7a03ac0e50eb100a600e87f1005200ee0d8886c80531fc400e836308f2307c01485c5095e21cc2bc822710ce00ec2ff861700ea0c2428487950e6101d607984fb007e21aa01dc01d06c611e460f85410b8a12bc43986c5105e1e8c01d82e70a1203ca01dc42706ea1e6c21b4029803a0ebc1e083c310da0d9c3f8401d8b8a21f41b785d510da174c2e5887b015a20fc00e8849071a00a43ca8539007621ac074807507863054260851b0b7e0cc4335813480eb219c35386af0d8214244118873106212ca01dc5d310f600a43ca801d109202b441f85cb0baa21f44d78509104621cc3bd8831171e219c01d82c307122cf2014c36f10da02b441f838d003a21242e9887b0b96175443e85c50a82037c43583bb005210b443985090742137c221823b02b2164c0f586170d32074c4eb882f02de063c17387490eee046c1508a25017209c413981ad111100a61b7886d0ba621ec056883f01be21ac2e585d50b8a01d4433847f09c6071c02783230ff200a424a40df871a055a03ac03b003a212443e836f10da174c43d80ad107e15041c683bb07e201d434981eb0c2e1a64411882f0ef61e243bb882100b6092c1534075803a212443e85d506de21b42e585d310f602b441f83bb071a17141d08bf1135a142403a882f01be0f4a03ac30f08a610a417083e0803b0dbc43683d5015a20fc11a85d310f6172c1b7886d0baa171400e87950a1205ac397401d842a02b441f836f10da06f42e9887b053e0b2403a801d071a116c3a8845480eb146c258401d837a0e34066843d02ca007403a4215815a20fc1b7886d046a174c43d85cb0baa17141e5838d0e5e0854108c50902d721cc21682110a7d008e30c8022815b144c2e9887b0b960dbc43685d50c3202b206fc32d07e21abc353803b0f061e443bb882106be016c59883790492092c09480ab024a0a9c0b580de85b31abc31286a705ca0b642288077075e1b3448686be8f5313141d24321818e039c4ed8321016d158e2b185928f4f1b0c4a589048f430dfc30c8a710d42058a1dcc3b910d517562ea887087b3039c1ec479f87822122371c3c704290f461c683c708a906fe1e881bf090909e61cc839b04f204a4371479b8c9a21f41ed80e08f2b195c30c864d173d1e4e10e81e282fb0da41b5822b02f91e3e3aa8bea8f1715a44aa46438e0a161c32147878396278a3c0c46308d21f4a303c5990c0e169a2f2c399166209c42f247798a8a151c253423984721dbe326887c8473020411c857d123e2aca326c03910d908e6326854e80bf08e402f47578a6e1b12112c085044a10723a6c61b0b2503ce26f80f28e971b2c43e46e3893e1db202fc6e300bd19760df88488ab3275408d42918522156432e4543809a02c432f41d38b2a2e142c941078f3e20a45f4854303a60f9408347438d1a2dd239ac777187507160e28848842b186410a81628c270efc39a40e9878e0ffc5be890908fe21dc115822901d20e940e389f50512)) (q (ReplayFast.packedGroup 6 0x21ac469837310f6003617e800c802b10b4249400d90a6259a001c00510ce004443d800d002a0ebc1eb83d310b22124436886b07ba0cb438686b50c160bfc5b18739051a006441181270f1205dc0014015801a004443d800510ce0054063834310a607940fc8b4910aa1f7c3f487e3041a22343b38829168a236c43e886d09ba0074021851c802b1c840028867001a1aac008887b0e06002c369834303a2212405c88530a82171c2cb80750d8a208c414888d0f8e1f8c2ad8b4704ee169400c8627036621ac13f85a30d3a00540f183ab094a04fc2508b3307ce108c27d81ab046101d61e083bb10da21ac00ac0750b460c4425084fa801b00545ff8011000a219c00683af06861c8442981f90e06024c43583bb076a2124436809501ba179c29f83d908f5037626e887d037a0d0c2df81350236271440e808502ce059416c8779055a0acc2fe40958a2221c42df8c1481270ebc1a18703003a013e326886d10fa0f04092401d86861c0c0f2801110a621ec15781790b762fc403f831708a21b44202884910fa15dc2a086af026a1af44c28870801b00545ff801110f60014433800d07a61a7c2f1834310aa002c42981e5003a21ac15781790b762fc418b8451080a21f42bb86af026a10cc438401d8d6a02a42e987330e7210cc347869b0b361664411882910e21e243e687e30b7e0d742d688730dfa1e043d58477003a048c28f864f016d0076196839d073e0fb450c400d802a2ffc008800510ce1934436887d10a6007442a836d03f20df4424886b065a0f74006828d0016048c05b80e701c621cc0498305010a142c026887107e609b200ec01110da193443e887b000a219c61082fd0ba6259c43588590686079438180a9018a21242a0810702f61d8c3f181970342093c1ae8716801b001443383dd0d6a0034008801517fe21ec5498823105e1e243d189230732175c0938855003a21c40ea8432803b011c1f985b916520c1200ac1f70da62124008801510d60eec35a800510ce0cb443d88530a821b0c411882f0f121e8c00e83d310da013c070839910aa09bc3c9401d83ee1b4c4248011002a21ac1dd86b50a82214c36188290fc61f1c41787a310f600144338343017209dc438801d10da03842f58854803b07dc1a180b9003a1b4c4248011002a21ac1dd86b50a82214c36188290f8e21ec3f1827710e2208c3c48007000a219c04a850910e610b421884ff021203ac228845b16661b5421240958da6072c26e845110fa27cc2b6826f0b3d00760fb86d31092004400a886b07761ad42a088530d8620a43e3887b0fc609dc438882b0f6a20bc3d188230f121dec0e8800510ce0b9c00e81e30406087442a85d306ba0254070886d09ba21f406e8ab081c3013c2eb40dd85ce0014433863309ba1e2c43e8873167a15b4523863101ba286204ac87102b2142443688730c6603ac218401d83ee1b4c4248011002a21ac1dd86b50a82214c361882b0f6a20a43f188230f120014433832d03a221ec137828112e615b41cc839f048e21f41ee812710aa21b42e9835d09ba1bd44a08aa0802b07dc003800910b209fc07f82270b460eac09f84a10e160212008c00510ce00440fb86d31092005443683d308e60d9c28d887d0d4e007404a886b01be13ec33a866b06ee14244398511085a21c204ac6af135e1424288882310e621c441883eb096500761e9836710fa1abc239800510ce1a9c2a081f703a2165c2888871012a215400e820d00ea21ac19683bb135e204c4118829111a1f8c0898acc80eb09fc0bc823103c50056008803910fa005442a809500ea17b2027c3db07ba21ac42c869c802b00e443e801103ee1b4c42483c1084e005405c8009000a08d4610804f10b209fc61383ab074a04fc1ed8b3303c60c2411882b502160164393404f884e308401c887d10ce21ac19683dd0d6a170c3ca804f00bf017c0884015802207dc3698849000a219c1a183d310b21934436886b10fa0cb41ee80e110aa318c074816b002a017e0a884e908e2017a070c09501c217b200ac86b0d6a21b443383dd065a308408880e8802300145ff8015012a2154086864d10da318c43e8011026a047443981890f2a219c19f8063030202ba0c4c00517fe005408e8873021a0254631886d10aa219c369834310922164074818190d60cb41ee86b509d2044208ec0150022137c5ff81350f2a0434326887d0ace1d4c3a64011821a193443e886d002a025442a8bff000a05ac1a185090e0621cc073811b047e047400880b703022f74246848b17360c24324868482d70f5c42c884902b221aa092c0c5109104361e9847306ce178c005832118290056438801510da1444239401590e22ffc0028867084e005442a8c63021a0514092884902d621ac42c834303ca0c2c0e187df111a120c516416b807221f4433832d07ba0564105805e824b00e443e800510ce1b4c0f28703061603143ef8a1710d5043601c887d000a043442486d30e06031428880ae821b00e443e80e910b21444085c4c106c61e5403186cb070e129a074c86b02b202be01c887d0f2a109c0274015807221f45ff831501c2005405783f5044211ec2fa85b9009a002c04280e70ade02dc0c4829281c300e443e807590e2051428886671745017e3338872809f03841a8849d15ba1dc2002c1c710d601d40668bff01d2) (q (ReplayFast.packedGroup 6 0x74e0208ba310e10746271867f11da02120bfc3eb02fd05a60348168839f0fac3a341c7827a03ac11641c381d605aa0e0c0eb030506fe09c8708819701240658120827f04fc0c083e3008211ea06cc94901b1051e0a381ce81a7051c06941bd828e152a039c14700e505960b2884882d305a4424416782ce21220ddc3d7109106d62a38848835f1514424406980d221220b0c161109101b603688488197032c42440d181a221220d5c1c1109106a60dd8848834f06f442441a587aa2122066c0cd109104ee09d884882bf057c4244137826e212209cc13910910676363857683371b1c212418b8d8e0d4a0c4c6c70ca5061e363857483071b8443e41818db221f20bbc6dd10f905ae36d887c82b31b7c43e41518ad621f20a1c61110f904fe209887c827b105c43e4131883221f2092c40f10f90476206887c8233106c43e41138ade21f2088c40510f90436205887c82171b5443e41098c9221f2083c64110f903fe1b1887c81eb1b5c43e40eb882a21f2074c6e510f903861db85e481bb1ad425a4097876e025a067c65b0cb100de359803680b70edc02d40c987820dd2062c6a30a4102be1fa864a80eb0ecc03a40ad8ba60b12054c5d3079d029e1b0876481430ccc152401d83f2007204ac38f019d024e18f81428113239c203406580ca21b203cc2590bbd01d61ef82a880df159443e406b86fe01140c1836a80cf21543c289aa80c71e5411d405f80a6235c16688e3036a31b2027c61b10f9010e56a86be8083159c43e403f863e18643c3403b8c321b3a018c32d00b60674317401d87a60c4415a401990e603bc21683f317fe014c1c784d31652032439f85b115ed004e0f5859b04e60ccc0f381db04820a82006c2ef0e761e7457540058032000c1c6864d10fa00344358859006221ec5cd8005173e018c2b281c909ca1d32002c019006221ec5cd8013001a21ac42c85ff00060e34326887d10da234c1b9800510ce0074335893d07b6105c48f83191092312403481af034d00760378063007618944c387ed0fc220944c486c510e20f0400e403b80fe020449e8bef0db20f6c3ad831908422122018c00311a6004c2e5800d10d601bc1c6864d10fa216400c85ff10da0e3c1b9800510ce195c17e84a1069e123c31280310a22188c1808871030e1b641ed8419123e15c418c8bdd00f2212426b8549084100c6006886b10b2000c46980130b96010c1c6864d10fa006432b84a10b462ffc43685ff000a219c17e848f0c4a0e3c1a7806f06e600ec01881d9074a1b8413e82b10ad6160c2b3808910e62f742e0403190da172c35585ff0c9a21f41ed8417123e1b5419e8755009e0f04005884900da01040df816500ea00c425f85850efa1fb423680a70a1e2eaa01dc657030e18e448f88730a1621c4270872a80270064001838d0c9a00ec01f8043002500fe43e887b173e1b2c5cd40138076000c1c6864d10fa0034435806f10b200642ff886d071e234c1b9800510ce195c17e85d30942168c5ff803f10920f0408386c502f61f8c417882b0342065c0f3835d0f461ed421b8be90cc60f6c38e862503b21b8437980a9002500fe326887d018a06fc005877900da17dc38f8239123e08b402084db07260f34018403b80060e34326887d001a21ac42c80190bfe21b44698373000a219c01f804f07822124624861f001601b402f887b0942188c17e84a9035e00ec242405f86c62e6c49e813b082e06bc0b2403f90da01bc2ff864d10fa1b1441787a300be1acc358806710f600fc0d8406785fa174c29d84c915a5017e03785ff10da1b1441787a30c9a21f42888871007e21ec31182fd0ba61c1c2eb403f86c62e6c49e83db123e30ac00ec6b71091003600c85ff00060e34326887d10da234c1b9800510ce0e5419683dd001a0ed435a801d10f62e6c28c80af02d602b401f8095104621244b38131051a1c0c3bd8789019a0bac0c9819b02460e640d4816504de02ac0368357123a002a00cc003071a193443e886d11a60dcc0028867003221640b5886b001a0074057887a8033000c19c8018801b195c00640298b9600a42ea40438672000a00cc003071a193443e838f11a6006402f804304fa019c15f806b0636027c43d85d310a60284049406b923e01ac0ec409397fe01bc173827d00060e34326887d10da0e3c1b9800500ea1e7404981d901120c6c035408980de01d4404864d10fa21ec331862501121b6a049c3db074610dc0b2879e80df14dc037408990f6193443e862300de01d440486630c4a1b842b3881d023101d63f088250d8a2c04027845d0062002a037c52d0a8206fc424406b86560214031818b0ce61b82033c00500060e3c1c6864d10fa010c16d828304fa017c5ff88d310ce01d40ec8067010a04f409f800b00de129a033c06700d61e6433240758c9a21f402182ab050621b41b983db123e101c1d1806700d2026c035800b1092129c05b804f01aa039c43986ad00ea1dc407a887a80eb21f418c833d173e15942c94043874a0af402182b680bf09fc34e84fb057a010e04c891e8033000c1c6864d10fa21b44698373000a219c4358019003b02243be882507ba0cb435a80ad00bd0066001838d0c9a21f44368373000a00641b1886710d60f7419680af015a144441188710ef60cc421c887304061ab41ac401980060e34436800510ce) (ReplayFast.packedGroup 6 0x12fc25385f70f2a14b443586b5006e137c05581ff07d61a240c0816b07260b540a8841f014e056a055c03709be004404d80a3097e129c2fb879510aa03640418151041e056a01bc5ff0a5a00445cd809b10da0efc35a86c310521f8c417876710461e243bd80a3097e129c2fb85e90f2a00ac43880f110aa003c12588670b92165c3fb86ab065a0f7449185a503d207bc01b835b0156117c44140f1877e07fc2ea81eb05de093c101813e80230044051c64d013701840b140118a4a004412340618c3200ac25f80110136028c0578855023e219c10680f11736279403081c5034a0fe2078c5ff0a5a149429381af01e205640ec86af036d058630c857f04821c12051c011015e026c08f82450145047e25f80470f4203c411d40a38a5a17fc00880af023e215437183db0c32026c05184730a360964016811d0d5e20fc433886b0b9e0eec0f940a38dc60044057809b0056028a08fc3db088a05840888161002218641bf80af013600ac25f80a30aa6047c25340a38a5a028a0b0c38d06fe004405784df0136186401585ff0d46058442a856310ce20fc5cd820d112227ac4e3863505e21f7c3f4877b0ece0d641ab81ed065e267a051c0a310cd058e105838d044e11cc1c68619097e0c7c117802c8137186425f8163013619e40c784a513ca00b41c6820a831f058c25f89c308e6082a0b1c619002212fc26f83eb0d12146c01180f113ca06940de409b802218640dd816306fe063c25f809b072506ee30c851b02c6113425f80f113ca19fc4a282130379058e30c8011097e06ec34486370a36251407889e5034a058c0c885928377186425f867f0b0e00b41178692831f186400884bf07160c7c016868913ca161c25289c30d2500462fb84bf094e19ac0c7866d0cd2149400886370b250046008818f071619ac42a837f10ce06bc29385250cda00ac2ff852d0b26113c222870502120b7c35783a9036f21ac1dd87a6831f056c33685f70cd612fc253864d0a4a04242b940118bee12fc4e1801080cb00140ad404787a61e82008c011008e09640ad404785ca042432683d302c500ae25f8373044a08e401586690cd617dc337866d008e099c17189c304b201943aa818f045a03320c7c02b06e619a43378225097e17dc023826705c608e4335866d138609640328755068608b40dd4047938607e2015c047005612fc4e18004823f14940c04047805608e41128373097e019430c831f008e1c142c3868903a2270c170860c808f270c221402b847208941b984bf094a00ac0328619063e2794016c1c5034a116a015c4bf094a08c425f8225094a08e4016802b0cea19dc02385930c9a074a063c04117450136092811d010900ae11284a5097e00ac023c23b007d00ae3ca802b0af619340c0402b844a011c01585f90d1225241b98593031e046c08f80c704be098c0f1800a805b0dcc2f080af00ca013401640af8bc2137c30c88d0805b014c4fe802d0e4500ae2528239044a12fc01580af012a0192057c23100c900ae01586790cea129425f80af13ca0712057c373047e116a015c007005608e41128373015e186418f868916c2161c0fd8232815f08e411280af00cb019441f40af80ca02bc0278095008f06dc02340af87fa0254026c1b70b12011e2c386e8805708e4112837307ea011c30c867b0cfa013c2c4806507fa088401580af009a16dc136422180a627f401681d4815f01941fe83730ac200ac005804d0161011e12484a5044a0fd411c8373097e092c057867f0b0e139426f802b0476116a015c56106e601941fe82210016011c090802b04d908861b980c70236038c073808508f608841f040af87ea0dcc344831f061a252403283fd0eaa164c0c785690882047c23d80ae84970fd40c0816b0af606443744249897e092411284bf13860c541fa83730496099c110864d04b31c14221424b83f20892124c04f0e96129a123c04f030109060848158847f12fc252823b93ca069211cc225046a003a118c9e50cb908b61168592844f1864113422f81e22792112c22506e612fc296879510aa08bc436864d18c61bbc00283bf01e2129c11885f70cba03340b580eb023221ac042811b0d6a04d41b281ff027d08c625f89e4845f1e541128373044f089c010422d8a4a2792010c1cb034a058c22d830f00422512113c4bf13ca03c40024225844a20fc42a837b06f221b443387a101e20f4a112c4bf13ca20fc10ac85506f60de4436886703ef06943d041d589be0fac24d41d18bc2270c34f89b10b4106f60b081630c32071422d831f061e251418980218322083c0668021068505861c68312814721ac14a88548077020403f819b0075026e34481d503ee149404d84df0b0e13940518457066e1162051c40305c2066c0c685030e21026e0fb85270d1206f40d2816109ce026c05181650676116a0b0c1bd034a219c29286890d06075416d817f03a203c40b041d18406100c170819b03a206341c684bd10d621cc352883e82c306f40d2845708a6058419c82b483ef1a240fb822d05c227942a481a50b0e115a0fbc689044e0ddc0fb854909be161c272847b010a27940d28457031a140a105c05710e1075607480ff03aa076c4fb8689030214940fbc5490af5076e07f80e903b5075607f80e903aa27dc0edc945024a05aa0eac3eb01fe03a40c085250a92)))) (q (q (ReplayFast.packedGroup 6 0x21ec429852d0d8620a43e387e304ed01060358151006e000c0a18041008a072c41f4041800600dc020815100de0134045c1cd107e0e442a1406f828604340e8804591c611641c8883e806f022c0018855008a00dc30b814300de21ac088817700d7010439240378116215402280fd0006050c1e9806b10ce0de401b886b065a01bc2ff88530a36082c26f868b0d0e0fac3128109130e1c143f984570f062732037c6b5077602fc07e8541028614343618873105201043e387e300de21ec10584df0caa164c2c5804d02c101be4398041028609dc0378870806f0f4c0a18111014e1c1401b40458a82000c0a18427002220fc0f586170786072c1c680291346024443586b50d8607fc411882f10521e243a487770f8e1f8c51287370c0e16b4231846101c221c41ed80a110ce011423f822917fe04d2050c0a107de2a841f681ad0dea02f4444409182220f42045c0030286024441f87bb01161c92048c1a5019a0e340db408b8082050c037c655009a05da01bc457030e18ca008c005107d000e436808b00ca00dc020800309f204544368867071e0044438801900a61aac04880c110f62e7c056806e818315042cb83bf0c2e0bdc2e3819f1332208c4178829105622343d187e30f6a16944c884630c4a033c0c1847107b616d421d8915032e298a048c65d019a27f2008c4f9022a010424080c110f62e7c056801102ee024408480ff01ca107a060c04108c20efc30b89db05ee174406c8145018103661ed82f715ae0efc0838541033e20bc41487a30f8e1f8c21d8277032602e406c410795ae197406680d9812a1e3c599800a81832abc34a8ac6806f000c11a800f0006041c43d8b9f174621c426f8037018203641aa80fe820f21b41df861700060bdc1c7887310ce13a408385410c26142c411882f105221c43e6888d0f461f8c02981190216064c3aa843b07b6052c2e289330305052e309882b0f6a26440a2c6250305042e029887310ce1ab432b861713fa02c40858bff0cbe2b5c041832904ca09b4101821d0b8a24fc2cb81571675046602986ad0aa2054408581930b02230421d834b09fa11c424c84930b8a09541f9410b80a62b8422041078cba03344fe85c081e310441a1816702722b5a072c14501e102b60e486ea814b137c0e3863e80df01bc048c041002205fc0bb406f808200440bb82e502ba107c0c68440809f03344278342806708d432e80cd109e27f2001c00310a900360f5824f0ebe1d843bd87e117622aa2001c86d000220fc436800d00660dcc61080030dde0ef4027887b173e01bc02080a513fe05145c7406f8a823084439850b10e2137c048806f015a041c08480ff094e1d545ee83550d7212e424940ad89be30841b98003038621ac35a81ff07d6073c3448393044a0b543aa874e809f21b4006803306e6000c30785d3077a0bbc0f58541049a16bc40489910c2620bc41487770fc6289415081f1153e17340aa82cb09a21e9431e403390da0034019804f10f602b4002403390da00342a083c1000a07ac17780ad10f600a4126810b0ec221cc1278257040600cc08c8871014a0394106886682331504002824d0ec21e74056887b0c2e0bbc0f583c108c217643b980b90296303c21a886712c61e6a085c00503d615041268761049e095c10180330a1621c407281ff041a1ad4433886b0706074a072c0ff07d6075425581cf0976270a056c61705de07ac2a083c10ba605ec0cf873d0342065c41788290ec220243bb87e3049e07c42e68a6281471754438846104c216a2048c20f0212024201bc0830379003642a886d001a31340ac886d001a0dcc32e80cd18c61bbc6078873015a1e5401b874f0b8100de3ca865d035e06d4253810702d6060401b857b010a048404f80a2815b0334607887310da21ec2e9873b101202b426387610cba0bbc0f580e50a5a04842ca858d0066042c546825081cb1974285861310e220a406581350fc6046c04289c701ca04642764159801a027643680051899024608c81588057209401586c4801b00340ad408b800220fa015c8250fc22c0435e819908c61acc35a83c4801b00144368855005603f4006879505de07ac1df865d09be16540d781b5000e129c08381cf138e172c04587e8805703f4002886d10aa003417781eb0c2e0334438802b10ce303c5d1402b8f2a26a407f802a81171e8c142843e801b0bbc0f583bf0c2e21ec2e9809d001a1e743b08809087e022c12b866302ea0b3c04841d381d60da20bfc2e502620212055c0e902fe02aa0e8c10d070a269c38241c7800e162a0dec151041d06ee09b88e2827f1a44350813e836f072c2ac828a8147028c2ca418f81d20e340d281a708aa116c0928944830f05440bb406b821a01aa0b1c4c300e504fe2298455060e1c1208fc1cd063903d61c18ae9054608ac5ee40a7827a029a013c2bb056e009c03940ab809a02aa078c1510a01031e43d85d110e102ae07f80e902d5029e13e83a48147001c2c986870a4a061c07a409787e2025c23380e081370fc40704037823205aa008c0410301001e25f87950022129c2fb80a3000e21c4015c0c70301001e26f8795097e004425385f7014600dc0e18867013621b45cd802b0bfe06040a880d910aa2b6426f83eb0d1205ac1c982d5038e0c94003809f08de075201bc0111736026c43683bf0146) (q (ReplayFast.packedGroup 6 0xa442a8215007e008c189403f83d6000c26f80490c32185c44889a90c4a0b9c34380070b2900a630c838b063e00b2010c049107e000c1c68619007e008442a802903d6037c1dc886b00021abc30b85410d3207fc4d18823105e20a43c487770fc6289454f85ad08ba1184022887110ce0fac10d847e807f000c0268871007e069430c80df07720e340e580010c2e150434c88290fc626242f7805d9746013e5ff811b012a039c005404d80c6018404940498c9a0002020c8310ef60b0c1c4892e8007000c5df403d88b6114c0d58402800721ec000803910da000c35783c3007a0ec44338029155a1a3c2888509041100f60018001007221b4020803c808b025c00040418786000429e86af0d8220a43f18617005207ac2d6845d0c0e268c4178777144a07fc41187890a221424231887110e6026c1f584af085a21ac248867101bd00f6000803910da215400183c3007a142400c81b0807b0c7c30b838d0a122d9c43988710bc2014c2f888cd0f0a2ffc5f64003800200e4436838d034a069c06683430c2e1abc00188550a3a144441488710fc6271c1f58210800700043578617071a08d4087831f0e8a0ec403b851d0a22208c43888310bc2014c2ab8049003100060008513000500060008010802729dc18b8633060e04dc2dd804102c90006022804d05e6174c30781eb002600042138003009e0f0c29e82170486268c4cc8823105e20a43b088090996133c26487890eee1f8c05482a1054e2f0c30081e70596017434a869b0c7a1ffc3fe88050e1e1da43dc879704f604a4289839b0a4600f42aa825704a20d241fd404f80062efc0268003008a004c2e980010a6e1cf4404808b0a2221c40d28657046a0e340d380cd06861c640278065021a017a032c45103060a3c0eb875b02cd017e092811d17ba03ec08b404f885a0f8c06581dd0015013643d80130002000c07f81b103b602aa022c003177e215400180130a2221c41f980530002109c001850910e610b449b805e8027000c0098bbe8087109c0d2804e8027000c0d880430b8e183c000838d0026000c42a81eb05e62d243f188291016085c1638173034e069406688c910d605bc088828708a20b4c5ee81208087004c02180010006215443d80e901be21ac1db853d0ca1010e000818f10f5004e021887b0b8e183c001800100260e44087859710ce1aac10b8823105222343f18b470b4a07940f4842f036621ac0888287078e02341f483a70606060c471811303ad010e00080530722043c18f85e100920004074831f0722114c19f85f08027014c1c881a7019a0482000c86d000606c40ad8065009a0bdc001860f00020ef40d18013046a0ec402280c9104620bc414882b111a1e8c3f187b508760d1c1a683e500ea183c2cb85c71692169446481e9085e1acc021404d8006019400986170002011441787490f46208c3c4853d046a0ec443d85e100a6068c026806b10d601c403ac509003101c643d8053071e2c5411a800f10f61784029838f0be209ac2f9804915ae0fa40408083075a051c05a811680d70ef435a8931065a0f741cc892300ea0ba417a8273024e030c340404d8a7a08d400783b1071e0ef40d180b917fe01ec0fa88cd024609a4173821d07d224c421d88f310d5012649485f28003056c001806500260004436823507620334469887b0a6e0124208886b0a2221c402985e1009a24c4173826d15ae14245f68872809b234c0c98120809314dc30988230ef608d41d880cd11a60efc30b887b06862b5c024886b07ba0cb41468511024621c405b80530bc2035407380e310e62524356826b04060d7a024c23511a603341a18ad703ea050409c83a7075604c409e8289010a128c0d4854901e100060098235076221b4000883f10da019417b8003002608d446980cd0092104443585370a2224c4438819313f90126032886d002608d446980cd077e0bdc3078003068607940fe81f5009221ac1ee832d0a6e1ad414689310eea048c0c9805902c901261a181e500161d5c09c882f0e6a0eaa022c53d07821b12020c06d0015004e0a78855008221b40088013107e000c29b8613077e064c177882f0f46011421d404198420132009c041001e01ac020886d013a0dcc41f80030a6e184c41587b50c2e20a43f1895b011607ac1df82ef105e1ddc150826f0dde01c443581b101ea004c43d847917fe002c0248120802707ac1df861705de14dc309882f0eee0a84138827510521f8c411801312b620ac3da882d0ba60d744a180a90c7a1ffc3fe88050dea294c37f812f0aaa081a038c0eb03820eb403881d68117189407f80a910f501ae020800f009b0104436800300220bbc29b8613107e20bc3d18aeb008b0f6c0388c14808321b4632886d10aa000c433853700220bbc0f586170c260efc4b380c9105e1e8c3bb8aeb05420f6c137886b08220e9201bc06902d202cc0b64003806e000c020814302ed00de01b800307b60444092804d11c60114043886b046a0ec40a1838b023e0ebc03583d300df185c19686b5017e15043618823105e20b43c480bb0e920e641cd819504e609d4138888901c21c740a484630de607bc08186fa808b000c0268037046a003c41f8045011501ae0a1802c808b000c01b8041009a050c3808871024a238c3c383af0722044443586b5023a1e3c05686450172) (ReplayFast.packedGroup 6 0xd416e81d90c42100425f8705006500be0088023107e00a405f80010d4e1504357803910da000c018875d0a1a1af44398823105e20a444688310e921f1c3f1897904ee00bc438842d006a0764019857d09fd00d6000888d12f20d1445d843080670f6c20189b709c20972018c011004620fc0148001007221b400184c50062146c10584df00321a1c34587ed0b8a0fac3f085970b4e079415b827d0506062a018c0bf00021a9c2a086af007221b400184c510f6143435e8873104620bc414888d10621d243e387e312f209dc438802f006213c44f284b7011e084c2a8863313d226da018c4c50b1e16542b484e10c66094a017c001007221b400184c5032606e43828633080209f40ec82bb024601640a6402980021a9c357803910da000c2ff860b10a61d7428d86e30a2a21c426f80190d0e1fbc3128837005200bc0b8859307b61672017c51b098a1c14222864304fa27bc30e84a68053000401c886d0c161d7435785348047004400fc3450a820004357803910da000c2628855107e0c4405f838b02f21b8c00a870510f6143435e807710e6208c41488310f8e1f8c5178277008a21c2008c86b0776150401480010d7600e4436800300220f4c011850d0d861454439882310e2009c433804706fe21ec09f80ed08fa005c381844b0892273c1a184e101a6007c46240278ef6000c00880010b9e0102011c003000200e443683d310d600a42ff860b0c0a1854429875d0a361e8401d886700461e343f780190415008e00180110776000401c886d07a61e84433802f0f8614344398541017e1d040ca87df065a0fc428d875d0d7615b41cd826f02520adc01386f903ca13643eb80a30d0e157c0118625018900be196800107e21a9c35d80030ef61e244ba8821040a09e2014c3bb0a82000435d803910da000c008885503f20f4c1d88311002a1b0c28a882310e21dec3c488210ada080c13785a1003a0adc025805102c50056000803910da000c2ff860b0eba0052010c37300022d1411e8b588037000410184eb0439006626f86870d1618944c383ea802f1a340e6817c802b07e4188838b07a61834044845a801b2efc004c0050007002443880030cae031c000803910da183c3578511001a08d437681eb05e6173400b85e708661f7c3f1886b075e0f0c41888291016071453986bd058a02a4523852d0a66131c266862515f61ee40b7825d002a219c1bf8b7d07fe11d411584511896021404c816c802b1a9c1fb89b6801b000c004887100021abc288803910da183c42a83b1001a00541e185410a2a142c49d8433003220fc4398823105207940e5804f0f121f1c3f1821d04ee078c05c826f068615b42c8401590aa00340048871000200e443680570a22071442a804303ea0172004c0010d5e000c00483c30e7220ac3da88290fc620bc3bb88230902183c00a81eb05e6174c00b8aa5144a0d740f380a9054207c4303863104f61dac3b686f50f7e01f424f812d0a5e134200ac00900021abc00183c30e72208c418803910da21541d8800f0d4e003400a801907e6008441f850d10e603bc216801b10d60f1c01483db005e238c2b484bd095e22ec2fd83a8805f00e443683c707b61c4c03b858309fd00a635786cd0c4a12ba00dc0bf0a820004357800307861ce4417874910461e2441483f1006201bc02d81ef08d200d400d402187e6072c02980950162002c56b86468033000435386af00061ce441188310b2e2d8c51d8a2f043e07a40f782f9091100561d8885500021abc001800907861ce428480210a26006441f400d800200e41c5886c8013000401c886d005207140018657034a00cc11a86ed002e21ac01e803f0012219c5be83ff121208a4115845118960c9c04c809f068613840b28719005e005407b4009800200e44368029006608d4001801710d600f401f883f0e4a0d1401e8003000200cc00b886b0ba60bcc3768235007221b40d28029007e20fc1bc800d001100fe0d281c5019a032c09a83430402077c38a403d80060004019801710d6174c17986ed007221b40d28373071a0dfc41f8867001a1c94004c42d0a0a0f8c00481390bf60eaa006c23504060b6c4ee800c8067000401c886d034a00a40e280030cae21541d8800f00660e2c41f803d07e600fc43580450092019c09c80b701f20e9a024cc4b068208742b0821915720622022c3f3085a18242d5834304b624da01fc0010d4e000c35782c107e2208c3bd88310d9a18941c984af040621cc06d8b3c807b000401c886d0716069400186af044621ac01e8831145e0f6c03b81bb074d00f600185c7000218b430787df100e208c5a48299127500a6001865700020674357803910da183c28e8823105220ac41887e30f6a00a40f585d3058a005c5e082fb0152181c264886b0c6228a44db83db177e069c1e84029800200e443681a50006183c357851d104620c432b819d10aa0ec4007838b00420fcc2848873085a03bc62589ab070212bc03c8625007a0784435402180021a9c41587b510521f8c4118831111a000c357860f0c5a165c2e38b49149221fc331866108120a42001c87b00421eec00184df0092186401080fd00021abc30b80290786150418986c30046084c41186a303fe25144188855076202941c580af0aa21b8c312810110d500a60018049004203f40fb81c510ce))) (q (ReplayFast.packedGroup 5 0x164261802502a601cc0c9808100fe066c228400b800e21540018009000a003c0fc8001007221b434f83d306220ec43578373038a10ac01680d1189601dc228886b0eba006c59985a104ce066c03f818d0322015428183f310e6165c51984e901e620da003c0010d5e002441f800506e600e4436800306f2219c1e9804710f6214c2e980070a8202fc011850d0d7a21ac4398823105e20a41dd888d0e921f1c3f180210e6e079c2ad8017139e021c08286f6800f0014004883f06f2219c000803910da000c0058019002500160018005000200e443680070006004443380270017002c0c240278022219c1d88007004e004e435883f00021abc01c886d038a000c53b804706fe21ec429813f0ba61af4015882910121f8c014851510e2004c2be850d079221ca013c01110ce0ec400380198a5a21ac41f8001007221b40e2800314ee011c1bf887b10a600643ef8807004e00a62e980010c5a2d2433182e7046e11441ed84ea8033000c000803910da011c43d852d10d620fc00c802780261eea00cc831111a00045198b4507b61a5a009c37f038a29dc00c8517002500661bf81c514ee005c4e780370a51004e625816d02ce01a44e7874280230004003803910da000c00980110017071453b8c49001606d40d784a7050606fc3d48703088e0d0a008c86b065a000401c886d00261864429875d107e1abc00885d30a2a21c42868873004e1f7c41181e706ba1af4539853309e613bc27a8a910df2220c3eb80d7125e1df43bf871b106e04ac2af82c2802321ac196800107e200e443680130eba0d1441f86af000e07140018a7710aa0c4434f838b03f2034462584511666006c0cd85a104ce01fc0c6819100aa140c1f9801110e5004e000803910da001c0e2800314ee0064624800b036a06bc25382830b4606fc38480130e06057c15a400b82da059c03681390276168c0054019907e000401c886d000e0714001886b005e00645cd820b09be158c392401990d600a4000803910da000c28d820b09be006434587f307d61e0c482402f805220fc00086af10a6082c2868873004e00bc41188a8805f21ec10580290ba60004429832d07e21a9c41f803910da001c0e280270fbe201c2ca80dd06ba131c3bf82ed124900a6000803910da001c0e2800314ee21541888602802313a40994007800e00444338023800200e443683ff107e150400184c5030a0dfc3ae8b7d0a1a080c4398b43002d001e41f80230022000401c886d000600a401780310c32001c5cd820b09be1bc41894031907e02fc00086a70a821abc01c886d0006131443d850d0d7a21cc411882910621f1c3f1827710e2) (q (ReplayFast.packedGroup 1 0x240028373000200e443680030d5e001c1d88855001e0c441e980150d3e07e405c800b003e150443583bb0d86208c41787890e9215b4137801d056e) (ReplayFast.packedGroup 0 0x1a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2262228 : (runProg 6 (evenMask 217) (s2262228,get4 s2262228 0) p2262228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h60 h64 h90 h122
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u42 := (R (R (R Z4137 u60 60) u106 106) u124 124)
  have u50 := (R (R (R Z4155 u60 60) u114 114) u124 124)
  have u62 := (R (R (R Z4165 u60 60) u124 124) u126 126)
  have good : Claims4 f s2262228 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z913 u114 114),Z1581,(R u50 Z2754 50)⟩,⟨(R u71 Z321 71),Z1056,Z1818,Z2906⟩,⟨(R u44 Z559 44),Z1202,(R (R Z2218 u105 105) u108 108),Z3332⟩,⟨(R u71 Z733 71),(R u90 Z1422 90),Z2470,Z3577⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,Z950,Z1603,(R (R Z2800 u114 114) u126 126)⟩,⟨(R u71 Z368 71),Z1098,(R u101 Z1891 101),(R (R u57 Z2929 57) u58 58)⟩,⟨(R Z598 u108 108),Z1227,(R u37 Z2294 37),Z3386⟩,⟨Z772,Z1473,(R u50 Z2553 50),Z3617⟩⟩,⟨⟨⟨Z178,Z3961,Z178,Z178⟩,Z977,Z1634,Z2834⟩,⟨(R u42 Z455 42),(R u7 Z1132 7),(R u101 Z1940 101),(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩,⟨Z644,(R u122 (R u90 Z1334 90) 122),(R u62 (R u42 Z2348 42) 62),Z3451⟩,⟨Z798,(R u62 Z1516 62),(R Z2645 u123 123),Z3696⟩⟩,⟨⟨⟨Z266,(R (R Z4014 u60 60) u124 124),Z266,Z266⟩,Z1004,(R u50 (R u42 Z1726 42) 50),(R Z2880 u64 64)⟩,⟨(R Z519 u3 3),(R u71 Z1172 71),Z2055,(R (R Z3263 u123 123) u125 125)⟩,⟨Z693,Z1372,(R Z2407 u39 39),Z3509⟩,⟨(R u65 Z849 65),Z1557,Z2692,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3827,(R u65 Z31 65),(R u65 Z31 65)⟩,Z922,Z1585,(R u62 Z2762 62)⟩,⟨(R u7 Z335 7),(R Z1072 u69 69),Z1847,Z2910⟩,⟨Z573,Z1212,(R u44 (R u42 Z2224 42) 44),Z3339⟩,⟨(R u71 Z745 71),Z1428,Z2477,Z3589⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R u65 Z68 65),(R u65 Z68 65)⟩,Z958,Z1607,Z2808⟩,⟨Z387,Z1104,Z1905,(R u57 Z3013 57)⟩,⟨Z609,Z1232,(R u101 Z2317 101),Z3403⟩,⟨Z778,(R Z1497 u125 125),(R (R u50 Z2565 50) u58 58),Z3645⟩⟩,⟨⟨⟨Z182,(R (R Z3977 u60 60) u124 124),Z182,Z182⟩,Z985,Z1641,Z2841⟩,⟨(R u90 Z472 90),(R u7 Z1143 7),Z2025,Z3231⟩,⟨Z654,Z1346,(R (R Z2376 u106 106) u126 126),Z3458⟩,⟨Z802,Z1528,(R u50 Z2650 50),Z3712⟩⟩,⟨⟨⟨Z287,Z4057,Z287,Z287⟩,Z1020,(R u50 (R u42 Z1732 42) 50),Z2886⟩,⟨Z525,Z1184,(R u57 (R u42 Z2067 42) 57),Z3310⟩,⟨Z702,(R (R Z1389 u89 89) u123 123),Z2415,Z3519⟩,⟨(R u50 Z871 50),Z1562,Z2700,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3832,(R u1 Z38 1),(R u1 Z38 1)⟩,Z935,Z1590,(R u62 Z2767 62)⟩,⟨(R u7 Z339 7),Z1077,(R Z1865 u108 108),(R u57 Z2921 57)⟩,⟨Z578,Z1219,(R u44 (R u42 Z2234 42) 44),Z3359⟩,⟨(R u71 Z751 71),Z1437,Z2485,Z3596⟩⟩,⟨⟨⟨Z87,Z3880,Z87,Z87⟩,(R Z968 u67 67),Z1614,Z2815⟩,⟨(R u65 Z415 65),Z1112,(R u37 Z1915 37),(R u62 (R u57 Z3110 57) 62)⟩,⟨(R Z621 u5 5),(R u57 Z1251 57),(R u62 Z2332 62),Z3430⟩,⟨Z787,Z1502,Z2615,Z3665⟩⟩,⟨⟨⟨Z186,Z3994,Z186,Z186⟩,Z993,Z1653,(R Z2855 u103 103)⟩,⟨(R u90 Z483 90),(R u7 Z1149 7),(R Z2033 u39 39),Z3237⟩,⟨Z677,Z1355,Z2382,Z3491⟩,⟨Z811,Z1534,(R u50 Z2659 50),Z3733⟩⟩,⟨⟨⟨Z293,(R (R Z4111 u60 60) u124 124),Z293,Z293⟩,Z1025,Z1765,Z2893⟩,⟨Z535,Z1194,(R u42 Z2124 42),Z3318⟩,⟨(R u7 Z707 7),(R (R Z1393 u89 89) u123 123),(R Z2430 u103 103),Z3528⟩,⟨(R Z885 u26 26),Z1566,(R u37 Z2712 37),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3841,(R u1 Z45 1),(R u1 Z45 1)⟩,Z944,Z1595,(R u50 Z2772 50)⟩,⟨(R u71 Z363 71),Z1087,(R Z1869 u108 108),(R u57 Z2925 57)⟩,⟨(R Z594 u108 108),Z1223,Z2276,Z3380⟩,⟨Z764,Z1469,(R u57 (R u50 Z2493 50) 57),Z3613⟩⟩,⟨⟨⟨Z158,Z3884,Z158,Z158⟩,Z972,(R Z1629 u64 64),(R Z2830 u39 39)⟩,⟨Z440,Z1125,(R u101 Z1936 101),(R u57 Z3117 57)⟩,⟨Z631,(R u122 (R u90 Z1329 90) 122),(R u42 Z2342 42),Z3439⟩,⟨Z794,(R u62 Z1509 62),(R (R Z2641 u113 113) u123 123),Z3677⟩⟩,⟨⟨⟨Z247,Z4000,Z247,Z247⟩,Z997,Z1657,Z2862⟩,⟨Z499,(R u71 Z1165 71),Z2051,(R (R Z3258 u123 123) u125 125)⟩,⟨Z682,Z1363,Z2392,Z3503⟩,⟨(R u1 Z827 1),(R Z1550 u126 126),(R Z2672 u60 60),Z3756⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4159 u60 60) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1046 u5 5),Z1799,Z2898⟩,⟨(R Z544 u67 67),Z1198,Z2170,Z3324⟩,⟨(R u7 Z716 7),Z1402,(R u44 Z2442 44),Z3545⟩,⟨(R u90 Z901 90),Z1572,(R u101 Z2736 101),Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3824,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z917,Z1582,(R u62 Z2755 62)⟩,⟨(R u71 Z330 71),Z1058,(R u44 Z1827 44),Z2907⟩,⟨(R u44 Z564 44),Z1205,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3335⟩,⟨(R u71 Z736 71),(R u90 Z1423 90),Z2471,Z3579⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R u65 Z65 65),(R u65 Z65 65)⟩,Z952,Z1604,(R (R Z2804 u114 114) u126 126)⟩,⟨(R u71 Z369 71),Z1100,(R u101 Z1892 101),(R u57 Z3010 57)⟩,⟨Z599,Z1228,Z2299,Z3388⟩,⟨Z774,Z1487,(R u50 Z2560 50),Z3619⟩⟩,⟨⟨⟨Z179,Z3972,Z179,Z179⟩,Z979,Z1637,Z2836⟩,⟨(R u42 Z458 42),(R u7 Z1135 7),(R u101 Z1941 101),(R u62 (R Z3183 u58 58) 62)⟩,⟨(R Z647 u69 69),(R u90 (R Z1335 u89 89) 90),(R u62 Z2349 62),Z3452⟩,⟨Z799,(R u62 Z1520 62),(R (R Z2646 u113 113) u123 123),Z3707⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4016,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1008,(R u50 (R u42 Z1729 42) 50),(R Z2881 u64 64)⟩,⟨Z520,(R u71 Z1174 71),Z2056,Z3298⟩,⟨Z696,Z1373,Z2409,Z3510⟩,⟨(R (R Z859 u89 89) u113 113),Z1558,(R (R Z2694 u114 114) u124 124),Z3778⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3828,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z924,Z1586,(R u62 (R u50 Z2764 50) 62)⟩,⟨(R u7 Z336 7),(R Z1073 u69 69),Z1851,Z2911⟩,⟨Z574,Z1213,(R u44 (R u42 Z2225 42) 44),Z3351⟩,⟨(R u71 Z746 71),(R u90 Z1431 90),(R Z2482 u108 108),Z3591⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R u65 Z69 65),(R u65 Z69 65)⟩,Z961,Z1609,Z2810⟩,⟨(R u1 Z398 1),Z1105,(R u37 Z1909 37),(R u57 Z3014 57)⟩,⟨Z611,Z1233,(R (R Z2325 u105 105) u125 125),Z3424⟩,⟨Z780,(R (R Z1498 u89 89) u125 125),(R (R u50 Z2566 50) u58 58),Z3651⟩⟩,⟨⟨⟨Z183,Z3979,Z183,Z183⟩,Z988,Z1642,Z2843⟩,⟨Z477,(R u7 Z1145 7),Z2028,(R Z3232 u64 64)⟩,⟨Z663,Z1347,(R (R Z2378 u106 106) u126 126),Z3469⟩,⟨Z803,Z1529,(R u50 Z2651 50),Z3713⟩⟩,⟨⟨⟨Z289,(R (R Z4062 u60 60) u124 124),Z289,Z289⟩,Z1021,Z1751,Z2887⟩,⟨Z526,Z1187,(R u57 (R u42 Z2070 42) 57),(R (R Z3311 u124 124) u126 126)⟩,⟨Z703,(R (R Z1390 u89 89) u123 123),Z2418,Z3521⟩,⟨(R u50 Z877 50),Z1563,(R u37 Z2703 37),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3833,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z938 u3 3),Z1591,(R u62 Z2768 62)⟩,⟨(R u7 Z340 7),Z1079,(R Z1866 u108 108),(R u57 Z2922 57)⟩,⟨Z580,Z1220,(R u44 (R u42 Z2236 42) 44),Z3372⟩,⟨Z758,(R Z1445 u124 124),(R Z2486 u108 108),Z3604⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,(R Z969 u67 67),Z1617,Z2817⟩,⟨(R u65 Z418 65),Z1121,Z1931,(R u62 (R u57 Z3111 57) 62)⟩,⟨(R Z625 u5 5),(R u57 Z1253 57),(R u62 (R u42 Z2335 42) 62),Z3432⟩,⟨Z788,Z1503,Z2616,Z3666⟩⟩,⟨⟨⟨Z187,Z3995,Z187,Z187⟩,Z994,Z1654,(R Z2856 u103 103)⟩,⟨(R Z488 u106 106),(R u71 Z1158 71),(R Z2036 u39 39),Z3246⟩,⟨Z678,Z1358,Z2385,Z3495⟩,⟨(R u1 Z814 1),(R u90 Z1537 90),(R u50 Z2660 50),Z3739⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z4144 u60 60) u124 124),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1028,Z1773,Z2894⟩,⟨Z538,Z1195,(R u44 (R u42 Z2128 42) 44),Z3319⟩,⟨(R u7 Z710 7),Z1394,(R Z2432 u103 103),Z3530⟩,⟨Z891,Z1568,(R u37 Z2716 37),Z3792⟩⟩⟩,⟨⟨⟨⟨Z61,Z3854,Z61,Z61⟩,Z945,Z1597,(R u62 Z2773 62)⟩,⟨(R u71 Z364 71),Z1088,(R Z1870 u108 108),(R u57 Z2926 57)⟩,⟨(R Z595 u108 108),Z1224,(R u37 Z2281 37),Z3382⟩,⟨Z768,Z1470,(R u57 (R u50 Z2497 50) 57),Z3614⟩⟩,⟨⟨⟨Z161,Z3886,Z161,Z161⟩,Z974,(R Z1630 u64 64),(R Z2831 u39 39)⟩,⟨(R u42 Z444 42),Z1126,(R u101 Z1937 101),(R u57 Z3118 57)⟩,⟨Z635,(R u122 (R u90 Z1330 90) 122),(R u62 Z2343 62),Z3443⟩,⟨Z795,(R u62 Z1510 62),(R (R Z2642 u113 113) u123 123),Z3689⟩⟩,⟨⟨⟨Z261,Z4009,Z261,Z261⟩,Z999,Z1658,Z2865⟩,⟨Z503,(R u71 Z1167 71),Z2052,(R (R Z3259 u123 123) u125 125)⟩,⟨Z683,Z1364,Z2394,Z3505⟩,⟨Z833,Z1553,Z2679,Z3757⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4162 u60 60) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1049 u5 5),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2899⟩,⟨(R Z545 u67 67),Z1199,(R u44 Z2174 44),Z3325⟩,⟨(R u7 Z719 7),Z1411,Z2463,Z3572⟩,⟨Z902,Z1578,(R u101 Z2742 101),Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3825,(R u65 Z21 65),(R u65 Z21 65)⟩,Z919,Z1583,(R u62 (R u50 Z2758 50) 62)⟩,⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1060,(R u44 Z1836 44),Z2908⟩,⟨(R u44 Z565 44),Z1209,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3336⟩,⟨(R u71 Z739 71),Z1425,Z2475,Z3585⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R u65 Z66 65),(R u65 Z66 65)⟩,Z954,Z1605,Z2806⟩,⟨(R u71 Z370 71),Z1101,(R u101 Z1901 101),(R u57 Z3011 57)⟩,⟨Z602,Z1229,(R u101 Z2304 101),Z3390⟩,⟨Z775,(R (R Z1495 u89 89) u125 125),(R (R u50 Z2562 50) u58 58),Z3620⟩⟩,⟨⟨⟨Z180,Z3973,Z180,Z180⟩,Z981,Z1638,Z2837⟩,⟨Z467,(R u7 Z1137 7),Z1957,(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨(R Z651 u69 69),Z1341,Z2359,Z3454⟩,⟨Z800,(R Z1521 u26 26),Z2647,Z3708⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4034,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1017,(R u42 Z1730 42),(R Z2883 u64 64)⟩,⟨Z522,(R u71 Z1175 71),Z2057,Z3299⟩,⟨Z699,Z1384,Z2411,Z3512⟩,⟨Z864,Z1559,(R (R Z2695 u114 114) u124 124),Z3780⟩⟩⟩,⟨⟨⟨⟨Z35,Z3829,Z35,Z35⟩,Z926,Z1588,(R u50 Z2765 50)⟩,⟨(R u7 Z337 7),(R Z1075 u69 69),Z1854,(R u57 Z2919 57)⟩,⟨Z575,Z1215,(R u44 (R u42 Z2227 42) 44),Z3352⟩,⟨(R u71 Z748 71),(R u90 Z1432 90),(R Z2483 u108 108),Z3593⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z964 u67 67),Z1611,Z2811⟩,⟨(R u1 Z402 1),Z1108,(R u37 Z1911 37),(R u57 Z3015 57)⟩,⟨Z612,(R u57 Z1248 57),Z2329,Z3425⟩,⟨Z783,(R (R Z1499 u89 89) u125 125),(R (R u50 Z2567 50) u58 58),Z3661⟩⟩,⟨⟨⟨Z184,Z3982,Z184,Z184⟩,Z991,Z1643,Z2847⟩,⟨(R u90 Z478 90),(R u7 Z1146 7),Z2030,(R Z3233 u64 64)⟩,⟨Z674,Z1348,(R (R Z2380 u106 106) u126 126),Z3472⟩,⟨Z804,(R u90 Z1531 90),Z2654,Z3716⟩⟩,⟨⟨⟨Z290,(R (R Z4076 u60 60) u124 124),Z290,Z290⟩,Z1022,(R (R (R Z1759 u97 97) u106 106) u114 114),Z2888⟩,⟨Z529,Z1191,(R u57 (R u42 Z2074 42) 57),(R (R Z3312 u124 124) u126 126)⟩,⟨Z704,(R (R Z1391 u89 89) u123 123),Z2420,Z3524⟩,⟨(R u50 Z880 50),Z1564,(R u37 Z2706 37),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3835,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z940 u3 3),Z1592,(R u62 (R u50 Z2770 50) 62)⟩,⟨(R u7 Z343 7),Z1080,Z1867,(R u57 Z2923 57)⟩,⟨Z583,Z1221,(R u44 (R u42 Z2238 42) 44),Z3373⟩,⟨Z759,Z1447,(R Z2487 u108 108),Z3610⟩⟩,⟨⟨⟨Z152,Z3882,Z152,Z152⟩,Z970,Z1627,Z2824⟩,⟨(R u65 Z424 65),Z1123,(R u101 Z1932 101),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z626,(R u57 Z1254 57),(R u62 Z2339 62),Z3433⟩,⟨Z790,(R u62 Z1504 62),Z2618,Z3668⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z3996 u60 60) u124 124),(R Z189 u67 67),(R Z189 u67 67)⟩,Z995,Z1655,(R Z2858 u103 103)⟩,⟨Z493,(R u71 Z1161 71),Z2049,Z3247⟩,⟨Z679,Z1360,Z2386,Z3500⟩,⟨(R u1 Z817 1),(R u90 Z1538 90),(R u50 Z2663 50),Z3752⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z4150 u60 60) u124 124),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1032,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2896⟩,⟨(R Z540 u67 67),Z1196,(R u44 (R u42 Z2130 42) 44),Z3321⟩,⟨(R u7 Z713 7),Z1399,(R Z2434 u103 103),Z3531⟩,⟨(R u90 Z892 90),Z1569,Z2722,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3861,(R u65 Z62 65),(R u65 Z62 65)⟩,Z947,Z1598,Z2783⟩,⟨(R u71 Z365 71),Z1092,(R u37 Z1885 37),(R u57 Z2927 57)⟩,⟨(R Z596 u108 108),Z1225,(R u37 Z2285 37),Z3384⟩,⟨Z769,Z1471,(R u57 Z2506 57),Z3615⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3945,(R Z163 u3 3),(R Z163 u3 3)⟩,Z975,(R Z1631 u64 64),(R Z2832 u39 39)⟩,⟨(R u42 Z447 42),Z1127,(R u101 Z1938 101),(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨Z637,(R u90 Z1331 90),(R u62 Z2345 62),Z3446⟩,⟨Z796,Z1514,(R Z2643 u113 113),Z3690⟩⟩,⟨⟨⟨Z264,Z4010,Z264,Z264⟩,Z1000,Z1712,Z2869⟩,⟨Z509,(R u71 Z1169 71),Z2053,(R (R Z3260 u123 123) u125 125)⟩,⟨Z685,Z1366,Z2401,Z3506⟩,⟨(R u65 Z840 65),Z1554,Z2680,Z3763⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z4166 u60 60) u124 124),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1051,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2900⟩,⟨Z546,Z1200,Z2196,Z3327⟩,⟨(R u7 Z720 7),(R (R Z1418 u26 26) u60 60),Z2464,Z3574⟩,⟨(R u90 Z904 90),Z1579,(R (R Z2748 u113 113) u125 125),Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3826,(R u65 Z22 65),(R u65 Z22 65)⟩,Z921,Z1584,(R u50 Z2760 50)⟩,⟨Z334,Z1067,Z1845,Z2909⟩,⟨Z567,Z1210,(R (R Z2222 u105 105) u123 123),Z3337⟩,⟨(R u71 Z742 71),Z1426,Z2476,Z3586⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,Z956,Z1606,Z2807⟩,⟨Z386,Z1102,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z3012 57)⟩,⟨Z605,Z1231,(R u101 Z2311 101),Z3401⟩,⟨Z777,(R (R Z1496 u89 89) u125 125),(R (R u50 Z2563 50) u58 58),Z3644⟩⟩,⟨⟨⟨Z181,Z3976,Z181,Z181⟩,Z982,Z1639,Z2839⟩,⟨(R u90 Z469 90),(R u7 Z1139 7),Z2011,Z3211⟩,⟨Z652,Z1342,Z2370,Z3456⟩,⟨Z801,(R u90 Z1527 90),(R u50 Z2648 50),Z3710⟩⟩,⟨⟨⟨Z285,(R (R Z4047 u60 60) u124 124),Z285,Z285⟩,Z1018,(R u50 Z1731 50),(R Z2885 u64 64)⟩,⟨Z523,Z1182,(R Z2059 u103 103),Z3300⟩,⟨Z701,(R Z1388 u89 89),Z2414,Z3515⟩,⟨(R u50 Z868 50),Z1560,(R (R Z2699 u114 114) u124 124),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,Z932,Z1589,(R u50 Z2766 50)⟩,⟨(R u7 Z338 7),Z1076,Z1856,(R u57 Z2920 57)⟩,⟨Z577,Z1217,(R u44 Z2230 44),Z3353⟩,⟨(R u71 Z749 71),(R u90 Z1434 90),(R Z2484 u108 108),Z3595⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z966 u67 67),Z1612,Z2813⟩,⟨Z410,Z1109,(R u37 Z1912 37),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z618,(R u57 Z1250 57),(R u42 Z2330 42),Z3427⟩,⟨Z785,Z1500,Z2594,Z3663⟩⟩,⟨⟨⟨Z185,Z3984,Z185,Z185⟩,Z992,Z1644,Z2850⟩,⟨(R u90 Z480 90),(R u7 Z1148 7),Z2031,(R Z3234 u64 64)⟩,⟨Z675,Z1353,(R (R Z2381 u106 106) u126 126),Z3477⟩,⟨Z808,(R u90 Z1532 90),Z2657,Z3727⟩⟩,⟨⟨⟨Z292,Z4106,Z292,Z292⟩,Z1023,(R (R (R Z1763 u97 97) u106 106) u114 114),Z2889⟩,⟨Z531,Z1193,(R u44 (R u42 Z2118 42) 44),(R (R Z3316 u124 124) u126 126)⟩,⟨Z705,(R Z1392 u123 123),Z2427,Z3525⟩,⟨(R u50 Z883 50),Z1565,(R u37 Z2710 37),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3837,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z943 u3 3),Z1594,(R u62 (R u50 Z2771 50) 62)⟩,⟨(R u71 Z362 71),Z1083,(R Z1868 u108 108),(R u57 Z2924 57)⟩,⟨Z593,Z1222,(R (R u44 Z2248 44) u60 60),Z3375⟩,⟨Z761,Z1468,(R u57 (R u50 Z2490 50) 57),Z3612⟩⟩,⟨⟨⟨Z155,Z3883,Z155,Z155⟩,Z971,(R Z1628 u64 64),(R Z2829 u39 39)⟩,⟨(R (R Z436 u89 89) u105 105),Z1124,(R u101 Z1933 101),(R u57 Z3116 57)⟩,⟨Z628,(R u122 (R u90 Z1327 90) 122),(R u62 (R u42 Z2341 42) 62),Z3434⟩,⟨Z791,Z1508,Z2620,Z3670⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3998,(R Z190 u67 67),(R Z190 u67 67)⟩,Z996,Z1656,Z2859⟩,⟨Z496,(R u71 Z1163 71),Z2050,Z3257⟩,⟨Z680,Z1362,Z2388,Z3501⟩,⟨(R u1 Z823 1),(R u90 Z1543 90),Z2666,Z3754⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4158,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1044 u5 5),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2897⟩,⟨(R Z541 u67 67),Z1197,(R (R u42 Z2142 42) u58 58),Z3322⟩,⟨(R u7 Z714 7),Z1400,Z2435,Z3534⟩,⟨(R u90 Z895 90),Z1571,(R u101 Z2729 101),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,Z948,Z1600,Z2795⟩,⟨(R u71 Z366 71),Z1094,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z2928 57)⟩,⟨(R Z597 u108 108),Z1226,(R u37 Z2291 37),Z3385⟩,⟨Z770,Z1472,(R u50 Z2542 50),Z3616⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R Z3957 u60 60) u124 124),(R Z164 u3 3),(R Z164 u3 3)⟩,Z976,(R Z1632 u64 64),Z2833⟩,⟨(R u42 Z453 42),Z1128,(R u101 Z1939 101),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨Z641,(R u122 (R u90 Z1332 90) 122),(R u62 (R u42 Z2346 42) 62),Z3449⟩,⟨Z797,(R u62 Z1515 62),(R (R Z2644 u113 113) u123 123),Z3694⟩⟩,⟨⟨⟨Z265,Z4013,Z265,Z265⟩,Z1002,(R u50 Z1724 50),Z2875⟩,⟨(R Z515 u3 3),(R u71 Z1171 71),Z2054,(R Z3262 u123 123)⟩,⟨Z687,Z1367,(R Z2404 u39 39),Z3508⟩,⟨(R u65 Z843 65),Z1556,Z2683,Z3775⟩⟩,⟨⟨(R u71 Z320 71),Z1054,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2901⟩,⟨(R u44 Z553 44),Z1201,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3328⟩,⟨(R u7 Z722 7),(R u90 Z1421 90),Z2465,Z3575⟩,⟨(R u90 Z907 90),Z1580,Z2753,Z3821⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2262228 ok2262228)
