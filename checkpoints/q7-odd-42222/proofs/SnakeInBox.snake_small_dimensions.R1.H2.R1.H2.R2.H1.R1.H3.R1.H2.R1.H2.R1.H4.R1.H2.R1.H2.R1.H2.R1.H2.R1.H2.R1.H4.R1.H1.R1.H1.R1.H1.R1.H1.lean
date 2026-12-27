import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s2375162 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125357211287616) (lf 155653) (lf 155653)) (lf 29139809902627) (lf 125908377182341) (lf 8255266875)) (node (lf 1140957193) (lf 8560118005452542083208) (lf 9003002017000365523092) (lf 3473693)) (node (lf 30238247673875) (lf 12550824099) (lf 23488880670) (lf 3391829)) (node (lf 10478164982626875768844) (lf 12685107379) (lf 7315742763) (lf 94568469331996))) (node (node (node (lf 78582687194285503361908741) (lf 1753174) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 99517145063587) (lf 114912455614661) (lf 1139544861982818492)) (node (lf 7674638256168252833928) (lf 26941055131661) (lf 66526426882133) (lf 3522857)) (node (lf 100615985488019) (lf 9002857885867424759956) (lf 1876069) (lf 3514795)) (node (lf 6375596059) (lf 106115557073053) (lf 974947) (lf 105564391079976))) (node (node (lf 40133852274697) (lf 8412526040113556504708) (lf 1712209) (lf 3449251)) (node (lf 46732801122323) (lf 1450033) (lf 119311441666201) (lf 3522869)) (node (lf 10330573015638421438472) (lf 12282388631) (lf 130307766132933) (lf 3375481)) (node (lf 10625473221738958618640) (lf 12550856863) (lf 134155586912434) (lf 1409068))) (node (node (lf 24740957921293) (lf 57727649128487) (lf 51132995625029) (lf 3358995)) (node (lf 117110136283283) (lf 3691421747) (lf 1810525) (lf 3547567)) (node (lf 1270046982769172498) (lf 136901614280873) (lf 66527500738601) (lf 3277185)) (node (lf 12953329817) (lf 12953526433) (lf 2039929) (lf 117659958689846)))) (node (node (node (node (lf 1204357) (lf 116561655005256) (lf 1204357) (lf 1204357)) (lf 55528894275619) (lf 1630279) (lf 70926889492573)) (node (lf 5436088337) (lf 32438747504683) (lf 103367511432038939215151174) (lf 3359011)) (node (lf 47832447000599) (lf 169328347856932) (lf 14765719760) (lf 3539285)) (node (lf 121508719730837) (lf 106115557187765) (lf 68726792478821) (lf 105563585773596))) (node (node (node (lf 13221601413) (lf 136354743648356) (lf 13221601413) (lf 13221601413)) (lf 125906229436579) (lf 128107668906181) (lf 3187075)) (node (lf 82814444134824463330082835) (lf 11068532859376786292772) (lf 66526426882073) (lf 3326251)) (node (lf 963857191877664914) (lf 1499191) (lf 59930162520101) (lf 3506533)) (node (lf 1319071) (lf 139100905971885) (lf 1007699) (lf 125355600674856))) (node (node (lf 84122371432581) (lf 30239724216359) (lf 14027391120) (lf 3547567)) (node (lf 29138736029701) (lf 35737416605737) (lf 14564368537) (lf 3506487)) (node (lf 88520954912905) (lf 101717107974313) (lf 8707908163813707907236) (lf 3473785)) (node (lf 10805829789) (lf 105565600006302) (lf 16712114357) (lf 105565196386356))) (node (node (lf 9887797112474236461060) (lf 10920688686960707141640) (lf 51133264076821) (lf 3277079)) (node (lf 99516071190661) (lf 3959873587) (lf 68725718491165) (lf 3211591)) (node (lf 102814874558611) (lf 136902151184537) (lf 16712016101) (lf 98966247473176)) (node (lf 2617548835) (lf 46734412161093) (lf 1693419988264484952) (lf 138550679928886)))) (node (node (node (node (lf 1089541) (lf 136352864600136) (lf 1089541) (lf 1089541)) (lf 29139809902597) (lf 14362935495) (lf 1711436586065690716)) (node (lf 11879456909) (lf 58827831894059) (lf 119311441649815) (lf 3211559)) (node (lf 10256777031044749778962) (lf 169328347742228) (lf 14497218720) (lf 3178845)) (node (lf 8117414157133615939732) (lf 103916399665309) (lf 68726792429613) (lf 125354795368476))) (node (node (lf 7231862348606289805445) (lf 99517145063557) (lf 8560262138234951729288) (lf 3252619)) (node (lf 12013756563) (lf 130304812916909) (lf 66526426767385) (lf 3522861)) (node (lf 18143619768341) (lf 1396180759362289702) (lf 59930162274341) (lf 3309933)) (node (lf 1318945) (lf 9298023808194401632412) (lf 679987) (lf 98967589650476))) (node (node (lf 110512261111941) (lf 100616656707747) (lf 5839151123) (lf 3326221)) (node (lf 46731190509573) (lf 11215841098488869093392) (lf 16711885001) (lf 3440955)) (node (lf 7969822190145161576596) (lf 136902151184567) (lf 1908963) (lf 3219847)) (node (lf 88521223381137) (lf 175930450911280) (lf 16443547861) (lf 125356405981236))) (node (node (lf 94567664820356) (lf 10920940892388331913224) (lf 12544182333624451366932) (lf 3424537)) (node (lf 117108525670533) (lf 3959840787) (lf 2072797) (lf 3195211)) (node (lf 837756402579759250) (lf 9150449853405433495704) (lf 16712016041) (lf 109961363914776)) (node (lf 87650737709102135901454371) (lf 55530236715013) (lf 136905574121688) (lf 117660227125306)))) (node (node (node (node (lf 4630585349) (lf 1736788) (lf 4630585349) (lf 4630585349)) (lf 55528894341157) (lf 99135754527527676485877828) (lf 139104597409980)) (node (lf 14026940553) (lf 12483657899) (lf 118761685827734) (lf 3375401)) (node (lf 118207768879251) (lf 134702859460757) (lf 7181459491) (lf 3211615)) (node (lf 2214846491) (lf 139100906021021) (lf 139104127590573) (lf 94569274638376))) (node (node (lf 40133315338245) (lf 125906229502117) (lf 6241755205) (lf 3326211)) (node (lf 29138736029715) (lf 8707709976289488437388) (lf 14564384969) (lf 3391797)) (node (lf 48930482233365) (lf 12416639155) (lf 13134568224772871192612) (lf 3391859)) (node (lf 18143888220177) (lf 1581243) (lf 2007219) (lf 109962706092076))) (node (node (lf 110512261243017) (lf 100066833784994) (lf 1761491) (lf 3260687)) (node (lf 99516071190675) (lf 106114751766673) (lf 9150562459341049888920) (lf 3408193)) (node (lf 1269787) (lf 106115288703145) (lf 15235342503) (lf 3441021)) (node (lf 10805813393) (lf 1441222253865205792) (lf 8121147479) (lf 102266795671606))) (node (node (lf 148437157003280) (lf 97318121808009) (lf 9003002018649834406084) (lf 3277083)) (node (lf 7822122132367603810436) (lf 12148170899) (lf 16980353237) (lf 3342667)) (node (lf 51129237069837) (lf 1414197357163462698) (lf 128108474212521) (lf 1245208)) (node (lf 12013854883) (lf 11953940561512800755716) (lf 136904768684216) (lf 138550948364346))))) (node (node (node (node (node (lf 286725) (lf 1572928) (lf 286725) (lf 286725)) (lf 55528088969251) (lf 116561655931012) (lf 2072701)) (node (lf 2214731785) (lf 8560118009301034123400) (lf 9003002018649834291348) (lf 3178785)) (node (lf 47830433718291) (lf 12550824083) (lf 192420910907422) (lf 3424597)) (node (lf 103914654638235) (lf 12685107355) (lf 7181459499) (lf 98966515908636))) (node (node (node (lf 10000343173) (lf 136353804124246) (lf 10000343173) (lf 10000343173)) (lf 125905424130211) (lf 119310502125765) (lf 70926889590849)) (node (lf 1204243) (lf 59926672416811) (lf 48934106603545) (lf 3195179)) (node (lf 118209782145171) (lf 9002839869819446395028) (lf 59930430972003) (lf 3391845)) (node (lf 6375596055) (lf 139101174472877) (lf 974931) (lf 109962437656616))) (node (node (lf 40134926016521) (lf 1368103) (lf 184723389907016) (lf 3457285)) (node (lf 15944596496389) (lf 26941189365801) (lf 136903762043033) (lf 3359031)) (node (lf 88520954929301) (lf 12282290327) (lf 128108474179749) (lf 3408249)) (node (lf 10625612834976808796176) (lf 1532087) (lf 16980582645) (lf 138550008840236))) (node (node (lf 24740957888517) (lf 57727112241161) (lf 51132995624981) (lf 3490067)) (node (lf 86321931657349) (lf 3959857203) (lf 68725718556749) (lf 3178821)) (node (lf 87421711769747) (lf 136901614280857) (lf 57731139051561) (lf 85772107743256)) (node (lf 12953329809) (lf 106115557105825) (lf 13872528070710259417176) (lf 125356540198966)))) (node (node (node (node (lf 1335429) (lf 117661166649416) (lf 1335429) (lf 1335429)) (lf 29140078370853) (lf 21878079559) (lf 14020102025499227553884)) (node (lf 82209907429036952849055752) (lf 32438613270563) (lf 103367511432038939215151126) (lf 3391779)) (node (lf 47832446984211) (lf 169328347856916) (lf 120960776274080) (lf 3359063)) (node (lf 121508719730829) (lf 106115557187741) (lf 59930565189677) (lf 109961632350236))) (node (node (node (lf 11074183301) (lf 2031736) (lf 11074183301) (lf 11074183301)) (lf 99517413531813) (lf 119310502109321) (lf 3195139)) (node (lf 10134659219) (lf 11068532857727317475340) (lf 66526426865737) (lf 3391789)) (node (lf 963870386419859607) (lf 30239992635415) (lf 59930430971973) (lf 3539301)) (node (lf 10671579287) (lf 139100905971869) (lf 1007667) (lf 1376296))) (node (node (lf 92918464454789) (lf 30239724199971) (lf 1728595) (lf 3383707)) (node (lf 46730922074117) (lf 26941055115281) (lf 136903762026697) (lf 3522871)) (node (lf 119309428007061) (lf 101717107974297) (lf 9003056068993060733092) (lf 3506553)) (node (lf 106113677910169) (lf 1581121) (lf 16980549861) (lf 109963242962996))) (node (node (lf 95118293082253) (lf 10920940892388331929636) (lf 51132995510293) (lf 3326231)) (node (lf 117108257235077) (lf 3691405347) (lf 1567303803253391388) (lf 3227975)) (node (lf 10537361555) (lf 136901614182553) (lf 15638241481) (lf 100065759117336)) (node (lf 2886000675) (lf 55530505183301) (lf 1693423836756508760) (lf 105565599039546)))) (node (node (node (node (lf 872488965) (lf 138551887888456) (lf 872488965) (lf 872488965)) (lf 55528894308389) (lf 1646665) (lf 1711438235534458972)) (node (lf 14026940557) (lf 10994736874783114616866) (lf 118761685926086) (lf 3227943)) (node (lf 10256777044239291965458) (lf 103916265447603) (lf 120960776274080) (lf 3244381)) (node (lf 8117414157133615939724) (lf 139100906021045) (lf 59930162339885) (lf 1277980))) (node (node (lf 1122313) (lf 125906229469349) (lf 8560262142083443769480) (lf 3260675)) (node (lf 7748434236364146507923) (lf 130304812884133) (lf 14564384981) (lf 3178801)) (node (lf 48929945346069) (lf 1396180759362289686) (lf 13134568226422340206660) (lf 3285391)) (node (lf 18144022470681) (lf 9298010295745849426076) (lf 13651140118577370775602) (lf 100067101294636))) (node (node (lf 92919001391241) (lf 11342766243) (lf 14430150867) (lf 3162383)) (node (lf 46732801187861) (lf 11215908654132681342992) (lf 14564270233) (lf 3522875)) (node (lf 7969822186296669536392) (lf 101717107875993) (lf 1908935) (lf 3375485)) (node (lf 106113677893785) (lf 175930450911264) (lf 16443547829) (lf 1474612))) (node (node (lf 94568470126724) (lf 101716168335525) (lf 12544200348022960848916) (lf 3490073)) (node (lf 117110136348821) (lf 12282405043) (lf 1810589) (lf 3244363)) (node (lf 1286173) (lf 9150449853405299277976) (lf 15638012073) (lf 116558433779736)) (node (lf 11208532131) (lf 55531042086981) (lf 136905574121656) (lf 125356808634426)))) (node (node (node (node (lf 4630618117) (lf 136353669906516) (lf 4630618117) (lf 4630618117)) (lf 55528894275589) (lf 99135754491495030974873608) (lf 139104597278908)) (node (lf 11879587985) (lf 12483649698) (lf 118211594469526) (lf 3408169)) (node (lf 100615985504407) (lf 134702322458773) (lf 1876195) (lf 3277151)) (node (lf 2214846487) (lf 106115557138605) (lf 15906668716) (lf 98967321215016))) (node (node (lf 22541666164741) (lf 125905692565637) (lf 7315497029) (lf 3350935)) (node (lf 46730922074131) (lf 3288719403) (lf 16711885015) (lf 3424565)) (node (lf 10330573015638421454868) (lf 101717107957927) (lf 13134568226422339960868) (lf 3539315)) (node (lf 35736342732825) (lf 12953510047) (lf 1859795) (lf 116559775957036))) (node (node (lf 756688309946753156) (lf 1384489) (lf 14430134419) (lf 3293455)) (node (lf 117108257235091) (lf 106114751733905) (lf 1810643) (lf 3440961)) (node (lf 32437673631771) (lf 106115288703129) (lf 127558517047462) (lf 3473789)) (node (lf 12953329821) (lf 12953559225) (lf 8121147447) (lf 105565330604086))) (node (node (lf 1302673) (lf 6789194545579406164104) (lf 8117540287063797563540) (lf 3326235)) (node (lf 7822230218758660702340) (lf 12550856883) (lf 14832803997) (lf 3178833)) (node (lf 18143888187405) (lf 1414197357163462682) (lf 136904835670185) (lf 136349643374616)) (node (lf 8338730055520019054755) (lf 125908377215173) (lf 1121530463204868280) (lf 109964048269376))))) (node (node (node (node (node (lf 286739) (lf 136352327729216) (lf 286739) (lf 286739)) (lf 29140078338083) (lf 125357748953220) (lf 70926889607277)) (node (lf 3288473609) (lf 8560118009301034107016) (lf 1761367) (lf 3211553)) (node (lf 30238650343447) (lf 1482805) (lf 14832836817) (lf 3473749)) (node (lf 103914386186389) (lf 12550758555) (lf 13355992207901063921706) (lf 100066027552796))) (node (node (node (lf 11074084997) (lf 138552827412566) (lf 11074084997) (lf 11074084997)) (lf 99517413499043) (lf 119310502125705) (lf 211114890592320)) (node (lf 1543675923) (lf 59926403964965) (lf 66526426882121) (lf 3260715)) (node (lf 118209782210711) (lf 9002857884217955877012) (lf 57731139264581) (lf 3424613)) (node (lf 10805829787) (lf 139101174472861) (lf 974899) (lf 116559507521576))) (node (node (lf 40134926082057) (lf 25841275035683) (lf 184723389906960) (lf 3482023)) (node (lf 29139004497941) (lf 35737416622125) (lf 14564368585) (lf 3408183)) (node (lf 101715094462613) (lf 828762948696850582) (lf 9003074085041039229124) (lf 3424633)) (node (lf 88521357631641) (lf 1532063) (lf 16712114405) (lf 100067638165556))) (node (node (lf 42334217674757) (lf 57727112224777) (lf 46734814781461) (lf 3211543)) (node (lf 99516339658901) (lf 3557187619) (lf 51132995575837) (lf 3227973)) (node (lf 102815008792731) (lf 106115288604825) (lf 66527500509225) (lf 92369177608216)) (node (lf 7084274890716363292816) (lf 869298094524989600) (lf 1693423836756623464) (lf 1490998)))) (node (node (node (node (lf 1335443) (lf 125357748158536) (lf 1335443) (lf 1335443)) (lf 24741763391493) (lf 21878194247) (lf 1711438235534573676)) (node (lf 9731940489) (lf 58827831877675) (lf 103367511405016791359471638) (lf 3178789)) (node (lf 47832447049751) (lf 1387137825643986964) (lf 14765719712) (lf 3490135)) (node (lf 6936696433977169445004) (lf 139101174472891) (lf 68726792478765) (lf 116558702215196))) (node (node (node (lf 13221666949) (lf 2064508) (lf 13221666949) (lf 13221666949)) (lf 95119098552453) (lf 8560262142083443769540) (lf 3219847)) (node (lf 10403094675) (lf 11068532859376786243596) (lf 48933972287513) (lf 3440941)) (node (lf 963870386419851410) (lf 65424633159703) (lf 59930430971941) (lf 3228009)) (node (lf 1302683) (lf 139100905906333) (lf 811091) (lf 136350717116456))) (node (node (lf 92919001325701) (lf 10846928735012546469922) (lf 5839167571) (lf 3326217)) (node (lf 46732801155093) (lf 35737416605713) (lf 119311307448473) (lf 3359035)) (node (lf 6789122479188201341064) (lf 136901614297269) (lf 9003074083391570215076) (lf 3539321)) (node (lf 10805829785) (lf 70922862469153) (lf 16980549845) (lf 116560312827956))) (node (node (lf 95118293049477) (lf 10920940888539839889416) (lf 12544200349672429731908) (lf 3375385)) (node (lf 117110136316053) (lf 3691405331) (lf 1567320846287601692) (lf 3490121)) (node (lf 12550643867) (lf 7084382990303170461848) (lf 15638241449) (lf 102264782405656)) (node (lf 3422904355) (lf 55531042054213) (lf 136905641107641) (lf 109963645616186)))) (node (node (node (node (lf 1409359877) (lf 117661971955796) (lf 1409359877) (lf 1409359877)) (lf 55528088969221) (lf 48933166964745) (lf 139104127525053)) (node (lf 10805715081) (lf 10994736881380318601250) (lf 118761685926038) (lf 3260711)) (node (lf 87421443301523) (lf 103915996995733) (lf 7181475939) (lf 3277149)) (node (lf 8117414155484147122316) (lf 103916399599773) (lf 68726792233005) (lf 136349911810076))) (node (node (lf 13745036271621) (lf 125905424130181) (lf 8560262142083443753096) (lf 3285391)) (node (lf 1220629) (lf 6936768500368374268044) (lf 119311441764553) (lf 3309873)) (node (lf 48930482233367) (lf 11437512780695877238806) (lf 13134568226422340206628) (lf 3482023)) (node (lf 35736342749213) (lf 12953542839) (lf 2007267) (lf 102266124582956))) (node (node (lf 110511187435657) (lf 12282306727) (lf 1745107) (lf 3211535)) (node (lf 46732801122309) (lf 106114751766697) (lf 16711884953) (lf 3350935)) (node (lf 7969822190145161576584) (lf 136901614297257) (lf 15637995687) (lf 3391869)) (node (lf 10805813401) (lf 1441222253865205792) (lf 16443416757) (lf 136351522422836))) (node (node (lf 253969) (lf 92919941079177) (lf 12544200349672429617172) (lf 3522841)) (node (lf 117110136283269) (lf 12550840499) (lf 16980353237) (lf 3260747)) (node (lf 18143888236557) (lf 1531963) (lf 136904835899593) (lf 117657945423896)) (node (lf 15235063971) (lf 55531042021381) (lf 136905573990584) (lf 1523770)))) (node (node (node (node (lf 2483200005) (lf 138552693194836) (lf 2483200005) (lf 2483200005)) (lf 88255274378863047984037892) (lf 99135754527527676485877768) (lf 139104060407996)) (node (lf 14027071633) (lf 1417261) (lf 1777753) (lf 3424553)) (node (lf 118208171548823) (lf 6936804533563976614036) (lf 15369789603) (lf 3318163)) (node (lf 6375612447) (lf 106115557138589) (lf 16913375404) (lf 100066832859176))) (node (node (lf 40134925950981) (lf 125906229436549) (lf 7315628109) (lf 3391749)) (node (lf 29139004465171) (lf 3288719399) (lf 14564384921) (lf 3473717)) (node (lf 10330573011789929414664) (lf 12416639143) (lf 130307497681093) (lf 3228023)) (node (lf 35736342732817) (lf 1581239) (lf 1859763) (lf 117659287601196))) (node (node (lf 900803498022609028) (lf 57727112241189) (lf 1728659) (lf 3326223)) (node (lf 99516339626131) (lf 105564995944592) (lf 1728667) (lf 3506497)) (node (lf 32437539397651) (lf 136902151184565) (lf 1908841) (lf 3539325)) (node (lf 106113677861009) (lf 12953559217) (lf 7986667575) (lf 109963377180726))) (node (node (lf 1294480) (lf 8560118009301034123428) (lf 9003002018649834406036) (lf 3391773)) (node (lf 1237015) (lf 12282388643) (lf 16980353181) (lf 3211601)) (node (lf 51129505521677) (lf 1414197357163397146) (lf 1117020815994978472) (lf 138548666662936)) (node (lf 1351717) (lf 117111478853765) (lf 8389615723) (lf 116561118134336))))) (node (node (node (node (node (lf 141839281831940) (lf 138551351017536) (lf 141839281831940) (lf 141839281831940)) (lf 55528357404707) (lf 125358554259588) (lf 70926889607261)) (node (lf 3288604689) (lf 1400875) (lf 48934106488855) (lf 3326241)) (node (lf 47830836387863) (lf 1387137825643986964) (lf 14832771233) (lf 3490133)) (node (lf 103914654638229) (lf 846779546229620890) (lf 1941613) (lf 102265050841116))) (node (node (node (lf 13221568645) (lf 1867876) (lf 13221568645) (lf 13221568645)) (lf 125905692565667) (lf 128107132035269) (lf 3162371)) (node (lf 1812127763) (lf 11068262641749675245580) (lf 48934106505241) (lf 3309867)) (node (lf 819742003801809042) (lf 9002857885867424645268) (lf 59930162520133) (lf 3457381)) (node (lf 10805829783) (lf 103915996946589) (lf 1007715) (lf 117659019165736))) (node (node (lf 9740205152083120300036) (lf 30239321546787) (lf 14027399313) (lf 3514795)) (node (lf 46731190542357) (lf 35737416622121) (lf 16711885013) (lf 3424567)) (node (lf 101715094462601) (lf 106115288719541) (lf 9003074085041039229092) (lf 3449251)) (node (lf 106113677910173) (lf 1499295) (lf 16712114389) (lf 102266661453876))) (node (node (lf 42334217805837) (lf 57727649128457) (lf 51133264076869) (lf 3227927)) (node (lf 117108525703317) (lf 3557187603) (lf 68725718556701) (lf 3342661)) (node (lf 10671595675) (lf 136902151184553) (lf 1621353596925313064) (lf 94568200896536)) (node (lf 1335331) (lf 1613893) (lf 1693423836756623448) (lf 136351656640566)))) (node (node (node (node (lf 10872832132) (lf 1638472) (lf 10872832132) (lf 10872832132)) (lf 55528357437477) (lf 14430052551) (lf 1711438235534573660)) (node (lf 10805715085) (lf 32438747488291) (lf 103367511432038389123694614) (lf 3309861)) (node (lf 10256632915856673923090) (lf 1387137825643986964) (lf 14765654176) (lf 3539287)) (node (lf 8117288054694580748428) (lf 103916399665325) (lf 68726792429645) (lf 117658213859356))) (node (node (node (lf 13221798021) (lf 138555109113976) (lf 13221798021) (lf 13221798021)) (lf 125905692598437) (lf 7969930299079227113608) (lf 3227907)) (node (lf 10403111059) (lf 103915728511147) (lf 66526426865689) (lf 3457325)) (node (lf 1253401) (lf 1396146124410372118) (lf 57731139018789) (lf 3359083)) (node (lf 1302679) (lf 7084401006900703232156) (lf 811059) (lf 138549740404776))) (node (node (lf 110511187370117) (lf 1324083581899038754) (lf 5704933395) (lf 3178765)) (node (lf 29139004465157) (lf 35737416572945) (lf 136903762026649) (lf 3391803)) (node (lf 7969714099905612644488) (lf 106115288719529) (lf 9003074085041038983332) (lf 3187075)) (node (lf 12953329823) (lf 175926222913568) (lf 16980549813) (lf 117659824472116))) (node (node (lf 85771571798148) (lf 10920940892388331929608) (lf 12544200349672429731860) (lf 3408153)) (node (lf 99516339626117) (lf 3959840803) (lf 1810645) (lf 3162443)) (node (lf 102815008776339) (lf 9150418326558640242840) (lf 16712016073) (lf 105563317338136)) (node (lf 6644129827) (lf 46734143692805) (lf 136904835801273) (lf 116560715481146)))) (node (node (node (node (lf 2483101701) (lf 125358553464916) (lf 2483101701) (lf 2483101701)) (lf 29140078338053) (lf 57729259970569) (lf 139104597410012)) (node (lf 11879456905) (lf 102815948431523) (lf 972895731106496662) (lf 3309863)) (node (lf 100615582834835) (lf 103915996881045) (lf 6778806307) (lf 3162463)) (node (lf 8117414157133615890572) (lf 139100906021037) (lf 13429720636300764741676) (lf 138548935098396))) (node (node (lf 22541129293829) (lf 99517413499013) (lf 22146793548) (lf 3293443)) (node (lf 15944596496403) (lf 8707709976289488486540) (lf 136903762043093) (lf 3375413)) (node (lf 18143619751945) (lf 1396180759362191382) (lf 13134550210374361710628) (lf 3359091)) (node (lf 35736342749209) (lf 12953542815) (lf 2007251) (lf 105564659515436))) (node (node (lf 110512261177481) (lf 12282290339) (lf 14295916691) (lf 3244303)) (node (lf 86321931657363) (lf 97318390276241) (lf 136903761928345) (lf 3375425)) (node (lf 7969822190145161560200) (lf 136901614297241) (lf 1859783) (lf 3416479)) (node (lf 106113677893777) (lf 1441222253865205792) (lf 9298276040562678857908) (lf 138550545711156))) (node (node (lf 385041) (lf 101716168335497) (lf 119311307530437) (lf 3195163)) (node (lf 6641530511650192507012) (lf 12148170915) (lf 14832803997) (lf 3293515)) (node (lf 51129505521691) (lf 1414162721943142426) (lf 136904835899561) (lf 125354526933016)) (node (lf 11476983971) (lf 11953868503918762827780) (lf 1121530463204868280) (lf 136351925076026)))) (node (node (node (node (lf 4630814725) (lf 125358687682646) (lf 4630814725) (lf 4630814725)) (lf 95119098552483) (lf 99135754527527676485861384) (lf 1139544861982818492)) (node (lf 14027202705) (lf 26941055131685) (lf 48934106603593) (lf 3457321)) (node (lf 118209782161559) (lf 9002857885867424759972) (lf 1859747) (lf 3342687)) (node (lf 2080595991) (lf 139101174472885) (lf 1007735) (lf 102265856147496))) (node (node (lf 22541666230281) (lf 8412490009117514285188) (lf 7315496973) (lf 3416479)) (node (lf 46731190509587) (lf 3154468903) (lf 136903762043081) (lf 3506485)) (node (lf 10330573015638421454856) (lf 12416639127) (lf 125909316706469) (lf 3252619)) (node (lf 35736342700049) (lf 1581215) (lf 1728691) (lf 125355869110316))) (node (node (lf 1155085) (lf 26940786663433) (lf 1744981) (lf 3490065)) (node (lf 117108525670547) (lf 1466419) (lf 14765670554) (lf 3522881)) (node (lf 1270031589472165906) (lf 101716973658265) (lf 66527500738633) (lf 3383707)) (node (lf 10805780625) (lf 12953559201) (lf 1684412239320891446) (lf 116560447045686))) (node (node (lf 1187857) (lf 8560081976655523119240) (lf 9002984002601856041108) (lf 3440925)) (node (lf 17044108140563) (lf 12282388627) (lf 139103053717661) (lf 3375445)) (node (lf 10477894764999764770828) (lf 11585104749883086422042) (lf 7315742819) (lf 92369446043676)) (node (lf 24741763391523) (lf 125907571875973) (lf 8389615675) (lf 117660629778496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a418c3fb08f1 0x17242fb483381b2 0x884118800e8bef 0x7640e4807c906b) (w 0xe541c282b68393 0x194c3a786b2856f 0x1ace3ab86b8870b 0x1b0c19948378e86)) (q (w 0x20ee3ab87429073 0x18342f2883d8eaa 0x21062ff860c907f 0x1862421c6410d75) (w 0x13e430b4845873e 0x18bc39f86f2908f 0xf22424c007086e 0x1d5c380484b80f6))) (q (q (w 0xef41e183ae909b 0x214632486de909f 0x1c9a429c2e10615 0x215e35e88558e6a) (w 0x18c431748598a6a 0xf0c3ee4631800e 0x216e17182e10fda 0x1e431587510ca9)) (q (w 0x1d1c36d485d800e 0xf4c430c74510bf 0x21963af86c290c7 0xd842f948678dae) (w 0x21ae22e85c090d3 0x1d02436c34d0be5 0x171c2fa486f90ca 0x21ce1ab8871899e)))) (q (q (q (w 0x1b6443ac7570ea9 0x21e63ab86d890ef 0x11bc43dc44d1015 0xc2a43ec49d0976) (w 0x191c383487f85c6 0x220e42187589103 0x11c2442c2130611 0xa8c1e8488787ce)) (q (w 0x1b6c444c3790c1a 0x18fc32086cd0eaa 0x19243a6488b8c96 0x73c0f1807c911b) (w 0x223e10c8308839f 0x1f2448c20b0611 0x1972449c1cb03ba 0x3a31dc0790c76))) (q (q (w 0x3cc192465d83f6 0x1cde39b85b2912b 0x183a44bc1df00f9 0x100c2a5489989ce) (w 0x202a44ec51d1137 0x115c23e489f8942 0x220435f48a181b6 0x22963ab866e9147)) (q (w 0x22a609e88a78d72 0x1b02455c4530925 0x12a440548ad8c92 0x1d0c4458744915f) (w 0x1702445c5e70e82 0x1d1c36348b188aa 0x22ce17f800e8d8f 0x22d607080f5001d))))) (q (q (q (q (w 0x22de114823d001d 0xbe445cc2f7001d 0x22f622b85c09177 0x20d245fc7470e89) (w 0x230618f832101c2 0x3a365c6490d95 0x38419048c381c2 0x1b641ec48c585f2)) (q (w 0x23262b485f2918f 0x186a465c4f908f9 0x13d430d48cd89fe 0x234627d847c919f) (w 0x234e1a281af0251 0x10dc32a87510de1 0x1d7c33648d580f2 0xbc20248d78d86))) (q (q (w 0x236e28e85c091b3 0x17c246ec8650d31 0xd342fa48df8ad2 0x19a4399869491c3) (w 0xc000810f049a 0x5841468436849b 0x1bc433b80750002 0x3b41fd87d091c7)) (q (w 0x2396266847d08f2 0x186c3ff839f0f9d 0x23a6119828091cf 0x23a2475c57906be) (w 0x1ddc3b2876906b2 0x130441148e98ede 0xd7c3d648ed89ae 0x3b40a948ef86c6)))) (q (q (q (w 0x175440e48ef91de 0x15d447448f18b9e 0x23ce3b887770ef6 0x23be47784cf1021) (w 0x23d61ad835f0f41 0x23de07684cd02a5 0x23dc40b88eb0f49 0x23ee0f087a091f3)) (q (w 0x23e247ec44d08e5 0x1f4c3bc88ff91ea 0x23ac4134901901e 0x1eb42e785fa9207) (w 0x241647a89030f5e 0x241e475857b1051 0x241c3d485750f59 0x23cc3e9880f120a))) (q (q (w 0x18d434a824e91e7 0xdc00186958cd2 0x1284479490580ee 0x19043818475093a) (w 0x10f448081810cfe 0x144a479c5930b2a 0x1124264890183c2 0x552483c7fb1012)) (q (w 0x13341b2890983c2 0x242e3e687c90f36 0x23a2486c90711fe 0x1dc43bb87650af2) (w 0x2422486c90d11d3 0x23dc3fe890f89a6 0x132407684829223 0x23d44888809080a)))))) (q (q (q (q (q (w 0x242c483491191e2 0xe7c30d49079222 0x1da4488c5cf1217 0x1484483877d0ede) (w 0x138427284e9121a 0x1abc32286810302 0xab2272c8f3055a 0x1aac479c181087a)) (q (w 0x1ab447949078cfa 0xc1c35d86410cfe 0x18fc36c83cf09ca 0x1ccc35244e5920e) (w 0x4427246a58cf2 0x5400c80130066 0xe401a807f002e 0x13960428083006e))) (q (q (w 0x17ea479c1e11001 0x134c0aa49078aea 0x2432479c8f3121b 0x23d447988eb11f6) (w 0x1fec488881291f7 0xd9448748fb91f6 0x1f2c3e4879b1227 0x1c92474c8e911f6)) (q (w 0x115c05947258e8e 0x18b4348824e91f7 0x444272800311c6 0x9341958001120a) (w 0x1d403b8035006e 0x3a272c0fd0486 0xd94402490581b6 0x133440d491586d6)))) (q (q (q (w 0x172c310491789ae 0x1f2c119880c9233 0x1f2c47788089237 0x247626b85fa91df) (w 0x1f2248fc9130f91 0x23a2490c35f06ca 0x22e2474c4e109ce 0x1efa45cc31f01b2)) (q (w 0x1ec2491c8eb0456 0x248e49187d1045e 0x24961d485990c3d 0x1a5408849278ba6) (w 0xd401b80030002 0x60234ac07500ee 0x23f438186410cfe 0x64009803311d2))) (q (q (w 0xdc01c8035002a 0x1a5412180fd0106 0xf3c43c867c8d2b 0x240c3e9467d8302) (w 0x204c49387b890f3 0x139c43c87cb101a 0x1d0a43cc67d09c2 0x23f623888e9909a)) (q (w 0xcc34a88790ef1 0x20c01c80150026 0x139401a8243010a 0xe6c45c83268d2b) (w 0x1eba43cc7a111ea 0x174c27084e7124a 0x174c11c88790cfa 0x1e643d487650f36))))) (q (q (q (q (w 0x5400980110d2a 0xd401b80850106 0xb5413d469589ca 0x248c3e487b11173) (w 0x1ee247fc92111fe 0x23fc3fd891b1172 0xd7c47c48ff9242 0x23942dd854a91f3)) (q (w 0x1f342bc85d107f6 0x203c49188f90fa2 0x19f647f867d09c2 0x16f428e88c30649) (w 0x153c2a5827f0562 0x17541fd8579045e 0x1d9c3b987770ed2 0x197233ec67d0ee2))) (q (q (w 0x11fc2dd85bf08ae 0x13341fd80ed0472 0x1ea43b2879b0baa 0x19f43d187990f4a) (w 0x4c01980110d2a 0x2140418039002a 0xd401b824301fa 0x22e232ec4e5050e)) (q (w 0x19f640087bf06ca 0x16642a385bb09bd 0x138427388070b96 0x1a8e3a886a28d2b) (w 0xd943db86950301 0xcc33e85790502 0x56404180150026 0x20041b288f28d2b)))) (q (q (q (w 0x1f40e5890c9173 0x22e411787b706ca 0x3f403f80330d2a 0xb54117827a8d2b) (w 0x1fec40687b906ca 0x19fc1e786951173 0x1aec31f86410db2 0x54019830d0d72)) (q (w 0x2140418039002e 0xdc126832b0486 0x139403a8077006a 0x13bc23c46958cba) (w 0x13341fd854b0b76 0xa041b287fd0ba2 0x54a33ec67d0af2 0x133400788e581b6))) (q (q (w 0x1efc40b8365043e 0x133447248179002 0x1eec007836511cb 0x205c11782230f6e) (w 0x1b6233ec8b90cfa 0xf3c18388178d66 0x4434a867c9173 0x90c07e80390066)) (q (w 0xcac32e88b909ca 0x1dc01a8037049a 0x5c041808500ea 0x15e413f467d802a) (w 0x1ddc3b782d5045e 0xcc33e87710ece 0x22e427282430072 0xdc126832b0cba))))))) (q (q (q (q (q (q (w 0x21403a8077006a 0x19f600a80170106 0x1a562e585990c31 0x172c2cc83a30c41) (w 0x60427084e70f5e 0xc3435d86410cfe 0x89c0fd46218f42 0x16ec2df8457001e)) (q (w 0x19fc0c084e108f2 0xfec18686bb0c82 0x18843d285d1099a 0x1e8c3cc87a90eca) (w 0x4432e88b90cfa 0xe400b80150026 0xcac12180850106 0x1dc01a8037049a))) (q (q (w 0x1886272828700ea 0x53232ec5730501 0x197441a80d903c2 0x19f649087b70f62) (w 0xa0a3bbc1cd02a9 0x8ac3e482d50ae6 0x19f6490867d0cba 0x93c14986a30d21)) (q (w 0x23fe001851511f3 0x23e629c858111f1 0x240e35e86450e4e 0x23fc00b80190006) (w 0x9ea48dc077006e 0x1f2c3dc82d50456 0x19f6490867d0ff6 0x20d406c84d302a5)))) (q (q (q (w 0x18fc36c83ce9247 0x2140418723124b 0x24a611587d2924f 0x19f447cc92711f1) (w 0xcc001891b061a 0xe400b80150032 0x934195824301fa 0x188447f8075006a)) (q (w 0x246e03b803709ca 0x23de3e488f70ff9 0x1f4a481c9030619 0xd6413d492786be) (w 0x1de2495c2d50456 0xc7248dc0351236 0x16d42dc81fb1066 0x1e841cd88f510f2))) (q (q (w 0xc842db80b290f3 0x3c17c80d9125b 0x23d41cd8879044a 0x171c2fd48798f42) (w 0x21e4481879a91eb 0x5400c80110006 0xcac12180fd002e 0x23fc1438075049a)) (q (w 0xd43b2879900ee 0xc47c479b806e 0x1dc47f80170032 0x188448d879b006e) (w 0x532272c15909ca 0x364310c07d0396 0x21e63a386ac8f37 0x3a47cc5c91239))))) (q (q (q (q (w 0x88449088030f36 0x23fe06c83208f37 0x1e6c32e490385f2 0x15ec47c479b9242) (w 0x1f4c3cd880e91f3 0x21e435d479b8ef2 0x1aaa43cc307054e 0xa9c36c86ab8eae)) (q (w 0x1e6e43c879b079e 0x1d9c3b7892b0ed1 0x1d4433b467d8cfa 0x1dda48dc66510f3) (w 0x156a48ec07d09a6 0x1734423492f881e 0x24741b28802908f 0x17a424e89089263))) (q (q (w 0xa0c2ae85711022 0x1fec3dc836505aa 0x1ae431f87431262 0x13943cd867d061a) (w 0xcb400880850656 0x90c03a8077049a 0xe401b808301fa 0x5400b807f006a)) (q (w 0x1842196c0330026 0x138430e467d89ce 0xd419687789213 0x1b7c44685e4865b) (w 0x1f426b87768dbf 0x24a449187b08eef 0x203c2b989270502 0x90c07e80390066)))) (q (q (q (w 0xdc126832b1172 0x21403a8077006a 0x223600a80170106 0x1de2494c4e70c25) (w 0x443cd832d111a 0x5c00a80130066 0x214041803900fe 0x934195824301fa)) (q (w 0x1d403b8035006e 0x1cd4340407789ca 0x241a126c1810d5e 0x11c2195c5c509ae) (w 0x1396250832d889a 0x11fa340c0370f55 0x17442dd851d120a 0x16641d186188f37))) (q (q (w 0x173446746198b96 0x101e2038430911b 0x1a02482c45508f9 0xd7c47c407780ee) (w 0x23ce1af88f28d03 0x243247cc2f7063d 0x8cc14282dd07c6 0x22ec18f835f0af2)) (q (w 0x241e1af82330ba6 0x364498c253001d 0xd7c14083231267 0x248e1af89231176) (w 0x1644273824d0559 0x24d61748330849b 0x22ec1af89330639 0xc641f1814c9267)))))) (q (q (q (q (q (w 0xd7c142835f1266 0x20d418d80b28633 0x934403431b8b6e 0xc6c140831911ee) (w 0x56445d89230b9e 0x241c479835f060a 0xc66110831e849b 0x24d2126c5730499)) (q (w 0x43c08881610bba 0x18b431a86650cf2 0x160421b88e30dea 0x60415682a7087a) (w 0x1904361867f0d5a 0xc4435b86bb0c96 0x5c00a80130002 0x214041803500ea))) (q (q (w 0x88c007410f80ee 0xc6e3ab872282c3 0x44126810f123d 0x5c00a80130066) (w 0x3f4042808300fe 0x93641d8722821f 0xcc08789130f6d 0x43e01c880f01fa)) (q (w 0x11ca1f1c7350d5d 0x1aec381830f0b62 0x6060c0867f0c82 0x1f2356c6450d79) (w 0x1cd438246af8352 0x170c2fd47058e4e 0xede1db807c8bf7 0xc42037c06f0569)))) (q (q (q (w 0x11c438386470d7e 0x23ce42b853691c7 0xcc48748f7861a 0x20ca483c36501fa) (w 0x22ec037831d03ee 0xd94495822b0736 0x13540aa406f85aa 0xcc1b280fd03c2)) (q (w 0x20ce170830c83ef 0x191c35f82550fba 0x202c22684710e0e 0x72c0aa849d097a) (w 0xb541b2828300fa 0x55424e85e8921f 0x1ae431f81e10e86 0x244e2ed82e1061a))) (q (q (w 0x1f7448fc3bb00f9 0xd94487855d1226 0x3c06d8620921f 0xb541b28285043e) (w 0x87c128827a8c43 0x72c0a680db001e 0x157448987dd00fa 0x204448788090c42)) (q (w 0x241c03787cb03ee 0xcc008836505aa 0x1fc00b80150032 0x43c0b980fd0072) (w 0x43e0e6807c80df 0x1ddc40241cb82aa 0xfec2a541f7922a 0x1b0c19846218ba2))))) (q (q (q (q (w 0xb8441986b70c96 0xd4c3ed85db1242 0x1fec0fb8077123a 0x1fc07e806f0072) (w 0x1be0198015002e 0xa1203bc5c910d1 0x23ea0fbc2d50456 0x1d6a3bbc835062e)) (q (w 0x1bc3bc475b8e6a 0x135c2fc406f806a 0x11cc2d4860e90d3 0x127419688ec920f) (w 0x243e2ff860e91db 0x3f403f80331239 0xd7c48e4913924e 0x248643083d8923b))) (q (q (w 0x9fa491c40f092d 0xd7c0e5492784a6 0x1dde3bb83228397 0x24ae31f87430bc5) (w 0x244e01c8913101d 0x1c9c2f286450e91 0x22e617088b89267 0x223249bc3530fce)) (q (w 0x172c30b4939872e 0x1ae249dc82d0b32 0x5c1888085124a 0x1bc4898083002a) (w 0x204c26a85fa80df 0x23d20c0c18109ce 0xdac0c08809099e 0x13441b085f68303)))) (q (q (q (w 0xd403787788bef 0x17ee1d4831e80df 0x1de247ac2550501 0xf1c03e4913806a) (w 0x24f62708616924b 0x8942fd493f8b0e 0x16642a345fb8b9e 0x89419249418472)) (q (w 0xdc03787aa9287 0x251628d854480df 0xc424a3c3a30c35 0x14dc39386450d7a) (w 0x252e2b787a29293 0x17d24a6c8370bc9 0x205c1ec494f8b92 0x1c0431f88c692a3))) (q (q (w 0xc0c180800e918f 0x18b433b815e92a7 0x7540aa462d8cca 0x1e544aac4d30cef) (w 0xdac415495790d2 0x1bc07e803312ae 0x25660ea814e92af 0x54188495b81ce)) (q (w 0x15cc4ab495d802e 0xdac2fc49579226 0x2586451847092bf 0x2024405844d12ba) (w 0x6424e84cf0986 0xd401c8771002a 0x258c2b8895e92c7 0x204401a80390ee2)))))))) (q (q (q (q (q (q (q (w 0x255e01c89570f96 0x257e26b857b0bf1 0x9441a24963922a 0xc3416f82e10fba) (w 0x11c438386470d7e 0x2024405800f089a 0x127426784c301ae 0x1e2c0e98155029a)) (q (w 0x24544b187fb0f96 0x1f9c1da87f685bf 0x1afc18682e105c6 0x245c47687070c8e) (w 0x20143ea81d302aa 0x245416f88110f2a 0xa0c0f9828485bf 0x23b61df807c899f))) (q (q (w 0x202248ac1d50f25 0x18b408849178992 0x5400c800109ca 0x6037803500ea) (w 0xcc3c9895b1031 0x1c1c000806f01fa 0x1d64ae86bf0c8e 0x403a84d3122d)) (q (w 0x257435f86470e0e 0x231c00040758072 0x1f4a088c0850106 0x53203ac95700ea) (w 0x20241b281d301ce 0x244a316c7fb0f16 0xe9430d407580ea 0x1e5227fc5cd09fe)))) (q (q (q (w 0x532340c78b0d02 0x1a04463c0e503aa 0x1bc3c9491386be 0x3f4019835f118e) (w 0x3cc3bb495780ea 0x15ec2fb47779182 0x1dde2ea87768bef 0x3c2b982530501)) (q (w 0x37449648c1906a 0xf52460c8bb1182 0xe743be876f0c46 0x18fc36c88c10756) (w 0x1ddc3b980010e02 0x17dc3bd88bb010a 0xe43b8806f0ec6 0x20c07e815900ea))) (q (q (w 0xd44ab80110066 0x7ec2dd847c8003 0x90c14384e1093a 0xcc41bc860f0bce) (w 0x1b0c36687550e8a 0xba4325863f0c82 0x1b5c36c86db0bfe 0xe441ec877d0eda)) (q (w 0x20d400783250756 0x1dcc2ea80f311f6 0x1dbc45d80850222 0xd243b585db06b2) (w 0x1d8c2fb877b0002 0x1d401c877100de 0x4404180fd02b2 0x186a088c03512ae))))) (q (q (q (q (w 0x173c27e87778756 0x444311877d1183 0x1dec00083590ede 0x255c3b887630bee) (w 0x1bc01c803500ea 0x1be27e861a8003 0x601b80010f55 0x5fc18388430cfd)) (q (w 0x20442b8818080eb 0x257a088c7cb0f16 0x1aec188418186d6 0xc1e0bf867f0c82) (w 0x4440c087d50f2a 0x5c00a80190026 0x44600080830072 0x186a16fc0fd05bd))) (q (q (w 0x24dc4aa45f78732 0xb7c07e81810faa 0x20c042811102e6 0x6400a80170072) (w 0x19da008c0110066 0x4440884d506d6 0x3f401c80330222 0x4462e7882e8023)) (q (w 0x17e216fc0fd1239 0x21ec23847638ae2 0x1c0c3b1849d0986 0x23bc0bf867f0c82) (w 0xd7c18282df1022 0x244a16fc0fd0d02 0xcc00882df02e6 0x1fc00a80190026)))) (q (q (q (w 0x3f404180370072 0xc1c3e940118002 0x1a060d2807c85bf 0x1f216fc2df0f25) (w 0x416f43c18782 0x4c00a80170106 0x1d6171807485bf 0x22ca3b7c297070d)) (q (w 0x13cc286487b85fa 0xf1403e48b383aa 0x22ce26988b291df 0xb7a47dc2e3061d) (w 0x139440542df9166 0x1afc3238707097a 0x244e171830f1167 0x245c33b88b30621))) (q (q (w 0x22e43ee46778cee 0xc1c3c5867706a6 0x1d41db87ec860f 0x244c3f640758ff6) (w 0x18b40e98155076e 0x1fec1b280750f16 0xcc16f87cb060e 0x5c00a80190026)) (q (w 0x214041803900fe 0x5e008800101fa 0x176c03ac9210bcd 0x5c03f81ca85bf) (w 0xc1e269803301fa 0x72a316c2330645 0x72e272880b097a 0x202407684c902a5)))))) (q (q (q (q (q (w 0x19fc32087030396 0x231c1af878b02fe 0x4c019830706be 0xe403f80150032) (w 0x4400080fd0106 0x601a8779002e 0x151a008c6f1086d 0x173446640158a3a)) (q (w 0xd61fd8544802f 0x17e201cc35903ed 0x43d5417f8ade 0x16ac3074001806e) (w 0x19043a285e6806f 0x1c1c48341cb8db6 0x1afc32086470eb2 0x1d1c38141f78d76))) (q (q (w 0x17aa323c759060f 0x215c18446778aca 0x16ac378c5370cff 0x1ac1e047038b4e) (w 0x22ce226848a8f17 0x103c49185bb0ab5 0x231e3a387589173 0xc22483c7510c55)) (q (w 0x47c491491385c6 0x18a43778436922f 0x1bbe075847e8c53 0x151a48ec2550ab5) (w 0x1164249492d8446 0x8d4200854a926f 0x114c2e049558ba2 0xfec2b5854a92af)))) (q (q (q (w 0x242c3c4495b8a36 0x257622a84808f13 0x8d4140495f89ea 0x259641e860c92c7) (w 0xc42385c75f0e15 0x20dc1844967819a 0x25ae2d3860c92d3 0x21dc1e8496d8a6a)) (q (w 0xc9a4b7c5ff0c1a 0x9f218ec31d0b72 0x20dc18543278ada 0x103c2b5855a92e3) (w 0x12c42f549738a36 0x25de08f834492eb 0x100a44bc1cd112d 0x25e6140854b004e))) (q (q (w 0x24b24bdc955046a 0x2242496c51b0ada 0x130c46f497d85c6 0x169c29a497f8b8a) (w 0x1d6439389818c22 0x1aec35e86410c8a 0x217e42f86708c83 0x185a4c1c3ff0a95)) (q (w 0x1c84339498589e2 0x4ec4c3c74b0ce7 0x261c09e49898bd6 0x261e02284b112ea) (w 0x1bd24c5c2490661 0x1c5431ac4370c6a 0x26364b885ea8deb 0x11c24b8c9710bcd))))) (q (q (q (q (w 0x15b42a3498f819a 0x264e26a85f49323 0x265625680450281 0x17d24cbc5750be1) (w 0xfb419649998986 0x14dc2d684709337 0x267e08f8496933b 0x2672452c8a50e01)) (q (w 0xf4a391c7010e46 0x1bcc21b49a18376 0x269627084749347 0x168c29b870508e1) (w 0x18fc3a185e90b42 0x248433b463f8e46 0x1c8e11c83248e0b 0x24861198359063d))) (q (q (w 0x17a234ec7470d39 0x191434f49a78e82 0x26a62b785f08c8b 0x192c2ee81091071) (w 0x20e607983208c97 0x21c24d5c9690bd1 0x229c0a049ad86d2 0x195632a8078935f)) (q (w 0x19c2324c6490ce9 0x1d6c39346718e8e 0xe161c280788ceb 0xcca393c2d900f9) (w 0x234a3adc1090bba 0x12ec2fa49b184a2 0x1844323846e9367 0x1a7e356869e8c8f)))) (q (q (q (w 0xd12356c5b108dd 0x84c41949b58486 0x414080885c9067 0x26e61708308936f) (w 0x11ba490c5d31241 0x103c49b49bb8b52 0x26f626885f8926f 0xba41e788670eb5)) (q (w 0x19d633a8534937f 0x27062d585af0c22 0x11ee23d85b70905 0xc72241c0cd0281) (w 0x218c2f349c3873a 0x1d5441d85e6938b 0x271e27a84de9077 0xc2a4e4c2e10669))) (q (q (w 0x265a4e5c141114e 0xe3c19249978b8a 0x1be421b49cd85ea 0x273e06289ca8df3) (w 0x25c24e8c3590639 0x1d5c38080d30d5a 0x11ba4e9c5e70e86 0x275e18589d59146)) (q (w 0x1724ecc4bb0929 0x52604a80230292 0x276e2db84db0c35 0x11b24eec51f0b81) (w 0x40409e48e991d2 0x95402c828293bf 0x278e084813c93c3 0x1a4f2c73f0dc9))))))) (q (q (q (q (q (q (w 0x65a4f3c74f0c4e 0x24724f4c06b03a2 0xdc4b8491d8b6a 0x27b614b81fa93d7) (w 0x11d401983e70869 0x1c8433787070906 0x33435c86bf0eae 0x1aec463860e886b)) (q (w 0x27be185859f118f 0x10d628881b10869 0x1fd44f8c3b50fc9 0x27ce185887f05c2) (w 0x17a42ae84b90869 0x1c84383846f0b46 0x1d0c25780cd0d7e 0xde221ac6b90eae))) (q (q (w 0xee419887f503d6 0x272c09e819b0226 0x12bc1f78417000e 0x3f424a49f5819a) (w 0x203c00c84b9027a 0x199c37289f507f2 0x10dc379873f0c5e 0x163406684af1042)) (q (w 0x17a430885910b2a 0x168c2d4844d089e 0x11d4237844b0b62 0x19bc3a187590e0e) (w 0x1d1c39086c30d9a 0x1aec35f875f0eae 0x13844f986b70d72 0x183a317c0cd095e)))) (q (q (q (w 0x20f44f546c39076 0x231c18546e58bce 0x1b942d289ee8de7 0x16942d189d68dcb) (w 0x18be31788029077 0x209a028c05112c5 0x113424648c78b22 0x27ae3a185ea92c7)) (q (w 0x15262a785b50a91 0x153e30785a908d9 0x1d1c3ab87590e02 0x282380c7450e86) (w 0xecc0c588ed00a6 0x7841b283e50772 0x1d020c5c603060a 0xb6c47647458e16))) (q (q (w 0xa74401818b13df 0x23b20c5c62f0ef2 0x6241d949f3888e 0x14c1f281570772) (w 0x141c1b288ed05b6 0x180c18288030a0a 0x18bc0c58779053a 0x62e22385108313)) (q (w 0x1f2282c3bd1005 0xb8444849f585b6 0x86410587a893ef 0x2704320830893f3) (w 0x159425589aa93f7 0x27fe4f9851093fb 0x7844fe880f09a6 0xb842ed820b0ef2))))) (q (q (q (q (w 0x141440187e50f56 0x1f20c4c62f0312 0x136c249462f835e 0x45c0a644db881e) (w 0x1d56495875493fb 0x1522495c44d08dd 0x46424a4a01845e 0x16b423285369407)) (q (w 0x1b84360885288cb 0x1b062ed85e50e9a 0x113425088e90bcd 0x2816207849291d3) (w 0x12bc3bc81e113fd 0x10d41854a07893a 0x27fc0f08779019a 0x10d617084e10972))) (q (q (w 0x1c1c39086bf0615 0x113417089d69413 0x158410989aa9417 0xf92506c2e10bb6) (w 0x13cc3c94a0f86ca 0x10d2509c0d31423 0x208425c89ff0a0e 0x13845038a131416)) (q (w 0x16a42958610886b 0x1c1c2f4846f08ea 0x1d1c39087430eb2 0x1ae435d86bf0eae) (w 0x34c17085db0616 0x1f9421a88028a0f 0x27fe035818c886b 0x281e2ec85db0fc1)))) (q (q (q (w 0x1962505c2130f7d 0x7840c546598e66 0x103c24c4a1389a6 0x285e1218330942b) (w 0x183a509ca1311d9 0x34c3794a19907a 0x286e16c88ec8de7 0x1e4329874f0d05)) (q (w 0xf9c50087aa943b 0x11d42ae85650b0e 0x1d6438385e90c22 0x1d5c3a387210e86) (w 0x209c35c86bb0d7e 0x12ac06985070616 0x1fd440787930bfe 0x13842ed82e10772))) (q (q (w 0x10d440184f30fca 0x141e2af85e8886b 0x6260c484350f81 0x209a21ac04d0299) (w 0x1640ab46b98426 0x1c1e08f84988d77 0x622356c6ad0615 0x57c1bf41898a0a)) (q (w 0x1cde3af87368e8f 0x1a3250fc5650bd1 0x1c10e86270e9e 0x28860ec89248c4f) (w 0x7ea511c5af0a69 0x26c3574a258a3a 0x1b363af86cc8137 0x14ea369c6e10da5)))))) (q (q (q (q (q (w 0x209a3a4c74910aa 0xa6c15a4a278ac2 0x18ae31580069453 0x200a515c1590325) (w 0x139c3794a2d8772 0x1c48386648de7 0x196632c80788ccb 0x241e22681090915)) (q (w 0x2322517c9bb0c1d 0x175446248c98b8a 0x237e2e288de918b 0x257a2fdc2f70bf5) (w 0x17444ad495f8b9a 0x23ae02c88ea92b7 0x28024e3c455138d 0x12bc2414a018ada))) (q (q (w 0x241e25189068907 0x1a43ec4d110f9 0x18cc00346398c72 0x1e31b80068c67) (w 0x8231bc63d0041 0x195c03c40218c86 0x190e32980788c7b 0x22a03cc65b00f1)) (q (w 0x198c054408b8cbe 0x2a633080a88ca7 0x7c232bc68b03e1 0x1bdc21b41f18d12) (w 0x16163978584886f 0x16ca32dc7390b65 0x1cf42ef45b38e76 0x2a63af80a88bbf)))) (q (q (q (w 0x16120f8c75f03e1 0x1cd401045858ebe 0x197e39086ec8043 0x22a330c7210e19) (w 0x1c84329408b8e42 0x198e3ab86ce8ca7 0x195a31bc7570c6d 0x1d5c32d46578eae)) (q (w 0x1a2637086b08cb7 0x1c5a345c6e10d41 0x1d3c32146a18e9e 0x18ae3a8862a8c87) (w 0x1baa008c7510021 0x1cfc33346b18e7e 0x1a4e39f86928ccf 0x177a367c73f0e59))) (q (q (w 0x1ccc31945df8e7e 0x1e38e80068c67 0x10da03cc71d00f1 0x1b5432644378e3a) (w 0x194636a86508c9b 0x19ea335c6d50cd5 0x1b54343467b8daa 0x1aa636a86a88d0f)) (q (w 0x241a31cc6d50c71 0x15944c346d58bba 0x1bae17083308dc3 0x1e42376c2e10665) (w 0x120237bc77f0426 0x268a386c5b90b7e 0x184c30684e90bfa 0x4540b780b28e2f))))) (q (q (q (q (w 0x15320b7c30308ae 0x145c39b471d8ba2 0x1cb628a87368e43 0x1cbe17282e70c61) (w 0x1dd2399c5d11061 0x1dc239ac4a50962 0x1b1239ac735115e 0x1bb418587398d66)) (q (w 0xb5c13d473b85c2 0xd1408d807d00a6 0x46e17d821f04a2 0x3f40a7827702a1) (w 0x4b213bc243066a 0xde217dc1ab015e 0x92414483310b3e 0x83c138473d85d2))) (q (q (w 0x26fc25d88148e7f 0x195a3a7c1bb0592 0x7fc14583310b42 0x1cf417489b7048e) (w 0x11401f87b90fda 0x19c409d81410076 0x1b6436d88650d9a 0x31c0dd83d30dae)) (q (w 0x1d5e2c385348ea3 0x1d7e12381ff04d9 0x26dc12482c304dd 0x22be174864a9063) (w 0x1143fd890b0f95 0x424457866d027a 0x17241ae85f4915f 0x242e2e1890a920f)))) (q (q (q (w 0x261e3f587f90f8e 0x1f5a518c3ef08e9 0x26da519c5c30b92 0x12ec3c74a35848e) (w 0xf4436b88650eb6 0x12743a8878705d2 0x208a3c3c4d10592 0x6ec3a889bf0972)) (q (w 0xb243c387f70f2a 0x12ec47349bf893a 0x4f4325866c91cf 0x127445788e6946f) (w 0x42451b48af818e 0x204c02284bb104a 0x31c519849d115e 0x1e243c148af85d2))) (q (q (w 0x22be26888ae8f13 0x1e264c38a330f12 0x1e244c388af0f2d 0x22be1248a348f13) (w 0xfbc01e820d0c6d 0x1d4231bc0d100c6 0x1d463c0849d09a2 0x1f1c473c3a90c35)) (q (w 0x1da647387688f8f 0x239e3e584bf0f9d 0x17d251ac2c907a1 0x16ec2494a3786da) (w 0x1e1c3a7878c9473 0x1d44286474f8a1a 0x1d3e3bc874f0f76 0x1fbc3b689bf0a19))))))))) (q (q (q (q (q (q (q (q (w 0x1f4a3a7c74f0f6a 0x1d3c30d87518756 0xea451b474f9466 0x28cc1e583290c36) (w 0x265447347878e9e 0x1b6c43286710eb6 0x31c0dd89a10dae 0x186c1d487cd0f06)) (q (w 0xba43a78a330f0e 0x1c35382928f07 0x28cc3c187688f0f 0x1d3c51987c70e9e) (w 0x1e0e1d6861a8ed3 0x1d3e519874f0ed2 0x1da617b8225063d 0x1f1e2b784bf0be1))) (q (q (w 0x1e0a3a7c74f1059 0x1a9414947838b86 0x26843c946a582be 0xc2a473c6b30db2) (w 0x31418549bf819a 0x239c4df878d146f 0x1e0e17087790f06 0x28d436c86b31121)) (q (w 0x1f02473c7670f1b 0x1acc36c8a3b946a 0x26fc44887ba947b 0xb843c188e7147a) (w 0x1acc36c83d08f07 0x1d3c3c1882c8f77 0x1e0e06e800e8e9f 0x1d3c41548e781de)))) (q (q (q (w 0x1dde2e787768e9f 0x143251ec5c30c35 0x186c1d58a3f8f12 0x1ff62e187fd0f92) (w 0x1f3430d83a5147d 0x1ff62e187fd1216 0x1ef4485c4bb0a19 0x21f42864a3f8eb6)) (q (w 0xab40ba8179132a 0xfbc01041758b0e 0x202c31e80450c62 0xa8443ec4bb09a2) (w 0x57414581750596 0xf8c1bd837902b6 0x21f403189b682eb 0xab2150c1050202))) (q (q (w 0xa84030c2cb00c2 0x167c39d86eb048e 0x1cf43c9850d02ea 0xf8c3ad8a3f0416) (w 0x219436686731102 0x26fc35b86bf0d7a 0xe941d182e9019a 0x170c30b85870c36)) (q (w 0x2a20bac8031032 0x1ff2054c44f0202 0x5d63a7877902ea 0xc32150c5870c39) (w 0x286c1f247398e72 0x5d60ba882a8e7b 0x21943ad890b0fe1 0xb84066830d0d6e))))) (q (q (q (q (w 0x170c4a387b50416 0x1fdc3f7876d130e 0x5d63a781750fd6 0xc7c0fac1f50b81) (w 0x37400782f709ba 0x1e240cb819301de 0x17d41f288ed0122 0x28cc40387d706ba)) (q (w 0x13741ce878889bb 0x28cc3eb835d0bea 0xfb44ce44dd900e 0x1ac420547898ac6) (w 0x192c35b47d78c7a 0x1a0a3f5c2e90c97 0x6740e185010d42 0x4f409d86d5007e))) (q (q (w 0x128c36486730cc2 0x1fac4df46838212 0xba426e890b104a 0x20743be87f9105e) (w 0x26ca0bac74f02ea 0xfb429b44dd869a 0xd34179831e8d43 0x3400580f88e9f)) (q (w 0x146c2b4854681f3 0x1fde42684748fdf 0x4f23fec70b0cd9 0xc8c1a280b501fa) (w 0x9c413781fd0486 0x83c29a480785e6 0x1a2c324880690fb 0x201c022880e928f)))) (q (q (q (w 0xf6436d86710d3a 0x6ec2ae834d0b86 0x13443e087930592 0x127451e83a90756) (w 0x1f941a685f50be6 0x200a403c7790b86 0x1f4c4038a3d073e 0x254443f480782ea)) (q (w 0x261e2cc861692a3 0x21fa50dc69f04e1 0x1fd451fc0cd0f76 0xb244c387c09483) (w 0x1e4a4c3c5c31482 0x82c5054a41875a 0x158c32282709417 0x259c3f686bd008a))) (q (q (w 0x1fcc10985f109a2 0x1fb64c385c3147e 0x28fe0dd8a410c35 0x26542f884d1101d) (w 0x170c43f86bf0ce6 0x170c51f87f5019a 0x1e2426887b89483 0x17c44408855093a)) (q (w 0x1efc43f86bf0d7a 0xb2452087b51416 0x3342e189870fda 0x1fb62e18a3e8f73) (w 0x19cc4ca856f101d 0x3343fa887f0d7e 0x11450d47ed8fda 0x203c43f82c90416)))))) (q (q (q (q (q (w 0x15742ba87f50f82 0x282c3dd89668aeb 0x1e222bac0cd0aea 0xb243e04789895a) (w 0x1ee43f685750f77 0x1ee61a885f28aeb 0x113c0ae80ff0ca5 0x268c37c86310c76)) (q (w 0xb8c1458289051a 0x12441a240ff819a 0xf941dd87268513 0x19c03180fe8777) (w 0x1afc03082ad0552 0x82c4b386bd07c6 0x18e1de87e480c3 0x220418685b1131d))) (q (q (w 0x14dc3958729115a 0x15d4031880280cf 0x3fe0ba8779100e 0x5d606281bb12a1) (w 0x3ea07fc0ff1031 0x3fc4154575815a 0x194e17189be81ff 0x20b2394c4d1132d)) (q (w 0x8dc18e40ff81fe 0x3fe07f87aa8fdb 0x80c28b84650e6d 0x28740e1480785de) (w 0x113c332811292a3 0x166448c4665889a 0x261e16383d09233 0x13b24cbc1b707a5)))) (q (q (q (w 0x1134272846f0872 0x1964388871b0a06 0x1c5427645038c86 0x10e423847118c6a) (w 0x28fe008871588de 0xfe2520c43b08e9 0x18e437182ef0e42 0x209a390c6f90c52)) (q (w 0xbcc1b845998b32 0xc82521c325063a 0x1c42522c2f3068e 0x80c29a4a478e2a) (w 0x292e2ed87c49493 0xf62526c3ab0f25 0xea452681bb0f76 0x17ac3a688511006))) (q (q (w 0x173c30d839f095e 0xab40bc837a949f 0x19c4237814104ca 0x168c36686ab109a) (w 0x1b6436d85a50b3e 0x1eec1ec80750dae 0x1f042c384af0376 0x293c3c988030c2e)) (q (w 0x186c1cf83a90756 0x176445943ab8b9e 0x22b432987d28f77 0x22ce25785eb0e9a) (w 0x12e42864a4f8756 0x203c529c82114a3 0x1f4c17189710bb2 0x293c2b283ab095e))))) (q (q (q (q (w 0x2936526861a8757 0x3343e98a4f8b9e 0x5021d5c3ab018e 0x26d252ac03f0372) (w 0x1fd2136c26d01fa 0x28d207fc0ff0756 0x3fc3bc43ab90a2 0x29c1bf40ff9032)) (q (w 0x9c40f4826e936b 0xc252bc63104df 0x1c5437c403180da 0x9c252cc5a90c02) (w 0x1a252dc03b042a 0xa2c15482a7087e 0x6fc31e41ff83fe 0x3fe07f882c854f))) (q (q (w 0x297619888af0665 0xf4252fc4590b81 0x3fc3d54a6190c2 0x221e05a888681ff) (w 0x298e28d856b0a8d 0x1f72524c5171491 0x29962ed8a0714a2 0x2972533c2f9001d)) (q (w 0xdea534c03f0076 0x113c5348113033e 0x11c427285b10b46 0x18a433586e307f2) (w 0x19ae01d84af0df2 0x1e061ce839b0f01 0x2022275c6f509d5 0x1ac48f46f58962)))) (q (q (q (w 0x247e2d283789013 0x29a63c983a70f81 0x29ae16781bf07b1 0x29b62e982391485) (w 0xc924dac2f11369 0x8e40368a6f9176 0x1f0441381970ba6 0x201c4244a718f26)) (q (w 0x65c40487e50bb6 0x201e05a87930f82 0x10de2cb84370e61 0x18aa169c6b505a5) (w 0x8544ce45978402 0x1ad618d884d07ea 0x2654238819b0cc9 0x199625783ed0dc2))) (q (q (w 0x3fa398c6a30ca9 0x17ac3a188751082 0x113c3a34809895e 0x57c1be47478b62) (w 0x19e43a3873705e2 0x1604366891f0cb2 0x235427385ff0afe 0x29ac4c3899709c6)) (q (w 0x17ac3a0874d10a2 0x145c3184679895e 0x19e440147479346 0x1d3233cc0ff1012) (w 0x20262f583ab8756 0x50409d89950cd5 0x7fc318466b895e 0xb0c33580bb0196))))))) (q (q (q (q (q (q (w 0x19444d1863b0386 0x18e2328c6f90d0e 0xdec01d828b05e2 0x66c0cc813d06fa) (w 0xdf637c84af0cd6 0x18c4177828b06f1 0x268c1be80bb0196 0x91414781f086fb)) (q (w 0x113c298863103e3 0x11d435a85b10b5a 0x7c2122c84d08de 0x18c417782030a2e) (w 0x7c612280bb0196 0x504298808704e1 0x183a122c03f08ea 0x21d407f85ff0cf2))) (q (q (w 0xa3e25785eb0e86 0x299432d82e900c5 0x176c3f242ef877a 0x1b840cd89948cf3) (w 0xba408283328d0f 0x297248fc063020b 0xba44c54a7385d2 0x29d61de86789317)) (q (w 0x29de40789731041 0x14ca53cc07f11d9 0x29cc0314a7b8a2a 0x176c33282ee94e7) (w 0xbbe42685a10b46 0x1d04332c86514e5 0x1d3432486b505de 0xbbe25785eb0e86)))) (q (q (q (w 0x17ac3a188751081 0x1a1c1fc4a73895e 0x19ac34286e30386 0x4f2343c0110c52) (w 0x1a1c01d81c30336 0x12bc00886850cd6 0x6660cc837a8d0f 0x1a1423881c30b62)) (q (w 0x12bc008866b0d0e 0x118453287208d0f 0x14101863f0f12 0xfc4ef4005895e) (w 0x1417780630c62 0xc6c3a089a3077a 0x1ad4426874d0c92 0x17fc25785eb0e86))) (q (q (w 0x16539858f0b12 0x268c0f8891f11a9 0x1924122874110ca 0x11bc2d1874d0d16) (w 0x12bc2f58743109a 0x29cc2c78589000a 0x7c62ff8898800b 0x1405d80cb100d)) (q (w 0x16442c4858f0f02 0x29cc18d87410bfe 0x17ac3a1887503e2 0x113c32d4005895e) (w 0x219448f424585e2 0xba41bf42ef8e82 0x1a1443c806302be 0x199401d81410386))))) (q (q (q (q (w 0x29e425783cb0d9a 0x10dc2bf8581048a 0x1d0c3a686490e82 0x12bc2f58a7505de) (w 0x8344da86308387 0x9bc138813d054a 0x19ac3438087007e 0x1d0436688651346)) (q (w 0x21343a686490d16 0x163425785eb0e86 0xf2c2ff84e30386 0x1d0c43a81f114e6) (w 0x183c00284af0bd6 0x17ac3a188750bfe 0x1e0453841c3895e 0x9161be8650841b))) (q (q (w 0x91401f82cb14ad 0x138c106858d1346 0x1d0436688650bfe 0x1d34324868b0d12) (w 0x21d40f883cb109a 0x2d425785eb0e86 0x70c30780cb0176 0x21d41478a73000a)) (q (w 0x17fc25785eb0e86 0x7fc315400581fe 0x1600288188387 0xf4a0ffc3470775) (w 0x143bc41998332 0x163bc88191166 0x1fd2106c51510f9 0x113c2384005800a)))) (q (q (q (w 0x65c03588ec84df 0xa9611c8a62851f 0xf9c177c51b0a95 0x8e453680b508e2) (w 0x179c2d188270ba6 0x17843ac8307117e 0xbc625785610aba 0x209c40785d30549)) (q (w 0x17fc178860d0b0e 0x65a152c5610aca 0x1c6038800f01ba 0x23542d0828d0b09) (w 0x29ac4c389970bce 0x1d743ac8851117e 0xbc62ff860d0ea6 0x3c06e816b0321))) (q (q (w 0x161c531823d0452 0x139c271879305e2 0x70a06ec4af0ba6 0x193c23780bb0196) (w 0x190c32a81bb0b46 0x261c4cb83d90bce 0x1a2418388bf14d6 0x183c3ae875910a2)) (q (w 0x209c40782c901ba 0x12bc2ff88030f82 0x142b08565054a 0x1c206ec77901fe) (w 0x9141ff822900fe 0x24da038c54514c6 0x139441081c38972 0x21d40f88a71016a)))))) (q (q (q (q (q (w 0x176c2f38743109a 0x7fc2a587e507ce 0x174c407829d0472 0x1c20ffc8270a36) (w 0x1e4c2c385950b1a 0x213443a81f10c1a 0x219436686890c92 0x17fc3a0874d0e86)) (q (w 0x1f04413851b0ba6 0x91653a85e680e3 0xf2c40781ff00e2 0x15942b0855d095e) (w 0x3fc00280dd0ef2 0x3764b285e680e3 0x11d2038c0711031 0xf9c0ffc759060e))) (q (q (w 0x152c06384e703e2 0x174c14e823914d2 0x16542c686f8854b 0x261c306863b05e3) (w 0x6dc0df885110ea 0x179c03a874d0e86 0xb2452888210bb2 0x203c28d82a50f82)) (q (w 0x12bc2ff8803104e 0x15742b0856500e2 0x179a152c0ff000a 0xc1c45f846f0b46) (w 0x31c27381f10eb2 0xa941ce8793095e 0x20643bc807101fe 0xa962db854480e3)))) (q (q (q (w 0x12e420785870926 0x263c410860d07ce 0x168c2ec88810eb2 0x21fc4b886bf1086) (w 0x203c06682e30a36 0x12bc2ff87d3104e 0x1de42b285610aba 0x1407f80711032)) (q (w 0x117417c85c0800b 0x1600287f480e3 0xc8411b82250f05 0x17241a682f30e9e) (w 0x896251892a81ff 0x248a196c4a30659 0x226a1a3c12308b6 0x156c12c800b03e6))) (q (q (w 0x1b221bec51b0b8a 0xe6c39e437f8cc2 0xdf62b4837c8777 0x118606381bb1329) (w 0x16040af867b0df1 0x11b22c2c37906f6 0x4f2328c5330b5a 0x21b232dc471114a)) (q (w 0x12ec2f846618b92 0x19ae12c855a8ccb 0x11fa33dc35d0775 0xfec2a585b50b76) (w 0xbb431546858ba2 0x40c42e468785d6 0x162c10646c9820e 0x1c86277850c841b))))) (q (q (q (q (w 0x1cf623e802d0809 0x49a3a7c94d0615 0x84c0334781834e 0x1e0e456831080cf) (w 0x16bc2d689610619 0xc7a033c21300ce 0x1e2611582f5071e 0x22c2093c1af024d)) (q (w 0xdfc36a48078b8e 0x86c186437f8eb6 0x21f611989d090db 0x156a459c5bf08f9) (w 0x884007491f8a36 0x2536278861a9257 0x17ca4b2c6db079d 0xe7c49049958aee))) (q (q (w 0x26d626385f49243 0x4ea4efc7370d6d 0x13442f84a57914a 0x19e066806694c7) (w 0x1cea532c4f11479 0x131c2f84a6d819a 0xcd446b813c94e3 0x75c16d83e494e7)) (q (w 0x14d42d7875a94fb 0x1a6434d88650636 0x132c4d4469984e2 0x221617088848d37) (w 0x297253fc5710be5 0x11e2540c5b10b46 0x11342444a8388a6 0x190c3278068950b)))) (q (q (q (w 0x193e27c850c80d3 0x28a2543c4fb08f5 0xa02514c22d00da 0x1202544c0230056) (w 0xfb40334a8b87ce 0x2a362c489a280cf 0x183c4df85a913a9 0x1ab24eac0cd006e)) (q (w 0x1d743ac88ad060e 0x29fa356c0cd13aa 0x24761aa8571123a 0x27562e283551329) (w 0xc224dac5c71369 0x2e41854a239446 0x195431e862b0e5e 0x2a4627d850c951f))) (q (q (w 0xc4418480c90e5d 0x2d4270847c8193 0x6ec4d783109527 0x17142fa49af818a) (w 0x2a5e26a88de952b 0xdac4cac5c51329 0x2a6e2d5860c9533 0x234254ec6db07a1)) (q (w 0x18aa54fc0f308aa 0x2342550c0bb0196 0x16c42464aa381e6 0x116c0934aa5866a) (w 0x183a093c4930932 0x2a2a24cc30b1526 0x91c42e4a8b89c2 0x22a44194a938492)))))))) (q (q (q (q (q (q (q (w 0x2a9e38c85009153 0x131c554c5710be1 0x1da556c5c71557 0x16443f94aaf8ae2) (w 0x12ec5544ab18f6a 0x17f42c6860c9567 0x114c25b847c956b 0x169c3084ab78b8e)) (q (w 0x2aee0b384de9573 0x1c1a01ac5d10069 0x74c5074abd881e 0x2afe27a8910941f) (w 0x25ca560c5cb0c35 0x71c03e4ac384b2 0x84c29d41c783ae 0x2b1610c89aa83af))) (q (q (w 0x14da563c2090c61 0xc2a564c3090b5e 0x25a42f24acb817a 0x16842d785610426) (w 0x2b3e42883d0959b 0x1252349c6930c79 0xf9c4a44ad1823e 0x252623e8479016a)) (q (w 0x22aa569c09b02ad 0x16942f34ad5881e 0x1b6c35988bf0616 0x95413f4ad78db2) (w 0x23d61a988f495b3 0xc2256dc24d0a69 0x1b8c1fb4add806e 0x1e0c3a646e393ce)))) (q (q (q (w 0x24262c389088f07 0x8642c88a9b0611 0x18342748a8c9537 0x16ac17280370c62) (w 0xc4418480bd019e 0x239608b88e4951b 0x2b123a3c5150e8d 0x17a2562c5db05c2)) (q (w 0x2b7e2d285af15b6 0x2b8623885ad0a65 0x86456f89690bd5 0x16243064ae38b22) (w 0xe9c44a4ae58bfa 0xe6c1b84ae78baa 0x26aa574c3250646 0x1e72575c2e10bb6))) (q (q (w 0x2b426f4aed8416 0xd6c47f4aef88ba 0x8a447c48ff85f2 0x109420848f98ba6) (w 0x58611a8160884b 0x2400682d70481 0x109446982810506 0xa02212c3450922)) (q (w 0x19a04bc27d012e 0x892033c4ad0ac6 0x8c0aa449189ce 0x12cc4654af182a2) (w 0x268c148863c95e7 0x39c266847a8523 0x6ae0d5812895eb 0x11f257bc3a70639))))) (q (q (q (q (w 0xe7452248c39186 0x2be6270861a948b 0x109218cc2f70631 0x8d4142442584aa) (w 0x2be05781aa95f7 0x15120d5c2550689 0x16ec2404afd8b0e 0x26c257fc95501e2)) (q (w 0x9414149b185fa 0x25c16e4b0184fa 0x101423f4b0384fa 0x100427b8afe960b) (w 0x213443a854e95ff 0x20d42df83228a9f 0x1c943284b0788ae 0x19463088759060e))) (q (q (w 0x113427380c70c8d 0x2c260e383e48e4b 0x247412a82890821 0x2c2e0d783448513) (w 0xfae1f583f11091 0x2c361ca81690329 0x126e22d81230935 0xbba4d8c00d1361)) (q (w 0xac42ce42ef805a 0xb6c0258284961f 0xb4055800e8097 0xa02588c47908fa) (w 0x247a02ec09700ba 0x15e402840978ada 0xa0612a809680a3 0x247e31d871f0a01)))) (q (q (q (w 0x2c4e1f8821b0a6d 0x1ec029812d02a9 0x2c5e4418612962b 0x4ea58cc5a90c19) (w 0x8c4191485f90be 0x1a7c1844b1b81d2 0x1d6c36585b28d3f 0x33439c8334963b)) (q (w 0x36c0b7473985c2 0x16662cc87c082df 0x1a6a3f7c5c50fdd 0x12843dd469b8b8e) (w 0x2c7e2e185c08f77 0x2a2579c5cd15e5 0xb8c51b40a985da 0x3fe1d380fe946f))) (q (q (w 0x2bfa590c5db0bc9 0x130448b4aff8ba2 0x146028897a922f 0x28a208dc3530235) (w 0x2c44e497b8016 0x230e2ea88c2913b 0x2bca514c5bb1621 0x2ec0544af388a6)) (q (w 0x23a62ec88e88153 0x28a244ec5cb1139 0x16ec1524a298b6a 0x2c460b684de854b) (w 0x27b239fc5630e7d 0x27b6180851f043e 0xcca34ec69d12c9 0x28740e048d791ae)))))) (q (q (q (q (q (w 0x259625e850c8383 0x84610882010c61 0x280a50ec6230bc9 0xfb43284a0388b6) (w 0x13542fc46518b22 0xfe01f813e9647 0x2b82592c2290649 0x1c32593c3ed0956)) (q (w 0x3342374b298802 0x5b44a9876e9657 0x33c397476f872a 0x2cbe17a8320965b) (w 0x1acc43a80370615 0x2cce2cf860c9663 0x2cd64138563101d 0x1d6a3b7c00b0edd))) (q (q (w 0x13ec2854b3785c2 0x1eac35c87d29673 0x2c8417089688d73 0x27b612989ec92d3) (w 0x123259dc35712ed 0x1236251844d0212 0x25b259ec0670fb9 0x1af442188550eb2)) (q (w 0xcdc2d2832e967f 0x214a19bc865065f 0x289c4154817902e 0x12ec2084b418f56) (w 0x29f41db4b4389a2 0x173c18c438b8716 0xda44cc4a7d86b2 0x2d1616688d49333)))) (q (q (q (w 0x12ac1f687490bd1 0x3cc2ea8a448e93 0x2d1e1cf861c948b 0x10125a4c22b13a1) (w 0x11f42a1802f0852 0x8e44e644298902 0xd2c19045438ba6 0x82c1884b4b85e6)) (q (w 0x20e62ea8838969b 0xc724e1c0e51385 0x115c0074b4f81d2 0x2d4e114823d16a3) (w 0x140a5a5c0e51695 0x2cb418845039542 0x22562ea8894965b 0x184a391c5d30e45))) (q (q (w 0xe9c5a54b5589d2 0x21760f4885c9697 0x10d2536c10914d9 0x8c45a7443581fa) (w 0x187e1cb861e8463 0xa225a7c3ed131d 0xd5453f85f90b72 0x2d5e1fd847a8513)) (q (w 0x9c25acc5991059 0x206234fc5a50d3e 0xf9c57e4b5b80ce 0x2524229882095fb) (w 0x273a4a4c5a10426 0x246c08949cf8376 0x203a48dc0a702be 0x207a5adc82716b6))))) (q (q (q (q (w 0x2d76405881500ce 0x19cc322826d0279 0x169418686bf0d7a 0x13cc22c8b1084db) (w 0x2d41f388f6861b 0x16842d28ab708f2 0x2ade25b84530b8e 0xa0a4a5c5711295)) (q (w 0x2caa5afc099013e 0x17d2595c5a3095a 0xb423e4b618b86 0xe6400b4b6388f2) (w 0x9c011847a96cb 0xc9a013c22d04fe 0xc044ee432782c2 0x216642c830896cf))) (q (q (w 0x156c23b833b163d 0x12dc208851b0a96 0x185a58fc5f10996 0x150627a847b0a82) (w 0x27e64fc8a0b0f31 0x1502466c3ad1199 0x1bda2a0cb1f0bde 0x7f42a089f9119a)) (q (w 0x1ae43ab88468a83 0x1af442a85a1104e 0x1f942ee88208def 0x2d406285408eaf) (w 0x15062d2830b0612 0x1f024fcc33f13b1 0x26bc1648793119a 0x1502505c0450d3e)))) (q (q (q (w 0x157446f83050dee 0xc141b6882d0be2 0x201a2a0c3cb025e 0x17bc28d855b0676) (w 0xcee26584b70822 0x1ae44078b351415 0x132c19d83050f56 0xdb44168541093a)) (q (w 0xcee1e5812f060a 0x132e3f185dd103d 0x15063ee85dd1015 0x126219dcaab0675) (w 0x167c2d286b310ea 0x3c40f3800e8933 0x26bc09e87930d92 0x11ec2538457016a))) (q (q (w 0xf9c270894908f2 0xb1c58985370c1e 0x19cc42a8759059e 0x1afc35e88430d3e) (w 0x1ae44078309008a 0x16942b788270f56 0xcec18285a10b3e 0xcee46f85f10aba)) (q (w 0x2d4364ca870f25 0x1bde2d289cb135e 0x129c410845313f1 0xf3429b83e70dee) (w 0x11435e869f10aa 0x1eac35c880f0612 0x16842d2856f104e 0xdb446f85f10aba))))))) (q (q (q (q (q (q (w 0xcec1e5812f060a 0x11ea19dc4c71552 0x17743ce43cd89c2 0x1bde3d087a706a2) (w 0x1f8e40083510995 0xd443ab84ef156d 0x15a440188270d72 0x17c42ae833b060a)) (q (w 0x12dc5544807898e 0xd9c3ed85dd0ffe 0xcee19d880706aa 0xcec2b4856f16b5) (w 0x202e2d289ce900f 0x17c234ac3ad0d29 0x12b45a74807900e 0x237c3d4894b1293))) (q (q (w 0x1e944df86bf1102 0xcec2d185a5100e 0xcf42ad48078be2 0x20624a5cb43067b) (w 0x17bc4a549cf8676 0x1a7a4fcc8070a36 0x2d6a34fc20b0592 0x27e4403833b09a2)) (q (w 0x252426887a29417 0x1ea44df86bf1102 0x168c2d28a0b0f4a 0x1e8e4fc88070676) (w 0x1f7c2ee86651029 0x1e8c40385ef0676 0x13445a1837c902b 0xcee3d188070676)))) (q (q (q (w 0x19942a080670fc5 0xf2c40385ef09a2 0x4bc18287a306da 0x1bda19dc8150676) (w 0xdb41e5833b0cca 0xc1440385ef0f46 0x2c426f433b825e 0x1bde2bd8a628bdf)) (q (w 0x146c04b82730a95 0x10442a089490996 0x263c1f386650b46 0x22042d185f1093a) (w 0x16944e789bf0d7e 0x15c419d83550dee 0x26d45ad433b8676 0xcec2f988c90ade))) (q (q (w 0xcec2f985710f56 0x132e5ad87aa8677 0xcec2a0c5c31059 0x1e4c0e4850c8def) (w 0x20ec27084e70f47 0x206441080cd0946 0xcec2f686f70b8e 0x1f8e2b789bc8def)) (q (w 0xcec2e385c516b6 0x2472403c7ab0dee 0x15c42fc8925084a 0x4bc1828757084b) (w 0x201c19d85c50b72 0x281426546f78dee 0x171c2db86f70bda 0x132a403c33b0b8a))))) (q (q (q (q (w 0x171c2e285f90ade 0x1bdc25d88070676 0x209c4a4880e8997 0x26fc35f8881100f) (w 0x17142d185a51032 0x17b4502833b0b8e 0xcee19d85b70dee 0xcee19d87630995)) (q (w 0xcee19d84bb0ded 0x2b52249c4bb0925 0x159440744cb896a 0x1bde1fe847a8bdb) (w 0x20aa133c26707b1 0x95c46948158676 0x23362e688cc91a7 0x1434055818701ed))) (q (q (w 0x2bcc24a8b630c36 0x3de22984b309f2 0x3da48ec5d91041 0x247440c80f78b9a) (w 0x2054416812f060a 0x20842658818939f 0x282e59f830893f3 0x1ae24fcc5d913f1)) (q (w 0x22b424c83090ba2 0x12cc33b874d0e86 0x208440c880f08a6 0x27e42ec83050b4a) (w 0x19de40a89cf0c46 0x1f9453b83431429 0x10ba4e7c4b90826 0x1f413684470066)))) (q (q (q (w 0xf1c31f834107ce 0x209c35c840f142a 0x3342ed87e5144e 0xc141b988150cee) (w 0x273c25c812f0676 0x20542ed85d9123a 0x13842cc861684db 0x172c022883b0d3e)) (q (w 0x3342f6882d101e 0x117c1368b5b0a42 0x2812136c8150cee 0x99c4e543418972) (w 0x294c2f642678b4a 0x263427082670362 0x9b431186e515ae 0x17642d28677019a))) (q (q (w 0x27e2133c803102a 0x203c40a8267095e 0x1eac40a82670962 0x9b6126853684cf) (w 0x16662b285611019 0x1f9a31fc3bd0fd1 0x19de19d85dd077a 0x1c8234fc40f024d)) (q (w 0x19dc41184b3039e 0x137a33bc33b1036 0x1a7c40846e588b2 0x13844eb8b2b093a) (w 0x22041bd81590dca 0x208c35b86bf0d9a 0x1f9c3fa85dd10fe 0x167c2d283bd0772)))))) (q (q (q (q (q (w 0x19dc066812f0b46 0x99a33bc2670676 0x99e33b85db00c6 0x170233bc3bd0f39) (w 0x21ec2e0469f88b6 0x15b428d89550dcb 0x209c2af880e939f 0x954580887a93f3)) (q (w 0x246e0cf891a94a7 0x264007821f04fd 0x72416b8b39004e 0x2a1e27d855300fa) (w 0x95424a8123024a 0x2aa625988ab08a6 0x13e426284470a11 0xeb42cd4aab924a))) (q (q (w 0xce42a885c0956f 0xcc13d827f08aa 0x213c40582b10566 0x129c04b8ab70f2a) (w 0x186c55588110822 0xc1427c85cd108e 0xcec411826704aa 0x213c159827e8aa3)) (q (w 0x111c28781d90136 0x249412a857300ae 0x20a2555c61b0c2e 0x20442088949012e) (w 0x137a414c33b0b46 0x5644148aab0b6e 0x22041e187f506f6 0x1adc35f84e10d9a)))) (q (q (q (w 0x33425189bf1076 0x169441185511036 0x99c12a83050b3e 0x13b22a8c33b100a) (w 0xdec38a829102b6 0x20ec366888106f2 0x1fc25686b70d7e 0x1c4c06689bf0fea)) (q (w 0x206c1e189251022 0x121407b81c30bbe 0x168c2cf85a50aa2 0xca419d812f060a) (w 0x3dc410415b8c06 0x3de2ec812f060a 0x15cc2078a390ab5 0x199c14841c38972))) (q (q (w 0xdec0cf80a70226 0x4ec1e7808506f2 0x1e4c0dd880b0fea 0x1b342ec859f075a) (w 0x19cc42186db0d6e 0x1afc44085a30e2a 0x33425785a5137e 0x58443d869e810b)) (q (w 0x15b428d854b046a 0x2144278ab70677 0xca418286170c36 0x20ec27082670786) (w 0x22044c783e7019a 0x12bc2d289bf0d7e 0x172c40340858b46 0x9540e185a3010a))))) (q (q (q (w 0x26fc35f888104ce 0x172c19d40858b4a 0x2143fd89491002 0x1afc440898f07ce) (w 0x70c40c84af137e 0x16940ad80f7123a 0x21613382550b46 0x1e5a07bc453139d)) (q (w 0x12cc05a80c511a2 0x2a443cb415b88a6 0x19cc09d81b10376 0x12c40ad830b0d7e) (w 0x125407e85a51026 0x203a0adc4b308a6 0x1d0c07b89f912ea 0x114c0ad86230932))) (w 0x99c48e84b30996 0x3de40a80851006 0x1f040628aa90f25 0x56e2588ae3131a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12645524643845),(2,4462655055601273933253487398690857),(3,222653386473476),(8,26374651980),(10,9003074085041038721187),(11,139102516641949),(16,128450877253388956818538501),(19,4706063786954326470570747131904133),(24,59243748473242993550229637),(26,8707908163813708046537),(27,1711438235534327859),(28,8560158544446727987336),(31,84628054184646193696653329),(37,70124818809616195195641989),(40,604184865318429923084078465157),(46,574464631308560197744541761668),(48,2190710704834670330818153406504985),(49,1581110),(51,3726625148993387438105),(52,22971287808256118655918084),(55,139104597016733),(56,134155586674835),(58,38690090871207110205898784),(59,136904768397481),(60,222654191878160),(66,9334917293038788583449),(69,129660245848911147956273160),(75,125907370320038),(77,1450145),(84,15237393441090730926099),(87,117658147291287),(100,1788098380413829145),(110,38690238463192243890913368),(123,73752334174259521681530905),(124,954852741670437013),(127,1121496924677316765),(130,11437512782895235981337),(135,10805780624),(136,1117027409910005880),(141,6899906537418279641241),(147,972895730301059224),(164,109961968525449),(173,19641303530112426598722450947704976038864896802841),(176,125905424130194),(183,959369535638675603),(186,38688024570139234126766105),(191,136903694819512),(192,136902687924377),(196,8154023897059201384501),(197,118760745992337),(204,792376530542399082087926087711),(213,828762948696875158),(224,1697249090063535636496),(225,118210990252198),(227,12953329821),(228,1319069),(229,1445725857251246168),(231,1581217),(235,107598382910851808959569961),(248,14020102025496744124445),(250,1098993769746047139),(251,93394242494713510052266004),(255,14056833363716612849684),(262,13134563722822712401961),(264,1787958191875989522),(274,12544200349122673451028),(280,6936804533563372544133),(290,1693459571354312792),(294,3088741),(307,92366963122201),(310,13909313461470162878500),(311,12544182333623511449619),(315,51511966255614090670908775577913057330),(320,125907370434729),(324,1121523863987347625),(327,66498041368788904935923860),(328,14610163612388123983888),(336,139102986403949),(338,1062977070777917636),(339,14610114065644726239257),(347,71333523232275341390340236),(361,14905257468874591666192),(367,38690090736086476329975840),(375,9003056068988899598469),(376,224308761567277),(381,117659959255191),(387,3449173),(390,14429937821),(396,9002857885867424686243),(397,3416421),(398,846777897163456660),(403,8449437544858776813714),(405,1121522214787023001),(406,12544177830023884120084),(407,170427993604118),(411,227052842434582),(414,1044959371652964535),(416,14430126281),(419,972895730502394003),(446,75264081834669510554468520),(447,3468379745757912514585),(450,167678610489360),(453,869297544769118365),(469,1697927432625299497),(475,12953542800),(477,869295895300382880),(480,12550856848),(486,972894630654935133),(497,3481901),(501,3911164647325594566674),(515,574473094970082794893887996036),(530,616563055125063487587639173272),(532,73753072170139758412210324),(538,55616823422429918816935959),(539,490950640211165228),(560,84627943648315082530856985),(562,107598235323379625314517013),(573,990910679573102740),(577,84629271867924987473240072),(582,103367511400512091415044121),(584,102763306745121806009704468),(585,136903627784390),(589,118210789040275),(613,14430150857),(615,8560118009301034098824),(621,121510532145353),(622,1121530462063747253),(626,12544330953511867547668),(629,477432693429731356),(639,139102516682909),(641,35901925262424213627580609991305364867602876407824),(642,1499200),(643,13872496543862459400265),(672,16712114300),(673,1031427131153162388),(676,1062977070777794724),(679,126035239624308497970798660),(698,7822230220408129495172),(706,6368978705862242901244228971757586),(715,14499379555258429751300),(716,1026930674324283433),(729,15938536383717355175986),(758,109959283810345),(759,120960373383315),(763,1139544860908806301),(765,1139511872942612643),(780,139103590424749),(783,9335151509363249078445),(784,8560320698775009566884),(787,30224768984008544149979140),(788,26106216524),(789,216056316706820),(790,73752924434039987816964244),(791,1237136),(792,218255339962372),(793,220454363217924),(794,26911522892),(795,126033652970105136648265733),(796,224852409729028),(797,224853215133712),(798,217706389553168),(799,138551418126390),(800,93394131737694472273362980),(801,213858098855952),(802,3481897),(803,309521886043754414385807376404),(804,3547417),(805,1391660117304688665),(806,3350793),(807,139102718173344),(808,2535603289261842402443279603408941),(809,1387155418434150425),(810,215507366297616),(811,126034132481866612198375459),(812,220455168622608),(813,217903139613466025860607934472),(814,7416419872882549883016),(815,3514697),(816,136904768413877),(817,3416379),(818,136905574121687),(821,8560307172580884021410),(824,3449113),(825,3514649),(826,14056905430107817787428),(827,106114146811944),(828,12214804599),(829,1121502422235455648),(830,14020088513050138288157),(831,196266382737444),(832,10805797008),(833,6308044813994540255788253755678740),(834,70126147119328882098208916),(835,216057726263300),(836,3547437),(837,3547433),(841,162181052350480),(842,139103590260893),(844,17946687563785328159506962974660304904),(845,16711852233),(846,163281839194144),(848,107598235323386772274618404),(849,3219755),(850,2150049321770461908813841183236114),(852,3350827),(853,3416365),(854,38690238328066110912897049),(855,1319056),(856,3252551),(857,3416373),(858,1032473428561955796012945801221),(860,125356406538277),(861,65289410679062857581273236),(864,4722911475602853109780),(865,38690238463192243890782296),(867,3449143),(868,972894630654935068),(869,3547447),(870,3383611),(871,3252585),(873,3547451),(874,12617996332616766644249),(879,1445725857251246184),(880,38690090668519285766406164),(881,25390246441303525124358148),(882,1099002567986700420),(885,1396180759362314278),(886,1396180759362314262),(887,73752444949314404688797829),(888,31435797993673398306619428),(889,38690238463172448319062045),(890,7822320273704750841881),(891,8117540287063193190533),(892,27381284940),(896,113945981428162206223736900),(897,4538367472023697268772),(898,316949223310056448389739257888),(899,972895730301067417),(901,3383639),(902,990909029164671124),(904,558504634151960604),(906,12544182333624451440660),(907,14611532744613499338781),(910,8707894651364685938852),(912,14497259680),(913,8449455562006669402260),(914,309521886043736399437541646361),(915,106114751766686),(916,16711983305),(918,124826092412248034099478578),(919,218256615301124),(920,164380075606032),(921,8449599696438547857609),(922,963880281621602393),(923,15237560108916392214578),(924,292179540974397115527594188822),(925,531454996156432404),(926,604183656060523895077528469701),(927,89464237222574612355031048),(930,3088727),(931,454917993290416132),(932,299617156803705807899793629220),(935,38690090871215905493630996),(936,139100905775156),(938,14056995511447354933336),(939,14362787959),(941,1396163716932059161),(943,89464347821972611783745544),(945,136903694680233),(948,9002857885867424719011),(951,102815948365981),(955,139102986346653),(960,819743653069250706),(961,207261498900500),(963,32038231518424479794610180),(964,9002853382267797348521),(965,842273747243344013),(966,4722659245985838243881),(973,69219378967641615043338372),(977,14765719580),(988,1121530463204679863),(989,12618117933655130808342),(995,136905573982409),(1003,324298208920715280),(1009,16711753912),(1013,1391660117573165081),(1014,6936804533563640938629),(1015,136905037226148),(1019,15384998937023700566036),(1022,2810137),(1028,38690090808156715422687273),(1034,65978684055577),(1035,176475307679764),(1048,402911603513980299844104984482434380791812),(1049,11363649243207575085076),(1050,99517145063570),(1051,3088693),(1052,7859159753297432559773),(1053,4390739469092807680020),(1054,3121529),(1055,38690238463192243890913384),(1056,1711438235534458939),(1057,3449141),(1058,1139544861982597301),(1059,16980476117),(1060,477423344224976900),(1061,105565600006289),(1062,3416405),(1063,851280946967969948),(1064,3547457),(1065,169328482099220),(1066,3481957),(1067,2924853),(1068,32644834507279761295163428),(1069,109955995050035),(1070,13904085938255664949362692),(1071,11843206029682604687380),(1072,3088705),(1073,207266532302880),(1074,3383607),(1075,2629943),(1076,1121523864054464665),(1077,134155586650259),(1078,11363649242107861958661),(1079,3088695),(1080,136903493353625),(1081,136903493345433),(1082,3416445),(1083,3121473),(1084,3219739),(1085,12282388612),(1086,8449478083853298245780),(1087,169328750534676),(1088,3514709),(1089,3121461),(1090,1387164214258737193),(1091,12544673261168609632338),(1092,63144820948321707407148472573983342637),(1093,21270183535853054370767989879567958061),(1094,16980287676),(1095,1387164214124494893),(1096,1387137825644060713),(1097,12953329817),(1098,7859159751647963676829),(1099,1319065),(1100,14020102025499227365405),(1101,604184865318429938479321612420),(1102,76473118411316372855619747),(1103,7896107249999589056584),(1104,9003002018649833939091),(1105,2793781),(1106,2793753),(1107,2531609),(1108,2048741264040418498981349084528648),(1109,118761685950662),(1110,3547445),(1111,16624242828369326241873924),(1112,134155586937010),(1113,9003002018649834152084),(1114,117110136389781),(1115,125906229436562),(1116,8560262145931734204566),(1117,12148170884),(1118,1099002568187986067),(1119,3449209),(1120,16980025501),(1121,66498890031626628634001540),(1122,959370087072440467),(1123,125352715067437),(1124,16711983288),(1125,9335151498367663227028),(1126,139102516519069),(1127,139104597221564),(1129,64684320575458385245438098),(1130,477423345030381584),(1131,1265576370168545302),(1132,125357748953253),(1133,1099004217254101155),(1134,2548009),(1135,16711983320),(1136,1121530462130856117),(1137,26599504347346928864100372),(1138,64382716314359581811826824),(1139,99516675235989),(1140,4722911469007931088964),(1141,8449514108801221181593),(1142,1581200),(1143,1532048),(1144,134702322122836),(1145,11400556267445663858724),(1146,8560113501852780404872),(1147,257522057164172478927826354196),(1148,1031427681110368419),(1149,1387141124380196884),(1150,13909241395078958186516),(1151,9002880406064584663187),(1152,990910679237533849),(1153,9002857885867424555155),(1154,1098999269854716052),(1155,136903694753973),(1156,139100838273117),(1157,136903963369632),(1158,7416419867933875028104),(1159,1711438235534327867),(1160,139102986444981),(1161,169328750534692),(1162,10805780508),(1163,968389382095954073),(1164,1139536614571606189),(1165,387339256647082007),(1166,14362288247),(1167,52229889572880),(1168,9335083931726721204393),(1169,972895731106521238),(1170,1499280),(1171,8560081976655388893320),(1172,14020102025498287841309),(1173,815244452360765572),(1174,1099008066819793059),(1175,1044959372793946278),(1176,92919940923524),(1177,1607855443836584040),(1178,1396180759630766118),(1179,14497276105),(1180,139102516633773),(1181,125908846747772),(1182,139104597409885),(1183,139104596369501),(1184,76473561146694288360775853),(1185,73751411787513495148585108),(1186,1099008067021611204),(1187,589409604693353366486704850046528390373384),(1188,102762421292397422382063641),(1189,9187523508080284737719),(1190,16980541628),(1191,136903694680245),(1192,2361390425161637003280),(1193,12550824068),(1194,8560320698775009304709),(1195,1099002568322490546),(1196,7969700589106730533000),(1197,125908377215140),(1198,1098999269653250196),(1199,139102516707476),(1200,11400484201054459166740),(1201,103367511405016791560798230),(1202,120960708771993),(1203,1387155418031357977),(1204,4722911475602853109796),(1205,1711438235534458979),(1206,940942028977764203123557834788),(1207,4722929492201056985136),(1208,38690090871207109400608788),(1209,125908511432870),(1210,13872528070709319639065),(1211,7932928714643804045465),(1212,40546159957512831434937171897755156644),(1213,56826376503411644680085637),(1214,1387141124380270633),(1215,136904567349401),(1216,940942028867007175288410570788),(1217,73753035317191153861034117),(1218,16980541676),(1219,1441222253865197609),(1220,316949223900419794599369949204),(1221,11437512782895236112425),(1222,38690090808156714617421844),(1223,102761941677051505598177305),(1224,9003074083391569993892),(1225,136905573728409),(1226,136904567095465),(1227,1441222253865066521),(1228,1121530462063829145),(1229,102762421305910970848714772),(1230,7221379649562506678158901750562836),(1231,7969961829224420925593),(1232,1441222253865050137),(1233,26575978572),(1234,12544781314024360411156),(1235,1855549574849822808),(1236,136905573990601),(1237,36574359943366671304376356),(1238,136903493427353),(1239,26598766346961997491544072),(1240,7896035226495780937880),(1241,136905573982392),(1242,16711852216),(1243,16624427273292065200537604),(1244,169328482099236),(1245,12544339963460102823956),(1246,136904768561336),(1247,1387155418031472665),(1248,37782916828106975730884644),(1249,7121271974300132548761),(1250,4722911483301649195040),(1251,16980287642),(1252,11437512780696078565398),(1253,26598323611591230288461832),(1254,9002853380617992962196),(1255,9003042549397011751081),(1256,7121289988698977632404),(1257,316949224416946673852099239965),(1258,136904567087273),(1259,27808540860944495759736852),(1260,136903627784342),(1261,16980271292),(1262,134154512908451),(1263,11400637341584805478450),(1264,70125113957529071935365273),(1265,84628054391824420939399176),(1266,3252549),(1267,213857293451268),(1268,66497856833785376866992273),(1269,1873567821851328600),(1270,102815948415139),(1271,12953460905),(1272,12953542710),(1273,14027399361),(1274,106114751733918),(1275,1387138925357015081),(1276,125357748330601),(1277,37782916828106975730901028),(1278,55617339931263982684496008),(1279,56825896815999337094086801),(1280,1062975419295572137),(1281,118761685459091),(1282,118761685926089),(1283,117659958976631),(1284,187470289715220),(1285,316950432973885457347289432100),(1286,4464566977782278955049),(1287,7121289985950198505625),(1288,1810460),(1289,13490462873),(1290,118761685852310),(1291,1396207701625069618),(1292,1697927436652462172),(1293,11400556238304780255240),(1294,13872514559911377305665),(1295,13872496543861586862121),(1296,12282241181),(1297,107605761626497342771732516),(1298,8449410519962276364451),(1299,125352446599209),(1300,8375812720143709257879),(1301,8117414157133615824923),(1302,1531968),(1303,940937193274485735809692114964),(1304,102762089264516543759417349),(1305,136905640345652),(1306,1441222253865181225),(1307,1387141124380139545),(1308,124809067028678),(1309,1441246447349014569),(1310,139104932823228),(1311,118789506040537383627800596),(1312,102762716471831098466869268),(1313,5030641754480161663230886806749332),(1314,959372835784401053),(1315,6896326306411276428999125482307604),(1316,13134568226422339739683),(1317,819754096349077556),(1318,1139544860908757020),(1319,139102986346524),(1320,120960709107872),(1321,8560118013149995991209),(1322,84628054184644544429195281),(1323,12581075792630986752020),(1324,123322977940653436698058772),(1325,89464348029139843910148101),(1326,767558489697981452629196275716),(1327,134155586953394),(1328,207266532302896),(1329,136905574121673),(1330,16980582588),(1331,99517816127620),(1332,103915995889692),(1333,11806492703663296028689),(1334,4353823461295971016729),(1335,9002857884217016221828),(1336,136905574121685),(1337,2393542227302386202213211216969736),(1338,12953002103),(1339,125905222156360),(1340,1581073),(1341,13134568228071808999492),(1342,9334921799391356723363),(1343,136905573728425),(1344,93694813427370517996896260),(1345,9003002018649968648388),(1346,103367511432038939215175750),(1347,4381527896995939244046625346396306),(1348,8560118005452541960325),(1349,9002970490149544894533),(1350,940927521867928823721747578909),(1351,762587084164157736837386993668),(1353,16624242828372074685399044),(1354,136904567357624),(1355,16711983257),(1356,136904566972569),(1357,114859316634268655239471149),(1358,230906032300080),(1359,1098997070629871773),(1360,1769961385082691605),(1361,9002984002601855918237),(1362,6937351642939786918200585111257110),(1363,26307452958),(1366,16711852201),(1367,16711590057),(1368,8412553061708635938874),(1369,136905573982377),(1370,1711438235534450733),(1371,1139541013154996381),(1372,1711436585126092892),(1373,120960373219485),(1374,972895730502394009),(1375,139102516682933),(1376,139103590645948),(1377,8449577170191993077922),(1378,36573843421021808689061933),(1379,14647169687227289714692),(1380,107605761608481292780216356),(1381,1387137825643929619),(1382,4722911473956538458153),(1383,238052857880624),(1384,972895731106373785),(1385,7969822199491010396296),(1387,11843386222600195055636),(1388,8560113505701406736520),(1389,13909331477518141374500),(1390,114859316634268654635491364),(1391,36573991008492346287743012),(1392,7221379650771543236786418746949652),(1394,1711438235534450789),(1395,7859128224800969097373),(1396,41211017227940567828637549377560445076),(1397,4464580488581161066532),(1398,6715371477258046119973),(1399,14765170835),(1400,7969822190145161576581),(1402,8117526769666905841817),(1403,6789217065776431997076),(1404,139104597016669),(1405,70126146975193350909526149),(1406,9003056068993060020293),(1407,8560320691625230835845),(1409,70124781916129697379696804),(1410,604183655912936430039030988932),(1411,73752334259828468519084180),(1412,869298094524989597),(1413,828762948696850591),(1414,66497819940297229112336524),(1415,138554371449009),(1416,120960373448861),(1418,4381530368342878032642343640907921),(1419,1391682661991153756),(1420,1711438235534458963),(1421,73751264213560905203654789),(1422,302093036513265115334361628697),(1424,1693423836756508727),(1425,136904768422041),(1426,73752924452054386326397076),(1427,7221379654700699738004498948890644),(1428,8449599694786998206597),(1430,14648101932351095078941),(1431,9002857887516893552788),(1432,15385161086951720656916),(1433,1711438235534549100),(1434,125357748199465),(1435,1396163716932083737),(1437,9187446923244502040729),(1438,495231025565569714135125794841),(1440,136354744041577),(1441,16711884999),(1442,32039338417647793882898462),(1443,1139540462862344373),(1444,7121289988699246108820),(1445,9002835366219483422873),(1446,1387137825308483604),(1448,117112149655684),(1449,1031441426817654949),(1450,14020102025498287775773),(1451,8449599696438547783828),(1452,130300450209836),(1453,8412670170687277965337),(1454,564565343267803042475728511001),(1455,8560230603689764896913),(1456,139104932790456),(1457,9003002018649834406021),(1458,139102516633757),(1459,134154512982179)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2375162,get4 s2375162 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2375162 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ccc54388c70f7d 0x1d0c06288750f22 0x20342588975131a 0xcee4fc82670b4a) (w 0x188c19d815b101d 0x48c09289f9105a 0x12cc26584951156 0x99c12a85a5123a)) (q (w 0x17442db8815010a 0x206207bc80301ee 0x48e2d2898d019a 0x1fd20adc4af0de9) (w 0x5841e180a30b0a 0x161c2418549036e 0x263c59983e7082e 0x1b3433988810eb2))) (q (q (w 0x1adc35f884309c6 0x26fc41d86f3131a 0x15b440c880f019a 0x99c2d1859f0b4a) (w 0x48a051c62302b6 0x20b431180a313f2 0x95448e81c302b6 0x205407b880304ce)) (q (w 0x19e440a4085810a 0x29d440a4085810a 0x15544cf4085810a 0x158c35040a39676) (w 0xac13d40f78b42 0x13457881530136 0x1462b680508057 0x294c544809b0299)))) (q (q (q (w 0x1341a98255068a 0x48e04287788137 0x1f20adc1d102ad 0x1540ad41c380aa) (w 0x209c07b880e82b7 0x169437840f79032 0x3042cb42678b42 0x16941858309003a)) (q (w 0x105e26185f88677 0x2d82241c56f14c5 0x132e1ab849989aa 0xc2435e885501ed) (w 0x1eac18286b90b4a 0xd5c46487e310e6 0x16e421240f78246 0xd5418289d514fe))) (q (q (w 0x15c40c08288884b 0x22c207bc0f7084a 0x20aa0c0c40110f6 0x116424a40f781ee) (w 0x13b608f84bd084b 0xd4c1a2802b10f5 0x77c0aa402b897a 0x2b0c0fc8a5e8aa3)) (q (w 0x101a0fcc5c50a36 0x19ac24b800b028e 0x17c434d85b50b6e 0x103c2b784c30bf2) (w 0x51a0fcc1f9028f 0x48c3ab81f912e6 0x5144ec414781ee 0x171c229887108fe))))) (q (q (q (q (w 0x99c1f383ed1032 0x203c59a86b9104e 0x1d5c4bf84c3060a 0x51c07b87ab0246) (w 0x7e61b58416828f 0x99e3b585dd0ee9 0x214133836b1645 0x16dc50242678ae2)) (q (w 0x48a203c4bf0f8e 0x15c407b826703f2 0x38c01840f7828e 0x225c27889648063) (w 0x3de07b882a828f 0x1c72048c091031d 0x18320fcc4010476 0x100437742678cea))) (q (q (w 0x26c43d8344882f 0x195204dc35304aa 0x16940cc89870676 0x174420b433b8b3e) (w 0x174428d86e4882f 0x53a2aac453082e 0x126071804903a2 0x3da2cbc459122d)) (q (w 0x48c0a385a1923a 0x17ac255880e828f 0x188c41645df8bda 0x1acc3a185de8ccf) (w 0x199c2d283091032 0x100c2a645df81ee 0x12ac30788128807 0x22fc18585eb08d2)))) (q (q (q (w 0x1b6436d86b310ea 0x19ae07b859f0b4a 0x1d3436688ad0675 0x203c25585eb0e82) (w 0x1fc40c866b0fea 0x17b433383c3124a 0x168407b85550b2e 0xcec33c80f68677)) (q (w 0x177a19dc123028e 0x125450a84530d72 0x168412d8305023e 0x176c0a3833b0fca) (w 0x10920a3c12301ee 0x51c3ff87db023e 0x3dc2ed85d90246 0x168425e8778828f))) (q (q (w 0x152a0a3c085028e 0x28642f5402d805a 0x15561de81468677 0x12f40f084f10a19) (w 0x1554503876b0bbf 0x51c07b85db010a 0x62439087de8cd7 0x1fa425e81e10a1a)) (q (w 0x176c0428a070ed6 0x19ac0a383cb01ee 0x14443d41478aaa 0x1462dc85bd04aa) (w 0x2143b284ed0f4d 0x2160a380f70bb2 0xaa0a3c33914bd 0x9542d08123023e)))))) (q (q (q (q (q (w 0x3dc2ed87e5010a 0x21600688d28057 0x3de10983ed11c5 0xc22091c0e9001d) (w 0xe5c48c44ed965a 0x84610884ec8aab 0x13b60da81bd0c79 0xf622d0c7310525)) (q (w 0x27fc03e463d8592 0x7140c6466b82d2 0x19d64ef8912838b 0x179a33ccad707a1) (w 0x1a863dd869f8e8a 0x1b9602981d10299 0x702377c0e90645 0xf4c1e88087058a))) (q (q (w 0x1bd616b807c8de3 0x1702389c7550c1d 0x25435747318b9a 0x25608f815302a2) (w 0x84610882e71595 0x7ea0b2c1650389 0x169c42c41c5850e 0xb8c33a47458b56)) (q (w 0x1d56075800e8ceb 0x1dd61fd85790861 0x1e462b6816111e9 0x54e06c811702a5) (w 0x17541918b1b1255 0x2d4458247bb81da 0x175419182210466 0x1f1e02c804d01da)))) (q (q (q (w 0xd4c3e381530f75 0x8ec018415385e6 0x864188403187fe 0x1eee2ff86748477) (w 0x1f1e582802f08fd 0x2a4a3edc3f50a6d 0x1f8e19883330216 0x1fee2ad81f304b1)) (q (w 0x2b6a014c0290809 0x34c42947ff8b4e 0x15ac28d89409003 0x13c01848078b9e) (w 0x13e10a87da8063 0x21aa1bec41106f9 0xd8c4a747db8606 0x1fb607487ec86c7))) (q (q (w 0xc0628f83010e61 0x9ba06dc0db0ea9 0x354436426f8182 0x1d5606a83f512c2) (w 0x2c1a39ec73d1505 0x1154465480b8baa 0x364191480d8b9a 0x87c493481585f2)) (q (w 0x20ee2de83229053 0x217242cc6e90815 0xf4c3758087057a 0x10c549485d87a2) (w 0x216642c896290d7 0x9ba436c8f31371 0x1e6a137c0c11412 0x2d4c23f479b81d6))))) (q (q (q (q (w 0xc72438c3fb12b6 0x2172465c0e9047a 0x29600e86ed014a 0x21764478591162d) (w 0xb42468c0e515ed 0x15c414442d1870a 0xe1601d81408513 0x1a2469cab51689)) (q (w 0xd2419040138026 0x1dbc473406985e6 0x23ce52389ba91c7 0x2a4c19788dd04d1) (w 0x32c05d81370262 0x9a642f83d6826f 0xf5e4b187fd0279 0xc7a1c2c0cb0709))) (q (q (w 0x19ba3fec38f0472 0x8a400a47f78fee 0x217e0df8654802b 0x237622684a108dd) (w 0x234248bc4ab0bc5 0xb341ea48d18456 0x14c0ab43d5837a 0x4840b180b29233)) (q (w 0x48643b88988167 0x2c340c8806b0d5d 0x8dc007816909e6 0x1cba0b1c8e7139a) (w 0x7ac1274877803e 0x5a4036800e923b 0x58a493c191032e 0xa9a0b1c3910ede)))) (q (q (q (w 0x6740e042a7836e 0x7061ab85f4833b 0x237a2fbc4fd0bed 0x25061be892b8976) (w 0x26fa4a7c49f1335 0x6dc42f496185c2 0x31c52b899a90bf 0x266a4b9c4ad0376)) (q (w 0x228e24f88531146 0x208244cc8990f25 0x1dbc49349878942 0x58e0b187c0924f) (w 0x23ca4c6c4af0bcd 0xd7c46848f38b52 0x1d60df807491a3 0xae24c7c0fd12c5))) (q (q (w 0x31c09d42b98f16 0x1a1c199413b8376 0x1e2e0dd89c48d0f 0x1f20dec1bd07b1) (w 0xb9c1854125824a 0x11ca4cfc0c11337 0x14c13d49c58b5a 0x15744f089f893ff)) (q (w 0xd6c4e149e186a6 0x28261cd8b489387 0x2d6250cc39f14f9 0x174c00a4a478a42) (w 0x1bae01586ea802b 0x2c6a376c02b0dd9 0x174c3fe4a5786be 0x2ce17f80b28ffb))))))) (q (q (q (q (q (q (w 0x1cea39cc02b0e71 0x1774536473b8056 0x21617e808494c7 0x25c2137c2e704dd) (w 0xac4d549718056 0x1612d80049357 0x26a177c23505dd 0x130c051409b8ada)) (q (w 0x130e1ca866a8147 0x21c2009c0810025 0xe5449340818ba2 0x21c601589d28cd7) (w 0x1e2a33ac02b0ce9 0x177458e478b8056 0x1f8e2ee87e2924f 0x273a3fec2f50ff9))) (q (q (w 0x157c3a449cf8ba2 0x1eee01587ba8e93 0x672469c2c511a5 0x6761e983d1010e) (w 0x4ea016c02d1135 0x8ac4e648d791ae 0x6ae1a481aa93a7 0x29b6074823d0645)) (q (w 0x21aa53ac43d0b09 0xb3c2d0403d807a 0xbc00745a18592 0x29f6075847a90d7) (w 0x29f20dec2cf0379 0x3ac37b4a7d8802 0x18843cd868481d7 0x239a37bc3fb0af2)))) (q (q (q (w 0x1e6e18e831f05ee 0x20e617a83911071 0x2a0e5b180df001d 0x11f2461cb631185) (w 0x1bec2224a839506 0xe4444a46438c86 0x2a1e21e84ea912b 0x3a44ac2f51129)) (q (w 0x1cfa181c7310606 0x1cc6164869d8d3a 0x244a39fc2e90eb5 0x158c50d8a898426) (w 0xc041814a1b8426 0x6440b488348603 0x1a120b4c0f3112a 0x26402d80250046))) (q (q (w 0x8e1fd8431085a 0xdc2012c2130621 0x2b3429b405b8456 0x16c44b843038426) (w 0x1d0c426842d88e2 0x157c25583ed0bca 0x9b62d7826c8863 0xc72238c0d30621)) (q (w 0xea42fd89030246 0x48e2e7835f0456 0x17ee2af84a50bc5 0x18c439782050611) (w 0x35410b83108d0b 0x277c43f42178d0a 0x1d1c29b472f85c6 0x21de43b8966912b))))) (q (q (q (q (w 0x153c2fe843b0c69 0x153e43a860f0c26 0x1a824efc71511a9 0x165430946a18bb2) (w 0x44271854e9523 0x153e28087190e36 0x2a42554c71b0a01 0x176c2f34a9189c6)) (q (w 0x176434f8a849557 0xa2c55089de8d3f 0x12ec09349df851a 0x17642c880dc824f) (w 0x3763d387990f52 0x1ea635b870b0da9 0x26f2542cb5d0f4d 0xd5414489bd8af6))) (q (q (w 0x2b0e311897086ab 0xc82565c0cd095e 0x2c9a02dc32500b6 0x9362af85e9049a) (w 0x234a566c2e313ad 0xb1446a4ad59522 0x64a56dca91156a 0x1ef403582b709e6)) (q (w 0x21d418688ef15aa 0xf4c0db81b10e86 0x1d3442883d10582 0x209215bc82b1556) (w 0x1e4c15b8ad5861a 0x1e1215bc82b0cce 0xadc186c7e1061a 0x23bc0e4818a856f)))) (q (q (q (w 0x12bc25687951022 0x235215bc2b7093a 0x16ac2fe8331057a 0x18340db81bf09c6) (w 0x21d41e983d10c26 0x1d343a1886510a2 0x20ac2ed8aab0e82 0x20ac257830d0b0e)) (q (w 0x1e16311882a861b 0x2b543cb430d861a 0xade3fa82b7061a 0x7ac2c082a30d49) (w 0xf443068101057a 0xccc198837b06f2 0x1b344288875020a 0x1d043a6874310ca))) (q (q (w 0x20ac25785db1556 0x1e143f282e90bfe 0x57c1bd430d856e 0x217c31d887914b2) (w 0x40409882bd037e 0xcc408283d307a2 0x1b34428884d0666 0x1d043a6874310ca)) (q (w 0xba42ed84af1556 0x1fa40afc6670203 0xade15b830d105e 0x1b5419782bd123d) (w 0x1f9438588650212 0xf440db81bf061b 0x1d043a6885107a6 0x128c41585d90bce)))))) (q (q (q (q (q (w 0x2a8451f46a5856e 0x160c0f785010e32 0x1e1435241a18342 0x6fc281885e83df) (w 0xf4417582bd036e 0x21343ad832f07a6 0x1d343a1886510a2 0x128c55586a10e82)) (q (w 0x20bc3f486670212 0x239a0f7c2b703de 0x1eac1a480690632 0x7242798004856f) (w 0x117c09782b70786 0x235215bc7930c46 0x183c309843b0bfa 0x117c00284e111d2))) (q (q (w 0x17642f3874310ea 0x7bc15b882a8a07 0x4043f241ef905a 0x1e4c1c886230fea) (w 0x57c3fc41019056 0x1e5c41787e90722 0x277c1bc41018202 0xb142d285a310be)) (q (w 0xf4c1e889970bce 0x1b344288307117e 0x12bc3a9875d0eb2 0x100a0afc5ff0c46) (w 0x239c00a851d0af2 0x231c119832301de 0x1fc0af860d0b0e 0x117c3d58349124a)))) (q (q (q (w 0x1fd42ff862305e6 0x561c8882b14d2 0x246c13480bb1091 0x1fd41bc837b0516) (w 0x138400281b1070a 0x179c2d2859f0c1e 0x19c445f8ab51522 0x1b6436d86cd10ea)) (q (w 0x4bc1648a350dae 0x12bc311832908be 0x140a002c39114d2 0xf440d881b7058e) (w 0x1d344288a6b07a6 0x5400285d90bce 0x188c257812f0722 0x40441687931056))) (q (q (w 0x154c093400583de 0x2ee09780158cca 0xdea077caaf0f55 0x198c42683790342) (w 0xccc1bf89270d8a 0x128c226810905d2 0x3be07780048203 0x2502080c5ff0201)) (q (w 0x2ec00241278e52 0x177408040bb9042 0x6dc0df81368203 0xfb4398820f0cb6) (w 0x1140b188270592 0x203c08484a3089a 0x1fd412d845f1282 0x143f284830202))))) (q (q (q (q (w 0x2ee3c980bb01de 0x83c4a3872b0a75 0x11416488c707da 0x3fc40787c1104e) (w 0x13442ae88c9069a 0xd344708661093a 0x1407780bb0f26 0x25843e94005905a)) (q (w 0x1f94555874d115a 0x1e1441584af1056 0x17d42bd836c8177 0xdb2077c4d10be2) (w 0x208207fc9b31566 0x1f943e9810194c6 0xf2c09780ff026f 0x58e00280bb02bf))) (q (q (w 0x44e08986e10439 0x1a3410e82c7054d 0x7c43b853113ce 0x259c216860d15b6) (w 0x213443a81b7037e 0x1d343a183d3115a 0x2b5c2d582e505ce 0x12bc5658679131a)) (q (w 0x1f4c01580cd1056 0x146c19e41a18f0a 0x237a0f7c8c90ad2 0x23242b4851b1296) (w 0x1f4c22f87ab16b6 0x6860d0848306aa 0x68210ec3c30fe9 0x1cba002c163000a)))) (q (q (q (w 0x1441641638bfe 0x2c9c49f8474800b 0x1e4a0d0c55f07da 0xf22134c0051182) (w 0x212c22441a98352 0x9a43e9428b8a1e 0xa2e528828a84d3 0x1f94153c2e112e1)) (q (w 0xb8c3ec42b79056 0x6a4145433d85c2 0x40608087e48517 0xf2c27e85f70516) (w 0xdb63c98269000a 0x294a1bfc6530fe9 0x297c04f87ab0672 0x2944287855d0bda))) (q (q (w 0x72425785e90a36 0x2adc27e882b124a 0x1be27e861700de 0x1c4219cc60111e5) (w 0xce439b83790b06 0x237422684038e2a 0x20ac41082e3095e 0xac301806f0fea)) (q (w 0x1be36685f7019a 0x140e27e8a211215 0x113425184030449 0x1fd417185031042) (w 0x1b34440874300de 0xdfc35b86bf0d66 0x9a4066802b0c06 0x1e4c00285f706da)))))))) (q (q (q (q (q (q (q (w 0x1be04e8508800b 0x2632090c12107a5 0x176c134c3d310c2 0x6ec41687850fca) (w 0x186a1b6c82b000a 0x13c422c84df0706 0xdfc278828a86ff 0x2372145c3cb06da)) (q (w 0x1fd4426839315f2 0x235c09d82e90cde 0x40441087d30212 0x281c13486670fca) (w 0x6ec41584af0516 0x892145c005018e 0xdb6426839315f2 0x188c134859f0241))) (q (q (w 0x20ac41681218376 0x155c52f437f800a 0x137c0b882ff0936 0xf1c1e184f108b2) (w 0x6aa201c00502e6 0xaa20d5c84f05e6 0xfe413289e50522 0x11841c285e9020e)) (q (w 0xcb438a813b0282 0x1aac4268671117e 0xb241e786d90db6 0x117409481ab0f56) (w 0x148428d82f30b82 0x4bc3e0859b109e 0x1406381bb02e6 0x20842ec844d095e)))) (q (q (q (w 0x1fc1e187f5078e 0x2d02083c587124a 0x1d0c2f4855d15b2 0xb8c4e586b30066) (w 0xacc15887d30ca6 0x185c08383a91276 0x12bc06381bb0c36 0x20842ec80050242)) (q (w 0xdfc1e187f50806 0xdfc278828b1056 0x20840848972820f 0x26cc3f28827101e) (w 0x1dc1b085770af6 0x11841f687f680ef 0x49c4138483101e 0x1dc3d5845f09ce))) (q (q (w 0x20b400280c7020e 0x1dc0af810680ef 0xba408488d680ef 0x1f2c4b987d082bf) (w 0x1fd20d5c10914c6 0x4ec0af866f06da 0x1f9406381090bba 0x1409780151042)) (q (w 0xcda00ac077020e 0x4ec04b866d0486 0x1de3f281090356 0x1dc4a081ab0fc9) (w 0x3bc07f84111042 0x117c1e5812f002a 0x253a00ac107000a 0x209c3d58461114a))))) (q (q (q (q (w 0x208403bc0c7101e 0x13742688aaf0ad2 0x41c00288e10cc2 0x31c24840ef802a) (w 0x4ee25d882081ff 0x4ec46f8b5b0fa5 0xd54077845f0f56 0x3be08380150906)) (q (w 0x121420881ef00ed 0x541aa848301de 0x203a002c107000a 0x1425680158906) (w 0x16dc1a04005820e 0x1034222841880ef 0x268c31486b10df6 0x197c1e98ae5037e))) (q (q (w 0x1d2c271885110ea 0x25d4380874d0e86 0x20aa077c3ed0abe 0x203a083c0050b92) (w 0x209c03b84af01de 0x1e142e98485020e 0x173c41680050b92 0x1cec3f240ef800a)) (q (w 0x17e419f87d3019a 0x12ec4ec80fd0aa6 0x142db882b0926 0x44c1fc413b81de) (w 0x1c37386690d1e 0x10b400f86390c66 0x213443a8adb12ce 0x1d0c0db81bf115a)))) (q (q (q (w 0xb9417384e30e9a 0x19e435685e704d2 0x1f4c01580cd1596 0x175c05d85210652) (w 0x4ec2f084af0c46 0x1214002845f0c06 0x28cc3ea400781de 0x16c44a4885a803f)) (q (w 0x1d0c456884d137e 0x12bc4fc85e90e9a 0x209c03b80bb8056 0x1c3e9882d0b96) (w 0x1e09d800501de 0x44203bc1070fa5 0x4da00fc01f1466 0x3be03b8305000e))) (q (q (w 0x41e00285c5104d 0x33435b80250f55 0x44603387aa804b 0x40c358840b12c5) (w 0x145427187471346 0xb8c0b18acd0eaa 0x1c2c08883c30fea 0x128c0838355004a)) (q (w 0x20ac0778821089a 0x1dc066802b000e 0x142a0882a804b 0x1c4104025804a) (w 0x21441e8830d00ef 0x1d043a681b7037e 0x12bc31185e704d2 0x3be0128007140e)))))) (q (q (q (q (q (w 0x40e41685cf0fa5 0x1c080800501de 0x1f4c2e98826800f 0x102c280869e81df) (w 0x268c00886b10e32 0x21342268715129e 0x4062ec85e70e86 0x404098854f0d41)) (q (w 0x1d0c0db887515ca 0x12bc31185e704d2 0x1dc07781030bb2 0x26ba077c005004a) (w 0x296419c864d008e 0x14942b0852f0cea 0x22043a184e50bd2 0x11e35f86b30eaa))) (q (q (w 0x1e4c3fa83950571 0x18343e081fd0b0e 0x22b443a8adb12ce 0x1d343a181b7037e) (w 0x9a42d582e30582 0x2b2c09086790bce 0xac257882d0cce 0xb8c0234101819a)) (q (w 0x249403f87f50ca6 0x12bc1e180bb0826 0x172c4138603089a 0xac06680770202) (w 0x940778005000e 0x213418d81a0800b 0x1e2af85e90e86 0x960ca808f0321)))) (q (q (q (w 0x17a4023c86f0eb5 0x23e10d8ac680ef 0x1bb205dc4b30929 0x29c2077c3d310ce) (w 0x40e40c81018b8e 0x2062083c4b308f9 0x44e5568111800a 0x22aa090c39102d1)) (q (w 0x1b5c44441318966 0x1b14432866310ea 0x219450b41378bfe 0x57e10c89b88277) (w 0xa020b1c865166d 0x15c408141698822 0x44e089882a8207 0x2740f241958f56))) (q (q (w 0x243c441887e813b 0x6ae06288528343 0x17544e689ed1169 0x12cc28641e58456) (w 0x9a616b897a83df 0x233a145caaf0fa5 0x58c3a04291872e 0x2720b1c4a90bce)) (q (w 0x12540f78509034e 0x2a8c27784b308a6 0x27625984530baa 0x3f43f280ef0fa5) (w 0x2742598453092a 0x13ec3c9409d8796 0x6c40dd81ef0567 0x122a04ec12f013a))))) (q (q (q (q (w 0x42425486591552 0x23542ca8b190f1e 0xb141e842b9956a 0x16a4280848a85af) (w 0xb94178860c85cb 0xb9632c863b0e36 0x222a090c4fb0241 0xba409b8333026a)) (q (w 0x12a441041378bfe 0x218c19bc5e7061b 0xae219fca070673 0x214443a82d70242) (w 0x1d043a687430e16 0x6c409b87f5066e 0x1f940df81b70376 0x2743e08a07067e))) (q (q (w 0xb92090c1950222 0x1c2c428887505ae 0x179c3a0874d0e86 0x6fc41081090952) (w 0x281c3f28339036e 0x1ec40b187bc826f 0x281c09081370f66 0x20b40888195013a)) (q (w 0x205a04ec1950cce 0x3be07783d30266 0x3bc09a81390e75 0x12cc2ea8aa281df) (w 0x84c138412188a6 0x4d60d186ec8267 0x183415d82a305a1 0x21d41bc819907a2)))) (q (q (q (w 0x1d343a186cd10a2 0x170209bc5ff0e82 0x256a09cc4050a7e 0x13dc26f4163916e) (w 0x17fc55841a388aa 0x178c41e860f0c26 0x6fe16487aa836f 0x1754151c4c5153d)) (q (w 0x3742cc88088573 0xd242ff82b90e6a 0x37631181210696 0x17ac15cc7ff107d) (w 0x83c2c885d90952 0x1db43f8879f0ac2 0xd2431180dd0fe6 0x200c41681210696))) (q (q (w 0x163c27540dd948a 0x17fc0db883f0b12 0x176425486230ac2 0x1f0c3df87990f6a) (w 0x3743de87670f6e 0xd24522817308be 0x120206ec1210696 0x3cc2ea84550272)) (q (w 0x8dc15184f705e6 0xbcc2ea80dd15ce 0x5ac26f40dd8786 0x11542408401001e) (w 0x37427b80f30baa 0x4e614c81fa8243 0x374090851d1161 0x1dda06ec2f30baa))))))) (q (q (q (q (q (q (w 0xd34415412189ee 0xc8a06ec12101ba 0xbcc2ea80dd11b2 0x56c094412181e6) (w 0x24941a2845308ee 0x340f981f5078e 0x37407985d50646 0x2bc048412985e6)) (q (w 0x10ac12a83450506 0x10a403e84b5099a 0x72440580b308fa 0x484094823f10d6) (w 0xbc19083a709ee 0xbcc2ea80dd0646 0x22f4435402f81e6 0xc8c01782290a7e))) (q (q (w 0xbcc06e80f30baa 0x3cc2ea84f712ba 0x2462c8896c805f 0x26aa057c25b0139) (w 0x1f5a059c55f0962 0x3762458489021a 0x45412080d90299 0x1792006c009001a)) (q (w 0x12dc20841158f06 0x4a625885068243 0x53617983490c59 0x7120adc2e3111d) (w 0x1b2c19883790486 0x28ba0dbc2e90da6 0x182a0e2c84d10ea 0x250a0f9c5fd0b12)))) (q (q (q (w 0x32c51841f585ee 0x3c4200847a847f 0x1d142d782668483 0x7454742679416) (w 0xb9642b81d68547 0x15342ae81fd0229 0xd61fd802b006a 0x45601585d90f9d)) (q (w 0x50e0a180ab0f01 0xc861f281dd076d 0x100411e883b0e39 0x46424b43378baa) (w 0x8d4025411988b6 0x2ad454889a28097 0xcfe28d89908673 0x243c5728a870c19))) (q (q (w 0xd163a188750bfe 0x1d3445682e3137e 0xd8602c865c86ab 0x266a1b6c99f1091) (w 0x15fc39b40b98172 0xe16545853a86ff 0xfe618d88751301 0x322034c0f300d1)) (q (w 0x21d404840c9811e 0x83c31e86d90636 0x242201c5610c46 0x101643a831b041e) (w 0x2652206c75f1061 0x118c1bf441986ce 0x10f43a0802b06da 0xb8c3a188750c1e))))) (q (q (q (q (w 0xdb63a688ad10fe 0x21c13086931239 0xcc41bc8199057a 0x1b2c36983d107a6) (w 0xdfe17485db10a2 0x21c0cd88d305a1 0xf441e982bd04c2 0x188c306860f087a)) (q (w 0x176c19883330bfe 0x110c045442985d2 0x4127856504c2 0x5dc0bc86910dfa) (w 0x1614424801111aa 0x29c15f81eb0b02 0x1b341bd8379033e 0xcc421486d70dba))) (q (q (w 0x183c21e82e90666 0x28741bf875d0c1a 0x62ff86230bb6 0xf4c2c0817709d5) (w 0x198c36b837b06f2 0x10f400086c510ca 0xdfc3ae860f0c1a 0xba431185db143a)) (q (w 0x5dc53a408b8bfe 0xf4c41f860f014e 0x21d4199837b0332 0x2194366885106fe) (w 0x176c3a0874d0e86 0x29e2ff82e90c46 0xd4c08b86e51249 0x9444ff892482ef)))) (q (q (q (w 0x10144f5417986a6 0x3644fe44058ac2 0x10b627388dc8857 0xc7418f85bd0059) (w 0xc7e131813c805b 0x2a201fc1b9007d 0x13457d40a982ba 0x157c56f80b2887b)) (q (w 0x110e1d28a0e8167 0x186a222c5cd0c3d 0x133437b4459871a 0x118604789a288b7) (w 0x2032231c6850671 0x27044484477816a 0x118a23dc5910c82 0x35406088ad10ea))) (q (q (w 0x179c4b8874d0e86 0x26ac104836c88c7 0x12ac50e883f01aa 0xb8c015855f0862) (w 0x8041b644318bfe 0x22b42ff89130c1a 0x12263a188750e9a 0x1d3a16dc2db076d)) (q (w 0x12ac50f43b78056 0x125e2558aea8923 0x1afc2d6888108e5 0x66c1e9449b91ee) (w 0x13762e78844896f 0x139617080d313ad 0x1842275c6cd06f1 0x188c2f345039376)))))) (q (q (q (q (q (w 0x265c16b82a28a0f 0xc24102885112e2 0xac2f3874d115a 0xb3403a42a385c6) (w 0x4f203ac02b0546 0x192452a8045081a 0x12bc2f442a38d16 0x1f4c17987e4881b)) (q (w 0x1d22284c02b0bb6 0x11344eb4525841e 0x14be06984e70942 0x2082298ca2d0fe9) (w 0x1236204840f091a 0xdac40181950ef1 0x65612d85e106ce 0x26a21b5c36714fd))) (q (q (w 0x12dc052453f89ae 0x10841528494814b 0x15740fe89aa854b 0x554141827b093a) (w 0x90c476889300a6 0xac39d833101fa 0x6d41e9427b86ca 0x12562e6861a8843)) (q (w 0x12de28f82fd0b81 0x50409e81b9136d 0x273c22b83268283 0x23f42f441b984aa) (w 0xd2c1798a6c864f 0x153e28d85c08a83 0x20208cc40f0231 0x1a62040c16301c2)))) (q (q (q (w 0x19420b1c31d03fa 0xee43fa455789ce 0xc3e320830e8aef 0x116a046c08d0509) (w 0x167419f457b83fa 0x118e01584628aff 0xc822c0c0530509 0x77448c43218712)) (q (w 0x160e2bc898283bb 0xc8a2cfc25306c1 0x168e17b822106b2 0x16be17983490645) (w 0x276301802f0139 0x17922d8c4291439 0xac218855f068a 0x1acc234887e868b))) (q (q (w 0x22c3ae86c50c1e 0x22e2ff837f0002 0x219442880a50665 0x25a41db87410e9a) (w 0x296170802b0bca 0x9601286af0321 0x3da187c9c1061d 0x3541db437f889a)) (q (w 0x179a218ca1d0912 0xac05280a70116 0xb8c01584308117 0x11a61ad87ec8863) (w 0x1d3445682131519 0x10da244c74310ea 0x4842f8443788c2 0x2102090c5c70d36))))) (q (q (q (q (w 0x21a2230c913086e 0x8bc19f45e386d2 0xac441445f58ba2 0x3ae26680ea8563) (w 0x77208cc4c10231 0xb1c2d041dd86ca 0x11ee105847a899b 0x27206ec5dd01b9)) (q (w 0x134c480409d84b6 0x17de27889108b43 0xd8a30fc5cf1299 0xd744d9436389aa) (w 0x1be037850c8c53 0x1cf2040c4c50101 0x1a0426f462d88a6 0x1154277850d00de))) (q (q (w 0x18e628d8a5e8c67 0x144231ec2331029 0x1d32326c44703c6 0x1de20dbc5e9036e) (w 0x1a0c3ad4651800a 0x111c217465d85d2 0x113424f846e885f 0x14fc4bf837c8ccb)) (q (w 0xb8c325830a8cd3 0x19b61cf89d08c97 0xec2337c2f30b81 0x8f4377802d05ea) (w 0x11542778732805b 0x8c20788208ce3 0x17ae31185ea8047 0x14e2012c16d0049)))) (q (q (q (w 0x210c42a875912d6 0x287233cc9b90d7a 0x25e2340c5db014e 0x8cc2e9856d11d6) (w 0xae459046838a36 0x218c50e42b98bb6 0xea44a646858c46 0x1a3e0ed850e8d1b)) (q (w 0xf92348c15d1091 0xefc47689f503c6 0x240c465800e8d27 0x143a34cc8f90ba6) (w 0x188c045469f8352 0x26c08b87908d43 0x1a9610c8ac8822f 0x10ec1848463086d))) (q (q (w 0x1c0430980370bfa 0x267c3a188750d86 0xac2f3874d115a 0x85e4cf82168877) (w 0x118e2e9835f0c79 0xf4231ec4ab0875 0x1f1a0e5c6230396 0x2122356c4130992)) (q (w 0x113c0688465040e 0x213418d846d08ea 0x113e2278848840f 0x115c37a81611605) (w 0x15b40dc80511616 0x1882028c255139e 0x2f41db41b98af2 0x1624296843705ce))))))))) (q (q (q (q (q (q (q (q (w 0xfac37142e78b1e 0x184c49480bd0872 0xc6c43a83b70a66 0x1d0c2d585a70bfa) (w 0xede01585e5107e 0x99a1f5c02b1391 0x190444244378432 0x11662e1845888cb)) (q (w 0x14cc02783f31091 0x7cc524860b0b4e 0xbac12386568a67 0x80e31887470406) (w 0x3441fa89c5009d 0x7b41238330809f 0x163c4d188490406 0x21d40f9831b0a66))) (q (q (w 0x4fc0d98a9281a3 0x91c0a088af016e 0x8642c880b2816f 0x5062c884368167) (w 0x2aaa0f6c56f0bc5 0xb3c09941f3895e 0x1d4441640438086 0xb3e2b687aa8407)) (q (w 0x160a21bc51b0a8d 0x20e43d24235846a 0x122a299c79f0efe 0x23a22a3c4510216) (w 0x15e61f687491212 0x22822c1c4d30d75 0x13b22d3c4c909f2 0x33c10282c50c62)))) (q (q (q (w 0xc241e883d30de2 0x43437842058616 0x1d3443288510dda 0x15ec41342c58e82) (w 0x13b6170815f0612 0x185c07582b1001d 0x173427c85a70c36 0xb42158c55d00b2)) (q (w 0xf441e982bd010e 0x219437686eb021a 0x15ee42186db0d6e 0x2d022f1c2c107a1) (w 0x96c2bd45fd8ce2 0x17f62f085fc8af7 0x129440c880f0af6 0x179c2f2849d0942))) (q (q (w 0x15ee35987430bb6 0x169c28681cd02e1 0x1cfc4e387790992 0x173427c82910fea) (w 0x43a305c7c1119a 0x13c4310c50d00de 0x13f427287928c83 0x19043bc44e589c2)) (q (w 0x27e42698657800a 0x17a43bc84e51276 0x2064250844d000a 0x15ec31186670c16) (w 0x1adc43287c10bb6 0x22e2272c6b30e86 0x15ee2ae89f90972 0x127403786af0a19))))) (q (q (q (q (w 0x13c449d857b0bd2 0x1bb437580fd0486 0x1f042ed86230cce 0x1acc3a186b710ca) (w 0xb422bdc4e51042 0x1fc13082bd0336 0x1bb437583d107a6 0x20b421487f511de)) (q (w 0x1b6c35b886509e2 0x15ec2f288430eb2 0x66e35987430bb6 0x182e12180fd07d5) (w 0x17b453b86af942a 0x1ac64108a270aca 0x11f2357c6af125d 0x1de422985d101b6))) (q (q (w 0x203c25584b11032 0x12744f6851b0d5e 0x1eac2ae88210f82 0x1fd4272849d0d62) (w 0x179435b88650852 0x1d0c2ed857b0bce 0x210c3ac86db0d66 0x103c51c86ae8853)) (q (w 0x24ea35dc55d13f2 0x1f040cd86bb0852 0x139441086b710ca 0x15ec2f3849d0bca) (w 0x66e35987430bb6 0x10a628f8253125d 0x27e226dc4db1451 0x24dc4fc44e5940a)))) (q (q (q (w 0x44608887788af7 0x27e42bd84c1096a 0x142698778896b 0x27e426289f91032) (w 0x9627b80248983 0x1e4c1ca8853016a 0x1f0400288190356 0x74426144f78336)) (q (w 0x74606b88ef078a 0x1b40b2812d12b1 0xe540e8800f01c6 0x1b63bc80590652) (w 0x1c5a075c4ef01d5 0x1564180882d0cce 0x1b1443a84470866 0x9fc121807d0dd6))) (q (q (w 0x3c22b816f0dea 0x7f4296808f01d6 0x214c1848819017a 0x16403687931002) (w 0xb844f684f70ef2 0x1574413819b0f82 0x12d44fc85e11682 0x195c40c406d8982)) (q (w 0x1a8441687c10562 0x3ae4668792811f 0x59600281ab1032 0x1a84416808f0ef2) (w 0x27e4260806d0fea 0x66c3e085e11682 0x21fc05a890480db 0x173414884f90fea)))))) (q (q (q (q (q (w 0xf2c1e4408f8992 0x16dc55d8b1102df 0x1e4c1d684fd0c36 0x1de404788191002) (w 0x1f04194866702ca 0x1b4052408f8336 0xb9c1db406d811e 0x228453e800e82cb)) (q (w 0x138431884c903ce 0xa462e886130e2e 0xac63e085870be9 0x127425284251041) (w 0x22fc1f585e701fa 0xa443a9875910ca 0x203c04785db0562 0x66c0d5877908b6))) (q (q (w 0x96c31381e903fa 0x15520f4c06d0a42 0x1f040f4882d09ea 0x2920f4c79300da) (w 0x1eaa148c95b0bda 0x1e4c05e829103d2 0x740fe806d011e 0x961ca8024803b)) (q (w 0x7605a87c1003a 0x291a05ec95b0bd9 0x1b43e085f50d42 0x1fd405280bd0f56) (w 0x1b404781fd003a 0x2960cd89b8803b 0xb84052801d0615 0x754335401d8336)))) (q (q (q (w 0xc4407863d09c2 0x214c0e880b5001e 0x1f043b78695105a 0x143bc806d011e) (w 0x7440c88010f26 0x1a5441640318336 0x1e4c01887f50116 0x1b400e88191002)) (q (w 0x763e0819b011e 0x5ba018c4c90ef1 0x186c1d784551576 0xc141e5832909f2) (w 0x22e2e5801d053a 0x134c224807b02dd 0x75427e850f0a1a 0x1440087790f26))) (q (q (w 0xdd4194808b1032 0x12742f4874d115a 0xdd41d781d50a1a 0xa7418283cb0bb6) (w 0x172c278861b003a 0x1bc477408b8cce 0x1acc3a185e9093a 0x1fd41cc87931002)) (q (w 0x143bc85db0116 0x199c2e584f10c36 0x23e09d855a8117 0x20042dd855d0d6e) (w 0x1f9426f82e10116 0x12f420883c30706 0x1e4c015806f09a6 0x172c278861b0732))))) (q (q (q (q (w 0x23bc00287790cce 0x20641c189c68117 0x172c278861b0116 0xfec224408b8cce) (w 0x6140c1895f0a1e 0x1122052c4f10346 0x143c05ec50d09a6 0x2064002877903aa)) (q (w 0x26aa052c4f1014a 0x2d7a09dc20b0aca 0xa0412a8411028e 0x146c09d87ab059e) (w 0x143c4258447101e 0x29403781d9093a 0x22c3fa83af05c6 0x13c449d861b0f82))) (q (q (w 0x172c31183cb060a 0x1314088408b8cce 0x13044d540a589a6 0x62a088c08b093a) (w 0x60e492814783be 0x1de20c2c49d00dd 0x5c2087c005021e 0x2bbc0c381a5072e)) (q (w 0x211c40689c70b36 0x14340878819030f 0x199c278849d030a 0x1de43208666821f) (w 0x61c40c8185800a 0x199c278850d0116 0x62e47781a8830f 0xe5c3e0419b924a)))) (q (q (q (w 0x68e43f823b0fea 0x17a44fc80a5030d 0x43c0d186b30e86 0x22c41386670056) (w 0x8641718110814b 0xeb41cc87c10fea 0x43e04588270cce 0x34c06280311031)) (q (w 0xc6052810f0f26 0x1e4c069880d1031 0xc405280b50cce 0x1de40ea850c821f) (w 0x13f44068819000a 0x29405a8031021e 0x166c30e40318cce 0x1f2052c29d09e2))) (q (q (w 0x7544f4819102ce 0x1a943c984e10f82 0xc6c05a80d308da 0x1d0c19388ad109a) (w 0xfb42f4844d0e9a 0x12f440789f91042 0x6143bc849d09a6 0xc44468819000a)) (q (w 0xac333808b104e 0x27a455d807c8063 0x20842bc82190f82 0xac26984bd101e) (w 0x16dc00287790062 0x2d430d85cb104e 0x75428680d30f26 0x143bc80d30f26))))))) (q (q (q (q (q (q (w 0x43e1e187e48117 0x21fc11d87f500da 0xac2f3874d115a 0x1432036c8270062) (w 0x12740c181470316 0x22c03684ab101e 0x1de41e5861b0b96 0xeba036c4f1000a)) (q (w 0x1f94477801d053a 0x12ac4078183028e 0x13f43c98871093a 0xc41e5830509c2) (w 0x22e03680050ef2 0x446037819b0a19 0x20041624167897a 0x1d344568005003a))) (q (q (w 0xc401584a10bce 0x56414f8376830b 0x1e4c1d6818f0f82 0x21fc48980b501a6) (w 0x24943fa809305c6 0x143c0c287e50786 0x1b341e983d10362 0x1d3445688510e82)) (q (w 0xc401584a10bce 0x1de41e581671042 0x1b6045806d000a 0x35443a836d1081) (w 0xac2838ac30e86 0x203a045c5ff05c6 0x22c24e84ab0306 0x143bc803103ce)))) (q (q (q (w 0x1b4416801d0fca 0x804456891282cf 0x1284283808b0e9a 0x10c42f681191042) (w 0xac06b81770f56 0x1bcc3c980050ef2 0x1b441680310bfe 0x1464230411985c6)) (q (w 0x138c39b88ad10ea 0x1d043a687430182 0x141c561843b0116 0xc401584a1089a) (w 0x1b441685ff05c6 0x3c02489248117 0x17fc379879302ce 0x12f408c82e30062))) (q (q (w 0x208408f806d105a 0x1de400e87e50116 0x743f2821d000a 0x21d410b83388093) (w 0x22e3a68743115a 0x9dc02c85e304fd 0x27dc05a81fd0f56 0x1f9417088531372)) (q (w 0x127450e855d0786 0x22c28384ab101e 0x143bc81d50056 0x1d74428875310ca) (w 0xc402482170672 0x81208cc06d105a 0x1fd417185ff0332 0x1d7436688510232))))) (q (q (q (q (w 0x267c10b83390ea6 0x1b441680310092 0xa942854119800a 0x161c463811f0e0e) (w 0x243c42087e509c2 0x127450e855d0b62 0x128441084ab101e 0xc4024808b0a0e)) (q (w 0x754036882d0056 0x1adc43280050ef2 0x46442187590db6 0x12d4290856682cf) (w 0x1fd41e187e50d62 0x1d6419c86cf02ce 0x46435b884310ca 0x2084255849d143a))) (q (q (w 0x12404585070942 0x1b4416802b0062 0x161c0b085488233 0x1eac3ac83e71252) (w 0x1ac425a884303ee 0x1fd41e187e51002 0x34c59881a10d8a 0x280c08c879309ce)) (q (w 0x157424e84a11042 0x1240458a1d0a0e 0x143bc806d105a 0x19c2024c0310056) (w 0xa54155406d8992 0x1aa416b80030036 0x1be41f186db07ee 0x1af4421867913ca)))) (q (q (q (w 0x223c10c871709d2 0x1b441388c710ba 0x104c02488190d42 0x7455a879305c2) (w 0x27dc3d540038062 0xc3ae88ad09da 0xe0248819003a 0x6e4288a350f55)) (q (w 0x8ec156817b07b1 0x209c46381fd0582 0x95408b88f50506 0xc400d805906a6) (w 0x1d7434488ad10a2 0x1d6445f8a1d0aba 0x87c007408b8056 0xd4c47a88e5045a))) (q (q (w 0x17f408cc55d00b2 0x22fc50e808b0f82 0x2064264802b0eb2 0xc3f287930092) (w 0x2d0424485e48117 0xc401585e1104e 0x36c1e641618f56 0xc40fe822715ba)) (q (w 0x5820b3c0491032 0x12440c84c90ce2 0x8240b2417b8f26 0x1d344568a8d0436) (w 0x116a0b2c02b0bca 0x4640b28827045e 0x206401887c102f6 0xc3f287930092)))))) (q (q (q (q (q (w 0x16408b417b8116 0x616420821c8307 0x60e0188183118e 0x15744a285870309) (w 0x1d342e883fb143a 0x5ec0c1801b02c2 0x1e4c00187e50116 0x12440c80310056)) (q (w 0x2d0449983028007 0xc401585e10f56 0x86433c408b904e 0xd4c3f2801d118e) (w 0xf9c413808b0b06 0x7540738af516ae 0x1324018800309f6 0x1fd2001c0491032))) (q (q (w 0x13ec0ea80e70cd6 0x21d40b28793068a 0x5042f287c10e86 0xc4015882713f2) (w 0xc40780491032 0x1461a980508117 0x22c2e884c91209 0x20620b2c0491032)) (q (w 0x60e024817b89de 0xbf4128897702d1 0x254c4ab416986a6 0x1a8425287f51042) (w 0x14740b487e5056e 0x22840b2800f016a 0xc42f0818314fa 0x1744001880f0992)))) (q (q (q (w 0x59602488190116 0x24120b4c9f70039 0x174426484fb01ce 0x17440b3854c8307) (w 0x1c5c2c380491032 0x146c0c080310422 0x6c3e081830f26 0x22b443a81690fca)) (q (w 0x17b42f2874d0e86 0x22c2e881650f56 0xc401584c90006 0x1a12001c0491032) (w 0xc440fe895b0bda 0x58402488190056 0x6e06281bb04b6 0x17b424e84a90045))) (q (q (w 0x1d0c50e85070aba 0x2064015801b0d66 0x58400187790092 0x1314338401b84b6) (w 0x25c13a895a8047 0x114c20784e50eea 0x12a42588821101e 0x22e50e8507093a)) (q (w 0x22c3a688511341 0xc4015801b0f56 0xc3bc80491032 0x26e44e787e48037) (w 0xcfc00781fd08ae 0x16720b0c5d1125a 0x1fd418580b5004a 0x161c30688410b56))))) (q (q (q (q (w 0x20642b68aff02c2 0x19aa012c7930c06 0xf0418581d9016a 0x268a0b0c60d0b56) (w 0x743f281610b1e 0x2b9454d87f50f82 0x9441383550192 0x1d0c45688750172)) (q (w 0xc4015808b0e9a 0x1e4c27d80030ef2 0x9602488190036 0x203c2f6874312e9) (w 0x2d342e880350d66 0x147c3b787c1118e 0x2d407880df001e 0x1de402488190062))) (q (q (w 0x1eac00d87930006 0x141a01ac587004a 0x203a045c02b0756 0x22c24e84b116ae) (w 0xc3bc8031118e 0x206400d879309f6 0x19aa05cc7ab0092 0xd405c87c10392)) (q (w 0x206400d879309f6 0x179201ac0250092 0xac4138a2706aa 0x6c00187790062) (w 0x115c17f85c08193 0x18e404241658ba2 0x1f02042c5d105fa 0x3c07881f90172)))) (q (q (q (w 0x32428d8165010a 0xd43fa86a10fca 0x206400d87930b0e 0x941b987ab0092) (w 0xf2c2f08003060a 0x3c2628240806b 0x1f940b280850bda 0xac2ff86a1107e)) (q (w 0x6c3c984fb0062 0xdcc3d580491032 0x17840018305004a 0x21628d80350796) (w 0x22443f281610f81 0x22b443a85ab02d2 0x17b43a68743107e 0xac24e84c50a0e))) (q (q (w 0x6c3c984fb0062 0x943d580491032 0x2d4454140b9806a 0x12a404587c08193) (w 0x255c06488210ede 0x1fd405c824112a6 0xc42e8851b010a 0x1e4c27d80030ef2)) (q (w 0x1eac02488190036 0x1ae41334003804a 0xd40018827144e 0xc418280250f56) (w 0x208422984e48007 0x20b452388468037 0x9602488190006 0xc416847710fd)))))))) (q (q (q (q (q (q (w 0x1d3445680491032 0x36c08d86b8806b 0x11142c3880d1446 0x22b418d80350fea) (w 0xc142f2874d0e86 0x20b427c80310056 0x743f287c10006 0x20642648025104e)) (q (w 0x4644fc40858092 0x20642f080851682 0x743f287c10092 0xc343c54085804a) (w 0x3240078793068e 0x13e42e6803113da 0x1f943e08003105a 0x12440c84c5003a))) (q (q (w 0x179c254801a8117 0x9c04587f5006a 0x2d044fc8255098a 0xc401585e10aba) (w 0x2064001882d09f2 0x743f287c10092 0x6e0428779004a 0x206400189391059)) (q (w 0x3aa00ec7c10092 0x22b400e87f5146e 0xac00d85e50e9a 0x20b402488190062) (w 0x2143bc87c10006 0xc40ba80ea8037 0x12440c8003105a 0xb0404287790f82)))) (q (q (q (w 0x743fa401b8036 0x2d9440c401b8036 0x76001882d0092 0x6c012c29d0b35) (w 0x254c2e040278a42 0x115423c8b630a7a 0x13e42e68027104e 0xc41680491032)) (q (w 0x13243c58778804f 0x12440c8031093a 0x763fa801d0f26 0x278442182c11539) (w 0x17844138b410476 0x278201ac01b0062 0x2d0402c835315a6 0x179c252880f16ae))) (q (q (w 0xc401585e10bca 0x2064001882d09f2 0x9c42340858092 0xc41687f5003a) (w 0x93a00ec0491032 0xf5415e80790d2e 0x1b6c198842107a2 0x79c35b884310ca)) (q (w 0x39c06d887f0f26 0x12440c802b016a 0xb8c018801b0f1a 0x20b4264880d003a) (w 0x9e02488190006 0x9c3bc80ef00e9 0x9e00e801b0062 0x2d8c25b8347001d))))) (q (q (q (q (w 0x12a4407882108a6 0xc403a849d0962 0xc41684f90b9a 0x7400d80491032) (w 0x2b42001c0270fca 0x132401387e508a6 0x12440c80030ef2 0x21405a803480eb)) (q (w 0x56c35987430bca 0xc4015806d104e 0x9c3f2801d0036 0x206400187790992) (w 0xd603a88210092 0x22b44478051104d 0x179c09d874d0f56 0x208401a880f094a))) (q (q (w 0x1f94001877900ea 0x6c00e82e3004e 0xf2c01880491032 0x14c09240038056) (w 0xa0408b809b0822 0x25dc410401b93f2 0xd4c2ec850904aa 0x9e27381c4803b)) (q (w 0x55a018c0591219 0x70201ac1e10992 0x173c52b404989aa 0x1b625e809480a3) (w 0x47c1a9889715e1 0x25da03ac821097a 0xd4c03a887b04aa 0x4455340759042)))) (q (q (q (w 0xf4a045c715010b 0x70c2a840958dbe 0x263a04dc34300fa 0x77c21781550812) (w 0x1b205cc07d0386 0x13c4287406d8696 0x146c22e866e8193 0xc8c2a08229001e)) (q (w 0x36e2e782f30696 0x2b82075c51f0271 0x1afc35e888110aa 0x128c2c8872481df) (w 0x237c263837c81e3 0x45e12d84850826 0x153a08cc4fb0c59 0x134c04d411b8b96))) (q (q (w 0x47e277847c8137 0x14740dc41259016 0x56e2b984288273 0x58617985d51161) (w 0xc8c07689b11169 0x17541798349106a 0x236a0b2c45308ae 0x221c0ab416785fa)) (q (w 0x113426980550172 0x5a62718a4080ab 0x364fa82790019 0x4620bac5b91165) (w 0x30c05b41198966 0x4144c5833512a2 0x4f43a0886505d2 0x2de3a68649027e)))))) (q (q (q (q (q (w 0x20c0c5610d01 0x1b5c43286db117e 0x6160a388ee8307 0x1432083c453020d) (w 0x3d423f4187839e 0x23b20c5c5d507fa 0x68e25c81a18c9a 0x169a0d2c4530175)) (q (w 0x170c24141a98b9a 0x6e601584908363 0x162c2af83ed040d 0xe4c44641c18b26) (w 0x1074044813e838b 0x197c3a686490082 0x27bc1f240418e96 0x74625d8b608113))) (q (q (w 0x2220ecc3a30f81 0x23b20efc3651126 0x282401c814900ae 0x3a01cc39f0112) (w 0x248443e82f905de 0x52650c839f0b9e 0xe626e80390b36 0x143a0f3c0250c2d)) (q (w 0xd5c33441e98882 0x7de2e28a991192 0x18ec1788b550df1 0xf441668ab50de2) (w 0x806270810683f3 0x156a102c22f0f81 0x15bc49182078c16 0x3a108c4bf081e)))) (q (q (q (w 0x29dc51342178a3e 0x120c59a421d8aca 0x33425183d6843f 0x148c30842278212) (w 0x13843fa85ff0f76 0x135c44b850d030a 0x20b44dc88430eb2 0x1d5c22682270ef2)) (q (w 0x1f4c40c84091042 0x171c2e1855b125e 0x203c10f85b50b92 0x9742ae82430652) (w 0x20ac413856304c6 0x156c5a188de843f 0x90c2ae821f0a36 0x89e11e88ba843f))) (q (q (w 0x4f2117c21f1055 0x207a09ec1090946 0x8ee2b08599081e 0x87611782430439) (w 0xa34549806511a9 0xab415481350216 0x1c2c1f180dd12c6 0x25f435b86bd10ca)) (q (w 0x1f042c3853100fe 0x200c30c898511da 0x98412e82490006 0x11342e585650bb6) (w 0x87401188190942 0x146c121855b0812 0x276a032c22f0aba 0x289414c89dd0726))))) (q (q (q (q (w 0x152c1ff800f05ee 0x1f4c4038071116e 0x146c2ae824300ca 0x8bc2f6882d0b96) (w 0x424550885880cb 0x90614e859c81bb 0x1c421188b70a95 0x1f4c28d85d30342)) (q (w 0x68638788ad1226 0x6842468a130ef1 0x176c2ad88030a62 0x17b401188190a36) (w 0x8bc121855d04ba 0x199c53085068343 0x8c40c84a10342 0x98403286030bda))) (q (q (w 0x19610e822f0bb6 0x1baa0d0c22f144e 0xb3409b421d8496 0x8f42b589828497) (w 0x93e11c87c0847b 0x1b3436387530b61 0xb4212ac5db0da2 0x9541bc81990576)) (q (w 0xf4c1e88087026e 0xba431185ff0306 0x23241a68126810f 0x60e0128846826f) (w 0x1a320ccc44709b1 0xea43e042558b9e 0x98617b8b2484bb 0xb4a131c1a31005)))) (q (q (q (w 0xd6c1dd426780f2 0x554055815684eb 0x9de1ad86988157 0xaaa13cc2b50f81) (w 0x5f41f188d5051a 0x1af416182cb0366 0x82c44880611396 0xb8c25680c5008a)) (q (w 0x18420c87aa80c3 0x18422c87f480c3 0xfa427086170b0e 0x12ec410832d044a) (w 0x1f0406285c311be 0x170c00a882b0c32 0x2d343d540159056 0x22b44b087e513aa))) (w 0x18643e080150e12 0xac0c51056 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,113650464588117320581734455),(1,8120705077),(2,5704785945),(3,5132053781037403812688679917920276),(6,37886912840539042921129371954905817235),(8,26374651980),(9,2804112281281264459785),(10,626466878002559047759181357081),(11,139102516641949),(13,7379521881134630641769),(14,824251650809995383),(15,134698496884788),(16,128450877253388956818538501),(17,15369674953),(18,15906668589),(19,126035239624306298745757716),(20,125357748953229),(21,974901),(22,23021371794696031652107610808881068387669539758213),(23,117110270763165),(24,7416419872882147139734),(26,7859182271293690118280),(27,1711438235534327859),(28,9335097442525804667049),(30,22064925534484117701410825),(31,84628054184644544429211665),(32,933438224939442465862746030097),(33,732891939054826204498636382225),(35,1697904891965882393),(36,136905573720217),(37,70126147015730145602445445),(39,7221379649562506696173298448048133),(40,9334867750697464701061),(42,3813890246368334787164572014708374904375009365),(45,41211017252701484382139467361456160916),(46,574464631308560197744541761668),(49,1581110),(50,1031382042719625255),(51,3726625148993387438105),(52,73752334156245127333748893),(54,968374537346556052),(55,14765719697),(56,134155586674835),(58,100616656592982),(59,299617156656059790017484439577),(60,222654191878160),(64,125908377215157),(66,58280492236830),(67,37783396267789414484508712),(68,869298094524932256),(69,841831266753556112111304949780),(70,70124486732194071404748941),(71,124830151182383038876540978),(72,940942028977764200924332793892),(74,4722911483302722936864),(75,125907370320038),(77,7416419880579198337177),(78,527417166975350715090345664537),(81,75264229422138395664466073),(82,139103523274797),(83,13909408048055239270455),(84,124824727087445609443172371),(85,7969822190145161552008),(87,9297978762851137363993),(89,309521583554027071049585500185),(91,513165417214723549691954930969009270685704),(92,465542171180979669192268052554298782572629),(93,118211795894422),(94,990906827725283472),(100,16980246688),(104,38093843212687772996806961880602305824309909798916),(109,9335083926229162860692),(110,56826890362042128650822106112078323733),(117,6862990530722766553251),(119,765079589112872284153543426068),(120,309521885785477477703784570905),(123,250090487439994165207266304020),(124,954852741670437013),(127,12544348967910376710169),(128,16712007893),(129,16711491668),(130,11437512782895235981337),(131,1098999269787607188),(135,1531958),(136,14765719744),(137,92916786143257),(138,117659824758903),(139,9187509973083421745193),(140,9003038046897097474205),(141,139103590564018),(143,1098997070630109332),(144,136904768659655),(145,1139510223138267289),(146,73752444949300110031134868),(147,1121522215525204136),(148,13872496543862459277337),(152,14430150854),(153,89464348029142593159110664),(154,1396168114978594847),(155,1121522215525195944),(156,8449568162991865888931),(157,36573252999091418627940393),(158,84628017489329074265554952),(160,4722929490004449599533),(161,100066363891861),(163,118760745934993),(164,9335097462317617946793),(166,9003042532902391062676),(169,7969952807180618244249),(173,118210990252195),(175,1387164214258737197),(176,124259109626037),(177,17174696153585400665661545812768036687495945199624),(178,959382731389051049),(179,1099004217254142115),(180,102763306844202650837819412),(183,102266796490817),(186,990910679572963476),(187,6752269525636653154451),(188,6752301057431852834969),(189,1810516),(191,136903694819512),(192,37783396429922299873255465),(193,139103523479597),(194,118760746213529),(195,14765719745),(196,8154023897059201384501),(197,7969952822025367494789),(202,16711622825),(204,74961407666921881294012561),(205,12886220944),(206,96718788363530905437044760),(208,57728051781671),(209,14430052545),(210,14430150806),(212,139102516355219),(213,1387138925356883993),(216,16980582601),(219,307644838346153365677445880116340106682423),(220,13872496525718638207017),(222,11806492703663296061457),(223,92363339210797),(224,69288463721752239062987683013098577949),(225,110511523045513),(226,139102516633781),(227,12953329821),(228,1319069),(229,4612231018859391885360),(231,1581217),(232,139104932782264),(235,107598382910851808959569961),(236,139101174472748),(238,7969862727489610219665),(239,106115489931417),(242,959369537115234473),(243,1139544861445947437),(244,14765260881),(246,136902688120985),(247,120960709206176),(248,14020102025496744124445),(249,13872528070708044423193),(250,9002857884217620324500),(251,136904567324825),(252,7708107969703015610921719473356824),(255,14056833363716612849684),(256,1098996520873787485),(257,103914385932340),(258,125905424130092),(259,93700311327306339842449461),(262,13134563722822712401961),(264,767598088328103491802394714165),(267,15234908292),(270,1396146124611772451),(271,9187019038390692945959),(275,125906229551269),(279,540489683336241191),(280,6936804533563372544133),(282,9003042556543233237125),(285,8412611580464902881321),(286,9003042556543233335429),(287,102762089264516543759458309),(288,16913375277),(290,1693459571354312792),(293,7646785371008067012605100956164136),(294,6896318882398371636432019523182612),(295,125906229436460),(298,16980025517),(302,139100905971756),(304,9003042535651170082964),(305,14430052416),(307,2361403943108284235792),(308,56826376489898645969313925),(310,13909313461468149473316),(311,396363501016621075),(314,869294245495963801),(315,1031430430157873305),(316,6936768498718703976492),(317,51511499777524971436995572602646183956),(324,136902620930217),(325,16711491636),(327,66498041368788904935923860),(336,139102986403949),(337,589386341256043423616385643722413902561284),(339,4722911466806760087572),(345,14832803868),(348,316950433453518819314735964196),(359,15638241320),(363,1441222253865197613),(365,106115422888105),(367,38690090736086476329975840),(370,93393504530379916156772393),(376,224308761567277),(381,117659959255191),(385,881451998061998919590626107433),(387,3449173),(391,309517654655852345187541221396),(396,9002857885867424686243),(397,3416421),(398,846777897163456660),(399,693278159549389463959103520788),(400,7121285486749423108249),(405,1121522214787023001),(407,170427993604118),(411,71335072925416768129892485),(413,38690238463192242951258200),(414,102266795630643),(415,1099008066819793060),(416,14430126281),(432,7416419872882549883033),(433,16711590041),(437,136905573802153),(447,250090487513794652300986621972),(450,59155595247797978153627314209654808612),(453,869297544769118365),(497,3481901),(508,126035128867289459990429732),(513,37783396429922298933616672),(514,38690238458677647133483049),(515,16711868617),(518,13872496543862660702233),(523,8449581680390569140357),(524,136904567169193),(533,55617340025843423485517960),(534,102763306898245296610058260),(538,55616823422429918816935959),(539,1099008067021611172),(542,70126146975193350909665413),(545,9334921792793481552025),(551,3911092595229584539652),(556,1139547609687924923),(561,1031423831812808851),(562,2535568626940742411777438338326564),(564,7121289988699245977733),(568,1387155418031357981),(573,37782769240638636752740393),(577,16712106185),(582,103370574064449628414599193),(585,136903627784390),(586,139102986608828),(587,36573843348955968313925668),(588,139104932528281),(589,51343540957882851730384356663802232852),(613,139104932520089),(614,32038932517217279364317214),(615,8560118009301034098824),(621,68614510224961079554097303),(629,1860053720273141802),(639,139102516682909),(641,940937193163728710173769506836),(642,1499200),(643,13872514559911377174593),(658,299617156803692288304012959785),(663,37783396366882899803652125),(664,524346),(665,55617266180278545673420828),(671,136905573867673),(672,9003042532902390931589),(673,1031427131153162388),(675,103367511432038939214929939),(683,2535603289261842384427231020949533),(698,7822230220408129495172),(699,1581114),(703,9298258017364317905060),(704,70124486732194071404814481),(705,7416419872882147139732),(706,6368978705862242901244228971757586),(715,118210990366873),(719,7416419872882415657113),(720,990906280721260697),(721,9002880402215488741524),(727,9002835366219215044756),(729,15938536383717355175986),(751,139102650900633),(757,13872514559910437650497),(758,109959283810345),(759,120960373383315),(763,16980123829),(765,113643749955258444944171081),(780,139103590424749),(783,16980082869),(784,14765719705),(788,1121530462063829173),(789,216056316706820),(791,1237136),(793,1769685),(794,26911522892),(795,126033652970105136648265733),(797,224853215133712),(799,138551418126390),(800,16980312217),(801,364833354346119184),(802,3481897),(803,309521886043754414385807376404),(804,3547417),(805,3209999211443603578900),(806,118760746262673),(807,139102718173344),(808,10201243713),(809,1387155418434150425),(810,215507366297616),(812,220455168622608),(813,217903139613466025860607934472),(814,1764780104669363918885429608390676),(815,3514697),(816,136904768413877),(817,3416379),(818,12544200349122673844244),(819,138547123134529),(821,8117409660681015500948),(822,9334921795542260678804),(825,3514649),(826,4501446951832549498916),(827,106114146811944),(829,1121502422235455648),(830,14020088513050138288157),(831,196266382737444),(832,4612231011161266937911),(833,69218825421186621683056793),(834,4612231018860465627168),(835,14500537022695069630468),(837,3547433),(839,120960239280285),(840,32039338390617948640468996),(841,106115490054313),(845,16711852233),(846,250085953230147709618180325384),(847,990906280117223606),(849,3219755),(853,3416365),(854,604183655802242430055725826121),(855,767592950393374635976808652853),(857,3416373),(858,1032473428561955796012945801221),(860,125356406538277),(864,4722911475602853109780),(868,972894630654935068),(869,3547447),(870,3383611),(882,55616823408919120069165201),(885,170427993727014),(886,170427993726998),(890,97318390276254),(896,113945981428162206223736900),(897,4538367472023697268772),(898,316949223310056448389739257888),(901,3383639),(902,990909029164671124),(905,316950433490470861954093908056),(906,12544182333624451440660),(910,8707894651364685938852),(912,14497259680),(913,8449455562006669402260),(915,106114751766686),(918,124826092412248034099478578),(922,963880281621602393),(923,15237560108916392214578),(924,25691703047370651400871958),(925,30240126713876),(927,1396163717200535577),(932,36574359961388218787110948),(941,1396163716932059161),(945,136903694680233),(948,9002857885867424719011),(962,136348099911745),(963,32038231518424479794610180),(964,9002853382267797348521),(973,9002857885867424645277),(977,14765719580),(980,11400511223751936237593),(988,1121530463204679863),(1005,134155586723987),(1009,767549120522879439253427847172),(1013,1391660117573165081),(1015,136905037226148),(1021,8560307172580884021413),(1022,1031427131354554541),(1024,1387155418165714973),(1029,7859263336088862007444),(1034,9002839869818506780819),(1049,11363649243207575085076),(1050,99517145063570),(1051,3088693),(1052,959369537316626589),(1056,1711438235534458939),(1057,3449141),(1059,16980476117),(1060,477423344224976900),(1061,105565600006289),(1062,3416405),(1064,3547457),(1065,169328482099220),(1066,3481957),(1074,3383607),(1076,1121523864054464665),(1078,31435797993673398440861732),(1081,136903493345433),(1082,3416445),(1086,8449478083853298245780),(1087,169328750534676),(1088,3514709),(1090,1387164214258737193),(1094,16980287676),(1095,1387164214124494893),(1098,881444743769085349933539803140),(1099,1319065),(1100,14020228127938262810709),(1101,604184865318429938479321612420),(1102,76473118411316372855619747),(1103,7896107249999589056584),(1105,30528587061584316315639828),(1107,2531609),(1108,2048741264040418498981349084528648),(1110,3547445),(1112,134155586937010),(1114,117110136389781),(1115,125906229436562),(1117,12148170884),(1118,1099002568187986067),(1119,3449209),(1121,73752592536779443454517410),(1122,959370087072440467),(1123,125352715067437),(1127,139104597221564),(1128,815246651652546713),(1130,477423345030381584),(1137,842272647731716245),(1140,4722911469007931088964),(1142,1581200),(1143,1532048),(1144,134702322122836),(1149,1387141124380196884),(1151,9002880406064584663187),(1153,9002857885867424555155),(1154,1098999269854716052),(1155,136903694753973),(1161,169328750534692),(1162,10805780508),(1163,113643749955258445145481289),(1169,972895731106521238),(1170,1499280),(1173,16711983319),(1176,92919940923524),(1178,1396180759630766118),(1182,139104597409885),(1190,16980541628),(1191,12544240881519320178708),(1194,8560320698775009304709),(1197,125908377215140),(1200,1387155418165714969),(1201,103367511405016791560798230),(1202,120960708771993),(1207,4722929492201056985136),(1211,7932928714643804045465),(1218,16980541676),(1219,117655865073749),(1220,316949223900419794599369949204),(1221,11437512782895236112425),(1225,136905573728409),(1228,1121530462063829145),(1230,7221379649562506678158901750562836),(1232,1441222253865050137),(1234,12544781314024360411156),(1235,1855549574849822808),(1237,4464580488581026824228),(1238,136903493427353),(1242,16711852216),(1244,169328482099236),(1245,12544339963460102823956),(1246,136902688047273),(1249,869294244891959449),(1250,12544231877068844466196),(1251,16980287642),(1257,9002853380617993003156),(1258,136904567087273),(1262,134154512908451),(1265,84628054391824420939399176),(1268,66497856833785376866992273),(1272,12953542710),(1273,14027399361),(1274,106114751733918),(1275,1387138925357015081),(1276,125357748330601),(1277,37782916828106975730901028),(1280,1062975419295572137),(1284,869294245496037524),(1286,4464566977782278955049),(1287,7121289985950198505625),(1288,1810460),(1289,13490462873),(1290,118761685852310),(1291,1396207701625069618),(1292,1139516820744904867),(1293,30528070435645666550423560),(1294,13872514559911377305665),(1295,13872496543861586862121),(1298,8449410519962276364451),(1299,125352446599209),(1301,8117414157133615824923),(1302,1531968),(1306,1441222253865181225),(1307,1387141124380139545),(1309,1441246447349014569),(1310,139104932823228),(1313,5030641754480161663230886806749332),(1317,819754096349077556),(1318,1139544860908757020),(1319,139102986346524),(1322,84628054184644544429195281),(1323,9002826357370692771973),(1325,89464348029139843910148101),(1326,767558489697981452629196275716),(1329,391859900516835353),(1330,16980582588),(1331,99517816127620),(1332,103915995889692),(1335,9002857884217016221828),(1337,2393542227302386202213211216969736),(1340,1581073),(1341,13134568228071808999492),(1344,93694813427370517996896260),(1346,564565343267803087557919940633),(1348,1387164214527172649),(1353,16624242828372074685399044),(1354,136904567357624),(1355,16711983257),(1362,6937351642939786918200585111257110),(1365,1693423836756377655),(1367,16711590057),(1372,1711436585126092892),(1374,972895730502394009),(1375,139102516682933),(1376,139103590645948),(1378,36573843421021808689061933),(1383,238052857880624),(1391,36573991008492346287743012),(1394,1711438235534450789),(1396,41211017227940567828637549377560445076),(1397,4464580488581161066532),(1398,6715371477258046119973),(1399,14765170835),(1406,9003056068993060020293),(1412,869298094524989597),(1415,138554371449009),(1418,4381530368342878032642343640907921),(1425,136904768422041),(1428,8449599694786998206597),(1431,9002857887516893552788),(1434,125357748199465),(1435,1396163716932083737),(1438,495231025565569714135125794841),(1440,136354744041577),(1443,1139540462862344373),(1445,9002835366219483422873),(1448,117112149655684),(1453,8412670170687277965337),(1455,8560230603689764896913),(1456,139104932790456),(1457,9003002018649834406021),(1458,139102516633757),(1459,134154512982179)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2375162 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdac18286b90621 0x170c38488ad018a 0x1440180151056 0x16242c7844e80c3) (w 0x17fc171867d0e6e 0x1bfc104821b0056 0x20820bec3070eb2 0xcac4cc880f0cca)) (q (w 0x200c06983690b8a 0x24ac410420989ce 0x826104877901fe 0x543bc83691325) (w 0x17144018209105a 0x117c0fb40159056 0x5441580050ef2 0x7de1b48498802b))) (q (q (w 0x20cc1f684e70935 0x1eac35c880f105a 0xc142b8856f16c2 0x1484170855d01a6) (w 0x1f941b484d50bf2 0x82454a88268413 0xef4415836909aa 0x5f4294867c8413)) (q (w 0x826104880282fb 0x135410dc1950ec5 0x20d433642258ef2 0x28641cf88c5116a) (w 0xa06462883484ff 0x192c41084bb0435 0xe2c3fa82890fca 0x3340ca8793137a)))) (q (q (q (w 0x170c1b5421b8206 0x1d640be88fa8507 0x11d43848307115a 0x20b20bec5ff09ce) (w 0x209c1f6817d0506 0x203c25680cd0832 0x40c10d8195137a 0x1844d2845882fb)) (q (w 0x27c2030c0cd0bc2 0x11d438488ad12c2 0xfb4030882d09ce 0x26f440784ad019a) (w 0x1fd4081821b032a 0x22b44b0406182fa 0x544ea87090fca 0x562f081030436))) (q (q (w 0xa2c00a8061104d 0xbd41914015844a 0x44c11240618466 0x5600a88030bc2) (w 0x240c081c8350639 0x44e41682030b9e 0x5f618c8903001d 0x5420cac2810f35)) (q (w 0x7540ab80530c5e 0x206408c882082a3 0x1f0456284ab094a 0x203c29089f90742) (w 0x23ba08cc0031006 0x29c07e87f50dca 0x214416b819d0916 0x141c3a0874d0e16))))) (q (q (q (q (w 0x127409781730c46 0xc3e988d10f82 0x12f4410844d0bb2 0x20ac0a884c91032) (w 0x44c3e9419d802a 0x231c42087f48227 0xc7443a85d30722 0x245c41a87430b5e)) (q (w 0x6743f2801b02ee 0x2064410880f0bb2 0x13240ea84bd0b06 0x1f4c46887c102a2) (w 0x20ac00181130c46 0x34507401b802a 0xe744e1887d106a 0x6c40181d311a2))) (q (q (w 0x146c50b855a801b 0x1adc2ae89f910ca 0x176c0fe83091356 0x15b4142411385c2) (w 0x77c1ee88ed00a6 0x209c2eb811882ef 0x10440ef811302ee 0x127426484bd0b06)) (q (w 0x20ac30181d302a2 0x200c1de87e5002a 0x3600687d30036 0x110c0c881ad13e9) (w 0x3441683a509fa 0x3600d880303a6 0x1f4c00181df1005 0x54415800d01ca)))) (q (q (q (w 0x1adc432827a8037 0x2d400d83dd0616 0x200c1de87e505c2 0x1f4c00a882b0006) (w 0x200a006c00d01ca 0xd9400dc7d30006 0x54415800d06be 0x80c1d3809c801b)) (q (w 0x343bc80051032 0x5441580030fa6 0x1fd44e9809c8227 0x141c3a088650e7e) (w 0x1440c85d501e6 0x12a42ed80030fa6 0x343bc80151056 0x46400b882c8233))) (q (q (w 0x3cc27d81071042 0x1440c81130baa 0xc3e9800d0ef2 0x200c00bc0151056) (w 0xd2400b87e48227 0x20ac40180030fa6 0x76c1474017802a 0x46600b83a109f6)) (q (w 0x174404b82730afd 0x203c20880b3104e 0x208425487c1105a 0x61a04bc0151056) (w 0x1f4c0f78097098a 0x1de427d81db06b2 0x25e08c8017001a 0x7bc059c75b1041)))))) (q (q (q (q (q (w 0x1adc43284fb03b6 0x1de404b80b50616 0xd3c3f282e1001a 0x13fc00b83590fa6) (w 0xee400b4097802e 0x546035859a8233 0x23b40498a2b06f5 0x1b3434783db0bfe)) (q (w 0x62443f86b703b6 0xd3c3f282e10796 0x206406680151056 0x1f4c0068779012e) (w 0x4643fa801706b2 0x3ec134859a82ef 0x2b040c98197015a 0x187456081510c3a))) (q (q (w 0x3404b88ed09fa 0x20b41d2811906b2 0x5c0ed801702ee 0x25e0e38802802f) (w 0x206447880690fc9 0x1408987d30406 0x180c04b83cb0006 0x343bc80151056)) (q (w 0x1fd404387e480d3 0x27441c802f053a 0x20ac12d80051032 0x5c0068779002a) (w 0x20642ea8194805f 0xbc04b409d802e 0x25a034c069105a 0x20ac03487d30006)))) (q (q (q (w 0x5c0444069802a 0x2340c7409780d2 0x17a40fe81590aba 0x198c3a0891306f6) (w 0x1b1443280b50d66 0xf744768b370e76 0x12a41de87e50212 0xb8c27d81ef1042)) (q (w 0x25c1ce87d30056 0x5c00687790bfe 0x20ac27f882d00d2 0xe2c3fa408d802a) (w 0x272046c017011a 0xc3e9802f0406 0x20ac22f808d1006 0xe74349402f802a))) (q (q (w 0x20640028803002e 0x2360068779005e 0x23b4198824316bd 0x17a43f2855d0d1e) (w 0x6244328743077a 0x194c41686b70d66 0x2243fa83a505c6 0x2343e9802b0716)) (q (w 0x206400284af1006 0x544158069005e 0x3600b800d0ef2 0x17540a681671169) (w 0x175430b859b02ca 0x200c00187d309f2 0x341d880151056 0x271c0d6816e802f))))) (q (q (q (q (w 0x341d88017005f 0xa7404340179006 0x22641683b100d3 0x202c3f2847d09f2) (w 0x96c26480ed02a6 0x1f4c2ea87f5001a 0x5441588030006 0x1b5c2d284ea811b)) (q (w 0x15740dd89a1012a 0x7ec14382af04fa 0x38445a8251042e 0x1f9417985af01ea) (w 0x20b433385ff010e 0x5c14e83a90456 0x96c2ea808d0ef2 0x1f4c00687930fea))) (q (q (w 0x5441588030006 0x1bd42ae8580802f 0xf1c2508713124a 0x21c3f28075003a) (w 0x139c2ff829d0456 0x96c41686670762 0x1f4c00687930fea 0x1de400a882b0006)) (q (w 0x1122043c803000a 0x1f428881af0062 0x1d425e884b0336 0x15744d3408d9042) (w 0xccc16e84cf10ca 0x3a407e8b15001e 0x1f4c2c180310156 0x5441587e50006)))) (q (q (q (w 0x225c26980591006 0x121400187d30246 0x5441584a10bb2 0x1de404687e505d2) (w 0x20644018087000a 0x1de2018c7f5002e 0x2564018005112e 0x1d0c2c3893d0381)) (q (w 0x27e40fe85e90e92 0x1e4c2318815104e 0x173c00a882b001a 0x25e40781230f82) (w 0xbdc1998435001d 0x2d43a0832310ca 0x209c4fc80070bd2 0x203c2e780151056))) (q (q (w 0x112204ec097106a 0x226c064843d013e 0x20d404e82cf0a36 0xba40188095012e) (w 0x1f4c2e7825b0fca 0x23425085d90006 0x143bc87f5010e 0x20ac00b88191006)) (q (w 0x27c0644031802a 0x20d40078179011b 0x225c179892500a2 0x249444b80530856) (w 0x143bc80870062 0xc3e980171032 0x5e00a882b1006 0x54415825b0111))))))) (q (q (q (q (q (q (w 0xbc40187f5001a 0x1de43f280051032 0x1f4c00b835f0692 0x5441588030006) (w 0xbe118817c802f 0x143bc803186be 0x1f4c2e7888d1032 0x14600a882b0006)) (q (w 0xc6446288b50205 0x1f9403480ae80a7 0x1440c80530692 0x1f4c12d80310ef2) (w 0x20b400a882b0006 0x225c02a880e80d3 0xf1c49284a10bf6 0x43f28075003a))) (q (q (w 0x21943858307117e 0x1de43a9875906be 0x209c40c800503e2 0x199c03485d30baa) (w 0x343c98051105a 0x5441580030fa6 0x640187f5002e 0x5e51b88370819)) (q (w 0x1563f283bd0001 0x208200bc02b002d 0xe7c01740698346 0x203a017c3650b9e) (w 0x15cc0638827000e 0x173c01c87790ada 0x176c0068793005e 0x1e1ac80151056)))) (q (q (q (w 0x1e4c41389f90aad 0x20ac40784ab001a 0x2c3c21e4039802a 0xb3c28d887d1136) (w 0xe42e98233067e 0x96c50485830f82 0x20b40f083591032 0xe6c3494075805e)) (q (w 0x1a0c1b080390f82 0x3a441a800f04a6 0x20b42ff807501b2 0xd6440c87f5005e) (w 0x2d1c416402f8002 0x11d42c384e109ce 0xfb43a1884d049a 0x5441584af0252))) (q (q (w 0xe60068793018e 0x206425780070001 0x20ac02a802f0ef2 0x112c1a04007802a) (w 0x231c07886471042 0x139c349839b0f82 0x203c003882d0bfe 0x176c3fa88270072)) (q (w 0x31c257800106b2 0x1de400687931032 0x544158055005e 0x139c0ff8610800f) (w 0x5241f3882d0bfe 0xb3c28d854b0b0e 0x1c2e98233067e 0xbc3bc84af018e))))) (q (q (q (q (w 0x1fd4006879304b6 0x5441588190002 0x212410e863a800f 0x8fc2c682f100fe) (w 0x280440787c111da 0xf9c29588270346 0x2a4082847502d2 0x219400084af002e)) (q (w 0x176c35f88810d6e 0x18442c3852f1042 0x210c3ac85ff09ce 0x343c980d30616) (w 0x20643fa805505d2 0x1c3e980151056 0x1de40f08964802f 0x14bc0c48821002e))) (q (q (w 0xba440c80010796 0x1f4c3fa800d0f26 0x544158055000e 0x77c1ee827a802f) (w 0x34c18586b710ca 0x154174800d0f26 0x5441588190fea 0x43bc80070fa6)) (q (w 0x1d8438a8634805f 0xde431285a90c02 0xe61748331057e 0x18943b08a790cb1) (w 0x4140f980390796 0x1d0c00b802f095e 0x1acc43286cd1102 0x34c18586b70d7e)))) (q (q (q (w 0x176c17480070fa6 0x54415881900aa 0xf2c3fa800d0f26 0x3f439d40078002) (w 0x1c05984530176 0xba418586b710ca 0x193c1d940178fea 0x77c0f084c905aa)) (q (w 0x1adc432830504f6 0x400b87790616 0x1fd400682e9000e 0x23b200bc0151056) (w 0x3143bc84c903ba 0x5c05a800d0f26 0x17200bc001000e 0x12c40db855d04a6))) (q (q (w 0x4e428e8779101e 0x3d445a80ed062a 0x20ac2ea80530bb6 0x9fc41685ff002a) (w 0x1fd40008359000e 0xbe00b87d30466 0xbe4007856d12a9 0xbc2d183230b7a)) (q (w 0xd6400385d50466 0xbe00080170fa6 0x2ca01ac04d0069 0x21d430884e1020e) (w 0x4a43a0874310ca 0x17fc17485db101e 0xbc46388270fea 0x20b4029839b0f82)))))) (q (q (q (q (q (w 0x3c01a877904fe 0xd642ea85a305f2 0x400380170fa6 0x62a01ac0151056) (w 0xbe40078035098a 0x42d183591016 0x5c3e980070baa 0x131427788c2806b)) (q (w 0x41ac85a31016 0x1c00b87d30baa 0xc6c1c283f88073 0x1ab43bc81290e86) (w 0x7f401c880f13f2 0x176c40580350646 0x231c41380151056 0x14c1cd87c1005e))) (q (q (w 0x1c13f882d0baa 0x400b87d306b2 0x22d412980ea805f 0xe6c0178317062a) (w 0xd6400385d500a6 0x18c00b87d30002 0x1e51680018002 0xc3e9839300a1)) (q (w 0x400a882b000e 0x173c1c98030802f 0xc516402f8002 0xd600080151056) (w 0xe61af82db0641 0x2026c3890d25 0x14601a87d30072 0x175407684c90249)))) (q (q (q (w 0x167c007405586be 0x225c2c180ab062e 0xd43e9835f00b2 0x1f943a18aaa80b3) (w 0xc8c05a83c3004e 0xd7c00a882b106a 0xbc416800d0f26 0x417a80551032)) (q (w 0x1f9202ec0350fa6 0x231c4fc81fd0572 0x118c40a83c3104e 0x16440784ab00ba) (w 0xc43c48a570f82 0xbd41af80151056 0x15440c802f105a 0xc600080350fa6))) (q (q (w 0x1d2440788970b05 0x7f411587c1118e 0x15440c802f105a 0x176c06c85d3104e) (w 0x1f4c1af83c30fca 0x544158001006a 0xfb4380891680bb 0x203c4fc84ab00eb)) (q (w 0x176c02e831d00b2 0x2406c83c30fca 0x139c1af80151056 0x1e4c00080551032) (w 0x209c017882d001a 0xd43e980310ba6 0x12ac2af80748013 0x3c07485828063))))) (q (q (q (q (w 0xd7c1b08253112e 0x15601a87d3106a 0x20ac2ed801d0fc9 0xb444d401d802a) (w 0xb3c2e982330ffa 0x139c01888270a36 0x54415825b08be 0x14400e835f0002)) (q (w 0xbc416800d0f26 0x7620980350fa6 0xc8c030880b0d59 0x7440c85d501da) (w 0x1f4c00082f506be 0x2402a401d806a 0x2600e880f09a6 0x2431180391005))) (q (q (w 0xd43e9802f105a 0x2600080151056 0x5441586231459 0x71440c401d8002) (w 0x1c00180050fa6 0x54415801d105a 0x1e00487790002 0x419481e5015d)) (q (w 0x20ac00187d3002e 0x1de40028819002a 0x5e000810f0012 0xd641c485d500a5) (w 0x7600b88030002 0x114c49184db040d 0x2084432840f02b6 0x12a42ae86b7101e)))) (q (q (q (w 0x1b04429849d0962 0x743e980c5054e 0x1f94003800d0f26 0x400b8803076a) (w 0x5441580090ef2 0x1f4c1ac804c805b 0x206425780c7054e 0x200c1da87e5005a)) (q (w 0x243bc8007002e 0x20ac00687930002 0x18dc1514001802a 0x15742b587c1101e) (w 0x161c2a685450472 0x21d423a83e70a06 0x12bc3a68743109a 0x139c06380010f56))) (q (q (w 0x1672003c5d30a36 0x96407c82f715d2 0x12342ad87fb086e 0x287c206880f0aba) (w 0x178428d85d3000e 0x43d584af025e 0x5cc2ed83290c06 0x2a0423740079032)) (q (w 0x192442686b514aa 0x289c206874d0e86 0x21943858007104e 0x176c00087ab095e) (w 0x1e40c84e7018e 0x20842258341101d 0x1d04216846f143e 0x31c27380070dfe)))))))) (q (q (q (q (q (q (q (w 0x43d58819095e 0x1b2c19740078bb6 0x43fd848d0e1e 0x1972004c51b0652) (w 0x245378531016a 0x8f40d188210212 0x289c032851b0ba6 0x287c206880f0aba)) (q (w 0x176c00087ab095e 0x144018793073a 0x4f401d862a8013 0xbb420580dd0dd2) (w 0x424023896305d6 0x1d3432487410e16 0x1eac257841300d2 0x1440185db0002))) (q (q (w 0x561748576801b 0x1eac2ed8a7914b9 0x1440180150002 0x107c27081e8802b) (w 0x76c00a83ef047e 0x1d0443280051006 0x1d2c32f8743109a 0x3440780450bda)) (q (w 0x1eac00380090f26 0x1e40c84af0002 0x1492004c8e30cd5 0x43d58827118e) (w 0x14282400d8bb6 0x206400387e5002b 0x142fb8802800f 0x1e40c8007105a)))) (q (q (q (w 0x1ec0e680bd0d3d 0x289200bc80302de 0x1c4007831704ae 0x173c28d854101b6) (w 0x5c14c859b05e6 0x187c1d483930c2a 0x1de42e789850bee 0x165c4104017800e)) (q (w 0x1da4007402d8bb2 0xbe1ad88ff08d2 0x2d407289bb1131 0xbe1cd802e806b) (w 0x17ac283802d0bd9 0x1eac55587e5105a 0x914401402d8002 0x24d43fa402d805a))) (q (q (w 0x184201cc2770712 0x213443a846d15fa 0x139c2ff80390d8a 0x20843c987f5089a) (w 0x9dc0d1839d0712 0x17b4032851b0ba6 0x176c2f4855d144e 0x199c40183bd0fca)) (q (w 0x20b400087ab005a 0x91c348837a805b 0xcc417480010f56 0x2194509880f0c6e) (w 0x174c01787c10d9a 0x43d5839d0f26 0xe243fa82e90bb6 0xef43f2877904ee))))) (q (q (q (q (w 0x17fc308858d0b2a 0x1f043c987f509ce 0x9dc017839d0712 0xbe3bc88750ba6) (w 0x134c1f380b91041 0x83c407853b0346 0x1f042ed800d118e 0xef413a83bf0fca)) (q (w 0x289c41381e106b6 0x20b401780010f56 0x1d0c18d87410e16 0x2492006c779005a) (w 0x1e4c53480e513d2 0xbe3e084e109ce 0xfb440784d30171 0x20842ec88e907ce))) (q (q (w 0xf1c017803500da 0x101443a884d0696 0xbe00087ab104e 0x139c3c981d50011) (w 0x13cc004403989c2 0x2fc068400983aa 0xc6c426804f004e 0x9c0048792804f)) (q (w 0x176c0c087f50072 0x10143e0802f0fca 0x43d58827144e 0x1f9405387f48013) (w 0x174c0728b4b0a86 0xd42a187f4804f 0x9c3c984e703e2 0x28ec3a18875109a)))) (q (q (q (w 0x3440186670012 0x1d0c432870b10a2 0x1eac01687410e9a 0x2641687790002) (w 0xd2c4bb83c70135 0x47450a400d85e6 0xf2c1ba83c8804f 0xb40c287f4805b)) (q (w 0x1284410800d004e 0x2424e84ab101e 0x1c3bc8819002e 0x1284407882104c6) (w 0x1c00b80090956 0x543bc40079032 0x20ac2e488190092 0x231c0b14009800e))) (q (q (w 0x2c2433d82c10f82 0x31c3c981db073a 0x209c1f6865b016a 0x11340848045022e) (w 0x15744108779101e 0x18a424e84d509a2 0x1eac483835d0be6 0x363f285c90002)) (q (w 0x200c00283630ef1 0x20ac40c8009001a 0x364168009800e 0x1f0200ac39b0f81) (w 0xe843e04027872a 0xbe16c87c0805b 0x1f0201ac2370f81 0xe3c3e04039845a)))))) (q (q (q (q (q (w 0x11e14e82988077 0x1f02026c3ad0f81 0xa74039404f852e 0x14e03587c080a3) (w 0x1f0202ac7270f81 0x1c8c3e040598c32 0x16e02d87c080bb 0x1f02030c1f50f81)) (q (w 0x1bd43e040658ed2 0x1ae12a87c080d3 0x233a036c2750f81 0x117c006407184ba) (w 0xd601a8b5080e7 0x206403ac4c70c65 0xc92035c06b00e6 0x120401ac061006a))) (q (q (w 0x32c4ce40618e1a 0x176c03b407387ea 0x1ee00087aa80ef 0xcca043c4071041) (w 0x20c32a4089821a 0xf3c11782490266 0x191435b88650dd6 0x221442186db0d7a)) (q (w 0x138c55c85388107 0x192a04ac58f07e6 0xb843f24097819a 0x42402288a88137) (w 0x38402e409d818a 0x1ea44b0409f85f2 0x83c2c883f8814f 0x2ae300872c8153)))) (q (q (q (w 0x10da036c1e100d9 0x2a243fa40ad8482 0x1c62ea8070815f 0x22d2059c1db0f25) (w 0x175402d837100ca 0x1962e9826080b7 0x2e627380d3061d 0x26d205dc5610605)) (q (w 0x2d943c940bd86a2 0x32e25c86ae817f 0x1e4a068c3ed01dd 0xb94442402d805a) (w 0x36e073879281b3 0xf4c4d081b503f1 0x1d0c428887505ae 0x92c28340dd8e9a))) (q (q (w 0xba42ed86230396 0x39e17b89dc81cb 0x1e4a074c4c7120d 0xac52540eb81e6) (w 0x1a401c827881df 0x1a62b0807a8073 0x3c628a858b0a69 0xcf457684a11355)) (q (w 0x3ce3e287df0fc2 0xcf407cc4ab0275 0x1f143ef87dd0f3a 0x50c083812a81f7) (w 0x3143e64103834e 0x13bc08840c7818e 0x436003801a820f 0x128c39c826514e5))))) (q (q (q (q (w 0xb840d080cd0212 0x22dc512800e821f 0x65c3c941119176 0x1154264811e8227) (w 0x46607685d5022f 0x175423e81750069 0x4761c88792806b 0x5ea013c0270f25)) (q (w 0x131c083411f800a 0x1440c882b0796 0x7243c940038006 0x48e0018778820f) (w 0x24c2244125952e 0x4ae258880e8253 0x1ae209cc06b1055 0x45a0413b8002))) (q (q (w 0x50e07a8336827b 0x151a0a3c4d3028d 0x2d6c03d41498bba 0x4de5578136829b) (w 0x222030c5d500c1 0x177408740898bba 0x276253809c821f 0xae203bc4a900ed)) (q (w 0x1ac02d41518c46 0x54e0b5879280b7 0x1e4a0acc16d0f25 0x35c3c940df81be) (w 0x56e1ce879281af 0x1e4a0b1c3a50f25 0x38c3c9416583a6 0x14e029879281c7)))) (q (q (q (w 0x1e4a026c04d0f25 0x64c3c941678322 0x5ae0c6879282d3 0x1420b6c17302e1) (w 0x111c050405182e6 0x21943858aa48143 0x2a627080a882df 0xe1a0b8c4a713c5)) (q (w 0x13e013804f02b2 0x24120acc0db0d91 0x84c232417389de 0x84c33f81d682eb) (w 0x5a6029816882ef 0x44a0bcc21913f5 0xacc01a40298052 0xc9201ac0eb14d2))) (q (q (w 0x2cba0bdc2f70442 0x131c0b9417d8baa 0xc3e941818b8e 0x186c012825c830b) (w 0x22d42dc8b290c2e 0xbe400780051032 0x2d8a012c18505ee 0x3c2df85b9098e)) (q (w 0xbdc002881905f2 0x1a044154187830a 0x4f40c5c7f50fca 0x2ca4179882d030e) (w 0xbdc17c800f116a 0x61417a80051032 0x802012c11f004a 0x4ac4c4833b016a))))))) (q (q (q (q (q (q (w 0x69411d840f01fa 0x374283411f8262 0xbe01788ec81bb 0x1314014418787ca) (w 0x3ac01a82b300c2 0x186269850c8053 0x2e005829b0071 0x143201cc0db0301)) (q (w 0x143206dc4c70566 0xda40c3418d8992 0x124a0b2c02d02ca 0x266459185b70aa6) (w 0x1d0c50f418f86d2 0xac0d5812b0d66 0x64e270850c8323 0x210c38187590c1e))) (q (q (w 0x203c4428b3507da 0x209c48a807b0276 0x35c0074195860a 0x13c0e1814f01c6) (w 0x13e26a8915078a 0x1fd42ff85851081 0x123c07e810b009e 0x22437480850816)) (q (w 0x2b944108011089a 0x21543ac8211012a 0x210c43286cd0e16 0x16e42db86b70d7a) (w 0x4ec29f88850b6a 0x209c0ca841300f6 0xb8426a802b060a 0x35406088948023)))) (q (q (q (w 0x21b430485ad08e6 0x203c59a83ed03ae 0x215404a86bf1102 0x1d64182813b0d7a) (w 0x209c03d88851086 0x1f4029816a810b 0xf1402782fb028a 0x20a013c915004e)) (q (w 0x91c14984cd0d46 0x24d44c580ab06f2 0x22401387f50bfe 0x16e40658821089a) (w 0x15bc29f88690b6a 0x1adc43286cd010a 0x209c008807b110a 0x463f282e10056))) (q (q (w 0xb1c366878706f1 0x286c35b85150a2e 0x1fd41718a890cea 0x3540ab80330786) (w 0x9bc07b8703016a 0x203c226849f07da 0x28c03d813b1042 0x17e42ae8305104e)) (q (w 0x16e42db856f06ae 0x441ab80490bf2 0x135448a80391032 0x2cd403d40119006) (w 0x9c0c98178804f 0x209c2c884d5122a 0x9ac12480128067 0x87c375401384e2))))) (q (q (q (q (w 0x208404480130073 0x16dc10882ad012a 0xf8c42a87590b6a 0x210c24188650c8a) (w 0x57c17086b70d7a 0x4e03d82190b22 0x1263f2835702fd 0xcc0df84d50026)) (q (w 0x4e41388030022 0x56428984270be1 0x4c40c82b30b8e 0x245426a80110066) (w 0xd8c41540119056 0x4600887d30027 0xce008845f0219 0xc4405d846b006d))) (q (q (w 0x22b418d88750612 0xac50e874d0e86 0x6a01bc5610c46 0xcc40c84c9006a) (w 0x1d7404840338022 0x83c1648acf0e56 0x188c019806900f6 0x4641380111006)) (q (w 0x20ac278804d1479 0x362019c011105a 0xfb430b87e50b0e 0x20ac40785c30996) (w 0x293201aca11105a 0x7c1b1882f09e2 0x2454286401f8fa6 0x7c01a84d31422)))) (q (q (q (w 0x6c44154035904e 0x13e59a804d905a 0x161c3fa82e302ed 0xf9c4168847017e) (w 0xd440c84c902b2 0x4400f8827009e 0x13c42e181e6803f 0xcc00f87af0f5a)) (q (w 0x9b44d5401f8022 0x15841f684ab0372 0x4441640338426 0x13c4527801a8023) (w 0x1f4a008c01f0022 0xd609c801f8246 0x293c0c240699006 0x1a203ec4f10ef2))) (q (q (w 0x84c01b40698022 0x29a40838028806f 0x200c32888190036 0x22034c01100d2) (w 0x1b6451a400988be 0x44c02f82ad0d56 0x209c2c882c9041e 0x1644164896e80bf)) (q (w 0x474083805e8107 0xacc41380830fea 0x6043c2405f81d6 0x2440c80eb00be) (w 0x200c09187d300d2 0x200c03e882d0022 0x1f8a004c07b0022 0x16ca008c089037a)))))) (q (q (q (q (q (w 0x2e202fc5270c0a 0xb84008805f0072 0x1adc43288ad0056 0x11cc1fa88430db6) (w 0x84c23886bf1102 0x12406984e7089a 0x1afc440894f101e 0x34c41084711056)) (q (w 0x206408687d30426 0x2044069837e8023 0x1f2a01cc7d31046 0xdc08a86230062) (w 0x127426a84d30072 0x4640c801109ce 0x2204069894f101d 0x13410984710d7e))) (q (q (w 0x243e988271042 0xde10984708063 0x24008810d0061 0x464018819104e) (w 0x203c1f689c50a6d 0x32a018c827166a 0xe6241856f0b6a 0xc401c8abd0fc9)) (q (w 0x1af4432888110aa 0xdc41586b70d7e 0x209c3e9821301a6 0x206408684e7097a) (w 0x11cc27086208063 0x12f41f685370b5a 0x84c35f888101a6 0x12601b86bd10aa)))) (q (q (q (w 0x12f402486411025 0xe43f240498fa6 0x219402485971056 0x1f4c01b804f0d6e) (w 0xc40868009104e 0x4640c80090022 0x1de4008810d0025 0x164018819000a)) (q (w 0x14040a48415091d 0x18ec228810b0e3e 0x4cc1358249007a 0x4638582130056) (w 0x190c20f84870835 0x33c01081d7087e 0x1bb43f1825f07e2 0x10c00882c70dd6))) (q (q (w 0x215432286bf0cbe 0x219417080890d7a 0x4610989b90d6e 0x20ac008869b101d) (w 0x69407e86ec8023 0x1adc43280111042 0x17c43f2855d1372 0x84c41585c710e6)) (q (w 0x209c00984c90fa6 0x6c00288030012 0x16a008c0050232 0xd2009c2f50076) (w 0x1a72010c8030022 0x6ec241880f008a 0x1754010882b0592 0x209c0028779003e))))) (q (q (q (q (w 0x8600488030022 0xc62b085e10315 0x100c0a881bb0ed5 0xc4009820f0b22) (w 0x2082018c561003e 0x17fc34285d9023e 0x15842ea83c30fea 0x1de40dd8623104e)) (q (w 0x44010801f0062 0x209c0048803000a 0x4e009818a8013 0x1400f80711059) (w 0x4600880091006 0x2400881831059 0x16000807b000a 0x143a004c58914f5))) (q (q (w 0x59441540118252 0x221200fc779000a 0x298c36287a50d66 0x25c0434021966e) (w 0x1fd4415814d1032 0x7c3e980050772 0x2cf43ce401f8272 0x1400f80628063)) (q (w 0xd605980da803f 0x2cc0c64037800a 0x61a01cc2b3000a 0xa401b803906de) (w 0xa600280b3005a 0x7e002801f077a 0x1dc401bc3ed02ed 0xe617087650ee6)))) (q (q (q (w 0x1ec2c8819302e9 0x2cc013803909aa 0x209c2c887d3000a 0x1de40f68004804f) (w 0x9e00f882d004e 0x29c07881350115 0x2084087844d0946 0x1adc4328219080e)) (q (w 0x1af442a86bf1102 0xe606682e1111e 0xe4203875b0f4d 0xb8444786b710ca) (w 0x53440c8827003e 0xda00fc7d3004e 0x9e4138811166a 0x7e006801f1055))) (q (q (w 0x7c01bc0630009 0x7e4158005006a 0xf2c3bc82091031 0x208201ac7d3000a) (w 0x53440c840701fe 0x221435f8881006a 0x18c3d587d3104e 0x228c4124035800a)) (q (w 0x144138813031e 0x34c002877d03da 0x1fac4124039803e 0xee440987f5080e) (w 0x209c419803900ce 0x7c06987af000a 0x1401a881d0c7e 0x20ac00687d3003e))))))))) (q (q (q (q (q (q (q (w 0x144d68778801b 0x20842a98130806b 0x1f4c01a880f013a 0x209c002810101d2) (w 0x1405e87e50d36 0x694081850c806b 0x7c01a807a8073 0xe2006c82b001a)) (q (w 0x13bc01c401f8966 0x69441140358966 0x1e8a01cc0fd0212 0x284402981130296) (w 0x23b402a83e506de 0xca42f0803b877e 0x14006802d0166 0xca40068029000e))) (q (q (w 0xf622385a08053 0x4cc14980190011 0x1e454982670d4e 0x262c0ae819f03d6) (w 0xdec1bc86eb0dda 0x2194366864510aa 0x1fd435b86bd0bfe 0x1fc3e982e1015e)) (q (w 0x176c1e583b911da 0xa4002800d0ac2 0x1de2004c07b104e 0x20b4002800900da) (w 0x8340cf88d48013 0xdec21c898b0dda 0x5dc43286cd10aa 0x1adc35e86070fea)))) (q (q (q (w 0xb844dc847b0282 0x206200cc20f0b22 0x11ec506817708ce 0x1f4c2b0859105c2) (w 0x1c82014c007104e 0xa4264800503c2 0x1ec0048779001a 0x4aa004c037105a)) (q (w 0x1f4a014c49d0c9a 0x296c52e4037800e 0xba4082898b04ce 0x1d34432868b0fea) (w 0x176c01485e90e82 0x1fc1dc85610796 0x209c00287e511da 0x240068005077a))) (q (q (w 0x2a4037404380f6 0x20843a180070966 0x6403b85e90fa6 0x2b7c03f87e50bb6) (w 0xa410785610b22 0x209c1dc83bd11da 0x10c004800d000a 0x69440e401980f6)) (q (w 0xccc10a807301fa 0x2194426831b14ba 0x1dc3a08743104a 0x1fc01482e90bd2) (w 0x15841dc88ed0ff2 0xef43d787e90bb6 0x209c00680090032 0x5b426f4009800a))))) (q (q (q (q (w 0x13bc22a817315de 0x260008008801b 0x51c01384f10541 0x1f9c40d87d305d2) (w 0x23b40fb835b0f5a 0xee43fa83db111a 0xdba00cc0050012 0x642fb83db14ca)) (q (w 0x4f200cc0050012 0x23c3a040278bc2 0x261c2f4404385d2 0x104407788190086) (w 0x1f1401987dc8087 0x10a024c6770fbe 0x177c446894d0b6a 0x1fd40a3857d0092))) (q (q (w 0x223447683b9104e 0x6401385e107b6 0x10e002835b0012 0x178402185f706dd) (w 0xef400480050032 0x6642874019800a 0x23b41f084f100de 0x764446836506ce)) (q (w 0x5a42ba81128087 0x204406888008093 0x1363e987e71036 0x1d344568a370fa5) (w 0x134077804f8bd2 0x2c02487f5018e 0x127425c8093027a 0x1874037850f0b0e)))) (q (q (q (w 0xefc47683e109e2 0x76444680430772 0xd3c1b38359104e 0x1400c83650ef2) (w 0xf6c00480a50012 0x2341f2400b800a 0x2447681e30016 0xc43ef4019800a)) (q (w 0x1de42688a850042 0x26d40e881f716c2 0xef40058009104e 0xe7c3e9882b000a) (w 0x8600280090032 0x1f4c4d58033113d 0x83c278803d1032 0x76407982e90ef2))) (q (q (w 0x1ec1c6839f0fea 0x4b404c81548063 0x132427c81a90a26 0x1de42ef87790062) (w 0xc4014804e8063 0xf7c010802701de 0x2c1de83bf11da 0xe341cf81630fea)) (q (w 0x209c00480050032 0x299c19240058002 0x4740be400982f6 0x6634386548017) (w 0xb401780b307c9 0x9e1c684948043 0x2b2011c0230009 0x142e8856d0466)))))) (q (q (q (q (q (w 0x30c0d980188053 0x4240b8803f027e 0x1d34324874110ca 0x2040084019808a) (w 0x3ac0ad80b30226 0x2da008c0050566 0x69420480fd0082 0x262c00c88210262)) (q (w 0x287c022874110ca 0x17b440787f50bb6 0x4ac1e583b90fca 0x2ca200cc0050102) (w 0x64008402f89de 0x3a008c07b0fa6 0x19404f805d005e 0x11540734019800a))) (q (q (w 0x142e88019116a 0x1004120871c8033 0x146c2e883251176 0x22f2017c0050032) (w 0xbc018c8b7044e 0xbe002851b0ba2 0xbdc121804703f5 0x2d445a8a730452)) (q (w 0x129c2ee8019005e 0x1fd4022882305d2 0x2041dc8811006a 0x4bc28d85d10072) (w 0xc8a00cc0050fce 0xbe00285d107b6 0x22ec18982410285 0xc400a802f000a)))) (q (q (q (w 0xbe00285d10a36 0x29cc12180470221 0xbc05a80f501c2 0x11441184a70bba) (w 0xe40408811006a 0x541c487f505d2 0x443e987e70032 0x1409785d100f6)) (q (w 0x1f2401288b08023 0x56002851b0ba2 0x17440758a691485 0x2200cc005049e) (w 0x17442b689550466 0x29a400c80050a36 0x14ca004c0eb025e 0x1e843ce837101ca))) (q (q (w 0x117c040812b0052 0x260028009025e 0x2042f6818b1005 0x2412d83710016) (w 0x26002812f01d6 0x1ec2f680131005 0x4bc127895b003a 0x176c06e400b800a)) (q (w 0xa43d0879d0c46 0x4e00280810256 0x6ec38282df0fb9 0x4ac40186230592) (w 0x2400580130102 0x20ac0028011002a 0x142e888b08013 0x26004882c8017))))) (q (q (q (q (w 0x1de407685d1022d 0x2600287d30012 0x12008c5d10009 0x172c00240138b8a) (w 0x661118004802b 0x1200ec9550009 0x105c002402f913a 0xce02580048063)) (q (w 0x1201cc5690009 0x256c002403d8fde 0x1062b58004807f 0x12021c51b0009) (w 0x15b40024047867e 0x12e11a80048093 0x12026c11b0009 0x49c002404f826e))) (q (q (w 0x15602c800480a7 0x1202cc2050009 0x10c0b04005824a 0xf2004c0090fa6) (w 0x1fea01ec06b0482 0x1ac014803d0242 0xe433080390086 0x59a004c0090fa6)) (q (w 0xb415981530166 0x6443bc402981be 0xf603d87e5101e 0x11a02dc5ed0f55) (w 0x2012023c0110482 0x156a02ec77b0006 0x12400e80291262 0x8400f836f0822)))) (q (q (q (w 0xfc02180110566 0xa6058816c803b 0xfc182803d0039 0x7600483050036) (w 0x1cd4575820b00f5 0x16c00882b3003e 0x24023801f807a 0x1f94415801d007e)) (q (w 0x6c01e8020803b 0x229c0b8403d860a 0xd406281ab1046 0x1743d68021008a) (w 0x4401e877b1022 0x8c3f2830506de 0x8600e800900b2 0xacc05989f30a25))) (q (q (w 0xc7c5754023898a 0x314254810902de 0xac03d87791042 0x32c3fd84090046) (w 0x1adc43280430082 0x26e400086bf0ce6 0x6c000801f03fa 0x143e9401b860a)) (q (w 0x6c3f240059006 0x180c0048021003a 0x1f4a00dc82d1056 0x94005401d957e) (w 0x76021801d1006 0x2c43e4816d02c5 0x271c0128381035a 0xa200fc88d0016))))))) (q (q (q (q (w 0x58c00589c7035a 0x740018803004e 0x6c27c8779111a 0x200c1de800b8086) (w 0x263bc80090006 0x1de40218161003d 0x1412004c00b0012 0x2c3bc80090006)) (q (w 0xc4007400380ea 0x4422a87db16ce 0x1f944fb807a8013 0x73400689148017) (w 0x10c26487210012 0x434001c0030022 0x2cc016803a8013 0x460018036801b))) (q (q (w 0x26ac08780610ef1 0x219406588210942 0x26c3f2800b0d6e 0x20640c4807b0416) (w 0x2cc1e580030086 0x203a005c82d0082 0x1ec10587e5092e 0x3e200dc05b1032)) (q (w 0x2c00d401d85c2 0x440008003001a 0xc40c40018012 0x203c02080ca8013) (w 0x10c03d88210372 0x1adc35988650e86 0x2417088010a5e 0x4008882d0fca)))) (q (q (q (w 0x186a000c003000e 0x1e00a84f102c6 0xdc03d801d101d 0x3600c802e8017) (w 0x12c02880570141 0x11742f7804c8023 0x186c1ed8033001e 0x27d4008800d09e2)) (q (w 0x1240e783bf11da 0x15400a80030086 0x111c0644007800e 0x3600088ed03c6) (w 0x154001800b0011 0x1c00683b901f6 0x434000800300aa 0xc00080170006))) (q (q (w 0xc08683bd1056 0xdac02940019056 0x40098003000a 0xe0008003009e) (w 0xe400987b90009 0xc33080030002 0x10072 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h48 h56 h58 h63 h109 h120 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u109 (R u101 Z1891 101) 109)
  have u103 := (R u109 (R u101 Z1895 101) 109)
  have u97 := (R u109 (R u101 Z1898 101) 109)
  have u117 := (R u109 (R u101 Z1901 101) 109)
  have u45 := (R u109 Z2276 109)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u112 := (R (R (R Z4149 u48 48) u56 56) u120 120)
  have u127 := (R (R (R Z4164 u56 56) u63 63) u120 120)
  have u111 := (R u127 (R u112 (R u109 Z2411 109) 112) 127)
  have u119 := (R (R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3260 u111 111) u123 123) u125 125) 127) u128 128)
  have u87 := (R u119 (R u95 (R u71 Z1175 71) 95) 119)
  have u31 := (R u95 Z1553 95)
  have u55 := (R u119 Z2806 119)
  have u115 := (R (R u119 (R (R (R Z2855 u87 87) u103 103) u117 117) 119) u120 120)
  have u51 := (R u115 Z2594 115)
  have good : Claims4 f s2375162 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4073,(R u1 Z5 1),(R u1 Z5 1)⟩,Z866,Z1758,(R u57 Z3123 57)⟩,⟨(R u7 Z335 7),Z1020,Z2168,Z3455⟩,⟨Z496,(R u121 Z1279 121),(R (R (R (R Z2406 u39 39) u45 45) u48 48) u63 63),Z3708⟩,⟨(R Z678 u30 30),(R u95 Z1474 95),(R u37 Z2710 37),Z3961⟩⟩,⟨⟨⟨Z61,(R (R Z4143 u56 56) u120 120),Z61,Z61⟩,Z892,Z1845,(R Z3210 u128 128)⟩,⟨Z386,Z1079,Z2226,Z3515⟩,⟨Z531,Z1337,Z2541,Z3763⟩,⟨(R u7 Z720 7),Z1540,(R u57 Z2920 57),Z3984⟩⟩,⟨⟨Z159,Z915,Z2011,Z3333⟩,⟨Z450,Z1182,Z2258,Z3570⟩,⟨(R Z572 u28 28),(R u95 Z1379 95),Z2579,Z3858⟩,⟨(R Z780 u48 48),(R u95 Z1591 95),(R (R (R u121 Z2945 121) u123 123) u125 125),(R (R Z4013 u56 56) u120 120)⟩⟩,⟨⟨Z261,Z977,Z2122,Z3401⟩,⟨Z476,(R u57 Z1239 57),Z2329,Z3620⟩,⟨(R (R Z625 u5 5) u45 45),Z1435,Z2662,Z3890⟩,⟨(R u112 Z803 112),(R u95 Z1638 95),Z3052,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4105,(R u65 Z21 65),(R u65 Z21 65)⟩,Z873,Z1765,Z3172⟩,⟨(R u7 Z343 7),Z1025,Z2191,Z3477⟩,⟨Z503,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3715⟩,⟨Z697,Z1527,Z2758,Z3965⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4155,(R u65 Z68 65),(R u65 Z68 65)⟩,Z899,Z1858,Z3318⟩,⟨Z410,(R Z1098 u30 30),Z2233,Z3525⟩,⟨(R Z541 u67 67),Z1341,Z2548,Z3782⟩,⟨(R u95 (R u71 Z739 71) 95),Z1544,(R u57 Z2924 57),Z3993⟩⟩,⟨⟨Z178,Z922,(R (R (R Z2060 u102 102) u103 103) u120 120),Z3339⟩,⟨Z454,Z1193,(R u112 Z2262 112),Z3578⟩,⟨Z583,Z1422,Z2590,Z3862⟩,⟨(R u112 Z788 112),(R u95 (R Z1600 u87 87) 95),(R u121 Z2976 121),Z4019⟩⟩,⟨⟨(R Z269 u5 5),(R Z991 u28 28),Z2130,Z3427⟩,⟨Z480,(R u57 Z1248 57),Z2349,Z3644⟩,⟨Z631,Z1439,(R u115 Z2675 115),Z3942⟩,⟨(R u1 Z814 1),Z1723,(R (R Z3076 u28 28) u58 58),Z4048⟩⟩⟩,⟨⟨⟨⟨Z35,Z4111,Z35,Z35⟩,Z878,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R Z3183 u30 30) u58 58)⟩,⟨(R u71 Z363 71),Z1038,Z2205,Z3500⟩,⟨(R Z515 u3 3),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3742⟩,⟨Z701,Z1532,Z2771,Z3974⟩⟩,⟨⟨Z87,Z904,Z1868,Z3322⟩,⟨(R u65 Z430 65),Z1117,Z2243,Z3534⟩,⟨Z547,(R (R Z1363 u28 28) u31 31),Z2560,Z3816⟩,⟨Z758,Z1550,(R u57 Z2928 57),Z3999⟩⟩,⟨⟨Z183,Z945,(R u57 Z2080 57),Z3380⟩,⟨Z458,(R Z1205 u56 56),(R u112 Z2266 112),Z3593⟩,⟨Z595,Z1427,(R u119 (R u115 Z2621 115) 119),Z3868⟩,⟨Z795,(R (R (R Z1628 u28 28) u30 30) u31 31),(R u121 Z2980 121),Z4028⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R Z996 u28 28),(R Z2141 u58 58),Z3434⟩,⟨Z484,(R u57 Z1254 57),(R u112 (R u109 Z2358 109) 112),Z3663⟩,⟨(R Z646 u69 69),Z1445,(R u115 Z2682 115),Z3948⟩,⟨Z833,Z1728,(R (R Z3099 u123 123) u128 128),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4136 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,Z882,Z1839,(R (R Z3206 u125 125) u128 128)⟩,⟨(R u71 Z367 71),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R Z2221 u111 111) u123 123),Z3508⟩,⟨Z523,Z1333,(R u57 Z2506 57),Z3752⟩,⟨(R u7 Z707 7),Z1536,Z2797,Z3980⟩⟩,⟨⟨Z154,Z908,(R u37 Z1910 37),Z3327⟩,⟨Z443,Z1128,(R u112 Z2254 112),Z3564⟩,⟨Z559,(R u95 Z1368 95),(R Z2566 u58 58),Z3835⟩,⟨Z769,(R u127 (R u95 Z1583 95) 127),(R u121 Z2934 121),Z4005⟩⟩,⟨⟨Z187,(R (R Z964 u67 67) u87 87),(R u121 (R u109 Z2102 109) 121),Z3386⟩,⟨Z469,Z1222,Z2273,Z3615⟩,⟨Z599,Z1431,(R u115 Z2636 115),Z3876⟩,⟨(R u112 Z799 112),(R (R Z1632 u28 28) u30 30),(R u57 Z3002 57),Z4034⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1008,Z2164,Z3446⟩,⟨Z488,(R u121 Z1271 121),(R u112 Z2367 112),Z3670⟩,⟨Z661,(R (R Z1469 u30 30) u31 31),Z2689,(R (R Z3956 u56 56) u120 120)⟩,⟨(R u65 Z851 65),(R Z1735 u33 33),(R (R Z3103 u123 123) u128 128),Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4075 u56 56) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,Z868,(R (R Z1760 u97 97) u102 102),Z3158⟩,⟨(R u7 Z339 7),Z1021,Z2169,Z3469⟩,⟨Z497,(R u121 Z1280 121),(R (R (R Z2407 u39 39) u48 48) u63 63),Z3710⟩,⟨Z681,(R u95 Z1476 95),(R u37 Z2719 37),Z3962⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4144,(R u65 Z63 65),(R u65 Z63 65)⟩,Z894,Z1846,Z3277⟩,⟨Z387,Z1080,Z2227,Z3519⟩,⟨Z535,Z1338,Z2542,Z3776⟩,⟨(R u7 Z723 7),Z1541,(R u57 Z2921 57),Z3987⟩⟩,⟨⟨Z160,Z917,(R (R (R Z2032 u39 39) u48 48) u56 56),Z3334⟩,⟨Z451,Z1183,Z2259,Z3572⟩,⟨Z573,(R u95 Z1384 95),Z2583,Z3859⟩,⟨(R Z782 u48 48),(R u127 (R u95 Z1592 95) 127),(R u121 Z2973 121),Z4015⟩⟩,⟨⟨Z264,Z980,Z2124,Z3408⟩,⟨Z477,(R u57 Z1242 57),Z2346,Z3632⟩,⟨Z626,Z1436,Z2663,Z3939⟩,⟨(R u112 Z804 112),Z1646,(R Z3073 u58 58),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4106,(R u65 Z22 65),(R u65 Z22 65)⟩,Z875,(R (R (R (R Z1788 u3 3) u33 33) u39 39) u51 51),(R Z3179 u58 58)⟩,⟨Z360,Z1028,Z2193,Z3479⟩,⟨Z509,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u112 (R Z2483 u111 111) 112),Z3716⟩,⟨Z698,Z1529,Z2760,Z3968⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4162 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,Z901,Z1859,Z3319⟩,⟨(R u65 Z415 65),(R Z1101 u30 30),Z2237,Z3528⟩,⟨(R Z544 u67 67),Z1355,Z2553,Z3783⟩,⟨(R u71 Z742 71),Z1545,(R u57 Z2925 57),(R (R Z3995 u56 56) u120 120)⟩⟩,⟨⟨Z179,Z928,Z2064,Z3341⟩,⟨Z455,Z1194,Z2263,Z3579⟩,⟨Z588,Z1423,Z2591,Z3863⟩,⟨Z790,Z1606,(R u121 Z2977 121),Z4022⟩⟩,⟨⟨Z287,(R Z992 u28 28),Z2135,Z3430⟩,⟨Z481,(R u57 Z1250 57),(R (R Z2351 u45 45) u48 48),Z3645⟩,⟨(R u109 Z632 109),Z1440,(R u115 Z2676 115),Z3943⟩,⟨(R u1 Z823 1),Z1724,(R (R Z3078 u28 28) u58 58),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4112,(R u1 Z36 1),(R u1 Z36 1)⟩,Z879,Z1818,(R (R Z3184 u30 30) u58 58)⟩,⟨(R u71 Z364 71),(R Z1046 u5 5),(R (R Z2217 u111 111) u123 123),Z3501⟩,⟨(R Z519 u3 3),Z1315,(R (R u112 Z2487 112) u128 128),Z3745⟩,⟨Z702,Z1533,Z2772,(R (R Z3976 u56 56) u120 120)⟩⟩,⟨⟨Z141,Z905,Z1869,Z3323⟩,⟨Z436,Z1120,(R u112 Z2250 112),Z3545⟩,⟨Z550,(R (R Z1364 u28 28) u31 31),(R Z2562 u58 58),Z3823⟩,⟨Z759,Z1551,(R (R u57 Z2929 57) u58 58),Z4000⟩⟩,⟨⟨Z184,(R u115 Z947 115),(R u121 Z2093 121),Z3382⟩,⟨Z459,(R Z1206 u56 56),(R u112 Z2267 112),Z3596⟩,⟨Z596,Z1428,(R u119 (R u115 Z2626 115) 119),Z3873⟩,⟨Z796,(R (R (R Z1629 u28 28) u30 30) u31 31),(R u121 Z2981 121),(R (R Z4030 u56 56) u120 120)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z998,(R Z2142 u58 58),Z3437⟩,⟨Z485,(R u121 Z1265 121),(R u112 (R u109 Z2359 109) 112),Z3665⟩,⟨Z652,Z1446,(R u115 Z2683 115),Z3951⟩,⟨(R u65 Z840 65),Z1729,(R (R Z3100 u123 123) u128 128),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4137,(R u1 Z42 1),(R u1 Z42 1)⟩,Z884,Z1841,(R (R Z3207 u125 125) u128 128)⟩,⟨(R u71 Z368 71),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R Z2222 u111 111) u123 123),Z3509⟩,⟨Z525,Z1334,(R u121 (R u115 Z2516 115) 121),Z3754⟩,⟨(R u7 Z710 7),Z1537,(R (R (R Z2802 u102 102) u117 117) u120 120),Z3981⟩⟩,⟨⟨Z155,Z909,(R u37 Z1911 37),Z3328⟩,⟨Z444,(R u7 Z1132 7),(R u112 Z2255 112),Z3566⟩,⟨(R Z569 u28 28),Z1369,(R Z2567 u58 58),Z3841⟩,⟨Z770,(R u95 Z1585 95),(R u121 Z2942 121),Z4008⟩⟩,⟨⟨(R Z188 u67 67),Z970,(R u121 Z2106 121),Z3388⟩,⟨Z470,Z1225,(R u109 (R u101 Z2307 101) 109),Z3616⟩,⟨Z602,Z1432,(R (R u115 Z2644 115) u123 123),Z3877⟩,⟨(R u112 Z800 112),(R u95 Z1633 95),(R u57 Z3003 57),Z4035⟩⟩,⟨⟨(R u71 Z320 71),Z1017,Z2165,Z3449⟩,⟨Z490,(R u121 Z1274 121),(R u112 Z2368 112),Z3689⟩,⟨Z663,(R (R Z1470 u30 30) u31 31),Z2693,Z3957⟩,⟨Z859,Z1752,(R Z3104 u128 128),Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4076,(R u1 Z15 1),(R u1 Z15 1)⟩,Z869,(R (R Z1761 u97 97) u102 102),Z3160⟩,⟨(R u7 Z340 7),Z1022,Z2170,Z3470⟩,⟨Z499,Z1288,(R u112 Z2472 112),Z3712⟩,⟨Z684,(R u95 Z1487 95),(R Z2722 u55 55),Z3963⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4145,(R u65 Z64 65),(R u65 Z64 65)⟩,Z895,Z1853,(R (R (R Z3288 u48 48) u56 56) u63 63)⟩,⟨(R u1 Z389 1),Z1083,Z2231,Z3522⟩,⟨Z538,Z1339,Z2544,Z3778⟩,⟨(R u71 Z733 71),Z1542,(R u57 Z2922 57),Z3990⟩⟩,⟨⟨Z161,Z918,(R (R (R Z2035 u39 39) u48 48) u56 56),Z3335⟩,⟨Z452,Z1184,(R u112 Z2260 112),Z3574⟩,⟨Z575,(R Z1391 u123 123),Z2588,Z3860⟩,⟨Z785,(R u127 (R u95 Z1595 95) 127),(R u121 Z2974 121),Z4017⟩⟩,⟨⟨Z266,Z986,Z2126,Z3424⟩,⟨Z478,(R u57 Z1244 57),Z2347,Z3635⟩,⟨Z628,Z1437,Z2667,Z3940⟩,⟨Z805,(R Z1658 u128 128),(R (R Z3074 u28 28) u58 58),(R (R Z4046 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4108,(R u65 Z31 65),(R u65 Z31 65)⟩,Z876,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u51 51),(R (R Z3180 u30 30) u58 58)⟩,⟨(R u71 Z361 71),Z1032,Z2194,Z3488⟩,⟨Z512,(R (R Z1312 u28 28) u58 58),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3722⟩,⟨Z699,Z1530,Z2762,Z3971⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4163 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,Z902,Z1865,Z3320⟩,⟨(R u65 Z418 65),(R Z1102 u30 30),Z2238,Z3530⟩,⟨(R Z545 u67 67),Z1361,Z2554,Z3795⟩,⟨(R u95 (R u71 Z745 71) 95),Z1546,(R u57 Z2926 57),Z3996⟩⟩,⟨⟨Z181,(R Z938 u3 3),(R u57 Z2067 57),Z3359⟩,⟨Z456,Z1196,Z2264,Z3589⟩,⟨Z593,Z1424,Z2592,Z3864⟩,⟨(R u112 Z791 112),Z1626,(R u121 Z2978 121),Z4025⟩⟩,⟨⟨Z290,(R Z994 u28 28),(R Z2138 u58 58),Z3432⟩,⟨Z482,(R u57 Z1251 57),(R (R Z2353 u45 45) u48 48),Z3658⟩,⟨(R u109 Z635 109),Z1441,(R u115 Z2677 115),Z3944⟩,⟨(R u1 Z828 1),Z1726,Z3094,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4132,(R u1 Z37 1),(R u1 Z37 1)⟩,Z880,Z1827,Z3204⟩,⟨(R u71 Z365 71),(R Z1049 u5 5),(R (R Z2219 u111 111) u123 123),Z3503⟩,⟨Z520,Z1320,(R u57 Z2493 57),Z3746⟩,⟨Z703,Z1534,Z2773,Z3977⟩⟩,⟨⟨Z152,Z906,Z1870,Z3324⟩,⟨Z440,Z1123,Z2251,Z3550⟩,⟨Z553,(R Z1365 u28 28),(R Z2563 u58 58),Z3830⟩,⟨Z761,(R u95 Z1580 95),(R u121 Z2932 121),Z4001⟩⟩,⟨⟨Z185,(R u115 Z952 115),(R u121 (R u109 Z2096 109) 121),Z3384⟩,⟨Z460,Z1219,(R u112 Z2268 112),Z3613⟩,⟨Z597,Z1429,(R u115 Z2630 115),Z3874⟩,⟨(R u112 Z797 112),(R (R Z1630 u30 30) u31 31),(R u121 Z2982 121),Z4031⟩⟩,⟨⟨(R u7 Z304 7),Z999,(R Z2143 u58 58),Z3439⟩,⟨Z486,(R u121 Z1268 121),(R u109 Z2361 109),Z3666⟩,⟨Z654,Z1447,Z2687,Z3952⟩,⟨(R u65 Z847 65),Z1732,(R (R Z3101 u123 123) u128 128),(R (R Z4061 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4138,(R u1 Z43 1),(R u1 Z43 1)⟩,Z887,Z1843,(R (R Z3208 u125 125) u128 128)⟩,⟨(R u71 Z369 71),Z1076,Z2223,Z3510⟩,⟨Z526,Z1335,(R u121 Z2523 121),Z3756⟩,⟨(R u7 Z714 7),Z1538,(R (R (R Z2803 u102 102) u117 117) u120 120),Z3982⟩⟩,⟨⟨Z157,Z910,(R u37 Z1913 37),Z3330⟩,⟨Z446,(R u7 Z1135 7),(R u112 Z2256 112),Z3568⟩,⟨(R Z570 u28 28),(R u95 Z1372 95),Z2573,Z3853⟩,⟨Z772,(R u127 (R u95 Z1586 95) 127),(R u121 Z2943 121),Z4009⟩⟩,⟨⟨(R Z189 u67 67),Z974,(R u121 (R u109 Z2109 109) 121),Z3390⟩,⟨Z472,(R (R Z1232 u87 87) u120 120),(R u109 (R u101 Z2320 101) 109),Z3618⟩,⟨Z605,Z1433,Z2647,Z3879⟩,⟨Z801,(R u95 Z1634 95),(R u57 Z3015 57),Z4038⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87) u103 103),Z1018,Z2166,Z3452⟩,⟨Z493,(R u121 Z1276 121),(R u112 Z2371 112),Z3690⟩,⟨Z667,(R (R Z1471 u30 30) u31 31),(R Z2699 u120 120),Z3958⟩,⟨Z864,Z1753,(R u57 Z3110 57),Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4077,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z871,(R (R Z1763 u97 97) u102 102),Z3161⟩,⟨(R u7 Z342 7),Z1023,Z2179,Z3475⟩,⟨Z500,(R (R Z1309 u28 28) u30 30),(R u112 Z2476 112),Z3713⟩,⟨Z690,(R Z1498 u125 125),Z2753,Z3964⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4154 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,Z897,Z1856,Z3317⟩,⟨(R u1 Z398 1),(R Z1097 u30 30),Z2232,Z3524⟩,⟨(R Z540 u67 67),Z1340,Z2547,Z3780⟩,⟨(R u71 Z736 71),Z1543,(R u57 Z2923 57),Z3991⟩⟩,⟨⟨(R Z164 u3 3),Z919,(R u112 Z2055 112),Z3337⟩,⟨Z453,Z1187,(R u112 Z2261 112),Z3575⟩,⟨Z580,Z1421,Z2589,Z3861⟩,⟨Z787,(R u127 (R u95 Z1598 95) 127),(R u121 Z2975 121),Z4018⟩⟩,⟨⟨Z267,Z989,Z2128,Z3425⟩,⟨Z479,(R u57 Z1245 57),Z2348,Z3641⟩,⟨(R u109 Z629 109),Z1438,(R (R Z2670 u51 51) u56 56),Z3941⟩,⟨Z811,Z1712,(R (R Z3075 u28 28) u58 58),Z4047⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z4110 u56 56) u120 120),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z877,(R u115 Z1799 115),(R (R Z3181 u30 30) u58 58)⟩,⟨(R u71 Z362 71),Z1034,Z2196,Z3495⟩,⟨(R Z514 u3 3),(R (R Z1313 u30 30) u58 58),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3724⟩,⟨Z700,Z1531,Z2770,Z3972⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4165,(R u65 Z71 65),(R u65 Z71 65)⟩,Z903,Z1866,Z3321⟩,⟨(R u65 Z424 65),Z1104,Z2239,Z3531⟩,⟨Z546,(R (R Z1362 u28 28) u31 31),Z2557,Z3801⟩,⟨(R u95 (R u71 Z748 71) 95),Z1547,(R u57 Z2927 57),Z3997⟩⟩,⟨⟨Z182,(R (R Z940 u3 3) u51 51),(R u57 Z2074 57),Z3372⟩,⟨Z457,Z1199,Z2265,Z3591⟩,⟨Z594,Z1425,Z2593,Z3866⟩,⟨(R u112 Z794 112),(R (R (R Z1627 u28 28) u30 30) u31 31),(R u121 Z2979 121),Z4026⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),(R Z995 u28 28),(R Z2140 u58 58),Z3433⟩,⟨Z483,(R u57 Z1253 57),(R u112 (R u109 Z2356 109) 112),Z3661⟩,⟨Z637,Z1444,(R u115 Z2681 115),Z3945⟩,⟨(R u1 Z830 1),Z1727,Z3098,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4134,(R u1 Z38 1),(R u1 Z38 1)⟩,Z881,Z1834,(R (R Z3205 u125 125) u128 128)⟩,⟨(R u71 Z366 71),Z1054,(R Z2220 u123 123),Z3505⟩,⟨Z522,Z1331,(R u57 Z2497 57),Z3750⟩,⟨Z704,Z1535,(R Z2776 u56 56),Z3978⟩⟩,⟨⟨Z153,Z907,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39) u45 45),Z3325⟩,⟨Z441,Z1126,Z2252,Z3563⟩,⟨Z557,(R (R Z1366 u28 28) u31 31),(R Z2565 u58 58),Z3833⟩,⟨Z764,(R u95 Z1582 95),(R u121 Z2933 121),Z4002⟩⟩,⟨⟨Z186,(R u115 Z958 115),(R u121 Z2100 121),Z3385⟩,⟨Z467,Z1220,Z2269,Z3614⟩,⟨Z598,Z1430,(R u119 (R u115 Z2632 115) 119),Z3875⟩,⟨Z798,(R (R Z1631 u28 28) u31 31),Z2998,Z4032⟩⟩,⟨⟨(R u7 Z305 7),Z1004,Z2145,Z3443⟩,⟨Z487,(R u121 Z1270 121),(R u109 Z2362 109),Z3668⟩,⟨Z656,(R (R Z1468 u30 30) u31 31),Z2688,Z3954⟩,⟨(R u65 Z849 65),(R Z1734 u33 33),(R Z3102 u123 123),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4141,(R u1 Z45 1),(R u1 Z45 1)⟩,Z891,Z1844,(R Z3209 u125 125)⟩,⟨(R u71 Z370 71),Z1077,Z2225,Z3512⟩,⟨Z529,Z1336,(R u121 (R u115 Z2529 115) 121),Z3757⟩,⟨(R u7 Z716 7),Z1539,(R u57 Z2919 57),Z3983⟩⟩,⟨⟨Z158,Z913,(R u37 Z1915 37),Z3331⟩,⟨Z447,(R u7 Z1141 7),Z2257,Z3569⟩,⟨(R Z571 u28 28),(R u95 Z1373 95),Z2577,Z3854⟩,⟨Z775,(R u127 (R u95 Z1589 95) 127),(R u121 Z2944 121),Z4011⟩⟩,⟨⟨Z247,Z976,Z2117,Z3397⟩,⟨Z473,Z1235,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3619⟩,⟨(R (R Z621 u5 5) u45 45),Z1434,Z2661,Z3881⟩,⟨(R u112 Z802 112),(R u95 Z1635 95),(R (R Z3024 u51 51) u63 63),Z4041⟩⟩,⟨⟨Z334,Z1019,Z2167,Z3454⟩,⟨Z494,(R u121 Z1277 121),Z2374,Z3707⟩,⟨(R Z673 u30 30),(R Z1472 u30 30),(R u37 Z2706 37),Z3960⟩,⟨Z865,Z1754,(R u57 Z3112 57),Z4071⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
