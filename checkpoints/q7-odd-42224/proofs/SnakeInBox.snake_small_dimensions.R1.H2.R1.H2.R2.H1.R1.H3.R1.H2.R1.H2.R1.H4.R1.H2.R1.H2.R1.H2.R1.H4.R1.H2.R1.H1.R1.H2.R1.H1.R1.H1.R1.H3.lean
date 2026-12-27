import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2313460 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140204578693311) (lf 155653) (lf 155653)) (node (lf 123705863938193) (lf 14228185172) (lf 123705863938193) (lf 123705863938193)) (lf 96718788228421268288176160) (lf 140202833862875)) (node (node (lf 385055) (lf 3244301) (lf 385055) (lf 385055)) (node (lf 130303739125901) (lf 13893009460) (lf 130303739125901) (lf 130303739125901)) (lf 1679555) (lf 16040911047)) (node (node (lf 6641530511650192507012) (lf 3391803) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015642841239) (lf 14228774996) (lf 105015642841239) (lf 105015642841239)) (lf 8043744303020015894674) (lf 9298240007367613317292)) (node (node (lf 103914654638235) (lf 3408225) (lf 103914654638235) (lf 103914654638235)) (lf 139100906021045) (lf 9150593986187843141784) (lf 8523800663))) (node (node (node (lf 4630585349) (lf 1729453183866994784) (lf 4630585349) (lf 4630585349)) (node (lf 15235113123) (lf 10201096216) (lf 15235113123) (lf 15235113123)) (lf 55530505183301) (lf 106389051217826615441096736)) (node (node (lf 5436219409) (lf 3408153) (lf 5436219409) (lf 5436219409)) (node (lf 7449600047) (lf 117659958689846) (lf 7449600047) (lf 7449600047)) (lf 14027432133) (lf 1974473)) (node (node (lf 118209782145171) (lf 3178821) (lf 118209782145171) (lf 118209782145171)) (node (lf 1531963) (lf 139652204838996) (lf 1531963) (lf 1531963)) (lf 9003002018649834406084) (lf 8855513644349823500462)) (node (node (lf 8117414157133615890572) (lf 3506535) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9298010295745849426076) (lf 53332555817045) (lf 8523849851))) (node (node (node (lf 1630343) (lf 141304224555201) (lf 1630343) (lf 1630343)) (node (lf 32438747504683) (lf 117658213859356) (lf 32438747504683) (lf 32438747504683)) (lf 8412634141899923931268) (lf 9445746396616225063072)) (node (node (lf 10403111059) (lf 3178785) (lf 10403111059) (lf 10403111059)) (node (lf 3959840787) (lf 13893107776) (lf 3959840787) (lf 3959840787)) (lf 1958095) (lf 15772442795)) (node (node (lf 14563877013) (lf 3440973) (lf 14563877013) (lf 14563877013)) (node (lf 9224227824150620029098) (lf 138553766936676) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 9076798002144061472918) (lf 811091)) (node (node (lf 10671579287) (lf 3252619) (lf 10671579287) (lf 10671579287)) (lf 69823216672815) (lf 123709890978005) (lf 16846250171))) (node (node (node (lf 95117487743109) (lf 3326211) (lf 95117487743109) (lf 95117487743109)) (node (lf 1417261) (lf 13892943916) (lf 1417261) (lf 1417261)) (lf 12101424440460528091144) (lf 59930162520101)) (node (node (lf 46732801187861) (lf 3244337) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387137825643986964) (lf 15436636262) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 132506252353681) (lf 139104127639725)) (node (node (lf 120409073901723) (lf 3359063) (lf 120409073901723) (lf 120409073901723)) (lf 35738221977645) (lf 136903762043093) (lf 1859795)) (node (node (lf 53330676293661) (lf 3539327) (lf 53330676293661) (lf 53330676293661)) (lf 140200551866543) (lf 9298167940976811344076) (lf 9445872513900345000124)))) (node (node (node (node (lf 1335429) (lf 140203773386943) (lf 1335429) (lf 1335429)) (node (lf 123708011454609) (lf 15033491552) (lf 123708011454609) (lf 123708011454609)) (lf 12953575585) (lf 140202833862815)) (node (node (lf 1302673) (lf 3260687) (lf 1302673) (lf 1302673)) (node (lf 1062952877763674252) (lf 125356405981236) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1925315) (lf 16712081639)) (node (node (lf 30238247673875) (lf 3326269) (lf 30238247673875) (lf 30238247673875)) (node (lf 1581239) (lf 15302516836) (lf 1581239) (lf 1581239)) (lf 51132995625029) (lf 69826438291503)) (node (node (lf 103914386186381) (lf 3514795) (lf 103914386186381) (lf 103914386186381)) (lf 106115557138589) (lf 6241869907) (lf 7986667575))) (node (node (node (lf 4630683653) (lf 141304359002305) (lf 4630683653) (lf 4630683653)) (node (lf 55528894275619) (lf 16644243480) (lf 55528894275619) (lf 55528894275619)) (lf 55531042086981) (lf 106390194929469984315408416)) (node (node (lf 14027071633) (lf 3522841) (lf 14027071633) (lf 14027071633)) (node (lf 35737416622125) (lf 16107618358) (lf 35737416622125) (lf 35737416622125)) (lf 15906480325) (lf 7315742819)) (node (node (lf 7896026205551489900678) (lf 3342663) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 94905178124558541550665754) (lf 16107880534) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 9003002017000365523092) (lf 132507192107217)) (node (node (lf 6375612447) (lf 3539307) (lf 6375612447) (lf 6375612447)) (lf 35738356244511) (lf 68725718605853) (lf 8523833451))) (node (node (node (lf 9739988966106397196292) (lf 141303419248833) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10994736874783114616866) (lf 16107405340) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127008023060679) (lf 6778806307)) (node (node (lf 29138736029715) (lf 3178789) (lf 29138736029715) (lf 29138736029715)) (node (lf 12148170899) (lf 139650862661696) (lf 12148170899) (lf 12148170899)) (lf 53331750363153) (lf 59930565189677)) (node (node (lf 32437673631771) (lf 3211601) (lf 32437673631771) (lf 32437673631771)) (node (lf 9224227823600260169882) (lf 2031856) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 48934106603593) (lf 2023669)) (node (node (lf 14966579351) (lf 3375485) (lf 14966579351) (lf 14966579351)) (lf 106115691405495) (lf 121510733455517) (lf 70926889607261))) (node (node (node (lf 112711552868493) (lf 3457285) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926403964965) (lf 125355869110316) (lf 59926403964965) (lf 59926403964965)) (lf 119311039013063) (lf 1603336999258325028)) (node (node (lf 86321931657363) (lf 3391797) (lf 86321931657363) (lf 86321931657363)) (node (lf 1098981675319574676) (lf 2031811) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 5839167571) (lf 139104396091597)) (node (node (lf 981886983952621714) (lf 3490135) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723839311917) (lf 123709622509721) (lf 16980582645)) (node (node (lf 53330676293649) (lf 10470088732) (lf 53330676293649) (lf 53330676293649)) (lf 7084410014100092207262) (lf 53332690034775) (lf 2089087)))) (node (node (node (node (lf 1335443) (lf 9445881521099197104318) (lf 1335443) (lf 1335443)) (node (lf 8265006124671490523280) (lf 1966087) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 680003) (lf 8265145767599913156766)) (node (node (lf 1187857) (lf 3358995) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 139650057355316) (lf 3288719403) (lf 3288719403)) (lf 5436448837) (lf 1892553)) (node (node (lf 47832447000599) (lf 3350935) (lf 47832447000599) (lf 47832447000599)) (node (lf 1581237) (lf 2031823) (lf 1581237) (lf 1581237)) (lf 12544200349672429731908) (lf 132507192090855)) (node (node (lf 121508719763613) (lf 3424613) (lf 121508719763613) (lf 121508719763613)) (lf 139101174472861) (lf 104576584825608357357961242) (lf 17114783975))) (node (node (node (lf 13221601413) (lf 141304358904033) (lf 13221601413) (lf 13221601413)) (node (lf 55528894275589) (lf 102265050841116) (lf 55528894275589) (lf 55528894275589)) (lf 117111747322053) (lf 123709890961617)) (node (node (lf 1812111379) (lf 3326235) (lf 1812111379) (lf 1812111379)) (node (lf 3691421747) (lf 105565599039546) (lf 3691421747) (lf 3691421747)) (lf 8707854109071898083468) (lf 7181459499)) (node (node (lf 13745439023113) (lf 3457353) (lf 13745439023113) (lf 13745439023113)) (node (lf 105016045559979) (lf 125359358771296) (lf 105016045559979) (lf 105016045559979)) (lf 103367511432038939215151174) (lf 1153054011731837136)) (node (node (lf 4228112407) (lf 3309935) (lf 4228112407) (lf 4228112407)) (lf 69823350956087) (lf 68725987057741) (lf 8255135803))) (node (node (node (lf 24740957921293) (lf 3162371) (lf 24740957921293) (lf 24740957921293)) (node (lf 102815948431523) (lf 98967589650476) (lf 102815948431523) (lf 102815948431523)) (lf 1646665) (lf 15772459235)) (node (node (lf 15944596496389) (lf 3326247) (lf 15944596496389) (lf 15944596496389)) (node (lf 12550824099) (lf 14227767363) (lf 12550824099) (lf 12550824099)) (lf 123709085556937) (lf 59930162339885)) (node (node (lf 10404369013426501148690) (lf 3277139) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 35738222026781) (lf 17047683198) (lf 35738222026781) (lf 35738222026781)) (lf 48934106505241) (lf 2007219)) (node (node (lf 35736342749213) (lf 3473789) (lf 35736342749213) (lf 35736342749213)) (lf 106115691372719) (lf 123709890928797) (lf 14020102025499227422780))) (node (node (node (lf 112711552966797) (lf 3547567) (lf 112711552966797) (lf 112711552966797)) (node (lf 33538393350157) (lf 138550008840236) (lf 33538393350157) (lf 33538393350157)) (lf 14564335817) (lf 1099008066820260036)) (node (node (lf 117110136283283) (lf 3522869) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307581975) (lf 13422420040) (lf 34638307581975) (lf 34638307581975)) (lf 5839151123) (lf 139104127590573)) (node (node (lf 51129505521685) (lf 3195229) (lf 51129505521685) (lf 51129505521685)) (lf 68723570810909) (lf 123709622493337) (lf 16980549861)) (node (node (lf 106113677910173) (lf 12214255623) (lf 106113677910173) (lf 106113677910173)) (lf 35738356260913) (lf 69825498701855) (lf 115457138711704186634747966)))) (node (node (node (node (lf 1089541) (lf 70927023841377) (lf 1089541) (lf 1089541)) (node (lf 2886000675) (lf 16912539772) (lf 2886000675) (lf 2886000675)) (lf 1728707) (lf 53332690051105)) (node (node (lf 3288473609) (lf 3227927) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 13087719478) (lf 3154468903) (lf 3154468903)) (lf 5167947789) (lf 2040037)) (node (node (lf 84023517546408279781031942) (lf 3473729) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1581209) (lf 117661971955796) (lf 1581209) (lf 1581209)) (lf 12544200349672429617172) (lf 140203907735727)) (node (node (lf 8117288054694580748428) (lf 3359079) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139100905906333) (lf 14832853147) (lf 16577781943))) (node (node (node (lf 188423) (lf 141304224751841) (lf 188423) (lf 188423)) (node (lf 56628540203047) (lf 109961632350236) (lf 56628540203047) (lf 56628540203047)) (lf 117111747289221) (lf 8302034753247350751392)) (node (node (lf 5570256915) (lf 3490077) (lf 5570256915) (lf 5570256915)) (node (lf 3959873587) (lf 16644522042) (lf 3959873587) (lf 3959873587)) (lf 909391) (lf 16846266603)) (node (node (lf 10330573015638421454868) (lf 3244363) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 105015911276699) (lf 138553498501216) (lf 105015911276699) (lf 105015911276699)) (lf 9076798002144061571270) (lf 974899)) (node (node (lf 10805829787) (lf 3391859) (lf 10805829787) (lf 10805829787)) (lf 34638576148511) (lf 68725718556701) (lf 16980598971))) (node (node (node (lf 42334217805837) (lf 3252619) (lf 42334217805837) (lf 42334217805837)) (node (lf 129205167055019) (lf 11543273516) (lf 129205167055019) (lf 129205167055019)) (lf 48933166964745) (lf 15772442787)) (node (node (lf 46730922074117) (lf 3457325) (lf 46730922074117) (lf 46730922074117)) (node (lf 33538661834789) (lf 15033172035) (lf 33538661834789) (lf 33538661834789)) (lf 132505178579089) (lf 132507057873125)) (node (node (lf 120407060603027) (lf 3424597) (lf 120407060603027) (lf 120407060603027)) (lf 68723570860085) (lf 53332287234073) (lf 2023603)) (node (node (lf 35736342732825) (lf 3383707) (lf 35736342732825) (lf 35736342732825)) (lf 140200686117023) (lf 139103053717709) (lf 141304224653533))) (node (node (node (lf 253969) (lf 3227913) (lf 253969) (lf 253969)) (node (lf 90673421238059478307651620) (lf 105565196386356) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 876623) (lf 13208400242012121219142)) (node (node (lf 99516339626117) (lf 3473719) (lf 99516339626117) (lf 99516339626117)) (node (lf 11437512784544503578646) (lf 16107765832) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 14295916691) (lf 9298240007368016167084)) (node (node (lf 85837127663780156267462668) (lf 3277151) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 106115557187741) (lf 123709622395033) (lf 16443547829)) (node (node (lf 88521223381137) (lf 13422878792) (lf 88521223381137) (lf 88521223381137)) (lf 70922862583841) (lf 105785658228184424664121374) (lf 115457101795695841518534718))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 140204310388959) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123708011454621) (lf 14362001415) (lf 123708011454621) (lf 123708011454621)) (lf 11806492703664705503264) (lf 123710025195679)) (node (node (lf 647199) (lf 3162383) (lf 647199) (lf 647199)) (node (lf 103365704237196) (lf 116560312827956) (lf 103365704237196) (lf 103365704237196)) (lf 1794253) (lf 1108016365720846534)) (node (node (lf 7822122132367603810436) (lf 3440955) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1107989974220161174) (lf 14362001487) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1744981) (lf 1957999)) (node (node (lf 121506840682651) (lf 3440993) (lf 121506840682651) (lf 121506840682651)) (lf 103916399599773) (lf 9150593986187708924056) (lf 8523800631))) (node (node (node (lf 2483134469) (lf 141304359002361) (lf 2483134469) (lf 2483134469)) (node (lf 124256760709283) (lf 13087473688) (lf 124256760709283) (lf 124256760709283)) (lf 55531042054213) (lf 106390194929471084095537184)) (node (node (lf 82209907429036952849055752) (lf 3424537) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12819226795) (lf 123157516910646) (lf 12819226795) (lf 12819226795)) (lf 14832771277) (lf 2040009)) (node (node (lf 118209782210711) (lf 3227973) (lf 118209782210711) (lf 118209782210711)) (node (lf 67624193450027) (lf 123159664394326) (lf 67624193450027) (lf 67624193450027)) (lf 8117540287063797563540) (lf 9372022478413690945710)) (node (node (lf 1302559) (lf 3539303) (lf 1302559) (lf 1302559)) (lf 1564735) (lf 68725987057755) (lf 8389615723))) (node (node (node (lf 40133315338245) (lf 141303956250849) (lf 40133315338245) (lf 40133315338245)) (node (lf 32438613270563) (lf 123155772080156) (lf 32438613270563) (lf 32438613270563)) (lf 56630687899719) (lf 1859683)) (node (node (lf 7748434236364146507923) (lf 3244321) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 16107700288) (lf 12282405043) (lf 12282405043)) (lf 1712209) (lf 9224444023324234498218)) (node (node (lf 14563942553) (lf 3457357) (lf 14563942553) (lf 14563942553)) (node (lf 9224227824150620029082) (lf 139653278580836) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 9076798001593970114710) (lf 811059)) (node (node (lf 12819095707) (lf 3449251) (lf 12819095707) (lf 12819095707)) (lf 69823216672799) (lf 139103322218715) (lf 16846119099))) (node (node (node (lf 112709673787525) (lf 3350935) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055131685) (lf 116559775957036) (lf 26941055131685) (lf 26941055131685)) (lf 12101460469257547055112) (lf 59930162274341)) (node (node (lf 46732801122309) (lf 3309873) (lf 46732801122309) (lf 46732801122309)) (node (lf 11363464594523139899412) (lf 1966147) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 8265082710607389065360) (lf 139104396091621)) (node (node (lf 120409073868947) (lf 3408215) (lf 120409073868947) (lf 120409073868947)) (lf 35738221977629) (lf 119311441764505) (lf 1859763)) (node (node (lf 35736342700049) (lf 3244417) (lf 35736342700049) (lf 35736342700049)) (lf 140200551866527) (lf 8265136760400524181660) (lf 9445872513899808129212)))) (node (node (node (node (lf 1597573) (lf 9445881521099734106334) (lf 1597573) (lf 1597573)) (node (lf 7084274890716363292816) (lf 15301640199) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1153027620231151776) (lf 140202699612375)) (node (node (lf 1433745) (lf 3293455) (lf 1433745) (lf 1433745)) (node (lf 1062952877763674252) (lf 16107601972) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1925339) (lf 16175128777)) (node (node (lf 47830433718291) (lf 3211583) (lf 47830433718291) (lf 47830433718291)) (node (lf 16711688375) (lf 1966159) (lf 16711688375) (lf 16711688375)) (lf 51132995624981) (lf 13503516619794991923246)) (node (node (lf 121506572230797) (lf 3539297) (lf 121506572230797) (lf 121506572230797)) (lf 139101174472885) (lf 6241869851) (lf 17114800375))) (node (node (node (lf 4630814725) (lf 141304358969585) (lf 4630814725) (lf 4630814725)) (node (lf 29140078338053) (lf 94568469331996) (lf 29140078338053) (lf 29140078338053)) (lf 46734412128261) (lf 123710025212121)) (node (node (lf 114359947894924) (lf 3195163) (lf 114359947894924) (lf 114359947894924)) (node (lf 35737416605713) (lf 16644489270) (lf 35737416605713) (lf 35737416605713)) (lf 13758931085) (lf 7315742763)) (node (node (lf 7896026205551422750854) (lf 3375433) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 94905178124558541550600218) (lf 16644751446) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 9003002018649834291348) (lf 17248952559)) (node (node (lf 2080595991) (lf 3309933) (lf 2080595991) (lf 2080595991)) (lf 69823350956091) (lf 53332555767885) (lf 8523833435))) (node (node (node (lf 9740205138888510980100) (lf 9482770506747171569856) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 96218878664867) (lf 16644276252) (lf 96218878664867) (lf 96218878664867)) (lf 7896134315035445444742) (lf 7181492323)) (node (node (lf 46730922074131) (lf 3211559) (lf 46730922074131) (lf 46730922074131)) (node (lf 12550856883) (lf 13422362691) (lf 12550856883) (lf 12550856883)) (lf 12396576851988690042896) (lf 68726792478765)) (node (node (lf 32437539397651) (lf 3244369) (lf 32437539397651) (lf 32437539397651)) (node (lf 1548349) (lf 16913399932) (lf 1548349) (lf 1548349)) (lf 48934106603545) (lf 2056437)) (node (node (lf 14966841503) (lf 3391869) (lf 14966841503) (lf 14966841503)) (lf 106115691405487) (lf 139103053766813) (lf 68727732019293))) (node (node (node (lf 95118293049477) (lf 3482023) (lf 95118293049477) (lf 95118293049477)) (node (lf 33538393350181) (lf 126455380754476) (lf 33538393350181) (lf 33538393350181)) (lf 14027399367) (lf 13134568224772871192612)) (node (node (lf 117108257235091) (lf 3424565) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499191) (lf 16913031292) (lf 1499191) (lf 1499191)) (lf 6107603027) (lf 139104396091565)) (node (node (lf 1286173) (lf 3539287) (lf 1286173) (lf 1286173)) (lf 68723839311901) (lf 119311441666201) (lf 16712114405)) (node (node (lf 87046200935750735069642768) (lf 11543085063) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 9371810785588483047582) (lf 69825498701915) (lf 70927023825007)))) (node (node (node (node (lf 1597587) (lf 9445881518900173848766) (lf 1597587) (lf 1597587)) (node (lf 1335331) (lf 1966215) (lf 1335331) (lf 1335331)) (lf 811075) (lf 9371954918371161129118)) (node (node (lf 1140957193) (lf 3178773) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 102266795671606) (lf 3288719399) (lf 3288719399)) (lf 6241787981) (lf 16712081637)) (node (node (lf 47832446984211) (lf 3375425) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953493657) (lf 16913129596) (lf 12953493657) (lf 12953493657)) (lf 12544200349672429731860) (lf 140203907735787)) (node (node (lf 121506572181645) (lf 3457381) (lf 121506572181645) (lf 121506572181645)) (lf 103915996946589) (lf 14967087323) (lf 17114783959))) (node (node (node (lf 13221666949) (lf 141304358904001) (lf 13221666949) (lf 13221666949)) (node (lf 10773348923200854310916) (lf 105563585773596) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 112713432342661) (lf 123709890961569)) (node (node (lf 5570207763) (lf 3375389) (lf 5570207763) (lf 5570207763)) (node (lf 3959857203) (lf 117660227125306) (lf 3959857203) (lf 3959857203)) (lf 663631) (lf 109412288176133265261609002)) (node (node (lf 48929945346069) (lf 3490121) (lf 48929945346069) (lf 48929945346069)) (node (lf 105016045559963) (lf 126458870415456) (lf 105016045559963) (lf 105016045559963)) (lf 103367511432038939215151126) (lf 1007735)) (node (node (lf 6375596055) (lf 3342703) (lf 6375596055) (lf 6375596055)) (lf 69823350956079) (lf 53332555702301) (lf 17114833147))) (node (node (node (lf 42333143965709) (lf 3187075) (lf 42333143965709) (lf 42333143965709)) (node (lf 129204227498147) (lf 100067101294636) (lf 129204227498147) (lf 129204227498147)) (lf 44535120453701) (lf 15369789603)) (node (node (lf 29139004497941) (lf 3244331) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550824083) (lf 14228676692) (lf 12550824083) (lf 12550824083)) (lf 114912724066449) (lf 68726792233005)) (node (node (lf 102815008792731) (lf 3342675) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723839311931) (lf 139654889193596) (lf 68723839311931) (lf 68723839311931)) (lf 53332287332425) (lf 2056439)) (node (node (lf 35736342749209) (lf 3506557) (lf 35736342749209) (lf 35736342749209)) (lf 106115691372703) (lf 139103322218701) (lf 14020088513050138345532))) (node (node (node (lf 918820095555379332) (lf 3383707) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 59927477755949) (lf 139649520484396) (lf 59927477755949) (lf 59927477755949)) (lf 647245) (lf 1892455)) (node (node (lf 86321931657349) (lf 3359031) (lf 86321931657349) (lf 86321931657349)) (node (lf 65425170161687) (lf 116561655005256) (lf 65425170161687) (lf 65425170161687)) (lf 102157552558725185994768402) (lf 130307497500845)) (node (node (lf 85835946946058649289785356) (lf 3277149) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 68723570745373) (lf 119311307448473) (lf 16980549845)) (node (node (lf 123705863954589) (lf 12214919222) (lf 123705863954589) (lf 123705863954589)) (lf 35738356260897) (lf 69825364451415) (lf 115457138711704186634616894)))) (node (node (node (node (lf 872488965) (lf 70927023841345) (lf 872488965) (lf 872488965)) (node (lf 6644097059) (lf 17046683655) (lf 6644097059) (lf 6644097059)) (lf 1859779) (lf 53332690018337)) (node (node (lf 5435957257) (lf 3277079) (lf 5435957257) (lf 5435957257)) (node (lf 7449468971) (lf 109963377180726) (lf 7449468971) (lf 7449468971)) (lf 7315628109) (lf 1876169)) (node (node (lf 87421443301523) (lf 3506497) (lf 87421443301523) (lf 87421443301523)) (node (lf 2040001) (lf 125358553464916) (lf 2040001) (lf 2040001)) (lf 121510599237781) (lf 140203773485287)) (node (node (lf 8117414157133615939732) (lf 3408231) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 7084401006900703232156) (lf 14967070875) (lf 16577650871))) (node (node (node (lf 319495) (lf 141304224751809) (lf 319495) (lf 319495)) (node (lf 10847144907794593103878) (lf 10469629980) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 125907840311429) (lf 9445746397716005191840)) (node (node (lf 82814444134824463330082835) (lf 3522845) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3691405347) (lf 138550948364346) (lf 3691405347) (lf 3691405347)) (lf 1712335) (lf 15906726059)) (node (node (lf 10330573011789929414664) (lf 3260747) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015911211163) (lf 139653010145376) (lf 105015911211163) (lf 105015911211163)) (lf 8191327264458147414166) (lf 1007715)) (node (node (lf 10805829783) (lf 3424627) (lf 10805829783) (lf 10805829783)) (lf 69823216705591) (lf 68725718491165) (lf 17114816747))) (node (node (node (lf 9887797112474236461060) (lf 3260675) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 129205167022243) (lf 13087637548) (lf 129205167022243) (lf 129205167022243)) (lf 44535120437257) (lf 8634112179769926238370)) (node (node (lf 46732801155093) (lf 3522861) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538661720085) (lf 15033983072) (lf 33538661720085) (lf 33538661720085)) (lf 132506252353737) (lf 139104396091627)) (node (node (lf 120409073885339) (lf 3473749) (lf 120409073885339) (lf 120409073885339)) (lf 33539064438813) (lf 12691760790363645214744) (lf 2056419)) (node (node (lf 53328528777241) (lf 3408255) (lf 53328528777241) (lf 53328528777241)) (lf 105015911309487) (lf 121510330736797) (lf 139104127525053))) (node (node (node (lf 385041) (lf 3326217) (lf 385041) (lf 385041)) (node (lf 90673421238059478307651596) (lf 12080144436) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 745539) (lf 13208400242012121219110)) (node (node (lf 117108525670533) (lf 3506487) (lf 117108525670533) (lf 117108525670533)) (node (lf 11437512780695877238806) (lf 16644636744) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 14698602707) (lf 8855504637150434525356)) (node (node (lf 85837127663781805736230924) (lf 3318163) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 139101174472891) (lf 136903761928345) (lf 16443416757)) (node (node (lf 106113677893785) (lf 1105999) (lf 106113677893785) (lf 106113677893785)) (lf 11806208975238779502624) (lf 105785658228184424395685918) (lf 141304358756543))))) (node (node (node (node (node (lf 1106053) (lf 140204310388927) (lf 1106053) (lf 1106053)) (node (lf 123705863905425) (lf 14362402902) (lf 123705863905425) (lf 123705863905425)) (lf 11806492703664571285536) (lf 140202833862871)) (node (node (lf 647215) (lf 3211535) (lf 647215) (lf 647215)) (node (lf 129754989961386) (lf 117659824472116) (lf 129754989961386) (lf 129754989961386)) (lf 1925325) (lf 15504023753)) (node (node (lf 7822230218758660702340) (lf 3506491) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1499317) (lf 15033172047) (lf 1499317) (lf 1499317)) (lf 51133264076883) (lf 69826438324327)) (node (node (lf 86322065875085) (lf 3473761) (lf 86322065875085) (lf 86322065875085)) (lf 139100906021037) (lf 1794139) (lf 7986798679))) (node (node (node (lf 4630618117) (lf 141304359002353) (lf 4630618117) (lf 4630618117)) (node (lf 29140078338083) (lf 126454038577176) (lf 29140078338083) (lf 29140078338083)) (lf 46734143692805) (lf 106390194929471084095471648)) (node (node (lf 10805715085) (lf 3473689) (lf 10805715085) (lf 10805715085)) (node (lf 16040452267) (lf 125356540198966) (lf 16040452267) (lf 16040452267)) (lf 15906513101) (lf 1925227)) (node (node (lf 6715326495144419672198) (lf 3342661) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 94902964506261946789871642) (lf 125358687682646) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 9003002018649834406036) (lf 16175194349)) (node (node (lf 2214846487) (lf 3457387) (lf 2214846487) (lf 2214846487)) (lf 35738356244535) (lf 53332555816989) (lf 8389615707))) (node (node (node (lf 40133852209157) (lf 141303956250817) (lf 40133852209157) (lf 40133852209157)) (node (lf 58827831877675) (lf 125354795368476) (lf 58827831877675) (lf 58827831877675)) (lf 98530627489893313900199942) (lf 6913040483)) (node (node (lf 1220629) (lf 3359011) (lf 1220629) (lf 1220629)) (node (lf 12550840499) (lf 16644571200) (lf 12550840499) (lf 12550840499)) (lf 53331750395977) (lf 1941613)) (node (node (lf 972865490711134356) (lf 3490125) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 9224227824150619963546) (lf 16108011622) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1777753) (lf 679987)) (node (node (lf 14966579355) (lf 3187075) (lf 14966579355) (lf 14966579355)) (lf 96114251527134608856825886) (lf 123709890977949) (lf 9372081034554964132026))) (node (node (node (lf 95118293082253) (lf 3424517) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131661) (lf 117659287601196) (lf 26941055131661) (lf 26941055131661)) (lf 12101460473106039095304) (lf 1603340847750594628)) (node (node (lf 83417800140907063963435012) (lf 3326257) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1387141674136010772) (lf 1966275) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 8855378520966094717072) (lf 132507057823949)) (node (node (lf 837756402579759250) (lf 3424599) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723839311925) (lf 123709622509769) (lf 1728691)) (node (node (lf 53328528744465) (lf 10200743943) (lf 53328528744465) (lf 53328528744465)) (lf 140200551833775) (lf 9298154428528259072156) (lf 9335178535360133824700)))) (node (node (node (node (lf 1204359) (lf 9445881521099734106302) (lf 1204359) (lf 1204359)) (node (lf 8265006124671624773784) (lf 15301927012) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 565315) (lf 140202699612319)) (node (node (lf 1433759) (lf 3326223) (lf 1433759) (lf 1433759)) (node (lf 129754989961356) (lf 16644472884) (lf 129754989961356) (lf 129754989961356)) (lf 1053962173398220994) (lf 1974503)) (node (node (lf 30238650343447) (lf 3244351) (lf 30238650343447) (lf 30238650343447)) (node (lf 1499289) (lf 1966287) (lf 1499289) (lf 1499289)) (lf 46734814781461) (lf 13503584176538449985582)) (node (node (lf 103914654638229) (lf 3375461) (lf 103914654638229) (lf 103914654638229)) (lf 106115557073053) (lf 6376087579) (lf 16712130775))) (node (node (node (lf 78582687194285503361908741) (lf 141304358969569) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 55528894341157) (lf 98966515908636) (lf 55528894341157) (lf 55528894341157)) (lf 55531042021381) (lf 123710025212113)) (node (node (lf 1204243) (lf 3244315) (lf 1204243) (lf 1204243)) (node (lf 1369121227842879504) (lf 138550679928886) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 15906611405) (lf 7449960547)) (node (node (lf 1253401) (lf 3408201) (lf 1253401) (lf 1253401)) (node (lf 94905178115550791936065562) (lf 138552827412566) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1761367) (lf 17248952557)) (node (node (lf 4228112411) (lf 3211631) (lf 4228112411) (lf 4228112411)) (lf 35738356211759) (lf 68725987057749) (lf 8523833403))) (node (node (node (lf 1155085) (lf 9482770504547611443392) (lf 1155085) (lf 1155085)) (node (lf 102816082665643) (lf 138548935098396) (lf 102816082665643) (lf 102816082665643)) (lf 8486430125394151096454) (lf 6913024035)) (node (node (lf 29139004465171) (lf 3227943) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282388643) (lf 13423370312) (lf 12282388643) (lf 12282388643)) (lf 12396644407632502292496) (lf 68726792429645)) (node (node (lf 50031738724379) (lf 3342673) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738222026805) (lf 17047617662) (lf 35738222026805) (lf 35738222026805)) (lf 53332287348809) (lf 2007267)) (node (node (lf 1318945) (lf 3416479) (lf 1318945) (lf 1318945)) (lf 106115691405471) (lf 123709890928845) (lf 14020102025499227553884))) (node (node (node (lf 112710479093893) (lf 3514795) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055082509) (lf 16107536428) (lf 26941055082509) (lf 26941055082509)) (lf 14564270279) (lf 1603340847750348836)) (node (node (lf 99516339626131) (lf 3473717) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638307680295) (lf 17046683715) (lf 34638307680295) (lf 34638307680295)) (lf 5704933395) (lf 132507057627309)) (node (node (lf 18143888236557) (lf 3211609) (lf 18143888236557) (lf 18143888236557)) (lf 33538661785629) (lf 123709622493385) (lf 16712114389)) (node (node (lf 87046201075363972919820304) (lf 11543830572) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 9371806279240076607646) (lf 69825498701911) (lf 69826438225983)))) (node (node (node (node (lf 1597603) (lf 9408965512754617893054) (lf 1597603) (lf 1597603)) (node (lf 2617548835) (lf 2031623) (lf 2617548835) (lf 2617548835)) (lf 1614019) (lf 9371950412022486253726)) (node (node (lf 3288473613) (lf 3195157) (lf 3288473613) (lf 3288473613)) (node (lf 4228259887) (lf 105565330604086) (lf 4228259887) (lf 4228259887)) (lf 6241755205) (lf 16175112393)) (node (node (lf 47832447049751) (lf 3408193) (lf 47832447049751) (lf 47832447049751)) (node (lf 1482905) (lf 17046683727) (lf 1482905) (lf 1482905)) (lf 12544182333624451366932) (lf 132507192090799)) (node (node (lf 121508719730829) (lf 3506533) (lf 121508719730829) (lf 121508719730829)) (lf 139100905971885) (lf 14832853203) (lf 17114783927))) (node (node (node (lf 107762072780933) (lf 141304358772929) (lf 107762072780933) (lf 107762072780933)) (node (lf 30239724199971) (lf 10469531676) (lf 30239724199971) (lf 30239724199971)) (lf 125908377215173) (lf 123709622460577)) (node (node (lf 1812127763) (lf 3391773) (lf 1812127763) (lf 1812127763)) (node (lf 3557187619) (lf 125356808634426) (lf 3557187619) (lf 3557187619)) (lf 647239) (lf 16040960235)) (node (node (lf 18143619768329) (lf 3162443) (lf 18143619768329) (lf 18143619768329)) (node (lf 103916399648923) (lf 16107962464) (lf 103916399648923) (lf 103916399648923)) (lf 103367511405016791359471638) (lf 974947)) (node (node (lf 6375858207) (lf 3482023) (lf 6375858207) (lf 6375858207)) (lf 69823350956063) (lf 68725987057693) (lf 16980599019))) (node (node (node (lf 24740957888517) (lf 3195139) (lf 24740957888517) (lf 24740957888517)) (node (lf 129205167038635) (lf 102266124582956) (lf 129205167038635) (lf 129205167038635)) (lf 40136939708425) (lf 15772475619)) (node (node (lf 46731190542357) (lf 3309867) (lf 46731190542357) (lf 46731190542357)) (node (lf 6863008549520194945170) (lf 14362001475) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 132506252353741) (lf 13429720636300764741676)) (node (node (lf 120407194837147) (lf 3375445) (lf 120407194837147) (lf 120407194837147)) (lf 33539064504365) (lf 53332287332377) (lf 2023651)) (node (node (lf 53330676293663) (lf 3539325) (lf 53330676293663) (lf 53330676293663)) (lf 140200686117047) (lf 123709890863261) (lf 14020102025498287898684))) (node (node (node (lf 918828891648401540) (lf 3178761) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 59926672416781) (lf 100067638165556) (lf 59926672416781) (lf 59926672416781)) (lf 745549) (lf 61029808365607)) (node (node (lf 117108525703317) (lf 3408183) (lf 117108525703317) (lf 117108525703317)) (node (lf 11437260579116744491030) (lf 117661166649416) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14430150867) (lf 139104127393965)) (node (node (lf 85837127663781805736280084) (lf 3211615) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 95509714816837451367415836) (lf 136903762026649) (lf 16980549813)) (node (node (lf 123705863954585) (lf 12886007872) (lf 123705863954585) (lf 123705863954585)) (lf 35738356162593) (lf 69825364418591) (lf 115457138711704186097745982)))) (node (node (node (node (lf 1409359877) (lf 70927023611969) (lf 1409359877) (lf 1409359877)) (node (lf 6644129827) (lf 17046757502) (lf 6644129827) (lf 6644129827)) (lf 1613893) (lf 53332555800609)) (node (node (lf 3288604689) (lf 3326231) (lf 3288604689) (lf 3288604689)) (node (lf 4228243495) (lf 12214460470) (lf 4228243495) (lf 4228243495)) (lf 7315496973) (lf 16712081609)) (node (node (lf 118207768879251) (lf 3522881) (lf 118207768879251) (lf 118207768879251)) (node (lf 2039961) (lf 16107864148) (lf 2039961) (lf 2039961)) (lf 119311307415701) (lf 140203773485231)) (node (node (lf 8117414157133615939724) (lf 3424615) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 9298023808194401697948) (lf 9224371956933029675162) (lf 2105593))) (node (node (node (lf 581639) (lf 141304224686305) (lf 581639) (lf 581639)) (node (lf 10847144912193109417990) (lf 13892812828) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 125908377182341) (lf 9445746397716005126304)) (node (node (lf 10134659219) (lf 3490079) (lf 10134659219) (lf 10134659219)) (node (lf 3691405331) (lf 139650460008506) (lf 3691405331) (lf 3691405331)) (lf 1695943) (lf 16040943843)) (node (node (lf 10330573015638421454856) (lf 3293515) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 102816351084699) (lf 16107995236) (lf 102816351084699) (lf 102816351084699)) (lf 9076798002144061571222) (lf 1007699)) (node (node (lf 12819112095) (lf 3506547) (lf 12819112095) (lf 12819112095)) (lf 69823216705583) (lf 105180088500219139439820828) (lf 17114816731))) (node (node (node (lf 9887797121270329483268) (lf 3285391) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1053937981860438178) (lf 109962706092076) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12101460473106039095364) (lf 1876069)) (node (node (lf 29139004465157) (lf 3178801) (lf 29139004465157) (lf 29139004465157)) (node (lf 1387141674136125476) (lf 15301640259) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 123709085524113) (lf 132507057873069)) (node (node (lf 102815008776339) (lf 3490133) (lf 102815008776339) (lf 102815008776339)) (lf 68723570860077) (lf 123709622509781) (lf 2056403)) (node (node (lf 35736342732817) (lf 3441023) (lf 35736342732817) (lf 35736342732817)) (lf 105015911309471) (lf 139103053717661) (lf 9445872513900345131228))) (node (node (node (lf 647185) (lf 3178765) (lf 647185) (lf 647185)) (node (lf 90673421238057828838834188) (lf 13087703092) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 876635) (lf 13208400238163494748198)) (node (node (lf 117110136348821) (lf 3522871) (lf 117110136348821) (lf 117110136348821)) (node (lf 11437512784544503480342) (lf 139651399532616) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 14430134419) (lf 9298240007368015970476)) (node (node (lf 88521223397525) (lf 3342687) (lf 88521223397525) (lf 88521223397525)) (lf 103916399665325) (lf 9150593986187843240136) (lf 2023543)) (node (node (lf 123705863938201) (lf 1695879) (lf 123705863938201) (lf 123705863938201)) (lf 11806492703664705601584) (lf 105785658223678075989245982) (lf 140204578824415))))) (node (node (node (node (node (lf 1204357) (lf 140204310257855) (lf 1204357) (lf 1204357)) (node (lf 123708011454617) (lf 15033171975) (lf 123708011454617) (lf 123708011454617)) (lf 12953575613) (lf 123710025162911)) (node (node (lf 9961593105864873607174) (lf 3244303) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129753983303820) (lf 123157382692916) (lf 129753983303820) (lf 129753983303820)) (lf 1794243) (lf 1892581)) (node (node (lf 1237015) (lf 3522875) (lf 1237015) (lf 1237015)) (node (lf 16711606453) (lf 15301640271) (lf 16711606453) (lf 16711606453)) (lf 48933972369477) (lf 69826438324271)) (node (node (lf 121506572230805) (lf 3490145) (lf 121506572230805) (lf 121506572230805)) (lf 139100906021021) (lf 6376104027) (lf 7986798647))) (node (node (node (lf 2483200005) (lf 141304359002337) (lf 2483200005) (lf 2483200005)) (node (lf 55528357404707) (lf 16107372568) (lf 55528357404707) (lf 55528357404707)) (lf 55530236715013) (lf 106390194929471083827036192)) (node (node (lf 14026940557) (lf 3490073) (lf 14026940557) (lf 14026940557)) (node (lf 16040583343) (lf 126456051843126) (lf 16040583343) (lf 16040583343)) (lf 14832738501) (lf 7449976939)) (node (node (lf 7895918115861830975622) (lf 3260743) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 94905178124558541550665770) (lf 126458199326806) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 9002984002601856041108) (lf 141303419363565)) (node (node (lf 4228128799) (lf 3506539) (lf 4228128799) (lf 4228128799)) (lf 35738356244527) (lf 68725718605909) (lf 8389615675))) (node (node (node (lf 40133852274697) (lf 141303956119745) (lf 40133852274697) (lf 40133852274697)) (node (lf 58827831894059) (lf 126454307012636) (lf 58827831894059) (lf 58827831894059)) (lf 98531217821735768159698950) (lf 7181475939)) (node (node (lf 15944596496403) (lf 3391779) (lf 15944596496403) (lf 15944596496403)) (node (lf 12148170915) (lf 138551351017536) (lf 12148170915) (lf 12148170915)) (lf 53331750395921) (lf 68726792478821)) (node (node (lf 1269787) (lf 3178833) (lf 1269787) (lf 1269787)) (node (lf 9224218816401005428890) (lf 16644882534) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 53332287348821) (lf 13651140118577370775602)) (node (node (lf 12819095703) (lf 3219847) (lf 12819095703) (lf 12819095703)) (lf 96114251522628260181950494) (lf 139103053766869) (lf 2072701))) (node (node (node (lf 112710479126669) (lf 3449251) (lf 112710479126669) (lf 112710479126669)) (node (lf 59926672416811) (lf 123156845821996) (lf 59926672416811) (lf 59926672416811)) (lf 119310502125765) (lf 1603340847750594596)) (node (node (lf 83418980732527781374738436) (lf 3375413) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12685058197) (lf 2031683) (lf 12685058197) (lf 12685058197)) (lf 1728595) (lf 132507057823917)) (node (node (lf 981871590655615122) (lf 3473751) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738221912093) (lf 136904298930391) (lf 9224480056518695862450)) (node (node (lf 53330676293657) (lf 10201653272) (lf 53330676293657) (lf 53330676293657)) (lf 140200551833759) (lf 1826911) (lf 9445872510601273245884)))) (node (node (node (node (lf 1335431) (lf 9445881521099733975230) (lf 1335431) (lf 1335431)) (node (lf 8265006124671624741008) (lf 15436144742) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 581699) (lf 140202699579551)) (node (node (lf 927837191354318982) (lf 3490065) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1433647) (lf 138550545711156) (lf 1433647) (lf 1433647)) (lf 1679437) (lf 2040039)) (node (node (lf 47830836387863) (lf 3277119) (lf 47830836387863) (lf 47830836387863)) (node (lf 2039991) (lf 2031695) (lf 2039991) (lf 2039991)) (lf 51133264076821) (lf 13503584176538181550126)) (node (node (lf 121506840682637) (lf 3391845) (lf 121506840682637) (lf 121506840682637)) (lf 139101174472877) (lf 6107586587) (lf 16712130743))) (node (node (node (lf 10000375941) (lf 141304358969537) (lf 10000375941) (lf 10000375941)) (node (lf 55528357404677) (lf 100066027552796) (lf 55528357404677) (lf 55528357404677)) (lf 97926681079912863791333380) (lf 123710025179345)) (node (node (lf 1543675923) (lf 3277083) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 139650191573046) (lf 1466419) (lf 1466419)) (lf 14832738445) (lf 7449960491)) (node (node (lf 18143619768341) (lf 3424585) (lf 18143619768341) (lf 18143619768341)) (node (lf 105016045559987) (lf 139652339056726) (lf 105016045559987) (lf 105016045559987)) (lf 52232641470487) (lf 16175177937)) (node (node (lf 6375596059) (lf 3285391) (lf 6375596059) (lf 6375596059)) (lf 35738356211743) (lf 53332555767837) (lf 8255266875))) (node (node (node (lf 24740152582149) (lf 9482761497348356702400) (lf 24740152582149) (lf 24740152582149)) (node (lf 129204361732267) (lf 139648446742556) (lf 129204361732267) (lf 129204361732267)) (lf 8486466157489704943750) (lf 7181459491)) (node (node (lf 46732801122323) (lf 3309863) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282388627) (lf 1597519) (lf 12282388627) (lf 12282388627)) (lf 12396644407632502259728) (lf 68726792429613)) (node (node (lf 10404368998033204142098) (lf 3227987) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35738222026797) (lf 16913465468) (lf 35738222026797) (lf 35738222026797)) (lf 53332287348761) (lf 2007251)) (node (node (lf 18144022470681) (lf 3441021) (lf 18144022470681) (lf 18144022470681)) (lf 140200686117051) (lf 139103322218709) (lf 14020102025499227553852))) (node (node (node (lf 112711552835717) (lf 3522821) (lf 112711552835717) (lf 112711552835717)) (node (lf 59926672416805) (lf 16644407340) (lf 59926672416805) (lf 59926672416805)) (lf 14564270277) (lf 130307497681093)) (node (node (lf 117108525670547) (lf 3506485) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638307680279) (lf 17047249022) (lf 34638307680279) (lf 34638307680279)) (lf 6107619411) (lf 139104127590605)) (node (node (lf 51129237069845) (lf 3490139) (lf 51129237069845) (lf 51129237069845)) (lf 68723570810925) (lf 136904298930389) (lf 16712114357)) (node (node (lf 88521357631641) (lf 12080701492) (lf 88521357631641) (lf 88521357631641)) (lf 1581121) (lf 53332690001951) (lf 115457138711704186634747998)))) (node (node (node (node (lf 873787397950718084) (lf 2105473) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2885984291) (lf 2031751) (lf 2885984291) (lf 2885984291)) (lf 1630403) (lf 1843297)) (node (node (lf 2214731785) (lf 3211543) (lf 2214731785) (lf 2214731785)) (node (lf 7449485359) (lf 12214362166) (lf 7449485359) (lf 7449485359)) (lf 7315497029) (lf 1974501)) (node (node (lf 84023517438318590189256710) (lf 3440961) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 2039989) (lf 17047347326) (lf 2039989) (lf 2039989)) (lf 12544200348022960848916) (lf 140203907735783)) (node (node (lf 6936696433977169445004) (lf 3539301) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100905971869) (lf 16846135515) (lf 16577781975))) (node (node (node (lf 73735) (lf 141304224751857) (lf 73735) (lf 73735)) (node (lf 56628540137507) (lf 13087506460) (lf 56628540137507) (lf 56628540137507)) (lf 125908377247941) (lf 9445746397716005191888)) (node (node (lf 5570224147) (lf 3440925) (lf 5570224147) (lf 5570224147)) (node (lf 3557187603) (lf 16107651130) (lf 3557187603) (lf 3557187603)) (lf 778319) (lf 15906726115)) (node (node (lf 10330320810210796666888) (lf 3195211) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 103916399583387) (lf 16644833376) (lf 103916399583387) (lf 103916399583387)) (lf 103367511432038939215052822) (lf 974931)) (node (node (lf 86441664369572614550798358) (lf 3359091) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 34638576148527) (lf 68725718556749) (lf 16980599003))) (node (node (node (lf 42334217674757) (lf 3227907) (lf 42334217674757) (lf 42334217674757)) (node (lf 102816082649251) (lf 105564659515436) (lf 102816082649251) (lf 102816082649251)) (lf 44535120453641) (lf 15504007331)) (node (node (lf 29138736029701) (lf 3391789) (lf 29138736029701) (lf 29138736029701)) (node (lf 1482805) (lf 14362894422) (lf 1482805) (lf 1482805)) (lf 123709085556881) (lf 13429788191944845393964)) (node (node (lf 102814874558611) (lf 3391829) (lf 102814874558611) (lf 102814874558611)) (lf 33539064504349) (lf 48933972287513) (lf 2023635)) (node (node (lf 18143888220177) (lf 3359103) (lf 18143888220177) (lf 18143888220177)) (lf 140200686117039) (lf 139103322218653) (lf 139105067180221))) (node (node (node (lf 918828892453707908) (lf 3211529) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 90671650296583557193433100) (lf 102266661453876) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 745551) (lf 61029808136231)) (node (node (lf 117108257235077) (lf 3424567) (lf 117108257235077) (lf 117108257235077)) (node (lf 11437512784544503578662) (lf 123158724870216) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 14698586323) (lf 9298240007368016167116)) (node (node (lf 85837127663781805736280076) (lf 3244383) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 106115557187757) (lf 136904298930377) (lf 16443547861)) (node (node (lf 123708011454623) (lf 1597575) (lf 123708011454623) (lf 123708011454623)) (lf 70922862583857) (lf 105784551419033653416149022) (lf 115457138711701987074490430)))) (node (node (node (node (lf 2483101701) (lf 70926889394241) (lf 2483101701) (lf 2483101701)) (node (lf 87650737709102135901454371) (lf 100065759117336) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 46734412161093) (lf 106390194929471084095537232)) (node (node (lf 5436088337) (lf 3375385) (lf 5436088337) (lf 5436088337)) (node (lf 7449468967) (lf 13893025846) (lf 7449468967) (lf 7449468967)) (lf 100344827939109294114897932) (lf 2040049)) (node (node (lf 118209782161559) (lf 3547567) (lf 118209782161559) (lf 118209782161559)) (node (lf 1116998272919437464) (lf 16644735060) (lf 1116998272919437464) (lf 1116998272919437464)) (lf 121510330671253) (lf 140203773452463)) (node (node (lf 8117414155484147122316) (lf 3457383) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 9298023808194401632412) (lf 1810525) (lf 2056315))) (node (node (node (lf 1237127) (lf 141304224686273) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 116558702215196) (lf 1400875) (lf 1400875)) (lf 8412670172896167502018) (lf 9445746397715736690848)) (node (node (lf 10403094675) (lf 3522847) (lf 10403094675) (lf 10403094675)) (node (lf 3959840803) (lf 13087801408) (lf 3959840803) (lf 3959840803)) (lf 1827023) (lf 16040943787)) (node (node (lf 10330573015638421438472) (lf 3342667) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 7010609527555859234970) (lf 16644866148) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 9076770979996205891734) (lf 1007667)) (node (node (lf 14966595743) (lf 3539315) (lf 14966595743) (lf 14966595743)) (lf 69823216705567) (lf 105181121531399715726917660) (lf 17114816699))) (node (node (node (lf 86321394720901) (lf 3293443) (lf 86321394720901) (lf 86321394720901)) (node (lf 1053944579064422562) (lf 11543371820) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 99135164195684672269221896) (lf 59930162520133)) (node (node (lf 46731190509573) (lf 3211569) (lf 46731190509573) (lf 46731190509573)) (node (lf 1387141674136125460) (lf 15302418532) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 132505178546321) (lf 139104127639781)) (node (node (lf 120407194820755) (lf 3539285) (lf 120407194820755) (lf 120407194820755)) (lf 68723570860061) (lf 119311441764553) (lf 2056371)) (node (node (lf 53328528777233) (lf 3506559) (lf 53328528777233) (lf 53328528777233)) (lf 140200551866551) (lf 139103053652125) (lf 9445872513900345131196))) (node (node (node (lf 253959) (lf 3195149) (lf 253959) (lf 253959)) (node (lf 90673421238059478307602444) (lf 12080242740) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 12175328519692063703106) (lf 13208400242012120989734)) (node (node (lf 117110136283269) (lf 3359035) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819292311) (lf 14227767375) (lf 12819292311) (lf 12819292311)) (lf 14698569875) (lf 9298226494919463764140)) (node (node (lf 88521223397517) (lf 3375457) (lf 88521223397517) (lf 88521223397517)) (lf 103916399665309) (lf 9150562459341049888920) (lf 8523800679)) (node (node (lf 106113677893777) (lf 14227767303) (lf 106113677893777) (lf 106113677893777)) (lf 11806492703664705601568) (lf 123710025195735) (lf 140204578824383))))))
set_option maxRecDepth 524288 in
private def p2313460 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3422685c2c506fa0ba2684c13f1a0f23a416f4d0585660d3416f4d0385660e9460d4d018eae148267fc5c70b3930861ac8c208a571d9429345238a461d3c2954cfd8e7e1d0c3e98cfb9152199a67cc64b0c9a2daa67bc5ad0a2533d61d282b907f633ce5c38c1a99e31cf42894cef8562329a676c10d02122dfa675c2b105c12e561ac8b9499a3108c6684ce985c2339e3a2851299cb1f4c63fcc7f0a25338e4c88664983704443c482f89327110c33e48a99836264a453cc13114d228e4e188a290e321c44544885910a021a670c8e9027d337e22186450cf133763ae874b0c8212842904169838a05a266dc4cb010e251c4e2888299b304740614cd7907e2d3262fcc5f1685335641c8b3a99a70d445d94939927211fa5d9c1d907fd255e5d9895699a319143324ccf8c3204e2666c55503ce04e2665c0e1199316bc65e4cc78cd21d0428a4cc58f66330e5a88cc18d3e2d3265ec553197932fe2118c0a997b108c28c4cbb81b61452640c22d1902199262fc69716992bf662f8afc997310dc338493b92e6217623f885d127532de038828c97072624453486b9706228a433c8eb11da219c43589cf13261f4c39d8666996b0e1412a828a975707d45d54a6b8cca19b4322822d0d1e29aa659c03900760bea658c667195f1cec3e74cad903e079c5ea87ce9943171c6504cab8b9e15bc2954ca981b60b924b0c9d912c1329e1b782dc994b02fc2cc81669947021c1e38893911226bc48740e78006039c42889c51125328627b8528993f0e2c3f04c9d8bfe13ec29c4c9b839a0ffa64cc3b107f9275e4eb89d911cd30ae3d98c2a926b10bc49a89c51241214e429893508fd325e159834d05b9325632286669927271c42a444f889e1a442254c918f421f3a108c9c3139d05960e18164841b08340448210991f026404b84028d5b1a9c3568664991b07142cd8612991713a42994c8988c6026c22e47f781b6155c16f87450a291fd63fb87330fe9321e3d68326990b1ce439f87f299071d443a5806518f532065bb82dc98ff273c4acc9c312b11f9e3c183bb05f11f8e3f1874b0fcd31f639f87d098f722e40478c7982a60f741a148b9849a22e263bc75b0fc931d6224854298e724dc23f4c7185720e941944c6f86fa0d0a45cc3db068121b643688b898db208c3f04c6b869e2aea614c34d185131a61f083e3011d319e4138c658c0a1e4c4074c638eba14f2630c251068d317e3508b4c98bb03d42ee877309ea149262dc7b90f7e2d4a1e6c3cb079931662f687f298730d0c1a381bd1871315e3c98b2a98ab1dd45a74c53870e1f82628c81f169d313e2b980f5028931363b985dd07221f82625c58d0b161892624c361069a2952623cafb188b1a845a44c4387ae0f640474c419762145261fc251050930f61b0836514e130ee5d882e298730a8c0474c3797f2101245ac9cd116930d62028c3397f20b92618c6370c8206fc1054c2f8952129c3ee4c2d8f661f72615c7171019249e4d7892698530e941fd4c278f7e0d22612c7a118471b3c3e74c218f4e1f4260fc73d0fa130764c08626983726d44e843cd879a023a60cc993136a256a60bc043182b2fd45ec4c139312274a45dc871117523664da88d8931f27344c74c118dd61f7a607c4f70a4930361b885b502f5302e274851498131814603c7930a7930161b885b90fa5300e44b88ab938e22aa46bc9cd11ad2f3e5e78956980323b45ffc86b132619a25fec7b917f71dc437887de97f32d7c48a46038c0616725fbc75f0fc92fd635086a316912b4e569801697e70c7418a8a8c97e319143344bef863a2fb618c8ac497d7136c3204991938626425f4c6a116392f665ec8afa8af715ec2b58b2a97cf2f2c4bf4be5838a059a5f1c13911e723cc4ec889e97c3021c23f8885138e24da5efc5d10a492f762b78bd697b717743f04bd98d3e2be25ebc5cf0a492f565c7840497a7246c4c3c989130d2f4631189cb93962f3e4e68980979b13d429f4bbd977a275a4cec9c3133923f643888fc979727644eb4bc9933a270c4ee4bc7838203040924bc589ea14f25e1c5dd0fc92f064ee88f7938623da5dfc9dd12cb270c4b24bbd93b2244a5ddc87111e12ee627a8538976f1ca431e4bb5827623a64748bb3939a22824dbc7470fa226dc4ec89c897632e5c4774baf81d613e42924bad8b721f425d5c205011d21ce43984e7175326dc3a34ba7810e012c44189c510e92e9607e82e8911b01941464863810e218c4464ba38b6a188a5d0c36f173f08b416e4b9d864e1f3c13383fc97370acc3e982df17332d8c4e74b9790da25725cac2b305bd2e460f38b9097272e3c1ff4b9187fe1f445c7c915171b27344e54b8b89c218f25c4c7250fb926664ec8998970f244c5c2c9d911e52e0e4e18916970305ec0ba8055029605245bfc003010e21544e3888496fb1a7c57d488182f605d402e814b11022166001885790b2215a5bdc64516f3199c5bbc8ed16eb26d44c94b7385620b7a48ec87112392dc608382f887ab0f541ef839a96df27344ab4b6d8112022c1f44b6b800611fc42b89c112712da62e787dc96cf0e2c3ef4b65891617925b1c86711d52d863d387ce90c3000c431886096bf27344744b5d810e0ab444189c511b92d6e1c1833b05112d6610081f3011d1226244801696af1e24088854f0a692d562d285e90c45) (ReplayFast.packedGroup 6 0x27d63bb86510ecd27b616583df184d27a616982d1090d279e0758cd893b30a0401a43c982b61f0c1e449cd856a0adc42c4603895a12a4294416189ee1f0c0b085c10c0505762f585ed127e217444888610c922ea208dc2d309f2046c0ae80c2938f0b441a349c58e961d7429349c38ea21d9429449c185620be24ddc2b105ed232600989ba90a31d443b282d1082a14a2119c85110b2232449c86cd046526fe1c18c7a937b1e2465a40179426005a4dcca09137126d650c89b4935f279c4d749a9942e26a24d3c9f3134d26964fa89a4933f27bc4cf49bb94022b4a4c4ca05131125ee507897a92e327a44b8496f941a25ba4b4ca1d12d1254e4f6895292a327e44a844bd8f6e3282227c4bd089d12364fe848c922327ec48844178082105a225c4bd0895113625e844c888f12d42234445896a1112223c40f088d11162078444891b27dc2464015802a1232005c00b0919004e009848c802f2b9400b49b995b6005a4dacaeb002d26be511801693532ba400b49a79532005a4d2cabf002d267e53e801693132b5c00b497b95c2005a4b8ca37002d25be56f801692d32bbc00b495394b6005a4a8cacd002d24465678016890f121c00b4417882e005a20cc419002d12062408016882b105400b441b8836005a484c9111211239648888e491a3244446848b1922222c244ec911113921ee488887a88ff25ec23f408792f6021a001c97b0005216e4d7885a89e7270427948cd9382233244cc9c11131253e4e38c7290ab271c42a491f938e25c244ac9c7112921fe4e3887e90df271443741b7923e06da016c91f0059236e48f88da927b270c49e486593862192497c9c3125d231e4e688c6910f27344434901939a24022c8c9890b21222e4c4888a9107262444140a39312028a4a2c98912d124ce4c48932917f26d445f488f936a223a42fc9b510bd250e4da899e926326d4498421f93b2087a05dc9d901751d1e4de8746928326fc3a3493d93761d1a463c9b90e8d1ace4d386b2918b26a435948bf934a1aca2c8c96f0b2113ce4a784f2917b254c279489192a213ca24fc941093d223e4a1849e9117251424f447f927a11fa10fc8c5043d221e463821e836f22fc0db4883917a06da05dc8910175028e44780a2810f222c043486f9106021a434c887010d00b6437802c90cb2194016485f90d200b2001c85f0005216e42d800297030d6c5c049358a9a24d2676c03919d931ee1658c7a926f12e449b4cdd882633e2641c38319052e9e01b8ba6996b152c6c74c138b9a33721e4c3c9182532ae3c68d24994313dc67f4bdd8ed232aa45cc6e11969113e20b844e8fcf0b2c45c472185721f9a387c4b90e1d08ee01d823a847b00ec11e44f3882213ca386c4b90e19132e25984ca885f1034217470b89721c2a2fec4b70bf917de25b85f68bf312dc2fc404b806e012a024c0370091111e01e8446888b00f422244cd89661332267c4b3099d17ee25b85fa823300e408c41178072045a309c77317b913963b98ca0897712ec27244e38976138a093c03f024d04ae01f812a824b00fc0924129807e04a2260c4c10e4112fe25f86128a031064280443f882a10fa220c4150881196e20d865a8c2b12fc30a4611897e1842225c41708951c8e2608722889b105c2264d37854a34da652c1871949323625f8c8c978f00fc5e34d918c0a18ea6c7c4e9022214ca6c6c89b068b0d140434d8b822e324e0018c93112d15062dc854090ab21540014d89920227344ed4d8784a60a12483c91f120d2ad634b8ab49b0b0ca46c1c8e711ff276447f4d818c0a35fe26d85650c6d2ea64ec8ba89afb053c1964d7b84a20d026bcc7c10681215e0a7800310ae22b249bc47f0e1624dc4e389ac9aef0cec1414d758b2e164c4074ce799ce0b7a6b9c605102935c638c873098ff31fc3e84d6f85960e0c6b54d6d859635ae3e08255068135a6389880c9acf128c25687309acb1f0435a86bb101a1d641a04d6393b208fc47f83268be717d42f98be09ac31fc43e687030d8a1cc2460c8c1010d24d630f84530a61230644189c5118123ae38d880c8a830dc407088ea8a7714ec3ab854091271e843e844498f2e11242a04889926a11fa1e2c3c51126021a1a2c9af11110cfe1a2875f067d357e25685e09abb165c2cc83429ab701940cb4d598dda1cc26abc7a10fe523c648f82b111e20b7a6aac377079e102a6a9c1cd081517960b585e49aa31c4c36e873098c71e4c302856518c6203a6a7c1c7018514363a0850d0cd13536274851284231e841084cfd8e061fc21e9c5950b2614e21e8c3d307a2023a433ccfd10ce0b726a5c3e507ce023a6a4c4dd0c7d204e572848c9023204c3a988109a8f1a842bf4b65890a2d926a2c7491015304e1658379068525764ae8c130fa9350e3e88d418e7a144269fc4e90a6934f63678b3c9a771ce439b8d2291d70b7c108c8eb04221f4269cc1070bce14f269bc6bf04b934d612882829a6709441114d3185660d641714d2f89de17a42984d2d8f4220643f94851938a214400149239382248a695c29305ed34a6088813a90f3270443c4d278ea61d2437487dc9a4b159c29e4d2385be34865d885129a3f1dcc2ee8d1d8a52148c27a85809a371e9c68cc5b50fa1345e1b28ac8927f24fc23f4d158ef22d0a689c2df1a2323a409b4d0f970e0ffa686c55501b6)) (q (ReplayFast.packedGroup 6 0x2032760cbb119793afe3da87de9d7b13a42898ebb8a623ae65b789629d6f25144774eb5972e23ea759c0db14093ac63328c1998321442757c1bf0c293ab60ec851312af255c09c4eab9752239a754c5331b4204e2753c78b0f661d9a752c1db02713a8e4a289a09d43208c4064e9f8d3e1bea74ecab91d371a7c55b4e559caa202a74cc1070bce27da74bccc51c093a5649e89ce9d270ebc748c1d507fd3a3e5d882de9d1b079c6864e8b970a0bda744c78d0ac22ee2435c0d7186a101400f886a9d0f035c739813f11422d7c5b782e1005632ea742c23105c139ce00f80211ce535ee1688d7a9d070b4c0ab83429c97306c72589bc9cf71e0c0708e7a9d031a2434e844c960320745804e7f808a2dfa73ec55701aa07641b181391cea228273dc3630762281273cc2b107620be273bc78d0ace181429c853b0eba13f4632830f038e049273acb5f16de1fda739cc4105c139c60ba817b035a017443f88849cdf1a7c5a54e6d928623e2735c5211cd31494733c033088139962e684d50c8127164e284a714f9398e27784f116d5398612d82229cbf0b3416784149cbb043c0858b7e9cb70aec15e88549ab313646ac4e598f8220c41ef87951ad12f565ea87d49caf1c744064e558e0619e2729c38d081539463c085ed0fdd38fe2a985191b86107c5f04e3581aa16e471f8e34908719943a085108aef210c26d85770c81393e19480b51c9b0c9c19486ab029e22c449f4e3d89d6169c71e87d09b2320b42b38d909c97251447d4e49945e03e44d34c0b8a96302a164c5550b5a38fc3e642c785920b1c4d44e478a963532722c149039e05d2721c0c50a2939062aa8cf6972316b45c843b987720edc4344e3f939e256428c4e3d939e25642884e3b89da145271cc1a50366188a71bc2bf0c92231a160c2c109da231a71ac7a706be2eb2719c6470cc938c63258ba89c130ae40868e089c5f1c4c3dd880a81db03b407c89109c5b24e432488589afb1d142768d7c9c33181470c4e2b823204f253cc35306b229e236ac6d508fe26aa714c8ab029d389e38387f09c4b28445718be092772cf45988831168516f649d85bc9c4706ac1944e21948603b407c89b89c3f12cc25b861e9c3b104420685109c3732cc4f84ddd9b6637745f04a5f94be27ac52c8be094172c1c56e8a0b17c138662b2863a9c2f13ec3b34c9f8eea327a63ac047027d1e5e3cb8c749c2b078c4344e13857e2ea2708c73d0f5e1ec46f0893e9c1f1abc1244e0d84262162705c071096138261dc82f89c0f032c5b54b1396260054005801313692c060f383fe91932c044644e058ee21b8c3ee4e038f6a1edc584ccd91611380626a863c90271bac37a881299b31b8c3778813961a204a584cb3d16121ba400a800b19b137fe26d863c9bfb1ed43db8a809bf70acc57743c3874620321e0c3c3078222126fcc34d065137de1a88df583c20ffa6f9cde112e537c614b87f09bdf16843114ded807200dc09e4deb904e209459a4de98926124428c4de78832106c3b34de5896612dc3134de3929e378628984950a2925ce42e89730b7d2106420883f1669377e6eb85f69bbb1044206851499af074c1d483fe905320a466b4ddb8de21dc43f24dd983a606cc09c4dd789d6161c2894dd581b634126e9c4e909da324e6498118877f1eb40d983be8353069c0d487f283db23040f64dd1897212dc3f74dcf8822104c5d44dcd8f5a17c41df4dcb8a2a10b442a4c7798ee19c26e4c93d13b9371e06d8db5869a36d2082c0bf0209371608381389b8713ac2d08512877f0efc3f94dc196221f8c3f086db0dd21edc56b4dbf809a02aa6dec069051936ee3c08b2a9b731ed436f87e49193002c4644db78756334a560c3970fc1269656089a49b6b34141d58db092e3002c4b84db3807200dc09d4c379a0a0d3461b4db197f20ffa6d7c94311d936b61d983b510d136ae4c7892c97ff108c5ff895a932f265c3344c7b8f5a0eac62c4a81950231ea6d4c6b50981369e05e81269b4b079c0ec8a42953f2a7c00a800b0026269a6d1c4e90aaa33342998da192c2227a6cfc55501aa16bc2894d9d8f5a31626cdc7ef177e14c26ccc5a10b5624fa6cbc4c9098a33fa6cac9870c5131663c08c58999f0444274855511ce23bc4b08b83172e333a6c9c6450cf9333e4de8ccf0a25363e3b88b3e9ad7070c0e5859c9a4b0e3c572c6eb0fc52b5e0058ad695bf2c445728ade99ff17ac2f88be0817713b408480ba99f3298453686e912a7002c4a94cd9802625ba65ac4ed0a25328654087e30fc21b6c37487b718f70054009800b133d269600a801300162692639c243064d309e07c80ed13512bbe06d82de926326c438548a592622292575c6af15d3000c46a824895cb1f843f187b50f6e1bd40054953802600544a94ae1829e300c08b4adf8fc21f8c3da87b70dea2b5a4b8c015002625c2464c01511912b6e60d89bd0746179c4074ad7802a004c4d44ad384822dfa567c7690ede2a3a435c86b027d028e02884c901452b363c182f6957f16d40f0817495330e0c032828294fb1d2c3ae852494b72b645828a0716fd28de27088310c81288e1c1888c943313dc30089fc941f10f437b828c941b09446bc801494130b4c6b58012940b0ac44e082df14032d7c47a49fd8f8616720b1c7c302c627e62ff859c93ef14ec29e87970899) (ReplayFast.packedGroup 6 0x28620b1c4fd02c5279e27e89e699f3204c67c4db98f363e92692c7711b71204e370881299b31b7c66c4a61907e34924a9ca6112a52b5e5888ad6823703ac08d4f578f823d5a227c041089d1136020844c9fa71d4c3aa82a3054e1b0a7ddc3fd080a0e9c0f48868962f2c5c0058fba9fa3306c47e89409d5b16e47564fcf906e304277bc24d0681119632284e908861524211867d1dee14520f2c4c903ca1194452c8a502793f3612a83469f970d341d28a049b2b130c6ca4fc98dc21f7a752c1110a9e3a927e3c6c50cc9343e68789ba9f8b1e2c6604fc397321f527e0c5c10b9a00527dfc427046219a2683c5511a0e04e27dec86312fa17e27ddcb17002a004c4b44fb98aaa207c2d683651a412d96260844d09ba18fc31b820116c93ede58f84f516553ed61cc86e10fc53ece2f68e4a9dab25844cc8ed50a693ec616789a89f5f03ec4d44fad88461452236c54308da14f27d5cbbb1315112e020844a9f530e442ef87e29f4f0aa47b64fa589fa04842a14fa3899207a43144fa18992189a7cfc38302ae067a4c9c64513253e767a68f029f3710842138b6a9f3317b47b7873d0a613e5e211884293371a7c59e4887857219143c382370486089c33e888713351d1e29a89450e8d3a8e3c3844302223a8c33c48438fa6273c4ac899110853e561b7822d05c53e4e2e2859c9f23017c0cb4f8f8d3e289a7c6c1cb0c21272e2da81e11395350e5b78b8d1a853e2e21c80349153149c292841d0b3e22a43324f898a4e14942538440939718a44e587d48383110c22e40c181820702384c77f07661c243f8484583c216bc422495d81aa16e44ae85129f0f03547c2c5b918fd3e0e3dc82c507020d0a6e4c81d0f5a31ec15c8dc89f03167c3f04f7f967220dc59a4f7d86d230927bdcb4b10462d327bcc8630d8e1b3449f4f7787ae3b1638c880c87831e0c1e088850be21fca422cec50c4520be417884516993dd62aa854b16453dce208840d0a2d3dc60f483f5064e085c1488b7e9edf207462c4f6d868a22bc5f0814f0f5e0ca255cc38107162ae41d58ac4838307040934f6b81ae011409f42479272091c4344bd78aba2f5a7b4c6010f7a203a7b3c5ad0fa118e640f8b4a8c2b185431c4f658f423d8e2da8bd09ec30dc41b18ac698df1e8468c4a3d858a31ba4b8ca3d12e13d7e5e7861e933b110c3c0854d0bda267439d87411b353d7627a855d0ee6173c7354ac18eea2b026c2c2b30f4e36146534f5b96221b7c3778ad69eb32c4437486db15ad3d5e3dc87c316253d5615182229c2f1ef43c98e169ea70d6c1944417891a004c00a8419082e262430287930a8614e42b4812485ab005416a4f5189fe02fc2ce42d58026002c24682d51bcd2fae2b68bea9b0f1b746c34f4f8ef60e4c5d24f4d8f461b1c3e74f4b8a2a1d0433245a58b4a17ac3114e2d8c8e38b27a4c56317993d1e67d8c249e0b16a47824f45845a1b3c6538f438e7e1f3a7a0c5250a42031420e8c0105c93cfe14a86290c4602840da88689e7b05cc0bd858b02a12da63b98b689e7718143c985389e730a5c149867a985720943c88c2a9e6f0b743a186689e6b215446f4f3384522162798c22d05593cbe2ef86e90fc936c60ff81f1011d04d63028831101504c609881351b620b7a796c81f11ea2e145c6891307fe3ca640f83ad075e218c43788dd1e52168c2d8893f055a3cae3d186cb0f9d3ca643788dd0fa21f543d187a517c21b4c1564f2783ce207c2024f2588aa2e9a64cc81b19313c8e4bc85fc983f2e345b785ad103e307c7204bb58a96044415880db176a2bba790c2b10f061e840888c1b140a23d447b80d3171a277464887d11aae1fc42c3849b0d4e16f278fc22905b93bd616f8ef50fa1259e3c381110aa2110c4b385350e8a1d0417d8e6d0cf9259e3c3896b12ce23f44a182fb0e8619f278ec6050a7214ec3ae84fd024a071c4074f1b83ce3c662aa8f178b5a188a78ac7450a692f9e3f98be70c453c4e3f88bc105f93c463c38111088634fa787c10713ed3c3607e8bde9e17032c06c88549e13031c42c4efb81ea148a6d5c6651b561172697c7a51a5e3bec3e84f078b463c163d287d09e071f443e7849b1e03168c49c4eff8f4223d447b8b8d13ba1f4430c8d569dfb0ff42028e93075a07a45f04efb971a258a77cc5ef0bd22f8277bc94312b539562f38e549a2334441724ce199c20b9277ac0c50b3e1492779c2e505ba3bc606b89cc9ddf22144348855139a032416f4d2181b634844ea89cf177625646734d2181b631f43e88aef0e7a3482776ccdd12ee27345d44bff8c8a2ffa775c3b3076a2f825e8cbd10fa134b65e58d2c9dd32eec16e4ee780d60a3414186bb04bd2e8e0ed8ba28f8b120c24286570f8a1d9a762cec5130122a645487d49dcb32441d88b929dc70da41fe4ee18fc21cb43f24ea39d4614da5f1cbe313813b7e29f8539039202f40924cfd979633f2764cec916013b3e47d88f7128a27747674bd397a6189a02dc86f10fa016a5e7cbcf0a213b5e3d48ed69dbb13a42984edb884e273276cc4f50a413b5e3d58be09dab1d0433c4ed38b8e1492768c1110a9e306c3a285329d9f14cc39e8c589d9b0ac406d8ccf15dd18960f086249d9710bc43089249d932fe416f4ec78f6e171c3f04ec596de144a4cec679134226744a289dd0a621cf47284ec38d6a))) (q (q (ReplayFast.packedGroup 6 0x2ec48294b3b9676175c5274b53a12a33545a95095904620b459c50538aae414a5fdc39917f542368469094a12f181429c5091861e42425e9c1e717a60ffa846c787211942565538789164d424e55487891651424634f868f211f2aa43c38b44a11b1e145504bb989ea2ee429f50338f660e645ed4d198e66207c68c4b0d961a40ca7e0cb0d1f810a2e586828a9eab2c347aa4417961a105a16acb0d05a936c65868db080172c340054013961a004a00acb0d00290f4658683d09a972c346a54c69961a31a2621cb0d1885320e5868c8297572c345d54c39961a30e24dfcb0d137d0f3658683cc811f2c340474b59961a2d62845c1b119452de65bc82dca1133a741a68a79158d28365068aac94af30f4563836f14ad3d8607d84390a4528ce7b08a4d06ca28ca68bcd1716a5421e5868d5d0026002c2468de6a10b1f8480b87df2062170c4b886e11455420e51983571d3928265868d6d1412002c6f350819e9a41fe1148232a0fb036c666507b8d9a16f283cc69115f537165c18dc499730e1c65c477fa0de1dfc83bcb4720eb1a345a440338a4200cc2924e678b8e176456b4c2f8a4214946178e66a0e715542ab8af6a0e31a3c553506f8efe1c4634790508423084416e46558caa1f04388506d8f6a1edc56b506b8b8a41a627d89fca0cf1ed47e44c03816a053c6018118a0cb0d2c1a683611d3a29bc3dc8ddaa0c7155c57d50618f721f8c3f287691099417e41b8a488d0b2d1c57d8685167d417658f8a4b0bba2d3a249c6230926189a82dc8990231416658f8b4f14de2d243b987b90dd61f92827c3ab209d415e3b88777169e3ee458f505586960d941b1834d169e292c65c8e9ca0a7108c65d5051968e1a7c5a2504f869a0ffa767c5ed1d9d41360888eb2a097110c2985049842a0bea823c0f9208b01ac0cf4f0190b23c02821c77905d12e963bd8ba49623192410f4b0d961a2c42820c75d0a8540fe2eb83870fc537d61b18df4a07b00bc14650098572402278ec7931e390bf61b282fca0770aac5f04b0d8d3e2c32566c2b107622b3281cc94f05520aac442503783b233d281acc99171e3242819c5df0b960052818c7691072175c3f0502f85620b72816c3690b5a2f52815c3691dc62e3c6125029836204e2813cb4d10362b0a812cb1d1516289c7dc8b34a0472fe45b942fd9036324217ac2fd0e720bd2658c8ed16c62dd44e78cb0a03f0d9404f4e5193b61fc2474c8e9027134e63a1873505ed31865c28bcb1cf22a5669c87f2938f036c514428b801e0024630828b203e39445a5428b870609444e3828a941b0d9454a49c7801e0024630838300e2271c5064f55801e002463083831eaa28340388d3499731ee43b98bda8de71bcc65c4c598f423162810c2b11835112e2258682938f0944007800918c20e0c16889c69eab0944007800918c20e0c1688d35138f2a6403880150cb2271c7aa81c3011d407e37a86e10029407621885db0a41406e06981d91869406641187b3202f1f7c25687e097ef2fdc174501594de20b45395013943620b45035011955e20b4551500f96a2403659b900b90622d22804c3bb1599401e5af8b8d18fa0b7a630c38302b61f0c4f48c60a00b036c2895003819632d2800cfeb15513ffe2eb8cc50fc13ff622685429ff70a8c1414d8586ba08b46c24ff9845627327fbc68d0e453fd60ad819c9fe71b6c3f14ff180d60a327f7c3cb04b20d026b4c7bb1ad13fb635084e29fd71a7c5554fe39fc62ab27f4cb6f19d134c61b786cf045a34c24e3c7c1138d34c63d38d3117321f4a7f3c24d05053f963e1815b068535e635d8d789fc71da45554fe18fbe3cbc2e58fdf8db62a7a7eec6db0fbd3f6e11882329fb31a8c54d4fd7868a226c08c4fd596860ec45524d2d960234b44894ef386ca3bca7cdc6cd0b621f527b9c7a11e9a32443e886cd0b462f82778c36516be2e3417282dd1de23e72460c8c103d523ce47982f89e530e8c1d2880f1d5b1efc74e465785a2195c6994bb989ea2ee476f81c91f12001c0924e798f0639e2730c2b107623b22728c6ed0dba2c4a6e9c15b033d1c4612a86dd0e221b0a6bec5af01c213a42a38d2293fb056c4fe4cdb998a2f5e3b985c70fb905766e7815c96cb022c5b24a0f81aa3ab24e5c4eb1af924d621c8a0e83cb011c0f24701903e272a30fc4111ba502ee06580ba892313d45eb42a18cb2398204fc5ad10321e843e889c9179639442a3896109d21e042f689cf12b214444e98987126a31641508c8b036212e401c86230c3e027c2488cda8df31be4242870082bb12dc0ae43f187e23ca271fcf731c7d2d960208b649e7f379479f4d7d8e7a35f2507c031141d07962ac81e49b931e046e44f99881a3e6a751c5511d45365e25b8d969dff1e047cc4ef990323bfa773c4b71df13b9640d8ee49da31e247684b91903e2e4272ec0391cb939ce0718e728be712dc2f94d9b8f02366a67fc4b719fd3b563c28ed493970dac4e54e6380123b9a712c4111cc5374e01c8dd29a372c2c71240a383be028a506c2d114190d7e1af8d1a9e2315247884f1b903e3c6a7d2c6ed196d3a060208e809cef20b473b4e3d8f4a38f263bc77118ed02ee15e80ba90a30b4c4284abf86d62afa5ebc77317ad3dde4198f76826b1e4c09a4ea78ed23a9a730c2d11cc122361c6888c98f7207463d4a198b82) (ReplayFast.packedGroup 6 0x393e7ac87e49c47388c72750d981e203fc6f34dbb9b762d4286bc157018501262318c89009121160708844a1ab019c0d050d18f761ef400a50c986820d0c1268153011d42f62ef800a9413123450448eb8f7623aa857c3711495424667d87cea1131ef43058814a1071efc74144a7894e1782819c46b08991ce61b28739169d3f1e53786ed0dba2b5a7dac6e50db22b5a69dc7bd0c16202a107c20f1692083c69d8aab1f5f1e1c7b8c68d168d3d9e3458afa944b415c5254a1f8dd62d22219c43315ad083e69d820f0d1e0c7450f878714493bee0fc808e9d4320ac4168b349c83002c009801512dd38ae1c287de882f002c20b4db9800626c26d8c733103e3d9a6aac7b31d4134ee1078c81861e0c345144c5b81e603a44d44c03845a2cfa5fec82516912cee2ee8efa962f173456b4ac98e06179c408488d83aa3dc23bfc68f0d46113239cc34b06c20d345378bfd1d39083e107909121aa38aa107d0911b722cfc44687370e72083c58f8aef11de2e5c8298c46841f424486a820f0efe2d442818c81215d2b1e7b48ad68d371a6c57d46838f66209c405444f889e1a0a50ec0ef1f5d28363708ad6911b42444468ac506ca2d3a446c88d041e1dfc8488b51104e0d2c5628aab06c60d841a68789149629bc74e8b2b0bae3ffc7da903f0c0a1d3c37a89fd15ad2236848877f0efa0bac50e8d17141a223255ec2d721112236562836511192876175820f21221dfc3be87c7143a28344464ab1a1060d8c1a68a30911b22345624a1d8f8e0d2c30b8a1d15920d8c1b0834d149e2cec5398abd18b626fc1008065033a056c05588b909ae2c5a53cc1b51945283616b875b0e961d743d987bf141a2b1c53c8ab08d0f172c2ef8a9e841f42443438b470f0e2aac10783091589083e8488687168e1e1c5558d1f0a5a43441078b1f01b62cdc2aa90bd0e661ce47dc888d15de34ec47388ef0b5e168447f8b8320fa35541d183df1d3a0ca40d58c029aab424459b820f163e155439c90d101b642f43438b470f0e2aac7dc888d15de23bc5c1907d020e347c096877d190211342c1853f0eca0c0a446cb4f142e0d2c1b18361069a292c5378e9d07be0b2c6b689bf0686056c56b86f514451a1e848820f163e1cdc39c8687167e40cc86c909121a2083c58f80db166e155485e8a170e6e1ccc1a5888d169e43242d68e4106b20dbc52589591d3a29bc4e783cf0cae3a0c4d4806b051a0a0c362824d0f9a36c440b8d54911b4244868820f163e036c86c8687167e285c39b87350e721a4457d90530846257c4ad8bbb16ea0b841168a6f21ae0f3c6218e9d06ae292c7e3888ca1b342441078b1f0d0e2cfc39b8739206642448688b37041e2c7c5628fb9169e1a1c59f8a170e6e1cd41b18361069a292c5378e9d21ae31a43488afb20a6108c4ad8b751f8e288a86bcc2b1691415e2e585df15ad40ce57788ef172e414c83c46df8dbe19c2107d09121aa083c715cb470f0e0c245554c818d4232026dfc697169136e634b8c809a3f2cac3c28b469a3b168c11949f596ee19aa472c8250fc1238e2ec90c6886f0f7c1658302841f42443998739161e2b9c50a8ac5166e079c1078365103e347c29690d5168e1e1c64086a115f611342ac89f501ae032421b82dd0d2e2cfc5d082290006216c42c88e311363e744ea891d10e23c9c1ff82951a3910de8488b0f15ce285459b90d11a3e14b457d89f5019203142ac8aab103e0d940f387330efa23bc5b18b83122e273c79383ff0f9e1f4414a849b0b3e168c21b8b3f1f3a3d343678899127e239468ec2ad00f2011c71549f58ab2207c1b281e70efe1ccc39c82df1a12239c4778b63008e23fc5c18917139e04e479383ff0f9e1f4468c81b1052a126c2d18ca317c2300c355832c886f13d459b812d20ae347421b89f50f761ef456b4d1fa1222cac3c290d5168d32068488b48841f4244562850321a204b439a8739169e1dcc86a8b470f0a2cac7db820f169220943508697167e36e406280d31496417468f9033185a107453786c5190136e68488b37169e43443d990d5168e1e145958503158a1dcc7db820f169220943be8a170f0e2aac84e86a115f6156422681e7025a1ce416f88ef170621b44c38139020e150c2f3860b1eb230b42cf905d0bba18840bd820d098636fa4faca17087a10dc72f876713ea194c56b84150c1636e286ad09120e9083e5a787b306960d8c1b0834d149641745378e9d0fca1bd43708ad70c1627f20ddc19b033e06ec052820ea1a70e1c1a150d18efe42445a8501d89ea157c80e50cf8026005a864c7370e724322866c5650c7d42fe3b885d3217d432e0058013002a2622864c5b906e2348a863c013001600544dc50c589861cc2861c43d086e43062468013002a105285fc6ef185942f639b87390f661efc5a78e9d0b5a0d6469150bb93523d862ed8f60a1731dcc3f090170b8e2b5a85bc717026942d665882dca167209c4188b4aa0671dcc81950b1817a0402857cb1f0efa2d1c226878516563edc302855d0a7142b62e990ab8b862b5a854c3871d39429e7998f9c9f631efc7d84a0d86ca0d345068abb18b63ec61658766859b0b347d850a5904a3812851c69f1585428634f8b1ca12f159c84b509f807e010429f509d9a96203c406860f21371c640475099889a14e284acb65011d2f6e6628bda99ab)) (q (ReplayFast.packedGroup 6 0x45c4089811514961bc459f84331d3a1eb41a68dc918f615ac32489e10462216448e89071f762234827443387321f1c145915d135201ac45c9057208a056c0798433006915ae64b89d718f50b6e8c483b1231a0b5c899830d025a14b42b58ae7142a1ce45fd8a4b0de22cfc11482310d5a186456688f5170a0b6c5af891316e63a4c0678d8a8c332bec59f8423142a2b9c58783b10a8a44cc09691911a822dcc47388ef16c62f2c5cb8917197a14541ff86190e7a1fca6a0c3b10562033c001886110b6233c44d8117010217c474981d504762f3c48b86450a1636643d4893c8d5b2cfc118822915f6108c89983b1142a2b9c5878545138223d45c288f716de244c4ee82db140a3a4c1fe83ff019e07a442c8869052e1fd46a087f085b723dc4ee88f5131e2dbc59f823104522bec2118a1515ce2c3c2a2913305b6370c65e85150b561cf427687f110b21ab449c4bfb83c2452a378c6f10732463c82b87b5223e2fea39cc56b15f614b48c483b1231a0ac42a291330f8e0c340968739167e39ec8c58acd11ea2d7c5b7902f05c2325c665834b018a3a748ca8a4aa3172bec59f8423142a2c3c2a2812d232240bc4778b63172e245c74983fd07fe0a4c0f4918aa3231f1c1a58363069a292c74e828b22ba26a407991909cf70ec415887c71cf6270452588f507322d7c1708c97018a3a748cac28b22ba46444d44739942a2c3c1d891330de2465c8ca8acd0e7240bc4778b63172e245c6fa8e9307fa0ffc525829303d20e64434918f1132167c65a8116a32f0ec44e0919591ea2d7c8178739a23e1ce28c9c4b9096e1fd28c8c1430b31463e88f87e2a31b2c7c8c4913314de2b141588545076246342be9135161e2b9c2bd85ed22e204540898b7f170a25845e58acd21e21fd4348918e96ff0d84473891316e640bc1fe80e3044a0aac1548b7ea31f19dc5a3518d8ad62bec2968361076215140968dbf161e285459f822d084640bc47388ef16c62e145cb89171cf22b3474983fd05560a4c8c5c3451136045c8b780cf0a29350630c8d40a1eb0e1c87a5189a30a0c348c3c69f1551211640e85ed0a8e21128c2c30d1555460e0f0836707fd460630c8ed70fe52a565c28bcb152a270274cce990fe545fe25f89f6a2fb3d541c187650eba13dc27c841906823d8412a800aa2d30d048b4834698c30ec4630517b83c20dac1ff5179853e19dc2634df7903a37da8a3c7730a4a1f843f284f7228d131e38589371366131c4315177970a2f2c17c8e991aad45d60f0881d0b6a44f28b9ca7106a629528b8cecf138145be27484ed022d32d60678cb4a2db2554288516b87322b925e7cbe70c461cf45e751698386059a8b3c7ad20122f043f94dfd9bfa32828b2cb3d1c5629a28b1c69314da3d548aa8016a2c31bd4258515f8ed220dc79787e10fbe172c36d8a80a2bb1ee41c380e905a6055c741834704aa09348978197033601c42e58012a26b44d4501515b94da20dc3f087df0b961b6c67c51598b96455e16981571f9a004a8aac7b9070e376c2e585df00d622e40054fe18ed220dc7f087e0a2a713b4691515180d622e28a7c0a116b9453648e8402a2972c7c546914986c60384811d02307fd451e7ac884ca28b07a41558402a2870d4c1b48e9d1a1629ba822c0f32089450604d862889fb03a427e48e38b8e238a89ec36b227944fe0708b72a27b2e4c449513b9a821fc201dc03900760bd2692c77321f634943ae87b7218614a289cc7b921d944de0188440a26b00e47678cb289fb0b4c08e84fca2672074562513185a613f2897c1bd07d537f62ef8dfca227126c33650f582b643d286ec09d2225166603590dc894f01ac0d08197006a166425350d787620eac5494bf188462fc25fbc77517ed13f627e90d6a25b01ac163512b804e085407351298f4e440a893c22d05c9449634f8a8aa2471a8457d4d79870e1f843ef8d7920ad44863ef911f8d2e213288ec0f71351440e159910296f31cfc39d8b78a22f0ffc489891517962d7c64282dca1d71dcc07a83990bba445c53e90eaa2371c0c3fa511989262d545f051178ee617741cc8a7d0fc944563dc87730ecd444e05086269bdf17ac6f75111927a240a7abcf5718714386870904ea21f1a7c59a510d8d3e2ca2885c3ff07fa027415488c0a2131a5c59f51078fca1cb44264efb83de3bea882c81d0fe21c243828cfe983319142118c190cd139463258705118e394286fc5b921bd440e7558c96a2030e6441b8e2b0dd61ed43db87e30bbe431a7e7c5cb218d38ae3b48fce977b1ee47154a3f9d3a31ec5de904e8aeb292c2ba8a3e99cf2d7c5b78ce6a1ff28ac3b48fcf149143f65958575163143ee3b887e50fc21b8c42650bd8b9642f287cc7490ea643b2875d0eb0fc143de1c387b921a60c0c1a0815b0e92096c58680150fc23cbc4264d5b801a055c6ad808ea1eb172c0cd4f6383c20dac7b14d4d8b5e03846a64fa18ee60e645ed41df83be3e820e8c1d103ba21a2879c623092616844a74e91876a3a42878c5ed1db943be37a9060807b00e401e8d3f140543b63f087e521d71bac4264c3d987a2a3c1b48a50a1d322341fe50e78bbe01b40d050e583aa188a871c7b90fbd43865fc8c969bef37dc5de8c7a9adb35b47339058908b13a442250df81c21e842a0874518fd43760d080350bbe10fa86dc75d09f6) (q (ReplayFast.packedGroup 6 0x274c4c389d5123a2a341e081e1080218a450a8afb014213145a484fda20a3dc21e0c34b0b5a224c4e48bcb0762355c2f589d3130e16643d08dd1139e256447f8a1515f629bc5258fa306fe3a7415c8c870652090412283c0886704b4493844705ae44cc55583b1111a10cc27e838311290f0671f83c1016238a2072c317224900a640e85ad1126274c4c38599139e256470e83b10f4227245e587f12326275448e8b8500763264356829701ca22143a28e5b19ee00a428844fd83c24522253c31d023a0c345628aab2266275c22384a7169e2cac80f8bf2894f2aac1d89133025a14b45a78a4b0b5a2b845f98365112a224c27e89d501e6129c48e8c9a95c304b44468bf293af0ec40f0914917e5249e80f8b4e911b0b5c61e8b4f013e223244ad133157a2d3c3d085ad0fa23a7444d89c8911b0ac416b8c3d169e16b41088a6f045a223227ec4fd1eaa26a20efc1e11bea343c489891b1796261c7b787f503be1ea414f91188af731ec2b589e1046224745dd89070af521ce3518af8823b0c7408e4739a05e08b459e411d823a2c7a30ecbe915e5186e0ad85cb2089047608e8ac48a1f085411d411d862a0472223c553188d08d6226853a823b2a3408e834b23120ec4899812d046a151c5878ae7142a2fec219861b070e29bc74e889b112908d61d89133046a0e64219cbfb149508d61a583b1046a16bc5878ae7142a29bc52583871d3a1eb444a8bcb1ede226a11ac2b106960ec442d843322e2045411a8a6e88670d2c1d88bfb14de2234525822d070e40bc74e889b11cd047608e8a8c85b7100c39c862881cb0bdc07282f8823b46241d882db22660c341588b0f15ce28545fd8a4b023a2cac2f6854709d245c40898115020e08d453786f1167e038c21988e7122625544bf850f0b3e16ac2d0844710e63a72287c5130c460314263c1cd028910ce3788b3f09d2151c2f68a1515ce2c3c8c483b122660c345c2896117962b3487887f30fea367433b87a90f560a7c74e84c70866111c57d859f08463d7a11ac5470bda28545738b0f07622dfc5c2896117962b3487887f50cee41da08ed18922660ec45fd852d023a186c5378361046a143c30e90228c37154c57d8a4b142a2b9c58782b1076244cc186812d0de210cc59f8e9d069a226c4738913205e2dcc32483fd07fe3a4c11480cf10aa07a430d88850526459a44dc34d0f5a0ac41d88b8511fe2f2c73c83291b9a1fcc05a858d15c108d650a8ae7161e0ec41b08235112b239c4898b731d26033c5bf423586c2154c50a8ae7161e0ec40968b85179639e434d8b3f045a40bc4778b63172e245c1fe83ff1d26225415582a90c36033c27687f30a2e10a476b411da31244cc1d88bfb149628545738b0f05620b6c186812d13ae29bc3788b3f023a167c2d585a1046a239c4898649088e3a74682850b019e21ce3d68e2d222215ea223c6f10f8e10cc145915d135203cc0358035087e3e948774235a1f21bc459f8a17142a2b9c58782b107621f1c1868b8511fe39e4083844710e6038c71682350f3e1eb48768e9d0e9e10cc145915d13ee26a4646904481c7038c2168c410c9121ce08386f1167e02d443984331d3a1eb46fc4873819e02b450b87c715f6108c2be895f1776341474e87b9051643b44d4874f208a32344fb444789ce1cf454a4235856221cc630411d967e29bc296913307622fec5258a1515ce2c3c1588d8b088e239c489892b12aa25fc65a8599046a23d408e8901086615ec74e4235876244cc73c8235159916662f890e48af71eb41a6904f21d2325a08ec8f713ba23d44808cb505622cfc6c58a6f07622fec5258a17142a2b9c58787c715f6108c65e8fa30a220314273873d0fe61fc42f389f7023a117c0e685991352084c145885510b23a741e0834d064e0a447dd445f880618a414b914e888f0ac459f8d8b14de14b489983b117f6292c5c28bcb1cf22b342bd898b1302260c48e8bbb16de24bc65a82350be207546e68bcf1d3a108c2198afa846b28545738b0f025a045c44b889b113221544938235042a08dc4348c97088e07a46478e9d080610cc0508afb0846117a2bdcb85159a39e45e582b1167e362c899812d1a8215ea6c5c0e3085a19245d885189a832e1473c91331c722b3453783b117f6292c50a8b0f05621f1c0568cb510b6257c1a68e9d08660a2c4d480f30b320734314914d0e730a4c8a7457b9c7214b450a8ae7161e15ec39c82371f4641e45a349d78a5a28545738b0f076244cc1b089d7167e08b481788e711de2d8c5c28bcb172e245c73c83fd07fe3a4c44a82ab0552033c2768cb51bc246024ebc52d22661974446859f21f61edc7ad918e911b0d8450a8ae7161e0ac41d8885b111a244c7498b7e911b0ac41b0885b142a2c3c1d88b85179639e45668895122a246c673898701c6223244ac3fd1d260aac1548d8d022d223650a8ae7161e38e42bd8739046e3e8c342485b819e454a39cc57b022e08d46c646ad83d2100c05086288c93038c74242db85b62fca072d19301ca144c39e916f0fe2226c14f834481cb464c0578117112e226c44a834501ca0a7c014913a85b70b6c58f4619839a43d216dc2db158915f60678e3a8af7218442d88551136045c04080791c720f043d48d9885b746348c482b105ae1514899830d07620b6c2be9135161e2b9c2bd8bfb09d2) (ReplayFast.packedGroup 6 0x2cfc2aa80db142a2b9c58782e5186a23bc4768b631706236448b8ccd027e3a44580810701320e8c1d883b31d062aac5f082cb051643dc1a08a6f135208fc364801900b609f2001c02914522c7c59b881d03ce371c74e87b90ca2167c2d78a4b070e43ec59f855501b628545738b0f06c2226c1d882b117c6043408488bd19d619241148861000621646cc88cf11e221a4493889f12262506647813e924f1ea45c28bcb05ee1fc4382823a91e31ea41d887070fe2278448e88fd1a56100a45ec3b111ce23bc5b18b851706245c17b813f08060a4c6478b5c913700a45148b1f166e20740f38dc71d3a1ee432885af14960d845378a17155626fc50f8a2285171ee41c390ed0ea21f1c1458e831ade434c4d4815b00161bd465b4651805228a459b8b1f0aaa207406d81e7142a19446738915114226047488b01080a333431183b110b73cfc2f688990f2f0464348c2b710b519460148a29163e2cdc40e81e71b8e3a743dc8555142e28541a5836306c2292c5378651167e1e5c348895512be25645c2891d1306188c2f38895137e2aac1d882db159922563dc80651172288c82b86f521da2b5c3a789fc8d2308c4114802914522cdc40e81e71b8e3a743dc855501b628545738b0f1b86400c8028e470a3232f442c885509ce1cf43a08b2b083a10a43318afb10ee24e4352905721f21a4455583b117c62f9c08385e713fa150c29e8ad708d201c48b0469195f6285c4df869101222d1c0258a990e0a04fc11f8b830d651e5e1b18a4b06c229bc3288b3f005228a459b8b1f0aaa207406d81e7142a2c3c3cb895512be25645e5891d177621c44c18ceb05c2333409f85990c52188c39f82b7013617b408c88991b5a223622f87f08f2f155440e80db03ce2c3c8028e470a3232f467484e70e7a2cac2168afb11ce23bc5e58b83130e333409f85990c52188c083809b0bce1e5c5a38709174d1b7e3248215052633b216dc5991c3e0b6a33ac411081a2b4465d8a20892b125488946518f8e0d3474e828b0f720d2c83291550bbe172c8ab89a88c3300e44ff907d13c915ee749857a805300a4661457ba0723bf22bacba10d9e3f0a2b9c0cf1d1e15f22b5cc01205d156e7158b4c898f1b3c77244bf8f42206c1d88b85179610d44e0852f1aad129e8878b36888f3624643443390361e84158854106ca0ec4728843511ce244c4e4902f16e610cc17e8893004e033c2d385b70466337410a894111fa2b3221ac2b107622e145e58ba9159a19d43f8443387620ffc88581a503522f0473c40298052443c0148b3687831da41c387e10782405c7e744018ca21b7a1e0c7690f8e2cd47bf8fdc823b428c56240298052428c08e41df8ee613dc769411d80522b1208bc8611179014e3708385022d00a618a831d00a600a4186884b03be2a3440e8503025a2aac1d88ae7142a2d3c82a8b2b22ea31644f08bbb11fa047481741df951a00a427a852d061a014c42581df103a04b455583b105620f045a78a170f4245d452580f508022e1444d917718c239e474e87590e921d4c0838525189e07e40c88183187110063d08a1515ce2c3c15883b1103a239c48989c91dea326474883ff0eee07a477c8b3f159a0a4c7b943c1909641520efca8d0ac6151440e8503025a2aac1d882b1226a41545738b4f21fa45d462c917113c2044c5dd88fd205e0b7c8958acc80a70c74029411784aa0a12029c315151a0c7402941158d3e292204fc77f0ee613d43c686a31d122f3434c81c9097e120c2e38e691db1014e40e8029230a0ec40ef809f0782045c5878ae7142a2cac2f6854d15f610040f08df71bea343c4898915170a2f2c45a8b5f1cf23dbc3fa8113022a1ea43d5829f222e2dcc10a80dd10aa216444288ad127205442d9805302ed10063e385031496417407a8b3b21d629f48a3843514de0e1c59f8e9d045a15aa08bc3c1013e077c8c283b1005220740968c5d15ce285450b8a4b03c237d46878913122a2e145af8e79020e13d429687730a0640bc5b98215018a033406e852510aa171c44b896d022e156c0d1845122fd04765668e79023a2dca1e0c09f03be461415883b1103a00a41e09135161e2b9c59585ed22e20454083840103c237d46878913123625845e589871ede3bfc3fa8b550c4e1ea48bc44018f8e20742818a4b20ba03d453e9147070e3a7463d89e1123a131c1ff43c187621dcc40e812d0a5a13d462e8ae7142a292c0f08d0f103a0ec46fa8913170a39e448d8987122a2d7c8178b73042a009c06280cd10aa149444b859f0b32045a04fc09f0051077e09680290a0646142a28563013e20741d882b1226a2c3c57390fd0ae62bec0ef857522e2044c1e0838707323a745378c7b0ad608ac11289e101ce23c20efc81d076245c408a85ed03bd0f068c2881d0762151401485030ac6027c87e9171022617b45738b0f056244d43b987c70aea417407a8d2516922cfc1e0857b1d390f063e387b920b21f941168f590c32445a08ec0af2255027e3b987c70a060d2c1b18361069a417453791391d3900a6014831d163d00a618e84a7023a0c345628447188a44cc0968433169e16b41a5889313a6261c2cc87a113922f2c6e889d5123a2aac1d887f10782098401481e1080218a414b8a15229d00a61a5809f00510f061a585ad112627245e587a10762355c4e789591c3a))))) (q (q (q (ReplayFast.packedGroup 6 0x9c452585af144203540f38555103a0b6c4f089db13be21c45b78987027e275c28c42db84e2292c2d78a2101aa28545738b0f03ce155440e82db122a245c48d8b6f1146261c28c813f1bde1664314809b1bd213f216dc271149616bc51080d5142a2c3c0f38555103a2bcc20182db131626044388b6f027e323c6788be70fe217c414b8b5c85b7292c2aa81e70b5e20742cc8db71d3a0b1450a8b0f0eea117c16d87f1060a1cfc5e78aab1d16255227ec45b167509c61388b4885832b7c833905684e32884579877504e2167c20f8a6f0582278448e8b01069e3a743dc8ee085832bcc138859f083e1bc45378697167e2b9c58785a10b56288440e81e7142a05ac2aa8775005213f457d87f31ede1fc42f385f1165624244898915122e246c47f88d71146261c4a4807b0556261474e834f132a1a9c6cc8939126e227432282c11c9a0ae415f811910b20364666499584fe09e40278093048a090c703813e9213179c40e8b01228a0d3c5aa89091d391bc63ba879f0f5a3cbc3f28e9d1eb20b140ad8f83068e0ba418282a301f20fac897808900ea186227eca6f0b3e1a5c59f8a17103a079c2aa877508a2108c2c184fd0fe63dbc2f38b2b21b627dc378891716020d3c74e89858f7224265708e4e8de3041c2cf88a3027203140dd8305178d13f634b8b3f0eea1e7c39d873d0f5a1f9474e86c5058a19ac4ca8b971c860ba220fc77521da3e948364375884636aa138ca21103a079c50a855515e609c44f089db13be24745b789871602100c3118629224617b45958ae70bce1dd4378890914dd09c6138912284e70b141744271944220740f38a150aaa2bcc3ba8375131626044c2891d16de2c0420186f114de09c41399145069e3a741628bcf17ce2fa4262841f111d0dd640e8a2103ce28542aa8af30eea000c31186291f4613145738375122a2dbc5f48e9d0f5a13f25f4cae70eea0b1427e8bcf8e7a144c5bfc0c505d11bc63ba86f10dd62cfc1468cbd00d6031416382e886eb20740f386230bda2cac5738629098a179c8c9816b0f8e2c04201837512130d3c1548e9d1b2e1ee457086a51e5e2b5a3d5cdf116b90dd640e859908be1fc43d687a90f560dd4484893e92932bec573881d1292179c2f68b2b21b62d543f290ed1eb229bc570859d1d3a051c3d6834f06561fc4122829b19fd2d56573879f220a1a2c5a349499bca189c3f984cb0f5243cc4a44b3b899625244a3894f10de1ea47134af395e6000c8924af380062a324ebc02113ad2b862e59068906f1da441b8dfd22bd28860148a099f1e28a24ffc275192927963dc8e9a8ddf1bbc3f249d78aaa1464314813f013637a422d84cb009626fe43d894c93071a7c562496d8f72314a16cc8ab1109000e08e800305b242824a0cf2b207523c61148231117b08cc4e680c91d910b6600182d9221d216e2dc913c85b30b64001885b1f7239ba44dc4ed1751216e0148f8e85b3000c16c90a0908b04448b842d985b2443c0014797a02e1b7a1e0c7c71efe1ee41e0465195de3fe465446198b963fd216cc0030052207444d80db0aaa079c6e38e9b0f720b641d883b50ca20d2c1c28387108a24544508981080a1864666813f1bca02646d688990f2e0452422c55501b62d7c6738ca90b3e16bc5248a2b106e38141168a448ca30b641da83b10006226c40e81e71b8e3a6c3dc855501b600a43288845117a339c48a88a11302101430c8ccd10b6188a45ec7690b3e16bc82f87e0908b1ee418788bc8f2f21142d787968ca30b641d883a30006226c40e81e71b8e3a6c3dc836306c243fc3dc8651117b3f8455446518f721da4165865121a629b40ad88371e5e3f744a946df9aba178a328c7690f7222547aa878f059635bc869815b14110b6644d80290ca20d2c16c465183ce155406d881d07fe3b244898915122e1cfc3a282b1056a0adc5e58b5f16de228c7b787f3197632a433a8619199a17c40158c9285b3000c44d881d03ce371c74d87b906c60d8487f83610006226c40e81e71b8e3a6c3dc855501b622f47158ae3161625b48b282d913c224745dd887111fa100c666813f191e0c3c55482b105ee1b7c67542d983ce155406d881d11e20b6448a88a112810b66478807b103a079c6e38e9b0f720d8445e896d22ca38ac5858ae31422155406d8b6f0ca2370c16c822904620c3c5548be30212216443088551196260c4898927137d260e03d81e70aaa2074647813f113e228c49389831b321ab2478c81d03ce371c74d87b9117a38ac5858a1106c2036c478891511ea22842018ccd061e2aa4158810d05ee0a4c5ae48f1903a079c6e38e9b0f720d8445e896d22ca38ac5858ae31422155406d8b6f0ca2370c16c822904620c3c5548be3021233b442c886111e226fe49c8d99085310a428c496d8ed21ee444a916322b2376a328cb5f103a1944170859f0e7e32148308f6f0bce204c8348b28917b0d8440e81e71b8e3a6c3dc876922b5226e0148f8f000522562ef86f50fc919465af8fe880072c7c0018029166e28a47dc8b4e851713a45d44003805228a459b8b1f03ce036c40e8dc71d3a1ee4328859f0b5e16ac2d08a4b070e43ec59f8003113608b4537828b1cc22aaa145c3870f722cdc40e81e7142e0a2c4df83a3112a0ffc76485e712262f2c642489b966e20740f38dc71d3a1ee4525838721f6) (ReplayFast.packedGroup 6 0x16dc36687cc8a13155c15883b101b6206c3d083651a422dcc75988e711de04c45c28bcb086a24cc56687f10a1219dc231457d8d32266c34f857c90e715245b98bb1197d15f667b88730ce6107c2be80e513ca1144211844d1a8239d44b1830f15523c44594878d0ace108c73a88f501b62dcc73c88ef020e2e5c29f84e720a533a663d8a4092af155c0ec80d512ae32fa62ec6b70cb515f634f857c911b0ec44468b728fef0d9440d8c25045a1fdc4ea496587621e8440d8965122624545c28bcb171a350c17a87f11e9a16dc62e496587621e8440d8c9907fe2f044b2423b8d9e08ec0e98ee494e30c3c55447f797760b922beca71062e2d2c59e8a8b1a8233dc322836515c62c2c50886a319d22be42ab84231c7a2a543fb857d11da2d8c5ba89cf19a23efc84086689a830c74513440383a6100a695c2b115dd33fe2a48cbe99ef1a3c5a24ce9913a21ca65bc8fd183532d62e986f50fc5323e37a8a9e991b175c1cc87e293cb0d344f288390ed20d2c1b18361210932162e1897098f7175c4b64a9586ca206c4af89591776273c5778ca919223df47a682b5056e3f6a4b2c1e316b9223654a88e6897312d425c84b71b3508ee08883b10f42206c8158f7d17820aac4e48869170a233460d82f5057608ea353c3b10f42206c788896b12c6259448e8b8d13ba0ff41ff8c911126355c3f88709013a1a9c446432b90b2215c469832b0536383a630c5b717c1317614f893698b3076406a88a70f51314e0e98e14989f0c9c10c823a98732d640ce499f9eaa06840cd806b02ae267a5ffc157177e066a5f3c02b13992efe2e285d5175b455c3e08012914f229c09c485b83b2216a59dc00b132f17540d0402d80aa08bc022802d132d29c640d8b4a84d3108c3228901131e09a41934a1f9eb22b5c4ebc5d30fb926566e085d30b862b5c7ac8ebe924f108c32289e113b6241c4c78c8704d333441348668913b3df436789cf13223342446c5b70be51f663e789cf1322334459f47a986d62eb2383c5b7129d16862748549209513fe2d387d088d3163c2768150883f01cc59b8073221d100e0f1888484e3244c5c288ff1c461c820ddc15703763e7c06180710eba13fc8ab40738fd20fbc281800300e62a341f787e90a06000c039912484d74494546407388d230e418b8bff169e265413880730fd20fbc2348c39062e2ffc5a7877505d20b143af82af060a20740f38a150aaa2b9c1638aab1d3a00643d689d71676292c2018a6f04d60d3c489891b170a23fc4c382f905ee0ca46f782150212215a201c2c121da01ac3ec828c80e711a461c831717fe2d3c039888d072e3a744eb8a4a80e701cc06287e907de09c42348c39062e2ffc5a78775103a079c50a855515ce2c3c5258c2704260c145558bbf1656107c537826b1226245c2018bcb1146167c2d085ab027204fc084801f10aa216446589390f521fcc3f885e70e0e2d24493898509fb0ae474e44038aaa079c40e84fc84d7079c40e8b0104d6100a20fc77505822134375841f03260a32039cbff18720fbc3f4802908d20c5c4eb889d02d6140c5a787751d3a29bc3dc90ed143e0c1481e828d050a040c2578073049a02fc04483eb1f0526561ca839714de2274525488d87020df41bf8a71113a2932425c69f142117c64c38de488d30fbc3f48503000611a42f88a8c8d5b1a7c81245f18fd20fbc2818003224a11a62d687a10f8e20741f787e90a062ffc0f38555062e212c50a8c3922ea2e444468be706960d4c2f385ed060a3a745558b2b058a2fec17487490e9e2d242f889950d5a323c4bf898b13022f2c4388b8d0fe204f43e68703020e1b1434687310a8614f4234844c8be31e8440e8be70bda2cac2f884b70bce1fa43e383ef109600a45a4899508062d745e081070a7a1a842c14995923636544ca4c41984e292a61cc3b1186b0c5c16d4bff8fd20fbc014831714512fee537859914952fa63469050979f00e47eb42718fd20fbc281800301ca09c25e0c293052e3c4a5dfc5ed1f6626f45aacbbf19092cee7048bc11b9916667aa8c2684e300a4001827110962a342cc83b105b52bce45a88a08b331664514888d169d166640e8a290aaa079c50a8b4f0f4216b45c8913d06960d4c5378e9d149616644bf898117962e343f887cd0e061b145a48cb70e62288c7f6459994de20742d687a117ce12dc31484c3169226542cc89db171a1f343628731050a09541268ff6932b1e84489891517962e346b0488d8f420da45c84599903a1664446427184e2443c4ca4a21895e0a32377c5df0ddd26561388b36929337cc678427195e628841388949132a035434f86a30d1e2be45a28699167a2ffc66449d78b5e03541d581e70aaa207427e8cd2932b0e5c08a494995e609c4510839714960e545378ab9113b16bc06a81e70aaa20748c184fd913a13f2378c6a3159513f648d898703ce155440e86f109f909c6138831715e5242634f8a6c913b245c48d88a3130e450409f46f1903a17c42cc8be713022dbc67844fd8aaa18a46f78913122a245c5e58b6f114615546f69193027e14646f4840d09f9117e00d805a84e309c41d88af305b70c14555427184e2292c2d78a2101aa28545738b0f03ce155440e82db06ce460c4898915122e246c5e588b516de228c4c3817b0a3204fc6f785990c52126402884fc85b7)) (q (ReplayFast.packedGroup 6 0x83c3f483ef005215c42918aab169206cc1168a6f169e0d9450b8439025622a4143412b800e15c412a824d00162eac0b08c9d02560512454c6c50e5a1cbc77281cd0c811fae59f85250a4e22a42e085cd09561b1456b8255050d077615887a106ca206c1078435136e231c4738913013a2dcc0b883fe81d703ac88e41b39dfe07746228eff1c9a2a346408aab05620ec451481eb041e1fa41f780290366173c2b887731692366c78989950fda03d4817875d0f721f5c47385211d3a0e6c47f84ab190e08fc14346f38fea1ee42e785710ee62ebc3f589a91b3626543fa80f507361ed43db86f315ad1fd641e8e048fd710f43f547ed8b9e20f46178b6909ee3d6214fceff188906ce7268eff151a2d3c1b2820f0fd20fbc51480290c2e2c3c50a865503660c34555902f16be02720d9c1b303bb3bfc6df41b38caa3bfc5a787a11c9a2a341b2881b041e2c3c50a8ae7167e320455582b1205e08444738b630b5216ec5c28bcb122e273c4dd8e791aae1fc41ff8f4d053e06cc0ee8be08fd703dc29146559dfe28a41d89184834b1d5c7a0409d86ca206c107891511ea276c64c83ff1376027414981a483d73bfc6df81ea8c931fb433c41eb9dfe2d240f58f7088c31e841b2881b041e0ec4158902f0422239c5b185a70b6e2e145e58917139e26ec3f88c991e9a0a4c49b4459907a19541c28cb5086742ac3f141eb9dfe2cfc5a48433169e320455586a10fd23bfc7268a8d1452083c58f8b490ce6191479083ef00523c4c41e8afb089a108c324856b165608b453786eb03d611644738b7301c2323452544599dfe2c7c5a486eb1c9a2a3410787e907de28a40148f1305620ec441e8b8513322f2c4dd8e79020e14ec2f387eb0cf21fe439e87ad08b23a74070903f149511665b9846111de2e5c22c85148fd714ec2ff883d0e061fac3988ba909aa18b42738ad70a7e1ed43a487dc88c31bac1078b7311de24cc5cb84610cee1fe439e87ad0a2e3a742cf83850fc5118633c84610e0643120f5ceff1c9a2a341168a6f045208c410787e907de28a40148b1f16923c4c1d88617142a2b9c3fa88e712262dcc06783fd07fe038442c809d11862384798808103d51fd637583b11c9a3bfc546820f0fd20fbc5148029107a2e145e58e79020e14ec2f387f30fea1eb43818e9d0e620e1431687e29e43083c1f780291e262c7c2bc856915f619245954f13907a0d341b083631d3a29bc52586eb207d1926211883d0ad621cc11680e114de292c3758c8c88673bfc58f8b4919022aac3508e4d1dfe2a3410787e907de28a40148617161e2b9c50a843309d22cac2b484ed09d6139c15883b10f420d9440d8b3f0c8a285c57d917708461f6444e88e70ad61b1c324907e9e23430c2904bf997f240ba77fc31d1f1d3be627a84910f1a1dfc76f4e4d862e3be26cdc1df0b9e20f47ac8a7d16d106ee0dd85db0b922eb260bc78f1b35233624d8e4c83a31a8457a416d8572321c1948241048609140a58149029a21941fd81dd03a205b45f088cd10b21b44627822f04fe236447c48658572321c12182411226245c5c28c4f1196233c42a808701be0154117842d182e219277cc31514513bc615c8b8511fe2f2c8048c870fe20a7c3578c4f0e1623444d94bff8b8a2b5a3ccc6cd0cc90fae3cc83028397285c16981571d060d1c151825516b20fac0ce8bff039601c47a88ad69daf06ac05a8bce889315942244ed38442196a75fca6f17f6342a479c8f31b113ace2b2844c98b717fc57048c1801600546f341a9824244c20d2c8c1034a06a439f82f89337316c4cd4c4f85721eb462790089d2310ac28c4e8f81c20d8c5b9459189d61642745c387070a28aa4a0c2a912813a2640f8ef0805b03440164e61903239826a6c20f22511e061b78f448eef1e0c3c0445f806e117a2a3c5471a991bce3bb86f292830da44a04e7b9bfa3c82566c3831599265e1c189969cd31e247e8402d884e00b221ac20f086926161c389849bcb37948794d2f8b4634ba730c3711ec9394610791029af31ee46bc4e4f903e40b2721c81b206930be3b98c2e9a1f083c687499f8706267a42dc81b10b51e061dd91668aeb0dbc2ba409f8ac2027a22fc09308bd12fe3c084be9c7f0dc486f4e2d882638b271dc81f1ec5356e1c18d5a9c4f1e5484e4e1f8ef6436270ac81b2055383e1b1901a97c7083c5f14a05841e28125ffc38317fd265641e899485830e64160461b8706186a2b9c2b70ae5381e40f917a98df20646374dfd8f1241326fcc351206d37de1078fca88cb1e142324df3841e3aca5dfc383177d22561cc88948c330e1c30c45a18f0a168263cc2cb18f1264e3c28992987f0df461f4bad87062eb2472c7b311c937c63dc90d29a330dac68c4bdb8ee62f6a6f7c7951f6137a61c990469bb7206c7be46f38ca61bca4e0c20f138126ee10789ba91c7173c47144018ee210026ecc827217d37263c990889a771e4c69d4d558f16355221bc795086d23ae3c888ea9b3b1da480c44ab895644da6cdc799168d1bbe3b886ee819f033c6cac2b705bd363601f8123011d135e26b80aa9b13076406a81389ac315f45a44d418e96432265fcdd91bae3772566cf550b8a17545df8ad7135209540358282932f3d5450b8fe506823a0c126825513522d6456b806b132d252639e89489337068403589a88f9b) (ReplayFast.packedGroup 6 0x104406981d906ca077468843db86ca206c59f8b4900522b9c50a8b0f119a29bc3d085570846348406d8e3f0fb239d471e85b714961b1c45083dd1dd6073463a424b83660c145468b4f15f641dc0148ae7142a2c3c125843514960d9440d8a170c8a2d2408d8a6f07060f745ac83db1f4a230a1eeca17117a230c1ee83db011e24ce27080650155230e1c182cb1ade3f9456b48bd87063e9221ac3651036230c3e2411b845a046a125c02915ce28545878b2b117a2c7c2a882cb142e04b41d188cd14de10d45a383eb020e03041258a4b070617446b78fe5067e2b5c12680711871092e1b281d901a604e44508b5f04960b9221ac02915ce285458788cd14de0e8c1658617169210d452583831ade3f947d28ad68c9326a40778f9e886b110c32288bd0aa20d940ec80d30c9201140ee8229086923361d983b506ca206c6ed822d13aa125448e8bbb080a3bcc62948bd8aa20d9440d842309d232ec71e8a9483972efc0e548a986fe2e92453ca6f03b23d3c525488d8762206c1b28e7a908b034c4538c6e85fb206c3f782b3041e1e844898dcf05f90a7e14f8af7053e153c57a47ef83b2034c6da42fd85660eac1b2820f0f42206c489891511fe2f2c5af8b8d0652355c5ca82fd184206bc2c680c9119919560888b8512c219520d9c6990365185610788448be70ec45fc8b00836706cc73745f181a6281225cc1d901a60d8c8114415882a14920d9c09d036600a4096830f0af912566ed82ab13aa21a45dd8ef28823092c48a88a1080a04dc150c04716b9092e1148231045a0d9440d87ee836703941b2881b00521fa40d98add160e2c9418788a88367039404e8029061e06cc1258af515362bdc1d882a084971e841b2881b041e0a7c2f8824b092a1044446449595aa22f44ce424b841e0a7c2f887a106ca206c1d883b507662a5c4f88aa11546079c2f68bd10b62168c1258231045226e2125c9371266092a0d9c3651036185c0d98af115962bd454d83b11cf506ce3d0881b041e06cc11682310452125488684110972374454e89e1056232da208c41108262a5c1588e688973185c1b2881b1cf6461a24ac56f0eda0e8c1d890d7153a2a5c4f889f31542294c30a8a2f03b2034c83884358aa20d9432284430be6011c32441b38c2e1e841b2881b041e27343e281b30aa212e48c382b11cf640bc6e788e68367185c3d083651036140c5508b0315aa2ca4158902f0d12084447388ed164e10d45ba8495036527361d89186917b08a4118822d0f420d9440d820f15aa280c5918b011a5a24542f58b8d05fa3e747a688bc8be31e8440d8dd1160a277c0f385f0937326e47a686c713aa274c6568bbb130e437477749b992720d9477589cd10b2011c0648d08933b1e841b28a0316463a2448a8b008973083c6e88b03097227843a28ee8926f078c3d0881b1d1217b42648c1c9267110c3d083651036083c0f38e890bda267469789810926189c38284c91dd5230e1148231045a0d9440d81d901a60ffc48a87ef96be2e3416f82fd1e9a3c1415b82328c93083c09f8d09113e1d144b089990c9214c22f9c3b31cba36b44e68d0684970ecc1da87a106ca206c1078dad010e3bcc4d888e716c62f2c4e782fd1e9a1b3438585f30fdd077640d83650c8a046c1d983b50f4201140238b5d1b5a383c77981dd049632c2454caa51faa0a8473d488d854239ec55142a186ca083c1504615a2fa18523f5c0ef01f626e23e2c1d901a630cc1ff478d97962e143d68e990e411bce25585228cab3c5460d46159eaa16f62e88bdf082b148401980ef082915f63bf8336897f1e8425f44c789ea427c2e88bdf1db200cc07784150882397c7aa87c4897f17b471d43378eda15843c68bb8854317b4696429f8ab21544591424b8d9a06ca0f5c4d50dda382a0eec20f1de6273475541b38e8a42d410886c70b1216f20b8c369098d027634f809c82371b3c7a3409da0de15f458e40298fd20fbc7268eff151a28a4107802903d606cc5a4809d02e21a8408d41718b9e1bca08dc5711b3603ac07b883d0b9e1dcc50b8a8d167e1fb4116875d0f6a1edc537852115ae304c095824b1755027614f8eff16921a5c77f8b4f0f4239345468365103606cc514820f0fd20fbc01481eb0ae2140c30b8a17161e28545738b3f02363a741d58c81155602745c28bcb1de21c846ab84bf020e179c5958fb713ed027615983ab045208c43d083651036083c473891313922e541ff82fd0fa219840b8809d01ce051605988c682373bfc08d8145168d05862e08b16828b3bfc83a411b9dfe39345148a8d041e1fa41f7802903d606cc59f822d14de0c345558655169e185c5878a150c8a0774273811b00120944095814505423f020a2ceff1c9a2d3c3d08a8d06ca206c514820f0fd20fbc01481eb0ae2148c29080c50e922dcc44688e7097e2caa095c4ab088212a4143411b9c9a3bfc5468a15161e083c3f483ef145200a430b8b4f0caa07ac0d98b3f045a29bc5a4830d155619140ee84e70ce61e841b2881b0ae203ac3f5874d0ea21d243a5811b0b3e17042e6889315ae272436e825519fa1b0a08dceff145207ac075844d1c9a2a3410787e907de00a40d98b3f045a29bc5a4830d0ae2285c29184ab025626a4220811b09061354254828d050e0cdc12689e717561852095c1eb1dfe28a40758e4d151a))) (q (q (ReplayFast.packedGroup 6 0x29bc11690e1192e074c0f188e711da2d8c47f8bcb16ea245c19387f107fa09141208267010e3254498443389d233546ea42fd813a2cfc14f8a8d1656046c17e8b1f0ee6027c08d87b90052027457d855106960e141c38a6f149608b40ec80d305ca23bc4768b8316ea04e40888aab05962d2441e8b690d8a3d6464a84f7182e4454321866685fb00a404e8afb023613a45a49053107a3c4c4af8bbb195208b453786eb070a32d40298432853f027457d8029165615443f48dbb053e2cdc2f6881d00520c1455583b102223b3c60d8b551da10a7e08d8775013a2bec0148b2b0aa22c3c50a8ae7053e3a741d587ad05fa173c21a883d132a0f741a5839714de292c0ec830515560ae40888cf518360aa415588f711f6240c5c18c87065204f409c8243029202c473f4435813a2d2217ec11b0eea027459f8afb00522cac58f8b49132a0e5c525895702220b6a14fc11b0eea02741c0809f932a2d2204ec11b005204b43f4809d053e027c2b0830f1df10a7e34c831705fa00a421a829e876b2c8c5988aa32202306c53388f5045a2d7c817429f8d3e0ed414f830f15522ca459a8615151510d618b809d05fa046c014830f0d1e10d474e869f08c110d634f843488c31eb45948b3d15162aa45a2811113ca0ac43228a051cd203142738612886b0c3c41c876918f62aa457c8b29151629242a881110869111e6cb8f9908b910d60ec80d317c510463ae87b50f6e3c421eec39515c90f6e0698ce0876b207459a42fd8d3e0bf2195c5ed01a63384172804511de23b45c1898716ea04e424985a50c4e042c716845b0cd10bf61d88a70852f38ac5454271859637c406083028477150c5e3859c83bb00a458083ff166e0764525855d1e1906ce16288a881ff03fc07889a88237046c0d98dbe83531f540b8c6d30d9624fa0aec5a709d631fa08dc1b3169e2c3c50a8ae700522cfc08d8b3703ce06a455583b10f0605c48ba841f14962c7c0ae8a8d0ef603f40e58e9d228608ec2f58d2c82bb1e0c1d881e70f42206c1b282b107fe17cc7728d2d1d92244c11886cd0d8e03240ae41cb8ef63afa0d4c1b3169e2cfc5878a1515ce00a413880290366046c59b81e7169e2cfc3d0881b161e285457381a9060a2a34107836507b60ffc69689150bd62e347448f9d1e9a23c464841a9859600a40d98afb02362cdc2ac81e7167e2d3c5878a1515ce1fa41f783a303960c14546820f00060d9446684f514de07745258f55118601c450e81a91f1626a20eec79b1cc221142f381070a860fac22641cb874600a40d98afb02362cdc2ac8b4f167e2c3c50a8ae7025a1fa45958dbb0b0212fc182841f14962a3458f88cd14de230c097cf550bb601c47b08648823706cc59f8b4f1036285c5878a1515ce00a430b811b1d3a0eac0e58b1f03ba2a343bd829715561e0c15c82fd18362cac7db855d0f1a04ba17ec35307561e8440d88f5170a23dc4808b8d122627741948f4d1922224c6db8d570b1a41ea14bc1b300522b9c50a8b0f169e2cfc08d82719d3a0774125c305151907761a983ab0f42206c10782fd05660f6c8278cd707fa078c5ae82970522111c3f841cb83662d3c1a983ab0f42206c57d8b0f142a2b9c0148557084638d471e824b15561e0c0e5823b03a6078c0ee8e4319321b34363891317c22f2c3848ef083bb1e0c1a983ab0f42206c0ee8ef1139230943e68f4d16ba217414989790bee1dda11dc2b906a60eac3d0881b1dca0ffc366827083971e0c2ab881b06a6108c71e8e350756044435381cb0476335c4b2424b83662bec2118b4f06a60eac3d0881b161e28545738029060a2a3410782fd07b6371c73a8cd707fa078c4ed87aa83bb1e8440d8645113a2d743848bc91e71072e27487a11226245447f8bcb16de2e3471b8d570fe2302c61285f501960364195412f9e1a244c6db8a4a8237185c0d98b4f167e1e8440d8afb142e2c3c50a8ae70052046c55583b10f06072c5468365111a0ac459581dd163e3edc2ae917711ce244c8178b7307fe0ff41188229025e074c0f18bc11ddd077644683650f060ec440d8557084614246f980db08c239d42b98e3d021a08c411489db10aa2a546ab89751bbd072e0148aab0c2e2d3c59f82c503ba29bc1be81cb163e1dec4538ebf05d20dac07f80f11dca26a43628c3e839729bc1be82c515560ec40148b4f0fd20fbc42d8a4b1d7e2fec7aa874b132e072c56689a91bd201ac6bb41dd858a1e0c1d880290f42206c5878a1506d2376c0b88e15139207640e981e305522f2c5258087068a355c3f8837f136225e40ee823b0e1611f42fb41dd903622745d28b1e823706cc59f8b4f15f6285c5878a1515ce00a43f48305151a092c3cd81dd086a292c08d8b47076a2c7c2ae85d107b629bc1c18f55098e1d2c64187e716b228740d043db86ca206c6ed822d1c2a27541548495123a074c1ff43b580522b9c50a8b0f169e10d4525820f1036036c6b083b50fee29ba08dc02915ce28545878435149614b41b2881b142e191408d8b4914de0e0c7aa83b5163e3edc2ae85bd07ba1d2c3f38b58876b0d942118e75122a326c1ee41dd836641dc0d9802915ce28545878b4f167e0c1454688cd14de0e8c125879b0a5a185c57d8673089a0f6c58f8fb70aba14fc083812103ba292c7aa90bb118507761b2881b119a0ecc1da81d901a6) (ReplayFast.packedGroup 6 0x20f42ab807303ba292c6c4816d020e29bc37587e308b2113429f862b0a85077641e903f18b63d620c6c029013a0234546820f15f62854573811b07de0d2c0ee8e9d07561eb4159818d166e079c40e85591602244c48b88ff1796228c1948c871b9a1fc43f98f6b0d5e0a6c2f581a5053e29bc5748399042e1f14525429f84c2090c1cd816b10ad069606480b50271063603981a502361dcc04e85cf0aba0634208829e831b046c0d280730922031427a85cf0ee61574290809d011a2a340ee8e9d05661eb41d5834b0052083c09683ef167e3d7421a84a11692205c16f86371cca239c2f38607031a082c5e587f907361c0c6ac41dd813a36fc0ee429f8fea2d220eec09d011a2a34014811b070e292c06981d9070a29bc3dc81a5069601cc2968afb161e2cfc11682e5169223bc4768b63170621b45ba891703ba2cdc40e85590be62c04707813915560e8c1d982ab020e0b2c1f58ed7168e27fc0b941dd8aba1fb20d2c34b005202740468a8d041e2bec5878a1502361fa41f78b1f0006155c06d8b49034a3a741d587ad0566375447388ef11da2d8c47f8b9716ea245c194832703ba29bc1cc8a4b03b2052468483fb008e09ce1488b5c83bb3a7430b8a8d163e2bec5878ae70f8e0984122839b02d6442406d8557045a108c82985190e8213ac33586d112e5069604e811b011a2a3458f8b4906962bec014838514de44240b6c0db0aae08b421182e511de23b45cb8b75198d0236039809d15f6285c50a8ae7023600a43f483ef011a2cdc0f3881d0ab2069417e84f5060a2aac1d8878302da2cfc14f81dd1d3a1eb415c83511b6e244c48d8b8511fe2f2c3c6898720120c9c19487f30fe20a640a385e70d5e365c25e86291eb6167c5fb851d18ed07763ba87b9058a43ec1748e670a3e10020b6c09d034a0bf41828aab0a06023459b811b0eea2bec5878a1515ce1f1c01487e907de09cc74e81dd14de05b4525905d174a1d7c876416d8f060ec42ac881d03ce0d446db8913122e246c49789870b4a05b20eec2731d3a1eb404e82fd060a2aac3c183b100e613d40468b37103a046c3ba8afb161e28545738029069e07744898917179624bc3f985eb02d909ce17e81a5011a046c3ba809d0fd20fbc3dc8273083e29bc195c32b21d909ce52580fd04e5107e04e81a505fa0b1408d830515560ec40148afb011a2cdc2ac881d03ce1dd40398a172306245c48d88a3130e2d2420f859f0c46179c17484f5018a146c7878138883f046c3dc81a50eea3b8217ec08d013a2c7c17e841e853f140c3e38a4b20ba0a7a223c9851099069604e8dbf03490efe5e781190482225c19382bf10a9069604e811b072e292c1ca8a6f07023a7455c834b00522bec0468b370ab220740f38b0f142a2b9c59f91831226245c48d892f130e16941828aab0f0605b63d68bcb103a1fc43f98b850ab23bc480487210e1219dc38282370212111a046c11b0eea027404f809d16921a5c04e81a51692205c014811b072e1dd4039812d0fd20fbc04685cf09ea15747ae8521090a13542548c3101163fdc398408d813a00a457d811b15720e0474e839514de0e5c52581d9167e06945a488170f5a0d2c0398b0f142a2b9c09683ef163e155c21180d502da0aa415582fd011a167c28c895512be23fc45d8b81057e31ca17ec78305b505b606a84230aae07643d683fb1226245448b88ff16de228c28a8d89027e1d14022832904d20c9c0a4816d0486187a046cb3f163e108c1c08e9d0f5a0e5c525839514de2ae41a58775011a1f743628f5909f617fc2ce8147060a2aac15c8329120624144ac899110da14540b9874104da19aa046c3811d3a1eb41ca8a6f072e2ae41a587e90f6a1edc3eb8ad709aa1cc43468703168e1c8c045808d041618f42f387f9060a249c15c8aaa834b069404e811b072e292c1ca8a6f07023a7455c834b0eea01cc0148cd312262f2c17e85cf09ea15747ae8521094212a45a4883d0c6e179c88d873085fb00a46698917114624545b78913179623fc04e8b3f03b21eb4039852d15f62c3c50a8ae7163e155c21180d51b1204fc28a80470e8a1cdc2768327065209a41df886504823b5a14fc0fd1a49069604e8dbe80e702746df809d165600a414f8a8d05fa2cdc0f3881d147e027459582fd166e17b440e802903ce1fa46dd807307de0a7c5468003167e2bec08d87c708c206941388a6f20b20cae0298e6684e30d841169116834b00a408d809d15f62cac59f829f151a0bf459b81e7103a11843f48dbb00e60fbc00187c707460ec455581a51ada29ba0d2c09d15f62cfc1d88aab05960e8c014812d02362cac14f8a8d05fa2cdc0f3881d08c21ee41a180c107d62d1c32287e91b760fbc001877300e616042a88b0f142a1f1c1b0822d0656292c82e81a504e111862a88b0f142a0d2c1c2838714de292c116832a85fb027459f829f151a00a45958afb02360bf474e8433163e1dcc04f811b013a00a457d8b2b167e0a7c54682fd1d3a10cc58f87ad07561fa46dd8b49107a1184375839916d2292c3da87b701a62b5c68284d511ce1cc44cc868d20a21c0c66f446195f62cac59f8a8d1d3a0acc1a68b0f142a29bc1168c9711ce23fc193824504863dc41168c9711da2dd43228c951ca23efc3688e24886b0acc1a687ad075600a404e8b0f142a046c3f78a4b0732)) (q (ReplayFast.packedGroup 6 0x17cc594405793a60b141d18505098e09c424a886306860d044be894d028e17ec28f817104fa155c26784450cc610ac02b888a8cc719dc66146499d42203210dc73504360bea222c8631252155c2228cc3074612544be85fb13a6051c28f8171139202ec11f89b313aa236c43889d1127e1e8c32488bf0e061c3c30a80d90cc61e1c4e4899905e219f230ac88510aa084c30a427d99860b141d1850504e20d0424a84c7139e25644ea827d0cee0364748467793920b141d1850504e20d0c0a380bb0682131c442849504c22154109861f9a6e185213ec23f110a236c43882610c3e031406c8f0b00b6084c13e8d37044e0ba430a8d148a170ebc20682950556046c2d685a70b6e184c4e489d5139e27444b0887111b60bbc2a589bd1bda3ef2177c5ad0a0a0b141d184c704e20bbc1a18147017514163df8cc285e71a7c5a842ef90c626cc44285b70b4e16b416283a304e212541a0893f02e208fc3d1850b0c3e155c28282f30c9222fc3878787127a0bbc331c13708be007c13e46498c8e192c18b868489533a8463242f3910a0e8c2548855174e193c09b82f31279187e11f8261027204fc22f827d003e33b410982271a6e317c30ac61505d238846208fc5105a203230ac7490ede403c406450b81b2142c78584a90c9e24f445f87870e1d184e1558f2b1a3617dc4a086078d3e28522fbc69f15cd17ce34f8b2a8bdb1efc284c305155d12fe28484bf0a370c145514509860a2aa225fc831026a20343ca8aa0892b2b645768ad5092a2b8a138c32106fe09c45278a49092a290a206c3a30b7a12fc48a840d052a101225fc5b901aa046c5b78c1f1c8e17ca206c3210b7a16e406a83a3023617b42aa854b098e17cc48a8405097e10344ea88bb02ea05ec27fc1ad012a328a206c11b074616f406a85ed0aaa152c2f98915080a12fc45085570f521e7c39e87a30b721f54362849101aa05ac19083a30a0604b428484ff06fa28f428d814702ea22dc4ac8517081a217449c890f10f20f1c03c81b1026e17d6010804a8be716e445a8b8d02ea1ea40a3879f147a29cc5338a65202a319225fc5bd0bda155c2dc80d50746046c28484bf13aa22ec0ba8147147a1efc57e44bf8b7a17b42ab85090b7205ac1d18503025a1ea43ea84bf0f3e1b1427f450994de1a8c52e44ff86fa28f405f903d020512fe2de87a90f461cf439d879f075e17b42a585570aaa046c2dc87d50746131c06a82c50a122d7425f8099012a0df451e817b0a360d0427f8147116622dc11f80bb1146256409b851705e2198c216821e8bdb16e406a85ed080a24545b78b8d19e21ea22f6c5eb007216e406a85ed13aa273c43888bb12b204fc0bd85190132006c24c8e708bdb17ac01c85b901aa1ea43ea8cf112be21c445d813f02f6026400d849d1ce117ae62c873d141d16f61d1811b0051169660f89811e3116464168c648a3f1e942d385908a3b04443c48ea8805300a418b8bfa843f124463e821f16d514263788ae689530aec72d8a5b15ce2bb456a84a915c5131e50a8a1b140e404c2638a02895320ac263402980520b1418b8ebf0a122d445378a4b0e96420c7aa8fe5068226a4511825513b212a456b451b8d9a13fa24bcb8d09222dbc3e887d51a8638743d1849710b9142601482c5062e3afc50b8a6f1a82292a27fc2c520862c945a1893b1662131e3df8c64897f29cc5338a6d14ca1efc24ac83118c912463d284fe88c3293c5218a49148e42dc520445994f62f82223cbe7195110fe06280db145a267c52844359c5a19a21d8cab7146229dc1d88ca914aa08b455a441f857e090c64342fd907a1ee43ef87e1202e31ec17e43b18bae0ec2208c6a1087d10063e08fcc87d702645ae43b3833e066c03880651ead0ec641e916a875745cc1b48c6a86a30acc7558b9486571edc2e187f485fb1b6c642429f9d163fcc3f186eb19f23f94515427195660dfc52041dd85ee0be411c823719d906963a1866a831b15142b288f302222caa0b6c09905522e9a0b1c3ff07fa074c0f182a9128221a44ea8bbb0ca1046e08d8003988a000a08dc6a300050276019852108624302046cc79024d01ce27c801680530dfc1be8a2a800700a404e8ae7142a2c3c57d808d151a083c0398e9d07561eb41a682b300062cdc0f3881d0ab22c044898915122e246c47f8bcb16be228c4c38329190e37343f887f31ed60694357829b0bd6365c314811b042e325a08dc85710b216cc49c4003813a046c0018773031a027a039c7e9013a0fbc014812d023601cc046818d0006058c0b68a6f0ee61ee4195416d813a00a4096811b00e602340c6800302c61ee43b987e907de05b487d85c71eb644820b6c09d011a2a341b08029025a046c039818d0006058c59b881d03ce1dcc28187c70fd20fbc59f822d0be62aac0b683a304e21f142f38a4b20ba111c65c416d89ea0b2c3cd91150f721dcc1a086c11cce441c85c41638f7213d43b985cf0aba12443f28521006612a47ae8f5b0bfe058c57081008007063404e808d151a083c0398afb023600a43f483ef163e000c2ab80db16923c4c4ca883d0e961d3c3b88b3f084605b474e83ab0f5a0acc6ea88e711de23fc5cb83290a32051c2cf87e313f23d620b6c09d011a2a3410787e907de000c08d8b1f16923c4c0148afb031a26543b88b3f084639d4450874f0e92) (q (ReplayFast.packedGroup 6 0x3ff2183c8a119990bbe1d28aab04f30e948c3425b896a3b74581423d9a8e28da0c3c831101e2034304909a809f013c74e80ed874a30d2042ca17011e04b408380c11b4e283c5258b590baa019e03381988107135403ec0670155013e1d1811b009e12dc58a87bf030e2c3c0768b0503ce01f451d836b01aa169203ecb0f01da2c143b7811b1f8a2c543df89fb08f211dc2398085010601f4162837f1d06096c52f8d7b030a08f212dc1e7161e1dbc25b836916fe1692076c76f02363f1458a87bf096e12d42818591105a2c0c274854b01da28ec1b580d50b723e143998ebc81db1efc40682c506fe02ec4fd82c506fe3f9474183430682054c15286bf011e2d646bd806501da2cec488404f8236013c282818782360fbc0c382f3204d061e1fc881f102e0e8c0c3831704b509be2cd8be484b7046c5258b37019613a42a58a0f020e044412bc4371555061e1d1811b02d603e413085bc81f30b141bf80f902fa1dbc174417d858a0dfc1a1815306823f940b58b37142e142c12b825b002a2d6404785d521a903e6162837f0686054c1a08e83018a03e40c3817d062e04b459b89a9142e2d2463280cb04ae023c5c580c109d2152c2f384370a3a2aaa11ec9a90ede379a027c04f06d20dac2de421b90b20244434418581f20ba209bcad514062f8203fc5b70cc5013e08d804f03b201fc1d1802881771efc7f28e83101a0d042808d3704421d9a03fc04f03ce07641d1811b025a19dc03f83a3009e0fd41d681370f1204442a5852d0236076433b81e303a60b14267810306860d040a3823f01761b4c36786cb030a12445f08a0b0d3228520c2c7890222152c274852d075a079c0f189c913aa273c5c2896110e225644de803d043e32fc20187a50b4e03647858e5b043626da05dc10303c6074c05d84911e561f542db8be10c0e346a05dc9c913aa2e144b088db007a09ec13c8c530806008c05d8e5b209104de08d81d903ce078c0e984c718a6100c2638863068a25e42fd84c704c20b1426785050206330c1a183410a16051c11f8213026e05c4248851f13a504de05d84911e561c1c3ea40bb9392275405d88db10b209ec0118278820717dc571404f881a013c06a85b9026e13a42a58e4712ba31fc2f5895f12b21b4c3d280390362044448e89cf020625042024137809e16e406a840d0642046c09b8555183e16942f58915036a00e420282ab052a218c4be86130bfa11ec11e4137809e16e406a840d0746046c09b8405030a2f5448a86cf0d9622d45b78b8d02f612443d480550f3e1cf467884950a2e155c4444137881a0a54155804f0b72035419083a30236131c2828495047a12443d487d50c261cf413a8171036205ec43d85eb116e155c4518959026e17d428b423d852a16e406a89c913aa273c43888bb12b205d40bd81ad04ca09d4136805500b2218c442886f194624944558e5b10ea11a44ae85170aae10bc025813705e22c44676421f8a96046c1d789bd022217e469f8975081e253a0d4cb3716561e4c6b941858b6e1b4c5ea410395ce0c1c54b40cba01e02fe6328b2a80af2aac2548aa0809f103402b8405122a2e3479584911236261c48b88a316de244c4b08261058a0e8c08d84cf009e13a42a58ded017e16b47278c1f1e3218a48018e1d0fa2350c36986cf02e2031406c85e70f3e24e443083411246084c2178d3708a62d5c28488150e920ba205fc54b0a5a2e3424883a3023604b405f83af137a04443c485f91a7e25d44bc840f129e16dc24b404f80ae101448a8b8d0922246c4c383a3023604b402785ed00fe15542d68f19092e06d4791407f8a12146c05f84a9201e3192027c057080a24545c684911236261c08d83af009e15542d68f19092e3c8a027c3af075a046c267840d00ae101448a8b8d1e5612445b788d71232245c4898261058a0e8c28284c7198612541a18341028e08fc05d850b042601fc5ea87d103521b4c39e8b6b01b2013c28b802b04ed01fe16283a3099e14141a082611986142c12b800f0686228c2cf82ef0122023c0a981b9148629046c88a4a80af0e8c08d812d00ae01fc29680bf899e0b1428283430182142421b8317155501fe02b840d052a0aac1308321023612fc05f8555020612447958db10fa21f54309873b0da609bc03f81b1036a3c6c2d2897f1316260406580d9133221c45b78d43027a38740b8894f10f623444d6804b0e1a115433c8267047a087a081c55513aa274c43889871bda29e478c40bf899e0b1419083a30a0604b428284c71986146c1a183411946187c0d180bf09ae0024007825704b6040c047815b0309135e7248d3718821e3c32444bf899e0a5419083a30b5a14142638cc31946068c30f851b058a0d0c05f834104c2140c09684bf1a6e0a9435f8009001e023c0818fe5030b06140be84d70029187e16284cf05d21dbc16d450b858a133c282861f0681015e20682950556046c1d7850b0c2627244ea89cf12c221c44ac805709d2152c08887891c8e14d4288813d01b23c9202bc0570cef1efc13ec31716a1015e02b84cf058a0e8c13e83408c27124430986638da61f5213ec55504c20e8c4ea89cf13a621c44ac89871bda387478c8863110a179c4be85fd1b863c2c1098d3704f906a61d184c700ae125443184910351133e1bf8445949210ae34f8a4a84fb330c40a879304e3) (ReplayFast.packedGroup 6 0x1dd41cb8ffe8beb044480045ed9cde2d3a2f5c8271ffd16f64128f692196087e37485d3185903b610f80ed04d5169634f8a8c8aef13ac28945418f26203c40687df0c161ad466c88130df5147e00988c085df319c3c98deb05de2cd228ec7df0d6a2a7a25ac00d096a2d3a28bca4d0baa2ce225ac00d1cdd12a63058ae0843f0e8c006821f095212d41828a8a89af16bc0ba44b5801a0e8c28b8e9d0d3e2a341658795001a013c1d1850309ae00345a744a98746003410f804f0236140c2548b4b15162aa45948ab70eea0e04162879306822d247bd8d551b3a3ca43f086bf210e182c25a44a98d3e12a226bc8250eea0e04407880d0fc2405c26b4517809e2cb45428ab3104a1dd41c082c511ca405c3ef8d5d0db6432a254c3a3001a087c0278e9d151a00341d18503058a12a45a788250eea0e046e08d790dbd12a62548b4e89af182c3899087096b2c342f144a9904a1dd41c0901685df203c40690170c161c4c863421f809e42cc6328b2d150a2ca455987750702405c3ef88e50db6170c865404f8f661efc55d400d823600345a8811b19820036027821f001a1e541d182ef01b612d41fc84d70ebe1efc74e8dd511de2e0c254854b08b3116409c44a9896a135c40b800d0f8e0e8c28183ef025a1474886875d0f2a18142b390970a2e20446558e810d0211345b28123095211ac2ea820b0c7d147617784b509ae1efc74e8dd511de21b45c182b307520e9c1fc881706ca036c00683a3161e2d24595847b0c0a16e40bd88110e321c5c20681071b1a04e468980910aae146e00d8ba689af003418782ef001a1e541d184b5102e203c2f3820f01b60fe41b2851b0a9613a47548107036a142c4068f6905d6046c50b8b49030e1c5c3898091168e2b5c26b83a7086e3a7226bcb0f1946135c15985a71a45146e63286170236443406544b585de00341d184b50f7e3a741d383a90f3e0d943df8e9d1baa2d8c4e787cf0fa216dc2cf88ef172e0acc10788e71b9e25842a080db0a3614b4274854b0a16302c1a886a90cbe147412dc4b704b514761b28dd516c6273c24888ef172e2e0c06d8ddd0daa078c4a08c368a371d743ca847b221a145e41686050ace425c40886370d0240ca23dc7bb0f7a2d245958a4b08f62b5a207c20f081e3aec33a450b8a9614b401e8da11b6506d60da80568a13401c48a41a7834e40a226bc48509062c3c50a820f03a2328c3d1864b06a112d617780db001a1e541d184b5169220b42c8880f1652179c34c8b3d0d461a3c57c8b45098f33fc75c85a0896b0bbc1b2800d0746046c25a854b1a4216e434f84bf8f2a20c440687130e323da450b8ad71496061c041cb59010512d630b869f01951166083830285df013c135400d85de013c006821f80fa04b428186ac826f34ac4778b8311ce266415880db041e04e417881090cf61d043268e8714b501f65468fb9166d015e0d381b11d51003674e87bf0236087c03e873f0e661cf43d187a500ae3f1400684b480af185c02783a302362b9c50a8b0f151a2aac06584d7075a0ebc2a581e307f23184690400d9062013c1d1880f101a3da42f386090e26015c006848f08b22a0420b83f901b6152c26340579062203438b880f0bce185c53a8aab00ae2a9c57788e712c2168434e8a9a801b20c41d1880f0bce319402783ad075e003425f813688b3123c2db8a81082e152c6904137826e26f44b58bbb11fa34ac70d8a7f08b104de581813683a32b9c50a8b0f15ae123c5f0407d9d3a087c3df804f0746046c03e83f909ae3f140e884b489af185c5468aab0196119606d8d2b0a9610fe08888e883a30e8c74e87bf00fa205c6328465087e155c2a581d088cb0eb47f5443f87463a743df807d102e31944068717211a203c2f383f90c2e013c08d843f14ea2a744f889f300ae036c0c384e91d520244845443f874631944068717211a203c2f3804f02361a7c30b8a8d09ae032a03ece9d043e185c3df804f0746046c03e829d075a29d45558aa913e6015c06d8fc52022061c274854b18fe20347c3859f0e2e28bc55382010aee2a6c23286931549087e3df804f0746046c1f9836b06d20d945468a8b13de28b453a8fc50b2220b40c382011e522a144068f690bce13a42a581110f121c4c5408ea90baa10fa03ec6171d3a1efc1d1811b00fa155c2a580cb1f8a164425a869d15e901f630b8e9d0f7e013c1d1821f096a20c4632880f101a179c38b908d00fa0ebc0d381b114ea015c06d84e91d5101f674e87bf043e01f425ac04f07462d245458aa90b2220b406d8f2916522dcc2f388e712c226f210fc617009e0e8c08d877d0f161e445878a8d1556032c5a380db1a420ac4274815d16e616dc47389611752192c10f407d87463a743df883118ca013c08d880f0bce12d43d4807d001a27ca03ec831101a1c4c7b4807d001f1a7c56b400d801a001400789ef1312140606d89bd1d6e2dca03ec07d0855135e06d84e9098f0444754407d89aa20c44068719030e2d6403e44b5874620c4632880d0e2e423440785e71392258401e825b096a27cc65184bf8122061a25ac9d5177627244b089bd1a562a12254c7bb0f7a002c86890ce892b20c43fe873088f720c4302881108f21c5c01f840c88f313542ea847288ef159c78e4473902218f438c8b5888a72d642ea8b8a881b18143a9875d18c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a8c7b4821e826f179c6aa88230ed223ac35a8aa70fba167c75e84431fb1026e06d83c71946243448580510ca222ac477886d1e79016e02d827e806f00ac187811b00563f141d184b5198a208c3b480ed006e0d2c1b0834d0fc21f7c74d8d751aca33e201bc02b006e09e474e4037896a00ac08d83a3198a026c01b91868137208c3b481d903ce026c6d28b2309520e1c6ce87df1aca431a04dcc6719d100de07683af075a12d4015808d02363f1466283a3006e04dc59480ed096a046c662802b1f8a0eb41d7813701b60ac4684820f1a56239c5c28cb311de261c5cb886d06420e8c411880f0bce06d41c38b351616026c52441b590461da46ce8540826f036c1588d09041e34ac4738b85196623bc4c38b9710da0c841d18823101e179c6aa8713026e2c0c59181b5070e290404dc5af1b3e135c310809b08d106d641187691b3a1f846ba90ca826f0e8c6aa8713185634ac4778b8301b604e417881090562342410788e7170a32cc4c38b9710da266419085e70e06182c34e81b5070e04dc6e182570b5e367c26b862108d212cc04dc09b05b1095e1078a3912e228ec3318a46826f036c1588d0916662bdc0238136836b1a746aa871310461da46ce87e10fbe0bbc00a800b0026167c5848cbd12a100de6aa8769006d0236411812d0aaa155c351877f15ea11dc57b403798ce2ca438985bc805702343ca803707e6079c0f181d901da036c015854b041e13a40da850b023612d4662800d07462c3c5738a4b166e209c40785e70c12095c74e83a71baa0acc201886311ce23bc691891f11fe25845cb8c8b1816378470885bf1752162c196821d1cba038c212869b167d095e296812d070e049e7418127086d023601b83f303ce0764015811b096a33140768a4b166e2aac41383a5056234ac74e88e718f62e144b0874915b500de076802b096a0e8c01b834b06c60d841a6808c82a320948b5408d8a5a046c662812d149629bc74e8e831eaa26a48aa8b3f02a2023421b41518a96036c5558111027222845b78cff188d018e181854b09d2036c15787511a46167c5c4403781da00ac23280db0a96083c27481b50a16046c25a8cc5001a0e8c5558795006e205c1fb880f0bce3aa4083810b086e3a741d38dd50566239c47788ed1a123a1c6918b9711b22dd42cf8de116920acc5738b0f041e0e8c6158e97168e2cfc3228ba90f5e1ec41918b6b17c211fc1148093135609dc36b8666806f2b9c076802b08ca036c2a5820f09d206d4285811b006e22844518b5f16de245c5778dd5181610142238295121a0f1a01bcae7161e03b406d802b0a96083c27481b50a1604e409f80371d3a0e9c6ea82b3186e239c4778e871a46026447f8b971cba218c6f08e111752193c10e8ddd0b160cb201bc02b01da152c06d8139020e119412b402b823612d466283a30056319c595402b874612d408d8cc5006e00ac0f38b36806f15543428b2a80572cac08d84b5198a03b43c9802b06c60d841d18a4b14de2d24412880d22d61c4c82b402b8d4e046c25a8cc501da036c1d183ef006e00ac40b8aab1692018c4508b5f19ce32a45778dd50b3e16bc1578e9d053e3a5c6014063942e389c3c9880f0c1620343898ad709b2319c0968139020e0c0c3a882cd0c3e018c067c20d015500ae0768a15023612d466280db07462c3c57381511142228c5af8b6f19ce245c0678ca915de37546e185ab0b5e10141578745056a3a74525829519760e1c7f2802b088e2dac470890d0d4a0f1c56b80790dde3cc459f415195ce2c3c076820f142a12d406d83a30236069c09c813f02a20a5404c8863179e328c5a480cf056e13b43488c2b11ce36645a387af1c6105464358405122a2d7c067867715dd00de35383a3023612d4662879301da036c1078503025a0e941d683af056234ac68488e711de00dc4cc8b83172e04e433a8dc305e2054440b8f29101a285c5878b490c16183c38187130e2e1c6456b8b47011e123c0488be10c9619ea0a8c0db1a5623bc5c1813902122e5c6e1812d0a0619d45b18917130e21b41588d09006e046c6628405161e3a7404c888510c622ac4be81510bfa135c31384931bca292c1c386a90ea21922354c3870d4a00dc04c886f128e237408d8cc51fca2b5c3778b3f09963cc432384230ad51a9e1d1811b096a3314342cc67166d19de15a8c928cc73dac2478cdd0cf5197e69588e712c22e141588fc51d9a2d4c56d464d8d02113204fc09f166d19265a48613904a37043ef85cb1eb10bf64118bfc81db03b425a82fd0c262a3230fc6e90bbe30b2309c0ed096a0bf489245fb81322e9a2fac80d0fc235d480b87df0d6a123228fd0171fbe1f7a10fcaa90e26087c54f451d83ce03546c48af309ad1236246851e8857405c28e42fd860a1dd408d8cc50746140c2fa82fd0eb21e2c5558b49074a209474e83811af226543cb88e485fb0e8c29685fb0236331400682fd0c2636942158b49166a3dec524880f01aa179c6d1442b823633142a584e90746209440785e71d52035421546138eea33141d18503072e184c5548b491ef60e9456087df1d3a172c40982c50175184e1cb87750c0f209447287df0b9617de34f8f5885fb0e8c29685fb023633142a584e9104e203c2fb85e705fa076406a8ea88bf74234615909285fb1dd45178a49074a3a741c082fc8bef) (ReplayFast.packedGroup 6 0xca401e80f884ff191473442799e86306a10fc81f043d008618b802081771a0484a402180420c1405d42699e16372a05dc0bb169d088e5c987ce8177003408d8b0f15ce28545258aab06fe0e4c74e8a6f0f4e0ae45c8822309d2152c7258c1b11ea24045b7832706520914121858d035e02ea111c00d1d3a1e9c5c88b3702362aac8078b490572292c1f78b2b0f26181405f821d0eba1ef43dd87ff15ae175416c8d7f0dca2bec59f868d168e11343c382690a8623d45b8421d8c0a285c13f40bf801a1e9c5c88b370236403c23d80be835309e42e28b8a80430c14010417d89aa1bb424a407f9692207c59b88171496285c3ca8b2b0c0a05741f2807f1a95057640b847b18c901fe50b8b591716114c2e28ad70f7609e2010cb4f00fe152c274800d0236057440f8b0f15ce285455580211d3a1e9c15c8e4b183639a447a890116de0ca419380f98b1a06bc358821d017717e44ba8f0b1bc500865a4881f166e2aac5258a17102e14b40068503025a0b3401083e118d22d6427081a901761cfc72585e7053d02ee2968503025a02ec2708b8b0c7e167c2bf87d30d9e1a5459f40bb89c22aac08887890a9613a42f388090a66258c4c786a10e621a5c3468afb0d8a2cfc6688b4680430b143df81110f12207c59b8a4b142a2b9c58788170a9613a4296800d0236140c11185e71c9614cc15e896b12c621c447e8b6f05ea0bbc05d80f902fa1e4440181d303c603145a38515027608e4010861485df0b142cc8996859b0b145558a170a5a140c09689c912c226f42f3822307c231a45ac84e1053f351c31f427b9bfe15fc31d415d80fe13a40068b0f15ce2854555815d0f4e0ae460d8e6911ea2e144808b8d12260c9c24887d107fe0ff466b82910d6216dc0f18be082bb087c59b811b1d3a403c0ae421f801a079c5c883ff0e7e33ca0aec2c5149628545738b0f142e003413d89bd0bce088c1f08c6916b206a40ae873f183623d45c28b8d12260ffc1fe81d3043d057604885e70c2e28545738b0f02ba1f442cf8b8b16910576088854b001a046c4e489d5170a247460d82f507fe0ff415d81d30526100c4318f0b12fa05742fc42238f7e0d0c1a08fe502a6088a13dca1515ce2c3c006896b12c624745c683ff07fa074c10f81a88447285c40788110f221afc1528ad70982114c047407f969e003403f87a7172209ec5a7807f001a1e9c5c88b37053e1d6c3af87bd0f760b344008a1714962b5c5a4827716b20a8c1748223184d0b6626a8730859b11ec14fc07f064202fc1f78a1714962cac5a4860504ff04d438982a707d22d640e1827715ae13ec7c9407f9d5a01fc74e41b58aaa2cda03fc07f07c206d42a285550aae285c5258b2b166e2bec634860516b209fc6a441b5836a2d3c40b827f15562c3c59b8257801a046c12b427f8c2e09ee08d900e836b06d4555427990161c4c24682778baa38020dac3e107c62d3c50b8a4b165631a40da881f166e2d243028185026906d6587800d023606d459b825783ce16b45c883ff0e7e1ccc3d28913122a246c5c28497130e0be44bc8f1b021a17f20dacb2b0f26292c50b8605101606145a441a9858a2fec174418596b22e2c2e2845301db1c4c20b407f858a04b41a18341178e292c03f85550aae2cac0d48b3715f60a9435f8c650c0a20c422484c080ff2aac1628e8300fe35ec0c289a880ff003408d80ed102e01fc1ff813783ce403a03fc817001a046c489891512362e145c68987169e2c3c5738a6f00fe1244795894f12ea403c2d68f1b1b6231f42fe8e3905f103b6006813701da079c0da8b2a843f01fc2488940836b319459b4137965631946288b3681db0ffc48d8987169e2cac3c98c65101e2cdc2f38f1681c72d3c60f8b368137228c6c4407b8566348a02dc1d901aa05d2006c00d00af046c661403781aa21c409f80d503b221c445d8d8902ea05ec0498ed68057046c5a8400d80560c3c01b80ed023600ac7e283a3096a3314411880f0bce083c06d800d1b46042c08881e7025a140c2a584e9081e015c2858d550ed22a7403d834b00b63a741d38dd50566239c47788ed1a463a1c6848d7d12c22e5c46c859f0b5628bc2988c0b185a0e6422a86c5043e294a03dc7e11aea10aa02dc03701da046c0158fc5074612d46628823101e179c10780db001a368c085811103ce35543b4805b00f6026c35a80e3145e35f42a382af12be17d45dd8aa9070a1f6c6548e9714a608b4552409b8236331440785e7041e036c6d1811103ce185c09685030a9613a4207850b0fbe1f745de83870b3e35d42f18a5319ce391c75e848f114226044af813f0c422eec22b86511296132a02dc321153a04b4281854b0746331440785e709d2103c06d820f00ae142c02d86b501c628bc6be809b055e294c1c285f481c71a1c4b6405b86422a7466287df177a0e1c529809b145d0036015830f02360034076802b096a331401b81b507e6197c1fa81e303b2036c2748fc50746208c40785e70a96083c02b850b0ed20b5c5518a9d145e3da409b903118f6175c1cc82d51d3a30b4529848f1bb20e9c6ea82b30d8a2a9447680e3045a236402d41b580560c3c0da421f869a0b5c1f78261073605ac22f85fb04f609fc121822d1d9506d601b80ed01b613a4107854b023600ac7e283a3096a3314411880f0bce3aa40888d550ed2)) (q (ReplayFast.packedGroup 6 0x46c0008cc50fc225b41cc8e9d0312096e6ea88e712c206d4107825b025a140c4778b970cea036c5c18db316c6245c47f82b3001a29bc59b8b2b03ce3a3483e8dc309d20fec04c810b021e37847d34189800230b408d8cc50fc2023408d8cc51692285c7ac8e271a7613ec30587290b3a06040c480aa80ff1114000811b18f6185c04683c701b6083c66287c7001a0b5447388ef11fe2e5c1958e9b056601fc34f8ae316162ca4274854b0762391a03fc5d700fe319c6c88041051d0cae1958b48876337841d88ba9064e0ca4358858b12e50ec63d787b112910cae2eb8c2d0f2a3d6430087250d050b5616b8dd50761087e6fe8b22811b0f1c1078001001a046c2248fc5011a28d451d8a2f14920ac46958dfd11ce23b45c28b750d4628e419586891486291c1668e8c811b046c2248fc5078e0004662800d07de104c1da85df0b96023410f84470e2638bc7c6880c811b167c1f7800d023633147e2841301b6083c29686a3011a339c47a82d515522cd45718b0b15f20ac474682cd19ed0b5616b86a30b96177c1e082d50e261b6c40683fd96da10921e0c5cb0bbe167c06d838707821f7c20783fd0db634ac586800b002623bc4a88b9719790ed61f7800d0002046c66283c708923f1420980db041e140c09687e112da0e6474d842f1baa239c4778b63170a23fc4b08b83172e245c70d842b1eea087c12d86751d2e0ed40f38e8d20fa370c1fd8099085213a46fe8c0b021e39cc5298aa5084605b2214c00d15422994592810d02120aa47b685ab085110ae1e3800112da10bc10784491d3637544738b851c362d8c48b88ef172e2e0c47f811b198a1f841cc83ef001a3f1420980db05ae14b43518457011a2be45548b3515c62c2c5368df3021a04244dd81e71d1a370c1fd8f6b01320aa46768f6d068a08646f088af1395104e16b85d718f610ac6168413043d11261e380db05ae046c0008cc5001a0fbc5258449036a2d2430f845f0b3e172c23083870fb610bc69184e706fe0b5c1f7879305aa1c4c4068b6d0e62138c23584711d3a14fc55581071bed118608d8cc50c25117e16b811b198a00341f7837f08af1e4c4b68c2d0c3e1b6c16a8d3b09f6182c2ce8719101e05541f4444985ae3314281812d0bd6175c63d8c2d0826087c30f86db08561d5c22386010b3a060413d4447953e37f4865421f843e2aa2215c5d7185a31ec30f86db08560b540f986011ed20fa438c868288271e4c6338605082606f434182a707d110be15882b3152510ae2eb8c2d18f6187c36d82d50c022edc34144138f26319c3028e1916da1a0c31e872908250f1e1e3826a884b138c398423b89f6182c11d4413894a12ea1e3c3c70889103e28f8aa887fb336458486db16790fde3c4865487e706f41f443c780020c5c1a8c11b198a2d241cb86068657209c30b8cc5148211843028e2f0656291466886c50fba174c642432b9bb20cac4b84001800217b2010c69f169d00060108503025a000481281d38d3e01f20b1c7a706a1057603e8795001a140c0968a8703ce207c5c883ff0f3e1e9c48d8e9b130e0f7c78d85e7101e20ac812400180420f1c187800080ff1e542b38605212e14ec3ae82ff0b2100065a4868d169201fc228800d151a083c06d8163161e2b9c5a3815d09d2152c1fb88e711de23fc5cb8e47181637842d387c907e63a74159835106521914325893f10a622c4490842f00023a1c0e9814e82bb292c50b8b2b02ba06a4147c2011a95058e0b1891516be0fda0f5c8311b01058e573800d07fe07340d480db041e2cac2a5850b1a42167c2d385b7001a0ffc0e688311bfe180426d8641161e292c0b18a6f1aa22b5c23781ea835320c426d8605219901fe5a48a8d01b601fc2a58ae703520a3c0e9810f11d20fda0d4ca8d00fe1e54489896103522d1c57d85e70b410a3e546820f01b601fc285854b09d2185c08d828f161e2d1c57d844307ee239c4778961172e14c429a8cbb1c8e37846eb85f9021610943e48eec87ef375474e83f38f7e0f7c25f428f8a0604b403f852d0afe152c418800d1a420ffc2cf81cd0c76190451b860109aa078e3ca8a1715ae352c3dd818680ff2cac2268795001a181457d807f15ce06a41ff81d303c506a6418891516be285c5258aef1baa0abc0d48e9c80ff18143ca807f02ba1d94180854283c72854587800d07fe078c0e683fd0c0a20c422687950aae34842cf85a70b6e2e2c31e816309aa2d741478d8d0a861d943ae84fb026a1c4c24643c7804202fc34786a30a0604b434f902506471134096882d08ee095e554800d1516087e6fe8b28843b207c10f825683531efc0d440bf80fa2d2405f8a4b001a0fbc4188a8d15560c8c6f98b2b020e1e4c302856518c614f46bf875d0baa03b410e40bf878e292c34680be878f00341bfcb2b06472a346fe8aaa817f1134418800d07de14b43c986050646073413b80ed151a2aac74e8df3017e041c820821c81db181429688310f7e41ac632813507c603b2191c44d106204b478e8545001a0bbe5468b0f15ce2aac57d8b47041e036c16ccd2b0562239c6848b85059b011c02281dc807b1e2401e41a99016203c38c8c6916b206a214fc81f1669095e2aa800d04ae12cc25b8bd281f32294231403d8f4e152c274852d02220ae417c8e4b1cd223d447d84b7082624045b78945064e) (ReplayFast.packedGroup 6 0xf7c74e880b0e0638bc0b58165142e389c0488b370b5e2b9c5878a1507de04b410681b501aa07643ef818715ae161427d8425020e0c046c4851d1c2e22845c181490c8622d45b78ce702f633c428c8a8d09320e5453782a904ea09943598be0831b285c08d80010036026c6628b49019e389c1f7816b025a0834281860b0bc6061e25184af015505963ca87e1185a3a5c36d8f5909f6182c2ce880f0666059400882cf0cb6385a067cb490002006c04d83c1023633140b5850307de057c06787171a76359c2f140cf8002006c04d83c10f26033c717818715ae13ec08d8cc510161c6440783ef031a0fa40e38424831b000400d809b07821e4c067811b198a202c39280010036026c08d8cc5036a076400687df07021a841774187819e0fbc000816b0036026c08d8cc50782057c25184af0f26046c04d8cc510161c6440783ef02d604b41068503030e0fa40e386a10b0608d20c3ca17015631a2067c3ef000205ac00d809b023633141e0815f0a06182c3078f590bc6128c25780cf10121cc2067c7930236026c6628a17101a1c6404783ef02d604b4067415f8f261f846168f591a7613ec30587190b3a203c199816502be0fa204dcb3701aa00345a780e3122a381a01bc7951a96061a00dc18d02362d2400d8cc5006e063408d8cc507623d6450f81e30e261384398405b87f624545b78e46806f1e542e18601185a1c94405401b96922b9c5878a15000203540ec800d169e16e401b8b2b09d2152c7238a0f12aa257c08788ff123a21c445d83fb027e05ec04c801b00b61e7c3df8ce51d3a09d424e888100ba0afc43e8327052221ba02dc001169e16e406a8b49006e2cac2a584e9142e06343ca805b0e2e20341ef8d4b1d3a13843d387310d8a339202dc00103b22d3c2dc80d5169200dc5958e4712be22ec0bd854b10e204fc00d800d123a0fec04c805b09d2283c085895515ce2c3c50a818d1a3e2d1c04d81231d3a1e9c0a68ce504ea12744408cdd1c25048e3ca8e5907be2b1a04dcb47169200dc68f800103b22d3c2dc80d51656391c4af88bb02f6152c438813f0036003448e83fb0132016c2748a0f021625545738b0f142a123c04d8e9d0f4e05346728cdd04ea2ea415f888081372d2401b8001169e2cac274854b141e041c21b818c806f00dc160868d031a1e543028e2f0f7a2b5c3df8001169e285c0b583ef0246352c3ff8d59073e00040c681230ffe1e543028e2f0f7a2b5c3df879f0eba16e404d8d67081e07ac57d41238f7e3a743de879f0f2a1814717852d0b722b9c5878a17142a0bac06a81d9001a1034408810702461c645078d89011e1d14275889f1142024412388ff116a2e341fd83271c8a1f4c14886ab03a100de160818d18ca42dc3ca86051c5e00dc56b84fb05fd08f611e854285ff0bfc21242478f4e16e406a81d9122a091c45a8b8d04bf05ec24e87d2813716e406a81d9082e0134212817b020e026c45b4037831a31941ef8e9d142e389c048852d00022d3c2dc8ae7161e285417580d503b20034247825f0e8a0afc289895f123a21c445d803707f604fc0bd82a90036220212fcb4f031a31941ef8e9d0f4e0f943ca86051c5e00042dc80d502d600341f783c7095a12bc20b839f073a097c27384130a25097e1618767050e088412f44258a8611b422644179d3a0c141468a8d14de34c488442478f4e16e406a800d1226245448b88ff116a228c1938e451b122dbc289900309d6416c12343c7969e31941ef8e9d0f4e285c71384e10c0a14b42dc82eb01aa05ac00683ef03d62e2c57d80a5081e12c41e3841d073e1464209c9551ac60a1a207c6c50dca3e5c59f43c7961e03540ec800d09620a3420e8a6f0a32257c48e803705520fea1e0c11b198a03540068aab06fe2cac2a581110f1223cc6c482b911423a745b783811f02391a1dacc670c0a1e4c34182a71c5e42dc1d883b507e60fa40d481c7089a150c3b284fb09190ed61d887930c0a38bc633852d07c6105c2e184fb0b3a0ccc3f043b18dd2275a16ac68d089908f6759853c831b185c000800d023604b45558b49031a331404f823d06fe2cac1c0854b02221e2474e82b911e508f63c98605216e38bc50f85c303d6113411d418d969e2d2455586170002003408d82d51d3a00f41608b2b0f262d243028aab1d3a0ae4006832b0eba1a345a3823d0f0e283c0838543180e0634226432b96562aac74e82b90b722d245738b0f0c2e03540ec800d02360fbc0658135216e1c645a3823d07d21e1c28981bd12aa257c0d48b8510e22bec166813e85ab2d24555800104f60b062ab912284f709ec595828f89d20444507427b8f7e16e45a48b0f142e285406a81d9001a319409a90b718d21c0c5a380910f0e08f45078513021a25544af8b851332247445d83fb02f609ec5ae82391a7219ea13dc5b901aa144c4aa8b850f0e02445738b0f04b6339439f805503b908f65a387870c0a1e4c00684e70e8a08f4479844d020e0634603425b8d9e442211ec00d09ce1d142a1810711e5023630b900e80ff285c13d8609047a023a000c00105fa1114046830f00fd06262aa90730d3a2cd203fc001023633141e380db011a01fc0da81890b3e339c4c0828f05822d24309825b21510a3e2cf87951692285c59b861320ae389c0f38191032a38bc2f38621098602aa0c4c07f078e))) (q (q (ReplayFast.packedGroup 6 0x1fe7aa8e831fe2120203ec001069a3a741b08a6f06c6292c06d811b198a0d2c00685eb112a2cdc0da804103ce12a4595806715560f7c461406782222f8a02dc11b003633143e38001069600340968afb0042036c1b1834d14963a7402d80bf00ce2cac67f8955170a408403dcfe307be31e4093406780360004010836314960d3474e836114de12a402085df02a22d2202dc00100420d8c525811b003633141a5864880833d5450b8ad7175a4544244402180361f1c02d811b198a00041a5802114960d9c5378b49005320946084021951a006c3e3805b06a1006e2f6801b00020d94135401b80421d3c3a880010696046c16b876f0ef2016c1b5836906a63a74020801b149629bc2cc8f55142e140c096802907c631a4094806515320a3412a833b033e030c25689a90dee104401a404187be00a200dc0210ede000416b805b06d6292c1a98e9d06d229bc2cc8a170ef20d2c08d8503025a00a41f08c6900ca2a6414682550676065c0cf8b591abe12b430586f70d421dbc3a787490a061a3400d402180422d2c000804100420d94545406389f6182c29e4041808200845a5404180020c5c01240218042010400083650b490106000869f169e00961b5836906a63afc74e4001823600045a6811b00020bca00dc583213100060008025003601043b48b4a8083006c5a4403d965604b408380c11b4e3aa40e681d900ce292a00dc00d0002006c01e802500c60c3c00d8b2b004a2d3c0068001007a018c05f804118560f7c74e84331ecd010600d8b2b004a2d3c0068001007a018c05f874b0e922d1c06d804107be3a74219912280832094020880e80c70b5c7f1837f1bfa1da4596402580c60c3c012803d05ae006c12b40639692009601e82d700c601f47dc801b001a0c3c01240638d3e20c401e80db05ae006c000874b0e921d440068503025a285c1bf8b2b006e13a42a5808b00c60f7c74e807b0b3e16e4525820100fd018e50b80370112022c595854b09d220c47b4880d0e262b5c0428302807b000401e805b81762b3c62a403d807a2a2c031803d8f8e00f402d815d01c5016e000876f166e0c1402d403d8b4a00043b7803d05b501062f384c7224500f600d80010ede1d243a6803d168e1c5c345844a807b00043b78a1500362cac00687490e96152c1478a4b0236185c01e8e9d01aa179c72582bb0ef22cfc27489bd12c62dbc57382bd04d2237c088896b11fa0bd45c6891d1062285c304803f0402022c048873f161e140c096804101b2216411c8c5300fe0fec2cf82ad04b61f4a06aca17106238bc405880f0e32026c63440418f1204442a584e9001a26f47258ea912d6258c15e82bb11fa2dbc13482f50472100a00dc01b008200045a58769169102fe05f87691b1d02fe5a7876b168102ee5678a8c807f023c6348ec48037010400080bb0d1a00040208b4f00362a3401f8771167e1a8406d8b370e9e1d24281812d0b06113457d853f0846041c73a8306807f00fc05dc7691cdd00fe302874b216e03544188c65038e00fc09a8719011e041c3a48e2f151a2d3c04d8771215a292c59f81eb15f6108c73e40418036140c09680bf204a02fc3e380010e9e1d2c3a485030c0a043c2c89097105a159c65581c70082202c15380ba821f2d2405fc01b03a6006c000874f0e961d244188605216e04d4632871901aa041c0e380bf212e1a7422640bf801a2a3450a8a17161e2b9c06d80bf03b216e4502808f155602441ef8e9d0f4e375415988e711de2d8c47f886d122e273c194832702f639141fd87d3029a0a44355849d17c103563a78749047902fe50b80010e9220c4717874b149602fc04d803680370c1400d409b942e2d642298bff1715006e00d806380021dbc5a4401b80021dd43b7809b0036018c59c401b80021dbc3ba8b4f00021d2c3a4874f0ede42dc00d88310a5a0b0455580010e9609ec195409b80b62d3a031cb3700b70874555401b906204d46328719003615940d4909f16b2292a00dc7190c0a20c4296844d0a8600fc0e3808f030a292a000c01b061e0004347801a804b04fc551400180c6026c00d8b4503120094031809b0036000406a81d9001a1a8c0878af90b5e03540ec800d15162aa45718b0b211e016a087ca87021e2bda09fc21f150d043e1078ad9160a0b6455140e394ea2a1c10e8a8e819f14241ff409b81360c3c00d409b804a018c00d86a30d1e0c8a031c69f0035016e1588d0919ce23d41664025862e006e00d8001102e03540ec800d07fe24545a488251062038a00dcb490d1a000400d8b370b5e03540ec800d004a2cac02d8b49168e0094595810f09d2033c3ca811b0002006c04d8cc5166e16bc0b581b501aa018c40783df1d3a01ec125406396562d243ca85030b2618442f183e70392359c18280631519043e000801b01362cdc2d78b0f036a03540ec811b185a3a5c36286eb167e29bc72382a90556257c4ad887111762dd46c4813f02f63344087851a804b2d2406782eb0236000400d809b198a2cdc2d78ae7161e285c50a81b501aa0764006852d1c4e02440b283fb1226245448b88ff116a2dbc67388a309ae05ec6788519151a36240a381ab016a12640128119112e21fc02e83bf1d3a0f7c7c14165823600040b5801b013633140678b4902ca1e540c6880b0e4a033c3ca811b0002006c04d8cc5101e) (ReplayFast.packedGroup 6 0x325433280c5018e011c136841d05d221544d68885034602e42f381af02ee026c2cf87570a51026e3df8a17007e138404d8333143238bc405816115ae1c945c580a5096102e622187870a6e3a8c4b5870d036e1e8c0b787d28137203405d880e810b2c7c5958fb70aba3cea041c78700022cdc00687e9201e07645738b0f142a0e8c1d683af01961544221896705da08dc0418047027a227c4b08ed5159214da041c34510d225e442c80c709e21d1c75487a50bf100ee01d830f0076000458f8a6f01061dcc2ee80850d8a2ff4616408580022c7c1828a8d01722cfc042822d0bba04b404d8e9d192e23b45ba8b4901861ecc3b988250fba3d6427b86a101c7160461740c38f6617743b988250fba3d6469d8717192a2d1a04dc001163e17743b9838711ca2d22042c001163e1ecc4138b691692209c3d98a17006e3d6436d808b0c02026a041ca6f00762d3c1828a8d01061efc0424083807629bc5a78305151a36fc59f822d0d9e0da4041881f1962207c11686cf17421e043a18cfa810729bc5a78305151a020c042ce9d0566030c5a4408387be2cdc50b87950fd2403c4068b490e3200dc0418122810324e43d28f02807705ac000803b0f6602143b48823062e038c5318a5313d6296452885dd1972312415887dd1d3a1b141d2869914d204a45328111204237dc47a88fb018a035c0648b5f1202263c5c1902f04522164470813f14ce079c2a78cf5003604f404c82ad0b0a02041488857064904fe5ee841d14d5038e000803b010a208c18b87e9027e038c8c3413f86960d845ed8a8281c700ec042882301c632e474e869901ca0e942ee88230f6604a434f8b29204223d45af87388253158427a86a3185d038e00090a1010b00ec0008b1f14de02141b0834f151a06cc74e40859556021454680e301da02e459f40ed845a40ba071ca8d00022c7c3b9816b0f8e417455587b307de239c5c28b49104a32e422b8e9d1a062caa05cc16b00021f1c82e8b490f664292042c00102d61f1c82e87b317fa2b0201dc0b9230e00ec48480b88077021405c8317187a39bc0f3881f01c60ffc4898915170a2d7c5c680ed0d3200ec09482b120422e84592412995122a143678278807724545c68f2b0eda244c5c2803b1236261c5af856109ea449415889c119de2dcc5d08ef5020e0424112822b02662b7458387a5180e2dac2f3849281db207c0f383ff12262e1401d891516be000457f8ad1150627046778129021a089415582a902a1038e34f8a8b15c62c2c50880ed025102e604281e7142a2c3c5738a6f15562d3c1b4881f01722a3410782b102520aac1548f2d01da0be41ff810d122a2d7c0714129903e0da40f38f27122a2d7c5c68cef16e63cac112822b019221644308f030f4a05c45b585b117a903b61d783ad06d20aac1f88b9901c502e640f836900022c7c0f381b31d3a0e943d383ff122a2e346df8c23167d021609480b9039a021474e83ab230e443c4848e6f062e03b42e8856f0d463644347869f0d32423409f40ed8f4e0ae41d2800115062c743498b1b0d9e2e844738b63170a273c60d87d31632167c6c840859cde461c18b8c3d12120c5c0e6808507f2443c18b9125041e205c07685d10ade1a8c6c8869f0d3204fa076c2b100022c743498b1b1742239c5c28c1b1632181413b80ec82bb1b3c087c22d1929038e677822502a1021634f8a8b0562021205cc12914de2cdc0878b4f102e0fe45a480e31d3a2aac0008b1f0ba207345f58afb001a0da46df8b3f0d9e1e9c15c8b0f142a1a345a387870c8a0be447a8901131e2e344638327065219943e980b90b1209141218f9881c7000458f8aab01c62d3a087caab166e2d3c537810f1d3a0ae41d28001001a2d240ae8faf05f105763d3836911ea2e144808b8d12262e720a8ccef04563bba094c129062e30f44849187221e04b409a85d10ade1a8c347869f0d321dfc73b908d169604fe3b6868f1a7a449457c8b45167a2ca415885510886191411681111e822de42738746826b0004850412994de043c5558b4f1692000459b800d1d3a049e3d382b9074a0da43468697168e2cfc3c386450d9e0be447a8b851202263c48983270cce098c1fd410f80022aac5a78b4914de2c7c071c1b301ab2a3415880c38d1a1a5c5a38b3f0d9e08b45bd8ba081831914088807b017b0e8c794880d0177179c3818ea2810b1a7c34c8b4b167a34f411690b480fb10fc5b9407b87fe2e1c4e0400d963e041c0888b2b1f6e15746044001801a046c0008b5080b708c4799400182360034000805b15220d8453983ef1a2e33141a5855a80b7003408d827c808305f423c402180820084406404180d63fec731402180d6398c15282828037204c0208cf8801b046c00d8cc500020d2c006802106c60d8487f800106961da44118d9d02363314000834b0fc2172c1b087df1026254c020c6db14d9008600d800d0042046c662800106960c5c5168367052e2942010c01b00020d2c0068317106e2a2a006c11b003633143e38001069604b402d802106c60d841a68a4b14de3a7403e87510e921d3c0208b2b00f6152c000834d1d3a0d8c52580db0236006c662800d0562019c72581e70bce2cdc06a8b4880833d5450b87c7095201042ef86f500e21f8c03f8c690ff6134c7f88b5b0962021424080bd0765021660384670a85)) (q (ReplayFast.packedGroup 6 0x11ca093c3a9074e0acc61b83eb1a1103fe2a285510a4210c457d40f98076008452580671d3a0ea41d383a300fe2cac1828a8d05661e9c1b2879515ce2c3c50b8a1504c2203440787130e32179c05d80c5019203c459b854f17a2167c2d185b101f2023c0488b5d068a2f847938cad115e1aac489814f11fe0cb207cc60d038a06fc56b8071033103c63ca880d0e3200dc5ac893281770ea41d382b3161e285c50a803b04c230dc5ae8091013200dc684854f166d01fe01d8021060a2a340338e9d05661e9c1b28ae7161e28541308001010a2cdc0f3881f00fe0ffc489891511fe2d7c5c6832706522e5464b8c210f9e085c35580b101ae3472033c3df00cd01fe0008085166e207c0f38b1f09ea00ec0108305151a0d943ca8ae7161e285413083a300ce3a741d3807f075202ec3af874b0f7a1eec56b85db0dda407457d80f1018a035c064852908721284181873102421c644d48d8d0426086a078c2b3186e0a8468940bb807600841d180671d3a0ea41d38305151a0acc0008085166e207c0f3836515ce2c3c50b8a1504c2389c0488b5d1e4e30dc48a80d70d2e2d7c7778f1f167d01fe01d80210746019c74e83a70002021459b881f03ce14b41828a8d0f2a0bac5878a17142a098408381b100fe0244713875f060501fe5e78b5d019230da033ca170f7e0e0c46186ed00fd008601d802100ce2d2204dc7731f9242e2033c001163e1fa47d08a4b03b21dcc3d98aab07de1bac0658c2d177a2da41ca85d91cce3a7459b8a8d1aa21c4c1d280d30d422bec271855916da019c62b880c804300845a440838ef60e8c1d28e9d06fa342c6bd80fe80430fbc096831f00762aac0788b2b169e000458f877b004a1a5c59f80210eb21d4c3c88f4f168e292c89181d90c8a04443c48ae7161e285401d82610aa2110c4b38239046e02ec07c83af0106207c69781e51ef2026a07cc55103b204443c48655113e244c09c813d07f6031c0238f35055902ee213804501f1008607886a116562aac57d85510076000458f802103b21dec088878915ce2854130868d20a2259c2218239046e02ec44f8139027a031406880c7008e342c42c8e9d11c20ab46fc40f1969e2aac01d80f1151a36fc59f8127169104a60698b72824f0d9401d812716c62dcc0698a4b0d4204a2093c127166e207c0f383650f262b9c5878a17142a245c4e78f2707fe0fc41d28f2901223a7430787bf007d04a60938b3715f615640008b1f09ea2b9c5878a17142a1e4c3469051089a04c41d28ead025104c640f81e705620d9403d8d0f07fe041c0848131046e245448d85431a122e344c385e701ae3d3431184931e0104a63c983a3074a3ca44068e9d0c1e1c94511803e824f00040428b4881e32d3c000812d16922c7c3bd84f50f262aac50b8085166e00840b580e31d3a1efc1be82c51a161d9c0788e1f0442195c1a38bc704de1092071c81f074a0d7c5c78e0681371e1c2da881f0e021f545ea84c9139227544cc891d1e723a4c5ae40218ef609845258ebf07263d3c3af8021058d00ee01d830f013500ee04d803b01c62ff40008b1f07de0c145a487730f661e543f480cb07aa0e6c407880d18561c4c7338c2d1d2e3d6427b859b1bde3b4c4f640e3969e00ec537809b060a2a345a48a4b01a60d9c3468b4704b61a5c59f822d16f60b92052cc2117322e52042c52d163e021405282d4817704444b083f70a6e179c794409f8d46027a04dc09b0076045448483670173076400080b8813f1a642be409b813600ec5378a4b15562d2404f80bb151a034c158820f03b20d9c5738b0f0d2e1a343508b3f168e2bec076822d0c8a156447388ef005a34242b58b8513322e0c023845503ba04e406ac2f11b2502ee5a48a4b0176027a065c7731fba42e2061c5ef0292220a05dc617104a292c0ec8001163e1dcc5558ae7142a1ecc1f7812d0d2e1a343508b3f168e2bec322855901762cac2c0811112ce110c11c81e501861d5c071859f0b8e399c7ac86a50e261f7c1c08e9d074a0fdc398892b12fe130c310845d08423b9a061cb2b0222110c0f28967046e08e42ac8617104a000458f877315ce2c3c50a87b3017a0fdc44f8ea5018a034406381df10b23d644348c2d0346399c3088e2e817720943b987b30f26057c2ec85c71cce3d6438987df101a0e041fe409f969220940ec836700022c7c3b98aab15ce28543d987c70fd20fbc59b809f001a2da42e783b51eb22cac27b86010b3a051c05d8e9d07020ccc54688110562034c3948d070c6e15b457d40bb8f1207641b38df9074a0ae417c88f5170a22d44808913064a0ffc1218265104205cc4f180d11e11026e01d809b121239bc000811503b20da405cc699230e04b434f86a30efe2c7457c8337062e2ca489281110562034c683409b94de2aac5a78b4901aa2d247b88aab007629bc5a78dbf167e026c52586cf0b6a0d9c40f87d513aa24740ec8bd505520aac50a8b0f1d2621a44e7899111762d243228ae7142a1a84332866715f6109c113826d10b2031c0bd409b9496026c55540a58f2618140f58e2f02c1026e0008b37001a2d240ec81270d1a1a8474e8b4715f61134042855112ce08dc11c84430f7e191401680830f0e0b140008b37001a1fa48078b49163e1dec367836703b22b9c5878a150caa227c4598913131a272409c813d07f6) (q (ReplayFast.packedGroup 6 0x2d7c81782b10f4e2404193821710b2234c42a88df065233d41488249055a11f403c8856804304d4006c02117fa0032011c6f514190036010881715ce2c3c50a803b04c20fbc5a7800d060a2a341b28023006e2cdc42781e700fe3a74033803d1495008e01087e9026e0e8c5a7803b0042205c0068795060a2a341b282eb00022c7c5738b0f142a1fa41f7812d00461d7c3a5875d0f3e1efc3de87bb1d3a2b5c1d383a9011a2cdc4278041018a034c06b80c9138a292c2ed8529218610c421c8b3f0b0214b4181802502423e7470689a8808300843f480230f7e3a74046804080472d3c0108817001a0c14546836505d62b9c5878a150fd200dc59b806901a616d480380a5122a101414a802313aa31f416f88ef10da303427f8abe80470a540698365177622ec17282df181a2afc15a8023012a06b4777406980420fbc01b884f166e0e8c5a7803b102e00343ca8305151a0d945878a1504c2292c0338e9d0f4e0acc1d383a900d22cac2a780bb01ae03240418c210b62168c04282dd11de2d8c5c18987122e10145ae90dd0bce205438b8b470132337409e852f1a99021659b8ae7161e285434b90a7167d020e2a78b4f0076008440b800d0f2a0c145468365041e2c3c50a8261139227544e9891d10e2261c2028b5d0132028486e813d0c52179c2f4852f0b6220545d4871719ba2d1a034c03b001a00841f78037109e292c0338e9d07520e9c5a787a7166e205c1828a8d06ca0bac0008ae7161e28543f4852d0082035c0648025184216c42d18697167e3e74716885909e608a46a6402581922c3c50a826113aa274c48e8871130e10145ae809900d2009409e4069814204cc08c90dd0c5222642c389770bf901065a7802107de213c59b803b102e00341828a8d06ca2c3c50a8261024e00962ac9122801b2d3c010881700022c7c5738b0f142a00ec13087e915560094006875f0f7e3a741d2807f151a3d3c52580e3201d00963f48136801b2aac5a78021102e000458f8ae7161e285401d826107de01040128a8d06ca01fc03d84b91d3a041c088800d14962cac42783831eaa28748988068804b2aac5a7881700022c7c3bd802507fe244c48a8917170a23fc45a8b8d1146402c59b808501062cac088854f0271020e3c984f5010502160008b1f0ef62b9c50a8261018a342c74e87a705720ca419380b1047e021452585b51a3203443ea82f70d56086414c8ae88107020c74e87a705720c9c11f8085149616d40bd87d5009a1b14143408587263d3c89682828107285c13081cb0106051c55f40838ef60df41628d0b0ece0d1c1108e1e80832aac5a7802100022c7c01d83ef07460e9474e8083151a0d9401b8b37109e010459581110a9e018c0698a4b07063d54741806993521cb47f8406391d22dca020c03b00022c7c0418a8d074a3a741d180210082034c52583831eaa3a0c4d48ff11f4a1b743938dc915ad01063c9803b05620d941d28e9d0042205c0008b1f15ce2c3c50b8a1516e623bc5b1886d122e273c20283f1013202546848d13181a15140838a4b025e018c1c18f55175a2b5c24486dd1fe100de8058021807600843ca8037060a2a345a48001163e1ecc04d83851d3a1fa47d08a4b01a607643b986eb185a2da42cf8e67166e354471784c30bce1a8457d85590c423eac6824037806e2d2201ec0d30b6a033a01bc03b00422d3c1828a8d0f2a000458f812d0082076406980691656021401e881f166e00dc3af874b0eba1efc3de87bb1d3a2b5c0b08b950dda135407f88ef0e622e0c3ff8458806f2d3c042803d103e2cdc0968001007600841828a8d00820764069806902d60d945878a17142a098401b80f101220f7c74e87a705662e544738b6311fe245c193832907f60524139403d825a000401d8021060a2a3402081d901a601a41b28ae7161e2854130807f019e3a742da87bf07be00f459b4085825a000401d8021169e0c14546804103b2034c0348b2b02d61e5458f83a3010a207c59b8f6901e21d7c3a5875d0f7e1eec74e816115ae2e5407f88ef1b8a0c0a078c7951ed22d3c1828a1707de203401b803d0e260e7456b86ed1b7902160968001007600841828a8d00820764069806916560d9458f8b0f142a0984042874b0eba1efc3de87bb1d3a2b5c05281270b3e03fa042c3a3025a000401d8021060a2a3402081d901a601a459583650f2a203c05d85e71d3a00f459b85b50a9e401c4c08ba2807b0b2c3ca880d101e179c3898b2b060a2a341b2820f00022c7c50b86a102c200dc304812315f615441818107007a1d14683406982d60d943ca8a1707de021459b820d103e16d405280cf1d3a0e8c3df880d101e389c389860b15ae01a426c80aa808300ec0108305151a000458f8ae7161e28541308a4b00ce3a740788b3703ce207c020807e81e3285c07887bd0f762b5c376817d09aa1cc43ff847881e3174450b80f1006e08042708b8b1aa220243008d5915ad01fe15987a706ca0ffc489891511fe2d7c5c6832706522e5464b8c210f9e085c35580b10b16035c1194041949600ec0108795142e0e8c03f881f166e3da407887bb00822b5a078ca1701e101fe1d18a4b00fe2cac01d802100ce3a741828a8d06ca000458f8b0f142e2854130812d01f21d2c3ae87bd0f762b5c2ed86ed01fe049c0628a7d0a5210c42508581092a) (ReplayFast.packedGroup 6 0x129a103c207094d0a962ae84a6854715a425342a18aca129a14fc579094d0a6e31784a6852f18c425342958c6a129a148c4e1094d0a3e26e84a6850f136c253427d8c5a129a13dc609094d09e630084a684ef1814253427589aa129a139c5cd094d09be2ea84a684db174c253426989a2129a132c831094d098e2e884a683fb07f425342018402129a12dc5d7094d095e31584a68497212425342478ae2129a121c5cf094d08f641e84a68477211c2534235906a129a101c203094d08ce2b684a682432094090409d8eba1ed43db809c84572c3c34f8b0a844b0db45cf412180ae0472052c1210da9027e15983590f4e083c61080a5042227245c288ff1796027a110cdb90e1905ce026817280f30ae403c421f8c8a2fa210ecf77011d086e1ac8b60842f057c405409d8ee6238c04e421583520d0a109c36d224d08361ab82e283d70c6c18e8ac3144e046c0028b4c83cf0dc46374011802209447aa916883cb098437c412795860c6c5a440b1824e02c20f1c1271df500fe093803e83a7049c20a41d1824e387a0e7c12713d1072e09388508393049c20d41c7824e121a0e2c127091106ee0938418836f049c24041b5824e27da0d9c12707a106c60938d4a835f049c63441ad824e310a0d4c1270799023e093808e834f1a645a440bd86b602f20d1c3910bba313470187e2831b046c00289688313034c1b88b72830f1c641eb8810830b16e40708371030a0b8c4778b63172e273c67887d2830b1cfc3a28ce4824f049c50941838ce631720bec44f20a105c638f905082d31c6c82841658f2241420b0c68b20a1057e38b905082a319cc226413f85620d8c0708d22826f1dd45b341358b4e15da099c357227d04c60c1833e825f1e4c11d40d781ae3a12095c7530e9220fc60841278d3e285a012c7ad0049048e1c78fc88243016c49c41198f720dec41d87e0822b0acc1ac82dc820313d42b1852481ff1dcc5e140f9904a30b2078c10d039e04e2072c5290c061102071c1e106c61012068c6d90dca002a067c81f0b5a15d2064c1db07b5021e0648d94803f044406d82b1041e25544af8b8512c22eec438902105f634fc170813b0272069c14e801f012e2e9c0438443119e143a065c20f05661eb45d440c18ee6370406587b51ccd02f63d68329190e05240a58ad28177263c4638fbf017313c42778e251f321e62058c15b033e0ecc03589e881431ecc3b48c6c804b00940138c8706521fc4357821701622ba204fc025004e0eec3909009190e1fc4057821515d5026e3a48d0081331eec72b408d822217c201cc001025a00145908b2f00722d42042c75d0f6e1ed4294860300161102041d0b516f21d0c848407f901a01ee15186c280f31e9c5d4407381a63a92037cc0105c501a62f38edc80cf2e645d040419d2a1f4a01ec74b0ea20f2c77b403b86f6438a01cc30f013d00de159822d06aa0b72012c3bd064e0a6c3f840218906122c37d40198f721f8200bc48309161bfa006c3ad05523b8a002c0050076003401e830f0fd2208c09a8fa107de1ecc3b4801715621a7c05c8a48802f0e145de87e10b8e204a002c00d061e00f401d826107de01040028e9d157a005c04c8aa916960a7c00c81e71669005e01e80051d3a010400680210eda00ec130882d0ade1a8c34f86991552005c03385d102d60fbc55e8017018a035c0648bdf0a4613e427b84ab006e07345a58a1115c600945944037833205a431d4019874a01ec01c811116062b5403f401780d237da002c041007a00840068017000a026400c856f1669001601e801700820034010803b0d3e00dc002910f003301e40698a48800b1a7c3518aa90eda1a64416868f0d3e0fbc51987e91f8a01cc002801900cf034c08a4005800a1efc7b48067101e2034030806f0c12002c38e808e80e73e2403987650ec234ca01bc00d0d3e00f400b8041018a00dc887807995520fbc51980790a9e2ca201bc017008200f416b8021001a00ec09680830202004401b4083807a0034010876d105a1a3c1f787e91f8a031434f80171466010401d802f00ce2aa400ccb7314020062033c0070f7e3da4407880d04de019c00582550d6a0a1a033c4850b9a1304019824d0eca0d2200cc2b10032001410783a318d240840488b0315aa077459340378eda1a6409683ef05ae1fa47e286a3105a031451987bf020213e41698767006e1adc35e86c1101a04ac14383a30a4201342cf918716e62814477811110da29040ec817a802f010401e8021001a00ec1f7812d1eaa0e0c041856f00ce026c04c801700d60214050808d001502860358f8a81370e0c16981ba81331a7c00640858b92374a033c0670fd5020e01e800d0d3e020c1b28b4a810700ec0068021007a01043ce808280e701cc7c440839eaa1db434f869901062cd4033863903ce1efc3f48fc50d1e1a8c04c8f89010a13e44f9841881330e0c0358035126a023612a8282810b3e2427c897b131225bc060895080cf03ec03340838d321a7c1c18f550f7e1fa47e2882d0ba21a8c34780830a4612ac7f3828d033e0a0c6d4833b1019020e06280fb01de25ec4c489b5134e25bc4a8864502220d9405e8a0480f3079c031806982222ca2033c1e7018a03bc4c489b5134e04442a7836500c50106006812d013e008201ec0e5001900de34786990cb500961d2902111ea))))) (q (q (q (ReplayFast.packedGroup 6 0xa0405b407784c201da12ac255016d094e12980b6892b098437e449384c21bfa248c2610df501ae03580b684a3094405b4399873202da03ac26100e90976130825c85130a2405b407180e202da246c6f5016d0a1614280b6851b0a3405b43a184c20e82244c6dd016d121e37680b6890b1bac05b4385870a02da1c6c38d016d0e0e1c180b686071e4c18144038746100c0d4448185460b1a0f9c7a70b7214644af89591776273c10681f30cc230120f9c959139e25541148231041e1e9c1598c0517521b1c36681f283d707ac5a4424d849a02da141c283016d11fe0fa832c872b0e5405b447d85760b1a229c7410a0e13b4275845300dd11ee3228cd108ca26321bec69f145100a61be87bf0eea00a21eec3dd016d11e637380b6875309dc1d444778ee6176407c437786ee102a108c211022a027c2d183b085ff0a1c17f44738f421b3c3e94471855a11be1368ad684230ac4108441186ee1f0c10182b502b60674017806508210ec65b189cf11ce23fc5c282b110321e841dd83591842086c39085b1076111b6236826d0a2d11b6589825b12e111ae1438265058111a615c83bb190d119e3df81af10290f0e3c38b85133219fc33e8703078634e2232c785088625844cc8e550b4106c60d8880e88c70ddc05b44618b6a18921c7c5b5071d0fee1f08340871f07845ea403d86ee00f2100c38f016d012626689bf009107a636486d106fd07560ea81e906a507ce27684eb079906de1ad87ad1ea6107c1fd412783e6080208cc119024e2b141c8846083470b4450e89c2824f0c6c85141198c3a02161fc808507220472042c11d0232021207ec55914510216228808506222a2a042c7730bba20fc65080fd0109046608e811908a2021441f8126810b1dcc2ee81a70fc602146264119823a177405b8461023220ec74d81a70fc6313436287b50f6e06dc00a86e90e22068c47680371679068e5ba810f034506de07780fb036e3a7a230c4491691117e21a8aaa82430484561445980361f7a22bc7a507790c3e3a080b885cf122c00d42c384ca0c3a0e7d0f501e6073a15ec8410fc507463d187a506a1061e15e889a804b04540128b948307210418040e59066061c0fb82cc80130b0c3bd87950ece090c6f58301081e00240e881830cde14a2004c77b0012194c17380e485bf099416f445380b60d42227c01f20a502f62e387b709ee30ba05bc90914dd015605b811109e5014602a8051057202f2020c44f0652162c2c78040889f240c47f893d139216243e9444d8e0a09144628907190d112e26f80aa8893048406044478576167221fc6c70d9a0292003c0071f1110e601990b10a4910de2a88c46886b0c24186c30d086328a42188ac4886723bc4768b9716ea3d2a218c11b000a2d4200bc4e5002d10be13c82ad059910ae0a68149073d10a621086d11b550836159820c817b107c05e4425849608ec5a4441b8b260b62075c0eb163d1066388907683eb08140fa808e87531e4c15182df101602a41d482c6873709841cd43018ee60c0220bc749082b202c40783a9836206bc15383f281d31efc1c180e91d0606bc1f083e303f2356a178c2cd058e0a1c2bf429d84660a1c15f413b8496102a078c4f1022614ca017c19b005e0672040c0830d8e2d7c4c78b8d05ba3cdc76d8080812f0bc414e80d316e623bc5c180f10276018c04b83a882331da408c44138352102a208c1cf0429037e5b7898f0a22146427584ed01be143411383cc881f1dcc12187dc84030804047440d84f2085a202c2ad04da2322201c09103b90ff616384a3059d0fee0a5814d07990fe68508b1e87e30a8416043eb86d62eca0fbc1f70412023a1f4c291059d084640c821087cf2ddc0ae43e58f4e2e6a16fc79304ee203a15bd02f11da2d8c5ba89cf195e19aa03ec37100f908461b885b5042102ce107805b0cc20adc5d480b305bd0f6e0a580c702e9085e0b2821687ab35143ef43d18dc2323a0f6c20f05660b7c4738b851c12333c60d8465176a0edc04b81ec845713a42a48512810308ac04040a58456029205cc22b0171007e115801e817708ac05d40bd845602f20b6c22b02d90f361158b6a879708ac21a41dd845607721e3c22b16b90f16115857a878308ac71643bf84563e721dec22b1f310ee61158f6c876b08ac77e43b384560fc21d8c22b1c450eae1158e24875308ac1e243a784560ee20f6c22b03d90e7e1158be0873b08ac23f4393845621721bfc22b129d0d7e115893e868b08ac1a24353845622121a8c22b12710d3e1158cec866f271c58f432d84ea0afa183c841060d069e34b81a68657046c4d243258f2609dc151853886470a3c10482ce863f09cc15f431d84ea09cc1604317852206b2054c2c701520b02187c79304ee38ba183c26d0fc50c1612182c1050e1b8c3948c2f0eae202a181c27710150c0612187e085ff0a7c10382be83bb1e1c0ee42f58776313a0b1c20f02c50bce3c2904a81db0d84076409d846602720c3c833030d048641f812085df185c2c142ed8c2e178a174c6170bc10b9630b858085c3185c42742db8c2e138a16cc6170c210b3e31f84a6859b18f425342c78c76129a160c637094d0afe32084a6840b081425342098412129a0f9c1f3094d07d60fa84a683ef07dc25342bb8bfe129a15ac5c5094d0ab62e184a68557170425342a98c66) (ReplayFast.packedGroup 6 0x1ecc40788110e921ca461640158f2a06c2009c69f158a1ecc11e821700120a1c0a8829704ea017c0c6812f001208f43d98297052a1a7c178872f075d002602f87b3047a002440788110eae1c6400a8013011e00a415481f50372349c2ce818c805308f434f805f059a10bc23740138a8a1ecc00482df047a203c40880150f2a017c3e38013059a10bc2cf825b04da11b412180310016232454f84e9027e02ac54080770655004e3d98009047a203c40887490552004a00ac749047a017c03680138e4a30b2004c98300fe022c3d9823d042e151402f87c700120004504829f054608145be82cd085e167c12d826d08da00c4274801316da1e5405b86971c81004e00980150f660f7c54f813f15020b14014838104ba45a2004c07f00be08f40048247040a1014166400980be08f434f800907862c7a004c07f01161ecc11e821700be1a7c3748485031a10bc0938009163e0c0419984bc80131ecc5b68b1f060208cc27b8009073501fe02f87b3047a1a7c03f8b1f0602090c1d7824704420b3437481bd0416060408c84bd031901fe02f869f08e208f44c180011412050c166406d855a09b44d2405f8f6608f438986db00da202c3a48c2d00fe0a5c02f40998d422df203fc713047a01b4408807f07d206b203fc23d0e261ecc036880b0f2a1a7c55587b3047a01b410b87130d3e1b6c1d7881107aa202c3aa86c306622c7c01a8fd30f2a0fcc167828716fa110c2a484e909861d24616825b088a167c3528ae7142a2b1409f826b0656069c59f84230c8a10a422e80df125901b636d8713047a1cc413d86db0f6608f413e829101f2023c3a6874900fd017e11e86db0e6100d611e87b3060617ca018c2ad04da432a001c2d305a2000c20889a8800710445f68035082200c404c80f30ebe1d640018cc302024034407403587de10440d18411013200d40e780f3070e439c005810117fa04c201ac3ef0062104404c80f30ebe1d640018cc30202203c40a872b05c100c620880d1013203cc16882c50eca1d7c3ac8751055e1d8c5f783ef033209ac0e9810100be065c01a806d006207944e1859f032a164c0c5800b067e1afc4068817169e15d459f403581e60264090859f00be074c1628bef01a206641358411055e2d3c0f18575167e10f401a405f81e602640e98101058a2fbc1f780d1033209ac208875f0eb21d441578763169e2c7c02f80cf167e0794090859305d210ec256867083cb01b401886970ce20b84761849480bf10445a481d304f602643af875904ca00fc02f82910155078e0808759102e207c5a48d6904f2002c036826f0241074e208802b80562fba0d1c191198506665f7809901e61d7c3a88387039e439c00581eb0db61f7c4128056832f098c12381d282631d7c3a88d650fbd04860d08335033104060d7832f06723e42068c38300d603cc04c8197067a0a0a04cc1e3096e02640fc81fd03de07ec0d381eb0d3e2cfc5a782cb058a09ac11684ab055e1b3c5628aab01a20adc26d8575083a167c0d14099813207ec3a890bd12da04843a883870ebe040479781ea8203069c3a883870ebe026485e87e5026207e40f7805702021242098c75f0ea212c4259800a82031d7c3ac8825007d03463af8759102e207431c803f198502660f181f90eb2136466181af01320bf43a881e304b207e426c8cc3035e04c407981fd03de122c3ac84d508ce0b6408080990ebe1d8c36181fb058a0abc068869f0d32079425bc38300d612da068c48b05c2122406884db958a2a345a78b1f019e2cfa26cc1fb097d13560f1871503d5064608d8ac48263064409844d383520cfa0c2c22d0309134621182e300de23bc3a08b971f591336322816089972fc45f444c181c2084a1cec39d11a912fe08d811c81eb03d4222449b871a111223ec2ad08f911ee131844488ef034c222440f840611121f4c20907d10f76420840e875f37ac20743ad80b607421cac69f215d0cae24283950eea1f7c3da87b7198a0f7418884bf065504e615f82cd057615fa085c10b018e04e2033c3af075a0ac41e380670765113e06d85b906e214645d88d2a863b0eec74e40338a4200cc220848304ea0c7475782be834b1b3c21180db045a069482987450e8227d47ca41a5845a1b3c4af895b17762dd40d28f9483db036c0f643bf806e3a720e8c3bf1f360742213c4230aa607ca0c2c6cf03090f0e3f48cdb08ee0632110c7b3090a103a089c4430562191410787e906c208b4076856b11ce109c5c2899907860be433c82370472044c1104049884619142a48443016e119423d849b12563224024845c885b1544274844e83e703840f9407d81a601f20c6c0150319094e32c82530d85104634f81ea81b310b406c8cc6831b004c005818d135d02de2748645084611948b64029805202da1bbc377016d098620880b6802f098400b402184c2008208cc261023102161308084897f288405b43d187a202da074c0e9016d12e66a880b68023004405b4123824602da095c12b016d00f601e80b6816302c405b44b79fce02da011c023016d100620080b6896b266c05b44b3912a02da029c053016d12c630d80b68957098452b44a99eaa02da253cd7b016d12966c380b68947394c05b44a194c202da24ecadf016d126669a80b6892f22e405b406580ca02da030c061016d093e12780b68503)) (q (ReplayFast.packedGroup 6 0x285416e80ed04621224361823f04aa3a743d383a5064e240c4c880b91279012634f830c804f1a8434f8191198609e43de84830cba00ac0098b1f055600bc12382c70152009c20a80f70882026a017c69f0861009e15582790f7a009c607402b8d3e092c0c8900e80271a7c57d84230a06004c473892b0056031419b80e1088a07f415a80491656152402682cd09860c640c88cc3038200ba026c2b504f2166c661819b03220e341bc83be80930aec240402b92aa239c34f8afb084600245a78b9519fe3a74595802b145206940008557158a146413085b9088900ae27d82bb0d3e00245a78b951d3a0a8c0da811f15560ac45b98f9506ca0e541308ac480271a7c57d8013145200ac34f8afb00920ad422280e10012004c5148b4f072a16542cb802f02a219141928b2b08ca21cc3ca8aaa80931a7c0098a2912c2012474e87c3009a081c02f84450006056c1bc821503360a440a082be80bf1a7c0048b4f00be179c15d8b2b0b4241da02fc2cd058e0a442a281a9030a0dda026c7c30d3e00245a78191158a330c13c802f0752191459584e90a9211943ab879513fa2aac22285b9027d012634f80131452083c0048b4f0f4e0acc024819119861ef401783a90c8a0a2c59540498d3e004c18c8a28806b16dc36687d2805f1ef4206401391fe2e142118585041e1a7c0048b4f142a2b9c0d2800101b6155c562843515560ac422784450406098425182b5071a3a741d183590f4e2e54704832913760c9c2b988ed028e053c10c819d115a2164026805b008a217a004c69f047a004c3db82ad034e00d42508c9f0092017c5048b3f04d62c7c116802f1d3a0d546fd88ed16ea002457d8bf120ed00260048cc300be2824024869f163e004c3db823d055a00d464f826b094200bc74e83551bf6239c0d38b3f050e058432280cb09d201b4595402f80261edc11e82ad006a327c02f826b0d3e012419b84a1034e2cfc1168b1f005e1304675844507922aaa017c23d00260ab401a837b0fc61b143db84a1193e09ac34f81a7167e08b44768b75192a08f400982ad006a0dec3f186c502c2004c3db823d055a00d464f805f141209ac34f8049066e12840d38b3f163e00bc57d84450846155c219821280eb0dec209406d85760fc2017c23d00260ab43db803507221f843a787490406017c02484a109061a7c09c8291005e102c2cd815502b206cc178812505aa150a02fc319006900be1c8819d005e01d2024c035047a004c15681a700920bfc12380bc809300d400987b703060dec11e8c4d088a0f7436282ad193e128434f81a714122cfc1358e9d01a608b410688ed16ea043c5f440358d3e00240d14029848e11fa009c00919861a7c0c88013006a00a4222403b8e2a01ea01ac23d04b60e447f9402980261b6c3da83dd0d3e2c7c01486a115f6155c018c319141100a611e80130db61ed409b826b07ba1a7c58f80e100523a743da837b0db608f401d87511fde07dc3f1859f0f8e02fc09b826b07ba1a7c58f8ae707de10d45558be917de1a8409d82b114122bec6c5842308063ad428c4029847a004c36d87b5026e09ac1ee869f163e002466187c706ae0c645048031017e00a4116843504022aac1428dfb047e00ce47388ff08d100a61ab82b301c21a7c0144031847a004c36d87b5026e09ac1ab82b307ba1a7c58f80e102461a5c59f822d005313448914013847a1a7c7ac8ad704da0c1c7d481a709420d2c1bd838b088a2cfc74e826b045a0acc009820705fe0cb457d8545048e2c7c07084d080271a7c11e826d034e2cfc183838b04d60dec74e82b3094208b47d484450696123c50a8ae70012330c50480d305c6239c47788ed11fe2e5c5ba801500262c7c01880d9005206da018c26d09421a7c0d38b3f045a0acc17188ed16ea0054473848f142a2b9c0048cc30aae114c57d84cd0195004e183837b1d3a08f47d4844507160d2c13684a10d3e069c6938275091e00241ee8773013a1d7457d80130a8a00cc21c8bcd0c9a1cc2009c26b1412034c159801303ae011c68440138d3e069c59f826b045a0acc06982e311da2dd400a88e711fe002466187ad142a2b9c00980298776117a00ac6470d92199a009c3271ea60904215400f86960e4423b8b7280131a7c007800904f23d62004c013001208f407283170051004e007869f055a3d62007c009063200243d983af047a004c6b881f7002a1a840074015802608f40048d7103ee10bc02f869f08dd004e02f869f04ea004c1568ad68027002414881ad0f6608f407c80290e9209ec10e400f8d3e039415f82770afd002611e869f0012004c007826d04ea0cb46b881f506fa0014562400f80be00540074027858e02a420b4015802600243d9823d04f20ab416380a9082e03e2009c0090f6608f434f8f5904f20ab4182846b05820b1c0548029163e2bec2618729082a00d42a480308013017c34f800904f2004c3748ad680271ecc00482770d3e0ebc6a38be9001209dc34f8b2b0012095c07c87c7017e1a7c11e87b3075e2c7c004829f025a095c07c85e715f61d2426385a112c6263c024802717e100262a2805f0f6608f434f8009098609d41488287052e0054009824716fa00a458f803110161ca438c80f9011e1d3c0e1859d15ad00c611e87b31c0a085c34f8749100a30b401a86c508862cfc32283748053) (q (ReplayFast.packedGroup 6 0x42e4b383f7046e227c4c689c90216199422b87d2800f1d5c3a482c5035a0d241a08257034e329426785e5000e059a098c13102b1010674e86a10d8a167c004869f169e009c0748b3f01fe065456283690f4e1f4c4e78991139223fc5c284ad15ae1a9450a8ae715f610d45f48aab0c8a32543c382b9074a31c43328227045e010417c80b508420f320cac22b0323002434f8b4f004e03a410e8b3e82c3002434f8b4f004e03a459f80ff0d8a167c0c88311043609aa013c02b0d3e009c0c886a104420c4459f821704d5009e2cb859300561c940d681b30d3e0aac58f85970b2600ac0b0821308f22cfc01386a1032a004c189826a804f009c5f980008427122c00484ad0425088634f86a115f600245a7824b0d8a167c23c80e90b26165c15581e5163e0884115c31104d508861b980e102463a7411088ef16c62e5c4e7822b0fa62cac3d08185026606c2110cb7308bd0876362859f01fe086e116836f10cd085e34f82ab00262c7a10ac69f20c62822000c69f1412000456241f3884607ca0cac24b0d3e06b40d98195032e04cc0fb82910afe0b3a0cbc197032a023a109c6970925052e14080aa814f1dcc76340a38da216cc02c8421111d010e1dd87ad11ce23bc47688ff16ea11a47a9841f002a09040a58149029a0ef433686d104ce0f2c053804301450836004869f163e154c211820d06320cda106c485045a1b142198cea83d308b40708cc906da30ea0dac59f0b5e04be0e387e2814f0d4c1cf81e91c6501de27a82a5026602ec09781b480430d1c2cd82cd014e0a0a00cc2ad0f7206441bd87e3003200843a8803b00ed082e032819c82b305640d7420781a20944008815b068d08162a88d288407055c20041ff80e20a320fec181035d07ee0b2873082d705ac1cd41f982d60bb20fac16b0741059e0b58166833b0674222419f833e11120cdc19b088907c61cc844483df096c22241ed84de11120f2c2b50889078e0f8844480cb0194222418f831e11120c9c193088901ae035844481f703ec22241d783fe11120eac1f90889074e2ee8444839f0de422241c9872e11120e3c3910889070e1c4844481df03bc222407180e211120e0c5db088906f62ef844482b7056c222418b831611120a9c153088905fe0bf844482af055c22241bb8fd20fb20dcc815198506ce4058cc28363203c66141af901a330a0d6c8111985069e13d8cc2834708d4661416982d2330a0d0c3e1198506661f18cc2832f0f64661419587ae330a0c6c60b198505c60b88cc2830b0f3c6614183900e330a0c0c719198505963898cc282bf057c6614161900a330a0acc3df198505564198cc282872094661414182ca330a09fc7bd198504de3dd8cc282671e4c66141318f2a330a097c55f178901063d2804080a30d6c028412b8f5e1132093c00103d904961b5838e82470d641f2401f8a96007a090c0030ad5039615c80e4823f207c230411986e217c201cc11b0071044e34f8dc080230b44008410f8d3e1122078c78901e1030634f80c08203000c81740ff8d3e3f1a07cc201025503a634f8fb4819f1d5c3a4827d053639aa058c5bb04bd02864258a1480af09e4661404f9412001608d80051985000e02b800301f20d8c2228365069a0d841a5804f019e0b9c246818d0b96028474e84a9016203bc07d81c6819f03fc050c3f900022822001c0f906c611141a683610696033c0328e9d0006095417382888007015c1b0834d06c6111407c80cf1d3a03a40fc80650c32000c25480a10bbe42f40e481bb1d4e2b5a050c361069a0d8c22280f9019e3a7407481f909520d2c05084b4819f0d3474e8363088a000c07c87b906c20d2c0808153011e033c02b410186c6111400180f91be206bc02b40f986ca17b207bc359163e0cdc2d683e481e7037406683cc81d708b41b78cef173211ca012cbcb11fe0acc1ac820f004903961d282f680c3018414640df99660bdc14981d481b30bf466140d187061112067c24d07f502fe00481ea817b083c3d382b31b9d02ee13b8cc28173104459f408581a6036c0428444816f09ac5b98aaa813b2104156849c8137086c5f9407f8342111203dd009140204ca03bc463068101b6222838d033501a615082bb059d017e2e58444809b172422240498ea214aa01dc24d03ee102a019c027169100be1938329049205341ce402986b200cc08a402780561a7c0c88cc3004e00bc01482c3054609dc56b8275059e0b040fa84ad1ae100a634f845f0d3e448c5f480270d3e00ec56b8275165600bc0c88cc3158a083c0158009169e110c01f84870092268c5dd8d710051012622186450cf21c0c398402983ea121c32282750d3e083c01587310e0619e44d08945009200a419682cd163e1514034404984e609bc58f8e8f088900fe11683e719dd00ee5f4802b0d3e0644661804d1ad20e8c717827b0bce28540048b4f158a00bc595804915560ac43dd87130d4a083c57386450d422bec08984b90912094c148827d053600fc0478e9d00761e9c3a6876100be08dc05d89630b422c7c075852480bf264c73689ba809b1a7c0048b4f03222b141b28b2b00922aac66187bb0e261d540b286a115f601341148237205e36bc4c9404d8c8a0ac4352820f0d3e285402688e711da2dd40ae8fbf017212245d486c30f4e095474e404d85621a941b2820f0d3e) (ReplayFast.packedGroup 6 0x3e8c264854d0bfa047a024c81f18423a740018f070d9a1b1c362845f0142040c07a819301a20124052828d015a01ac4d44049903e000c3e8873b1e0e0dfc10782b10242020420e891511ea26041da80a907fe0ecc0488fa30082151402440459c9a09ac00181eb103e020c02280ab01310116726826b045208c4001841108be02840818a0903d6207c2da8045139227545c28bbb006e2dca022c5b501ea167c04d81d11d3a016c0c980d1015a26a400580448157393413582290462000c208845f0142040c40f87d5139227544e98b85123a2eec45d89871d262dcc01b81e1024a37d4066806700b63e8c264809512ee153408f81770b1a17f201bce4d04d6104422f80a1020628240f580e7015a02bc4e083a51d3a064c06889a900d6002c146803700821cbc05540979c9a09ac208845f0142040c0f58097013102a61fa80de812f16b400182b1103e154c2118d8b0d2238f404b86c70d9a02941e08120812f1f5442189cf0e76338a03bcc4b02ed01b62a98c1880bb07243ba8cc501b206543ef805f0bee07aa00dc1f10fbe1f8402f801a808b042c01bc1d5008100ce05f8032806b082c082807e803f2854595826b1556007c58f40338bda07640198037006a02e4208845f142a2b9c188826b00da0dc403b8e9d012e2cac0468c47076e06244738b85041e38244768b7511de21b45c1896101a60dc410280f1008e01141a9834510fe25e42fc84750b520534698805d02f1025e05c8033006e104401a81d9062209ac03680771d3a285457381a3026606c409f813715ae311457d809703ee0ff42a282a503e62c7a04bc033006e104401a81a3035a06045a4407788be06244738b8506e20ac41078a1503460fbc1908505036204cc5958111011a0bec21b809680db02e4019841108be0c441358035081e01b424d803f083101b609d81ea806b02e4019803708220e8c0c2819703b200d4595845f0222061474e82b90f4e065c10483a30622101c0e0826b11ea0d640468dfd140a240458f80c5065211ec0a3819a806b3a74208845f05721e9c573831104d6083c1ac806d01a604640c4807711ce2d8c58f8b8511fe273c2dc82f7064e301401a8d3104320a64363802e80db02440d181a115f6015c152847b0151015e1ac820f025a0ae43d38a1515ce2c7c19b8557084637ec6f98e750ae6239c4778b63021a23d447f8b97139e0bdc1938135006a0a641dc403797ea02e401981d900da10442f380bb00ae050459580370642117c0d18afb0aa20c4413581f51aa601f201bc0b90066179c05d81d902820d7422f8b2b0346103c20581c304d6049c01b8b1f11ce23b423d896116ea059c14e81ea82cf02e411686cf08be1e240888afb0aa214cc3a0866682831b3c595845f0f12044450a81a307de3a74188850504d60dbc28082b1045a2c7c5cf88e711da2e145ba8c1b05f6045404b855115f632540a04115881e073c2054057817602e401981d900da1044595845f142a2b9c0d380570bce068c188817104d60dc4069808d0312239c47788ed12c22e0c5ba81151d3a311c078c7890222154410280f10a6614dc02384550e820e9c02d8668822b068c282846300760d0419f82d302cd01b601981851d3a01b405c81d9022a104422f81c111ea2d7c01b822a822b02ec138406d8066065c10481851d3a0e8c0ec80bb0bce02e40fe827108222b9c50a845f038204443c482b911ea23ec4a280f10a6613bc1158b5f00da10fc08a41fd8066076405d81fd0aa20c6c62341fd86362caa0ecc031006501b61ac87a716be24045c68b9506521f4c062814702de167c0364171881e126c205416984e60cb20a0c2330282068c0d781b102e205a40d3805703ee023c56b828f063d07061d1818509fa306a03bc107022201dc59541b9969e0c2c55641a1817604cc20781a305420c8c16782c7032e09a40f281b1026e2b5a093c20f01b6142c093419f8822117a019c033009e0472019c033017104c62088434808303440988041011d00ce18a826b082200ca0cec7730eda2d3a0cac77503921f820c9c5050295042e0988041021601fa0c8c505034207f20a5c2d1040d01d60ad820b033a06a4140833e807b1d4415687b7007a07dc03a8021051e052a00fc0db003e391a0c7c74f0ea21294142828d049e063c0c9818b00ca01ac047840b1a9e0712097c1ef025d060e3db8bd682c30704038807e82bf075c04741318a0a066409840418a0a0684020415982860caa0a9c15f028206e2098c0d102a60d0a085c065011d028e26280a281d31a7c5a782e50011031e1528b2a801701ac07d87650ea20a34141860309120cf4005804d033d01061268340804f11ec152840f0de601fa003c4ad0d3e2b9c50a802b004e03fc56b80e90d4a1ae435a86b7167e05840c8826b032a2b1402082c502622aac3508afb000e06cc2f380bb16561e24085847b0ef61d9c2738be9062a191450481d9005a154408889671d463aa411b82390e1a031c6dc410b8d3e2c7c18a8000800f1a7c3508afb005612b40138ad70d721ad40b0804102622aac0c8826b00122d3c07f8195158a0da40748b3f0d761a9450a86c50b3e050409986451656001c1d181990342060c047829102162c7c21184e90a923ac2085c4430c8a167c23d81590a8a091c50481d9021505662218645059e0c540e68a090aa2)))) (q (q (ReplayFast.packedGroup 6 0x110c44383aa800700043d680b90c8a04ac64a898d132223fc19481b702de1084001400b8bda104405c8b49001209ac0028be90016448a006cb49163e20fc0604005817209ac11680010236047420881eb08be0ac400285ed001a00ac2078017163e11ec653801b11ce3a745c2811506320e8c0d48a090522408406382be803700041dd836f056202e41168ca701d600fc0148d8511ce162c1208b8511fe0bd439088cb016a06ac7144017801a07ac13580050bda104422f800102360474207802b056202e41168103194e03ac473859f0b4e16dc5c280171d3a045418c83a30352282414881a520420afc57d82a11655005e05c822d0562329c4738b8500020eec39080291b0a091405a81ab029e22c41af400d84d600142f6836f000207ac05c8819184a273c4c8815d17d1001613584110002046c08e81eb086a02e41168009107e071c18c86a1002d000601b826b001a001400d8001006602e400e8411086a034c1b881db0b6a104408180a11692400405b815511ce23bc5b18b8310da273c03981751656051c09980471d3a14140c28463094e0ddc0c88343036206fc169818d011e26a407f8060808f034c0ed8c0d06e216d40ba82b1041e1e9c1ed8123029a02c43638be906fe0e4c322887700f2224421385551a1a362c049804a808b05fc19f404181f626a200ec01b0002126c006812d0172001420881eb08be10d40aa801d1d3a010420581e303ae023c0c086a1000205540d6801b0936001401980470d8a03fc24380f7027e013427b818d035e1d2402240478e6207fc16d4041803a3a741ac87a70562126c1d1819708120244032844b17b2015c020804d01fe0a32020c065041601fc0a380c50652360c05b401d830a126c0aa801d08161d640eb8040801b00c40004005806e00142f6801b000220a466282010ee6029c22c40058bda001400d8001001a00cc20c83f9061216bc100841103d6282424284a101f2007c35082ef02a20f4c14684af03f10036000801b008e126c20881eb0bda121466284a1001a063c5124047905e20a45a740398746354a00dc01b083100de18880008037000418880b900361044016c26b08be00fc5a7401d82aa14140c281cf0322102c0d881bf02bd006e002800107de00cc05c8bf5003607ac135836d045a083c322869f17b2040c504845f01fa00b404281db05620894064806f00c6239c0238455170a266406a81dc803702e40198001000a2fd4414826b045a071c18481eb002f09ac34f80c117b240041068015066e2c7c0da8ec0802b09ac22f833719d500363ef811300be17da005c22d0b5e07a43a2806c800b0c64000c0010239000e02c84c5093d00060028017000600cc05c800117ea0d9c0f081eb0822040c5ec845f169e207c36780370b6a27544e789d3123a21c44c88987062a282407e83eb0e022e8c7d1805b001a0e8c2f38e9d0a0a054c3228c950cca00b4113845b069e04f2000c005002e000c01980150eea1f1c1b381e103d6104406c8a090002117c21a83f9018200e41c0852d0a9e044474e8cf505720e9460d88fb170604f4752801d018a030c0b6845101d2002c0ef85f6802b0c54002400b998a1f740c1800b1cce02245b681650091002e66287dd0bb2399c16d81fa800b00145048017000600cc05c80150822040c0508b4f0016117a00ac26b00360fe40f5810f02d62fa40f5810f01b208b4208845f020223b45ba88e7133225845c28a150ee6331432286a117b2054464a8fbf0146005436287dd1cce0594027875502661b0c59583310a9a264c0d682370bce0eac179404f835e06cc1d181991382106c0838f488037067c13582b103d607a404c40178036017408e8005141202e4001826b045a047400d8cc503d61a7c0a1845f01da23b45ba804f0ee6074c07a87dd0d8a17dc00b841d043e19aa027c11d0d3e117c07688ed16ea08b41fc86a109962f6200dc11d0036013a02dc3a50f4e088a00dc0b90066000c08e8411020602845a7845f062a002e1b4881f04d603b41588b630aea245c4e785b10b463d341e24003806602e4005811d003607ac242814317d205642088cc50142117c21a826b00b60e1474e800307f21dcc3ee85d91cce059439886a105b602245b681af035a04cc20d400380061e1c0f085af1d1e038447388ef16c62e14436891701ca135c0bd8c290472052404a83c680b7104422f81eb01820fe474788ef172e332c04c401b83d6050c2428411198a07c400d87e30e9206f402f8ad7086a059402d8731035e1a845b682da80b707c40c9805b038a0b4c101405b80d6125a024c1af035a04cc16c404585ca39aa005c11d000a17b408e8033001602e201bc81f0b6a0dac3ea400b812e0fe460a80450d9a1b1c726826b0006083c208845f056202840818a0903d6207c01b859f0b6a168c3e580f506a2012400589c913aa2eec059810080931b34363820f05622d7c0408b730cc20514052400b86fe207c48a88f5076a02a41ff83b3074a024474e804101a2002c0e54037808a1b343638e4d04d6000c208845f0142040c504881f009227244ea89d3170a24745dd88bb130e04045b98231045200dc0f080e31bea03cc03384c9012a01da024c6cd0d8e000c22f80a10206207c783804900b6401c040822901e5016e001881f1e0e0e4c4bc891513023a4c1da8df50766) (ReplayFast.packedGroup 5 0x126c14240098006000408d811d0016126c004845f04760c2c0dc8fe303de04bc3f087b707a10026000811b023a0c6c0018001002e046c08e822b05620bac504800b081e126c05c8b4f001221040f7812f08161274011848d07461d343a4874b0e9e01d46b58e9d03761eb404582a70032007c595817d09d209fa00fc2a108f9006625d81388017000408d811d0636117c00584110002046c08e822b145202e40f586a1042a2bec211844e8017002c000811b023a007c18d845f0006000408d811d0456282423180b9142a2d3c011800910821ee41568019013a00f420481a90ea21d3c57d8021085a0cec2238b2a803f000408d811d0636000c000811b023a118c5a782bd00a611c2005ce9d0172002c2dc800504d603845ca812311ce1b1c36688ff017a104400f845e800b0014000401f85660d5c00087ad00060eec03d84690532086401740118f82004200ec0ef0081006e0a584990f861f040388ad6802f000425f831903d6002c208845f086a0c4435080a102062f645f4826b056228a400087830496000c3d080b90a0619140a8801d1656006c00b818906e2034c47388ef11da2e1447f8ba910da2dd47df801f1d3a100c09d803b039a0cfc141814702e5007e1dd87212012007c194401b8172191415880010f42000c1a5849b08c6006c0698e9d11ce23b40b183bb170a23fc5ba811913760ca47df801f821208dc0a68116803b02e432282b100021e0c3d080030aa2044422189670e8e08dc00e801f02e20e8c81083f711f2239c4c6894301ae19e4382830e803f0dc403e80390119007600180010696126c231831d0119005e27a82a50496005a00dc34b0252126a00bc47b081e009c0b482c7057e033c76f4015882207ac5f480010236047405c8645188e08ac05c8b1f0846000422f8783002e16b40078a29142a2b9c40c87a100060b5c19b82b1197a0b244aa895f0d8e1b340c38ba9177613ac0528014802f104420c8b4f03d6000c000811b023a08040078a29086a2c7c24284a101f220fc0da832b003e1a840a882ef07a60a34257906d03f22b5c0c787de801f000408d8bee801702fc2f640038002000c002c11b06220472001c41116922fa405c80030f8e00b2001c41104d617b4000811b023a002c006837b1d3a0acc3d680b916922fa43228b1f033a0024002836d0142040c22f83bb00062824069800f03b6281447388ef11fe032c436846900a20ca4122817b029a16cc02a83508007000422f83bb169209ac15987ad01722fa43228009000a0db4116820f0142040c3508bd9008633ac06280dd00061b4436481b71206264449e866909ce107429385631656)) (q (ReplayFast.packedGroup 3 0xeec1ac8211013e168c1d88025010e27241d64015801205840268ad68027126c0f181d70352023c126804505110046001849b001e1044006400f8a06002e00a8007802e0fe400780010236047418d845f0002046c08e8425000d002603f819b00e201ac0ab815b15ae00444d4400780121f1c000801702360474005840f0006126c0b8831100263a740d480650032007c0f680070dee0954141401f80ca082c19d828280330194144806104aa00d40f681e515ad004e514800102360474005840f00060c4413580db001202e41ac8b95024e239c59588ff08d208fc0f5801901fe004c14380688033000408d811d0006) (q (ReplayFast.packedGroup 2 0x9ac00384bf001e000c5a782010019001e00084bf0012001c0f389d5177606240184009800212fc0818011026217b480080070002206405c80030062002c188826b082207ac05080170936006c00e800903c6075c009808f035203fc126815b067d002624d8009002a122412a828900ca062c26940179d3a) (ReplayFast.packedGroup 0 0xf58697026240042088001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313460 : (runProg 6 (evenMask 217) (s2313460,get4 s2313460 0) p2313460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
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
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h56 h58 h60 h84 h92 h116
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2313460 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3253,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z799,Z3922,Z799,Z799⟩,Z1630,Z2411⟩,⟨⟨(R u7 Z314 7),Z3375,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1112,Z4024,Z1112,Z1112⟩,(R u101 Z1890 101),(R u116 Z2626 116)⟩,⟨⟨Z487,Z3591,Z487,Z487⟩,⟨Z1379,Z4115,Z1379,Z1379⟩,Z2112,Z2805⟩,⟨⟨Z681,Z3759,Z681,Z681⟩,Z1533,Z2274,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3285 u56 56) u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z856 65),Z3946,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1724,Z2457⟩,⟨⟨(R u7 Z344 7),Z3433,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),Z4042,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u101 Z1932 101),(R u116 (R u84 Z2692 84) 116)⟩,⟨⟨Z535,Z3632,Z535,Z535⟩,⟨Z1447,Z4139,Z1447,Z1447⟩,Z2164,Z2855⟩,⟨⟨Z704,Z3791,Z704,Z704⟩,Z1551,Z2330,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3306,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1025,Z3972,Z1025,Z1025⟩,Z1761,Z2487⟩,⟨⟨(R u65 Z424 65),Z3469,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1254 57),Z4069,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u101 (R u71 Z2000 71) 101),(R u101 Z2745 101)⟩,⟨⟨(R u92 Z588 92),Z3674,(R u92 Z588 92),(R u92 Z588 92)⟩,⟨Z1495,Z4156,Z1495,Z1495⟩,Z2221,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z742 71),Z3854,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1571,Z2356,(R u121 Z3149 121)⟩⟩,⟨⟨⟨Z285,Z3327,Z285,Z285⟩,⟨Z1076,Z4007,Z1076,Z1076⟩,(R Z1841 u52 52),Z2548⟩,⟨⟨Z459,Z3547,Z459,Z459⟩,⟨(R (R Z1312 u28 28) u58 58),Z4094,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2057,Z2788⟩,⟨⟨Z641,Z3716,Z641,Z641⟩,Z1511,Z2252,(R u121 Z2942 121)⟩,⟨⟨Z774,Z3886,Z774,Z774⟩,Z1594,Z2376,Z3207⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3257,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z804,Z3926,Z804,Z804⟩,(R u92 Z1638 92),Z2418⟩,⟨⟨(R u71 Z320 71),Z3386,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1126 u88 88),Z4028,(R Z1126 u88 88),(R Z1126 u88 88)⟩,(R u101 Z1899 101),(R u116 Z2678 116)⟩,⟨⟨Z496,Z3604,Z496,Z496⟩,⟨(R u92 (R u84 Z1425 84) 92),Z4121,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,Z2122,Z2824⟩,⟨⟨Z686,Z3763,Z686,Z686⟩,Z1538,(R u37 Z2281 37),(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3294,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z873,(R Z3957 u60 60),Z873,Z873⟩,Z1729,Z2461⟩,⟨⟨(R u71 Z369 71),Z3439,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1184,(R Z4046 u56 56),Z1184,Z1184⟩,(R u101 Z1937 101),(R u37 Z2706 37)⟩,⟨⟨Z544,Z3651,Z544,Z544⟩,⟨Z1470,(R Z4143 u56 56),Z1470,Z1470⟩,Z2168,Z2888⟩,⟨⟨(R u7 Z714 7),Z3809,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1556,Z2339,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3310,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1046 u5 5),(R Z3976 u56 56),(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z1799,(R u57 Z2497 57)⟩,⟨⟨Z443,Z3488,Z443,Z443⟩,⟨(R u121 Z1271 121),Z4078,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2029,Z2760⟩,⟨⟨Z602,Z3690,Z602,Z602⟩,⟨Z1499,(R (R Z4162 u56 56) u60 60),Z1499,Z1499⟩,Z2225,(R u121 Z2930 121)⟩,⟨⟨(R u71 Z749 71),Z3873,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1580,Z2362,Z3161⟩⟩,⟨⟨⟨Z289,Z3334,Z289,Z289⟩,⟨Z1083,Z4011,Z1083,Z1083⟩,Z1849,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z467,Z3564,Z467,Z467⟩,⟨(R Z1339 u82 82),(R Z4098 u60 60),(R Z1339 u82 82),(R Z1339 u82 82)⟩,(R u57 Z2067 57),Z2793⟩,⟨⟨(R Z651 u69 69),Z3722,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1515,Z2256,(R u121 Z2973 121)⟩,⟨⟨Z778,Z3898,Z778,Z778⟩,Z1600,Z2383,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3261,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z810,(R Z3931 u56 56),Z810,Z810⟩,(R u37 (R u1 Z1677 1) 37),Z2430⟩,⟨⟨Z334,Z3401,Z334,Z334⟩,⟨(R u7 Z1132 7),Z4033,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u37 Z1906 37),(R u116 (R u84 Z2683 84) 116)⟩,⟨⟨Z503,Z3613,Z503,Z503⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z4127 u60 60),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,(R Z2138 u58 58),Z2833⟩,⟨⟨Z694,Z3778,Z694,Z694⟩,Z1542,Z2299,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3298,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z884,Z3964,Z884,Z884⟩,Z1749,Z2472⟩,⟨⟨(R u1 Z392 1),Z3449,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),Z4050,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z1957,(R u37 Z2719 37)⟩,⟨⟨Z548,Z3656,Z548,Z548⟩,⟨Z1475,Z4147,Z1475,Z1475⟩,Z2191,(R Z2909 u88 88)⟩,⟨⟨(R u7 Z722 7),Z3824,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1560,Z2343,(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z261,Z3317,Z261,Z261⟩,⟨Z1054,Z3999,Z1054,Z1054⟩,Z1818,(R u121 Z2519 121)⟩,⟨⟨Z451,Z3506,Z451,Z451⟩,⟨(R u121 Z1279 121),Z4085,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2048,Z2772⟩,⟨⟨(R Z625 u5 5),Z3703,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1503,(R Z4166 u60 60),Z1503,Z1503⟩,Z2232,(R u121 Z2934 121)⟩,⟨⟨Z761,Z3877,Z761,Z761⟩,Z1584,Z2368,(R Z3181 u58 58)⟩⟩,⟨⟨⟨Z293,Z3339,Z293,Z293⟩,⟨Z1090,Z4015,Z1090,Z1090⟩,(R u116 Z1861 116),(R Z2592 u82 82)⟩,⟨⟨Z476,Z3570,Z476,Z476⟩,⟨Z1358,Z4103,Z1358,Z1358⟩,(R u57 Z2080 57),Z2797⟩,⟨⟨Z665,Z3743,Z665,Z665⟩,Z1519,Z2262,(R u121 Z2977 121)⟩,⟨⟨Z787,Z3905,Z787,Z787⟩,Z1608,Z2392,Z3233⟩⟩⟩,⟨⟨⟨⟨Z35,Z3267,Z35,Z35⟩,⟨(R u1 Z823 1),Z3936,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u101 (R u65 Z1703 65) 101),Z2439⟩,⟨⟨(R u7 Z340 7),Z3425,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),Z4037,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u37 Z1912 37),(R u116 (R u84 Z2688 84) 116)⟩,⟨⟨Z519,Z3617,Z519,Z519⟩,⟨(R u92 (R u84 Z1437 84) 92),Z4132,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,(R Z2143 u58 58),Z2841⟩,⟨⟨Z700,Z3784,Z700,Z700⟩,Z1546,(R u101 Z2311 101),(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3302,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,Z3968,Z935,Z935⟩,Z1756,Z2483⟩,⟨⟨(R u1 Z405 1),Z3456,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1248 57),(R Z4062 u60 60),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u37 (R u7 Z1974 7) 37),(R u101 Z2734 101)⟩,⟨⟨(R Z569 u28 28),Z3665,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1485,Z4151,Z1485,Z1485⟩,Z2217,(R u57 Z2922 57)⟩,⟨⟨(R u71 Z733 71),Z3835,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1565,Z2348,(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z267,Z3322,Z267,Z267⟩,⟨Z1064,Z4003,Z1064,Z1064⟩,Z1827,(R u121 Z2532 121)⟩,⟨⟨Z455,Z3531,Z455,Z455⟩,⟨Z1293,Z4089,Z1293,Z1293⟩,Z2053,Z2780⟩,⟨⟨Z632,Z3710,Z632,Z632⟩,Z1507,Z2241,(R u121 Z2938 121)⟩,⟨⟨Z770,Z3881,Z770,Z770⟩,Z1589,Z2372,Z3198⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3353,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1098,Z4019,Z1098,Z1098⟩,(R u37 Z1880 37),(R Z2615 u52 52)⟩,⟨⟨Z483,Z3577,Z483,Z483⟩,⟨(R Z1364 u28 28),(R Z4110 u56 56),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u121 Z2100 121),Z2801⟩,⟨⟨Z677,Z3754,Z677,Z677⟩,Z1529,Z2267,(R u121 Z2981 121)⟩,⟨⟨Z795,Z3916,Z795,Z795⟩,Z1616,Z2406,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3254,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z800,Z3923,Z800,Z800⟩,(R Z1631 u28 28),Z2412⟩,⟨⟨(R u7 Z315 7),Z3382,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1123 u82 82) u88 88),Z4025,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,(R u101 Z1891 101),(R Z2646 u83 83)⟩,⟨⟨Z488,Z3593,Z488,Z488⟩,⟨(R Z1393 u83 83),Z4116,(R Z1393 u83 83),(R Z1393 u83 83)⟩,Z2117,Z2806⟩,⟨⟨Z682,Z3760,Z682,Z682⟩,Z1534,Z2275,(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3291,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z859 u82 82) u83 83),Z3947,(R (R Z859 u82 82) u83 83),(R (R Z859 u82 82) u83 83)⟩,Z1726,Z2458⟩,⟨⟨Z360,Z3434,Z360,Z360⟩,⟨(R u71 Z1169 71),Z4043,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u101 Z1933 101),(R u116 (R u84 Z2693 84) 116)⟩,⟨⟨Z538,Z3635,Z538,Z538⟩,⟨Z1462,Z4140,Z1462,Z1462⟩,Z2165,Z2858⟩,⟨⟨Z705,Z3792,Z705,Z705⟩,Z1553,Z2332,(R u57 Z3110 57)⟩⟩,⟨⟨⟨Z154,Z3307,Z154,Z154⟩,⟨Z1028,Z3973,Z1028,Z1028⟩,Z1773,Z2488⟩,⟨⟨Z436,Z3471,Z436,Z436⟩,⟨(R u121 Z1265 121),(R Z4075 u56 56),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2011,Z2748⟩,⟨⟨(R u92 Z591 92),Z3675,(R u92 Z591 92),(R u92 Z591 92)⟩,⟨Z1496,Z4157,Z1496,Z1496⟩,Z2222,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z745 71),Z3861,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1572,Z2358,(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z286,Z3328,Z286,Z286⟩,⟨Z1077,Z4008,Z1077,Z1077⟩,(R Z1842 u52 52),Z2560⟩,⟨⟨Z460,Z3550,Z460,Z460⟩,⟨(R Z1313 u58 58),(R Z4095 u56 56),(R Z1313 u58 58),(R Z1313 u58 58)⟩,Z2059,Z2790⟩,⟨⟨Z644,Z3718,Z644,Z644⟩,Z1512,Z2253,(R u121 Z2943 121)⟩,⟨⟨Z775,Z3889,Z775,Z775⟩,Z1595,Z2377,Z3208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3258,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z805,Z3927,Z805,Z805⟩,(R Z1656 u88 88),Z2420⟩,⟨⟨(R u71 Z321 71),Z3388,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1127 u82 82),(R Z4030 u56 56),(R Z1127 u82 82),(R Z1127 u82 82)⟩,(R u101 Z1901 101),(R u116 Z2679 116)⟩,⟨⟨Z497,Z3608,Z497,Z497⟩,⟨(R u92 Z1427 92),(R Z4124 u56 56),(R u92 Z1427 92),(R u92 Z1427 92)⟩,Z2124,(R Z2829 u56 56)⟩,⟨⟨Z687,Z3764,Z687,Z687⟩,Z1539,(R u37 Z2285 37),(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3295,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z881,Z3961,Z881,Z881⟩,Z1730,Z2462⟩,⟨⟨(R (R Z386 u68 68) u88 88),Z3443,(R (R Z386 u68 68) u88 88),(R (R Z386 u68 68) u88 88)⟩,⟨Z1196,(R Z4047 u60 60),Z1196,Z1196⟩,(R u101 Z1938 101),(R u37 Z2710 37)⟩,⟨⟨Z545,Z3652,Z545,Z545⟩,⟨Z1471,(R Z4144 u60 60),Z1471,Z1471⟩,Z2169,(R u116 Z2890 116)⟩,⟨⟨(R u7 Z716 7),Z3816,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1557,Z2340,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3313,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1050,(R Z3977 u60 60),Z1050,Z1050⟩,Z1813,(R u57 Z2499 57)⟩,⟨⟨Z444,Z3500,Z444,Z444⟩,⟨(R u121 Z1274 121),Z4079,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2034 u56 56),Z2762⟩,⟨⟨Z605,Z3691,Z605,Z605⟩,⟨Z1500,(R Z4163 u56 56),Z1500,Z1500⟩,Z2227,(R u121 Z2931 121)⟩,⟨⟨(R u71 Z751 71),Z3874,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1581,Z2365,Z3166⟩⟩,⟨⟨⟨Z290,Z3335,Z290,Z290⟩,⟨Z1087,Z4012,Z1087,Z1087⟩,(R u116 Z1850 116),(R Z2566 u58 58)⟩,⟨⟨Z470,Z3566,Z470,Z470⟩,⟨Z1341,Z4100,Z1341,Z1341⟩,(R u57 Z2070 57),Z2794⟩,⟨⟨Z652,Z3724,Z652,Z652⟩,Z1516,Z2258,(R u121 Z2974 121)⟩,⟨⟨Z780,Z3901,Z780,Z780⟩,Z1604,Z2385,Z3213⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3262,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z811,(R Z3932 u56 56),Z811,Z811⟩,(R u37 (R u1 Z1678 1) 37),Z2432⟩,⟨⟨(R u7 Z335 7),Z3412,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),Z4034,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u37 Z1907 37),(R u116 Z2684 116)⟩,⟨⟨Z509,Z3614,Z509,Z509⟩,⟨(R u92 Z1432 92),Z4129,(R u92 Z1432 92),(R u92 Z1432 92)⟩,(R Z2140 u58 58),Z2834⟩,⟨⟨Z696,Z3780,Z696,Z696⟩,Z1543,(R u101 Z2304 101),(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3299,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z887 u20 20),Z3965,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1751,Z2474⟩,⟨⟨(R u1 Z396 1),Z3451,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1242 57),Z4057,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u37 (R u7 Z1962 7) 37),Z2722⟩,⟨⟨Z550,Z3658,Z550,Z550⟩,⟨Z1476,Z4148,Z1476,Z1476⟩,Z2193,(R u57 Z2919 57)⟩,⟨⟨(R u7 Z723 7),Z3825,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1562,Z2344,(R u121 Z3132 121)⟩⟩,⟨⟨⟨Z262,Z3318,Z262,Z262⟩,⟨Z1056,Z4000,Z1056,Z1056⟩,Z1819,(R u121 Z2523 121)⟩,⟨⟨Z452,Z3521,Z452,Z452⟩,⟨(R u121 Z1280 121),Z4086,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2050,Z2773⟩,⟨⟨Z628,Z3706,Z628,Z628⟩,⟨Z1504,Z4167,Z1504,Z1504⟩,Z2234,(R u121 Z2935 121)⟩,⟨⟨Z764,Z3878,Z764,Z764⟩,Z1585,Z2369,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3341,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1091,Z4016,Z1091,Z1091⟩,(R u37 Z1873 37),Z2594⟩,⟨⟨Z477,Z3572,Z477,Z477⟩,⟨Z1360,Z4105,Z1360,Z1360⟩,Z2086,Z2798⟩,⟨⟨Z673,Z3746,Z673,Z673⟩,Z1520,Z2264,(R u121 Z2978 121)⟩,⟨⟨Z788,Z3906,Z788,Z788⟩,Z1609,Z2394,Z3234⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3268,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z827 1),Z3937,(R u1 Z827 1),(R u1 Z827 1)⟩,(R u101 (R u65 Z1704 65) 101),Z2442⟩,⟨⟨(R u7 Z341 7),Z3427,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),Z4038,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u37 Z1913 37),(R u116 (R u84 Z2689 84) 116)⟩,⟨⟨Z520,Z3618,Z520,Z520⟩,⟨(R u92 (R u84 Z1438 84) 92),Z4134,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,Z2156,Z2843⟩,⟨⟨Z701,Z3786,Z701,Z701⟩,Z1547,(R u101 Z2317 101),(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3303,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z940 u20 20),Z3969,(R Z940 u20 20),(R Z940 u20 20)⟩,Z1757,Z2484⟩,⟨⟨Z410,Z3458,Z410,Z410⟩,⟨(R u57 Z1250 57),Z4063,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u101 (R u71 Z1988 71) 101),(R u101 Z2736 101)⟩,⟨⟨(R Z570 u28 28),Z3666,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1487,Z4152,Z1487,Z1487⟩,Z2218,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z736 71),Z3837,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1566,Z2349,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3323,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1067,Z4004,Z1067,Z1067⟩,Z1831,Z2537⟩,⟨⟨Z456,Z3534,Z456,Z456⟩,⟨Z1305,Z4090,Z1305,Z1305⟩,Z2054,Z2781⟩,⟨⟨Z635,Z3712,Z635,Z635⟩,Z1508,(R Z2247 u60 60),(R u121 Z2939 121)⟩,⟨⟨Z771,Z3882,Z771,Z771⟩,Z1590,Z2373,Z3204⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3359,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1100,Z4020,Z1100,Z1100⟩,(R u37 Z1882 37),(R Z2616 u52 52)⟩,⟨⟨Z484,Z3578,Z484,Z484⟩,⟨(R Z1365 u28 28),(R Z4111 u60 60),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u121 Z2102 121),Z2802⟩,⟨⟨Z678,Z3756,Z678,Z678⟩,Z1530,Z2269,(R u121 Z2982 121)⟩,⟨⟨Z796,Z3919,Z796,Z796⟩,(R Z1627 u28 28),Z2407,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3255,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z802,Z3924,Z802,Z802⟩,(R Z1632 u28 28),Z2414⟩,⟨⟨(R u7 Z316 7),Z3384,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1124 u82 82) u88 88),Z4026,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,(R u101 Z1892 101),(R u116 Z2676 116)⟩,⟨⟨Z490,Z3595,Z490,Z490⟩,⟨(R u92 (R u84 Z1422 84) 92),Z4118,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,Z2118,Z2817⟩,⟨⟨Z683,Z3761,Z683,Z683⟩,Z1535,Z2276,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3292,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z869,Z3955,Z869,Z869⟩,Z1727,Z2459⟩,⟨⟨(R u71 Z362 71),Z3436,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),Z4044,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u101 Z1934 101),Z2700⟩,⟨⟨Z540,Z3641,Z540,Z540⟩,⟨Z1468,Z4141,Z1468,Z1468⟩,Z2166,(R u116 Z2886 116)⟩,⟨⟨(R u7 Z710 7),Z3806,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1554,Z2333,(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z156,Z3308,Z156,Z156⟩,⟨Z1032,Z3974,Z1032,Z1032⟩,Z1787,(R u57 Z2490 57)⟩,⟨⟨Z440,Z3477,Z440,Z440⟩,⟨(R u121 Z1268 121),(R Z4076 u60 60),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2022,Z2753⟩,⟨⟨(R Z594 u68 68),Z3677,(R Z594 u68 68),(R Z594 u68 68)⟩,⟨Z1497,(R Z4158 u56 56),Z1497,Z1497⟩,Z2223,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z746 71),Z3866,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1577,Z2359,Z3155⟩⟩,⟨⟨⟨Z287,Z3332,Z287,Z287⟩,⟨Z1079,Z4009,Z1079,Z1079⟩,(R Z1843 u52 52),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z461,Z3551,Z461,Z461⟩,⟨(R (R Z1314 u28 28) u58 58),(R Z4096 u56 56),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,Z2060,Z2791⟩,⟨⟨(R Z646 u69 69),Z3719,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1513,Z2254,(R u121 Z2944 121)⟩,⟨⟨Z776,Z3895,Z776,Z776⟩,Z1597,Z2380,Z3209⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3259,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z807,Z3928,Z807,Z807⟩,(R u37 (R u1 Z1666 1) 37),Z2424⟩,⟨⟨(R u71 Z330 71),Z3390,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z4031 u60 60),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,(R u101 (R Z1904 u69 69) 101),(R u116 (R u84 Z2680 84) 116)⟩,⟨⟨Z499,Z3609,Z499,Z499⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z4125 u56 56),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,Z2126,(R Z2830 u56 56)⟩,⟨⟨Z690,Z3775,Z690,Z690⟩,Z1540,(R u37 Z2291 37),(R u121 Z3028 121)⟩⟩,⟨⟨⟨Z61,Z3296,Z61,Z61⟩,⟨Z882,Z3962,Z882,Z882⟩,Z1732,Z2463⟩,⟨⟨Z387,Z3445,Z387,Z387⟩,⟨(R (R Z1205 u20 20) u56 56),Z4048,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,(R u101 Z1939 101),(R u37 Z2712 37)⟩,⟨⟨Z546,Z3653,Z546,Z546⟩,⟨Z1472,Z4145,Z1472,Z1472⟩,Z2170,(R u116 Z2896 116)⟩,⟨⟨(R u7 Z719 7),Z3820,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1558,Z2341,(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z247,Z3315,Z247,Z247⟩,⟨Z1051,Z3978,Z1051,Z1051⟩,Z1814,(R u57 Z2503 57)⟩,⟨⟨Z446,Z3501,Z446,Z446⟩,⟨(R u121 Z1276 121),Z4080,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2035 u56 56),Z2770⟩,⟨⟨Z609,Z3696,Z609,Z609⟩,⟨Z1501,(R Z4164 u56 56),Z1501,Z1501⟩,Z2228,(R u121 Z2932 121)⟩,⟨⟨Z758,Z3875,Z758,Z758⟩,Z1582,Z2366,(R Z3179 u58 58)⟩⟩,⟨⟨⟨Z291,Z3337,Z291,Z291⟩,⟨Z1088,(R Z4013 u56 56),Z1088,Z1088⟩,(R u116 Z1852 116),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z472,Z3568,Z472,Z472⟩,⟨Z1352,Z4101,Z1352,Z1352⟩,(R u57 Z2074 57),Z2795⟩,⟨⟨Z654,Z3726,Z654,Z654⟩,Z1517,Z2260,(R u121 Z2975 121)⟩,⟨⟨Z782,Z3902,Z782,Z782⟩,Z1605,Z2388,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3263,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),(R Z3933 u60 60),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u101 (R u65 Z1692 65) 101),Z2434⟩,⟨⟨(R u7 Z337 7),Z3413,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),Z4035,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u37 Z1910 37),(R u116 Z2685 116)⟩,⟨⟨Z512,Z3615,Z512,Z512⟩,⟨(R u92 (R u84 Z1434 84) 92),Z4130,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,(R Z2141 u58 58),Z2836⟩,⟨⟨Z698,Z3782,Z698,Z698⟩,Z1544,(R u101 Z2307 101),(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3300,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z928,Z3966,Z928,Z928⟩,Z1752,Z2479⟩,⟨⟨(R u1 Z398 1),Z3452,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1244 57),Z4059,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u37 (R u7 Z1971 7) 37),(R u101 Z2729 101)⟩,⟨⟨Z551,Z3661,Z551,Z551⟩,⟨Z1479,(R Z4149 u56 56),Z1479,Z1479⟩,Z2194,(R u57 Z2920 57)⟩,⟨⟨(R u7 Z725 7),Z3830,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1563,Z2345,(R u121 Z3136 121)⟩⟩,⟨⟨⟨Z264,Z3319,Z264,Z264⟩,⟨Z1058,Z4001,Z1058,Z1058⟩,Z1822,(R u121 Z2525 121)⟩,⟨⟨Z453,Z3524,Z453,Z453⟩,⟨Z1282,Z4087,Z1282,Z1282⟩,Z2051,(R Z2776 u56 56)⟩,⟨⟨Z629,Z3707,Z629,Z629⟩,Z1505,Z2236,(R u121 Z2936 121)⟩,⟨⟨Z768,Z3879,Z768,Z768⟩,Z1586,Z2370,(R Z3184 u58 58)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3351,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1092,Z4017,Z1092,Z1092⟩,(R u37 Z1875 37),Z2607⟩,⟨⟨Z479,Z3574,Z479,Z479⟩,⟨(R Z1362 u28 28),Z4106,(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R u121 Z2093 121),Z2799⟩,⟨⟨Z675,Z3752,Z675,Z675⟩,Z1525,Z2265,(R u121 Z2979 121)⟩,⟨⟨Z791,Z3910,Z791,Z791⟩,Z1614,Z2401,Z3235⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3274,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z830 1),Z3938,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1712,Z2448⟩,⟨⟨(R u7 Z342 7),Z3430,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),Z4039,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u37 Z1915 37),(R u116 Z2690 116)⟩,⟨⟨Z523,Z3619,Z523,Z523⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z4136 u56 56),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,Z2158,Z2847⟩,⟨⟨Z702,Z3787,Z702,Z702⟩,Z1549,Z2325,(R u116 (R u92 Z3096 92) 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3304,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z942 u20 20),Z3970,(R Z942 u20 20),(R Z942 u20 20)⟩,Z1758,Z2485⟩,⟨⟨(R u65 Z415 65),Z3465,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1251 57),Z4064,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u101 (R u71 Z1997 71) 101),(R u101 Z2738 101)⟩,⟨⟨(R Z571 u28 28),Z3668,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1490,(R Z4154 u56 56),Z1490,Z1490⟩,Z2219,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z739 71),Z3840,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1568,Z2351,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3324,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R Z1072 u69 69),Z4005,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R Z1839 u52 52),Z2541⟩,⟨⟨Z457,Z3545,Z457,Z457⟩,⟨(R (R Z1310 u28 28) u58 58),Z4091,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,Z2055,Z2783⟩,⟨⟨Z637,Z3713,Z637,Z637⟩,Z1509,Z2250,(R u121 Z2940 121)⟩,⟨⟨Z772,Z3883,Z772,Z772⟩,Z1591,Z2374,Z3205⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3372,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1101,Z4021,Z1101,Z1101⟩,(R u37 Z1885 37),(R Z2618 u52 52)⟩,⟨⟨Z485,Z3579,Z485,Z485⟩,⟨(R Z1366 u28 28),Z4113,(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u121 Z2106 121),Z2803⟩,⟨⟨Z679,Z3757,Z679,Z679⟩,Z1531,Z2270,Z2999⟩,⟨⟨Z797,Z3920,Z797,Z797⟩,(R Z1628 u28 28),Z2408,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3256,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z803,Z3925,Z803,Z803⟩,(R u92 Z1633 92),Z2415⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3385,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R (R Z1125 u82 82) u88 88),Z4027,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,(R u101 Z1898 101),(R u116 (R u84 Z2677 84) 116)⟩,⟨⟨Z493,Z3596,Z493,Z493⟩,⟨(R u92 Z1424 92),Z4120,(R u92 Z1424 92),(R u92 Z1424 92)⟩,Z2119,Z2821⟩,⟨⟨Z685,Z3762,Z685,Z685⟩,Z1536,(R u37 Z2278 37),(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3293,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z871,(R Z3956 u56 56),Z871,Z871⟩,Z1728,Z2460⟩,⟨⟨(R u71 Z364 71),Z3437,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1175 71),Z4045,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u101 Z1936 101),(R u37 Z2703 37)⟩,⟨⟨Z541,Z3647,Z541,Z541⟩,⟨Z1469,Z4142,Z1469,Z1469⟩,Z2167,Z2887⟩,⟨⟨(R u7 Z713 7),Z3808,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1555,Z2335,(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z159,Z3309,Z159,Z159⟩,⟨Z1038,Z3975,Z1038,Z1038⟩,Z1791,(R u57 Z2493 57)⟩,⟨⟨Z441,Z3479,Z441,Z441⟩,⟨(R u121 Z1270 121),Z4077,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2026,Z2758⟩,⟨⟨Z599,Z3689,Z599,Z599⟩,⟨Z1498,(R Z4159 u60 60),Z1498,Z1498⟩,Z2224,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z748 71),Z3868,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1579,Z2361,Z3158⟩⟩,⟨⟨⟨Z288,Z3333,Z288,Z288⟩,⟨Z1080,Z4010,Z1080,Z1080⟩,Z1846,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z462,Z3563,Z462,Z462⟩,⟨(R u92 Z1326 92),(R Z4097 u60 60),(R u92 Z1326 92),(R u92 Z1326 92)⟩,Z2064,Z2792⟩,⟨⟨(R Z647 u69 69),Z3721,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1514,Z2255,(R u121 Z2945 121)⟩,⟨⟨Z777,Z3896,Z777,Z777⟩,Z1598,Z2382,Z3210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3260,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z809,Z3930,Z809,Z809⟩,(R u37 (R u1 Z1672 1) 37),Z2427⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3397,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1129,Z4032,Z1129,Z1129⟩,Z1905,(R u116 (R u84 Z2682 84) 116)⟩,⟨⟨Z500,Z3610,Z500,Z500⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z4126 u60 60),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,Z2130,(R Z2831 u56 56)⟩,⟨⟨Z693,Z3776,Z693,Z693⟩,Z1541,(R u37 Z2294 37),(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3297,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z883,Z3963,Z883,Z883⟩,Z1735,Z2466⟩,⟨⟨(R u1 Z389 1),Z3446,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,Z4049,Z1235,Z1235⟩,(R u101 Z1940 101),(R u37 Z2716 37)⟩,⟨⟨Z547,Z3654,Z547,Z547⟩,⟨Z1474,Z4146,Z1474,Z1474⟩,Z2183,(R u116 Z2897 116)⟩,⟨⟨(R u7 Z720 7),Z3823,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1559,Z2342,(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z259,Z3316,Z259,Z259⟩,⟨Z1053,Z3979,Z1053,Z1053⟩,Z1817,(R u57 Z2506 57)⟩,⟨⟨Z450,Z3505,Z450,Z450⟩,⟨(R u121 Z1277 121),Z4083,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2036 u56 56),Z2771⟩,⟨⟨(R Z621 u5 5),Z3701,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1502,(R Z4165 u60 60),Z1502,Z1502⟩,Z2230,(R u121 Z2933 121)⟩,⟨⟨Z759,Z3876,Z759,Z759⟩,Z1583,Z2367,(R Z3180 u58 58)⟩⟩,⟨⟨⟨Z292,Z3338,Z292,Z292⟩,⟨Z1089,(R Z4014 u60 60),Z1089,Z1089⟩,(R u116 Z1858 116),Z2573⟩,⟨⟨Z473,Z3569,Z473,Z473⟩,⟨Z1353,Z4102,Z1353,Z1353⟩,(R u57 Z2076 57),Z2796⟩,⟨⟨Z659,Z3739,Z659,Z659⟩,Z1518,Z2261,(R u121 Z2976 121)⟩,⟨⟨Z785,Z3904,Z785,Z785⟩,Z1606,Z2389,Z3232⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3264,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z817 1),(R Z3934 u60 60),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u101 (R u65 Z1698 65) 101),Z2435⟩,⟨⟨(R u7 Z339 7),Z3424,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),Z4036,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u37 Z1911 37),(R u116 (R u84 Z2686 84) 116)⟩,⟨⟨Z515,Z3616,Z515,Z515⟩,⟨(R u92 (R u84 Z1435 84) 92),Z4131,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,(R Z2142 u58 58),Z2837⟩,⟨⟨Z699,Z3783,Z699,Z699⟩,Z1545,(R u101 Z2310 101),(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3301,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z932,Z3967,Z932,Z932⟩,Z1755,Z2482⟩,⟨⟨(R u1 Z402 1),Z3454,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1245 57),(R Z4061 u56 56),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u37 (R u7 Z1973 7) 37),(R u101 Z2732 101)⟩,⟨⟨(R Z567 u28 28),Z3663,(R Z567 u28 28),(R Z567 u28 28)⟩,⟨Z1481,(R Z4150 u60 60),Z1481,Z1481⟩,Z2195,(R u57 Z2921 57)⟩,⟨⟨Z728,Z3833,Z728,Z728⟩,Z1564,Z2346,(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z266,Z3321,Z266,Z266⟩,⟨Z1060,Z4002,Z1060,Z1060⟩,Z1825,(R u121 Z2529 121)⟩,⟨⟨Z454,Z3528,Z454,Z454⟩,⟨Z1288,Z4088,Z1288,Z1288⟩,Z2052,(R Z2777 u56 56)⟩,⟨⟨Z631,Z3708,Z631,Z631⟩,Z1506,Z2238,(R u121 Z2937 121)⟩,⟨⟨Z769,Z3880,Z769,Z769⟩,Z1588,Z2371,Z3193⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3352,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1097,Z4018,Z1097,Z1097⟩,(R u37 Z1879 37),Z2613⟩,⟨⟨Z481,Z3575,Z481,Z481⟩,⟨(R Z1363 u28 28),Z4107,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u121 Z2096 121),Z2800⟩,⟨⟨Z676,Z3753,Z676,Z676⟩,Z1528,Z2266,(R u121 Z2980 121)⟩,⟨⟨Z794,Z3914,Z794,Z794⟩,Z1615,Z2404,Z3236⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3280,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z833,Z3943,Z833,Z833⟩,Z1723,Z2456⟩,⟨⟨(R u7 Z343 7),Z3432,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),Z4040,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z1931,(R u116 (R u84 Z2691 84) 116)⟩,⟨⟨Z529,Z3620,Z529,Z529⟩,⟨(R u92 Z1443 92),(R Z4137 u60 60),(R u92 Z1443 92),(R u92 Z1443 92)⟩,Z2161,Z2850⟩,⟨⟨Z703,Z3789,Z703,Z703⟩,Z1550,Z2329,Z3105⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3305,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,Z3971,Z1023,Z1023⟩,Z1759,Z2486⟩,⟨⟨(R u65 Z418 65),Z3467,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1253 57),Z4066,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R u101 (R u71 Z1999 71) 101),(R u101 Z2742 101)⟩,⟨⟨(R Z572 u28 28),Z3670,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1494,(R Z4155 u60 60),Z1494,Z1494⟩,Z2220,(R u57 Z2925 57)⟩,⟨⟨(R u71 Z740 71),Z3841,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1569,Z2353,(R u121 Z3144 121)⟩⟩,⟨⟨⟨Z284,Z3325,Z284,Z284⟩,⟨(R Z1075 u69 69),Z4006,(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z1840,Z2547⟩,⟨⟨Z458,Z3546,Z458,Z458⟩,⟨(R (R Z1311 u28 28) u58 58),Z4092,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,Z2056,Z2784⟩,⟨⟨Z638,Z3715,Z638,Z638⟩,Z1510,Z2251,(R u121 Z2941 121)⟩,⟨⟨Z773,Z3885,Z773,Z773⟩,Z1592,Z2375,Z3206⟩⟩,⟨⟨⟨(R u7 Z311 7),Z3373,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1102,Z4023,Z1102,Z1102⟩,(R u37 (R Z1888 u5 5) 37),(R Z2619 u52 52)⟩,⟨⟨Z486,Z3589,Z486,Z486⟩,⟨(R u92 Z1373 92),Z4114,(R u92 Z1373 92),(R u92 Z1373 92)⟩,(R u121 Z2109 121),Z2804⟩,⟨⟨Z680,Z3758,Z680,Z680⟩,Z1532,Z2273,(R u57 Z3010 57)⟩,⟨⟨Z798,Z3921,Z798,Z798⟩,(R Z1629 u28 28),Z2409,Z3252⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313460 ok2313460)
