import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2339179 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1744981) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 7969822190145161576596) (lf 15638241481) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819226791) (lf 3547567) (lf 12819226791) (lf 12819226791)) (node (lf 106115691405487) (lf 17047126068) (lf 106115691405487) (lf 106115691405487))) (node (node (lf 1122439) (lf 119311441764553) (lf 1122439) (lf 1122439)) (node (lf 11476967587) (lf 17114718443) (lf 11476967587) (lf 11476967587)) (node (lf 12282388643) (lf 3473749) (lf 12282388643) (lf 12282388643)) (node (lf 9445602263833815416992) (lf 13423345736) (lf 9445602263833815416992) (lf 9445602263833815416992))) (node (node (lf 11879456905) (lf 140202699579551) (lf 11879456905) (lf 11879456905)) (node (lf 125906229436549) (lf 137454121795762) (lf 125906229436549) (lf 125906229436549)) (node (lf 105015642742935) (lf 3416479) (lf 105015642742935) (lf 105015642742935)) (node (lf 125908377247941) (lf 1884374) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 117108257235077) (lf 1071984270166999238) (lf 117108257235077) (lf 117108257235077)) (node (lf 8560081976655523119240) (lf 137454792966332) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1414164371881812010) (lf 17046896664) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 14832738501))) (node (node (node (lf 1204359) (lf 1531274456545656852) (lf 1204359) (lf 1204359)) (node (lf 6107389979) (lf 9224444023324234498218) (lf 6107389979) (lf 6107389979)) (node (lf 11879702697) (lf 3408169) (lf 11879702697) (lf 11879702697)) (node (lf 106115691372703) (lf 13423263816) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 1122313) (lf 14967087323) (lf 1122313) (lf 1122313)) (node (lf 29140078370853) (lf 140203773452463) (lf 29140078370853) (lf 29140078370853)) (node (lf 6863008549520194945170) (lf 3514795) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728707) (lf 1753280) (lf 1728707) (lf 1728707))) (node (node (lf 14027202705) (lf 1585318752055590944) (lf 14027202705) (lf 14027202705)) (node (lf 100617059377319) (lf 2056427) (lf 100617059377319) (lf 100617059377319)) (node (lf 855785096552431766) (lf 12080701492) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 127008023060679) (lf 2080998) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 954846693886673028) (lf 1071983720075411622) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 58827831877675) (lf 1153061709118554334) (lf 58827831877675) (lf 58827831877675)) (node (lf 9224218816401005428890) (lf 15436415016) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1712335))) (node (node (node (lf 1597603) (lf 990909030104334484) (lf 1597603) (lf 1597603)) (node (lf 14966595743) (lf 15906726061) (lf 14966595743) (lf 14966595743)) (node (lf 12953460905) (lf 3473717) (lf 12953460905) (lf 12953460905)) (node (lf 140200551866551) (lf 1753270) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 92919001325701) (lf 1810525) (lf 92919001325701) (lf 92919001325701)) (node (lf 99517145063587) (lf 1153052362329948336) (lf 99517145063587) (lf 99517145063587)) (node (lf 169328817643556) (lf 3506533) (lf 169328817643556) (lf 169328817643556)) (node (lf 55531042086981) (lf 1884355) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 3556974613) (lf 1876069) (lf 3556974613) (lf 3556974613)) (node (lf 6715398561535624495238) (lf 17114816731) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 101717107974297) (lf 1597575) (lf 101717107974297) (lf 101717107974297)) (lf 12101532530700077006856)) (node (node (lf 118209782145171) (lf 57731139051561) (lf 118209782145171) (lf 118209782145171)) (node (lf 1053937981860438178) (lf 2105599) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 4094074925) (lf 12886310956) (lf 4094074925) (lf 4094074925)) (lf 14027432137))) (node (node (node (lf 11074183301) (lf 999917878962176150) (lf 11074183301) (lf 11074183301)) (node (lf 106113677910169) (lf 15906676941) (lf 106113677910169) (lf 106113677910169)) (node (lf 12550840499) (lf 3195205) (lf 12550840499) (lf 12550840499)) (node (lf 9371806279240076607646) (lf 12886425658) (lf 9371806279240076607646) (lf 9371806279240076607646))) (node (node (lf 1433745) (lf 14832804045) (lf 1433745) (lf 1433745)) (node (lf 99517145063557) (lf 2056371) (lf 99517145063557) (lf 99517145063557)) (node (lf 846777897163571364) (lf 3473785) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 125907840344261) (lf 2080847) (lf 125907840344261) (lf 125907840344261))) (node (node (lf 99516071190675) (lf 1062977070778040516) (lf 99516071190675) (lf 99516071190675)) (node (lf 97318121824421) (lf 17249034429) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115288703145) (lf 12215058456) (lf 106115288703145) (lf 106115288703145)) (lf 1053962173398220994)) (node (node (lf 1261025489527668744) (lf 128108608659625) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 8707709976289488437388) (lf 3227907) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12953559213) (lf 12215287860) (lf 12953559213) (lf 12953559213)) (lf 941365585509941392)))) (node (node (node (node (lf 1106053) (lf 186923151433796) (lf 1106053) (lf 1106053)) (node (lf 7969822186296669536392) (lf 15638012073) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 16040452263) (lf 3211529) (lf 16040452263) (lf 16040452263)) (node (lf 106115691405471) (lf 12483739706) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 1237127) (lf 119311441764505) (lf 1237127) (lf 1237127)) (node (lf 12013838499) (lf 17114718439) (lf 12013838499) (lf 12013838499)) (node (lf 12282388627) (lf 3490133) (lf 12282388627) (lf 12282388627)) (node (lf 565315) (lf 1572943) (lf 565315) (lf 565315))) (node (node (lf 14026940553) (lf 1004422578034032798) (lf 14026940553) (lf 14026940553)) (node (lf 8412490009117514285188) (lf 1056873) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 855785096552530086) (lf 3383707) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 125908377182341) (lf 2080982) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 117110136316053) (lf 1071984270166999206) (lf 117110136316053) (lf 117110136316053)) (node (lf 8560118009301034123400) (lf 140753327849660) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1414164371881811994) (lf 12215189544) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 15906480325))) (node (node (node (lf 1335431) (lf 990910679573217476) (lf 1335431) (lf 1335431)) (node (lf 119857371898002) (lf 1941613) (lf 119857371898002) (lf 119857371898002)) (node (lf 12953460911) (lf 3457321) (lf 12953460911) (lf 12953460911)) (node (lf 140200686117047) (lf 1491023) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 40134926082057) (lf 14832853203) (lf 40134926082057) (lf 40134926082057)) (node (lf 55528357437477) (lf 9372022478413690945710) (lf 55528357437477) (lf 55528357437477)) (node (lf 1482805) (lf 3375461) (lf 1482805) (lf 1482805)) (node (lf 1859779) (lf 15302393956) (lf 1859779) (lf 1859779))) (node (node (lf 10134659219) (lf 15504023779) (lf 10134659219) (lf 10134659219)) (node (lf 127005875314855) (lf 2056411) (lf 127005875314855) (lf 127005875314855)) (node (lf 855784546461073558) (lf 1491079) (lf 855784546461073558) (lf 855784546461073558)) (lf 7896134315035445444742)) (node (node (lf 1237015) (lf 1908841) (lf 1237015) (lf 1237015)) (node (lf 102815948431523) (lf 1153061709118554302) (lf 102815948431523) (lf 102815948431523)) (node (lf 1548349) (lf 17047027752) (lf 1548349) (lf 1548349)) (lf 1695943))) (node (node (node (lf 873787397950718084) (lf 119311441748167) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12819095703) (lf 1941733) (lf 12819095703) (lf 12819095703)) (node (lf 11879653521) (lf 3506485) (lf 11879653521) (lf 11879653521)) (node (lf 140200551833775) (lf 15302312036) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 92919001391241) (lf 761941) (lf 92919001391241) (lf 92919001391241)) (node (lf 125905424130211) (lf 1153052362061512880) (lf 125905424130211) (lf 125905424130211)) (node (lf 169328817643540) (lf 3482023) (lf 169328817643540) (lf 169328817643540)) (node (lf 55531042021381) (lf 2080963) (lf 55531042021381) (lf 55531042021381))) (node (node (lf 5704458261) (lf 1603340847951945764) (lf 5704458261) (lf 5704458261)) (node (lf 8486285992611741450374) (lf 17114816699) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115288719529) (lf 1695879) (lf 106115288719529) (lf 106115288719529)) (lf 8560226109437932765320)) (node (node (lf 118209782210711) (lf 7047028777) (lf 118209782210711) (lf 118209782210711)) (node (lf 1053944579064422562) (lf 17249067201) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12685107381) (lf 13087637548) (lf 12685107381) (lf 12685107381)) (lf 114912724066449))) (node (node (node (lf 13221666949) (lf 972895731106496662) (lf 13221666949) (lf 13221666949)) (node (lf 106113677861009) (lf 15906676909) (lf 106113677861009) (lf 106113677861009)) (node (lf 12148170915) (lf 3490121) (lf 12148170915) (lf 12148170915)) (node (lf 9445602264933595545776) (lf 17047175226) (lf 9445602264933595545776) (lf 9445602264933595545776))) (node (node (lf 927837191354318982) (lf 121510666338508) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 125906229469349) (lf 1859795) (lf 125906229469349) (lf 125906229469349)) (node (lf 846777897163571348) (lf 3506553) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 112713432342661) (lf 2080975) (lf 112713432342661) (lf 112713432342661))) (node (node (lf 117108257235091) (lf 1062977070778040484) (lf 117108257235091) (lf 117108257235091)) (node (lf 128104447402149) (lf 140754267504860) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115288703129) (lf 12886147096) (lf 106115288703129) (lf 106115288703129)) (lf 7315497029)) (node (node (lf 88520954929301) (lf 15638257865) (lf 88520954929301) (lf 88520954929301)) (node (lf 16040468655) (lf 3416479) (lf 16040468655) (lf 16040468655)) (node (lf 12685058221) (lf 12886376500) (lf 12685058221) (lf 12685058221)) (lf 14430150867)))) (node (node (node (node (lf 1204357) (lf 186923151433748) (lf 1204357) (lf 1204357)) (node (lf 7969822190145161576584) (lf 15906726059) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1450033) (lf 3408153) (lf 1450033) (lf 1450033)) (node (lf 140200686117051) (lf 1573046) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 1368199) (lf 119311441666201) (lf 1368199) (lf 1368199)) (node (lf 12013854883) (lf 17114718383) (lf 12013854883) (lf 12013854883)) (node (lf 12550824099) (lf 3539285) (lf 12550824099) (lf 12550824099)) (node (lf 1614019) (lf 1695936) (lf 1614019) (lf 1614019))) (node (node (lf 11879587985) (lf 1144036915530023070) (lf 11879587985) (lf 11879587985)) (node (lf 8412526040113556504708) (lf 25233981544) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 855785096552530070) (lf 10201653272) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 7822338331541218279556) (lf 15436906596) (lf 7822338331541218279556) (lf 7822338331541218279556))) (node (node (lf 117110136283269) (lf 1044962122311188646) (lf 117110136283269) (lf 117110136283269)) (node (lf 1400875) (lf 141304358985951) (lf 1400875) (lf 1400875)) (node (lf 9224227824150620029098) (lf 12886278184) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 15906611405))) (node (node (node (lf 1335443) (lf 990910679573217428) (lf 1335443) (lf 1335443)) (node (lf 10805829783) (lf 1941739) (lf 10805829783) (lf 10805829783)) (node (lf 106114751766697) (lf 3375413) (lf 106114751766697) (lf 106114751766697)) (node (lf 140200686117039) (lf 1695926) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 79791760605864921497911300) (lf 16846135515) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 55528894308389) (lf 1153052362330144976) (lf 55528894308389) (lf 55528894308389)) (node (lf 33538661720085) (lf 3391845) (lf 33538661720085) (lf 33538661720085)) (node (lf 1613893) (lf 1884352) (lf 1613893) (lf 1613893))) (node (node (lf 10403094675) (lf 15772475619) (lf 10403094675) (lf 10403094675)) (node (lf 127005875298467) (lf 2056379) (lf 127005875298467) (lf 127005875298467)) (node (lf 106115288719541) (lf 1572871) (lf 106115288719541) (lf 106115288719541)) (lf 1646665)) (node (node (lf 100615985504407) (lf 7047258185) (lf 100615985504407) (lf 100615985504407)) (node (lf 129205167038635) (lf 1153061709118423230) (lf 129205167038635) (lf 129205167038635)) (node (lf 4094124085) (lf 98967589650476) (lf 4094124085) (lf 4094124085)) (lf 1827023))) (node (node (node (lf 1089541) (lf 122610110881991) (lf 1089541) (lf 1089541)) (node (lf 14966841503) (lf 1941709) (lf 14966841503) (lf 14966841503)) (node (lf 12953460881) (lf 3522869) (lf 12953460881) (lf 12953460881)) (node (lf 140200551833759) (lf 1884342) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 110512261177481) (lf 6241820749) (lf 110512261177481) (lf 110512261177481)) (node (lf 99517413499043) (lf 2056419) (lf 99517413499043) (lf 99517413499043)) (node (lf 169328347742228) (lf 3252619) (lf 169328347742228) (lf 169328347742228)) (node (lf 97926090784102505085681668) (lf 15436677192) (lf 97926090784102505085681668) (lf 97926090784102505085681668))) (node (node (lf 46732801155093) (lf 1603338648727093284) (lf 46732801155093) (lf 46732801155093)) (node (lf 1384489) (lf 16846250171) (lf 1384489) (lf 1384489)) (node (lf 106115288719513) (lf 1884295) (lf 106115288719513) (lf 106115288719513)) (lf 8560262142083443753096)) (node (node (lf 1253401) (lf 15638257893) (lf 1253401) (lf 1253401)) (node (lf 1417261) (lf 17249067201) (lf 1417261) (lf 1417261)) (node (lf 106115557138605) (lf 15436447788) (lf 106115557138605) (lf 106115557138605)) (lf 14027432081))) (node (node (node (lf 13221798021) (lf 999917878962077846) (lf 13221798021) (lf 13221798021)) (node (lf 88521290481808) (lf 15906480301) (lf 88521290481808) (lf 88521290481808)) (node (lf 12148170899) (lf 3244363) (lf 12148170899) (lf 12148170899)) (node (lf 9445602264933595545760) (lf 1572931) (lf 9445602264933595545760) (lf 9445602264933595545760))) (node (node (lf 1187857) (lf 1826911) (lf 1187857) (lf 1187857)) (node (lf 125905424130181) (lf 1859763) (lf 125905424130181) (lf 125905424130181)) (node (lf 846777897163456660) (lf 3539321) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 125908377215173) (lf 15436775508) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 117110136283283) (lf 1044961022799544484) (lf 117110136283283) (lf 117110136283283)) (node (lf 6789194545579406164104) (lf 140754267504828) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 101716973658265) (lf 13087473688) (lf 101716973658265) (lf 101716973658265)) (lf 14832771277)) (node (node (lf 119307817394325) (lf 15638257833) (lf 119307817394325) (lf 119307817394325)) (node (lf 12819226795) (lf 3482023) (lf 12819226795) (lf 12819226795)) (node (lf 1564735) (lf 12080242740) (lf 1564735) (lf 1564735)) (lf 14698602707)))) (node (node (node (node (lf 1597573) (lf 186922681532436) (lf 1597573) (lf 1597573)) (node (lf 3959644179) (lf 16040943787) (lf 3959644179) (lf 3959644179)) (node (lf 106114751783081) (lf 3490073) (lf 106114751783081) (lf 106114751783081)) (node (lf 106115691372719) (lf 1597622) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 1630343) (lf 119311307448473) (lf 1630343) (lf 1630343)) (node (lf 1351717) (lf 140203773485287) (lf 1351717) (lf 1351717)) (node (lf 12550824083) (lf 3490145) (lf 12550824083) (lf 12550824083)) (node (lf 1630403) (lf 14228652116) (lf 1630403) (lf 1630403))) (node (node (lf 14027071633) (lf 8657805393) (lf 14027071633) (lf 14027071633)) (node (lf 100616656707747) (lf 2089211) (lf 100616656707747) (lf 100616656707747)) (node (lf 828762948696850582) (lf 11543830572) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 8412634141899923931268) (lf 17047519332) (lf 8412634141899923931268) (lf 8412634141899923931268))) (node (node (lf 810731505810817156) (lf 1071984270166769830) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 32438613270563) (lf 140204578693311) (lf 32438613270563) (lf 32438613270563)) (node (lf 9224227824150620029082) (lf 109962437656616) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 14832738445))) (node (node (node (lf 1597587) (lf 972894631594852500) (lf 1597587) (lf 1597587)) (node (lf 12819112095) (lf 15906726117) (lf 12819112095) (lf 12819112095)) (node (lf 106114751733905) (lf 3391797) (lf 106114751733905) (lf 106114751733905)) (node (lf 140200686117023) (lf 14228570196) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 110510650499205) (lf 14832853147) (lf 110510650499205) (lf 110510650499205)) (node (lf 55528894341157) (lf 1153052362330144944) (lf 55528894341157) (lf 55528894341157)) (node (lf 1387141674136010772) (lf 3457381) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 55531042054213) (lf 2080960) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 1220629) (lf 15504007331) (lf 1220629) (lf 1220629)) (node (lf 127005875364007) (lf 17114816747) (lf 127005875364007) (lf 127005875364007)) (node (lf 101717107974313) (lf 1572999) (lf 101717107974313) (lf 101717107974313)) (lf 44535120437257)) (node (node (lf 118209782161559) (lf 7047258153) (lf 118209782161559) (lf 118209782161559)) (node (lf 837765199746654370) (lf 2105473) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 4094124077) (lf 12215222316) (lf 4094124077) (lf 4094124077)) (lf 1958095))) (node (node (node (lf 10000343173) (lf 999917878962176198) (lf 10000343173) (lf 10000343173)) (node (lf 270361) (lf 1941677) (lf 270361) (lf 270361)) (node (lf 12282405043) (lf 3359035) (lf 12282405043) (lf 12282405043)) (node (lf 7084410014100092207262) (lf 2080950) (lf 7084410014100092207262) (lf 7084410014100092207262))) (node (node (lf 1302673) (lf 14832853205) (lf 1302673) (lf 1302673)) (node (lf 125906229436579) (lf 2056403) (lf 125906229436579) (lf 125906229436579)) (node (lf 1387141674136010772) (lf 3408249) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 117111747322053) (lf 17047289928) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 5704687637) (lf 13134568226422339960868) (lf 5704687637) (lf 5704687637)) (node (lf 10920940892388331913224) (lf 17249034461) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 101717107875993) (lf 2080903) (lf 101717107875993) (lf 101717107875993)) (lf 12175328519692063703106)) (node (node (lf 1261025489527685140) (lf 128108608659657) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 8707709976289488486540) (lf 2105537) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12953559221) (lf 17047060524) (lf 12953559221) (lf 12953559221)) (lf 14027399313))) (node (node (node (lf 73735) (lf 999917328870719638) (lf 73735) (lf 73735)) (node (lf 11208532131) (lf 16040943847) (lf 11208532131) (lf 11208532131)) (node (lf 12550856883) (lf 3391829) (lf 12550856883) (lf 12550856883)) (node (lf 9445602264933327044768) (lf 1597632) (lf 9445602264933327044768) (lf 9445602264933327044768))) (node (node (lf 10805715081) (lf 140202699612375) (lf 10805715081) (lf 10805715081)) (node (lf 99517413499013) (lf 1728691) (lf 99517413499013) (lf 99517413499013)) (node (lf 100617327796375) (lf 3219847) (lf 100617327796375) (lf 100617327796375)) (node (lf 117111478853765) (lf 17047388244) (lf 117111478853765) (lf 117111478853765))) (node (node (lf 99516071190661) (lf 1062975421309026468) (lf 99516071190661) (lf 99516071190661)) (node (lf 8560118009301034123428) (lf 140754267373756) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 106115288604825) (lf 15436283928) (lf 106115288604825) (lf 106115288604825)) (lf 15906513101)) (node (node (lf 6789122479188201341064) (lf 128108608430249) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16040452267) (lf 3514795) (lf 16040452267) (lf 16040452267)) (node (lf 106115691405495) (lf 15436513332) (lf 106115691405495) (lf 106115691405495)) (lf 14430134419)))))
set_option maxRecDepth 65536 in
private def p2339179 : Prog := (q (q (q (q (q (q (q (q (w 0x4a1e5c1bd0415 0x4e409d80b900b2 0x32c07143cd82ba 0x2e400943cf84fa) (w 0x32c1b343d18162 0xc3a1b3c26f076a 0xcda1e9c3370682 0x5dc16e43d58682)) (q (w 0xbe419a831c87af 0xc7a000c00103ae 0x8e40ec41d78682 0xccc19742f9846e) (w 0x30a19ac311063b 0x66a002c005001a 0x3ca1ecc17702b2 0x3ce07c80f70142))) (q (q (w 0xc4c07bc2ff0645 0xc3c1a0830481f3 0xf760fd821687b7 0x4a180c3010629) (w 0xf4218ac0b70182 0xf7e09c813b00ba 0xf8608e805d0275 0xc9a1f1c1fb0435)) (q (w 0xb1c16e43278652 0xf9e14d82dc87cb 0x4741f4c0590275 0xfb60e4826487d7) (w 0x4e409d80590629 0xb8c16482f8862b 0x46c09c43ef85ba 0xfce058813887e3)))) (q (q (q (w 0xcb21e6c15d079a 0x41c01d43418682 0xf561ea832c87eb 0x5221fbc08f0075) (w 0x32606483f9830e 0xc8619783330641 0xcce09a833504a9 0x86a1fdc18b05d5)) (q (w 0xa8c17543fd8392 0x100616382da87ff 0x100e0f181e105b5 0x1016145823105b5) (w 0xfba203c24b04b1 0x5fc0a2440982f2 0x6340c7803a82ff 0x103616581d88817))) (q (q (w 0x5fc1b8440f8592 0xa4c1d5441186de 0x87e0e4821e8827 0xb121f2c2f307c9) (w 0xcd4098441584e6 0xa54206441784aa 0x103617182df051a 0xea20cc06f07f9)) (q (w 0xea07dc04501f6 0x82a085c1150216 0xb1c1ff4115836e 0x45617c811487ff) (w 0xea20dc061041d 0xa3415641098212 0x2f40e1825c883b 0xb2c0e081d884bb))))) (q (q (q (q (w 0xb7a20fc20b0592 0xadc20f442182ee 0x244022803a883f 0x43c0af819e808b) (w 0x8bc04544238136 0x784207404d809a 0x37a045c40d05ba 0xf4c099422f84f2)) (q (w 0x72413b8264884b 0x1bc0a344278496 0x10ae19483068853 0xadc0db82210415) (w 0x10b60a68396836f 0x1094162442f875e 0x31e0638142884b 0x103c16482b70229))) (q (q (w 0x45616383b30776 0xc8c218c2330409 0xc8e099831305fe 0xb1c1cd843382da) (w 0xb1c1c08057059a 0x10de02a8206886b 0x10e604b802b00f1 0x86a104c1af0411)) (q (w 0x10bc09c443b80de 0xeba21ec2c70572 0xb1c21e843f82ee 0x5341d7443d886a) (w 0x110e03881468883 0xc8612a8321040d 0xb1c15c84410275 0xc8421f804f086a)))) (q (q (q (w 0x6bc21a843d014e 0x10f613682c7072e 0x81218ac2b90629 0x110618282fb063e) (w 0xc5402783610872 0xd5c1d982b90276 0x11160298438862b 0x2ec1b5842f0629)) (q (w 0xb8c11881e104be 0xf1c14c8435056a 0xecc1dd840f087a 0x9d412d40bb858e) (w 0x10d421f80ba862b 0xbdc1d740bb858e 0x96205dc0bb058e 0xad414c81b90502))) (q (q (w 0xedc1d983bb081e 0x8120dcc2c70176 0x8c4217813b009e 0x10d416382b905c6) (w 0xc7e18482fb063e 0x94a21ec2ef0589 0x5dc21e831f0516 0xc2417d832d086a)) (q (w 0xc2618582fd0672 0x2ec1db827b0791 0x774171430b858e 0x7241e441dd83be) (w 0xb8c0f081d30786 0x5dc0ee80bb076e 0xecc1dd840f086a 0xa41858295058e)))))) (q (q (q (q (q (w 0x6e41e3830901ae 0xecc1dd840f014e 0x3ca06bc2f7058e 0xb8c0f3809d0072) (w 0x1a400680c3053a 0x8641e1400d8032 0x3403d807d048a 0xadc0cd81a1011e)) (q (w 0x103c16682cb0592 0x35410083b30776 0x35c15c813b020a 0x5dc0dc83c704de) (w 0x10b417b82c7086a 0x4e2006c435058e 0x5dc15c800d085a 0xaca006c435058e))) (q (q (w 0xaac01d81f305ee 0x32c06d80d90312 0xb240648147028a 0x2ec1db83bb081e) (w 0xd5c09c83d10096 0xdac0ac813b0766 0x5dc15c82c7001a 0x4040cc407b886a)) (q (w 0x5dc0d083d9011e 0x27203ec0d902b2 0x6841ec8035011e 0xf3417b807d01c6) (w 0xecc1ab80bb076e 0x5dc0ac813900f6 0x10d4006836b0572 0xdac08882c7059a)))) (q (q (q (w 0xdac14182c7001a 0xb1c05d83b7001a 0xeba006c2c7075e 0x25c1b0407b82aa) (w 0x1ee163839700f6 0x9b41e3829504b1 0xeec20782b504d6 0xe0203ec2c70766)) (q (w 0x7041e340bb887e 0xeec207826d00fa 0xb1c00683bf0766 0x35e11183c280fb) (w 0xeec17c82b7041a 0x25c1b082c90766 0x366163800d077e 0x4da06dc1ad04a9))) (q (q (w 0x2bc06dc0db066a 0x3cc20f83c681e7 0x78c1f7817906ee 0xebc15b80d70416) (w 0x13c166839b02da 0xbe404b836101b2 0x103c00683bf0592 0x36616383b30776)) (q (w 0x341df82270229 0x1f406c40f3858e 0x25c1b080f3076e 0x18c09d40d9858e) (w 0xebc06c838102ee 0xae403d809706c2 0x1ee163800d077e 0x8440f1843f07dd))))) (q (q (q (q (w 0xbe420782b700c6 0xb241d9800d077e 0x82a06cc2c70776 0x9541e181ad0446) (w 0x4c418882fd065e 0xa742044105856e 0xadc06b820a822b 0x5b4057810481af)) (q (w 0xb341cd80d90702 0xedc16482f900fa 0xebc08a837701e6 0xeec207800d077e) (w 0x35a06cc2c70766 0x103c06c83c70382 0xecc00683bf05f2 0x35e16383bb0592))) (q (q (w 0x70412c82750791 0xefc20782b50532 0xb1c1dd83b3001a 0x54c08883ce81b3) (w 0x6dc1db843906d6 0xebc1e483970786 0xa400683bf05f2 0xc3c17d830500f2)) (q (w 0xeec207816d0266 0xb341cd82c90766 0x1ec16380d706c2 0xb1c06b836100a2) (w 0xbe420682c70176 0xb241d9800d077e 0x1e203dc2c70776 0x2ee056812f07b6)))) (q (q (q (w 0x35e1db81b70785 0xbe4207842500fa 0xb241d9800d077e 0xb1c03d82ef0776) (w 0x3ce1e982c480fb 0x5b403e4105826a 0xb1c166839b009e 0x10e203ec2c70702)) (q (w 0xcec17f8307009e 0xdac13782ef058a 0xecc1ab82b907be 0xb6403e806306c2) (w 0xf1c00683bf00f6 0x103c06b82c701b2 0xefc1dd82c905f2 0x10bc16383b3001a))) (q (q (w 0x2b41e3407d80fa 0x51408083f681af 0xf6c0994101828e 0x4be028811580f2) (w 0x4de09980f90409 0x912086c10d0335 0x6de10d821d03fa 0xb02064c1530191)) (q (w 0xa8c13041b9849e 0x77614380f083a7 0xea0f1c24b03a5 0xfd20f3c193032a) (w 0x61c01d4287821e 0x72410e41878312 0xe401b81988313 0xbd415182ae806f))))))) (q (q (q (q (q (q (w 0xb5407681648333 0xbb214ec11f01db 0xbb2116c22d0452 0x1cc0a242ab8572) (w 0x5540378410856f 0x59216cc11f06e2 0xd0c18b40eb81d6 0xbe60e4826082cb)) (q (w 0x77203ec2c700f9 0x69c0e540ff81fe 0x7760f682428397 0x9120e3c1a5038d) (w 0x94068424383da 0x34e01280d281a3 0x7120f4c1e903f1 0x7b402241c5834a))) (q (q (w 0x3ee0f780fa808b 0x6d200fc01f0059 0x9b41b3402d8346 0x22e0d2808a8347) (w 0xc620dac3290635 0x6ac00941f9867e 0x6960d280128357 0x4a0d4c1a90025)) (q (w 0xdcc00941a7834e 0xbee1d98012848b 0x4a17ec3b10025 0xe1c00942ff873e) (w 0x4e1ae8012860f 0x762007c00f03b1 0x440ec4007800e 0x7661a881d88023)))) (q (q (q (w 0x69a0e5c1eb0395 0xd4c0ec41a7804e 0x7ae1a3824483b3 0xbf2122c35705f5) (w 0xd3c17f42fb86aa 0xbfe1a5830685fb 0x912009c3450025 0x3a183c3c9019a)) (q (w 0xa22076c12701da 0x982093c2a7049a 0x2d409c4309854e 0x15409940b58236) (w 0x3c00382fc8617 0x6bc12a430f8022 0xc660298430862f 0x1ce0398243042d))) (q (q (w 0x44003800f05fd 0x2ac1294217871a 0xc140eb82088487 0x8260298233088a) (w 0x86a182c0f90631 0xe94187407380e6 0x2fe05f813c861f 0xeba14dc29b05c1)) (q (w 0xe8a170c2f705e2 0xb0218dc3b905e6 0x4ea18fc1a90356 0x4e2194c117029a) (w 0xc3a196c117029a 0xa4c16d432f852a 0xce60fe82c0866b 0x96e125827704b5))))) (q (q (q (q (w 0x51217fc11d05fd 0x334131433b8316 0x7fc1fe433f849e 0x40c068407180e2) (w 0xd0e15d820e8207 0xd1609081230349 0x5fa1a3c0a501a1 0x64034417f823e)) (q (w 0x4260898108869f 0xcd2075c12501d5 0x92c132412580f6 0x22c15a825886a3) (w 0xb7a045c29305ba 0x106a165c2cb046e 0x25415b4353837e 0x87410d81b7057e))) (q (q (w 0x484066814a836f 0x87615581448297 0x872155c2bb0875 0xbaa046c08d0122) (w 0x87615182e9012a 0x3ea0f1c27503c5 0x62c0ce819b011a 0x109c08182f8811b)) (q (w 0x93413140fb8496 0x93417c4103853e 0x9d4203419d853e 0xd9e17883fe86bb) (w 0x834105804f01b5 0x94c0ed802c81b7 0x634175402d84aa 0x6bc19041db8552)))) (q (q (q (w 0x1bc11183e28553 0xec03681488643 0x57c0878107030e 0x764094831e80db) (w 0xd8a094c00f000e 0x19a1b9c36f0152 0x4a2033c00f000e 0x56c1f441298022)) (q (w 0x2dc1f8411d823a 0xce61688338816f 0xe1e0b58231026d 0x2f405981a704c9) (w 0x48c22140b38496 0xe7e09081a6871b 0x5e04080170109 0x21609080cd028d))) (q (q (w 0x102c0cf809105d9 0x7b417440918076 0xa9417541ed83de 0x9407141ef831a) (w 0x46c1f940218042 0x2c405c8244874b 0x38c01a81868163 0x51a010c0210286)) (q (w 0x48406340358196 0x8c01281468173 0x8340f081c6818f 0x24c0a141c7841e) (w 0x5e40864093828e 0x6c02581aa821b 0xea1d8c20b041a 0x72a15bc187056e)))))) (q (q (q (q (q (w 0xaf415b41cb804e 0xd4613c8350856f 0xaf4065827f0041 0x86065827f07da) (w 0x9940878107056d 0x9fc06581c90042 0x5a405080f08043 0x3c12240a18302)) (q (w 0xeec00383bb0022 0x41e126830881e3 0xd72087c2cf024d 0x9ec0ce41278526) (w 0x67618383968303 0x7ba13fc24b0629 0x9dc07d41ef85ea 0x2ce13c80b281f7))) (q (q (w 0x40215bc2250831 0xaec1d84101818e 0x860a98020860f 0x99a048c1ed0121) (w 0x1fa184c025004e 0xb6a0afc15f0066 0x96218ac07b046e 0x5540a242598686)) (q (w 0xfec0ed80d08687 0x99c13082b5049e 0xad6146821683b7 0xb8a17fc11b05fd) (w 0x77c157435d851a 0x15410241df8566 0x8dc11c8216840b 0xb740f282de842f)))) (q (q (q (w 0xf14056837e83cb 0xb1c17881ec8763 0xd3c19441ed8776 0x4ea1a7c177065a) (w 0x25c09743b382e6 0xeee02f813c825f 0xc1a050c0a102cd 0xf7403980230452)) (q (w 0xaec0e4822107fa 0xf6c09a4167849e 0x3e409a407980f2 0xaee11083ca81f3) (w 0x83402781ad0665 0x3e410243078416 0x6c10640f980aa 0x2cc117401b8416))) (q (q (w 0x3b4003831e8167 0x752076c1ed053a 0xbe01781bb03e6 0x42a01dc1ed0075) (w 0x7b4080410b83da 0x6ee0f681e68203 0x420c3c1ed030d 0x7b4007401183da)) (q (w 0x1e0f68006801f 0x22a084c1ed0211 0x7b40db408b83da 0x4a60f68128836f) (w 0x1b2033c1ed00cd 0x7b4143406d83da 0x860f6802083cf 0xdda0f6c239061d))))) (q (q (q (q (w 0x7ce07881710522 0xefc1bb80a901f1 0x940a440f986d6 0x2341fd420b8046) (w 0x904152803a811b 0x6ee0dd82ed05d6 0x8e01180270435 0x9e056826f0209)) (q (w 0x83c11c810700cd 0x7ec0de82bb04ee 0x99a082c1c90442 0xe4c1b382a30282) (w 0xb020a0c26b04de 0xa9c1268269027e 0x2b41838239061e 0x50416383ab070a))) (q (q (w 0xff41ee823f020a 0x7ec03a812b0392 0xeb41d783a90442 0xa540f882ac820b) (w 0x4160828364827f 0x4ba0a0c28d065d 0x8fc0a082dd02d6 0xac17082a305d2)) (q (w 0x41416383a90742 0x4161b283ad075e 0x7c613582e10115 0x2a4118829b06e1) (w 0xc040eb8135040a 0x2a602a833d066e 0xb14177841305b9 0x2a612881f10152)))) (q (q (q (w 0x3dc21b81ad024d 0x2a40b5830b0626 0x101412940a9875a 0xc4407b831d040a) (w 0x9c09a82ef0626 0x2a41d580ad04de 0xe9c1b28055058e 0xf02054c105075e)) (q (w 0xb72082c1cb03c6 0xb1c1498125070e 0xa8c13d81da8397 0xd1a0edc2f50392) (w 0x9d4160826307f6 0x7bc17a824b0546 0x8dc00d824483e3 0xb0403880730242))) (q (q (w 0x7ec0b382210392 0xb7411b81f28037 0x1ce0b582df03ca 0xedc01582f7025e) (w 0xf0c1e483970036 0xf5412a401b8152 0x2b413781ad058a 0x1f41e382ef0422)) (q (w 0x7ec06c807b05ae 0x6e1df801b0786 0x9620b3c1bd024d 0xa8418a823900ce) (w 0xa4c19a82810442 0x59c1ca83c107f6 0xbcc03a812b037a 0x1d615383fa80cf)))))))) (q (q (q (q (q (q (q (w 0x59e11c82990801 0xf920dec1f10151 0xac149812f02d6 0x4140fd81bd076a) (w 0x6c05480670152 0x4160c5836680cf 0x2a40ed81bd8722 0x4400382fa83e3)) (q (w 0x8fc11c82a1001e 0x7ec11082ed060e 0xf040c583fb04de 0x7c41ca83c50762) (w 0x7ce05482f30256 0xe0c015816d0175 0xfec0c283930712 0x14404b82a306ce))) (q (q (w 0x1e205dc0a905e6 0xec40158051012e 0x4ac0f980bb076a 0xbd415183fa8057) (w 0x6c033802a80f3 0x3c00881a48057 0x19e0e181c103b2 0xe3a0d2c0790721)) (q (w 0x2a401583bd00f2 0x6e00d82c70036 0xb7c1f3823101f1 0x6c006820105c2) (w 0xac06b81348057 0x4dc192816b0602 0x6c02a82330632 0x15417981ca8057)))) (q (q (q (w 0x35e054801b0056 0xaa07cc3050269 0xec407c413583e2 0x2ea07cc0550256) (w 0x35c07c802b026a 0x6e01582c70036 0xda2015c2cf00e9 0x2a41b1818b06ce)) (q (w 0xe7a00dc01b06d6 0x7fc16040758246 0x1cc014812e8153 0x9f417b811101c6) (w 0x6c1d781530196 0x1ea039c3c9072e 0x1ce1d7807305ee 0x29c1e3826d0551))) (q (q (w 0x9f408880df0166 0xedc03983bf00aa 0xebc0a98021071a 0xe5c1e480cb0786) (w 0xd42010c01b06ae 0x382039c0cb00ea 0x10c14b8007018a 0x8fc15982af03be)) (q (w 0xbc40dd82e90226 0x97403982c0814f 0x29a039c2790496 0x40c18480a7867e) (w 0xb1c039827d0546 0xea41c281fb0196 0x8400d812b075a 0x50c15c81a480e7))))) (q (q (q (q (w 0xe44065818b02a6 0x2ce03980210036 0x54c0a182b900f1 0x1cc05dc0cb0316) (w 0x85a062c01b0042 0xb7c16e836f0522 0x4a206bc16b02e2 0xa341748185047e)) (q (w 0xa8c1b3819903be 0xbcc163811104fa 0x8400d812b018a 0x97a059c0b300e6) (w 0x70c05e8007051e 0x51415e812305f6 0xc4c215807700d6 0x14404b81710266))) (q (q (w 0x59c1768375047e 0xf0417982c7021a 0x6c0a9818b0172 0x2cc03983950042) (w 0x9ac0fc802c817b 0x6fc00f81d50606 0xa410081cd0442 0x8c42004015802a)) (q (w 0x94c0e7828b0492 0x541da81a304aa 0xbec0cf803d008e 0x9409181e70122) (w 0x1ac0648149028a 0x10ac193831d00ee 0x4cc08a83130622 0x14404b8171015e)))) (q (q (q (w 0xbb41ba823d0482 0x35417982c7021a 0x54c0c580b90782 0x2f41e2801b072a) (w 0x5601080730166 0x29a00fc16d0731 0xa8c17881cb0206 0x32c1d4812b04fa)) (q (w 0x841d380550036 0x2c17e402d802a 0xb4005c0090006 0x8416383ad070a) (w 0x6140b68382805b 0xb405d803d86ce 0x6a023c01b0042 0x14601680210176))) (q (q (w 0x1441c780550645 0xbea023c015008e 0x232004c0090006 0x5ac028c2f3058e) (w 0x62c0a980b90012 0xef41ca80550646 0x8400a802d008e 0x8fc17640098036)) (q (w 0x6e1388316802b 0x80a010c01901b9 0x6bc20b402d835e 0x1241574047815a) (w 0x1ce08483ce80ab 0xd04103812d04a9 0x3c009409183ae 0x100c02481e88027)))))) (q (q (q (q (q (w 0x49c17c82ad055e 0xba2024c24b04ea 0xb2053c2d1047e 0x2b400d40af8462) (w 0x26c04c803a8167 0xa4027807e8133 0x6d407b81d1040e 0x26e02d81a68053)) (q (w 0x19a05cc2410075 0x2ee107820d045a 0x1b200ac2d10029 0x70c20d406d8196) (w 0x55c0658148817b 0x9141a280a8818b 0x49c06c827f003a 0x2a612583570526))) (q (q (w 0x334160821304c9 0x92c13a80a90242 0x16c21983be8153 0x6dc03a8147033a) (w 0x1bc0aa817f0736 0x241b083c3072e 0x1bc00b8081009e 0xe5c1d781550786)) (q (w 0x2a200bc00906c2 0x5c11183bf001a 0x241b083c3072e 0xb412382c4809f) (w 0xd0407b8029066e 0x2b40d7801b0662 0x1bc139804f078e 0xefc1cb83af02aa)))) (q (q (q (w 0x5c11283b70446 0x5e00483610786 0xcc0af80210489 0xe340a381870242) (w 0xdac065806d018a 0xd5c1d78155002e 0xd841e1839700de 0x33c1fc40178012)) (q (w 0x5c1d781550132 0xd841ab83c300de 0xd6a00bc009072e 0x52c04d40218012) (w 0xb3c17282e70176 0xc8410c80750582 0x7ec05e824b00de 0xce14980488053))) (q (q (w 0xea41c28029074d 0x1a014c021002e 0x9040d4803b005e 0x7f401280cf019a) (w 0x9dc2138189020e 0x1bc0e482b700e2 0x96c14c8010804b 0x41c052809f0672)) (q (w 0x72407d8277084e 0x9d4045402f8496 0x1092027c16b05c2 0x122036c27300ae) (w 0x1b417784130546 0x941d08251058e 0x13c00b8021070a 0x74a012c0290752))))) (q (q (q (q (w 0x3b2014c27b0556 0x64408f82d901d6 0x7c11f823902e2 0x7ec0118219060e) (w 0xb1c1d4838500de 0x724014401f82d6 0xea41c280170047 0x29c0a040298042)) (q (w 0xbbc11882e30546 0xcdc07b8415005a 0x6bc00d80910662 0x7c1d380290742) (w 0xea4010801702d6 0x941d580ad04de 0x69c03a81b8803f 0xc84107806100b6))) (q (q (w 0xe82014c2c703f6 0xa41d381af0046 0x5c00f8417035a 0x9bc1c283a90042) (w 0x7e01283ab015a 0x1b2010c273008d 0xe8411183a7009e 0x7c004835b044a)) (q (w 0x2cc1d540238752 0x105419b83410046 0x8941d08223074e 0xea400f800906b6) (w 0xb8c07b80ae8047 0x8400d816b0662 0x8540f183ab015a 0xa8c05382e90282)))) (q (q (q (w 0x5c163802305de 0x8941d08223074e 0xea400f800906b6 0x7e00b81bd0037) (w 0x79400380110025 0xd640c5802b002a 0x6c17982c70012 0x142009c01f002e)) (q (w 0x560c581550416 0x5ac1f3817106dd 0xe3c02b80268047 0x54011839301ae) (w 0xbcc163816b0026 0xd62009c0170036 0x41400d402380f2 0x5e41f34025802e))) (q (q (w 0xcf4180813106e6 0x3540178389082a 0x5c163801b05e6 0x2b40798130804f) (w 0x94013839304de 0xf2009c01f0026 0x43a00ac16b002a 0x85c0b0828d01ca)) (q (w 0x88c0fd80db02ca 0x84098838f061a 0xe0c0198393015a 0x76c0be81850712) (w 0x69401282a306ce 0x4c1618023002a 0x5c00482f3058e 0xd6a009c01b01aa))))))) (q (q (q (q (q (q (w 0x5c163800900f2 0x6e1b38016802b 0x1ca00fc01306c9 0x48417e80030062) (w 0x55c065838d028e 0x1bc00d8195003e 0x1e400a80170752 0xaba00ac017058e)) (q (w 0x4240ef80a7056a 0xa8c13e82f1043a 0xbb200dc34b058e 0xd8a00fc4230172) (w 0x5c00a83910036 0x561d680138026 0xae40a481ef01a5 0x62c1a181550242))) (q (q (w 0xf0403780150792 0x4c1ca800906be 0x324179801e802f 0xd0c10582b9002e) (w 0xf2400a818b02aa 0xe54004835f00de 0x9fa004c0130782 0x49c14981c5003a)) (q (w 0xbf2009c12703c2 0x40200ac05900be 0x1bc0418081007e 0x6e0b98138802f) (w 0x83a00fc23703d9 0xeca00ec1c7003a 0x17c05f40218232 0x9611b80668047)))) (q (q (q (w 0xfac05883bb0489 0x4f2013c15d074a 0x2dc122805f0182 0x741a982448053) (w 0x4f409d82bf0236 0xcd200ec06307d6 0x46400d40138026 0x8d40d882028037)) (q (w 0xb608b82fe8057 0x5a2017c14f0069 0xb7a018c2d5050a 0xa6420340338452) (w 0x28c0a140358806 0xb3416f403d813e 0x11e0fb82b2807f 0xca2024c1770659))) (q (q (w 0x1441e4404f82ee 0xeb40a6835502ee 0x15e032813c80a3 0x282028c0510729) (w 0x6c0c1804d0062 0xdfa00dc1190042 0x1fa010c0510012 0x53406340318082)) (q (w 0xe1a58003005a 0x2c00180090691 0x2e13a80208007 0x82020c24b0041) (w 0xa8c010404d849a 0x166130802080a3 0x8202dc2690041 0x9f4010405f84f6))))) (q (q (q (q (w 0x19e065802080c3 0x82036c24f0041 0x49c0104071853e 0x1e60c0802080eb) (w 0x8203fc2f90041 0x1cc0104081843e 0x20e042802080e7 0x82009c0130041)) (q (w 0xd4010402f805e 0x5dc0ac81a08043 0xfe0b9803e806b 0x11201dc0030075) (w 0xc08540458006 0x22e00181aa810b 0x232048c0030211 0xc039408d8006))) (q (q (w 0x1ce0fd82c08007 0xb2402680710511 0x5e11180168133 0xe8a04dc0710839) (w 0x53404640a182ee 0x241be83a30636 0x2841c583b9058e 0x6000800906fa)) (q (w 0x204035844100ed 0x82402983b70786 0x3c41158229012e 0x8c4149828d078e) (w 0x5dc21082dd03ca 0xebc00680090702 0x8ec1ae405385c2 0x21c044800080d7)))) (q (q (q (w 0xebc0bb80268003 0x19c0498002804f 0xdc04e4003822e 0xd40cd808f0036) (w 0x5640138111052e 0xb840bb842105ba 0x91200dc3af001a 0xf841d280b100ae)) (q (w 0xebc01ac15902ee 0xba00dc01b077e 0x5dc1a783290096 0x6c08b8027006a) (w 0x2d4122401b875e 0x772011c3eb0046 0x241bd40278452 0xd604a8026805f))) (q (q (w 0xdb201bc04906e1 0xde01b80578012 0x13c00c804b03d5 0x241b681170676) (w 0xdc41bb818b007a 0x53402b4037806e 0xde1b7803706e2 0x26c038805503d1)) (q (w 0x4e06c8012807b 0x69a025c06d0115 0x1560088007001e 0x49403a80250025) (w 0x9602f807e8027 0xda02bc17b006d 0xa5c01b406782ea 0x1d607a80ee80db)))))) (q (q (q (q (q (w 0x3fa03bc0f50185 0x3d4002407f81ea 0x8e0118036800b 0xe5a01bc07b05b9) (w 0x1ca03dc3af009e 0x1741e1802d0096 0xefc03d806500fa 0x6c1b58053005b)) (q (w 0xda02ec0090702 0x11a01bc06d00ae 0x241c040478506 0x19c0ad802280af) (w 0x17602e83608047 0x72032c3af0046 0xf0a00ec15b044e 0x1dc034809f0852))) (q (q (w 0x1240278019000a 0xebc00d8117029a 0x161cb820100ca 0x141df801d075d) (w 0x161d7817700ba 0x95c19880f70405 0xb7c16e82310516 0x6bc1d7817704de)) (q (w 0xb40068005076e 0x6c1b583c70156 0xd82002c3af05ee 0xb4002802300a6) (w 0x1600d836b075e 0x5dc0ad811d0051 0x15c1d7805d000a 0x360048378800b)))) (q (q (q (w 0x11a00cc28d0131 0x53c001401b8226 0x7616380048007 0x12011c2d30009) (w 0x6440024029859e 0x11e0288004805b 0x12024c18b0009 0x8fc002404f830a)) (q (w 0x14e0ca800480a3 0x1202bc1930009 0x63c002405d831a 0x19e175800480cb) (w 0x19a002c2e90009 0x8401e402d805a 0x36400982930016 0x5dc024800c8017))) (q (q (w 0xbdc00e804700ce 0xa540fa82b0801b 0xb7414681288027 0x4c006806b0596) (w 0x124042805d0076 0x11c0338065009e 0x342010c2f7003a 0x12c02c805b00c2)) (q (w 0x1c02a800f0022 0x4c0248021000f 0x194042805d0076 0xbdc023801d00ce) (w 0x11c00e80050066 0x1a006c00d05ee 0x10841eb8229051a 0x21401d8013001a))))) (q (q (q (q (w 0x14032805d0092 0xbdc00e804700ce 0x3602b8066800f 0x19a007c04700cd) (w 0xae403a807f01fa 0xda008c11b0232 0xb8401f402185c2 0xde00383aa8067)) (q (w 0xaca011c0230059 0x19a016c04700c2 0xba014c02900e2 0x6cc00040218042) (w 0x80c01580e701d2 0x59407b816102c6 0x90c0b7832b0662 0x8c033839902fa))) (q (q (w 0xd3400e82e1008e 0xe14119826f073a 0x5402280308003 0x1bc11d80830026) (w 0x14c01382290076 0x11c0068067000a 0xb8416d8151003a 0x8041c280010516)) (q (w 0xd6c010802f003a 0x1cc0134001806e 0x1340028011012a 0x3600e80190052) (w 0x45c0a880170751 0x41d38063070a 0x92000c35b005e 0x17c09f4011808e)))) (q (q (q (w 0xd40024013808e 0xc3a00ac047001e 0x1e4009800500a2 0x8241d083a9008e) (w 0xea2009c2e1003a 0x504023800500a2 0x3200bc2e1003a 0x5c16d801f00e2)) (q (w 0x4c1d3800906f6 0x4010801d05c2 0xe12000c365006e 0x1404a803b00ae) (w 0x74170800f0036 0x65a006c001008e 0xe400182290066 0x77c0f480430282))) (q (w 0x254048802d055e 0x74170800f000a 0x241bd804700c2 0x6003800d0002) (w 0x1040004003824a 0xb840058000800b 0x4400a80028003 0x400e800505c2))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2339179 : (runProg 5 (evenMask 217) (s2339179,get4 s2339179 0) p2339179).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h14 h28 h32 h44 h48 h56 h58 h59 h60 h120 h122 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2339179 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2117,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z595,(R u120 Z2685 120),Z595,Z595⟩,⟨(R u71 Z1172 71),Z3339,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1581,(R Z4033 u63 63),Z1581,Z1581⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z2251,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z843 65),(R u120 Z2834 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u121 Z1276 121),Z3712,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1658,(R Z4067 u32 32),Z1658,Z1658⟩⟩,⟨⟨(R u71 Z366 71),Z2427,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z910,(R (R (R u121 Z2945 121) u122 122) u123 123),Z910,Z910⟩,⟨Z1384,Z3875,Z1384,Z1384⟩,⟨Z1755,(R (R Z4142 u43 43) u51 51),Z1755,Z1755⟩⟩,⟨⟨Z481,(R Z2641 u123 123),Z481,Z481⟩,⟨Z1019,(R u126 (R Z3209 u122 122) 126),Z1019,Z1019⟩,⟨(R (R Z1469 u25 25) u61 61),(R Z3959 u63 63),(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,(R u101 Z1936 101)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z2143 u44 44) u58 58),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u14 Z609 14),Z2748,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u120 Z1215 120),Z3509,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z1585,(R Z4038 u27 27),Z1585,Z1585⟩⟩,⟨⟨Z141,(R u101 Z2304 101),Z141,Z141⟩,⟨Z875,Z2850,Z875,Z875⟩,⟨Z1282,Z3763,Z1282,Z1282⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z4071 u32 32) u43 43),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨(R u71 Z370 71),(R u48 (R Z2457 u44 44) 48),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z948,(R u126 (R u121 Z3136 121) 126),Z948,Z948⟩,⟨(R Z1392 u123 123),Z3904,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z1799,(R (R Z4161 u51 51) u63 63),Z1799,Z1799⟩⟩,⟨⟨(R Z488 u78 78),(R Z2646 u123 123),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1032,(R Z3258 u123 123),Z1032,Z1032⟩,⟨Z1498,(R Z3994 u51 51),Z1498,Z1498⟩,(R u101 (R u71 Z1988 71) 101)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z2168 u122 122),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z740 71),(R u126 Z2788 126),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u120 Z1226 120),Z3568,(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨Z1592,(R (R Z4042 u27 27) u43 43),Z1592,Z1592⟩⟩,⟨⟨Z181,Z2329,Z181,Z181⟩,⟨Z892,(R u120 Z2909 120),Z892,Z892⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),Z3782,(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z1310 u25 25) u28 28) u58 58)⟩,⟨Z1729,(R Z4094 u51 51),Z1729,Z1729⟩⟩,⟨⟨(R u14 Z452 14),Z2541,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z964,(R u121 Z3143 121),Z964,Z964⟩,⟨Z1423,Z3914,Z1423,Z1423⟩,(R Z1844 u44 44)⟩,⟨⟨Z535,Z2663,Z535,Z535⟩,⟨(R Z1072 u69 69),(R u126 (R u120 Z3292 120) 126),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u14 Z1517 14),(R Z4002 u32 32),(R u14 Z1517 14),(R u14 Z1517 14)⟩,(R u120 Z2049 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z2219 u123 123),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z790,(R u126 Z2796 126),Z790,Z790⟩,⟨(R u121 Z1268 121),Z3633,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1605,(R Z4050 u32 32),Z1605,Z1605⟩⟩,⟨⟨(R u71 Z321 71),(R u126 Z2372 126),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z904,(R u121 Z2941 121),Z904,Z904⟩,⟨(R Z1336 u122 122),Z3862,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z1750,(R Z4130 u63 63),Z1750,Z1750⟩⟩,⟨⟨Z469,(R Z2588 u122 122),Z469,Z469⟩,⟨Z997,(R u126 Z3188 126),Z997,Z997⟩,⟨Z1431,(R Z3943 u27 27),Z1431,Z1431⟩,(R u101 (R Z1904 u69 69) 101)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z2677,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1128,Z3321,Z1128,Z1128⟩,⟨(R u126 Z1541 126),(R Z4017 u27 27),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2059 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z596,(R u120 Z2692 120),Z596,Z596⟩,⟨(R u71 Z1174 71),Z3352,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1582,(R Z4034 u27 27),Z1582,Z1582⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z2253,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z845 65),(R u120 Z2837 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 Z1277 121),Z3713,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z4068 u32 32),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u71 Z367 71),(R Z2430 u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z913,(R u60 (R u59 Z3057 59) 60),Z913,Z913⟩,⟨(R Z1389 u123 123),Z3881,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z1758,(R (R Z4146 u43 43) u63 63),Z1758,Z1758⟩⟩,⟨⟨Z482,(R Z2642 u123 123),Z482,Z482⟩,⟨Z1021,(R u126 (R Z3210 u122 122) 126),Z1021,Z1021⟩,⟨(R (R Z1470 u25 25) u61 61),(R Z3982 u27 27),(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩,(R u101 Z1937 101)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z2164 u122 122),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z647 u69 69) u78 78),Z2753,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨(R u120 Z1217 120),Z3512,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z1586,(R Z4039 u27 27),Z1586,Z1586⟩⟩,⟨⟨Z161,(R u101 Z2307 101),Z161,Z161⟩,⟨Z877,Z2858,Z877,Z877⟩,⟨Z1288,Z3775,Z1288,Z1288⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z4073 u32 32),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨(R u65 Z415 65),(R u121 Z2516 121),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z952,(R u126 (R u121 Z3137 121) 126),Z952,Z952⟩,⟨(R Z1393 u123 123),(R Z3906 u27 27),(R Z1393 u123 123),(R Z1393 u123 123)⟩,Z1813⟩,⟨⟨Z493,Z2647,Z493,Z493⟩,⟨Z1054,(R Z3259 u123 123),Z1054,Z1054⟩,⟨Z1500,(R Z3998 u63 63),Z1500,Z1500⟩,(R u101 (R u71 Z1997 71) 101)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2198,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u71 Z748 71),(R u126 (R u120 Z2790 120) 126),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u120 Z1227 120),Z3569,(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨Z1597,(R Z4044 u27 27),Z1597,Z1597⟩⟩,⟨⟨Z184,(R u48 (R u14 Z2342 14) 48),Z184,Z184⟩,⟨Z894,(R u120 Z2910 120),Z894,Z894⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),Z3830,(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z1311 u25 25) u28 28) u58 58)⟩,⟨Z1732,(R Z4102 u63 63),Z1732,Z1732⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z2563 u49 49) u58 58),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z966,(R u121 Z3144 121),Z966,Z966⟩,⟨Z1425,Z3920,Z1425,Z1425⟩,Z1867⟩,⟨⟨Z538,(R u60 Z2667 60),Z538,Z538⟩,⟨(R Z1075 u69 69),(R u126 Z3294 126),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u126 Z1533 126),Z4004,(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2050⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z2220 u123 123),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z801,(R u126 Z2797 126),Z801,Z801⟩,⟨(R u121 Z1270 121),Z3658,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1654,(R Z4064 u63 63),Z1654,Z1654⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z2377 u78 78) u112 112),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z905,(R u121 Z2942 121),Z905,Z905⟩,⟨(R Z1337 u122 122),Z3863,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z1751,(R Z4131 u63 63),Z1751,Z1751⟩⟩,⟨⟨Z470,(R Z2589 u122 122),Z470,Z470⟩,⟨Z1000,(R u126 (R Z3205 u122 122) 126),Z1000,Z1000⟩,⟨Z1432,(R Z3945 u32 32),Z1432,Z1432⟩,(R u37 Z1911 37)⟩,⟨⟨Z573,(R u120 Z2679 120),Z573,Z573⟩,⟨(R u71 Z1165 71),Z3331,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u126 Z1544 126),(R Z4019 u32 32),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u121 Z2093 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z597,(R u101 Z2736 101),Z597,Z597⟩,⟨Z1182,Z3433,Z1182,Z1182⟩,⟨Z1583,(R (R Z4035 u27 27) u32 32),Z1583,Z1583⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z2258,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z851 65),(R u120 Z2841 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 Z1279 121),Z3715,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z4069 u32 32),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨(R u71 Z368 71),(R Z2432 u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z915,(R u60 (R (R (R Z3078 u28 28) u44 44) u58 58) 60),Z915,Z915⟩,⟨(R Z1390 u123 123),Z3896,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z1760,(R Z4153 u51 51),Z1760,Z1760⟩⟩,⟨⟨Z486,(R Z2644 u123 123),Z486,Z486⟩,⟨Z1023,Z3240,Z1023,Z1023⟩,⟨Z1495,(R Z3984 u32 32),Z1495,Z1495⟩,(R u101 Z1939 101)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z2166 u122 122),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z736 71),(R u126 (R u120 Z2781 120) 126),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1219,Z3563,Z1219,Z1219⟩,⟨Z1588,(R Z4040 u27 27),Z1588,Z1588⟩⟩,⟨⟨Z164,(R u101 Z2310 101),Z164,Z164⟩,⟨Z879,(R u120 Z2906 120),Z879,Z879⟩,⟨Z1305,Z3776,Z1305,Z1305⟩,⟨Z1712,(R (R Z4074 u32 32) u51 51),Z1712,Z1712⟩⟩,⟨⟨(R u65 Z418 65),(R u121 Z2525 121),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z958,(R u126 (R u121 Z3138 121) 126),Z958,Z958⟩,⟨Z1421,(R Z3909 u32 32),Z1421,Z1421⟩,Z1818⟩,⟨⟨Z525,(R u60 Z2661 60),Z525,Z525⟩,⟨Z1058,(R Z3260 u123 123),Z1058,Z1058⟩,⟨(R u14 Z1506 14),Z3999,(R u14 Z1506 14),(R u14 Z1506 14)⟩,(R u101 (R u71 Z1999 71) 101)⟩⟩,⟨⟨⟨Z35,Z2201,Z35,Z35⟩,⟨(R u71 Z751 71),(R u126 (R u120 Z2793 120) 126),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u120 Z1228 120),Z3570,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z1598,(R (R Z4045 u27 27) u51 51),Z1598,Z1598⟩⟩,⟨⟨Z186,(R u14 Z2347 14),Z186,Z186⟩,⟨Z895,(R u121 Z2939 121),Z895,Z895⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z3854,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z1734,(R Z4109 u51 51),Z1734,Z1734⟩⟩,⟨⟨Z456,(R (R Z2565 u49 49) u58 58),Z456,Z456⟩,⟨Z970,(R u121 Z3149 121),Z970,Z970⟩,⟨Z1426,(R Z3930 u51 51),Z1426,Z1426⟩,Z1870⟩,⟨⟨Z546,(R u120 Z2674 120),Z546,Z546⟩,⟨Z1076,(R u120 Z3299 120),Z1076,Z1076⟩,⟨Z1537,(R Z4012 u51 51),Z1537,Z1537⟩,(R u120 Z2053 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z2221 u123 123),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z806 u78 78) u112 112),(R u126 Z2799 126),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u121 Z1271 121),Z3665,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1655,(R Z4065 u32 32),Z1655,Z1655⟩⟩,⟨⟨Z334,Z2382,Z334,Z334⟩,⟨Z906,(R u121 Z2943 121),Z906,Z906⟩,⟨(R Z1340 u122 122),Z3864,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z1752,(R Z4135 u51 51),Z1752,Z1752⟩⟩,⟨⟨Z476,(R Z2591 u122 122),Z476,Z476⟩,⟨Z1017,(R u126 (R Z3206 u122 122) 126),Z1017,Z1017⟩,⟨Z1434,Z3947,Z1434,Z1434⟩,(R u101 Z1933 101)⟩,⟨⟨Z585,(R u120 Z2680 120),Z585,Z585⟩,⟨(R u71 Z1169 71),Z3335,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1553,Z4023,Z1553,Z1553⟩,(R u121 Z2102 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u14 Z605 14),(R u101 Z2742 101),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1213,Z3437,Z1213,Z1213⟩,⟨Z1584,(R Z4037 u27 27),Z1584,Z1584⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z2264,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z864,Z2843,Z864,Z864⟩,⟨(R u121 Z1280 121),Z3762,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z4070 u32 32),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨(R u71 Z369 71),(R u48 Z2449 48),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z945,(R u126 (R u121 Z3132 121) 126),Z945,Z945⟩,⟨(R Z1391 u123 123),Z3902,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z1761,(R Z4157 u63 63),Z1761,Z1761⟩⟩,⟨⟨(R Z487 u78 78),(R Z2645 u123 123),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1028,Z3253,Z1028,Z1028⟩,⟨Z1496,Z3987,Z1496,Z1496⟩,(R u101 Z1940 101)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z2167 u122 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z739 71),(R u126 Z2784 126),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1225,Z3564,Z1225,Z1225⟩,⟨Z1589,(R Z4041 u27 27),Z1589,Z1589⟩⟩,⟨⟨Z180,(R u101 Z2311 101),Z180,Z180⟩,⟨Z882,(R u120 Z2907 120),Z882,Z882⟩,⟨(R (R Z1309 u25 25) u28 28),Z3780,(R (R Z1309 u25 25) u28 28),(R (R Z1309 u25 25) u28 28)⟩,⟨Z1726,(R (R Z4078 u32 32) u63 63),Z1726,Z1726⟩⟩,⟨⟨Z440,(R u121 Z2529 121),Z440,Z440⟩,⟨Z961,(R u121 Z3142 121),Z961,Z961⟩,⟨Z1422,(R Z3910 u32 32),Z1422,Z1422⟩,Z1831⟩,⟨⟨Z529,(R u60 Z2662 60),Z529,Z529⟩,⟨(R Z1070 u69 69),Z3264,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u14 Z1508 14),(R Z4000 u27 27),(R u14 Z1508 14),(R u14 Z1508 14)⟩,(R u101 (R u71 Z2000 71) 101)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z2217 u123 123),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u48 (R u14 Z771 14) 48),(R u126 (R u120 Z2794 120) 126),(R u48 (R u14 Z771 14) 48),(R u48 (R u14 Z771 14) 48)⟩,⟨(R u121 Z1265 121),Z3589,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1600,(R (R Z4049 u27 27) u63 63),Z1600,Z1600⟩⟩,⟨⟨(R u71 Z320 71),(R u126 Z2361 126),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z899,(R u121 Z2940 121),Z899,Z899⟩,⟨(R (R Z1313 u25 25) u58 58),Z3859,(R (R Z1313 u25 25) u58 58),(R (R Z1313 u25 25) u58 58)⟩,⟨Z1749,(R Z4113 u63 63),Z1749,Z1749⟩⟩,⟨⟨(R u14 Z459 14),(R Z2567 u58 58),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R Z996 u28 28),(R u126 Z3187 126),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1428,(R Z3938 u63 63),Z1428,Z1428⟩,(R u37 (R Z1888 u5 5) 37)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z2676,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1126,(R u126 (R u120 Z3305 120) 126),Z1126,Z1126⟩,⟨(R u126 Z1539 126),(R Z4016 u63 63),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u120 Z2056 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2222 u123 123),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z840 65),(R u120 Z2833 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 Z1274 121),Z3708,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1657,(R Z4066 u32 32),Z1657,Z1657⟩⟩,⟨⟨(R u71 Z365 71),Z2420,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z907,(R u121 Z2944 121),Z907,Z907⟩,⟨Z1381,Z3868,Z1381,Z1381⟩,⟨Z1753,(R Z4139 u63 63),Z1753,Z1753⟩⟩,⟨⟨Z480,(R Z2592 u122 122),Z480,Z480⟩,⟨Z1018,(R u126 (R Z3207 u122 122) 126),Z1018,Z1018⟩,⟨Z1437,(R Z3955 u51 51),Z1437,Z1437⟩,(R u101 Z1934 101)⟩,⟨⟨Z593,Z2683,Z593,Z593⟩,⟨(R u71 Z1171 71),Z3337,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1580,(R Z4029 u51 51),Z1580,Z1580⟩,(R u121 Z2106 121)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2339179 ok2339179)
