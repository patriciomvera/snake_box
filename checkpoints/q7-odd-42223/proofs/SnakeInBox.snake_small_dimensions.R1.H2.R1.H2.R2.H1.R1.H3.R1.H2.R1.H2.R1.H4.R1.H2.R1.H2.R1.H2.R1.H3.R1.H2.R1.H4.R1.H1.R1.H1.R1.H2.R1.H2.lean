import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2478301 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 123159664394326) (lf 286725) (lf 286725)) (lf 12752191654) (lf 140202699612375) (lf 1153061708313116862)) (node (lf 1220629) (lf 69823350956079) (lf 7047274569) (lf 3277119)) (node (lf 35736342749213) (lf 44535120437257) (lf 9298226494919463764140) (lf 3441021)) (node (lf 128654538801323) (lf 1761367) (lf 958565) (lf 16912449576))) (node (node (lf 79791760533807327459983364) (lf 94905178124558541550665770) (lf 141302345474257) (lf 1157563658807279808)) (node (lf 2214797321) (lf 17114325179) (lf 128108541542600) (lf 3342667)) (node (lf 123708011454623) (lf 1679437) (lf 140203773485231) (lf 15301640199)) (node (lf 4228243495) (lf 696345) (lf 2056315) (lf 12482936890))) (node (node (lf 647185) (lf 68723570860077) (lf 15772475619) (lf 3162383)) (node (lf 120409073885339) (lf 141300197744817) (lf 59930565189677) (lf 3539301)) (node (lf 55528088969251) (lf 15906480269) (lf 132507192107185) (lf 125354526933016)) (node (lf 62126769446959) (lf 68725718605909) (lf 16846119099) (lf 13422362691))) (node (node (lf 9731940489) (lf 139100906021037) (lf 1892455) (lf 3408169)) (node (lf 8117414157133615939724) (lf 55531042086981) (lf 139104127639781) (lf 3482023)) (node (lf 31339370061861) (lf 123709085556937) (lf 1007735) (lf 125354795368476)) (node (lf 864788446912544912) (lf 1008927827197264028) (lf 9445872513899808129212) (lf 15033172047)))) (node (node (node (node (lf 2483101701) (lf 139652339056726) (lf 2483101701) (lf 2483101701)) (lf 1515577) (lf 1843297) (lf 141304359002305)) (node (lf 1286293) (lf 11732696719070832476190) (lf 62129454227497) (lf 3440961)) (node (lf 35736342732817) (lf 1044949476249747652) (lf 69826572574823) (lf 3383707)) (node (lf 97318390292645) (lf 118211594469526) (lf 7852564565) (lf 109962706092076))) (node (node (lf 1155085) (lf 105015911211163) (lf 1013431976714698912) (lf 3252619)) (node (lf 828750302635278484) (lf 17114325151) (lf 109412288176133265261609002) (lf 3391829)) (node (lf 123705863938193) (lf 5436448781) (lf 9372022478413690945710) (lf 85772107743256)) (node (lf 12819243183) (lf 1794139) (lf 8389615675) (lf 131953878499386))) (node (node (lf 1302673) (lf 68723839311901) (lf 107598678076773038304280612) (lf 3326223)) (node (lf 1286173) (lf 9445602264933595545776) (lf 62129722662957) (lf 3359083)) (node (lf 10773348923200854310916) (lf 909391) (lf 132507057856689) (lf 139648178307096)) (node (lf 62126769446957) (lf 68725718556749) (lf 14020088513050675216444) (lf 16912449603))) (node (node (lf 11879456905) (lf 16980123837) (lf 108203214782563847118569510) (lf 3195179)) (node (lf 4228128799) (lf 125907840344261) (lf 132507057823949) (lf 3252619)) (node (lf 89464347826474012186542088) (lf 132506252353737) (lf 1007667) (lf 139648446742556)) (node (lf 3959840803) (lf 69825498701911) (lf 14093884496544902529118) (lf 16107823216)))) (node (node (node (node (lf 319495) (lf 138553766936676) (lf 319495) (lf 319495)) (lf 3825541145) (lf 6510321697) (lf 141304224686305)) (node (lf 14429659287) (lf 140200686117051) (lf 7584161865) (lf 3227973)) (node (lf 53330676293649) (lf 647245) (lf 110620845065368920025317422) (lf 3539327)) (node (lf 6936768500368374268044) (lf 5839167561) (lf 1040503) (lf 117659287601196))) (node (node (lf 9887797112474236461060) (lf 1126004373065261226) (lf 1153045214430625952) (lf 3449251)) (node (lf 1269787) (lf 96716463925156082222497824) (lf 16040943787) (lf 3211615)) (node (lf 123708011454617) (lf 14832771277) (lf 13577312605488510992464) (lf 105563317338136)) (node (lf 16040452267) (lf 14832853203) (lf 17114833147) (lf 12885549120))) (node (node (lf 1187857) (lf 12953559227) (lf 130307766132963) (lf 3522845)) (node (lf 85837127537679366701088780) (lf 9445602263833815416992) (lf 68726792429645) (lf 3211631)) (node (lf 56628003282983) (lf 1958095) (lf 8892402629997261095088) (lf 105563585773596)) (node (lf 91882494582086001678942224) (lf 139103322218715) (lf 141304224768221) (lf 125357748158536))) (node (node (lf 14027202705) (lf 16980091053) (lf 1071984270166769830) (lf 3391789)) (node (lf 12819112095) (lf 56630687899719) (lf 132507057627309) (lf 3449251)) (node (lf 32438747504683) (lf 8855378520966094717072) (lf 2056437) (lf 13422362664)) (node (lf 103366442385556) (lf 69825364418591) (lf 14093884494345342271550) (lf 17047347326)))) (node (node (node (node (lf 40134925950981) (lf 139653412798566) (lf 40134925950981) (lf 40134925950981)) (lf 12953526425) (lf 141302345490653) (lf 1157564759124345056)) (node (lf 1302679) (lf 140200686117039) (lf 132506789404901) (lf 3195211)) (node (lf 106113677910173) (lf 1794253) (lf 140203907735783) (lf 11543085063)) (node (lf 8707709976289488437388) (lf 712777) (lf 8523800663) (lf 139649520484396))) (node (node (lf 112160656195725) (lf 35738222026797) (lf 6778806307) (lf 3211529)) (node (lf 1270064576834289691) (lf 11806208974138999439392) (lf 62129722712165) (lf 3375461)) (node (lf 8265006124671624773776) (lf 15906480325) (lf 13577312605488242360368) (lf 13892780056)) (node (lf 1450033) (lf 16846151899) (lf 17114816747) (lf 125357211287616))) (node (node (lf 3288473609) (lf 12685107373) (lf 8707908163813707907236) (lf 3211559)) (node (lf 121506572230797) (lf 811075) (lf 110016824881924623630434348) (lf 3375473)) (node (lf 15436464295) (lf 62128917192777) (lf 974965) (lf 13892812828)) (node (lf 106114751766673) (lf 123709890863261) (lf 139104127525053) (lf 688207))) (node (node (lf 1728661) (lf 1564735) (lf 7047274597) (lf 3359035)) (node (lf 14966579351) (lf 126457663258823) (lf 139104127393965) (lf 3219847)) (node (lf 102816082665643) (lf 1794259) (lf 2056403) (lf 14362001448)) (node (lf 134153036398740) (lf 123710025195679) (lf 140203773386943) (lf 15435874388))))) (node (node (node (node (node (lf 548869) (lf 125358687682646) (lf 548869) (lf 548869)) (lf 12752191638) (lf 140202699579551) (lf 1148555359906676926)) (node (lf 46731190509573) (lf 69823350956063) (lf 7047274537) (lf 3350935)) (node (lf 35736342749209) (lf 5436416009) (lf 1957999) (lf 3473789)) (node (lf 128655344124075) (lf 122609976631495) (lf 958549) (lf 17046683688))) (node (node (lf 110511187435657) (lf 94905178124558541550665754) (lf 123709890896033) (lf 3187075)) (node (lf 84626873552489231146975240) (lf 140200551866543) (lf 1925227) (lf 3178833)) (node (lf 88521223381137) (lf 5436448837) (lf 140203773452463) (lf 15435874311)) (node (lf 7449468967) (lf 794697) (lf 8523849851) (lf 117660227125306))) (node (node (lf 647199) (lf 68723570860061) (lf 128658297356515) (lf 3211535)) (node (lf 12550660251) (lf 141300197744801) (lf 68726792478765) (lf 3359079)) (node (lf 24741763391493) (lf 663631) (lf 132507192074449) (lf 126454038577176)) (node (lf 35737416605737) (lf 68725718605853) (lf 2072701) (lf 688195))) (node (node (lf 10805715085) (lf 139100906021021) (lf 108203214782563847118798918) (lf 3424553)) (node (lf 8117414155484147122316) (lf 55530505150469) (lf 130307900350637) (lf 3539313)) (node (lf 89462576903014139050622984) (lf 132505178579145) (lf 974947) (lf 126454307012636)) (node (lf 1080969475564880044) (lf 1135028616763637916) (lf 9335178535360133824700) (lf 15301640271)))) (node (node (node (node (lf 4630585349) (lf 139653010145376) (lf 4630585349) (lf 4630585349)) (lf 35737953443865) (lf 6510338141) (lf 141304358904033)) (node (lf 10537345173) (lf 12953575611) (lf 7047258185) (lf 3473729)) (node (lf 53330676293661) (lf 936859236700815496) (lf 69826572574767) (lf 3408255)) (node (lf 130304007577771) (lf 122060220711062) (lf 16980549861) (lf 11543371820))) (node (node (lf 24740957921293) (lf 138001528610971) (lf 1153045214564941984) (lf 3285391)) (node (lf 828746454143238280) (lf 9371810785588751483038) (lf 16040960235) (lf 3424597)) (node (lf 123708011454621) (lf 6241755205) (lf 1974385) (lf 10200875032)) (node (lf 16040468655) (lf 6376104027) (lf 8523833451) (lf 138550948364346))) (node (node (lf 1433745) (lf 68723570745373) (lf 107598382910851810972958756) (lf 3522841)) (node (lf 33537319477269) (lf 9445602264933595545760) (lf 68727060930637) (lf 3391851)) (node (lf 15369347237) (lf 1712335) (lf 132507057660081) (lf 10469310492)) (node (lf 35737416572945) (lf 68725718556701) (lf 14020088513050138345532) (lf 13422420040))) (node (node (lf 14026940553) (lf 106115557073053) (lf 1071984270166999238) (lf 3260715)) (node (lf 6375612447) (lf 13691846853) (lf 132507057823917) (lf 3375481)) (node (lf 89464347826477860678582280) (lf 123709085524113) (lf 811091) (lf 11543085096)) (node (lf 12685090981) (lf 69825498701855) (lf 14093884496544902529086) (lf 16912449615)))) (node (node (node (node (lf 581639) (lf 139653278580836) (lf 581639) (lf 581639)) (lf 1581241) (lf 53332555735073) (lf 141304224686273)) (node (lf 10671562903) (lf 12953575599) (lf 7584161833) (lf 3227975)) (node (lf 87046200935750735069642768) (lf 745551) (lf 110621361574202983892762670) (lf 10200743943)) (node (lf 8707709976289488486564) (lf 712789) (lf 974951) (lf 125355869110316))) (node (node (lf 95118293082253) (lf 1126004373065261210) (lf 1859683) (lf 3482023)) (node (lf 32437673631771) (lf 11806208975238779568176) (lf 15772442795) (lf 3277151)) (node (lf 123708011454609) (lf 15906513101) (lf 13577312605488510992432) (lf 10201096216)) (node (lf 12819226791) (lf 16846135515) (lf 16980599019) (lf 13893107776))) (node (node (lf 1140957193) (lf 106115557187757) (lf 130307497681061) (lf 3178785)) (node (lf 85837127663781805736280084) (lf 565315) (lf 68726792429613) (lf 3285391)) (node (lf 10846892702916925472774) (lf 1712209) (lf 9445818464107209818288) (lf 10469531676)) (node (lf 106114751783085) (lf 123709890977949) (lf 141304224768189) (lf 131954818023496))) (node (node (lf 7674638256168252833928) (lf 16980091037) (lf 1071983720075411622) (lf 3457325)) (node (lf 14966595743) (lf 98530627489893313900199942) (lf 139104127590605) (lf 3473785)) (node (lf 32438613270563) (lf 6107603027) (lf 2007267) (lf 647208)) (node (lf 134153036562596) (lf 105784551419033653416149022) (lf 141304358985967) (lf 14362001492)))) (node (node (node (node (lf 22541666230281) (lf 138554572243056) (lf 22541666230281) (lf 22541666230281)) (lf 1531963) (lf 123710025212065) (lf 1157564759124345024)) (node (lf 1761431) (lf 140200686117023) (lf 128108608659657) (lf 3244363)) (node (lf 123705863954589) (lf 1925325) (lf 132507192058031) (lf 13422362631)) (node (lf 1433647) (lf 712729) (lf 7986798679) (lf 109963645616186))) (node (node (lf 112161729937549) (lf 35738222026781) (lf 7181492323) (lf 3227913)) (node (lf 10671595675) (lf 106115691421873) (lf 68727060930667) (lf 3391845)) (node (lf 8265006124671490523280) (lf 13758931085) (lf 13577312604388730732592) (lf 10201235480)) (node (lf 26941189365801) (lf 14967070875) (lf 17114816731) (lf 131954281152576))) (node (node (lf 5435957257) (lf 12685107357) (lf 9003056068993060733092) (lf 3227943)) (node (lf 121508719730837) (lf 1613893) (lf 132507057873125) (lf 3408241)) (node (lf 26940786663461) (lf 62127843385361) (lf 1007733) (lf 10469670940)) (node (lf 132504104607917) (lf 139103322218653) (lf 9445872513900345131228) (lf 1695828))) (node (node (lf 1269911) (lf 35738356244527) (lf 57731273498665) (lf 3522875)) (node (lf 14966841503) (lf 126458200178887) (lf 9298240007368016167116) (lf 3375485)) (node (lf 129205167038635) (lf 6241820741) (lf 1859795) (lf 15301640232)) (node (lf 12819308695) (lf 140202833862871) (lf 1153061709118554334) (lf 16107044948))))) (node (node (node (node (node (lf 1161964990027055108) (lf 131955757547606) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 12349390998) (lf 9371954918371161129118) (lf 141304359002353)) (node (lf 10537345173) (lf 69823216705583) (lf 7584161893) (lf 3375425)) (node (lf 53330676293663) (lf 114912455614661) (lf 69826572574827) (lf 3539325)) (node (lf 1417261) (lf 122060220809414) (lf 8389566565) (lf 102266124582956))) (node (node (lf 10201727113) (lf 94905178124558541550600218) (lf 141302345474209) (lf 3195139)) (node (lf 88520954912905) (lf 140200551866527) (lf 7449976939) (lf 3244369)) (node (lf 123705863938201) (lf 6241787981) (lf 8855513644349823500462) (lf 16107044871)) (node (lf 7449600047) (lf 794649) (lf 8389615723) (lf 125356808634426))) (node (node (lf 647215) (lf 35738221912093) (lf 1876069) (lf 3244303)) (node (lf 14698373275) (lf 141300197695649) (lf 68727060930661) (lf 3424615)) (node (lf 55528357437477) (lf 647239) (lf 132507191877809) (lf 131951596797976)) (node (lf 26941055115281) (lf 68725987057749) (lf 14020088513050675347548) (lf 14362001475))) (node (node (lf 14026940557) (lf 12953559213) (lf 108203214782563847118798886) (lf 3457321)) (node (lf 8117414157133615890572) (lf 55531042021381) (lf 139104127639725) (lf 3359091)) (node (lf 89464347826477860678582308) (lf 132506252353741) (lf 1007715) (lf 131951865233436)) (node (lf 1080961229026328720) (lf 1826911) (lf 9445872510601273245884) (lf 15302516836)))) (node (node (node (node (lf 4630814725) (lf 126459138850916) (lf 4630814725) (lf 4630814725)) (lf 4362543145) (lf 6510338129) (lf 141304358904001)) (node (lf 1237015) (lf 106115691405487) (lf 7047258153) (lf 3522881)) (node (lf 35736342700049) (lf 1044949476249747592) (lf 69826438324327) (lf 3441023)) (node (lf 103915728511141) (lf 999917328870719638) (lf 2072821) (lf 13892943916))) (node (node (lf 24740957888517) (lf 138001260044443) (lf 9445746397716005126304) (lf 3326211)) (node (lf 828750302635278472) (lf 1581121) (lf 16846266603) (lf 3178845)) (node (lf 106113677861009) (lf 7315628109) (lf 62129856946225) (lf 94568200896536)) (node (lf 11745452199) (lf 6376087579) (lf 8523833435) (lf 139650460008506))) (node (node (lf 1433759) (lf 11658630518499585654812) (lf 107598678058756990325784612) (lf 3162395)) (node (lf 51131384602653) (lf 9445602264933595480224) (lf 68727060930605) (lf 3441003)) (node (lf 15302230181) (lf 1695943) (lf 9445818464107210014928) (lf 94568469331996)) (node (lf 62126769446953) (lf 68725718491165) (lf 114852565098911132447113276) (lf 13422461000))) (node (node (lf 11879587985) (lf 139101174472877) (lf 1071984270166999206) (lf 3309867)) (node (lf 6375596059) (lf 15302492357) (lf 139104396091597) (lf 3408249)) (node (lf 89464347826477860678565896) (lf 132505178546321) (lf 811059) (lf 12482723880)) (node (lf 12685090965) (lf 69825364451415) (lf 14093884496544902398014) (lf 16913129596)))) (node (node (node (node (lf 1122313) (lf 131956831289446) (lf 1122313) (lf 1122313)) (lf 1515673) (lf 6510223393) (lf 141304224555201)) (node (lf 118208171548823) (lf 12953575583) (lf 62129453998121) (lf 3342663)) (node (lf 87046201075363972919787536) (lf 876623) (lf 132507192090855) (lf 10469212167)) (node (lf 8707709976289488486540) (lf 794711) (lf 974935) (lf 131952938975276))) (node (node (lf 112711552868493) (lf 1126003273486385306) (lf 6913040483) (lf 3547567)) (node (lf 50031738724379) (lf 11806208975238779568160) (lf 9224444023324234498218) (lf 3318163)) (node (lf 8264866511433774596240) (lf 14027432077) (lf 111225344864161882050265136) (lf 109961363914776)) (node (lf 16040452263) (lf 14832853147) (lf 16980599003) (lf 12885590080))) (node (node (lf 5435957261) (lf 106115557187741) (lf 9003074085041039229124) (lf 3277089)) (node (lf 85837127663780156267462668) (lf 581699) (lf 68726792233005) (lf 3309935)) (node (lf 10847144907794593103878) (lf 62127843418185) (lf 9445818464106941382832) (lf 109961632350236)) (node (lf 132503030849709) (lf 139103053766813) (lf 139105067049149) (lf 138551887888456))) (node (node (lf 1237141) (lf 139100905906333) (lf 1908841) (lf 3522861)) (node (lf 14966579355) (lf 127008023060679) (lf 139104127590573) (lf 3539321)) (node (lf 10994520702001000833058) (lf 14698602707) (lf 2007251) (lf 1695784)) (node (lf 134153036562580) (lf 123710025195735) (lf 141304358985919) (lf 15033172052)))) (node (node (node (node (lf 40134926016521) (lf 139654083887216) (lf 40134926016521) (lf 40134926016521)) (lf 34638710399019) (lf 123710025113761) (lf 1157564759124213952)) (node (lf 14429708439) (lf 12819325103) (lf 132506789404873) (lf 3260747)) (node (lf 106113677910169) (lf 1925339) (lf 140203907735727) (lf 688135)) (node (lf 7449485359) (lf 794709) (lf 974905) (lf 12482895930))) (node (node (lf 112161730035853) (lf 68723839311931) (lf 15504023779) (lf 3178765)) (node (lf 102815008792731) (lf 106115691421857) (lf 62129722712109) (lf 3424613)) (node (lf 2617548835) (lf 15906611405) (lf 141303419363565) (lf 117657945423896)) (node (lf 35737416622121) (lf 1810525) (lf 17114816699) (lf 138551351017536))) (node (node (lf 3288604689) (lf 16980091067) (lf 9003074083391570215076) (lf 3326247)) (node (lf 6936696433977169445004) (lf 55530505183301) (lf 139104396091627) (lf 3441009)) (node (lf 31338833174565) (lf 62128917192721) (lf 958563) (lf 117658213859356)) (node (lf 132503030833297) (lf 139103053652125) (lf 9445872513900345131196) (lf 14362001487))) (node (node (lf 1728667) (lf 35738356244511) (lf 7584161895) (lf 3277117)) (node (lf 8191210140627843104918) (lf 1646665) (lf 8855504637150434525356) (lf 3391869)) (node (lf 129205167055019) (lf 5704818709) (lf 137455329886418) (lf 15435874344)) (node (lf 12819161239) (lf 123710025162911) (lf 1153061709118554302) (lf 16912449620))))) (node (node (node (node (node (lf 872488965) (lf 138552827412566) (lf 872488965) (lf 872488965)) (lf 12752044182) (lf 9371950412022486253726) (lf 141304359002337)) (node (lf 1253525) (lf 69823216705567) (lf 62129454227529) (lf 3408193)) (node (lf 35736342732825) (lf 110514274869385) (lf 62129856929839) (lf 3359103)) (node (lf 90673421238059478307602444) (lf 122060220809366) (lf 8389566549) (lf 105564659515436))) (node (node (lf 13422952585) (lf 105016045559979) (lf 1153045214564942032) (lf 3227907)) (node (lf 6789122479188201341064) (lf 17114325167) (lf 7315742763) (lf 3342673)) (node (lf 106113677893777) (lf 7315529805) (lf 9372026984762365821102) (lf 16912449543)) (node (lf 11879702695) (lf 598041) (lf 8389615707) (lf 126456320278586))) (node (node (lf 9961593105864873607174) (lf 68723839311917) (lf 107598678076773038304280644) (lf 3260687)) (node (lf 981886983952629915) (lf 7121298999747529801888) (lf 62129722662989) (lf 3457383)) (node (lf 55528088969221) (lf 778319) (lf 141303419347177) (lf 138548666662936)) (node (lf 62125695672361) (lf 68725987057693) (lf 14020088513050675347516) (lf 15301640259))) (node (node (lf 10805715081) (lf 12953559197) (lf 108203214755541699262988326) (lf 3522857)) (node (lf 2214846491) (lf 97926090784102505085681668) (lf 139104396091621) (lf 3391859)) (node (lf 89464347790445215167578120) (lf 132505178579089) (lf 1007699) (lf 138548935098396)) (node (lf 1080969475564863632) (lf 69825498701915) (lf 2089087) (lf 16107044943)))) (node (node (node (node (lf 73735) (lf 131956697071716) (lf 73735) (lf 73735)) (lf 4362543129) (lf 6510321745) (lf 141304358772929)) (node (lf 1253527) (lf 106115691405471) (lf 57731139051561) (lf 3547567)) (node (lf 53330676293657) (lf 1044949476249731208) (lf 69826438291503) (lf 3473791)) (node (lf 97318390243469) (lf 6510272597) (lf 2007269) (lf 11543412780))) (node (node (lf 42334217805837) (lf 855787295844155546) (lf 1153045214564843680) (lf 3350935)) (node (lf 828750302635262088) (lf 35738356260913) (lf 15906726059) (lf 3277149)) (node (lf 123705863905425) (lf 14027432133) (lf 62129856913457) (lf 102264782405656)) (node (lf 12819226795) (lf 14967087323) (lf 8523833403) (lf 109964048269376))) (node (node (lf 113261375897744) (lf 11658900734477227884572) (lf 107598678076773038304034852) (lf 3277083)) (node (lf 85835946946058649289785356) (lf 9445602264933327044768) (lf 62129722466349) (lf 3309933)) (node (lf 1368103) (lf 1827023) (lf 9445818464107210014896) (lf 102265050841116)) (node (lf 62126769446929) (lf 105180088500219139439820828) (lf 14020088509751603462204) (lf 117661166649416))) (node (node (lf 14027071633) (lf 12684992669) (lf 1044962122311188646) (lf 3326251)) (node (lf 10805829783) (lf 1630279) (lf 139104396091565) (lf 3424633)) (node (lf 1400875) (lf 132506252353681) (lf 111830139851395718072385586) (lf 12885426216)) (node (lf 12684927125) (lf 69825364451359) (lf 14093884496544365527102) (lf 17046683727)))) (node (node (node (node (lf 22541666164741) (lf 138553901154406) (lf 22541666164741) (lf 22541666164741)) (lf 12953526425) (lf 123710025212113) (lf 141303419248833)) (node (lf 14429659287) (lf 17114341567) (lf 7047028777) (lf 3162443)) (node (lf 88521357631641) (lf 12175328519692063703106) (lf 140203907735787) (lf 327687)) (node (lf 8707709974640019669132) (lf 6510272537) (lf 8523800679) (lf 138550008840236))) (node (node (lf 112711552966797) (lf 1548349) (lf 7181475939) (lf 3383707)) (node (lf 1270064574955225115) (lf 11806208975238511067168) (lf 1941613) (lf 3342687)) (node (lf 8265006124671624773784) (lf 14832738501) (lf 13577312605488510795824) (lf 10201194520)) (node (lf 16040583343) (lf 14967070931) (lf 16980598971) (lf 117660629778496))) (node (node (lf 2214731785) (lf 139101174472891) (lf 9003074085041039229092) (lf 3195173)) (node (lf 85837127663781805736230924) (lf 680003) (lf 110016382146554406048989228) (lf 3342703)) (node (lf 15503581351) (lf 62128917192781) (lf 9445818463007429755056) (lf 10469629980)) (node (lf 132504104607919) (lf 139103322218701) (lf 141304224653501) (lf 139651399532616))) (node (node (lf 1269909) (lf 9298023808194401632412) (lf 62129454243941) (lf 3178801)) (node (lf 12819095703) (lf 117661570236615) (lf 130307497500845) (lf 3187075)) (node (lf 10994736874783114616866) (lf 1761491) (lf 2056419) (lf 688168)) (node (lf 134152767963284) (lf 140202833862875) (lf 140204578824415) (lf 15301640276)))) (node (node (node (lf 40134926082057) (lf 94902964506261946789871642) (lf 141302345490593) (lf 1157564758318907584)) (node (lf 1253401) (lf 12819325087) (lf 132506789388489) (lf 3293515)) (node (lf 123705863954585) (lf 128657491869900) (lf 140203773485287) (lf 14362001415)) (node (lf 7449468971) (lf 696393) (lf 1693418338862825528) (lf 13893058618))) (node (node (lf 385041) (lf 33539064438813) (lf 15772459235) (lf 3326221)) (node (lf 12550643867) (lf 141300197744829) (lf 68726792478821) (lf 3457381)) (node (lf 1351717) (lf 14832738445) (lf 132507192107217) (lf 123155503644696)) (node (lf 62125695688745) (lf 68725987057755) (lf 16846250171) (lf 139650862661696))) (node (node (lf 5436088337) (lf 103916399599773) (lf 9003074085041038983332) (lf 3375401)) (node (lf 8117414157133615939732) (lf 55531042054213) (lf 132507057873069) (lf 3457393)) (node (lf 31339370061863) (lf 101553310987325458780586000) (lf 958515) (lf 123155772080156)) (node (lf 132504104607889) (lf 1135030266232520908) (lf 9445872513900345000124) (lf 14362992726))) (node (node (lf 115459056910484) (lf 69823350956091) (lf 62129454243881) (lf 3326269)) (node (lf 1318945) (lf 5436416069) (lf 9298240007368015970476) (lf 3416479)) (node (lf 102266259734699) (lf 102762974726246480931749908) (lf 1024117) (lf 16107044904)) (node (lf 104465954029718) (lf 140202833862815) (lf 1153061709118423230) (lf 17046683732))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x207e3f983950fe9 0x2086094811b009d 0x208e12f82290329 0x19de32086f70ced) (w 0x209637e86ff0dd9 0x20a62e388278b3e 0x1772415c5a90b8d 0x1ba434d482d84d2)) (q (w 0x1a6e00283170c4e 0x20be1e883d7063d 0x1a32354c6ff0d51 0x1b8435f48318c6a) (w 0x1431486269067 0x189437c86428c4f 0x1a22314c005008e 0xad441ac6ef0de2))) (q (q (w 0x56403a8204906f 0x1b0e38486c29073 0x1bf241dc08f0409 0x20f634386fd8dfe) (w 0x155a41fc1830329 0x52c22b48418372 0x18d437a484389d6 0x11c3178648908b)) (q (w 0x15ba324c6950c5f 0x4bc02746958dca 0x211e1e585c88dcb 0x1f3a424c7090df5) (w 0x1942ab484b8736 0x213627581dd0332 0x1772427c7090d09 0x13cc18f4851896e)))) (q (q (q (w 0x215631a871090a7 0xae242bc3e50bd1 0x160c3e64859820e 0x217637886ee90b7) (w 0x1c3242fc5b70af9 0x1c1a362c6c50de2 0x25c1c448618e12 0x2196047820290c7)) (q (w 0x21542f6486784f2 0x213c38348558d1a 0x21a60a581f2909f 0x1b6a435c8610db1) (w 0x20f415c486d8dfa 0x21c62d885dc90df 0xc5c32186f90d31 0x1e42be4873808e))) (q (q (w 0x21d604381f680f3 0x81410181b302b1 0x214e270885290ef 0x1dba43cc58d0ff9) (w 0x1b4c335487b8432 0x1af637886bc8cd7 0x13a43ec3690861 0x11f42cf487f8fb6)) (q (w 0x220e13281f29103 0x1772334c6f90cd1 0x7d2442c58b09ea 0x1bfc3384887810e) (w 0x1a34422859e8ce3 0x167c41a82b68d1b 0x1772422c581090a 0xa44119488989de))))) (q (q (q (q (w 0x1aee37f86ba8523 0x1b84339488b8db6 0x1942446c7030ce7 0xa4c0ff46518c6a) (w 0x2246078804e911f 0x17f2449c28f009d 0x11e42264895852e 0x1b843814897886a)) (q (w 0x61c44685c69133 0x226e2d485c8911b 0x171a44ec68d0571 0xe2244fc5a309a6) (w 0x18cc379438985ea 0x17f2450c6bf0b3e 0x16c42ed48a38a32 0x163413881f2914b))) (q (q (w 0x1d0c17a873c914f 0x176a454c5930b2a 0x80a455c339066e 0x12dc2a848ad8552) (w 0x52c27a8456915f 0x22ce21e84549163 0x80a45ac1af009d 0xa6c02748b78516)) (q (w 0x182416588b98532 0xf6c092887c9177 0x22fe2da831e917b 0xd8421848c18b66) (w 0x18dc38385ec86c3 0x1c1e15082028c6f 0x8cc11a80f11169 0xfa61f485ec916b)))) (q (q (q (w 0x8c2449c28d1125 0x1a6418b48c3853a 0x18263048870918b 0x230a463c5090a61) (w 0xa7c11948c382f2 0x230c02788c9817a 0x233630888889197 0x1792467c21503e9)) (q (w 0x1aaa2f0c5e10ae2 0x18443fa46ab8de2 0xcc46548d18ff6 0x16bc11048d38ae2) (w 0x17c42b085ee91ab 0x4dc024813a8bdf 0x137427688be826f 0x171a09dc5e10bbe))) (q (q (w 0x10d422445f18b46 0x25c1c448bf8b02 0x23661ce875a91af 0x188e3118697062d) (w 0x1a5e03681ab009d 0x1d6a46dc5910b3d 0xe7c3aa48dd8742 0xe2c17a875b11bf)) (q (w 0xfec46e8729012e 0x164c2ca87630eba 0xc7a46ec8db0ed2 0x2441c348e189da) (w 0x23961b6804e91c7 0x239e0ef81d7009d 0x167a474c2690bbd 0x16c445148dd91ba)))))) (q (q (q (q (q (w 0x237446c875e9147 0x1d8c241874a91bb 0x1d84246874a91d7 0x1d5424b874a91db) (w 0x23c6249874a91df 0x23ce26d843f08a9 0x13a424c8490cf1 0xe4c3ad48f58126)) (q (w 0xfd41ba838491ef 0x23b617488ec91f3 0x23ee28a844108d5 0xc2447c88ed063e) (w 0xbd4478876506d2 0x1d6447588f70eba 0x15323acc75f08ea 0x23643ac475f89ba))) (q (q (w 0x145c3af475991ba 0x23ae276854c91b3 0x1d6646e875911dd 0x1d6a304c2690c11) (w 0x171a3acc7590b06 0x1b4c34048dd904a 0xa2602382890c8e 0x1a06087886f0b8d)) (q (w 0x4ec2ee83371181 0x227e2c2889e8277 0x23b622485650b8d 0x10f417a849b08dd) (w 0x17742d9882e91df 0x25c10248f18bca 0x1b9608f86e491ef 0x23f62e685650891)))) (q (q (q (w 0x176a47fc2150e91 0x162c2bb843f105e 0x240e0a784669203 0x18ae18b862b0d39) (w 0x8e4159469d8d5e 0x24160a1816c8d5f 0x20662c988d71031 0x20be417813106c1)) (q (w 0x1f5a483c2e908a9 0xe841cf87491032 0x202c41787489213 0x25c101482f8742) (w 0x24360e682b89217 0x243e16f8487089d 0x8ec488c1070569 0x245604d82049227))) (q (q (w 0x29a48bc49908ad 0xcec22e4919811e 0x24760a581f89237 0x202a331c6f10cc5) (w 0x20ba48fc615073a 0x23042d9891f073a 0x16c41cf87d70fe2 0xccc19885e4905f)) (q (w 0x247e10981f28bcb 0x20e410281b30405 0x1844478483980ea 0x248607f836091e3) (w 0x248e2d883931011 0x11c35186f70c81 0x23c627688f0924b 0x9e4493c14f0401))))) (q (q (q (q (w 0x241a495c1651253 0x11d4246881309e6 0x1fc446085770ae2 0x16c43c1839f0fae) (w 0x53c10a88f69027 0x18cc3328165120f 0x20742cf81cd0de6 0x2424405874911e2)) (q (w 0x834409839d0742 0x23042bc85710b06 0x1efc09f87830fe2 0x1992478c5b1105e) (w 0x23c449146338c66 0x2064377859e8ccb 0x1a243a488090c62 0x204c15c83a10726))) (q (q (w 0x1f5c2bc8583041a 0x16dc3d6823b073e 0x20bc3df87990386 0x1a32318c5b10f06) (w 0x1eb62c182b91212 0x1d2240cc2791215 0x9c431848f18742 0x1f5c3f888c11242)) (q (w 0x17542e985b1073e 0x202c08586309213 0x1da433282711212 0x18c62d8882f0f7e) (w 0x15c4332c08903e9 0x23c410a863104e6 0xe8447f46318b62 0x15c42e9876983e6)))) (q (q (q (w 0x1da22e9c5b10c62 0x18c631885b10ae2 0x70c1c987ad1011 0x8dc3c1820d0f32) (w 0xe7440589210f7e 0x174c31885d504e2 0x1fc446085791026 0x16c4417839f0fae)) (q (w 0x38403b80e48ba7 0x190e32180468c63 0x1ffa31ac6350c95 0x171a325c5b10ba6) (w 0x1e0e2c28769898a 0x11a35fc8990d7d 0x74c02746778cee 0x21b429d479983b2))) (q (q (w 0x11223ebc5c70f5b 0x15b42e687f18d7e 0x7c2405c5850ad2 0x8f4415481384ce) (w 0x80c0d98890905f 0x12dc2f14891840a 0x23c612c81f89133 0x1722350c6a1062d)) (q (w 0x24262d488ff878e 0x9232fc6c30cbd 0x11aa052c067014a 0xa842fe49218a32) (w 0x18ee374863a9247 0x1b72496c49b08d5 0x1a42377c6ef0de2 0x48c07246918dd2))))))) (q (q (q (q (q (q (w 0x168c2f646f18066 0x24c605f80de925f 0x14a2499c4b10301 0x248249ac43d087e) (w 0x127c22a4921887a 0x5a600a8168926f 0x116249cc4930b3d 0x155222cc45f0ae6)) (q (w 0x2b222fc3510696 0xdac217493b812e 0xa9c154804e927b 0x25061c98802927f) (w 0x250e14a8293009d 0x11ac1c5850310ad 0xc2242bc2f5087a 0xe124a2c3370662))) (q (q (w 0x17aa4a3c3b1075e 0x12ac18f49498a06 0x252e2aa8557067a 0x253628b84df0aa5) (w 0x15524a7c0c907c5 0x154a4a8c49d0a32 0xcc06e495389e2 0xe741c9880092ab)) (q (w 0xe741d0873e9003 0x256625b85c492af 0x256e3018523009d 0xe2a323c6d30c8d) (w 0x1be432b46d385ea 0x25762d185c88caf 0x25604a83fd0715 0x194a4afc51f0bf9)))) (q (q (q (w 0x194e02386410dee 0x258630685190a9d 0x258e1f883ed10e5 0x154a4b2c4eb08b1) (w 0x17124b3c331067a 0x168c4b4c8db104a 0x25b628b85fc92d7 0x25be2df817b0461)) (q (w 0x1ec054497184be 0x25d624988da92e7 0x80a4bbc0970715 0xe8439e4979813a) (w 0x2184375497b8726 0x1a6437c86d092fb 0x8c2288c3170a22 0x75402746998b7e))) (q (q (w 0x1c2434a497f83ba 0x18de1f286368d2b 0x11224c0c09b0405 0x1c2433c49838ada) (w 0x19ee347867a8cf3 0x26162468493101d 0x11a312c6250009 0xbd423546478c8e)) (q (w 0x26261fd842a930f 0x10d4232498b8c1e 0x1834167498d8a12 0x6c4499498f852e) (w 0x14a61a885289267 0x149a203c34f080d 0xd3c202452786a2 0x2006400881e880b))))) (q (q (q (q (w 0xdc2292c3510a49 0xd4434b434b8696 0xd461a8893486e3 0xd7a34bc58f1085) (w 0x4c179435f8686 0x86007802085e7 0xfca173c2d305cd 0xd2428943f3868e)) (q (w 0x54e00881528a27 0x225a0aac01102a9 0x11e445f481f8b02 0x225e30288d89087) (w 0x24e245fc589121d 0x97c46948d98afe 0x14461a4851091a7 0x252a487c57f12d5))) (q (q (w 0x126c42b445f88be 0x16316800490af 0x11a316c645008d 0x1a7c18b40478c82) (w 0x190636584a8862f 0x12a2322c6c90951 0x1b9c2b744a98d9a 0x191638486448adf)) (q (w 0x1b7a34fc6e10d8d 0x1bfc32046c78dc2 0x15be37f856e8c83 0x199a33ac68f0ce9) (w 0x1bdc32646678d1e 0x11e37b80468c9b 0x2312312c6f90c49 0x1ba4349468f8df2)))) (q (q (q (w 0x196e374865a8d27 0x18fa18bc6b5062d 0x1a0c32e463f8d06 0x19be341866e8cbb) (w 0x1233fc6830cfd 0xb5417940058d06 0xd3417c42d5868a 0xbde1a682f685e7)) (q (w 0x232a17cc34d05f5 0x5ec18f42fb84be 0x16f414846838fb6 0x1ad606282328523) (w 0xdb403946c98b82 0xda430d46cb8046 0x15f2366c42b0852 0xe9c39e46df887e))) (q (q (w 0x212c39a46e18732 0x15c411946e18dc2 0x1e6404982028dcf 0xa2c1298217058e) (w 0x147c22084b48dd3 0x17431786b68def 0x172407583ab07e6 0x1bf449782b50566)) (q (w 0x1bd437688611062 0x21ca37cc5a30dd6 0x11aa37fc1c10976 0x5140b647098a3e) (w 0x231602481e49097 0x232e11d82450f09 0x116c22b833905d5 0x1d3411c874e8673)))))) (q (q (q (q (q (w 0x71c29d48cb9196 0x5c60b88628926b 0x16cc2da84f9063d 0x1aba314c5df0bc2) (w 0x15ec1c246af8386 0x22fa2bdc2f508d6 0x1e7c31448bf8992 0x1ece3d9831e9297)) (q (w 0x1e363c688e10f29 0x7160e2802b030d 0x125600f849502d9 0xf9e1f383eb10e5) (w 0x1ca24b5c4ef0bc1 0x14242f549918112 0x16641f449938b2e 0x16661bb857c87d3))) (q (q (w 0x10b24cac46102b1 0x213c4c9499786a6 0x16bc13f884f8566 0x266e28185329333) (w 0x149a4cec1ab0a49 0x11be235846f036a 0x264a1c4c3770711 0x8dc0fa45278b5e)) (q (w 0x200c0a28790933f 0x268e2d783e89343 0x1492445c88b0a65 0x51422449a58956) (w 0x16bc13f83e8934f 0x1fa63f4831e87d3 0x1e363c684ef09f2 0x18b24d4c0050d4d)))) (q (q (q (w 0x18c24d5c2810506 0xd942ab49ad806e 0x53c0468206935f 0xb2c14a8798811b) (w 0x9cc2ef49b185a2 0x26d628185fc9367 0x178a489c27f1225 0x14ca4dbc5b309c2)) (q (w 0x142429389b990d6 0x10cc0a7846c9377 0x20fa4dec44902ca 0x126c22a49bf806a) (w 0x5340f949c185d2 0xba449b49c38426 0x271614385ec926f 0x12e628284b90a65))) (q (q (w 0x271e28485970bd1 0x26c24e4c29511cd 0x9fc293426d84da 0x272e13f85ec9363) (w 0x18923bac775063d 0x142c2f549cd828e 0x27124e7c5af050a 0x1a521f5c5af07d6)) (q (w 0x17a216bc2d705b2 0x17b234ac349068e 0xada4e2c0e901d6 0xfca4e8c1cb021a) (w 0x162c2f146b18d62 0x9ec15949d389ea 0x18443f349d5837a 0x9f415a47e18fc2))))) (q (q (q (q (w 0xbd449649d78206 0x5c006816c925b 0x276e27a880e93b3 0x27761a183490a71) (w 0x1aba4efc21303e9 0x240b549e184fe 0x181c4ab400982ca 0x15e444c49e38e92)) (q (w 0xbd41a983850a76 0xe7c4bd84290e6a 0x1d0c1f282370b1a 0x1b1c4d885ed0566) (w 0x1bd437988611062 0x73430f859f0dd6 0x179c2c1852b0926 0x83415685af0b22))) (q (q (w 0xad24f1c9e304fe 0x255a4f2c23b0216 0x278e4f187450c22 0x53c4f3c13f02c9) (w 0x9e4109820103e6 0x230639c88c093d3 0x278c398861512ad 0xe8439749e38742)) (q (w 0x27b609f891e93d7 0x27aa4f7c1410891 0x7343c349e393c6 0x139c3c949eb838e) (w 0xda421649f18f2a 0x276e27789da93e7 0x1f9640787e511c1 0x238627384f30fd1)))) (q (q (q (w 0x6ec2f581a302c9 0x1f920ddc5af050a 0x139c2ed47e591c2 0x26244bd49f58b16) (w 0x27d43a2498992ae 0x27de24684930e82 0x27e610682690e61 0x1cfa4fdc9890e91)) (q (w 0x17b41f283e7085a 0x5b44f485e500b6 0x14ac0e384fd0a76 0x16bc39b87130e66) (w 0x177c2d985e1096e 0x1ce4314872d0376 0x1d040e381450972 0xc8427684f30e8a))) (q (q (w 0x1cb44f087311182 0x1b1c2c685df0c52 0x1bcc43088310cce 0x160c2cf86eb0dea) (w 0xf9e2f085910e72 0x7cc46084f30299 0x1cc42c6826d0bbe 0x17841f38209041a)) (q (w 0x9b639789fb0e72 0x9c439889e10e59 0x167c37a883104d2 0x9b44fc85910b06) (w 0x2702136c72f13f6 0x15dc2b888c109da 0x1d0439a87430e8a 0x125c241849313ee)))))))) (q (q (q (q (q (q (q (w 0x278c1d0826d091a 0xf9e1d287f484db 0x50431344fd8c0e 0xd7a4f1c62d028e) (w 0x278c24a844f0646 0x102408180470d46 0x187c42289d10a76 0x20c4156827f039a)) (q (w 0x1bb435d86f50cce 0x21844e786f30d8e 0x8442c0859f0dd6 0x1f6c18f49e38b22) (w 0x1ed430a83e693d3 0x13bc3fd89e313ef 0x12dc3ec87c30e3a 0x18b24f1c4fd0ffe))) (q (q (w 0xd7417389f98d22 0x14ec24a89d906ae 0x1fd43fd83eb038e 0x6ec22786150c26) (w 0x1e3c4f081450f6a 0x199c35d86c713c6 0x1bb437988611062 0x16042cf86eb0dea)) (q (w 0x164410887d90e3a 0x6ee25b84fd0ffe 0x14ec1f283530851 0x1a2c43086c70bda) (w 0x9fc4f0861f0d0a 0x71c2d78591055a 0x1e3c3fd89f706af 0x6ec3fb84f509ce)))) (q (q (q (w 0x13f43ff8211096e 0xd764d689e88377 0xe9c3fb89c10f99 0x266442283eb8ff2) (w 0xd743ad823b020e 0x8443d0827f039a 0x15dc4fb89e90b22 0x26b62f185b30b6a)) (q (w 0xd5c4cc84c907d5 0x14ac3ff82110472 0x26b43c789f7038e 0x27a42bb87ff0f42) (w 0xfae2f185b30b6a 0xfac4d6c3a511a1 0x1e8427e88790376 0xfae08782b48377))) (q (q (w 0x1f343f985031259 0xe9c1cd85eb087a 0x1a1426488610fee 0x26644f083570ff2) (w 0x1ed44f5878f04fe 0x1644108826904e2 0x8dc27e87ff0b5e 0x1e840dd89ad0a56)) (q (w 0xd5e2da89e88377 0x13f62c589b70bc6 0x17ac3f98503130d 0xad4342886107d2) (w 0x16442d784fd046e 0x1ed43ff827f021e 0x10f44e086130c0a 0x1fec468858b09ce))))) (q (q (q (q (w 0x124c3fb87cd0ff2 0x11d424684970906 0x43e10887a10376 0x192c0ddc8790bbd) (w 0xb9c14389f887d3 0x113c2f680170036 0xf944e7816d092a 0x10b443086670d76)) (q (w 0x1fd437586f50dda 0x16040a283a511b6 0xc842f284f30fee 0x16d43c789e9038e) (w 0x21e42ef86290b66 0x8443ec87db0e3a 0x16bc2c885e1096e 0x6ea1f4c73b07d2))) (q (q (w 0x13b426e89e90b6a 0x6ee2f083e90ff6 0xe6c21583fb0fe5 0x1ffc1d283e98fea) (w 0x13f61f285ec892b 0x1a143fa88610856 0x1e3c13f89e1074a 0x84413482710f6a)) (q (w 0x125624a85af0b22 0xe943e6887d0fe9 0x6ea2f2c7fb074e 0x27a20ddc73b092a) (w 0x10f42d985b51382 0x1fec2c589f509ce 0x124c3fb87cd0ff2 0x6ec24684970906)))) (q (q (q (w 0x9b43d0873b021e 0x6ee04481f8821f 0xd7a136c7ed063d 0x14ec0d18495924a) (w 0x52c0dd46298a66 0x141c29947ed8b1e 0x24960aa816a8a0f 0x40e13e8103056d)) (q (w 0x24b60b6813d02d5 0x1ff24ecc58f1021 0x27ae3a389e38742 0x51c0b6410f821e) (w 0x84c16549f7802e 0x5c48249f9852e 0xb444e482ca802f 0x163447449058426))) (q (q (w 0x27261d0872a91d3 0xdd42be49fb8eee 0x20d641a82b293fb 0x21ca4ffc10f13f5) (w 0x1f1e3f187c70e42 0x115a0ddc26f0375 0xd72500c43d0936 0x180c1d485b904de)) (q (w 0x9e443985030eb6 0x275429c810d020e 0x1b1c15c82b30206 0x236437a86f31062) (w 0x163c50087f90b26 0x12ec3c787f70296 0x12dc26684c50996 0xfec21483530fae)))))) (q (q (q (q (q (w 0xe9c1cd87cd0fe6 0xe8438e87c30fb2 0x73411e86210c36 0x16a42bf85c3055a) (w 0x27ba081c52b0422 0xd24298435d8872 0x2243a649ef8686 0x84c4ef81f30296)) (q (w 0xf2426585c49407 0x204c0c782c6940b 0x99c132874c831f 0x190410e85ea940f) (w 0xf3a10ec4370a0a 0x25e43cc46418d3a 0x9e4109869d858e 0x15d44f64a098fb6))) (q (q (w 0xbd41958385089e 0xf941d587f90c82 0x1fcc50485ed0a4e 0x8741d3839b0f9a) (w 0x1bac37688610d76 0x1ffc2c888db121e 0x13141d287f50c1e 0x1f0c10885a90afe)) (q (w 0x90c11b87b50fb2 0x17aa10ec2410f1e 0xe9c3e6432b8a0a 0x282e2c78a0293db) (w 0x8dc3da821d0fee 0x63a10ec2430482 0x63e01982131286 0x1fd248ec58f1239)))) (q (q (q (w 0x236c1d287ff0c1e 0x163c1328a02941b 0x13343c784c50fee 0x283437686fd0b8e) (w 0x280e2d4857f0422 0x280450485270ff1 0xe9c1cd87cd0fe6 0xf1c3fa860f0ffe)) (q (w 0x172437588611406 0x52c2c78265096e 0x13343c784c50fee 0x283437686fd0b8e) (w 0x8742d4857f0422 0x27fc08183a10f6a 0x164413f85ea8207 0x1d941378794843b))) (q (q (w 0x72c08682b88a4f 0x280e13787ec821b 0x392002c1430009 0xc5c3674143831e) (w 0x1ffa26bc4d7031f 0xe942c887f50c16 0x6ec3ad46cf8b3e 0x163c30587f5078e)) (q (w 0x8743fb814b0ffe 0x130c25284bf0f1e 0x171c2e486eb10c2 0x15fc36786ed0dfa) (w 0x6ee3da823d0b52 0x1ffc2c8827f125d 0xefc1d587f50c16 0x18bc19681bb0d42))))) (q (q (q (q (w 0x275c08685c70b92 0x16a43da823d13aa 0x21843ec87c30e3a 0x1bf437a88310dd6) (w 0x15fc10886cf0dda 0x6ec30b83e68377 0x27fc08183a10ff6 0x1cb450187408207)) (q (w 0x1ca42e384cd098a 0x1bb437e85c90796 0x1cc411e85a90afe 0x27140e588728377) (w 0x87415a82b3094a 0x182c3a4859104fe 0xf0439f81bb0e8a 0x171c2e483c5065a))) (q (q (w 0x218441886fd13aa 0x15fc37586f50dda 0x1cdc38987330b52 0x6ee398823d041a) (w 0xdac04e893f12b5 0xe14214838b0af2 0x1d243a188a907f6 0x25ec2c885930e6a)) (q (w 0x1ce42cf839f12ae 0x1cc410681bb043b 0x282c3a041bb8afe 0x1ce404481428d9f) (w 0x90412187290e5a 0x13343674143846e 0x99c30b8745098a 0xf2c1e287290e7e)))) (q (q (q (w 0x1bf40a185c70b92 0x1b3e2d4857f0dda 0x10a21bdc37b0b89 0x250c2f6836b07ca) (w 0x185c4ab48a984f2 0x1d24454898092b7 0x16744bd87350c1e 0x82439c839f12ae)) (q (w 0x171c37d8861043a 0x52c441459d8afe 0x1d0439688838b1e 0x50c2ce84c5099a) (w 0x874104895b0e8a 0x6ec2d4857f0d9e 0x40e4ff81030e76 0x50e0de82810565))) (q (q (w 0x6ee39783a10f41 0x140b641038206 0x16e42fd4005925a 0x6fc28341bd8a2e) (w 0x20144778814837f 0x67428845078fa6 0x68c0ce81648b3b 0x1fd41a984308347)) (q (w 0x1314340c6810fae 0x15fc34046cf8afe 0x1fe44cc87fe8d03 0x1fcc500842b07f6) (w 0xe941cd87cd0fea 0x13343c7814b074e 0x1fdc2c78681096e 0x8442d481cd0d9e))))))) (q (q (q (q (q (q (w 0x10e42b74681847a 0x1a042f2456f83d2 0xe8408189ff0f6a 0xbd40ab84728d03) (w 0x140c28487f90882 0x236c37588610bd2 0x1ffc43f89e90b22 0xdac1f283fd07ea)) (q (w 0xd84218842b1316 0xe6c3e687f50fe6 0x16a42bf83a7074a 0xf1c3ad43618422) (w 0x1a041b085e48d9f 0xd8608189ff0742 0x1d241f285911395 0xf1439f89890856))) (q (q (w 0x1bb443086fd0b92 0x83411e821d0dd6 0x1cec2d4857f0e62 0x8040d382ce843b) (w 0xdac02782131286 0x10c4215873507fa 0x8741cf895712f6 0x40c1b0873b0e72)) (q (w 0x76445c410393fe 0x269a10ec2cb05a2 0x40c0dd4361886e 0xf1621e86968207) (w 0x153c1b781a703c1 0x10f428c846d0a9a 0x1a0628185e88bcb 0x10a2454c60b12ad)))) (q (q (q (w 0x9fc1b486850c6e 0x1d2430e859113c2 0x8342d485c31152 0x9e430046378e62) (w 0x18dc43e89569153 0x256e01d80e48c6f 0x27a24c0c3050a99 0x27cc27484db07ee)) (q (w 0x1b322f2c60b0bca 0x9fc342886109fa 0x17943ff859113c2 0x21f22f2c78f0f6a) (w 0xe7439f86cd8c2e 0x10f434b872d0c6e 0x1d0439a87430e8a 0x123423a89ff0742))) (q (q (w 0x40c2498483092e 0x8442f283e68c6f 0xe9436687f487cf 0x1fec21e869707ce) (w 0x1cec3fb87cd0ff2 0x123423a85c30c6e 0x40c2498483092e 0x15f2081c9ff0b52)) (q (w 0x40c0dd43e786f2 0x6ee0e688588207 0x8721c4c09b0711 0x71c3eb421d84ca) (w 0x52c4b245e5899a 0x1b3626989a68c6f 0x1cfe0ed826505a1 0x14c62e3886d0a61))))) (q (q (q (q (w 0x259641987030b8d 0x19924c4c6cd09a6 0x1b1c29d498b84de 0x2826436853293e7) (w 0x14842fe4a0b8be2 0x283643785ce8a43 0x7760ee836712a5 0xd824a9c2150409)) (q (w 0x55c47a43618982 0x85c4a182010406 0x54432482d48983 0x8ca0a8c46508c6) (w 0x6b40c04649817e 0x41608282b491eb 0xf44429c79f10a5 0x1782507c5df0bba))) (q (q (w 0x16cc429831f07ae 0x1e7e3cf8a0f0b6a 0x1152158c6890561 0x139c2ee813b0aee) (w 0x214e13887848277 0x14ca4a5c94b0f09 0x6ac2944a0f8992 0x14e2508c5570a9a)) (q (w 0x16b44394a138db2 0x285e1ae8174942b 0x286614081c1056d 0x221a50ac5ab1429) (w 0x9c44434a1b846e 0x11c31e8030943b 0x287e17584548c7b 0x28864c9856508c5)))) (q (q (q (w 0xb22511c33705d9 0x91c1594a258f32 0x28a6132891e944f 0x1722515c5091415) (w 0x249c0b54a2d877a 0x28be0d982aa924f 0x11a24c6c4771319 0x21ca362c9930d8a)) (q (w 0x171a518c50b0a0a 0x1bfc4398a338b4a 0x12ec51946ff8382 0xa0414188729467) (w 0x111c2b285c4946b 0x1eb63d685ce946f 0x49c08c89431449 0x28e60778202944b))) (q (q (w 0xae2362c5090d89 0x1722088c1cb0222 0x28f61df8a3b8b4e 0x28fe4c985091371) (w 0x17c24dcc9b90bd5 0x134c3d24a418d7e 0x11dc51f4a438f0a 0x169426185c6948b)) (q (w 0x292628e85fc948f 0x167a456c0931159 0x17f2525c5930906 0x293628c85fb01f6) (w 0xdc2490c4991241 0xa5c16582c91472 0x16402d853a949f 0x29462c585de80b3)))))) (q (q (q (q (q (w 0x23964a88a4d11c9 0x13a529c58b0275 0x124c3b64a558232 0x1454220846c94af) (w 0x1454220898694b3 0x29560938a5494b7 0x11521e2c4990789 0x297e21e8a5d8b16)) (q (w 0x18144514a618932 0x298e32d862c9147 0x28ea532c8250be1 0x1fc444f4a3b8786) (w 0x299e2b584468fe3 0x29a62d284bf0b8d 0x29ae30682970591 0x221a3cfc58b0f3d))) (q (q (w 0xd0448d4a6d8432 0x246e2dd89fc8683 0x23fa4d9c58d1365 0x9c0564a6f8b46) (w 0x231c20685e894e3 0x1bec43084770a12 0x80a206c7030d8e 0x11dc23248c78132)) (q (w 0x1bec3618465886a 0x1bf444f4a738a12 0x250c463804e94eb 0x17142cb8a7294ef) (w 0x29e62cb898c94e7 0x29ce26285a314e5 0x29ee21a84770891 0x292253ec585098a)))) (q (q (q (w 0xa2c1644a498532 0x2a060d7818094ff 0x29062628a4114f9 0x1e3a541c26713bd) (w 0x227a542c7b50392 0x9741194a87848e 0x2243b04a898b6e 0x2a3612d81f49517)) (q (w 0x282a520c5851481 0x2912547c585098a 0x17aa522c5a3098a 0x143e2cb82810a1e) (w 0x804361814f08c9 0x291429982790db2 0x165c28484c508ee 0x2a4626685f0948b))) (q (q (w 0x172e2e7855b0b95 0x29f22e7c0750405 0x248a549c4c512ca 0x29d43a349238b7a) (w 0x97c05f80e294eb 0xddc04d838c952b 0x250c4bc804e871b 0x2a5e27085dc92f3)) (q (w 0x14da54cc28b0401 0x8d229bc05f00ba 0x31418e86c91502 0xa340c082348d93) (w 0xd2e197834a8303 0x17320ddc20b0375 0x5ec11a4a818d7e 0x2a760bc82309537))))) (q (q (q (q (w 0x1c2209dc2690275 0x16e437b47098882 0x276e4ed89f08def 0x26da470c4e111c1) (w 0x139c53049b78b16 0x296e24e8a5a93e3 0x270249bc4e9126d 0x163c0fa49c1887a)) (q (w 0x245e21e891694c3 0x29a2524c60d1491 0x17043644a698b0a 0x436105810c8d93) (w 0x28124e8c20b13a1 0x16143664a058b0e 0x2a7e1548a388d9b 0x29ca484c2431211))) (q (q (w 0x16145494a738b0a 0x26262c289889527 0x28c24b1c34712c5 0x9ac5124a318692) (w 0x18a64ee862884d7 0x79a37fc1cf0dfd 0x10320f1c1e30096 0x4431441e78b2e)) (q (w 0x137c28a84b4881b 0x123c425462982f6 0xac633182b0891f 0x80a329c6530225) (w 0x136c136484b842e 0x22c546426d89d2 0x96c0928930944b 0xddc4714a8d810e)))) (q (q (q (w 0x2a8e26e85dc9543 0x8ca34cc4af0d31 0x25b2552c5c10182 0x77c45c496d8b72) (w 0x210a553c2d10596 0x5144464aa98d7a 0x222a555c58509a6 0x158c46c488b8a12)) (q (w 0x124c35e885d0892 0x2abe1628102955b 0x37c07180630075 0x15642b085c68077) (w 0x177419e85de9563 0x2ad6262844e9567 0x1dec3bf84770ef9 0x11ec2448814956f))) (q (q (w 0x203423f880e9573 0x112255bcab71572 0x6540c884b7027e 0x299653288da8323) (w 0x1fda55cc4c5121d 0xada55dc777091a 0x13c40ca4abd81fe 0x222c53d4abf92fe)) (q (w 0x161c2c287f69117 0x1bbe377853294f7 0x227a560c9850efd 0x20f61238a27107a) (w 0x237610688dd1495 0xaca561c2130591 0x22844214ac5841e 0x270a450c58108f2))))))))) (q (q (q (q (q (q (q (q (w 0x2b1e2c689c384d2 0x2b262c6826914d9 0x1f6a565c08b1505 0x52c4784acd8742) (w 0x9740fa4acf8b1e 0x2b4e04588ce95a3 0x1f7a56ac087119d 0xd3c3ed839312ee)) (q (w 0x224567434d869a 0x1f6e1238988869f 0x2b4a3efc08b1025 0xd3439c48138b1a) (w 0x298c0aa434d959a 0x6060c082328e73 0x172a531c4cd0b8d 0xaca566c4cb079a))) (q (q (w 0x52c0c94ad7839a 0x2b6e1378ad295b3 0x20a256ec4cb0b95 0x13345054adf8b26) (w 0x196c4d54ae18392 0x204e139881295c7 0x206a572c2610bc5 0x2b9e4ed879709d6)) (q (w 0x2ba624e83690611 0x2bae2648489134d 0xbaa576c4890891 0x15645754aef8682) (w 0x16fc3144aeb8ac6 0xd3441046298882 0x13e1a6804e9043 0xbea449c34d1125)))) (q (q (q (w 0xd3445d42fb869a 0x22d61a688b49177 0x2402372c34d0dc9 0xd344694901869a) (w 0x239e1a688e691a7 0x25fa448c34d1121 0xd3445c497f869a 0x24fe1a6893e9173)) (q (w 0x1ba24a1c34d1285 0xd343cc46e9869a 0xc7e1a6831e8f33 0x1a72482c34d1209) (w 0xd34260469d869a 0x294e1a68a528983 0x295210ec34d0439 0xd344724a55869a))) (q (q (w 0x9ae1a6826a91cb 0x29da4bcc34d12f1 0xd345534a77869a 0x4ee1a6813a954f) (w 0x23fa1a6c34d157d 0x1fca47fc5610ab2 0x22243c4459b8b36 0xf6c3ad48898faa)) (q (w 0x293c44a4abf8fea 0x15842ac8768949f 0x2bc628e804e8ed3 0x24fc2ff85fd0806) (w 0x2bce30289f48807 0x2bd624b84930fa5 0x248257bc27513a5 0x2be63f987fb05ea))))) (q (q (q (q (w 0x2bee28c849d0a99 0x117a57ccaf90ff1 0x245a22fc1df06da 0x98c1194afd896e) (w 0x2c06279831e95ff 0x30418f4b0389c2 0x2c1e1d089ec960b 0x171a2cec4a50b39)) (q (w 0x48c0574a099412 0x2c2e011804e9613 0x13a584c0231611 0x80410181570126) (w 0x1c42a74b0d927e 0x9842ee40718a9a 0x42c43788fe961f 0x2c46091804e90df))) (q (q (w 0x17ea589c2790569 0x2ba58ac5bb0802 0x8c0564b178046 0x4b408e804e9633) (w 0x2c760ef85569637 0x223a4afc5b912bd 0x223e10b8b1b02ae 0x59239cc0110e71)) (q (w 0xa9c3014b1f8926 0x2fc03f46038a46 0x55c14e82069643 0x2c9641882b29647) (w 0x13c11581570401 0x1772115c0bd05f6 0x9c0534b278b6e 0x2b42013c04901e2)))) (q (q (q (w 0xbac4f84ad18b1a 0x9844e94b29866e 0x404084862c9657 0x26ae0e589aa8c5b) (w 0x2b52596c937063d 0x2572597c58d04ba 0x70c15c4b318afe 0x4243174b33841a)) (q (w 0x291c59986a10202 0x291e2bf82491476 0x8c40acc1ad02b1 0x127c22b4207840e) (w 0x25540274b3589ce 0x15c3294955817e 0xad40e5865280af 0x5641004b378566))) (q (q (w 0x16dc58741598462 0x163410a8a1a961f 0x21de04788769437 0x45c5884b39842a) (w 0x15fc2c08810822f 0x2cee1228b329623 0x2ac05480671121 0x21da59ec09700cf)) (q (w 0x1b3243bc21508c2 0x2a2366c43508f6 0x26ac15c4b3f811e 0x18b60a1862d056a) (w 0x20024d5c2151679 0x1e5a400c215167a 0x21c4004b4184b2 0x2d0e0438b3c9003)))))) (q (q (q (q (q (w 0x7344cc4b45842a 0x2d260e68a44968f 0x17b232fc65f08d1 0x2aa5a5c3e504f2) (w 0x1fda055c087011e 0x2c825a6c5830b02 0x16340fc4b2186ee 0x2d4616f881e969f)) (q (w 0x194a5a9c2e50899 0x70c513405f80be 0x2d5e2c7866496ab 0xaca5acc0bd01bd) (w 0x22c25adc1c3048a 0x22c62c6849b087a 0x2d760e58109056d 0x207c170818f09b1))) (q (q (w 0x2154357418f9142 0x51e0a38b5289b3 0x207e05f8a9b063d 0x27a23c6c4dd0f19) (w 0x17741ea885589ba 0x28c25a9c5df1566 0x2d7e2f785ed0b5a 0x2d865188a150bd5)) (q (w 0x1e125b1c48d0b3d 0x1eaa5b2c797047a 0xad25b3cb5513c2 0xb5a5b4c10b0492) (w 0x113a16bc7c90b46 0x17ba225c44b0aba 0x261a227c349068e 0x2184510455d887a)))) (q (q (q (w 0x1cea510c5090d86 0x2db61d28b6b92ae 0x2dbe1ee84f90bc5 0x2c125b8c43f08ad) (w 0x742582c5b716de 0x2ca44f841d18cee 0x98c5a9467793ea 0x13cc2f149f18b6e)) (q (w 0xed434c831e9653 0x2a242ee85df1566 0x9fc39785b704ba 0x17825a9c58d04f2) (w 0x8343954b6f89da 0x43e2e8810e96e7 0x1a822e8c1c3091d 0x16ac2d6824f0cfe))) (q (q (w 0x16dc4a5424f8b5e 0x1c31e494b8bbe 0xf761ee8b288c7b 0x5b2594c1b1107d) (w 0x22ba5bac01f092e 0x26c1c348af8a06 0x2244cf4b7786ee 0x21a24cfc2490e52)) (q (w 0x96c332486984b2 0x2dee060877496f3 0x1cb24abc80112ad 0x13a5bec72f04b2) (w 0x9745a04b7f86d6 0x2e0601081669683 0x2e0e5b9820910cd 0x2e1621a847b134d))))) (q (q (q (q (w 0x227c26986bf1085 0x514264888a970f 0x2e262668a2a9117 0x2e2e2848477151d) (w 0x211a5c6c3c10b91 0x2a42423c5870492 0xbbc4814a91848e 0x240e04b897712a6)) (q (w 0x2e3e092808b167d 0x28725c8c14b10e9 0xe4c3bc4b938b1a 0x8341048b959686) (w 0x259455a4b9796e6 0xb7e2c382df098a 0x2c2a155c1570555 0x1b9405480af0126))) (q (q (w 0x1bc411580de92cb 0x2e660e48a0e8457 0xb7a533ca6706fd 0x2ec03f42df890e) (w 0x22ac17640bb8132 0x2e6e1078b96890f 0x1d143a18b490e81 0x213a5a4c72b0e8e)) (q (w 0x2b8c0a9484f839a 0x2b8e141865282a7 0x2cda570c24715c1 0x2cde0a182b501d6) (w 0x207e40f85bf063d 0x207a5cec3d307b2 0xdc01988b50b82 0x2fc5ce8a9501be)))) (q (q (q (w 0x4432f816a973f 0x277232fc013001e 0x1252435c69510d6 0x2e7a24ac01b003e) (w 0x53c0b149dd8112 0x191435d8a1682c7 0x12e421b86d90db6 0x9fc0e68a351462)) (q (w 0xa0414186430cd2 0x2fc5ce80de8c8b 0xb4c16c84468cd3 0x1e4c5458b9e85a7) (w 0x97c11546d98ec2 0x277612d89dc8457 0x194a492c92d1249 0x8a406e40eb81d6))) (q (q (w 0xf6c13a85e08453 0x28c61eb88c0942f 0x9c427788cd0bc2 0x2e861e8831e973f) (w 0x17742ef8ab309ba 0x1e225d1c5b704ba 0x10e44d44ba584e2 0xf5c27c85e09353)) (q (w 0x2ea62da831e974f 0x16cc2da8ba7063d 0x22262e188890f12 0x11725d5c4ed063d) (w 0x52c5d3890105d6 0x54a5d6c27109ea 0x26342f58011027a 0x7041a186c310c2))))))) (q (q (q (q (q (q (w 0x2e2c29886fb039e 0x13142d185f11482 0x2c3a09ec4770a12 0x131446e415389de) (w 0x7063bc8803100a 0x142454781cd0279 0x161c1c981c0827b 0x85440c41c18b46)) (q (w 0x1dec3a0884f08ef 0x1d9209ec5a3027a 0x1bb404586fd108e 0x1d145258215167a) (w 0x2e6c0e0813d0efe 0x168c2c38461156e 0x73410a8a44827b 0x7063bc88030e7a))) (q (q (w 0x14c611b8887133d 0x1d042cf84c50ddd 0x7061c981c08ddf 0x70440cc3931009) (w 0x53c13c86c48383 0x218c102820305de 0x14c45a48575012e 0xbbe2d18461156e)) (q (w 0x1b1639581cd0ddd 0x1424362821505dd 0x2a2177c461156e 0x85404b81250116) (w 0x70417787450eca 0x255c2c3813d0492 0x23dc403413d9736 0x1b0c4c6814f0726)))) (q (q (q (w 0x160c2cf82150dd6 0x4f4408881b0e8e 0x4f62308ab71736 0x17120e0c6d90f49) (w 0xbbe2c383c909a2 0x4f2362c9dd0f51 0x1fb4394413d8742 0x163c29882150e5a)) (q (w 0x17c15c86d9846e 0x143c42385390506 0x20c437e86c71326 0x1bd437686f310c2) (w 0x2b84435859f0dd6 0x102423f81cd0cbe 0x168c2c38b9b12ae 0x26c43b6465f8a12))) (q (q (w 0x1dac375886910c2 0x163c10a8ae10b3e 0x2e6c32f872b08fa 0x1e5232fc5090b0e) (w 0x2de456d87a913c2 0x20c437e88470eca 0x163c37a86ed042a 0x197c3bf87451496)) (q (w 0x4f45cd85870b46 0x271c1f2842e8cbf 0x42407f8143142a 0x1d9c59d82450202) (w 0xc9c4348a250f2e 0x14e429987ab06a6 0x218441886c71362 0x1bac37a86f3042a))))) (q (q (q (q (w 0x160c52585090b1e 0x206c3a3847f039a 0x1e0439387c90fd6 0x186c5cd89570cbe) (w 0x4f609e85e7055a 0x1e5232fc23d168d 0x1b16123823d0d8a 0x8aa09ec3a10279)) (q (w 0x1e4c10a87a50116 0x3fc40687410ec2 0xae426283bd04fe 0x168c414895d0566) (w 0x16c322422b9522 0x19740aa816b001e 0xd7429d83c10d42 0x161c262890f05a6))) (q (q (w 0x191614081cd0b46 0x9e4377c21510c9 0x1912431c741109f 0x19160e688630972) (w 0x243c29d83bd132d 0x218c26281c090c7 0x17b415b83e501fe 0xab430d89570c8a)) (q (w 0x7344c2886b0bce 0x199c41886eb10c2 0x1bcc36386bb0dea 0x28142c38a91108e) (w 0x2e6c46c86ed0dfa 0x8ac11e82370b46 0x1bb441886fd108e 0x2e6c4c288d90dea)))) (q (q (q (w 0x7342d18587027a 0x15e00780568383 0x195c34780030291 0x5b449681550cb2) (w 0x28cc1e0805702d6 0x211c0e682b912ba 0x168c50285871522 0x102436c82830502)) (q (w 0x2a442d18847088a 0x1b6415940038b0e 0x1bf44238a910006 0x1bb443588310cce) (w 0x70446c84930dea 0x4f45cd8957039a 0x1de2001c5a30b0e 0x1cac0a4c393168a))) (q (q (w 0x2a52001c0030383 0xe84001422b806e 0x1ea45ce8a8c8007 0x213c2f68b37047a) (w 0x2a1c3b287950a4e 0x218441886fd108e 0x167c37586f50dda 0x255c2048985101e)) (q (w 0x1c942d185871736 0x2062293c7450fce 0x9e410a8203012e 0x2bd44c388048c8b) (w 0x167c1c9850308ea 0x1c04430885d0bd6 0x168c2c38b9b0df6 0x20c459b85ec8caf)))))) (q (q (q (q (q (w 0x196637586f510c2 0xe4c431c3891009 0x211c32c859f15ea 0x161c4ab84090cae) (w 0x10f43f387250b46 0x1d143bf85270c8a 0x1b143b245279736 0xe844ab85270492)) (q (w 0xe09e8003102a 0x10bc1d4833107c5 0x18bc35b83f30856 0x10240648b5d0726) (w 0xf9407f87eb0e4e 0x19161cf87d48a4f 0x5b409f821503e1 0x149c3b380570116))) (q (q (w 0x17ac2f689c50a16 0x21843f589570812 0x8dc3a386670dd6 0x20c40e682b70566) (w 0x160c249859f0dea 0x1ac45af46579736 0xdfc1c982e10d1e 0x32c0668b5d0202)) (q (w 0x1bac43089570812 0xadc15986ed0d52 0x73425c86f51062 0x160c2cf86f30d8e) (w 0x93a065c4931736 0x269c29d84470646 0x132412740cd8aca 0x32c066c0cd098e)))) (q (q (q (w 0x1c9c32b85670b5a 0x1bb435d87eb0f92 0x73415986f30d8e 0x124c2cf86f51062) (w 0x1912065cb9b0b06 0x5b425b813f1402 0x149c02f80570a76 0x17ac2f689c50a16)) (q (w 0x1fac39389570812 0x1b1c33386eb10c2 0x20c40e682b70de6 0x160c249859f0dea) (w 0x854434424f9736 0x12e62c782450f2e 0x12e4293cad30ecd 0x163c12785af0f56))) (q (q (w 0xacc11b80cb1022 0xab430d8747109e 0x73409e88170bce 0x124c2cf86f51062) (w 0x2e6c2c187811036 0x215a001c3a10006 0x2d644aa40cb812e 0xacc0ce86f8827b)) (q (w 0x2e6c4ab84090726 0x17ac37a88310b0e 0x93e2d186eb10c2 0x8400081550011) (w 0x2608482b88003 0xe3439e41cf839e 0x106417e839105e6 0x12dc19385e306be))))) (q (q (q (q (w 0x118428485330a72 0x7342db89570812 0xa0c14080470d46 0x2023c7370e26) (w 0x4240238925073e 0x18b415c863b0cb6 0x73439b87130502 0x20c412e858d16a6)) (q (w 0x1bcc36386f50cce 0x160c39584930b3e 0xe2439a40019736 0x13a023c39f12f6) (w 0xf5c5d0409d813a 0x13e4062831e8973 0x1cb44b784b90bc6 0x9745448001048a))) (q (q (w 0x16dc13c89570b1a 0x613c80030dde 0x85448583930f45 0x413f82790e5e) (w 0x734249816a8003 0x31600780110e2e 0x159e2c18a570b3d 0x1b1c15c805f0a75)) (q (w 0x12dc37a86f31062 0x73424985e30b3e 0x1cac2c6825d07b6 0x16dc20487370e52) (w 0xc5cd89570dde 0x160c141828104f2 0x26dc5bd46578002 0x2bfc131858b07ba)))) (q (q (q (w 0x12143a5877b07b6 0x195a347c5b70926 0x167c37a8667018a 0xc13c80010d1e) (w 0x195e5cd858312ae 0x5b445f805b0819 0x13cc3a0814502ca 0x2c1418f872d0642)) (q (w 0x178c25b86990a76 0x1cac2c683db154a 0x16dc11984090e52 0x9e411b82830dde) (w 0x162c1ee42af855e 0x1b1c15786568643 0x1bb437986670d76 0x255c347859f0dea))) (q (q (w 0x160c13c80031736 0x204c3a742af8002 0x9fc00182af0e5e 0xfd421440018002) (w 0x139429d831f06a6 0xabe2f184b709f2 0x1394587841916ed 0xe4c39e82af0972)) (q (w 0x2df439680ff0b1a 0x255c0e68b5b056e 0x1bd441885b70436 0x160c2cf86f30d8e) (w 0x2e4a157c72b1736 0x2cbc001440d842a 0xdfe2b5837e8973 0xc00084b9055d)))))))) (q (q (q (q (q (q (q (w 0x12e6249872a855f 0xabe1578003165e 0x26dc21e89fd063d 0xe4c3a0873d07ba) (w 0x17c3a189c5019a 0x14cc29d85090a16 0x170c2c685e3096e 0x1ca439b87330e26)) (q (w 0x1b1c15982b70b06 0x1bcc43088310d76 0x167c37586f50dda 0x160c1ed8263039a) (w 0x255c20487290e56 0x1d2a02fc5b71736 0xacc066c1cd1026 0x160c2cf86f51062))) (q (q (w 0x17c50d8b9b00be 0xade15780030002 0x1f7a136c4e704d9 0x111457343dd8432) (w 0x195e2048b6c8ad7 0x217a34cc24911fd 0x97c40f46a98b1a 0x2ae10a80aa8d63)) (q (w 0x21a235bc58b1669 0x4bc49e46c58b1e 0x1c5e3068aa68df3 0x2ad23efc57f0b3d) (w 0x162c09d481f8b0a 0x215e2c988a08277 0x19a20a3c589028d 0x15fc46e466984be)))) (q (q (q (w 0x2196124886e90bf 0x2552013c0f7004d 0x14c31e40f784be 0x21a62cb8a208c7b) (w 0x2e8a435c611173d 0x1844444486f8c22 0x22862c288ec9113 0x299245fc57f1559)) (q (w 0x15fc56f48dd8afe 0x20a62bf882891db 0x125223dc47b1115 0x97c09e4495801e) (w 0x222e2278b60827b 0x18f209dc6130275 0x1634435463d801e 0x21be2c6886e90d7))) (q (q (w 0x11ea45fc4c5117d 0xd0c24a447b838e 0xabc000805e892b 0x17e25c852b0006) (w 0x1cac37a81cd1649 0x14ac0008b9b11b6 0x17c397823b0b06 0x73455e48ff8972)) (q (w 0x3aa492c72b13fe 0x3ae15a82b300ba 0x170c37a88311249 0x249425c859e924b) (w 0x17c47f872907b6 0x40018b9b0b06 0x1daa02fc9570a56 0x12e60e681c9081a))))) (q (q (q (q (w 0xa47fc58d110d 0x1dea25cc52b0972 0x16bc3b8877d0196 0x124c23e84850ef2) (w 0x167c1c98567073e 0x1a14344886110ba 0x2e6c2c184b90566 0x17c1578a1b0002)) (q (w 0x1b4a065c52b0006 0xedc21442af812e 0xc842be836b0eea 0x162c21e804f136e) (w 0xa7409283db04c6 0x1df43bd8771053e 0x1214248868f0e96 0x16dc15b849308fa))) (q (q (w 0x17c295800312ae 0x286c15942b78196 0xc5cd80cd0923 0x32c02f852b0002) (w 0xf94281857a80bf 0x17ac3be87710ef2 0xe7c23a84930bda 0xe4c46d85af1362)) (q (w 0x1a24430885d0ace 0xadc2c1805f0d0a 0x629580011736 0x17e2d780eb0bd9) (w 0x32e22787150e9e 0x113c391805f0f4d 0xb842638a6680bf 0x3ae21e8598819b)))) (q (q (q (w 0x2c82000c5910001 0x12cc221409b8136 0x61d08000856f 0x110e40380970e8d) (w 0x1b5a227c57102b1 0x15c40fa44b38cba 0x28d4028808905f6 0x1c4c3668a690e5a)) (q (w 0x1cbc12d87330e6e 0x2d5c3a042fb84fe 0x9fc397825b05f6 0x172432c83c90782) (w 0x1c4c4ab84091736 0x211c39486bb0e6e 0xbee2d186ed0dfa 0x20840c880890451))) (q (q (w 0x564469843512fe 0x1cb43a088c91186 0x91c36c85710e5e 0xbec11b8531047a) (w 0x1aec37e88470e52 0x160c2418a4b0dda 0x11842c889571736 0xc3a3872b0b46)) (q (w 0x42401041918b22 0x70c59d8b5102da 0x1bd43338831028a 0x1aec2418435028e) (w 0x8a62c18a4b0dda 0x259409f8b510fa9 0x1bbc14e808703e2 0xdcc0c742fb9682)))))) (q (q (q (q (q (w 0x189c286856f0282 0xbec3d5827f0bd6 0x10d431d81470452 0x1f2439388110c5a) (w 0x255c0008695108e 0x20c437588610906 0x1bb437e86bb0dea 0x16445cd85831496)) (q (w 0xe4c1cf82d48283 0x9e4159815b08ce 0x18ec114818f0dde 0x1fac408862d0d26) (w 0x16b42d182d70e4e 0x5042b485650b56 0x1bac36184830002 0x1bd441886ed0d76))) (q (q (w 0x16445cd85831496 0x4c00884668283 0x4442786588023 0x255c2048013886a) (w 0x218434a86c30906 0x2e6c2c18a4b0dd6 0x9e422742298b22 0x1d8432c8a2504b6)) (q (w 0x255c20482290e42 0x218434a814108c2 0x2e6c2c18a4b0dd6 0x1b0c00942298b22) (w 0x4e37588610d2a 0x1e9416ac27f0cb1 0x1a5411480130e42 0x218424189570812)))) (q (q (q (w 0x2e6c2c18a4b0dd6 0x1f52009c1410b22 0x4fc14e8b5112ca 0xb5e0f8822982b2) (w 0x1d9c3d5808b04b6 0x16842d785a31022 0x11844ab81410026 0x160c52586ed0d76)) (q (w 0xe4c40340139736 0x2d6c13c890b0283 0x211c37a883106e7 0x160c52586ed0dfa) (w 0x2e443cb444f9736 0x1bb437e8847089e 0x163c5cd85831496 0xdcc3cb444f8026))) (q (q (w 0x16bc2d187ab0d8a 0x292c37a8831089e 0xdce0098b9b0b06 0x9e41418057124d) (w 0x1d9c0e18b551666 0x10243628a250e9a 0x163c5cd814312ae 0x2ccc02b816c889f)) (q (w 0x7dc3c2813f0386 0x9fc3a7808b15b6 0x1c62233c1430506 0x19640658adb16ce) (w 0x102434a844f08ce 0x199c375886112ae 0x2e6c37a88310286 0x1eaa065c58f0b22))))) (q (q (q (q (w 0x16bc2d18767144a 0x4c2c783730196 0x2e6c2c18a4b0906 0x1b1417d88108027) (w 0x8ec12287ab0f2e 0x1d72065c9570492 0x258a17dc75312c6 0x4fc5a887cf0f82)) (q (w 0xbec04581f112ca 0x10d417780111206 0x19a2008c3e50b22 0x1d843c982fb8116) (w 0x13c28680510022 0xa7c2f585ed0dca 0x15c40ac8279053a 0x16444ab8531048e))) (q (q (w 0x46287823708c2 0x28940f885710451 0x443b388110116 0x4611b846112ae) (w 0x8dc2c785310a4d 0x8f45c7874e82b3 0x240c1f688068453 0x4fc28683e5031e)) (q (w 0x10d40f885eb0bda 0x2044045827f13c2 0x8a43e487670f56 0x255c00086950022) (w 0x1bf437a88310d86 0x1aec0658159046e 0x292c37588610dda 0x16442418b9b0b06)))) (q (q (q (w 0x204404582d68023 0x16bc2d187670f56 0x32c0ac80110b42 0x1bb435d8013046e) (w 0x255c5cd85831496 0x460c88b9508c2 0x4e13f823d0cb1 0x1f42023c0470e85)) (q (w 0x32e40688030712 0x2d6a0c7c27916b5 0x2e445a1879110ce 0x1f7c24680cb0b1e) (w 0xe4c1cf883110ba 0x2e6c42387050e02 0x1d720c8c5a30b22 0x5340f842298726))) (q (q (w 0x8a4092825b0cd2 0x21c59e808712ae 0x58c10042d78322 0x50c13c828300ae) (w 0x91c0e18b551666 0x32a0b1c6671062 0x1f7c065c4970726 0x8f44ea805e86e7)) (q (w 0x1bac43087a704fe 0xb5202fc6f51062 0x1a545b287850e32 0x1d3a1f6c6eb10c2) (w 0x218434a87150026 0x254a009c5a30dd6 0x1bbc04780bb0556 0xfb4009898b0aea))))))) (q (q (q (q (q (q (w 0x1bf4543805f010e 0xab4246859f0dda 0x2ee2d185910bce 0x9fc11e865906e5) (w 0x2ec3f187210f4a 0x10245cd858305ae 0x11c0c885a312ae 0x2bf42f840bb8b22)) (q (w 0x1bb40b186fd027e 0x1d8c3ac874d0dea 0x163c3628a250eae 0xb5e5c787588557) (w 0xfb40fb813f02c5 0x21841e2808b0d2a 0x1bac37a805f0026 0x163c0ac82ab05ae))) (q (q (w 0x160c2d181910176 0xc4ab84091736 0x1f52009c0470b22 0xe4c1cf88070712) (w 0x20f2009c013102e 0x2b3c396405f8386 0x2ee11e82470e5e 0xc7a0acc4ed1181)) (q (w 0x58e12f8971154a 0x220c8c4ef142d 0x18444fa42ab8396 0xdce2db8b2a85af) (w 0x1fc21f6c5b715c9 0x28d2227c58509a6 0x10ec231446789a2 0x17042be443b894a)))) (q (q (q (w 0x12e61ec822a88c7 0x149e26a84c30d41 0xeac2ce4531877e 0x15962f8895d065a) (w 0x123a22cc4e908b1 0xd5a158c1c30562 0x9c44b543578b66 0x1f3400087d2891f)) (q (w 0xac611c82b08acf 0xac2257c4af0469 0x9643a642b1803e 0x168c3c1456f84b6) (w 0x16b604489308b3b 0x189e2db825d0bc5 0x167c10a8a750dd9 0x18b62c884790022))) (q (q (w 0x1cea32ec2151215 0x123439546698dde 0x164426988290d1f 0x11a349c7470b46) (w 0x1c0442e859f08f2 0x1d1c2d18591108e 0xdc0448a948daf 0x1b5c36cc72902c6)) (q (w 0x1cbc13c86930e5a 0x1cb2349c73b04fe 0x1a4c12382490db2 0x9fc13c872f0e8e) (w 0x1a4e5888b83109e 0x4610a80110025 0xbd45918b0b0619 0x1dea009c09707fa))))) (q (q (q (q (w 0x1a4c3a087f70022 0x1b664008b6a8d27 0x1cb43a182470c59 0xf6418f816314b6) (w 0xc36b872907a6 0xe7c39a897b0b22 0x9e413f872f0e8e 0x1a4c588873b0e82)) (q (w 0x18b642786d91706 0x1b64397886f0e89 0x4316869384fe 0x4e00982ae8c5b) (w 0x18b2157c6111179 0x1bc2316c2790dde 0x2324461887f010a 0x9e431686688de3))) (q (q (w 0x160c5cb86d68c5b 0x123432c859e8cd3 0x160c2c88b970e56 0x1d1c2d187370e26) (w 0x12e40b146d78cd2 0x1ca439681638112 0x3744ac88228973 0x13c09e8033077a)) (q (w 0xa7c37e897f1042 0x167c25c86ed053a 0x1cb43958089091a 0x102412d86d7048e) (w 0x160c5cb862d0db2 0x1d1c2d185910006 0xe3a086690e52 0x167a09ec591049d)))) (q (q (q (w 0x1cbc11e813d0d1e 0x16445cb862d0006 0x1d1c39b87130b06 0x445ca40038e82) (w 0xe0018011842a 0x1bd441889e10e55 0x1cbc396868f0b3e 0x16445cb886f10d6)) (q (w 0x1d0400087450b06 0x1de2127c0030db2 0xe4c3be87710712 0x167c23c848d0916) (w 0x28743ca44b98b06 0x2d6c3bf46698b1a 0x85440987650cd2 0x1bd44188b970002))) (q (q (w 0x2e5c001824f0972 0x2222347c62d0b22 0x154a36bc58d174a 0xf942f785030f1a) (w 0x3fc43e842f07a2 0x184415982b50372 0x1c6650d85ef86d2 0x20c45ad839f0dad)) (q (w 0x218400087190dea 0x1bd44188b5b0dd6 0xacc0e185ee8e33 0xe7c3aa8a1b0bdf) (w 0x218438c80011026 0x52437a88310dd6 0x6443c44149972e 0x1a3a0c8c6110eaa)))))) (q (q (q (q (q (w 0x18b436c84b90292 0x93c0018591172e 0x2d6c20687928293 0x292c065440d9062) (w 0x1d82065c5830b3e 0x32c37a840d1026 0x93c0a4877b0b22 0xe5cb862d0006)) (q (w 0x211a065c1590bc1 0x40443941498b46 0xad40a18a3b09a2 0x168c124882914d2) (w 0x20c45ae86ed0dfa 0x1644246859f0dea 0xd5a0acc20d0b02 0x1fec46888cd174e))) (q (q (w 0x734248424f8812 0x1ff443c8271049e 0x20c45ad878f02b2 0x834246859f0dea) (w 0x1cec31686d90b22 0x16043e1871d0fb2 0x167a0acc0030fee 0x164424281c9106a)) (q (w 0x5643bb424f8b02 0xbec3d041598006 0x17c32c878f047a 0x18b420487fd0b46) (w 0x1d6c092871d0fb2 0x167c36c873b02b2 0x16041068591091a 0x1cea17dc0030fee)))) (q (q (q (w 0x5643ad83579026 0xc3bb82fb0006 0x2e5c52580468007 0x524380885d0b06) (w 0x2cb2023c72b0e8e 0x1d0c39a843d14b6 0x167c525849712f6 0x1c4c00241498b06)) (q (w 0x27044ad40058e66 0x120c39a87430112 0x1442938005092e 0x194c25b83bd0782) (w 0x17c44ae80ff00ae 0x20c433386fd1666 0x2a940a486f50dda 0x1b64204858f04b6))) (q (q (w 0x160c2c88b970006 0x1d1439b87330e26 0x11c39487470002 0x1cbc140828304f2) (w 0x160e1818504fe 0x1caa0acc2e908b1 0x1cbc0b1872d000a 0x1ca436c827904fe)) (q (w 0x22bc2f54005808e 0x168c38287110be2 0x2ba4174831e808f 0x1d0c17a8a5b11f2) (w 0xe7c39a872b1496 0x1d1c002813d12f6 0x160c5cb80030db2 0x43a287370e26))))) (q (w 0x140008692800b 0x16d41e882d6827b 0x70c435872c82c7 0x52437a88310566) (w 0x162c09e872b02c6 0x2e5c00186d9000a 0x1600087450b22 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,69826572361793),(1,125352848924696),(2,5608382202293986492440),(4,96716463916146683407474705),(8,9297848133717294850072),(9,574474001996502413839915507865),(11,732891937394506636878170759173),(16,9740205143287027277828),(19,7379557918178389729428),(29,66498447197157976588894356),(35,588047977738788749756334904433145054478396),(39,11678236816),(43,237708063293524588113074257929),(44,13577312604388730216457),(47,314474552636884617939814555689),(51,101165338640532),(56,9445818464107210014865),(60,137455329886357),(70,12751003671),(74,1013428126947205273),(77,118210050629780),(78,118209178165392),(82,10805747849),(85,1253512),(93,69216611649737396645765144),(98,1333127616471171079),(101,633901773933556339514939736088),(102,59157542118930243018153574775885766676),(117,1126034062765236439),(123,56523702313132271911280788),(129,990894183341555753),(130,96717644530288698296041503),(134,11806208974137992618001),(135,636377654011879369097467625513),(136,96717644530287598515855377),(139,95668317429913),(155,1008911880453062808),(157,1139543212447015105),(160,138552827412565),(161,96718751334932021089001513),(163,107598235323386772274356229),(168,32702415028987189600061777988242621852080230498310),(169,9445872510601608519853),(170,1324114368627269666),(172,8892375604549394178212),(177,1139543212245655771),(180,89465565527763905669283876),(184,12961311744027297408778765592730583044),(192,75566497671438914215575706),(199,96721112518171256150106141),(200,76473450434688695457382428),(209,89464606297072073175277604),(221,96718234826097956214775833),(222,1153061708514549982),(223,111225344855154133039439913),(224,5704581144),(226,742796666782169733297973993489),(231,96718234826097957221408785),(232,2271823009066154195719340926566406),(238,9445818464105129156753),(241,131954281685164),(243,943348697831747054072993980513),(259,9224407969235293659286),(270,9445881489759491432608),(276,117658213851164),(277,8117490733171761979540),(295,314470925859425774052558962733),(309,9445602261634053841053),(310,1085497817693896828),(324,311984466277949301900057903110),(328,1148524020469555354),(341,96716463916146682937712657),(343,9335137992515777699993),(344,16782984223636575101623001793100513305),(347,126459139874987),(361,13134604257418583777347),(362,282116494073912605265134135805437503029225690799210502),(367,309521886228262385869476298788),(371,11953868503918762827780),(375,14020088513049668526157),(377,15436677319),(379,14362935495),(380,15436792007),(395,14942340130748496445506),(399,15705260236),(400,9335178527111715979421),(405,115457101795695841719967806),(412,9003056068993060765860),(416,9003042556543501631629),(421,1080978822957408400),(422,72845344643623477803466892),(423,125906632155293),(424,1144045712361414830),(427,139098757693464),(430,107598678076773038303813667),(431,12396644407632368042000),(432,107598678072269438676475945),(440,131403519107230),(441,1139536614571597997),(445,114852565098911132447055941),(447,102762974757775526815367188),(452,15503909065),(454,14899929286),(482,132506655170733),(494,106113879220377),(499,137455329886427),(500,77380661285693744447389721),(501,96717644530288698296041497),(502,9335151509363249078445),(505,12913153249393756520478),(513,9445881521099398373520),(514,1144037465621479582),(515,1144036915530088606),(541,108203214778061896826019910),(545,1134990127547465752),(549,13134568226422339960868),(551,314474552747727231760134938660),(559,633898146455031147735266369681),(561,1099002568590901435),(562,108203214796077944535818278),(563,1416267479403036666797807287573689943197876230),(567,76775645036654204836135110),(571,14429659199),(573,38387674926352966432956457),(579,9445872513900345065669),(583,1153060609002799277),(586,237708971094752496350132379657),(596,126941712560545388294848554),(599,9224439519171696877722),(601,3006759),(608,127006546272400),(619,2271899778577775274351287710793772),(620,21103969179239446412606332506896441385),(638,14094316844858177667134),(643,72543998533322627097477192),(647,14093884496543895527471),(648,277332120402588647808542720046),(649,13503584176538450182190),(656,9445881521098995515567),(658,1080995317913796782),(659,123315045777652445849600045),(660,1144045712696983726),(664,1010196855010560369844457848877),(667,13577312605488510410769),(686,8781695141208259223753),(690,517250301749847986403403348263926275473457),(691,1080973870255112257),(693,1067479014090604588),(695,103916398542876),(701,8781695141207789461705),(716,137455329886423),(717,117655730970708),(718,14020097521898996146236),(726,990895284665188509),(741,1711436585126035516),(743,12752191637),(744,732891031327407791653662302216),(745,139105066270805),(752,1153060608667254972),(754,2535603292889062637183731960750121),(759,34896920054912874953218217816576915204459612012585),(760,14020097521899197530172),(769,1148555359436914863),(772,1148557009576886465),(785,14352044320389790793794),(786,1769950939722072068),(787,1139544861982818491),(788,1085496718316232877),(789,14794766178158820032578),(791,15089787958356128956422),(792,990895282853224588),(793,3481897),(794,3547417),(795,1085495068914647213),(797,3252489),(798,23576857594766550171230217),(799,3350797),(800,2150173130585465956269840052797468),(801,14462598659850004201478),(802,138551887888469),(803,14794640053176776130566),(804,1126004373065261213),(805,16980598910),(806,3186971),(808,3547421),(809,1947304454500553425822304321011718),(811,1245281),(813,3252519),(814,14429962393),(815,314474553079777614144152731689),(817,3449129),(818,134153036562589),(819,3547433),(820,9335133466372940365868),(821,3285291),(823,3350827),(824,3416365),(825,3481901),(826,3547437),(827,77380587633869977712107720),(828,3383611),(829,3547451),(831,3350845),(832,14094388902452215595102),(833,8043699253277296517204),(838,1445720359357448248),(840,3252549),(842,1720444884832141391),(843,1085495068914892973),(844,14020088511400132485149),(845,262470492037476332791580901380),(846,64986884103286065670234272),(847,3481959),(848,15053020595190753755202),(852,139103389237435),(853,3449173),(855,96716463925155532466659369),(856,981896881503576221),(858,1126020316118089915),(859,9335137994716479037604),(861,3416421),(862,3449189),(863,3121509),(865,3383655),(866,125906632245421),(867,3481969),(868,120409141239980),(869,72845197015620544632070284),(870,13134644787066249257001),(871,702630267856855124),(873,1040453574143320214),(875,9335137992515709894700),(876,1835032),(879,1126034063033671890),(880,14362935448),(882,123706736386201),(883,1103486374928408730),(884,869297544030847129),(887,1556633),(888,619036517499586982017573789780),(891,1148547663124029610),(892,9445746397714729607313),(894,3416445),(895,34712057841093647893649775689919039503274707501062),(899,140200283406486),(900,1148547113166889158),(907,9408924951217557668000),(924,30830486299435568262791184),(927,9445818439364708245664),(940,206718655463452),(943,77380587593335932066791632),(948,14020088511401206521916),(954,128657491853352),(961,14020088513050473963580),(972,106114751766686),(975,77380587539285586558271546),(982,2535588436701712380475322606780464),(985,1053962173263904832),(995,564532698138107373520033136656),(1003,2535603292889062655211325952065584),(1005,309521885896220999688992956457),(1007,1693422187287740472),(1008,1157564199972110415),(1010,9335119983066211024996),(1012,1080992568060772464),(1014,125906699264157),(1024,1835161),(1029,309517654655852345188011106340),(1033,16979828889),(1036,131955757547605),(1039,107599010140684363212816420),(1041,584365431650461100515561529484),(1042,3121529),(1043,1715936336999678008),(1044,37783433399995283477594168),(1045,14020088509751603200059),(1046,9445872513900345131201),(1047,14020088509751603241019),(1048,3547457),(1049,3481957),(1051,13909137799641668452384),(1052,15436546197),(1053,12349391001),(1055,584378427639960483573290868876),(1056,9445818463007429754929),(1057,1603340847884836900),(1058,292188005152288929104106225696),(1059,14020088513048594620445),(1060,3121467),(1061,106115624018070),(1062,633898146455067160037731631249),(1063,1253439),(1064,9445872513900344737901),(1065,1139514622056284204),(1066,9335137999113988702292),(1067,486445391383298084),(1068,96716463916146683407474713),(1069,13422731336),(1070,3449209),(1071,37783433354956535807574057),(1072,3383679),(1073,1080990917651726422),(1074,37783322624931606324183069),(1076,124826276857169123924820030),(1078,3121521),(1080,9445881522748867313852),(1081,2150158270771006118235229424582662),(1082,134152767963289),(1083,1253479),(1084,16442687572),(1085,101715093749800),(1086,9445818456959310438560),(1088,13872483031964871090232),(1089,125907034898605),(1090,9445872513899338105005),(1091,134153036562585),(1093,4259615215970149929737662445656066197924478982),(1094,2535603292888877971567018068181004),(1095,1040437627600445590),(1096,101165875511440),(1097,106115691405456),(1098,1153061709118554305),(1099,9408979020804519690448),(1100,9335178535359059820653),(1101,14020088509750529458235),(1102,292188911957334103418732937248),(1103,14020097521898190503981),(1104,940942028867007175288410308644),(1105,1148557009375518910),(1106,9445881522748867313884),(1107,139100570362020),(1108,1153061708313116735),(1109,9445872513900344877253),(1110,140200081875097),(1112,1139537714687320237),(1113,9003074085041173471428),(1114,9224218816399864447120),(1115,106115422945430),(1116,140200686117008),(1117,77078355922232001445494928),(1119,127244054709420435014230052),(1120,1139548708125474840),(1122,1080961229026328735),(1123,12752191647),(1125,837764099160416317),(1127,134153036308628),(1128,1157564199972110420),(1130,94905362591999278646181930),(1131,1040449725517078681),(1132,13872514558261773926441),(1133,1693423286665150520),(1134,4686036004056255135800),(1135,109961632456732),(1136,1139541013222342768),(1137,122060220809369),(1138,633902378359572664730294550702),(1139,132504104607902),(1140,1153060609606779073),(1141,77380587593335931865268429),(1142,37783433354957088113524792),(1143,1040457422434017446),(1144,1098981125026775188),(1145,9003096604688644874436),(1146,128654404575399),(1147,118209849376921),(1149,1085496718383702214),(1150,63145550647122476612680803369643114532),(1151,139100838887577),(1152,9445872506202757030113),(1154,1153054008711544992),(1155,14429659175),(1156,14020088509750864994333),(1157,118210252177561),(1158,96718234826097957221507104),(1159,4686036004056255397944),(1160,96716463925156082222342169),(1161,96718751334931471333040153),(1162,14429913254),(1163,9003096605238333579428),(1164,828750302635262088),(1165,1148552060566462679),(1166,125906699264148),(1167,134153372139684),(1168,1148550411634647238),(1169,140754603065531),(1172,12348547111),(1173,732916117681853920579976241188),(1175,14093884498194169839678),(1176,8117414171977224265876),(1177,16040427691),(1178,111225344855152482161369129),(1179,9003096601389707141321),(1180,13872483031964870705193),(1181,968375085693083784),(1183,17114325136),(1184,125358687682645),(1185,12953575568),(1186,1044956623343788230),(1187,121510733471942),(1188,14094388902452215595070),(1189,77380587606836832188710956),(1190,77380661380310575825158317),(1191,1135028616763637789),(1192,77380661380308376802107568),(1195,1835093),(1198,14020097521899197399100),(1199,1153061708111863998),(1200,77077913394053208803385520),(1201,2576128491667288936085706539925510),(1203,9445818464106203160752),(1204,314474553411877577908600668216),(1206,1153061708514549950),(1207,1058450378654703789),(1208,1058450378587480221),(1209,828750302769520788),(1210,13872523564361517039657),(1211,122060220711065),(1212,968380035106193552),(1213,14362542165),(1214,3137913),(1215,132503030833310),(1216,633898146676459638310772990149),(1217,107598678076773038303895588),(1219,8781695141208057897161),(1220,309521885896220999688657412137),(1223,9408924951217289167008),(1224,83572883161112),(1225,14093884496544566927422),(1226,11678310503),(1228,314470925933212749247818432560),(1229,13577880060690827116592),(1230,1080995317913796785),(1232,8412679162495584509989),(1233,14093884482798926413883),(1234,1080995318115123374),(1236,12433560423672857018372),(1237,14429659284),(1238,1157564199972012057),(1239,77380144848956865694507184),(1241,1153060609606779037),(1242,1153061709118161007),(1244,2576168112700828914875934930616368),(1245,314470926117855854010082746416),(1246,32521712264889338068391967769173069236901710733348),(1247,4787228084364564846807963481251985),(1248,9003074084491283243209),(1249,1139544861445726380),(1250,14093884496544901898271),(1252,10201243688),(1253,115457101795695840444555323),(1254,118780688316700323622436870),(1255,14093884494345543311407),(1256,11806208975237504245777),(1257,9335178527112722612397),(1258,96716463916148333211934761),(1259,96716463916148333211803673),(1260,138554907787364),(1261,1139541005369638956),(1263,134153372139668),(1264,96718751334931471333171241),(1265,16912449561),(1266,96717644530288698228932637),(1267,89466598545432033873960998),(1268,128657491853396),(1269,16912679036),(1270,13422460953),(1271,1657386792527921231),(1272,77380587606848376994504788),(1273,15680241428791619616816),(1274,9445872513900143747292),(1275,732891939054749633958316810245),(1276,1153061705292939424),(1277,1245224),(1279,990894183341555836),(1280,9003074084491283210404),(1281,15369347229),(1283,106115556016156),(1284,2535603292889062664220725840674864),(1285,2576175539736601717350269737992240),(1286,2535588435189964634488698168541216),(1287,111225344864159682825420845),(1288,633902075796053851399440351440),(1289,15200626083974682902576),(1292,96718751551107551981854752),(1295,73753182904656193365049544),(1297,15302631621),(1298,1098981125764915353),(1299,96718677547956825762431021),(1300,134153372016804),(1301,2576175539736601708340871392886832),(1302,14020520860264573075516),(1303,9371810785588751425694),(1304,9335183028513393541144),(1305,14020088509751939129404),(1307,7708197100478817945883887130083396),(1308,104465953988767),(1309,14020088509750462349341),(1310,14020088509750865256508),(1311,314473646385435442613838135344),(1313,8412553061708635938874),(1314,55615273738279747003916336),(1315,4237577169921246848400250581401117624841248774),(1316,1148555360107765935),(1317,1693417238478389289),(1318,9445881521099398504607),(1319,9445881521096176926904),(1320,9445872513899338367164),(1321,9445872508951737442492),(1322,106114550341789),(1324,1085496718383702182),(1325,1085496718316462281),(1326,9335115478367811158212),(1327,9335115478367945400516),(1328,125906699354260),(1329,114852565098911132782395437),(1332,1711436585059000380),(1333,9408924951217557668016),(1334,134153372139673),(1335,114852638899398225428971549),(1336,7379526379786455924880),(1337,38388006967746293205270566),(1339,106115221536912),(1340,13208440776058035019814),(1341,15301845109),(1342,13134644792563942072356),(1343,9445602263834016809136),(1344,107901241636127014692552764),(1345,134153371885716),(1346,864785694039113777),(1347,14020097521898190544941),(1348,139100973129882),(1349,125354325606428),(1353,37783433377474536360345636),(1354,8117409660680814100620),(1355,77380587633871627247984828),(1356,106115422945446),(1357,9224430486133851660442),(1358,9224227824150620004525),(1359,140200081891487),(1360,14899929241),(1361,77380587633871627650687164),(1362,986392784616775837),(1364,1896074823663919140),(1365,309521885785355860172880551948),(1367,77681601346929351757856809),(1368,1711436585864364092),(1369,9445872513900344877244),(1372,38388006967746842961084472),(1373,15301681236),(1375,1139532208202743836),(1376,131956697071721),(1377,1153027620231151792),(1378,11806208975238779502617),(1379,139103523315884),(1380,16980123801),(1381,134153371885721),(1382,14020088508100255383581),(1383,125906632155284),(1384,139100771778708),(1385,134153036341401),(1386,16376103065),(1387,96718234826099057001693225),(1388,8707894630471481794730),(1389,134152029708441),(1390,14020088508101262155836),(1393,172879394713975058762085446783057359142918),(1397,13134617770966043172905),(1398,881448370989410184924271812644),(1399,73752924623201618802016397),(1400,1148550412170936464),(1401,9408979025752724644060),(1403,9335178527112722489501),(1404,77077470514503473460592724),(1405,77380661380311127124738249),(1408,1139541013557977306),(1409,139104127590618),(1411,1638425),(1412,7416419866284607570065),(1413,905319193217540233),(1414,1148544910921769104),(1415,9445872510601272975533),(1416,16913301621),(1417,11806776430441095692320),(1418,1153061708313092311),(1419,7416419867933875011729),(1420,7416419867933875028113),(1421,106114550341785),(1422,77380144848956864553558161),(1423,89464679867871187450511396),(1427,9445872510601272983739),(1428,4848080273700389191806966281101452),(1432,1711437685778513980),(1433,11806208974138261184544),(1436,1884313),(1437,11806208965891655467037),(1438,118209849270420),(1439,101165808427156),(1442,1761433),(1443,314470925933212749247818432553),(1445,14094316880042885333110),(1446,1867893),(1447,139100838723732),(1450,96718677547956825762406441),(1453,96716463925153882460987421),(1457,13872483031964065398825),(1460,96718677692073663508447261),(1463,9445872508950931939516),(1464,9003074086690508021924),(1465,83567246254104),(1466,89463204128345290686365721),(1467,1818839),(1471,1013424828613771422),(1472,402938189067800919618494819228475361198084),(1474,107598678076772488548032553),(1475,38388006922709194668089380),(1476,2576175539736601690325920241811501),(1478,114852565098911131306205244),(1483,46733606723608),(1484,111225344864159682825560109),(1492,139105067155660),(1493,1139543212782600410),(1494,77380587606841782475227309)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478301,get4 s2478301 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478301 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d1c05d82491321 0x178451885dc8177 0x2ec2c584e70c22 0x1b643a28005046e) (w 0x44002c0010006 0x4f61cf87708023 0x1b643bf82af0e95 0x1dc400880050002)) (q (w 0x50c5714149873e 0x20c459980510bde 0x1bd43a681e110c2 0x1adc0c681ab0dd6) (w 0x155c3ab87150eb2 0x127c4808a530a9a 0x139c3088369055e 0xc36c8409055a))) (q (q (w 0x440028b970002 0x2a9447041438292 0x1ea42db82630bc6 0x162c15989e104f2) (w 0x98e0e1876507b6 0x292c1c988631029 0x168416a42af8b06 0x9d41f689d30f52)) (q (w 0x20c413189db0f2a 0x1d941ed82af0dea 0x10240a187250fce 0x2e5c00084450db2) (w 0xc008858b0b22 0x9cc2f041438292 0x184400184e707b6 0xaca131c0110db2)))) (q (q (q (w 0x1d6437a8831109e 0x145cb81c304c6 0xe7c0c841498292 0x50c00886d90292) (w 0x50c40987648287 0x50e00880050002 0x7bc0f086e5162d 0x115c0d5818d03d6)) (q (w 0x24042a6855714a6 0x139c3088369093e 0x1b643bf858b055a 0x4400280010006) (w 0x16dc12e85dc8293 0x98e27381918b16 0x52409e42758c22 0x17541c1857c827b))) (q (q (w 0x1be443e830d080e 0x784024812f0046 0x153435b818d0356 0x127c4808a530aae) (w 0x139c308816306d2 0x2dfc00941498b16 0x201417a8157012a 0x11d41c988150a0e)) (q (w 0xbf42c1859f1496 0x25610a86688027 0x1bd4418884f16b6 0x50c2c88b970026) (w 0x14008813d0292 0xab42f386d90006 0x85445340138002 0x20120b1c7950296))))) (q (q (q (q (w 0x140c1c988150aba 0x218442e85eb1496 0x58c5ad86850d12 0x160c2c88b970002) (w 0x20c44f0809482c7 0x58c23a859f0dea 0x4c3d4827f0b5e 0x1b642f382ad0292)) (q (w 0x16445cb80010006 0x50c00880050b06 0x9d40084013827a 0x1e6a04ac6d90006) (w 0x4c04a827f073e 0x58e4d78a1e8293 0x1e420c6c8530f3d 0x162c5d641ab8722))) (q (q (w 0xf944bb81aa84eb 0xbcc0c685af0bda 0x6e436b81630932 0x218441882b316b6) (w 0x16445cb86eb0dea 0x4f40a1858b000a 0x52404a84e71202 0x44009861104ea)) (q (w 0x2cf204ac6d90006 0x115c3e781eb03de 0x11d424b839314a6 0x184448080950b3e) (w 0x16445cb86d909ce 0x442c580050b06 0x46009813d0006 0x4c008839f0acd)))) (q (q (q (w 0x2a5401b86b08023 0x2562df8a9a8027 0x2ea209ec5bf095d 0x139c2ee41438b66) (w 0x7a40b988d48293 0x2e605c80ce82c7 0x33e34a85a30fd5 0x2b720c6c5a71719)) (q (w 0x161c0c641ab8792 0xf2426885ca831b 0x7a60c68a6910e6 0x21ca0f5c63f0d4d) (w 0x154a13ac7c50e3e 0x1f7413a42af92fe 0x12240a2816484eb 0x12c40d8852485ab))) (q (q (w 0xbee36e8b9885af 0xe0e45584f314bd 0x15321c8c2730bb9 0x203a1e4c4e9093e) (w 0xfb647087e509ba 0x17f2206c4dd0ded 0x1166027893f0a46 0x2762248c4c51419)) (q (w 0xedc20344af8b1a 0xee61dc8406876f 0x12c6071806301bd 0x1e5225cc077159d) (w 0x13a283c7a90472 0x2bca2aec83f0066 0xc9432045678b62 0x13fe19e84fe8bab)))))) (q (q (q (q (q (w 0x2dc22f7c4c50fed 0x13a42ab462d89c6 0x19662c988808c7f 0xd6e1aa835b1115) (w 0x2002334c2130401 0x1afc225468f825e 0x1a561078b728d27 0x1a543b782110e61)) (q (w 0x172c2d48a428d2b 0xe6c3bc46b78b92 0x1b6649f85fe8daf 0x1ee43c381450edd) (w 0x1be626988a08dcb 0xaac51d84671051 0x1bd441885a30492 0x16442cf86ed0dfa))) (q (q (w 0x24a44c94467891a 0x1c56361886114f2 0x140216ac1c705a9 0x167a38cc319063a) (w 0x2bac2cf47219562 0x1c8e24486bd10ba 0x252392c5b70bbd 0x67c2f5472780ee)) (q (w 0x5fa0cfc2850442 0x1bdc4af8227035e 0x42c12282b8844f 0xad408086fe850b) (w 0x247a37bca3b0566 0x95c593474b84d2 0x88c07685ec84af 0xa3454e40ed850e)))) (q (q (q (w 0x10ec26b42878ae2 0xa362e385c9065a 0x1592002c0050e75 0x17ac15985f10a5a) (w 0x218441886fd125e 0x164437586f50dda 0x15fc11e843b8b46 0x2243ad452d84fe)) (q (w 0x8c416b85fc8acb 0x1a4435242d78b7a 0x169425f85c48d23 0x133412585ca8b4b) (w 0x8b405e834c8e9b 0x38e12f803701c6 0x12d2116c5191245 0x14821a6c5fd035e))) (q (q (w 0x1bfc00445218b72 0x28cc51d8acd10e6 0x1bfe2698a808013 0x88c46a80b302e1) (w 0x4b444941718b5e 0x1b323a7c2d10592 0x212a37fc5850dfe 0x1d323a9c297011e)) (q (w 0xa5c32e4755878e 0x1d761ce87b48eaf 0x172a3b0c3930f6d 0x1bf447e4763904a) (w 0x1bf437c47678d76 0x51459d86870d76 0x1be23bec249091a 0x1e1637e86bb028a))))) (q (q (q (q (w 0x5b407481a100ad 0x199c41882b302ca 0x172429885c680af 0x169c20985d48343) (w 0x28cc41485cb0a76 0x1b1c37686fd099a 0x2b2a209c59f0de6 0xe8400845318ae2)) (q (w 0x88c42485c68023 0xe8459c87428bab 0x23c38347438ff2 0x1e3604389188f0f) (w 0x20a2243c4870615 0x170c087479389a6 0x1e560598222821f 0x2ae23cbc1d70591))) (q (q (w 0x4f40c0479f8796 0x298a09ecad100ee 0x133449a41818482 0x1eae30288a48f4f) (w 0x224a3e2c4131665 0x1f2616582d103be 0x49c52a88930f2d 0x224a12ac2550f92)) (q (w 0x1e5e16882cb03b2 0x103e20784151419 0x60220ac28b0461 0x24cc11841818b52) (w 0x20a23f1c5bd0bfa 0x12cc28947e5898a 0x1fc623e88ec8967 0x153233ec67d0499)))) (q (q (q (w 0x163430447f989b6 0x20062c6882c8c13 0x1d0a148c2510521 0x118417944998932) (w 0x14a6230852885e7 0x1d0a17cc46105f1 0x11043a1443d887a 0x146628c87428883)) (q (w 0x1d0a235c46b0e85 0x11c43a1446d88da 0x11ce239874288e3 0x1d0a292c4610a49) (w 0x126c3a1449d893a 0x128623084a08937 0x1d0a28ac5150e85 0x148c3a1451f8a3e))) (q (q (w 0x146e28d87428a47 0x1d0a17ac2f50e85 0x23bc3a1415782ae 0x20562308838901b) (w 0x1d0a40bc9510e85 0x26f43a147098e12 0x20964b087429043 0x1d0a416ca010e85)) (q (w 0xe243a148359382 0x130626087428713 0x1d0a41cc9210e85 0x228c3a1483d949a) (w 0x214e48b87429093 0x1d0a431ca590e85 0x11bc3a1486794b6 0x21ae4c3874288df))))))) (q (q (q (q (q (q (w 0x2842437c8e50e85 0xf143a1487d88c2 0x21fe46b8742878b 0x1d0a314c6290e85) (w 0x2bec3a146d38da6 0x228645987429113 0x1d0a451c95f0e85 0x223c3a146038c06)) (q (w 0x229e5868742911f 0x81a455c8b10e85 0x19dc3a1420788c2 0x15ee2bd87428cef) (w 0x1d0a075c0eb0e85 0xe0c3a148af91f6 0x103620687428707 0x269222cc4590e85))) (q (q (w 0x89c3a148b188c2 0xb5e23082d6844f 0xada116c22d0e85 0x11844ce42b788c2) (w 0x1d0e26d852888c3 0x22ce28e82990c01 0x2a2245ec5910fbd 0x1fea058c0b104f2)) (q (w 0x8fc0b845ef8bde 0x3bc036804e82e3 0x2202461c2cb034e 0x162c54b48c992fa) (w 0xb440ef8942919b 0x263a469c2170596 0x250c16748d7842e 0xb241498b1a91cb)))) (q (q (q (w 0x224c11948ef91a6 0x17f4038893e91f3 0x23f61d7831e91f7 0x240613e81010569) (w 0x1a220b1c16302e1 0x14642fd49038e46 0x199c49586ae922f 0x8342cf86f51062)) (q (w 0x10f42be49198386 0x1fd64ab87f4923f 0x4ea490c219155d 0x47447349258932) (w 0x24c538411d91de 0x249e28c85fc91df 0x21ba494c12d0981 0x16ec524883d11ce))) (q (q (w 0x1d3e128874e90df 0x1c5c164812d1171 0x1bb438087209257 0x15fc10887850e46) (w 0x1f12390c485099a 0x124c2bf82470742 0x236437a8831038e 0x1a441af47c58422)) (q (w 0x20a2173c32305ce 0x84c0fb46918b46 0x24d61498994925b 0x1e4a49ec5bb0af9) (w 0x25462d1859308f2 0x254e0bd84e3032d 0x37a16bc2a105ad 0x24aa258c4b1116a))))) (q (q (q (q (w 0x45c07b48b58c1a 0x208207bc2a50546 0x10ec4ba48218d7a 0x197e11e827f0cbe) (w 0x1fea495c3631111 0x443ec4955950a 0x162c279883492af 0x16c42f487ee92b3)) (q (w 0xd1e1a383490b42 0x1fd23afc5150ebd 0x4ac3fa46158c2a 0x183e30787f48257) (w 0x1fd2303c6070fe9 0x185c3fa46118c22 0xf6e1ed87f48c2f 0x1fd2094c1290fe9))) (q (q (w 0x182c3fa4125824a 0xf5e1eb87f48c17 0x1fd21ecc3d90fe9 0x10643fa436586ca) (w 0xfee1fd87f48833 0x1fd21fbc3f70fe9 0xffc3fa43f987f2 0x107e20f87f487ff)) (q (w 0x1fd21fec3fd0fe9 0x106c3fa4417882e 0xda61b487f48837 0x1fd21b5c36b0fe9) (w 0xdbc3fa441d883a 0x108e21187f486df 0x1fd2210c4210fe9 0x10943fa41318262)))) (q (q (q (w 0xf461e887f4884b 0x1fd21e9c3d30fe9 0x4843fa43f587ea 0x47e08f87f48243) (w 0x1fd208dc11b0fe9 0x4bc3fa41338266 0x10c621887f4825f 0x1fd2213c4270fe9)) (q (w 0x10b43fa442b8856 0x10a621487f4885b 0x1012217c42f0fe9 0x102409b44058812) (w 0x18862048620826f 0xf7a30fc4090c3d 0x10241f043df8812 0x4e6204813887c3))) (q (q (w 0x187209ac4090269 0x102430c461d8812 0x183630688b28813 0x16921e4c3630791) (w 0x3c451c45a58b0a 0x1fd611d89008c33 0x1d9a08ec2170239 0x82c15847678b0a)) (q (w 0x3b62d780ec8417 0x1e4a0cfc5af033d 0x16a42ea42b18b46 0x58e11f81628bab) (w 0x10c237bc2490ded 0x146c2aa47938262 0x4cc459c04f11ce 0x2406213843101e6)))))) (q (q (q (q (q (w 0x1b1c4f784930ee5 0xe743ec495b8de6 0x25861fd85fa92bf 0x2acc4b2c3d1063d) (w 0xf5c5b7496b8bbe 0x1dca4bec5b5063e 0xe2413a4985841a 0x11402180410726)) (q (w 0x1f6418a83130622 0x261e1fd897684eb 0x17723a5c58d0e95 0x256c43084b7068e) (w 0x9a42c8858d0dd6 0x1f2c1cf87d8868f 0xb2213ac2750f97 0x4cc473895b9286))) (q (q (w 0x293a4c5c9050242 0xe4c3ec498d8426 0x4ec3e349918fba 0x10c020847508f2) (w 0xc541898311008a 0x9d423e87e704ea 0x25ac25585fa8083 0x1fbc325860907f6)) (q (w 0x185413489910b1a 0x2a8c4b5404392be 0x257c30a82690b1a 0x4ee1eb85e0808b) (w 0x9a402285b312f9 0x284a022c95f0c2a 0xb4413c81b910d2 0xd241a283430596)))) (q (q (q (w 0x167c39b81310412 0xd1c3ec85830742 0x1142cb87e70082 0x9d413486150086) (w 0x43ec404192be 0xaca021c0410f62 0x14e43718831130a 0x8dc138878b0392)) (q (w 0x9e40db88b10bba 0x181c1fd85ff0bf6 0x11f402187ef0b62 0x16341a483430a56) (w 0x1043d8895f1322 0xf5c4b2404384ea 0x1f2a188c95f008b 0x1f9c3f0842706d2))) (q (q (w 0x1e72189c95f0086 0x255c11b82390e4a 0x1e2c18983fb0fde 0x1ec44c8858d091e) (w 0x10c3f087e70082 0xfec0de431392be 0x8dc4ab87ef062b 0xc442d984dd0bba)) (q (w 0x10c3f387e10626 0x1ec44af89910b1a 0x1bc21340418082 0xdac18640438856) (w 0xc461fe804f1616 0x109a184c2f50611 0x8343ef431387f6 0x9942b88a4e8687))))) (q (q (q (q (w 0x10ba1a3ca290426 0x1cda371c36b0266 0x824108814f11ee 0xd142418a4b08d2) (w 0x1fac3ec85870692 0x1dcc13a85930082 0x1c3c386869f10ba 0x2ddc1fd87ef019e)) (q (w 0x10613a85930082 0x1f6402083930fb9 0x1cb2020c7d9073a 0x16ec20140cf8742) (w 0xb4414a879884eb 0x9ae13583458596 0x234a1a4c3f90851 0x16cc580411d823a))) (q (q (w 0x85400243f98b6a 0xe1c37044698742 0x24840878137083e 0x16dc2bc81ed0bc2) (w 0x4de583873a821f 0x4420fc39f0f5d 0x1a7e11b8269026e 0x21c03a810f03e6)) (q (w 0xcdc174864b0112 0x162c0a184f308ba 0x443b7410f8aee 0x9a411b810f0c96) (w 0x43c3bb858b03e6 0x1cb608787768e1f 0x1cb408784690edd 0x27fa087c64b0e1e)))) (q (q (q (w 0x17840878219058a 0x16dc2e1870f03da 0x15dc279845d066e 0x1a7a087c1430b16) (w 0x2d3c174864b042a 0x50c2bb84f308ba 0x43e2c5810f03ee 0x10c2026c04d1189)) (q (w 0x173c0fa414381fe 0x17844ff82c50586 0x297418f8a6d066e 0x16dc2bb858b0b86) (w 0x9a41fc85b50b66 0xb161d3873a83db 0x11a62c5826914da 0x126c109881513bd))) (q (q (w 0x162c23487cd09e7 0x1cd2234c1ed04d2 0x162c53683a109e6 0x7b623481ed04d2) (w 0x4ea279c1331285 0xe7c0f6413b8c2a 0xff421641ed88d2 0x81449a884a88d3)) (q (w 0x1041444205842e 0x173e02086428513 0x18ba321c0410c8d 0x104350462f8082) (w 0x18ae020862a8c8f 0xc5a311c0410c45 0x10432043178082 0x135e02084d68c83)))))))) (q (q (q (q (q (q (q (w 0x54234fc04110e5 0x10432941518082 0x1a860208a468ca7 0x74231ec0410c79) (w 0x1040f441d18082 0x1a6e020869a83d3 0x119a293c0410a4d 0x10437b44678082)) (q (w 0x2602080088def 0xa320b8c04102e1 0x10439c428d8082 0x104e02084128e1f) (w 0x68202bc04100ad 0x1040b141a18082 0x10602087c482c7 0x1cb64658ad30009))) (q (q (w 0x1f3239bc0110742 0x184439b87398746 0xfe42c588350b6e 0x1cde087814b0c96) (w 0x600085070021 0x1f341d38ad50009 0x1cdc52945078002 0x192c2db85070932)) (q (w 0x52c1fc858b106a 0x157c0b14507821e 0x5b42cf801d0032 0x1a2433c866310ba) (w 0x125c0e189e10d0a 0x1e843e6878f04fe 0x443ad871d0f86 0x52c283823704e6)))) (q (q (q (w 0x43c09f85b7041a 0x192c18f88350b22 0xfe42c585b30b6a 0x1dac11c80108033) (w 0x760a5876d0eee 0x441d082370e59 0x7c43b80048a0f 0x198c49b816d0f9a)) (q (w 0x27844cc86890ff6 0x1e843c781c30472 0x64241814b0a0e 0x15dc2c5801d041a) (w 0xc7c087813f0b6e 0x662d985b50c96 0x21dc00ec3a10e61 0x43e00c81ed0f6a))) (q (q (w 0x141e3d7839f0f69 0x16d418f810f106a 0x7b41fc858b0b66 0x2cf43f940198032) (w 0x1c0442e859f0b2a 0x29ec55d820d0b92 0x16a411e821514c2 0xef413786b10f42)) (q (w 0x229a087c73b0116 0x9f43ff865300a2 0x2ccc4ea89e11496 0x1c04418885d144e) (w 0x8342bf85c90e0a 0x16a412381c30e3a 0x7b63fe873b042a 0x28342e580570e09))))) (q (q (q (q (w 0x1e3c0e1824709a6 0x4fc3fb8abb021e 0x32451281f10b1e 0x22c1ec83d3077a) (w 0x1ff42bf820d0e76 0x1cec10a825b07b6 0x7b4087878e87f3 0xf641e983bd0192)) (q (w 0x1e82087c3db0ffa 0x1fca087c10f07f2 0x22404d81ed8736 0x163c12d8ad30e76) (w 0xf6c409865687f3 0x25c08b80a88ca7 0x2241d2873b042a 0x1fcc3e6880d02ae))) (q (q (w 0x1ffa08bc3950746 0x219c38487fb0cbe 0x126c0f687c305ea 0x43c4f483a70f9a) (w 0x15fc08b83d307b2 0x194c3fe4117841a 0xbc4b14117822e 0x19c42f681c5030e)) (q (w 0x1a1c282850b10c2 0x9fc4f089b90d0a 0x194e0e1823b0b5e 0x1f7c3fe839b06ad) (w 0x165437983930eb2 0x14ec194863c8e5b 0x19cc363816d030e 0xacc13e872d0c66)))) (q (q (q (w 0x70c11c820d13aa 0x7ac1af46338926 0xca41cc83950062 0x5b429d8053000e) (w 0x19c433186c7030e 0x18cc34386890d16 0x124c0e18239041a 0x104c0d28008800f)) (q (w 0x1bf43638ab10a66 0x3a426686ed0de6 0x22a2018c2470572 0x6e44bf82b307fe) (w 0x16e436f40538c16 0x7ae28a87f8830f 0x104e3ff8abb1179 0xe12319c3a10422))) (q (q (w 0xba44f4837507ea 0xbd41b488670612 0x22f452587fb08ea 0x1ffc58387f312ea) (w 0xe941d0839b0c66 0x22ca319c2110afe 0x18f630b81330242 0xc24218894505d9)) (q (w 0xda424e82f50c7a 0x19c61dd840485db 0x1b2a339cb451011 0x16a437f46cb807a) (w 0x250c48546df846e 0x4c4056872d8046 0x19ca39bc097042e 0x19ce3a487ff0726)))))) (q (q (q (q (q (w 0xc423acc04911dd 0x203417a838b02ae 0x23f42174311812e 0x1e3c4278b548717) (w 0x8342418abb078a 0x1dae38288310f6a 0x27a23b9c58f1575 0x6823c5c5bf0b82)) (q (w 0xa0414181110c5e 0x1bb421d88310dfa 0x21fa0d0c5a30dea 0x1fcc43389e906ea) (w 0x1f343b98937072a 0x120c55d843d092e 0x1ec61e2878e8f3b 0x6843d847c5848e))) (q (q (w 0x1f143ce80050c66 0x1c743e185e70afe 0x2aec24187b5041a 0x1b241fc83e08f3b) (w 0x21aa313c25d0c4e 0x17ac3e3c7f30a06 0x16bc34288611346 0x189c3d0827f13c2)) (q (w 0x1ff427388ab0f1e 0x1ed410685910f3a 0x1fec3b9893708ea 0x10f424b87cd0926) (w 0x27a2313c4831576 0x27d43af879d87a2 0x2aa3e5c0190c22 0x1cec47988af060e)))) (q (q (q (w 0x1dcc43387f30736 0x2aec23a84970f9a 0xc1e24987fb0906 0x6140cd812f03c1) (w 0xf9426b85110852 0x21842f585ed094a 0x14460dc82b30d0a 0x20c45aa86970f1d)) (q (w 0x1f0c2c88511008e 0xea42d1848d041a 0x17c4196830713d2 0x1f143b5895d077a) (w 0x1f2c3fe857f0f6a 0x1dcc49b862706d2 0x1fec21e84970f9a 0x11d42418abb0926))) (q (q (w 0x1e842e083e6808f 0x27a43da804704fe 0x1fec3b98937060e 0x10f424b87cd0926) (w 0x1ec2023c4831576 0x17c4288c62f0a4e 0x1bf41408283021a 0x1bd4376843b1062)) (q (w 0xea402380050c66 0x15fc3e2830713d2 0x189c1b487cb0ffa 0x1f3421e8773126e) (w 0x124c24b8abb0ff6 0x1f0c2f384750906 0x11e3da820d0e3a 0x20a4418810d0a21))))) (q (q (q (q (w 0x168c3ef87c50dea 0xc641d487cb0ffa 0x83438e87c30b22 0xc1e14182810932) (w 0x24dc4f4886703d9 0xda4183843d0b1e 0x18441c187ca860f 0x14463fe80190b16)) (q (w 0x149e00c86110ced 0x10ea183c307160d 0x16442bf87df0f8a 0xda428885ed8f86) (w 0x83424c830713da 0x1e3c0e18ac4860f 0x176c2ef84ef046e 0xc7c28188ea8a23))) (q (q (w 0x189e2d085b50bd6 0x114313858d0a21 0x21841b4849d0ebe 0x167c37a88310dd6) (w 0x11c18387f70b02 0x18443da820d0b22 0x1e844898abe8a23 0x1e3c2778b0f091e)) (q (w 0x1f3400f858d0ba2 0x199c41886110a22 0x1fdc2c0859f0dea 0x8342c88047060e) (w 0xf4c358401f8f6a 0x304258448f87b2 0x8ac4f444b18b82 0x22424784b10457)))) (q (q (q (w 0x9243d086290eb6 0x10ec296878f046e 0x1f0c00f87fd00be 0xc1c3fb85810b3e) (w 0x1ed41068591008e 0x2a94044822a803f 0x29a4233405f84b2 0x8ae2c0820d0492)) (q (w 0x2a944f483d900bd 0x1f0c115875b04be 0x167c37686fd0e3a 0x8342c880470b02) (w 0x1ed413f87a104f2 0x98402285e080bf 0x17c3fe861109de 0x11c18387f70c52))) (q (q (w 0x1ed400f827f0f42 0x163412e889884c3 0x218c387804506ba 0x1f340a7801b093a) (w 0x2dd40b2816d0b6e 0x2a1c0a281c30ffa 0xa0c3d082610f1e 0x1bf400f827f0502)) (q (w 0x1bd437686670d76 0xc1c3fb85810b3e 0x1ed41068591000a 0xda43e5401f808e) (w 0x162c30885270706 0x213c2f687fd0032 0x7c04f80030932 0x7e02387b5041a))))))) (q (q (q (q (q (q (w 0x8dc130cabf0bbd 0x21d2183c2b316b6 0x854236814f13ce 0x167c2ad85eb0a06) (w 0x1a24430866310ba 0x22ac3c783070d0a 0x1fec0e6820d0b22 0x162c00c843d0e76)) (q (w 0x3b41ad43838006 0x273c2cf853b0abe 0x19e4430885d0d8e 0x1a14344868b0f42) (w 0xea4183823704ba 0x1144f4878f0bbe 0x287c25b84e109ea 0x1f0c2c883830f9a))) (q (q (w 0x734023820d0e3a 0x6421e801f0ff6 0xc1e3da80030b16 0x17741adc2730eb5) (w 0xe0e41884b7050a 0x168c2bf88c91325 0xcb425284d688cf 0x224258801289af)) (q (w 0x13a44f4401384be 0xfec2ff451189b6 0x17460d7804e8a4f 0x6f40ee85bb13d1) (w 0x17b6300893f0bf6 0x27a2313c8271211 0x10744a6855309e2 0x13c28e860d07ee)))) (q (q (q (w 0x10760ed86170242 0x13c627884df13d1 0x22e420e82650599 0x27a220ec1db0c2e) (w 0x27a2306c5fb07ee 0x27c43ad4629837a 0x1c3e1288a6c8d63 0x52613480190291)) (q (w 0x5223b5c36f085d 0x16cc4f441498b1e 0x1ec626988568ee7 0x1e723e5c6631041) (w 0x16c430385df1566 0x1fc1bb81ec8fb3 0x199410a81fb0e76 0x1e8411e88790112))) (q (q (w 0x26c3f941fb846e 0xe94094409b872e 0xd3c044800301ba 0xa743ff804f0066) (w 0x7ec11b829f0542 0x7ee11b80bf0c92 0x177c55984dd0f39 0xa763fd88d10bba)) (q (w 0x674023852f03a1 0xacc3ef89c500ba 0x20c442e85eb056a 0x1bec382870110c2) (w 0x168c2c887b50e3a 0x89407380b6872f 0x190435684a70c9a 0x1c4433d8411079e))))) (q (q (q (q (w 0x67434f40b7865a 0x2dc2f589c5094a 0x1f0c15a82b300ba 0xcb42d185910e3a) (w 0x12942058640816f 0x1a14430892f0bd6 0x17c42e4832d016e 0x1ed42bf87c3072e)) (q (w 0x1dda05bc5a30b22 0x96c2d640e7841a 0x20c459980ff033b 0x8342c887df0dea) (w 0xf3e1de82ad008e 0x8342c8827f09b1 0x104627688548817 0xd9443084fd084d))) (q (q (w 0x83c48986570d0a 0x16cc00189e9013e 0x1e842ed827f0032 0x10442f0825d10f2) (w 0x27d2253c5910ffa 0x168425344d98032 0x17841ad87fd0b6a 0xd6e3fe85b50822)) (q (w 0xd6c3fe88790bb5 0xda41fa842686b7 0xe6c58383a50fe6 0x1364001835b0822) (w 0xe543f9435b8ffa 0x245c58a83f7094f 0x27a227ec5bb0a32 0x21e42ee8ab309ca)))) (q (q (q (w 0xfec3f9452f8ffa 0x1bbc39d83a50736 0x1ed22d6c9230bf2 0x1bf4497822b13be) (w 0x104c37586ed10c2 0xf9438e87c30b22 0x8243bb87ff0fee 0x1dc05f81f50eb6)) (q (w 0x16dc3fe85710972 0x7d612c81790462 0x19063cc81330599 0x9643fe85b70a5d) (w 0x1d6c24780128a5f 0x218437e892f0456 0x8342cf86eb0dda 0x1c743e187771576))) (q (q (w 0x19363fb85810b22 0x13c32087b50ffe 0x12e41f2825903ea 0x3d41dd84050a5e) (w 0x1ffc202864c83eb 0x14bc25c80f507ca 0xa2c3da44b98776 0x7d62d681f50972)) (q (w 0x12e612c82130f2d 0x19060908133009d 0xa2c11781790972 0x195a25cc1f504b2) (w 0x101407987970432 0xa2c11985c10972 0x3ce0fa82590522 0xa148c2150cad)))))) (q (q (q (q (q (w 0xa443628405874a 0x3cc2d687b50ffe 0x14bc1d7894a8523 0x86c0c287fd10f2) (w 0x164449744b984b2 0x6e441888588ccb 0x66437a873b0492 0xd0445e86ef0eb6)) (q (w 0x8340a5834f09ee 0x1ffc3bb864d008e 0x15dc2b885bd0f16 0x1ed412c82790466) (w 0x164402383428683 0x19ee3bb864d8f6a 0x1994356c70d10ba 0x12e414883410ffe))) (q (q (w 0x16b41f281f501e6 0x3cc15085fe81e7 0x20dc1a141f58b7a 0x9242f842918492) (w 0x13bc27587fd1622 0x41c1484341896e 0x22410a875b0e76 0x83412c88f103e6)) (q (w 0x258c5bb87f283e7 0xc42b89d109a2 0x7cc09f814b0fee 0x1f0c33285eb0a1a) (w 0x83402385910e3a 0x218428786f51062 0xab43bb864d0dd6 0x22404d41f38b46)))) (q (q (q (w 0xc115805f0eb6 0x1c743e1814b0fee 0xab432686ed0dfa 0x17e12c827912de) (w 0x66432780290171 0xae415581b90c86 0x9240838a3b0682 0x204044873b0eb6)) (q (w 0xa0c02f88f10dde 0x1bf428781f304f2 0x1bb443088310ca2 0x83432686eb0dea) (w 0x96410d871d0eee 0x3cc2d1857f055a 0x244202fc1f50ffe 0x26e107822b0492))) (q (q (w 0x4c1de81fb12b9 0x1bf43bb809b0eb6 0x22f437a86ed1062 0x1fdc0018479041e) (w 0x15fc02f85710b1e 0x7d43ff871d0f86 0x1ff443c815280bf 0xadc2be405f80be)) (q (w 0x177c1da83b1046a 0x21e429785b5110a 0x1d6a05cc2590ffa 0xef412480f38026) (w 0x17bc107890f11ba 0x1bf400441538006 0xa0c37a86ed1062 0x92423388bd0502))))) (q (q (q (q (w 0xd3c362875b0412 0x11f405c857f02a6 0x1c743e1805f0ff6 0x17e0fa87ff0b22) (w 0x1bf414082830011 0x1bd4376843b1062 0x1fec33d82490afe 0x1b141e2875b0412)) (q (w 0xab438e87c3069e 0x7d43ff8abb0173 0x195c247415380be 0x1dda0f9c09f0026) (w 0x7cc04dc75b0136 0x1bd437688310dfa 0xc1078153117a 0x1c743e180b90fee))) (q (q (w 0x17e02f81f50ffe 0xf4405cc09f0cad 0x16d444285df0006 0x17c3fe88790a5e) (w 0x17e0fa87ff04b2 0x1e5c16486190f31 0x54e14582590426 0x1ed20f9cad90fed)) (q (w 0x251a02fc05f02a6 0x84c135415385ea 0x9fc05b41f584de 0x1ed411e8003041e) (w 0x1e840c2875b03ea 0x99408e40b780be 0x83410887b50e76 0x7ee2c8848d0d22)))) (q (q (q (w 0x1e8405b82430eee 0x1fca05bc7f700be 0x20a428c8595162a 0x9944c6422b90be) (w 0x1ddc246822a84d7 0x9ac3da823d01ce 0x16a405b87ff0b76 0xea43fb805f0f42)) (q (w 0xc7427d40b789e2 0x2d1432b422b8632 0x39c414426b87f6 0x17ec13587f30b2a) (w 0x27a425585b9090a 0x1fec2e1822b0fee 0x1e8411e85a9016e 0xd0c3bb422b80be))) (q (q (w 0x195c18942b78b2a 0xadc3f98b450633 0xcf419987fb090a 0x1c0442e87f70456) (w 0x8f42d480b70b8e 0x8ae53d805f0f42 0xc242820f1051 0x8f411587ff0b22)) (q (w 0x1fdc02f87a10b52 0x1dda115c0b70ff6 0x79c26042b78c66 0x9941a28131025a) (w 0x82442e82b70e76 0x16a42ce88dd0e02 0x1ffc242805f0f42 0x90c0fa875a856f))))))))) (q (q (q (q (q (q (q (q (w 0x17c3d082b70667 0x2dc3fd822b0f6a 0xd1c3da43418fee 0x1e0a1a3c3410456) (w 0x84445f87010666 0x16a41a3813f0eee 0x8ac3da805f0f42 0x2de3fb80b70ff6)) (q (w 0x2c6c14c81d30591 0x2dc39d8219043a 0x8ac3da82650682 0x9e42dd89b4816f) (w 0x73456b87ff1412 0x20c43e1820d0cbe 0x16a411e85c70e0a 0x1ddc249821d8afe))) (q (q (w 0x1fec4f48a290f6a 0x52c27584f709c6 0x17c3d080b70b1e 0x9c443c8ad4816f) (w 0xf4432b822b8ffa 0x13944f485b50bbe 0x1ff443c827109f2 0x170c11540b7816e)) (q (w 0x27a41eb86570683 0x17742f085b30b6a 0x9c405b858d068f 0x119e2228aba8753) (w 0x18dc24082e90f99 0x1fdc2c7814b10a6 0x7540c1446788ce 0x18dc19d8199032e)))) (q (q (q (w 0x14a0cbc31b0296 0xaa428c865d0cae 0x165441887ff0fe6 0x171c41487050b22) (w 0x1ed411e820d10be 0x16a40ed897f0eee 0x652029c7fb0afe 0x155c19a81d59652)) (q (w 0x1e8423380530a9e 0xea43fe80b700be 0x1fda19dc7fb0636 0x4fc0a587011552) (w 0x146c3ff81930be2 0x6c62bf851d0362 0x1c0420e83c70b99 0x210c42f86bd0f6a))) (q (q (w 0x1ffa20ec57f0a52 0x107428c81fb83f6 0x4fc0a587f70eee 0xea43fe82430b52) (w 0x1dda20ec05f0f42 0xf1428c87f703f6 0x64a0fdc3a90ffa 0x90c0d8841d0306)) (q (w 0x75401b80350eb6 0x1e841d487fd016e 0xd9201ac31b00be 0x154c01bc3630e72) (w 0xcec23a8053006a 0x1ff405b805f0f42 0x1dda01ac7fb0752 0x154c0fd818390be))))) (q (q (q (q (w 0x1ed43fd80b700a6 0x1ff42d4823704ca 0x14e02f87a10752 0xdc029847508cd) (w 0xd605b87fb006a 0x1fca01bc4930eed 0x6ec2ca873b168a 0x20c401b87770686)) (q (w 0x171c380885d0e0a 0x16a42bf80350486 0x17c3d083a90ffa 0x6c607885d080a7) (w 0xb2414989bf1285 0x2a7c15b41d58636 0x7541a287f70f32 0x1ed413282131106))) (q (q (w 0x17c3d0824300a6 0x2dc01a83a90ffa 0x195c1ec831280a7 0x1ffc2ca87f3168a) (w 0x8f407388dd1052 0x1e842d481f50f6a 0xdc1d487fd00be 0x14e029875b006a)) (q (w 0x1f5c0eac1cd0eed 0x16a40fa87b5047a 0x1ff42bf805f0f42 0xd4c01a80370752) (w 0x6bc16441fb80a6 0x994109883f032a 0x1f5c0dc81d50f6a 0xcd40fd875b0486)))) (q (q (q (w 0xd401b805306a6 0x1e842d480b70636 0xea43fe857f00be 0x1fdc4c18220806b) (w 0x65409f814b02de 0xadc0f940538332 0x14c03188b90362 0x1bec38086790d7a)) (q (w 0x17c3d085a90b8e 0xea43fe82650afe 0xccc13c80b7006e 0x17c3d082c905a2) (w 0xea43fe821304ca 0x1fdc12182b6832b 0xd14441875b153e 0x84c0ca879903ea))) (q (q (w 0x1ff4132805f0f42 0x18c0d841958752 0xe20c9c1990326 0x52c55d805300c6) (w 0x1af456182790326 0x171c37d87010cf2 0x1e842d4875b0486 0xea43fe857f00be)) (q (w 0x6543fd81db04ca 0x24140fa80b7006a 0xe60ca87fb04ca 0x17b42ca826b0fe5) (w 0x1ffc55d85191052 0x217c106864d078a 0x8f42e3870110ba 0x16a42bf80390f6a)))))) (q (q (q (q (q (w 0x17c3d083a90ffa 0x8f413f839680a7 0x14c3bb40638f6a 0x9e445189e880a7) (w 0x1ffc3bb8ad7043a 0xdc07387f100c6 0x1c1441880530ff6 0xe43da823d0b8e)) (q (w 0x1ff42d4857f006a 0x17c3d081850752 0xe61388870806b 0xb22029c9cd0b9d) (w 0x2de14b8a9f0f32 0x10f44168aef08b9 0x90c51d41938b1e 0x2413d86f6832b))) (q (q (w 0x1bb441886fd0fea 0x8f42bf88810dea 0x132c07380098b26 0x1e8401a871d0f86) (w 0x666137875b00be 0xfcc2f482750ffd 0x27a414682f10fe6 0x1acc2518a69094a)) (q (w 0x275415586430d3e 0x1f0c1b2836f0eee 0x6643fd81850e3a 0x1bac43086c30c4e) (w 0x65437a88310fea 0x1724196826f0eb6 0x12043ef86ed0dfa 0x15fc2c980e70f9a)))) (q (q (q (w 0x17c3d0823d0b52 0xc4c3ff41af806a 0xbc43f983f30bd2 0x1acc53484a5051a) (w 0x275415586430d3e 0x6543fa871d0f86 0x16a42e4832d077a 0x1bf40d78777047a)) (q (w 0x1bb436188611062 0x1f7c31386eb0dea 0x1e840c287cd0902 0x164c2bf803500be) (w 0x39c0cc826f0eb6 0xaa41ff85fe835f 0x21f422b897f0aee 0x163c0a5849f0aae))) (q (q (w 0x191c2518a690fee 0x6542e4862f065a 0x1bf43fa89d50556 0x189c37a86ed1062) (w 0x1f0c3bb84830686 0x16a401a84b70e3a 0x17c3d0823d0afe 0x1fec137875b0b26)) (q (w 0x6c60d780e70332 0x189c0f9c4830eed 0x39c0d781b106d2 0x9bc3ad81990ff6) (w 0x164c2bf805f0f42 0x41613e81048333 0x1a7c53487ed0fed 0x4441df875b020a))))) (q (q (q (q (w 0x1c743e183690c4e 0x83437a883113aa 0xd0c37686fd0b92 0x6be11e85a90afe) (w 0x3fc3ad8adb0205 0x17bc48680090b1e 0x83438e87c30ff6 0xcb41de86f51062)) (q (w 0xd0c37686fd0b92 0x16a42bf84830b26 0x154a004c7a1047a 0x4a408d87ff15e2) (w 0xae41df827f0372 0x43407f869f056a 0x1f0c39d810313ae 0x8f410689d50e3a))) (q (q (w 0x12fc43b83bd0f42 0x20c425b87ed0fee 0xcb400481af0dea 0xd0c37686fd0b92) (w 0xd411e85a90afe 0x164c0cc87770906 0x17fa086c05f0f42 0x15dc4f4893f07ee)) (q (w 0x115c0cb884d10fa 0x1fdc2c7814b093e 0x65434f84a314d2 0x1d6c31387f50556) (w 0xcb400481af021a 0x20c437e89d50b92 0xd0c10686f50dda 0x1c743e187770906)))) (q (q (q (w 0x15fc2d48035096e 0x164c02f87a1047a 0x21dc09b40098332 0x14b420940098012) (w 0x1ddc10687c30ffe 0x27a449f88a2821b 0xffc157836f06ca 0x14642f683a307ee)) (q (w 0xd425b83c5021a 0x65e004805f0f42 0x13c0ab852308e5 0x109c1fd83ff05ee) (w 0x10f41a582eb066e 0x10c19b83e28333 0xe643f983fb1236 0x197c3ff83a30332))) (q (q (w 0x10f422e8777041a 0x1fec2f7858f0296 0x12dc3e187cd032e 0x1e842bf85c3006a) (w 0x20b20cbc00900be 0x21920ccc58f0296 0xda42a786270372 0x2aec08688890a32)) (q (w 0x1ddc24e857f041a 0x1d6c0cb81990bde 0xd425b805f0f42 0x16e44f441978012) (w 0x127449588fb0b76 0x2b6c16241af8a32 0x6bc3e681970ae2 0x17bc02f87a1021a))))))) (q (q (q (q (q (q (w 0xd425b87b50012 0xc741ef86308363 0x7741b7806f0aba 0x116415782a700ca) (w 0x6c441e892712fe 0x1e842f7810d0a32 0x170c01a84b700be 0x1ed40cb826f0012)) (q (w 0x263da81971406 0x250c10886270265 0x1ddc55d873b0b22 0x76c08e87ff0592) (w 0x220c1a285ef016e 0x9940fa82130eb6 0x17c3d0857f0012 0x12dc1a34009806a))) (q (q (w 0x1ff443c8271006a 0x12ac44a40098012 0x17e0a683dc806b 0x1ffc1ca87570fe5) (w 0x1a3c58c40658cae 0x1fcc10c84c1012e 0xe8c0f383950f9a 0x243c784c90302)) (q (w 0x270a037c5af0b02 0x1bc05bc7fd10f2 0x1fec03287f70012 0x9e4357406f8cae) (w 0x1c8c3f986890cba 0x1ddc1068145000e 0x2cea086c5810992 0x1ddc2c0820d1206)))) (q (q (q (w 0x1bc3da810d0216 0x1fdc004878f0cae 0x140c4b0406f8ff6 0x2e643fe87ff0c96) (w 0x2174363818111b6 0x1a1c344868b0dfa 0x41c1cd82b90fe6 0x8e42428581041e)) (q (w 0x65e32e87f28217 0x24645ad859504f2 0x5143918689042a 0x42c39d8777041a) (w 0x12142c080090f1e 0x4343fb410b8fee 0x8e413f824e821b 0x21e432582608363))) (q (q (w 0x1604391877683bb 0x6040ee87fc83cf 0x83c0d881e70e02 0x2554085810d0e76) (w 0x1fec004878f0f6a 0x42e03787f70b02 0x164005830105cd 0x71c0b6844b0a76)) (q (w 0x199c35d84c9028a 0x1c8c37a86ed0dba 0x12142c088db0017 0x182401a87d880b3) (w 0x1e3c02c87ff0c96 0x21e43fe87770012 0xb2c098873a806b 0x1c02086c2090422))))) (q (q (q (q (w 0x43401a8181117e 0x243c78777028a 0x2c2cf40358b02 0x1a6a005c4850b02) (w 0xa5c3ff410d816a 0x243c7803500b2 0x15b433c816283bb 0x2aac4c486fb005a)) (q (w 0x8fc56387fd0302 0x1442d7805f0eb6 0x1cec14b89430ffe 0x1f0c0e381dd0422) (w 0x1604004878f0e3a 0x42c01a8279090a 0x1ddc3fb87fb00de 0x195c1ca8196806b))) (q (q (w 0xbfc13c82e700bf 0x1af4086844b0baa 0xb42b684370872 0x1794380802f0056) (w 0x16a40c08aab1312 0x99c134875b0ffa 0x1604264871d0f86 0x71c0a28237090a)) (q (w 0x140c32585fc805f 0x60429982790ffa 0x1a2438086dd0d5e 0x8340d887230ffe) (w 0x1ddc0e3802f0f6a 0x243c784c9006a 0x1fec3fb84850b02 0x14cc0d28288805f)))) (q (q (q (w 0x1b6c080810916aa 0x1df410680030d0e 0x121426487210f0a 0x1d6c3da89550eee) (w 0x97412d82510ffa 0x243c7871d046e 0xbc3d087fb0fee 0xc1d28058806b)) (q (w 0x14cc28189230ffe 0x1ddc10687230dba 0x1e3c26487b512aa 0x1fdc24285810012) (w 0x1be01787a10ff6 0x1b40f281a70401 0xa2c1098a7f0596 0x1e84004803500de))) (q (q (w 0x4f412b402f805e 0x243fe88790b6e 0x1be0e38776806b 0xb1205bc009016d) (w 0x1b343bb410b8eae 0x25da0b1c6bb027b 0xe9c39d865d1696 0x1e3c2d181630e16)) (q (w 0xbcc3fb85930012 0x2dc1cc87f305fa 0xe643f9810b0ffe 0x1d6c48987a08217) (w 0xa0b1c27304ba 0x42e08587b5074e 0x1ffc1c683a307f5 0x1fcc17e82f30216)))))) (q (q (q (q (q (w 0x904415410b8732 0x104409d89e8832f 0x69e14e85b30b6a 0x1d3c16886df0f41) (w 0x6c610c80090f1e 0xb2c3ff8237089d 0x6c447380fb07fe 0xef410c8479086a)) (q (w 0x10c42178777028a 0x42c3e683690262 0x243c787f7005e 0xf5c3b9829c8363) (w 0x6c43fe887904d2 0x4c4218842f075e 0x42c3e683690a56 0x6a429041b1805e))) (q (q (w 0x774585848683bb 0x192c4f485170aa6 0x1ff443c83d70822 0xbe41ff8431075e) (w 0x1f341b4842f07f6 0xc3ff802f0216 0x79604f81b10f6a 0x172c38086bd0279)) (q (w 0xef40f2824709a6 0x1fdc004878f0862 0xbc08587cd06d2 0x17f209ec1b10f6a) (w 0x1df43fe864b127e 0x13c3ad851d0eee 0x3fc08f812f024a 0x1ed400187ff027a)))) (q (q (q (w 0x1fdc004878f0362 0x214209ec09f005e 0x83409c885704e6 0x9a445a4139855a) (w 0x4e43da821911ce 0xbc3fe88790c96 0x1fdc0a285e7027a 0x17a09cc0090f1e)) (q (w 0x215c10687b50532 0x22ea0d8c14509a6 0x1bd20f2c21904d2 0x70c2cf88570706) (w 0x7943da81e7841a 0x1ff443c81390c96 0x164c2c0804b0362 0x5142f3813d08f2))) (q (q (w 0x4e6004878f0fee 0x11e42c9858103cd 0x243c787f7028a 0x86413487168363) (w 0x21e432581b10f6a 0x179c09e802f0ffa 0x1ed447388d6827b 0x4f42698857041a)) (q (w 0x1e3c3fb8145005e 0x1a3459d413d8012 0x48c3da875b041a 0x13c09e80ff025a) (w 0x1604004878f0272 0x1ddc3fb84790b26 0x4e410a88ac8273 0x9a422787fc8273))))) (q (q (q (q (w 0x1e3c0a2811d046e 0x11e421a802f0012 0x27c00187b50fee 0x4e609c87ff0eee) (w 0x58c02285b30539 0x2a1c3fe887906b6 0x1bd437688310dfa 0x243c7820f0b3e)) (q (w 0x164c2c0802f0a56 0x4e439d87f708f2 0x91435887a0827b 0xff421741638472) (w 0x2da0f2c1210363 0x1e3c3fb81450f62 0x1cec3bb82110012 0x91c50640b78272))) (q (q (w 0x27a20f3c58109a6 0x1ff40fac3d107ae 0x6f407f83bd03ce 0xda41fd842f084e) (w 0x7ee1eb862883cf 0x4f43ff81e703d9 0x1fdc08587cd005e 0x70c09c873b0422)) (q (w 0x1e3c3bb80b70f6a 0x2de09c86570012 0x6bc083820b0f99 0x974208875b0f42) (w 0xa7413c83f704e6 0x1ffc3258849122e 0x1e3c15680b9003e 0x2dc017852b0012)))) (q (q (q (w 0x42e3fb88790ffa 0x9a432b852b034d 0x1ff443c810b0f6a 0x42e3bb809f005e) (w 0x27a43da82690275 0x16cc2da80030822 0x1f3209cc02f0c96 0x10440d7813d8732)) (q (w 0x245c1fd83f70fe6 0x9a43da80030ffe 0xbc2958139053a 0x42c43c87fd016e) (w 0x10440d787388273 0x245c1ca87f30802 0x4e43fe80b7005e 0x1ed4134811c8273))) (q (q (w 0x4e43ff81a78006 0x42c39d87fd005e 0x4e40d3864a8273 0x1ff4017810b0e76) (w 0x4e610887768217 0xb8c34f41a78e76 0x5c40cf844b075a 0x1af449780ed0baa)) (q (w 0x15b421b84390cf2 0x262437d87010e16 0x16a42c8889f0f0a 0x1d6c3d087ff04f2) (w 0x99c128898f059e 0x1440ef812d046e 0x2aec0a284c1023a 0x82409c873b0eee)))))))) (q (q (q (q (q (q (w 0x1604017871d0f86 0x1e3c08584d3016e 0xac209cc7f70012 0x263c3ff81718b22) (w 0x4740ef812d046e 0x1fdc004878f0982 0x4e408580b7005e 0x9543d0420b8432)) (q (w 0x87612582410eb6 0x10b2105cabb0415 0x250c1b389670266 0x2c540de860113d2) (w 0x1cec32b81ed07f6 0x195c1ff41bd8a32 0x6f4473829b0c02 0x82c05b802f0a32))) (q (q (w 0x8fe109821c837b 0x243c7802f0216 0xe9417681ec849f 0x93c158848b0f9a) (w 0x1cec0de87ff0b22 0x243c781390416 0x42c05b87f7005e 0x6f655d82b08273)) (q (w 0x82e12387f70b22 0x1bb43808ab10fbd 0x5140e187850f96 0x134c2c0849d0eee) (w 0x1ffc28c82470fee 0x4e43da80e70416 0x2dc004878f0216 0x1fca05bcabb005e)))) (q (q (q (w 0x19841cc8165120e 0x91c0a281c30f0a 0x39c05b87cd0eee 0x42c55d80090f1e) (w 0x2de3fb81390f6a 0xe6c58381e70fe5 0x1cec3bb81c30cae 0x39c10587ff016e)) (q (w 0xbc08581390f6a 0xbe004878f0fee 0x24dc26d84fd13d1 0xbc21e858f035e) (w 0x68400f40b793da 0x1f1405b87ff0c66 0x1e3c38e87c3055a 0x2de2bf802f0012))) (q (q (w 0x1d6c085c0891505 0x1bb437e858f14de 0x15fc3ff87770c66 0x2dd41b288408273) (w 0x115c09f87cd143e 0xbc24c858f087a 0xa3c3c5823083cf 0x40c49988e704a2)) (q (w 0xda431e854d0aae 0xef409c81e7106a 0x242e3895d096e 0x27c01784990b1e) (w 0x168c05b87b50afe 0x1bf437a86670ffe 0x8fc3bb86330dda 0x2dc3da80090f1e))))) (q (q (q (q (w 0x260445041398eee 0x79e28c88390932 0x79c26d886f13d1 0xbc21e858f126e) (w 0x75c10989788417 0x2c54288882500e2 0x20e428c820b05ee 0x126405b87b50272)) (q (w 0x287a05bc777005e 0x6bc450854d065e 0xbc21e84990b1e 0x2e400f41398a32) (w 0x6433b81e70ffe 0x2dc3fe84e7124a 0xbc2c787770422 0xce427486ca816f))) (q (q (w 0x6be21e849910a6 0x4b40d781ef167d 0x130408e8acb03be 0x8243bb820d0f6a) (w 0x1cec017858f0012 0x12dc34841e7816e 0x1ac3e68557092e 0x164404780a71616)) (q (w 0x235c0d787ff03de 0x1240ef812d0eee 0x130408e8acb0096 0x8740f384990b1e) (w 0x86401781490ffa 0x243c780b70e76 0x29e1fb891680d7 0x4e417b8b150a21)))) (q (q (q (w 0x2de01788390a32 0x1f1434884970eed 0x1f3425b84e70ffa 0x682096c7b50b22) (w 0x686326857f0f8a 0xcdc3bb835b003e 0x1f0c09688a1143e 0x163c004878f0e3a)) (q (w 0x79c017843d0932 0x2dc3ff806b0f6a 0x1c743e181a0816f 0xf82096c01f0f6a) (w 0x64529827307ce 0x7c09687fd06b6 0x1264004878f0eee 0x24dc03587b503ce))) (q (q (w 0x2dc017858f087a 0x14441bc893c803f 0xbc21e858f0272 0x1ac00f87fe80d7) (w 0x91c2d18182803f 0x1e3c25b84e70ffa 0x1ed400f802f0012 0xe644bb87f280d7)) (q (w 0x2de2d7840b07ca 0x4b635083cf0eb5 0x20c437e850f0b92 0x1bac37a86ed10c2) (w 0x168c34888bd09aa 0x6443fe857f048e 0x1ddc09b80b70f42 0x1f0c3e682f30902)))))) (q (q (q (w 0x165c004878f0e3a 0x1ed403580e7003e 0x1f0c09640b7805e 0x168c2bf85c90e3a) (w 0x1bf42878777048e 0x1bd437688611062 0x1a4445e84d50dd6 0x91c073801f0b2e)) (q (w 0x168c3da80090f1e 0xbc03581910ffa 0x17a096c01f03e6 0x1c41b481e10352) (w 0x17ac281854d0a9e 0x1e3c4f0868510c2 0x39c00f85970012 0xbc05b849f00d6))) (q (q (w 0x4b43d0827f0b5e 0x250a035c7770f6a 0x2640ff407186de 0x239c4ca89430133) (w 0x26205bc1d703be 0x1d0c2aa4099852a 0x13c1ca836f0aae 0x265448a87f30132)) (w 0x99816e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8855274919477799198785),(1,125352848924696),(2,83571407069208),(3,2292179706557659319130304175964188),(4,17181286484),(5,292188005152428552787182592041),(8,69824693149756),(9,120958829830301),(11,732891937394506636878170759173),(12,16980599013),(14,105563317510208),(15,140753662427220),(16,9740205143287027277828),(19,7379557918178389729428),(23,17181737044),(24,282134123470861307645582415694504289923210729742508038),(26,77378373745328265700016212),(27,7584161876),(28,9445881522748867313837),(29,66498447197157976588894356),(32,2535593388460319819828003992731673),(33,1153043565162668128),(34,139103926198368),(35,864760954490617897),(38,131953275011231),(39,11678236816),(41,2048686791958164108249118680416262),(43,4828252908898573475156243050080639426922512408),(44,314470925859565397735366828073),(47,12751478868),(49,943368343060837262532614225964),(50,106111328591956),(51,101165338640532),(53,1153054008643936340),(55,62128044515373),(56,1085482422114967648),(60,137455329886357),(70,12751003671),(74,1058449279075852442),(76,42540448193913860539778531178113196116),(77,517282370004028233821543111903002457481222),(78,118209178165392),(82,10805747849),(83,77380661420846271743967328),(85,1253512),(88,139100770787355),(91,1085473625417850983),(92,794649),(93,9298190421031528144920),(98,1333127616471171079),(101,633901773933556339514939736088),(102,59157542118930243018153574775885766676),(103,94568201232428),(113,621518745619383412578898387092),(115,5637677113),(117,1126034062630903910),(118,945881095376874730880709836831),(121,990894733969227804),(123,77076068498937015547666580),(129,990894183341555753),(130,96717644530287598717304863),(133,16376144029),(134,2150123604822501335320604474130436),(135,66798944243739154780069912),(136,96717644530287598515855377),(139,567043336936974926656343334953),(141,88521357631584),(142,1153054008711544985),(143,88521357598816),(144,106113677910112),(146,88521223381088),(148,88521223315552),(149,106113677893728),(151,88520954880096),(152,106113677860960),(153,106113677795424),(154,5940563246247708852321),(155,13423018068),(157,9335115463521987952736),(158,13422485588),(160,138552827412565),(161,1153042464845332513),(163,107598235323386772274356229),(164,1153060609002873025),(168,3991994022093162792976291258303359534369996806),(169,995415928602173542),(170,1324114368627269666),(171,11745419366),(172,8892375604549394178212),(177,633901773675301847707960188973),(180,89465565527763905669283876),(184,38388006927212794295549997),(192,14020088509751938736173),(195,1148552061170524370),(198,1711436583985127484),(199,96721112518171256150106141),(200,1153060608667328699),(201,1062975417147826278),(202,14020088509750462341149),(203,14020088509751603191853),(204,1062975419631116390),(206,120958829723805),(207,945881095376874730880709836847),(209,89464606297072073175277604),(211,10201235513),(213,14020088508100792393788),(216,9445701354019123093600),(221,96718234826097956214775833),(222,4624703864185845092718100714291245),(223,111225344855154133039439913),(224,5704581144),(226,742796666782169733297973993489),(231,96718234826097957221408785),(232,277313379838514095941922979846),(234,62128044646449),(238,1153061708111421615),(241,131954281685164),(242,9445701354021337686112),(244,63140865351073540466287914167396597766),(245,77380144844453266335596646),(246,14361985049),(249,7047274580),(250,1139539363417030740),(253,5192928284428313593660146128257108),(258,106113140965479),(259,9224227824150619799655),(270,633898145016018425664565125165),(275,77380661357792576413204582),(276,117658213851164),(277,95118024474708),(278,1153061708514156646),(305,1153060609002873019),(310,1085497817693896828),(322,96717644530285398955761693),(323,9039773894212406599853),(328,2535593385740199818702189362413597),(334,76473782561643820764364884),(343,77380144857966262831390878),(354,10201235529),(361,13134604257418583777347),(362,89464680070537568997154854),(363,9445881515598283235431),(367,309521886228262385869476298788),(371,29017319088586640263872516),(374,633898146307430164201439281248),(375,14020088513049668526157),(378,118210990497894),(379,14362935495),(380,14362927207),(381,126941380519149862096740397),(387,2854839789718993716570664372905574031773999128),(388,8560257638483816382566),(392,70126147114818682179338336),(394,9445881516151193395296),(395,1824016129241743426),(396,9445881504604979069080),(399,15705260236),(400,9335178527111715979421),(405,115457101795695841719967806),(416,139099832000596),(417,13872514558261170020393),(418,9445602263833815392416),(420,8117553795110544859232),(422,633902378359559156682473619631),(423,125906632155293),(424,1144045712361414830),(427,139098757693464),(430,107598678076773038303813667),(431,12396644407632368042000),(432,107598678072269438676475945),(434,132505178579040),(436,132505178546272),(437,114912455172192),(439,132505178087520),(440,131403519107230),(441,1139536614571597997),(445,114852565098911132447055941),(447,102762974757775526815367188),(452,14430052454),(453,77379886526972643801038944),(456,9445872513900345131165),(475,1144036915261628574),(476,1144052309028421790),(482,132506520494182),(484,9445818464106740031689),(488,139103053766752),(489,121510732996704),(491,139103053652064),(492,121509793472608),(493,139103053258848),(495,1135028616763637857),(496,995415378107793505),(499,137455329886427),(500,77380661285693744447389721),(501,96717644530288698296041497),(502,1139541012483276900),(506,122610245099616),(507,140202699612256),(508,125906632024148),(509,140202699579488),(511,140202699120736),(513,9445881521099398373520),(514,125352849186881),(515,1144036915530088606),(516,1157564759124344929),(518,9408979020804519182438),(519,2535588435190149173989778349555760),(522,1126006022332702890),(523,122610379268192),(524,141302211256416),(525,122610378874976),(527,109964048375872),(528,141302076940384),(529,121510061940832),(530,141302076547168),(531,1153043565163184224),(532,999920077515260000),(533,1153043565162791008),(534,9445732885816805687392),(535,1153043564357484640),(536,1153042464845856864),(541,62642445476903896706282706337916223544),(542,15369789542),(544,15772442726),(545,1134990127547465752),(549,13134568226422339960868),(559,633898146455031147735266369681),(560,1080995317913362535),(561,1099002568590901435),(562,108203214796077944535818278),(564,77379369991116979216572512),(565,1071984269831225446),(566,1071984269830963302),(567,76775645036654204500361318),(568,1071984267951915110),(569,1071980969417031782),(571,14429659199),(573,38387674926352966432956457),(584,20771540473458311757826051239336869920),(586,237708971094752496350132379657),(588,132506789388390),(589,128108474212454),(590,132506789159014),(592,128108407095399),(595,14362091604),(596,126941712560545388294848554),(599,16442687588),(600,8117553784117240504468),(601,10884146518071693852718),(608,106113140916326),(619,277332120513260106701752254508),(620,1153060609002873052),(632,1085497816955330644),(633,106115691192416),(639,9298240007368016109740),(643,13423345728),(647,14093884496543895527471),(648,1085497817693896788),(649,13503584176538450182190),(650,132507192090726),(652,140203907735654),(653,132507191599206),(655,140203773485158),(656,1153061708111528111),(658,1080995317913337959),(659,9445881521097653338208),(660,1144045712696524903),(664,138001662582937),(667,13577312605488510410769),(690,9999908892),(691,1148557009375502556),(693,1067479014090604588),(695,103916398542876),(701,8781695136259517259878),(716,137455329886423),(717,117655730970708),(722,1711436585059000412),(741,1711436585126035516),(745,139105066270805),(752,1153060608667254972),(754,2535603292889062637183731960750121),(759,1080989263283986516),(760,14020097521899197530172),(769,1148555358832549990),(771,141304359002208),(773,141304358903904),(774,633902378359559155580880552020),(775,141304358510688),(776,141304224686176),(778,141304224292960),(779,141303418986592),(780,12349350047),(782,1157564759123951713),(783,1157564758318645345),(784,1157563658807017569),(785,1751958535203815490),(786,1769950939722072068),(789,1806001730732261442),(790,9003069581441411424420),(791,1841997538375368710),(793,1693493106256977945),(794,3547417),(797,3252489),(798,72846340857886445178503264),(799,77380144830940816776732848),(800,106114550341728),(801,1805968741356404742),(802,138551887888469),(803,1837526928123854914),(804,1126004373065261213),(805,16980598910),(806,13872816304385415610409),(808,3547421),(809,778596043165852219338890329442923152799797190944161505286),(811,1245281),(812,1693417239149862968),(813,3252519),(814,14429962393),(817,3449129),(818,1720444885033271358),(819,3547433),(820,12953567398),(821,3285291),(823,3350827),(824,1144036911503073377),(825,17046683672),(826,3547437),(828,3383611),(829,1693459021531422804),(830,14757683522882790326300),(831,3350845),(832,14094388902452215595102),(833,8043699253277296517204),(838,1445720359357448248),(839,10805780625),(840,38388006990267040322256952),(841,14056905430107817541668),(842,12886147129),(843,1085495068914892973),(844,14020088511400132485149),(846,64986884103286065670234272),(847,262470491963644309505084358662),(848,517282369375147248391350043935178219560966),(852,139103389237435),(853,3449173),(854,1724984218923016276),(858,1126020316118089915),(859,940903345491570526069415706684),(861,3416421),(862,3449189),(863,3121509),(865,3383655),(866,125906632245421),(867,3481969),(868,120409141239980),(871,702630267856855124),(873,999917328266346598),(875,14361624601),(876,1153061709118423184),(880,14362935448),(881,9445732875370438467680),(882,1026926279699988517),(883,1103486374928408730),(884,869297544030847129),(887,1556633),(888,619036517499586982017573789780),(891,4237577169922017671575774603523470423056687110),(892,940942028866989159237881798692),(894,3416445),(895,309521885859327508242703425577),(899,140200283406486),(900,1148547113166618726),(903,134153372131481),(906,124828379849053817872900197),(908,1135037413527871660),(913,127243722668027108242333737),(914,9445872510600199241915),(915,1058449279075852437),(918,7933005281335430029449),(923,968384433756512352),(924,13422567508),(927,9445818439364708245664),(933,16980123812),(934,14020088508101261893661),(937,17114341529),(938,14020088508101597437981),(940,900821091282575513),(942,12885696576),(943,77380587593334282597826662),(944,117660629770304),(945,1697925786243924028),(947,1032479775680835256241600561188),(948,14020088511401206521916),(949,9445818455306016006240),(954,128657491853352),(961,14020088513050473963580),(962,126035128849273409461657641),(963,140200283406489),(966,101165808427144),(969,9445723872019474489440),(970,777463219196383572383053897757),(972,106114751766686),(975,314474553079782137536734232605),(979,111225787599528249327460393),(981,9408979022454189818076),(982,2535588436701712380475322606780464),(985,1053962173263904832),(995,70126036371254363692908628),(996,77380144655277889911455904),(1003,2535603292889062655211325952065584),(1005,309521885896220999688992956457),(1007,1693422187287740472),(1009,9445881488110492541100),(1010,309521886412783880249339772984),(1012,1080992568060772464),(1016,37783433377477285273632824),(1018,11806208973589243486237),(1024,1153060609606910145),(1029,309517654655852345188011106340),(1030,1031442525658071142),(1033,16979828889),(1035,77380661380295731948421222),(1036,131955757547605),(1039,107599010140684363212816420),(1041,584365431650461100515561529484),(1044,37783433399995283477594168),(1045,14020088509751603200059),(1046,9003074083389892231270),(1047,14020088509751603241019),(1048,3547457),(1049,3481957),(1050,9003074083390160969830),(1053,12349391001),(1055,584378427639960483573290868876),(1057,1603340847884836900),(1058,292188005152288929104106225696),(1059,14020088513048594620445),(1061,106115624018070),(1067,486445391383298084),(1069,13422731336),(1070,3449209),(1072,3383679),(1075,1085496717242605670),(1077,8781695138458540515430),(1078,3121521),(1082,134152767963289),(1083,1253479),(1084,16442687572),(1085,101715093749800),(1089,125907034898605),(1091,134153036562585),(1092,77380661380311125581176934),(1093,4259615215970149929737662445656066197924478982),(1094,2535603292888877971567018068181004),(1095,869283249037426790),(1096,101165875511440),(1097,106115691405456),(1098,1153061709118554305),(1099,9408979020804519690448),(1101,14020088509750529458235),(1102,292188911957334103418732937248),(1103,14020097521898190503981),(1104,9003074085041038983270),(1105,1153061708111528038),(1106,9445881522748867313884),(1107,1148519070318067814),(1111,1085496718383431782),(1115,106115422945430),(1118,1693423287269130296),(1119,127244054709420435014230052),(1120,1139548708125474840),(1121,633883637795520632512555835543),(1123,12752191647),(1126,9445872513899741094076),(1127,134153036308628),(1128,1157564199972110420),(1130,94905362591999278646181930),(1132,13872514558261773926441),(1133,1693423286665150520),(1134,4686036004056255135800),(1135,109961632456732),(1136,1139541013222342768),(1137,122060220809369),(1138,9445602261634255159440),(1139,132504104607902),(1140,1153060609606779073),(1142,37783433354957088113524792),(1144,1098981125026775188),(1146,128654404575399),(1147,118209849376921),(1148,9224241334949501943952),(1149,77380661420846273020133608),(1151,139100838887577),(1152,633898146455026638637543243872),(1154,1153054008711544992),(1157,118210252177561),(1163,9445881521099398430822),(1165,1148552060566462679),(1166,125906699264148),(1167,1126034062630862950),(1168,9482617351920086884393),(1169,140754603065531),(1172,106113677860966),(1174,134153371943060),(1175,14093884498194169839678),(1176,8117414171977224265876),(1179,9003096601389707141321),(1180,13872483031964870705193),(1181,968375085693083784),(1183,17114325136),(1184,125358687682645),(1185,12953575568),(1188,14094388902452215595070),(1191,1135028616763637789),(1192,38388006922709194668179501),(1193,71032841357924768882655372),(1194,1080969475228598321),(1196,1139536613565079654),(1197,9445602263833815416976),(1198,14020097521899197399100),(1200,9445881521099197046880),(1204,314474553411877577908600668216),(1205,77380587633871627180540000),(1206,1153061708514549950),(1207,1058450378654703789),(1208,1058450378587480221),(1209,828750302769520788),(1210,13872523564361517039657),(1213,14362542165),(1215,132503030833310),(1219,1148536115768270944),(1220,309521885896220999688657412137),(1221,9445818439364976771168),(1226,11678310503),(1228,314470925933212749247818432560),(1229,13577880060690827116592),(1232,8412679162495584509989),(1236,12433560423672857018372),(1237,14429659284),(1238,1157564199972012057),(1241,1153060609606779037),(1244,2576168112700828914875934930616368),(1245,314470926117855854010082746416),(1252,10201243688),(1253,115457101795695840444555323),(1255,14093884494345543311407),(1258,96716463916148333211934761),(1259,96716463916148333211803673),(1263,134153372139668),(1264,96718751334931471333171241),(1265,16912449561),(1266,96717644530288698228932637),(1268,128657491853396),(1269,16912679036),(1273,15680241428791619616816),(1275,732891939054749633958316810245),(1276,1153061705292939424),(1277,1245224),(1279,990894183341555836),(1283,106115556016156),(1284,2535603292889062664220725840674864),(1285,2576175539736601717350269737992240),(1287,111225344864159682825420845),(1292,96718751551107551981854752),(1295,73753182904656193365049544),(1297,15302631621),(1298,1098981125764915353),(1299,96718677547956825762431021),(1300,134153372016804),(1301,2576175539736601708340871392886832),(1302,14020520860264573075516),(1303,9371810785588751425694),(1305,14020088509751939129404),(1307,7708197100478817945883887130083396),(1309,14020088509750462349341),(1310,14020088509750865256508),(1311,314473646385435442613838135344),(1314,55615273738279747003916336),(1316,1148555360107765935),(1317,1693417238478389289),(1319,9445881521096176926904),(1320,9445872513899338367164),(1333,9408924951217557668016),(1336,7379526379786455924880),(1337,38388006967746293205270566),(1339,106115221536912),(1340,13208440776058035019814),(1342,13134644792563942072356),(1343,9445602263834016809136),(1345,134153371885716),(1348,139100973129882),(1349,125354325606428),(1353,37783433377474536360345636),(1356,106115422945446),(1359,140200081891487),(1360,14899929241),(1362,986392784616775837),(1365,309521885785355860172880551948),(1368,1711436585864364092),(1369,9445872513900344877244),(1373,15301681236),(1375,1139532208202743836),(1376,131956697071721),(1378,11806208975238779502617),(1380,16980123801),(1382,14020088508100255383581),(1383,125906632155284),(1385,134153036341401),(1387,96718234826099057001693225),(1398,881448370989410184924271812644),(1403,9335178527112722489501),(1404,77077470514503473460592724),(1409,139104127590618),(1411,1638425),(1412,7416419866284607570065),(1413,905319193217540233),(1416,16913301621),(1417,11806776430441095692320),(1421,106114550341785),(1422,77380144848956864553558161),(1423,89464679867871187450511396),(1432,1711437685778513980),(1433,11806208974138261184544),(1439,101165808427156),(1442,1761433),(1443,314470925933212749247818432553),(1446,1867893),(1450,96718677547956825762406441),(1453,96716463925153882460987421),(1457,13872483031964065398825),(1460,96718677692073663508447261),(1466,89463204128345290686365721),(1467,1818839),(1472,402938189067800919618494819228475361198084),(1474,107598678076772488548032553),(1475,38388006922709194668089380),(1476,2576175539736601690325920241811501),(1493,1139543212782600410)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478301 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12dc2a781b50cd1 0x4c439d82110d22 0xa4c16787770906 0x243c7821d0132) (w 0x179c2cb81490ffa 0x84c00f802f016e 0x264149805f00d6 0x1ac00f85e70426)) (q (w 0x18644734099805e 0x84c128890514fe 0x4c415e805e816f 0x4e61de842c825b) (w 0x19740c1c3990fe5 0x26424f81370f9a 0x265447b41a1805e 0x68414983990fe6))) (q (q (w 0x127c3e68213026e 0x7c017806b0132 0x2660eb899480d7 0x1ffc14b8669003e) (w 0x4d41b2413780d6 0x14444f4812d0aa6 0x14742908a490b76 0xb3c54f802f009e)) (q (w 0x4dc5358267052e 0x4b603587ff0426 0xb3c096805f0265 0x1ffc1098297026e) (w 0xfec0fd412d80d6 0x28b4216413787a2 0x18042ff85430b42 0x20c437e8b5504f2)))) (q (q (q (w 0x227437a86ed01fe 0x11d4123857f0fbe 0x159a0d0c1c3041a 0x1e3c0d087fd026e) (w 0x1ffc09687b50012 0xbc2c9877700d6 0x641c841a1803e 0x1ce20d7c58f09ce)) (q (w 0x6820f0c02f093e 0x1ac3ff81e107f6 0x17241de81028343 0x17fc32e85a10b7a) (w 0x20c437e8b5504f2 0x227437a86ed01fe 0x70c241820d1496 0x1ddc2bf82470b26))) (q (q (w 0x7c004878f0ffa 0x4b43da806b0ffe 0x156c2af879483c3 0x120c52583a302a2) (w 0x19e4361885d0eee 0x10cc4f286850d12 0x1d6c028850304f2 0x17ec2ff857d0f42)) (q (w 0x4dc0d780e70806 0x640b1856704c6 0x243c7871d03c2 0x1ffc09687b50b1e) (w 0xbc1bb838100d6 0x1cea09bc01f0b26 0x23ec2fc865d0172 0x4dc200851107f6))))) (q (q (q (q (w 0xbc0d0806b0ffe 0x1154197854c82a3 0x5442bb85f702c7 0x4dc200851113d2) (w 0x163c0d08377030e 0x4de03587ff005e 0x27a449b87cd0306 0x1ac3ff85b90b76)) (q (w 0x546017858f0aee 0x1cea0c3c27b0d3d 0x9e410082150736 0x265437a883116aa) (w 0x7c09b87f31496 0x1ed42bf80090f1e 0x23ec28e8777025a 0x39c03587ff02a2))) (q (q (w 0x7d20d0c12d0f6a 0x6843fe8567072a 0x1ffc01788fb0a2e 0x54409b87f300d6) (w 0x68424f813c8343 0x4f609b87f3005e 0x17fc12d86cf07ed 0x1bf415087e30b96)) (q (w 0x1f7c2d486ed0f42 0x166c03587ff11da 0x12dc0a8801f026e 0x243c782470a22) (w 0xbc09e84e70ffa 0x7c0f9812d0f6a 0x7e09687b501ce 0x221a035c58f0215)))) (q (q (q (w 0x15fc2f2410b8b1e 0x42a096c5a90482 0xf544d9413784d2 0x1a2c20789f2827b) (w 0x1ffc451827916aa 0x71c106824711ba 0x1e3c26687770926 0x15fc00f87fb0012)) (q (w 0x2ae01180aa82a3 0xd643e681a18982 0x1ed438787a1025a 0xbc2c7865702a2) (w 0x1ddc24980090f1e 0xf820a8c01f0ff6 0x13842ed85dd04e6 0xc740a887fd0032))) (q (q (w 0x546017858f0636 0x2564237891b13d1 0x1fcc3e682f50936 0x10f42c783950746) (w 0x5460a8801f005e 0x229a0d7c06b005d 0x1ffc10a808b1612 0x91c05c88dd0e76)) (q (w 0x124c0d787b5041a 0x1ff41d187cd099a 0x7c3fd877702a2 0x14ca0f0c0090f1e) (w 0x1c0c36383950f8e 0x126c0f0875b0eaa 0x1ff426683a30f9a 0x1ddc0e3849302a2)))))) (q (q (q (q (q (w 0x7c3fd80090f1e 0x1cea0a8c02f087a 0x23643da82110342 0x1fcc2ca84930686) (w 0x78621e849b10d6 0x1b541af803f0a25 0x17c431183170d46 0x1bf451d8a33159a)) (q (w 0x14cc28181e10dda 0x71c17e87c30f4e 0x786125857f0926 0x1ed41048251149d) (w 0x23643d085a10ffe 0x171c55885f10686 0x1b7437e885d0302 0x15fc12581e10db6))) (q (q (w 0x54401780090f1e 0x78600f87fb0926 0x8443da81370e75 0x27a209bc209041a) (w 0x79e17a891b0e12 0x236c2ca87ff0fe6 0x229a0f7c4930b3e 0xe6c39d82150156)) (q (w 0x10f42c781e70fe6 0x2ae01789590936 0x6427082270bb9 0x2ae05587fc83cf) (w 0xc1c4dc839b0f8d 0x1ed412e87a104fe 0x10f42c788e90bbe 0x1e3c0e3849b02a2)))) (q (q (q (w 0x7c3fd84930012 0x7ce01789590032 0x1ed432983890fe5 0x20b43d08269027e) (w 0x27a427081910bba 0x2ac3ff81f307a2 0x1f0c0f785590ab6 0x163c004878f0e3a)) (q (w 0x124c24d8151087a 0x256400c801f0ff6 0x1d6c0f087fd026e 0x27843da40ab805e) (w 0x6442ee87a104d2 0x642c780090f1e 0x1e820f7c02f026e 0x177c3da825d13c2))) (q (q (w 0x13844f483d111d2 0x163c004878f03de 0x7ce01781370032 0x7cc3ff81e70c19) (w 0x20c436385330a06 0x256405586f50de6 0x163c0f087fd0032 0x71c3ad8151005e)) (q (w 0x1fec24980090f1e 0x53c40640ab803e 0x198c1cd81650fe6 0x7bc13f8689060e) (w 0x27a43da81e70ffe 0x17743d083d104d2 0x6409b81910bb6 0x20d441687fd027e))))) (q (q (q (q (w 0x163c05584b7099a 0x71c017849b02a2 0x1fec24980090f1e 0x60a055c777003e) (w 0xb1405587cd168a 0x26ca055c0ab0f9a 0x4de0648019157e 0x1ddc1bb80070fe5)) (q (w 0x28940fb87a1027e 0x163c3da82150afa 0x1e3c26680c9087a 0x42a003c08b0ff6) (w 0x1c13381658432 0x241d3873b000f 0x2ac09b87fd003e 0xfa20c1c02f02a2))) (q (q (w 0x1ff4003873b0256 0x7c0558151026e 0x28220f0c009005e 0x1042b085950f8e) (w 0x1ed44aa82470eee 0x1f0c003873b03c2 0x1e3c26680c9087a 0x15fc00f87fb0012)) (q (w 0x54405581370ffa 0xbc0c187cd0936 0x106094804e800f 0x7c3fd8037000d) (w 0xde01b87fa800f 0x1ed4123820d11b9 0x1fec3c784cd00d6 0x2ac09b87fd006e)))) (q (q (q (w 0x24017801f02a2 0x1c3ff87770307 0x1ed408b8776800f 0x45e1fc87a100d6) (w 0x20c43bb81431665 0x1f5c2e383530e0a 0x13343da8955048e 0x1ff42bf87fb0f1e)) (q (w 0x45c00385a1006e 0x7c0a880ab026e 0x1ffa01bc009005e 0x1ddc08185bd0306) (w 0x1c01b812b0a62 0xbc0a880ab022e 0x1ffc12889f8800f 0x15fc003847d1456))) (q (q (w 0x7c3fd81c7099a 0x10c201bc0090f1e 0xdc3d0812d06a6 0x1e3c0d7875b0496) (w 0x1fec003847d0012 0x94416b4037803e 0x28ac2d487ff0f42 0x1d6c108824b1052)) (q (w 0xdc098812b0e76 0x1334003859308fa 0x7c3fd81c70afe 0x19201bc0090f1e) (w 0x133423e82411456 0x195a032c1c70afe 0x163c03287a10e1e 0x7c3fd8007005e))))))) (q (q (q (q (q (q (w 0x1d6a032c0090f1e 0x1bb437e874d07f2 0x1c3c39d82110b3e 0x2ae1de857f0b1e) (w 0x1ffc10887530e75 0x16a41208a2b1052 0x19401b80ab0f42 0x164c23e802f038e)) (q (w 0x243c784cd000e 0x1ddc2bf801f0ff6 0x1c2308894806f 0x9a42ee84e1003e) (w 0x1ff401780190b1e 0x26ec3ff4065806e 0x1c23e81b900ca 0x642c785dd096e))) (q (q (w 0x9e400f87fb005e 0x1ff413480350f42 0x1bc51f4065806e 0x1e8413c87ff0b5e) (w 0x4d40258525112a 0xd403282d101e2 0x1c23e80090f1e 0x59400f87fb096e)) (q (w 0x7d455989e9027a 0x163c13485dd09c2 0xdc3fe801911d2 0x13409a4035805e) (w 0xd416482cb00da 0x4f400f81f50012 0x2acc2ee84e113d2 0x59400c88e90b1e)))) (q (q (q (w 0xbc01b87fd04d2 0xe940fa40358426 0x266c2fd403789c2 0x1fcc34583fb0d8e) (w 0x2e4083839b0572 0x1e844cc87ff08fa 0x25543da87fb000e 0x13600f8009006a)) (q (w 0x432032c877000d 0x9e4110822302e6 0x19e43318527002e 0x1a242ad855f0fe6) (w 0x133c44e839b0d0a 0x13408381bb097a 0x2e43ff81370eb6 0x1f0c3d082391332))) (q (q (w 0x164c23e878f0e3a 0x1fec0048955000e 0x83c0178019003e 0xd43da80650e76) (w 0xdc2ef40178eee 0x1cec00b825d0322 0xbc2c7801900ca 0x20c40188a26802f)) (q (w 0xbe2bf87df0dea 0x255400b87fd01ce 0x11f42c980350f6a 0x1e3c00f87fb000e) (w 0x1e38e87c30012 0x20cc22582e70a75 0xd3c3d040098d8e 0x91c11e875b0f1e))))) (q (q (q (q (w 0x1a3c44840178492 0x1cfa018c93b012e 0xdfc0a340358c2e 0x13a01bc08305ca) (w 0x14d2026c8f90186 0x86c08140658a26 0x185c09882ce80db 0x20e309814880df)) (q (w 0xa055c3690a99 0xa061c09f0d8a 0x3dc32440f18b16 0x3de2de825f010a) (w 0x45e1eb83d10fd1 0x4d62938043127d 0xe842e980190005 0x4bc08f804e826f))) (q (q (w 0x4f63b58942823f 0x2b20a1c36f0861 0x15a411240ad825e 0x1a3415a4147843e) (w 0x2a402488908293 0x54610a8093010e 0x23c033c21500cd 0x60e10a887482e7)) (q (w 0x19e047808700cd 0x6cc0278b0b0159 0x110425a40ad83fa 0x185c32082ce8323) (w 0x6ce2ec8226835f 0x2b20adc15b0a65 0x78648588f702a2 0xe4c1cf87910f12)))) (q (q (q (w 0x33e1ce80cf042a 0x1e3a0f3c2a1040d 0x182c40b40cf819e 0x7ce46388e683df) (w 0x13a0fac12111cd 0x230c16440ef81de 0xb2c0fa82c883f7 0x2c2c49d41f58c2e)) (q (w 0x6452842079636 0x8761b4842e8417 0x178207ac0f50ce1 0xe84001421f8c2a) (w 0x89e3058314844b 0x10211fc5b31199 0xf6c57b40418236 0x43406a42418032))) (q (q (w 0x93e28c88fa81ab 0xc220cbc4d3032d 0x112c42182db093a 0x94c143425586d2) (w 0x9860ed80ce84af 0x212c01880231285 0x10ba131c097042e 0x1334299426b823e)) (q (w 0x9ce249874d10da 0x1fca13ac1c71711 0x33a13dc73d0742 0xe843a042878d2e) (w 0x7a637e81e88513 0x1e4a0ccc199019d 0x77c2a8428d86d2 0xa341d7842e851f)))))) (q (q (q (q (q (w 0xb3214ac3690c7a 0x2aea0edc1db04a6 0x195408a4253844a 0xfec09a41158c86) (w 0x9ae1b4826a826b 0xaae1b68023061d 0x33a158c24b0f09 0x9c406742b789d6)) (q (w 0x143c140843a857b 0x1bac430857f0b46 0xb5e39182fa8503 0x164c2ca83890e79) (w 0x1cd41cf873a85b7 0x1cd216dc2db05c7 0x52c06742e5873e 0x58e274816285d7))) (q (q (w 0x25ec18c82270089 0x181c1cf873506d2 0xbc62f3873b0e92 0x11446084dd1001) (w 0x14398861107ae 0x32a179c2f10e92 0x18f2065c8e904d2 0x32a17dc369093a)) (q (w 0x1d24002873105e6 0x112065c61105e2 0x1b62105c20b047e 0x143a480438086) (w 0x14398423f8e62 0x181c30a874905e3 0x4cc3cc895a85e7 0x84c0a683450242)))) (q (q (q (w 0x1cc4134820b0e96 0x25aa105c2f3000a 0x163401c827109ca 0xbcc105864b0e92) (w 0xfec1c9873c8073 0x11439d84ab0bf6 0x1d242c685dd0bbe 0xc06179820b0c96)) (q (w 0x9a432585d9047d 0x1d241fd82f30602 0x19640d9423f8416 0x1cf411f85db008a) (w 0x1d242c685830726 0x1a2442e820b0c96 0x1cc40e482370566 0x33c179830104d2))) (q (q (w 0x1cec06587450072 0xc0413482790d2a 0x32e1fb831e8073 0xe4293897b0e75) (w 0xbcc105864b0e92 0x2e0211fc6570073 0x71c507430182aa 0xd7c31786a6860f)) (q (w 0xda424f85568613 0xd601a80ce861f 0x1ffa189c1310432 0xc5630388d10a12) (w 0x1efc3a8824b12b9 0x3ce07980ce8633 0x33a195c5ab0655 0x16cc08b417982f2))))) (q (q (q (q (w 0x1fea197c5dd0bc2 0x114c1f343338742 0xccc43b8744866b 0xcee1ea84b08673) (w 0x45c25589611031 0x4dc2c6832f0bbe 0xcbe3038ac90f76 0x4dc2ec81351031)) (q (w 0x2b243dd832f0c0e 0x22940d98116826b 0x181c1978271026a 0x64c4a941358b1a) (w 0x9143d480cf0296 0x45c1ed87650476 0x1fec09b858d0bc6 0x22c19d4117846e))) (q (q (w 0x238412280010eca 0x8dc08b856b09ea 0x4d440e82250022 0x1d143fd8ac90f76) (w 0x619c85c30666 0x1f4c402821503c1 0x1d141ce839f0726 0x7ea08bc7fb0666)) (q (w 0xa2c54c88b704a2 0x52e13280ce826b 0x33a0c9c26f019d 0x76406741b384be) (w 0x78612c80ce83b3 0x9da12cc4df019d 0x208c067425f830a 0x9be27c80ce84cb)))) (q (q (q (w 0x33a138c4f7019d 0x6140bf4277907e 0x5360c2814c82ff 0x33a197c1850a01) (w 0x5ec067433989ca 0xf60c2803c82f7 0x33a0e9c1d3019d 0x624067418b8316)) (q (w 0xce01980ce8313 0x33a19dc8f1019d 0x25bc067434792e2 0xd4e4bf80ce8697) (w 0x33a1acc6e9019d 0x1a0c067435b8f32 0xd9e0c289a086c7 0x33a1bfc69d019d))) (q (q (w 0x61447a43819106 0xe3651480ce8707 0x78a1c8c1850d91 0x247406741e3830a) (w 0xe6e56780ce872f 0x33a1d4c6c5019d 0x1bc4067437386e6 0x25604a80ce875b)) (q (w 0x1b921dfc62d019d 0x61401d43cf830a 0xf560c286b68077 0x1c621eec727019d) (w 0x95c06743e1830a 0x38e07180ce84af 0x33a1f1c18509fd 0xd1406743c5878a)))))))) (q (q (q (q (q (q (q (w 0x6160c28954868b 0x33a061c0c3019d 0x3dc067422b8456 0xfa627880ce81ef) (w 0x33a157c2af019d 0x4c06743418682 0xd3e1a780ce8027 0x33a120c241019d)) (q (w 0x53443a40cf83b6 0x16140e6849083b7 0xa2614487f687e7 0x36405e835304c9) (w 0x1f3204ac095068e 0x47206cc7350742 0x16d4474426584a2 0x224c09987c886a7))) (q (q (w 0xff61b2863e87f3 0x33a200c2471665 0x24a41ac40cf8516 0x1e0c35f8aec8807) (w 0x1e12205c585098a 0x5343a5440f848e 0x21dc1d087288823 0xa3630b828c8827)) (q (w 0x936126867f0c8d 0x277a20ec2150f19 0x1e621e801900f2 0x8a4209838911bd) (w 0xd6609883588453 0x1c628180710aa5 0x44c01f85130a6d 0xc5c07486550daa)))) (q (q (q (w 0x289c15c839d0c56 0x7240c681ab1466 0x3a62668583048e 0x44651e81110d3d) (w 0xba089c2290eb5 0xbe2c9847d0392 0x16f4119807b03cd 0x19941d584d680f7)) (q (w 0x15fc2f885a30bd6 0x65e2c08196831b 0x6ae30b83f903e9 0x226a0f3c2431055) (w 0x12cc0aa42298486 0xb540d1836106ba 0x1bd437686670d76 0x44a0aac4c9028a))) (q (q (w 0xe8433941a39506 0x4ac08942d58ffe 0x227402b86f48257 0x49408943ab9272) (w 0x104e396803087f3 0x32a18bc3170cd9 0x93c48b875f09da 0x8941ce82d506d2)) (q (w 0x32e3b7801f0ee2 0x1dbc0658137003d 0x29e05382d48197 0x32a09bc36903dd) (w 0x11d415684450c22 0x12143bf848b08f2 0x7be22282528197 0x25b4197833d0861))))) (q (q (q (q (w 0xae451380ff04f2 0x93e3058781048e 0x4bc1558a230861 0x93c1048695114e) (w 0x6e40cb87051062 0x8b444481370eda 0x1e040f782d50c16 0x1dfc3b883690196)) (q (w 0x11d4242848b08f2 0x1a52065c2ad088a 0xb5209bc2ad00ce 0x239c03741978e0e) (w 0xe4c39b877880df 0x7020f7c39f0ee2 0x1a7a0e0c7770742 0x15cc1a6422d8212))) (q (q (w 0x105c1b787ab009e 0xffc26e85b10c22 0x94e2c687aa849f 0x248c0bf42ab89ba) (w 0x93c2a981dd055e 0xffc308851709ba 0x1284511830a855f 0x103425a82f9087e)) (q (w 0x13c03482ab055e 0x93c44b855303ba 0x145c113861107fe 0x145c2fd85b109ba) (w 0x10a034c5b10c22 0x184418f83f707a2 0x13b4021c0690b62 0x10c1eb825280d3)))) (q (q (q (w 0x4ec18f404380d2 0x5a2034cbab04d2 0x16cc400413b829e 0x1a6308806909ba) (w 0x5a623c84830ef5 0x7763dc82250fed 0x10c16a8225083d 0x89e0348611000e)) (q (w 0x23dc05281b10159 0x8544d5890b0062 0xe43b083690c22 0x8540ed40318742) (w 0x1c1128030814b 0x1a402182d50c22 0xe841054031844e 0x441c987b7168a))) (q (q (w 0x1a402182d5000e 0x162c00c85dd046e 0xc601884e70c22 0x804101815701dd) (w 0x109c1fa876080d3 0xf441cf87af06d2 0xc00380310c22 0xf4402182d509b2)) (q (w 0x1a021c0310c22 0x10e02186110742 0x16d430883d111d1 0x7b2018c0430062) (w 0xfd421540ad8742 0x5dc05a831681df 0x27aa05ac2210446 0x12143f241b187b6)))))) (q (q (q (q (q (w 0x82e0ab846c8403 0x44a0d5c2510355 0x163c1e28ad3048a 0x440028117046e) (w 0x120c15680470742 0xb52023c2d50926 0x123402382ad03ba 0x200c1c78aba808f)) (q (w 0x86424b87d10826 0x11c24687b90e82 0xbb44a04221874a 0x1ee411086171576) (w 0x125c02387d1101e 0x886249848d0906 0x163c49b8295063d 0x185c1b481eb087a))) (q (q (w 0x89e1d983e68447 0x88c18f80b70206 0xbec21e858f126e 0x2de30b836903d6) (w 0x10c4012815308bd 0x185c17a8311061a 0x15f2012c36905f6 0x2da111c3b70772)) (q (w 0x45c110848308ea 0xe4c00f40b78926 0x136c18f424f8c2e 0x11a214aca1f04a7) (w 0x2284473863d066e 0x185c27483fd06ca 0x3be30b80ee8557 0x3bc09883a10e69)))) (q (q (q (w 0x1f3c1558295044e 0x185c00f80b7049e 0x120c21e858f092e 0x884249811708ea) (w 0x2de1ce87cc803f 0x6b42a8830508e1 0xdb414740ef83ae 0x5fc128804c835b)) (q (w 0x14540d684b501de 0x248416081f2809b 0x22bc18281eb0aa2 0xc7c28a804d0b7e) (w 0x163c49b82871142 0x20c1ef8253087a 0x13621e858f126e 0x45c041839d0ff9))) (q (q (w 0xafc42540838926 0x1cec0b280ef811e 0x8a4380885d0c66 0x118c08987a1078e) (w 0xde41ce800700d6 0x2dc02680830afe 0x11d42c78117003e 0x88421e8493092e)) (q (w 0xc443b0401f8906 0x1c0442e86330e62 0x160c08983cb0632 0x10c3de843d050e) (w 0xd241118428809b 0x10f42c78311024a 0x1ae02683d306d2 0xe0c13c894908d9))))) (q (q (q (q (w 0x17040608235154a 0x20e2d1843d0b22 0x40c020851b0415 0x10412d80828083) (w 0x1cc431986eb10c2 0x1ef402683d300d6 0xa1c3da82d50086 0x10f42c789370f66)) (q (w 0x1063dd87b5073a 0x1eec02088670ec1 0x11d400f87af0f6a 0x124c2418497008e) (w 0x9b440d401f8442 0xdb458e404187da 0x84c30b898a8087 0x1361fa842e808f))) (q (q (w 0x250c15d836f0aad 0x20e30b82ec80d7 0x8e011812f015d 0x289a057c0e50225) (w 0x2de0e1840f0d0e 0xb52060c3a10fed 0x6cc49840e587f6 0x182c16a412f8f42)) (q (w 0x27a413c86b482ff 0x17240ac8577031a 0x127c1758457077e 0x45c222858f002e) (w 0x1bac430857f0f86 0x16442d186ed0dfa 0x4c04d415983c2 0x20c43e1871d077a)))) (q (q (q (w 0xb5437686fd0dea 0xf6404a831e8137 0x2560f0801307a6 0x44c124809b0b91) (w 0x5643fb8003012a 0x168c37686fd0afe 0x1ff4003860b05aa 0x19ec58381170062)) (q (w 0x182c16a80310ffa 0x2561568117000e 0x25400282150185 0x45c003860b05aa) (w 0x9241de80f2812b 0x15ea04dc5c70b8a 0x2c1c056847907ea 0x26c380885d0fbe))) (q (q (w 0xfa43fb8003041e 0x12dc29e8547056e 0x1ff42d1857f012a 0x182c16a85910062) (w 0x18a04ac117000e 0xadc4178003041e 0x26e2bf82ad096e 0xc22286ad0319)) (q (w 0x14ac13f85910f86 0x17242f385c30c36 0x1e842d7823d00c6 0x30e15680070afe) (w 0x66c2a88351050d 0x2c1c23a81d106d2 0x1f7c32681b900ba 0x21744eb8ac5056a))))))) (q (q (q (q (q (q (w 0x634388870d1062 0x16443e1871d088a 0x186c295861d04fe 0x8f403185c90bce) (w 0x1c2bf87a10b5e 0x170c07380c3055a 0x40c07f814880bb 0x1743fb8777091a)) (q (w 0x17241de80c3013e 0x15fc11e80e700c6 0x9fc2d78591055a 0x734468405d8f42) (w 0x18e1078ac507d6 0x3ce3fe89ad000d 0x27fc3fb80ff1089 0x73430f81b10482))) (q (q (w 0x8e408980f30a56 0x179c15680070476 0x1ff43d0827f0b22 0x15ea079c20f013e) (w 0xe9405683150936 0xf942818b4d10b6 0x272c2f5859f074e 0x1a14344886110ba)) (q (w 0x1c00f80f300c6 0x9fc2d785910bce 0x1ddc10787fd0f42 0xc7a079c21b00c7) (w 0xe6442d883507ce 0x10f400c8aa10fe6 0x1c17985d7096a 0xc21e801901e2)))) (q (q (q (w 0x85408540f187ca 0x157c46a816f01e2 0x272c2f589750a06 0x1a2433c886110ba) (w 0x7345a382b30d0a 0xbcc0018777041a 0x1ff42c888d101e6 0x3c6003827f0b5e)) (q (w 0x1fcc02f8a2f11ed 0x3c410a8151072a 0x14156821b0bce 0x12031c21b00c6) (w 0x18c11c80f30456 0x1fc07a838680c7 0x1fcc043809106ee 0xc42f383950cae))) (q (q (w 0xf6c01d40918ffa 0xd3c1908089017e 0x13a01dc25d0b6e 0x5b400a8073053e) (w 0x5f45ad86890cc6 0x16dc544823504f2 0x1f4354401584ba 0x8340fc813f002a)) (q (w 0x1ff412e85e7003e 0x560e680630f42 0x21c01c8b770159 0x108421f803d002a) (w 0x1141eb8419084a 0x78c1c88b030bc6 0x45c12e858b0b6e 0x24430f803b0226))))) (q (q (q (q (w 0x1e8400382ad0bce 0x11200ac7fd00c6 0x541b9839b07ba 0x1ff403187a104ba) (w 0xab42f380910c3e 0xc9c2254015800e 0x7344d6403b8646 0x1ff400380150006)) (q (w 0x1f600a8404807b 0x41c42280b101a1 0x7e404080890226 0xc94194803b027e) (w 0x9742c884c70a76 0x5ac04680a28077 0x286413c8283092a 0x2240898107108a))) (q (q (w 0x18d441881f90102 0x1f414e803b0cce 0x21e401e85b704ba 0x1bb435d86f30d8e) (w 0x2d342cf86f50ca2 0x543fb80030b22 0x1e8410685e7003e 0x1132046c7fd00c6)) (q (w 0x6c173835f1352 0x23409f8b7502da 0x199c4fb87c30e3a 0x97403e829d0076) (w 0x1b1c43c803d0b6e 0x194437686bb0de6 0x16445a6859f0dea 0x7c00a87f70006)))) (q (q (q (w 0x18c3d0820d0bce 0x5ec0c8401b8ffa 0x140c18a85e3008a 0x6c29d8539096e) (w 0xf403e829d00b2 0x1b1c003887904ba 0x1fdc5a6859f0de6 0x179c106801f002a)) (q (w 0x18c3d085b70b22 0x1a00ac7770ffa 0x179c156852b0c36 0x8b200dc0150b86) (w 0x289426181131476 0x1e842c782150752 0xacc44e827f0506 0x1f0c14080050e3a))) (q (q (w 0x172419686f51062 0x15fc3ef86ed0dfa 0x164400a85a31052 0xf60e187768077) (w 0x2a941d680e313d1 0x1161a381b3010a 0x11408983c70129 0xf4061818d04f2)) (q (w 0x1bf42e483bd0076 0x1f7c37586ed10c2 0x168c2bf85910f86 0x6c08b8445002a) (w 0x1dda00dc0e7000a 0x6e2f3801b003e 0x14ac30e809500b9 0x170c2f380070c36)))))) (q (q (q (q (q (w 0x1e8201dc2ad002a 0x278407f8113033a 0xcb401d8b330d42 0x1bf425b85c9077a) (w 0x1bb414088291062 0x1ddc319801f0dea 0x16442f387c30e3a 0x6c10785a30afe)) (q (w 0x6f200dc015002e 0x1fdc1078591048e 0xe00a801b0006 0x25401d809b0f41) (w 0x187430d852b0006 0x179c00a85c3000e 0xe943054003855a 0x56003800305aa))) (q (q (w 0xc00dc2a105a9 0x4e1ec8012803f 0x227434386fd0ed1 0x41c3bb81cd0376) (w 0x83c2c081130492 0xd8a01dc117090a 0x8c401d8aa50026 0xb542de81e1003e)) (q (w 0x1c15686210006 0x75429d40138b86 0x180c04e805105ce 0x1b4c00683850af2) (w 0x112422382f507f6 0x2c1c05686bd0d8e 0x1c043818563074e 0x8f441782010fe2)))) (q (q (q (w 0x121400987a10b52 0x5408b85ef0c42 0xb5415685c3000e 0x83c3fb85810006) (w 0x1c1d28606801b 0x4e3fe800305aa 0x4a00ac605000d 0x414088400d801a)) (q (w 0x8f426884bf13aa 0x1ff407b87a1105e 0x1bf400386050c16 0x292c37a86ed1062) (w 0xc16a87c30e3a 0x1fdc2c0800d0e76 0x2cfa009c777041a 0x22c10a88a70246))) (q (q (w 0x1cec009800305aa 0x9e402f4013801a 0x1f7a00fc83116d2 0x7c37a87050d32) (w 0x1c302860b0ffa 0xc16a80130226 0x4e3bb820d1576 0x20c43f9847715ad)) (q (w 0x20bc10087050b2a 0x7e10685810b52 0x85400f87870f41 0xb543fe85ef0492) (w 0x1fdc006873b0006 0xd0400981170eee 0x7a01dc00d0e76 0x494087812f047a))))) (q (q (q (q (w 0x17bc003808b0c42 0xec08983570ffa 0x1cec3bb8013022e 0x363fb82ad001a) (w 0x195c14288130225 0x1f6c00387fd0c0e 0x55449c85610ac6 0xb5c0a2868910ae)) (q (w 0xc16a820d0e46 0x13240e484850b02 0x4e3bb800d0fee 0x56001801505a9) (w 0x9e4003805f0c15 0x83400a87fd016e 0x4c08b87771576 0x343fb800305aa))) (q (q (w 0x17d437782c4801b 0x4e00182d5000e 0x199c3bb820d163d 0x20bc0c2813f0e0a) (w 0x12dc138845b029e 0x126c41a82e908da 0x182c08b80130f9a 0x27a43d08571087a)) (q (w 0x1ff42bf85b90b76 0x1c2f9800d0032 0xc16a82ad0b7a 0x188449b87388027) (w 0x16ec00389e90026 0xab42b880190b72 0x3421e800305aa 0x1cec4c387f28027)))) (q (q (q (w 0xc16a83a70732 0x3200ac7390f9a 0x5417b801301d6 0x182c1ca8af8802b) (w 0x3400182d50a56 0x66200fc007002a 0x16a42e38181096e 0x165446c87768077)) (q (w 0x15f41bb87f2807b 0xec380885d007a 0x39c009857f002e 0x1e84006843d002a) (w 0x129a00ac01f022e 0x543fe860701d6 0x4c006800305aa 0x16640f64015800e))) (q (q (w 0x5415086ef0e76 0x3421e800305aa 0x4e006858f0026 0xbc0c98089072d) (w 0x4c08b871d0f86 0x1fd40c34015801a 0x44c0ca86f7039e 0x1bb441886fd002a)) (q (w 0x167c25d84cb0dea 0x164c3e1871d11da 0x15fc009811708fa 0x1e842d4800d002e) (w 0x182c30387fd01ce 0x3600182d5000e 0xbc0f082a100f5 0x181c08b87fd01ce))))))))) (q (q (q (q (q (q (q (q (w 0x1f0c38e80070c16 0x34009800305aa 0x2e443b873a8007 0x2272001c0130006) (w 0x362c984830386 0x80a009c61506a5 0x56109866903f6 0x34c06b802d0219)) (q (w 0x7e1fb82d4802f 0x2017c2e10611 0xc3da40018062 0xf600880028077) (w 0x102022c2250005 0xf440094041888a 0x16609b80c48027 0xea02ec49903d5))) (q (q (w 0x84c09a406382ca 0x1f61068b5480f7 0x17a042c5a30bd5 0x85c103405f873a) (w 0x2462448306811b 0x1e204ac48d0195 0x124c096407984d2 0x2760e382728137)) (q (w 0x1aa051c47f04e9 0x1624066406b857e 0xde2c480368163 0x28da05bc20d0521) (w 0x83400640b98b0a 0x30e2de82d4801b 0xb52062c5b905a9 0x146416a40cb8b76)))) (q (q (q (w 0x34628b82d4819b 0xb52069c51d05a9 0xaa416a40e3852e 0x3ae15382d481cf) (w 0xb52078c29905a9 0xa9416a40f38536 0x3de15182d481eb 0xb52082c51f05a9)) (q (w 0xffc16a41078c1e 0x43630082d48217 0xb52087c5fd05a9 0x17ec16a41118bfe) (w 0x4b62f38406824b 0x1022097c5e70a51 0x2fc08941358bce 0x2f605e8112817f))) (q (q (w 0x44a045c08b0225 0x99c08940898112 0x48e091811282ab 0x44a093c1270225) (w 0xcc08940db81b6 0x46608c81128067 0x44a0acc3d30225 0xf6c089416587b2)) (q (w 0x4a6094811282d7 0x44a08dc11b0225 0x37c089416f8326 0x386070811281bf) (w 0x31a06ec0dd0225 0x32412f40c78192 0x44e04580a88193 0x1cc40bdc3a10075))))) (q (q (q (q (w 0x2ae24e80aa82fb 0x6160448033015d 0x1ef2070c03301c1 0x43a0c3c7bb0062) (w 0x31418f418d81c6 0x22c01341918196 0x702013c0fb04d6 0x55402340fb8422)) (q (w 0xc44a786950327 0x38c0884195867a 0x114c03a892c833b 0x6b62c7857d0406) (w 0xaec1b7812f0aa9 0x10f422889430526 0x163c0ce857d035a 0x185c023814b07c2))) (q (q (w 0xc7410480310d2a 0x6541d883b3075e 0x75c01388e6832b 0x4c40aa81f505a2) (w 0xecc43b80a6804f 0x6560338194835b 0x1eda0d8c9ab0ec1 0x247a0d9c39311c6)) (q (w 0x3f403741b98b1e 0x4c409e40fd8262 0x24c07e413d8c2e 0x253c1da813d00de) (w 0x185c19e8031004e 0x1bc09680e281fb 0x36c05480f9012e 0xc407e83af129e)))) (q (q (q (w 0x185c08e8131067a 0x1d1c5c38740812f 0x36e069810c8153 0x38c16781af0836) (w 0x5fc09240f98c2e 0x644053831e825b 0x3c402740a782fe 0x21743ef40f181e6)) (q (w 0x3342e584790e02 0xe84022824905b6 0x1c144801d13d6 0x12dc1de831f02b2) (w 0x12ac29e8195067a 0x6cc00340f38062 0xcf43d983af0762 0xadc07984ab0a7a))) (q (q (w 0x6be0ac831e827b 0x6ee069811f0715 0x12ac29e833d008a 0x4f415b80f30a7e) (w 0x4f60a5804681e7 0x91401e40f381e6 0x440d941bd8f7a 0xec40d681bd0496)) (q (w 0x3cc29e894f075e 0x12ac0d7833d0062 0x14f40038097067a 0x25e2a080f88023) (w 0x4bc0db81b503fd 0x7dc03a80970372 0xecc079832f0b1e 0xcf4255831f0762)))))) (q (q (q (q (q (w 0xcbc2c783350062 0x12ac18f83b301e6 0xbc203ac031067a 0x120c3b740978742) (w 0x3fc006872a81f3 0x92c1d0838b0e62 0x5642c180f30a7e 0x33419e84ab063e)) (q (w 0x14f40038075012e 0xc400889eb0022 0x3fc5898110801b 0x172c38288310716) (w 0xcf425b83bd0492 0x14fc255853d032a 0x1c04b89eb003a 0xc7c1d783b302b2))) (q (q (w 0x12ac29e833d0062 0xf412282b68023 0x854008401d808a 0x360068213001a) (w 0x152c211836f11c9 0x89c4a740118c2e 0xc40d7843d0b1e 0x64a03ac4db067a)) (q (w 0x4be1f080f3929e 0x442aa826100ea 0x185c006833d0062 0x1d658382e48023) (w 0x4f2008c2130021 0x126419e8031065e 0xc7407940118022 0x4619e80310022)))) (q (q (q (w 0x25a2079c237008d 0x1d1a0d6c5a31622 0x1d400341b3960e 0xc44a741b58c2e) (w 0x86430b8027067a 0xebc07e41b7836a 0x3f60da8219036e 0x4f20dac94f02a9)) (q (w 0x4be19e8031025e 0x127c2aa82bb008d 0x185c1b4800d025e 0x134135897a808f) (w 0x19040d7894f075e 0x127c003855503ae 0x185c19e803106d2 0x13607e800d09b6))) (q (q (w 0x185c20d80db0c81 0x3f6026812e81b7 0x1eda097c0e50249 0x1d9c343801100fa) (w 0x39413c83671006 0x12dc1de8125021e 0xcbc25584ad02fe 0x1ff203ec031067a)) (q (w 0x4320d7c7d5073e 0x10bc29f836f01e2 0x1fcc01d813101ca 0x2c1c1cc839f0e76) (w 0x14fc0dd41b782fe 0x1d43e7812f0956 0x6443e6817f0726 0x4920dbc1b7067a))))) (q (q (q (q (w 0x94a092c3af0766 0x6d416641bb867a 0xcf4018804701b6 0x152406dc1b702fe) (w 0x6f61c9803a836b 0x1d8c2cf41b5836a 0x3c4085810c8393 0x15540de81df11ce)) (q (w 0x6dc1b4817f036a 0x43408588e6836b 0x6dc0bf804701b6 0x2545c2807c808f) (w 0x172c38086bd0ef2 0x96402387b7048e 0x6d4403831f1006 0xef401881bb1622))) (q (q (w 0x5fc092833d096e 0x11c0c8812e808f 0x36006817f067a 0x1600283a10005) (w 0x4402681690359 0xc404b83a10e8e 0x340ca84b7077a 0x92401e4047800e)) (q (w 0xe4c47187ce809b 0x11c1d883af073e 0x1edc07c815280fb 0x1c0442e88bd009a) (w 0xef42d185c50726 0x5640068195096e 0xda421781310b06 0x36e023807d075e)))) (q (q (q (w 0x1ef403e81310439 0x741d780310ffa 0x11e023800d02b2 0x11e02380db000d) (w 0x21740a980f91179 0xe4c38087af0f6e 0x160c2d185c5073e 0x11c30b803b0f7a)) (q (w 0xef40188159003a 0x760068195096e 0x1ecc3db847910cd 0x11e129804503ba) (w 0x1ebc18f84db0089 0xec1cf8393008e 0x94c0b48010808f 0x22f400e833d008e))) (q (q (w 0x168c2e2870110ba 0x342bf84b7077a 0x1143de4011832a 0x74008804101fa) (w 0x36018852b001a 0x340bf80ab0c89 0x6ba00ec0310ffa 0x1143de86170156)) (q (w 0xc4222800d003a 0x1f540418140803b 0x33402287bd073e 0xc422287fd003a) (w 0x1d1c39b8806803b 0x1143de83a10726 0x432020c4450062 0x9ac06985530352))))))) (q (q (q (q (q (q (w 0xe4c3a3880701ca 0x5fc1b480310742 0x10ba020c00d0082 0x1043fe404781ca) (w 0x1f601887d50083 0xc402080310365 0x1f617e807c8083 0x85c035875900dd)) (q (w 0x7403e84a1023a 0x4c430b8445001a 0xe4c3fe401d8082 0x1ae39b8041900e) (w 0x111411b84af110d 0x37a03ec045007a 0xaf446740bf817e 0x3e62c08b6281b7))) (q (q (w 0x44a07ec1790461 0xbda089c88f042e 0x7c208ec46b025e 0x2f411941258116) (w 0x12bc06d41698ade 0xa2206dc2891022 0x3f206dc0db010e 0x5a207bc0c301ee)) (q (w 0x1bba061c0c301ea 0xab40ee82890036 0x3f6377828881eb 0x20c409b8ad70ef5) (w 0x15fc1e582290e0a 0x5a613c823d0006 0x48c06ec97301b9 0x5a40b78a8b0066)))) (q (q (q (w 0x3f407380eb009e 0x36c07a87a503ba 0x39e1568289042a 0x3f61448a8b02e5) (w 0x1c14096883116d1 0x1e9406382290776 0x9e400d80cd00fe 0x23c43b85710aea)) (q (w 0x54404388870dde 0x39c407857f026e 0xab4144821503ba 0xc06d80fd0796) (w 0x47c1b7804680ff 0x3ac4f2804f02fe 0xe4c401865d04f2 0x1c14418813702a2))) (q (q (w 0x7841e587a50452 0x39c407807f02de 0xab4001828903ba 0x76c023c0db0afe) (w 0x13c075806880ff 0x5340f840c78246 0x8542c6807e81b7 0x4dc0c7407f8512)) (q (w 0xa24401865d0ef6 0x9141ea87051062 0x1fc40880f50796 0x11c07e8003169a) (w 0x1902001c0030726 0x11e16482cb03a6 0x464093835b12b5 0x38c00a407f868a))))) (q (q (q (q (w 0x39e1318802802b 0x4c44a1806101b9 0x4c410c8b3e80c3 0xc3dc80c10e82) (w 0x21e0608741010e 0xe8c3e8839501cd 0xc3dc80c10e82 0x13cc0234003810e)) (q (w 0x7c0ce4047868a 0x19040c582cc803f 0x21e12b84150516 0x240200dc01b0695) (w 0xda424e80ab0022 0x20c402b82b88023 0x169c2d4824c80af 0x2e42e285a505c2))) (q (q (w 0x2ae37e86bb0b0a 0x13a05cc08b02e5 0x3060b780f70186 0x15c36087050df1) (w 0x15e12381450386 0x172a061c1cd0755 0x302055c6fd0156 0x3760b78103030a)) (q (w 0xd0a073c06702f9 0xc7a075c48d05b6 0x5bc0ac81650036 0x1bb437e882f0e5e) (w 0x27ac2c084c501d6 0x2ba00dc3a10072 0x4a400d80e100ee 0x20bc39780c10066)))) (q (q (q (w 0x5bc07586ed0dfa 0xe44f58581098a 0x4bc4bd401b8742 0x59418f80c501a2) (w 0x6c3a2817f02b2 0x72c0f4401b8742 0x52444e86ed04fa 0x1cbc11e82db0fbe)) (q (w 0x4a4027819b01ee 0x5bc06e80ff0236 0x1ccc38989eb0036 0x12342c083a10072) (w 0xc03380e70076 0xe601c87468037 0x198420080a102d9 0x51402b840f0d0e))) (q (q (w 0xe202bc1c3091a 0x6c073805702f6 0x19c4fd80670006 0x6c05c86948037) (w 0x15e1fc8b3e8037 0x1d8203bc08b0361 0x30601d80a1968a 0x8401f805b00c9)) (q (w 0x8631286390da2 0x16422381a5005d 0x20c433386bd15ae 0x158c38287011412) (w 0x1eb408481010ac2 0x13141f981c90b96 0x12341cf8589039a 0xe410682490796)))))) (q (q (q (q (q (w 0x1684423402f8742 0x1bb413c86fd0222 0x3fc16d87df016e 0xda40bf80e5085e) (w 0xe4246839f01b2 0x6c0178745026e 0xec1d080670006 0xec033897b01ce)) (q (w 0xbe24e846c8037 0x70201fc3390ee9 0x5bc092401b8036 0x16e10b807e80b3) (w 0x41c032c14b0029 0x414087407f8036 0x281c16640b7818a 0x158c20540d18256))) (q (q (w 0x38c00d40d98402 0x84c0aa82ca81bb 0x37400d8131020e 0xb7c007802081c3) (w 0xb6421b8439005a 0x2234549800702ce 0x19a42d0814f0816 0x1b6c2998503031a)) (q (w 0x41c0e382b10cc2 0x51424684d30b02 0x1bc08b400f8496 0x3c10b884b0126) (w 0x1fc00180dd01c2 0x25ea007c1c10036 0xc0c086800901ca 0x59c281802d0056)))) (q (q (q (w 0x1984504888d0e06 0xac42d481810136 0x55411b872f029e 0x71c00a807b0cd2) (w 0x12342698581020e 0x1b82004c0e3028a 0x10c4215836901ca 0x151409c86fe8043)) (q (w 0x239c085810d019a 0x1cea015c107059e 0x19040ab86ff0796 0x8dc39785a90056) (w 0x5403d866902aa 0x38c00487450426 0x41c001800f0e56 0x102004c07f0036))) (q (q (w 0x2401c80e30cba 0xda43f440098036 0x8dc00a400f8662 0x38c08785a101b2) (w 0x22fc36e80910a06 0x561088145020e 0xae00480e50159 0x10ba037c0150665)) (q (w 0x19040108b07001e 0x32c062806f01a6 0x38c015810d033a 0x27c00d8107002a) (w 0x704001807f0012 0xdc2004c00913c6 0x3e16582c90242 0x5600184851581))))) (q (q (q (q (w 0x43a010c2130035 0x38c3258107001e 0x9a401080090036 0xe74004c0090036) (w 0x4ec41d400f8076 0x6e10a813f083a 0x860278b0b00e5 0x292015c39d0075)) (q (w 0x9bc01f404f8b1a 0x1be044833a807f 0x17a039c08b01b5 0x26007800901c6) (w 0x3e0aa821900e5 0x1cea02dca0700b5 0x184c3fe405f8116 0x98c3f94073800e))) (q (q (w 0xe8c39d87cd072a 0xe741d2807f8076 0x4dc12381708123 0x68a049c0090006) (w 0x50c53840898112 0xe4c01c80310886 0x4c4001801d051a 0x61c30b80390432)) (q (w 0x1cc0048091008a 0x2440048045030e 0x1140c380730742 0x7608b80910012) (w 0xe4c35e82550f6d 0x2e4125889f0e02 0x1141e7876f091a 0x74004800309a6)))) (q (q (q (w 0x2543b740318122 0xc401d4073891a 0xbc403980930a0e 0xc00e80910012) (w 0x4437f81c08063 0xef41f285e90a06 0x168c1b4828d085e 0x1bec43081310b22)) (q (w 0x864013824b113e 0x2404880310c2e 0x5a008c003003a 0xdf4076819f022a) (w 0xd74225880b05c2 0x51424681c506c2 0x1c6c3e0879b0ee2 0x161404883cb073e))) (q (q (w 0x218433c859109a6 0x1c1433a86510df6 0x92c44f87010d7a 0x1c001801d0012) (w 0x99410c80270022 0x2440188617055a 0x24407980a88023 0x7400480310b86)) (q (w 0xc008872b028a 0x20c008897a802f 0x1c0488031002e 0x5e04880310c2e) (w 0x5c39a839f000d 0x24401886170022 0x5e01d83a10023 0x1b5a013c0910326)))))))) (q (q (q (q (q (q (w 0x3ec07c89510106 0x92c44f870110ba 0x240018591004e 0x24400b8011003a) (w 0xb7434985cc802f 0x2c1a00ec585079a 0x4608b8011002e 0x104400480450edd)) (q (w 0xe7400340178f02 0xac2088027826a 0xc600880090a56 0x24022804f0f79) (w 0x2e1d0800a809f 0xc02780390d2a 0xc400480110b22 0x98c020404f802e))) (q (q (w 0x10602784110faa 0xe4005c2110015 0xc01880170082 0x5e00880090b22) (w 0xe7c02784110ff9 0x170c0134017802e 0xbc45a287b6804f 0x24c01d83a10726)) (q (w 0x442958015002e 0x196c18040318012 0x142c1af86a50c76 0xca402a802d0872) (w 0x17944c48a0b0cc2 0x132412582b11556 0x5c2d1852b002a 0x70423d81c7028a)))) (q (q (q (w 0xc2c080110012 0x3e0078030805b 0x1c0417f86bd103d 0x92c01687830bca) (w 0x168c2c0809f001e 0x5c01381c1028a 0x442958003002a 0xe2439a400f8012)) (q (w 0x3c2c081c108f6 0xe7c00480110006 0x3c005873b12f6 0x242c88003004e) (w 0x70400b80110a56 0x3e28180848017 0x142442b815b14f1 0x46001848d0012))) (q (q (w 0x2400bc17b05e1 0x243cf8002804f 0x1140508026805b 0x7bc013c03b0012) (w 0x10647f87d48063 0x52c09886150689 0x98c0a0404f8432 0x52c1cf8041009e)) (q (w 0x106013800b0432 0x29f2027cb450f9d 0x240018a7302ba 0xa419580d480ab) (w 0x20401082790162 0x8c1b58243058e 0x1e8c025804903b2 0x1cdc38f83590982))))) (q (q (q (q (w 0xb4c1ae804f00aa 0x194435586bd006e 0x1bec382870110c2 0x131401685c5073e) (w 0x1042d183cb0726 0x86408b80150062 0x2c09883130296 0x242c880030b02)) (q (w 0xfc10f4015804e 0x1dfa018c14b0026 0x544e44037827a 0x1061d08038807f) (w 0x4f408b4055802a 0xa2c161810280e7 0xdfc09980688107 0xcf419f827680d3))) (q (q (w 0x20c0a9894f0636 0x1a4149828b0582 0x1d44bd80470e2a 0xb42e282090df6) (w 0x52c00a8581098a 0xfc24680270016 0x242d185c30006 0x2c03980550796)) (q (w 0xb63bb8015804e 0x2b4109808300d1 0xef4005814b0e76 0x1bac3618011035a) (w 0x123407c86f30d8e 0x164400185ef005a 0x1ff430b87fb0012 0x5401380070c2a)))) (q (q (q (w 0x1b1c3d080110806 0x1bac37982430d86 0xb42c880f90402 0x17bc3fd800b0006) (w 0x18543fe85a30c2e 0x2400a8027000e 0x19bc0bb8146807f 0xcac44586470166)) (q (w 0x1440ec82c704f2 0x15600489cf0016 0x142453e815d08c9 0x152034c0090006) (w 0x1ce12183cd0786 0x2d41f780531015 0x90c2d1800300aa 0xcac4978051139e))) (q (q (w 0x2c0ec82c704f2 0x1f5a029c0730012 0x7600e835502c2 0xfc4014811501ad) (w 0xdac3f980810042 0x743e6808d0046 0x9e4497807300a6 0x12c02481d9058e)) (q (w 0xd7403484c100a2 0x218432886bd139e 0x1c1438086790d86 0x1e8412181e70df6) (w 0x84439d813106b2 0x17bc2d1803f0412 0x185430b87fd0ff6 0x11400580070296)))))) (q (q (q (q (w 0x9c00485910b02 0x123400a87c30e3a 0xc200ac003005a 0x543c0801d82d6) (w 0x25cc06f40218016 0xef44e4887b0116 0x5bc0048045035a 0x2c00a801d0256)) (q (w 0x8400184c5090a 0x27240458b3e803b 0x54095801d0412 0x1143b7800b006e) (w 0x6c02c401d8012 0x199c246800b0432 0x160400489750dea 0x185402d401b8006))) (q (q (w 0x54095801a8043 0x241200dc01d0082 0x2c503881b0c2e 0x400d80150256) (w 0x6fc0ba40018036 0x18ac21b85050952 0x2c00480030cd6 0x130200dc00b0cfa)) (q (w 0x281c04580af0066 0x54095800b004f 0x1b1c37586c30022 0x170c0d683bd0de6) (w 0x2400088bd098a 0x1b4001801d091a 0xd741de83c10036 0x131410081ad05a6)))) (q (w 0x4ac2c88581008a 0x1aec42e85c3002a 0x1bf417786f30d8e 0x7424688bd0dda) (w 0x400485a30006 0x37 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8412584560515802112056),(1,1867876),(2,10201587777),(3,2097236),(4,1867902),(5,1867821),(6,132507057758304),(7,14094388902452416921662),(8,911232076187119655386880606249),(9,139102919336032),(10,15301607453),(11,12886147199),(12,16980599013),(13,8412584554468488159288),(14,125350768713768),(15,9445858986055609335904),(16,9334921780144197959708),(17,7416419864085248745568),(18,596757225082668111186241568864),(19,66498041242677116360032284),(21,1572961),(23,8892402624497622237286),(26,8892199939421894344748),(28,83571205996568),(29,1572948),(30,8523358268),(33,77380144848956864083796113),(34,15301861441),(35,9445602263833814761516),(38,69827377504285),(39,109961431138376),(43,828746454008594460),(44,828752501657665564),(46,9445818462457472614502),(47,81919253643288),(48,3914978003426082019925643332681756),(49,125906699100244),(50,140750441398316),(51,153),(53,9298064342787856236640),(55,1098981124421812252),(56,633898146602478984690291040352),(58,13423018069),(59,864775246799437852),(60,1139544861512835174),(61,17181450427),(62,828746452599537729),(63,6510247960),(66,14093884498194169970750),(67,5192915902609921396053015895212076),(68,16376143900),(69,10268876828),(72,97),(75,105563317854293),(76,1085473624948007015),(78,37783101322564359634100253),(81,314474553190503135473471692841),(83,8892384597999451160672),(85,567611759402317255618746261086194138185756),(91,1153050709974827110),(93,9298190421031528144920),(94,102815008776220),(95,8117414171977224192028),(96,12886155328),(97,1315901876509013129562505663617730381300858904),(99,55616528265517538732720156),(100,9298023808194400591901),(101,16846119038),(102,132507191197798),(103,9445818439364909465644),(104,77378373754329411734568988),(113,12953575550),(114,122609975935072),(116,284383376665049837382135060425716239266854574590492696),(119,141300197728409),(120,106115691053182),(129,990894183341555753),(131,141300197212256),(134,1153052361390276734),(137,869278850789195804),(139,1966192),(142,5192915900494116892912058423361632),(144,106113677910112),(149,106113677393948),(168,1302681),(170,12953559068),(171,11745419366),(172,121510732496924),(177,633899053481513820926045339853),(178,121509792972828),(181,139103052759068),(190,12886147136),(191,141303418437728),(193,16375906457),(196,97318256025644),(200,16845996158),(202,1085497817156026425),(203,102816686456958),(204,1062975419630534700),(208,110513871855718),(211,10201235513),(213,1085473625619234912),(214,623990693257585696468372258872),(220,137454323122278),(224,40),(228,309520677413154771326586028088),(242,9445701354021337686112),(258,106113140965479),(271,9335115471768325161056),(287,16979787800),(304,132504104607788),(312,130307497500716),(317,14362542166),(347,132507057823788),(365,10201522200),(369,13423018008),(373,15369281580),(378,118210990497894),(381,8892235973166782791776),(391,77380144848955214816215136),(393,1085473623336812588),(399,15705260236),(429,106114751643692),(436,132505178546272),(445,114852565098911132447055941),(447,64986884103286065670127660),(448,125907034898476),(454,134153371942956),(479,9003069581441411350572),(484,9445818464106740031689),(497,9298240007368016109613),(524,141302211256416),(526,10738671752),(531,1153043565163184224),(536,1153042464845856864),(542,15369789542),(544,15772442726),(549,13134568226422339960868),(569,1071980969417031782),(588,132506789388390),(589,128108474212454),(608,106113140916326),(653,132507191599206),(690,9999908892),(759,1080989263283986516),(760,14020097521899197530172),(778,141304224292960),(779,141303418986592),(800,106114550341728),(811,1245281),(812,1693417239149862968),(820,12953567398),(832,14094388902452215595102),(842,12886147129),(865,3383655),(867,3481969),(873,999917328266346598),(881,9445732875370438467680),(883,1103486374928408730),(887,1556633),(894,3416445),(906,124828379849053817872900197),(914,9445872510600199241915),(934,14020088508101261893661),(942,12885696576),(1024,1153060609606910145),(1044,37783433399995283477594168),(1048,3547457),(1050,9003074083390160969830),(1070,3449209),(1072,3383679),(1077,8781695138458540515430),(1083,1253479),(1091,134153036562585),(1118,1693423287269130296),(1127,134153036308628),(1132,13872514558261773926441),(1133,1693423286665150520),(1134,4686036004056255135800),(1139,132504104607902),(1191,1135028616763637789),(1210,13872523564361517039657),(1213,14362542165),(1269,16912679036),(1277,1245224),(1283,106115556016156),(1284,2535603292889062664220725840674864),(1314,55615273738279747003916336),(1339,106115221536912),(1340,13208440776058035019814),(1380,16980123801),(1409,139104127590618),(1411,1638425),(1432,1711437685778513980),(1439,101165808427156),(1467,1818839)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478301 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x34413c80710109 0x45c00682610c2e 0x4ac00585910206 0x22f43758861002a) (w 0x24001801d091a 0x45a000c01b0002 0x4014c219006a 0x2c00a812b0036)) (q (w 0x2c30b80ce8003 0x45c016c0150256 0x44a000c0010036 0x6e01c808f040a) (w 0x7f413c800f08e5 0x1b4c1bf844105ea 0x1c2c03a897b0e2a 0x1714055831f0df6))) (q (q (w 0xef40b281590832 0x160402281030e66 0x168c095848d0b22 0x84400d84c50012) (w 0x11c30b81170006 0x2c00a8a070412 0x2912007c01d0002 0x240018a7902be)) (q (w 0xe4c02740318412 0xc426080230067 0x6c1cf808b0d86 0x11c30b81170422) (w 0x2c00a8a070412 0x112a011c01d0002 0x8c35c86fb06f6 0x12342c08059027e)))) (q (q (q (w 0x6c26280090b46 0x185c08b80030422 0x545038209008e 0x6e00e80010016) (w 0x8bc37381890719 0xa2c163835b017a 0x4104801b001e 0x540058a070256)) (q (w 0x55c28d802e8003 0x240008096801f 0x2402280768037 0x600d80150002) (w 0x6e01d8a07017d 0x40a00ec0010eed 0x8e01d812b02d6 0x1c0d686170bdd))) (q (q (w 0x8c3fe8103077a 0x401d812b0012 0xc00e848d002a 0x16dc04387248047) (w 0x281c30a816b043e 0xef42b2801a805f 0x1ff401685ef035a 0x240058023005e)) (q (w 0x54000803b0256 0x6e001801d091a 0x401d800b0041 0x9a010c01b002a) (w 0x17bc0d68011077a 0x1b0c36383130052 0x1ff445e86eb0de6 0x4ac00580090042))))) (q (q (q (q (w 0x123400a80010076 0xe00d8003003a 0x17c37780610839 0xc10482110e76) (w 0xec503812b003a 0x600580150002 0x195c0004003873a 0x4001807e8013)) (q (w 0x17c2000c009013e 0x7a001c4cd0496 0x2004c1070196 0x163c000400b8b16) (w 0x5615b80008023 0x200dc2710001 0x127c000401d89d2 0x8626d8000803f))) (q (q (w 0x2011c0bb0001 0xf240004027877e 0xb641a80008053 0x2017c4990001) (w 0x10f400040318936 0xde0cc8000806b 0x201cc05d0001 0x58c000403f80c6)) (q (w 0x6600c80008083 0x2022cb030001 0xc3c00040478702 0x12e17580008093) (w 0x2027c0790001 0x6e40004025804a 0x3340bf811c8003 0x1040c84051806a)))) (q (q (q (w 0x15c401a80cd02fe 0x542ab404180a2 0x5630b836904c2 0xda40148039014d) (w 0x334017817f0082 0x133424988dc8053 0x12dc2668036805f 0x10600880888073)) (q (w 0x1d7402b4051802e 0x233c11b8155007a 0x4402882150116 0x1b1c074806e807b) (w 0x1bcc39788310dfa 0x4fc2d486f50dda 0x1ccc061882911b2 0x5f41d0802305b6))) (q (q (w 0x160c34a80110072 0xa408b84930076 0x1044fd865713d6 0x1d401d4023807a) (w 0x2cfa011c0410046 0x85401e8151018e 0x45a011c0230116 0x1ddc30b8211005e)) (q (w 0x45a017c0070e76 0xe4c4ba873d004a 0x10a012c0310742 0x3c0818a77032a) (w 0xd430b81ab05f6 0x25ea007c0310426 0x71c504850310d6 0x3c08b8493099a)))))) (q (q (q (q (q (w 0xd401881c1004a 0x1c0442e85a30afe 0x195c01783cb1662 0x1d410980470496) (w 0x11c1258657005e 0x140be89eb0426 0xf8c0168074800b 0x1ec05b8103129e)) (q (w 0xa40838641000e 0x55c0e086570012 0x84c02380e30cd2 0xac007c0050022) (w 0xdd400040258046 0xc7c1c980cb04f6 0x12c01380370036 0x6018803b0022))) (q (q (w 0x92c1d082db0391 0x1a542bf80390002 0x27ec249803b0796 0x94014811700ea) (w 0x8c002800f0076 0x3bc01f400193d6 0xe7c0194005800e 0x302002c0050342)) (q (w 0x1ef2007c005009a 0x1410a800f00fa 0x221c0cb80c8801f 0x6e10a8011011e) (w 0x3c00d804b0305 0x440118001000a 0xec1d0823e8003 0x4005804f00ce)))) (q (q (q (w 0x1600f80148003 0x122005c04b0719 0x1a042aa400f91ce 0x10c41f2812111ce) (w 0x430b8597084e 0x794006800e802b 0x1bec430897b002a 0x92c00383cb0b92)) (q (w 0x141b48617003e 0x15fc2d180910082 0x1bf4001800a800b 0x15fc00888db0dda) (w 0x11a001c00108fa 0x28c395400b8412 0x69c1d0800b0496 0x15fc00281170006))) (q (q (w 0x122001c0010082 0xc7a002c0010132 0x19a4002801d0042 0x41c08b80e30012) (w 0x1d3403240058122 0xf2c04881070dfa 0x27439540098082 0x1b8c078810d0a06)) (q (w 0x2c4bd83a101ca 0x1400486ed0cb2 0x41c00383cb0b0e 0xc00080410122) (w 0x27ac000c00110ee 0xc000806a8007 0x11440040018122 0x6432b86150026))))) (q (w 0x2b2400040038002 0x2c1c17140018006 0x5c000c0670002 0x25ec0728b768007) (w 0x432b80030076 0xce 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h44 h60 h64 h73 h84 h90 h91 h106 h123
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2478301 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4140,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2420,(R Z3262 u123 123)⟩,⟨Z440,Z1562,(R u60 Z2655 60),Z3610⟩,⟨Z761,Z1831,Z2804,Z3876⟩,⟨(R (R Z1072 u69 69) u81 81),Z2170,(R u60 (R u57 Z2948 57) 60),(R Z3997 u84 84)⟩⟩,⟨⟨Z163,Z1469,Z2475,(R Z3316 u124 124)⟩,⟨(R u44 Z564 44),(R u91 Z1592 91),(R (R Z2697 u84 84) u124 124),Z3670⟩,⟨Z794,Z1905,Z2847,Z3927⟩,⟨(R u7 Z1146 7),(R u60 (R u44 Z2239 44) 60),Z3105,(R Z4056 u106 106)⟩⟩,⟨⟨(R u7 Z306 7),Z1509,(R u121 Z2525 121),Z3382⟩,⟨Z635,Z1641,Z2760,Z3783⟩,⟨Z868,(R u101 Z1941 101),Z2889,Z3954⟩,⟨Z1191,Z2335,(R u121 Z3150 121),Z4079⟩⟩,⟨⟨(R u71 Z361 71),Z1535,Z2594,Z3509⟩,⟨Z702,Z1729,Z2784,Z3830⟩,⟨Z981,Z2048,(R u57 Z2919 57),Z3974⟩,⟨(R Z1229 u84 84),(R Z2377 u106 106),Z3208,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4146,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1394,Z2435,Z3294⟩,⟨(R u90 (R u73 Z472 73) 90),(R Z1579 u27 27),Z2660,Z3616⟩,⟨Z772,(R Z1865 u108 108),Z2811,Z3881⟩,⟨Z1103,(R (R Z2220 u108 108) u123 123),(R u57 Z2954 57),Z4005⟩⟩,⟨⟨Z247,Z1487,(R Z2483 u108 108),Z3322⟩,⟨(R Z595 u108 108),(R u91 Z1598 91),Z2722,Z3708⟩,⟨Z799,(R u37 Z1909 37),Z2858,Z3939⟩,⟨(R u71 Z1163 71),Z2276,(R u57 Z3112 57),Z4061⟩⟩,⟨⟨(R u71 Z320 71),Z1516,Z2563,Z3390⟩,⟨Z652,Z1654,Z2766,Z3801⟩,⟨(R Z889 u26 26),(R u37 (R u7 Z1974 7) 37),Z2898,Z3959⟩,⟨Z1197,Z2346,(R Z3181 u64 64),Z4099⟩⟩,⟨⟨(R u71 Z366 71),(R u90 Z1539 90),Z2619,Z3519⟩,⟨(R u7 Z713 7),Z1750,Z2791,Z3854⟩,⟨Z994,Z2054,(R u57 Z2925 57),Z3979⟩,⟨(R u57 Z1253 57),Z2388,(R Z3232 u64 64),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4156,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u60 Z1414 60),(R u44 Z2448 44),Z3304⟩,⟨(R u73 Z523 73),Z1583,(R u60 Z2664 60),Z3635⟩,⟨Z778,(R u37 Z1873 37),Z2829,Z3886⟩,⟨Z1123,(R u44 Z2225 44),(R u60 (R u57 Z3000 57) 60),Z4009⟩⟩,⟨⟨(R Z269 u5 5),(R Z1495 u89 89),(R Z2487 u108 108),Z3333⟩,⟨Z599,Z1627,(R u101 Z2742 101),Z3752⟩,⟨Z803,(R u101 Z1933 101),(R Z2880 u64 64),Z3945⟩,⟨(R u71 Z1171 71),(R u101 Z2307 101),(R u121 Z3132 121),Z4068⟩⟩,⟨⟨Z334,(R u90 Z1527 90),Z2568,Z3458⟩,⟨Z674,Z1658,Z2770,Z3820⟩,⟨Z924,(R u101 (R u71 Z2000 71) 101),Z2908,Z3965⟩,⟨Z1205,Z2358,Z3187,Z4108⟩⟩,⟨⟨(R u71 Z370 71),(R u90 Z1544 90),(R Z2645 u123 123),Z3528⟩,⟨(R u71 Z739 71),Z1773,Z2795,Z3861⟩,⟨Z1025,Z2060,(R u121 Z2931 121),(R Z3987 u84 84)⟩,⟨(R u90 (R Z1335 u89 89) 90),Z2401,(R Z3236 u64 64),Z4131⟩⟩⟩,⟨⟨⟨⟨Z157,Z4161,Z157,Z157⟩,(R u90 Z1432 90),Z2464,(R Z3311 u124 124)⟩,⟨(R u91 (R u73 Z531 73) 91),Z1588,Z2674,Z3663⟩,⟨Z787,(R u101 Z1891 101),Z2837,Z3901⟩,⟨Z1128,(R u60 (R u44 Z2231 44) 60),(R u57 Z3011 57),Z4016⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1502,(R u57 Z2497 57),Z3352⟩,⟨(R (R Z625 u5 5) u9 9),(R Z1632 u64 64),Z2754,Z3775⟩,⟨Z808,(R u101 Z1937 101),(R Z2884 u64 64),Z3950⟩,⟨Z1182,(R u101 Z2316 101),(R u121 Z3142 121),Z4073⟩⟩,⟨⟨(R u7 Z340 7),(R u90 Z1531 90),Z2590,Z3500⟩,⟨Z687,(R u37 (R u1 Z1678 1) 37),Z2777,Z3826⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),Z2028,(R u57 Z2914 57),Z3970⟩,⟨Z1222,Z2370,Z3204,(R Z4114 u106 106)⟩⟩,⟨⟨(R u73 (R u65 Z422 65) 73),Z1553,(R u60 Z2649 60),Z3589⟩,⟨(R u71 Z749 71),(R (R Z1814 u67 67) u97 97),Z2799,Z3868⟩,⟨Z1051,(R u121 (R u73 Z2109 73) 121),(R u121 Z2940 121),(R Z3991 u84 84)⟩,⟨(R u90 (R Z1339 u89 89) 90),Z2412,Z3257,(R Z4135 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4141,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2427,(R Z3263 u123 123)⟩,⟨Z458,Z1563,(R u60 Z2656 60),Z3613⟩,⟨Z764,(R u44 Z1836 44),Z2806,Z3877⟩,⟨(R (R Z1075 u69 69) u81 81),Z2207,(R u60 (R u57 Z2949 57) 60),(R Z3998 u84 84)⟩⟩,⟨⟨Z185,Z1470,Z2476,Z3318⟩,⟨Z567,Z1594,Z2700,Z3689⟩,⟨Z795,(R u37 Z1906 37),Z2850,Z3929⟩,⟨(R u7 Z1148 7),(R u60 (R u44 Z2240 44) 60),(R u57 Z3106 57),Z4057⟩⟩,⟨⟨(R u7 Z315 7),Z1510,(R (R Z2537 u81 81) u97 97),Z3384⟩,⟨(R u73 Z637 73),Z1642,Z2762,Z3784⟩,⟨Z876,(R u37 (R u7 Z1962 7) 37),Z2891,Z3955⟩,⟨Z1193,Z2339,Z3158,(R Z4085 u106 106)⟩⟩,⟨⟨(R u71 Z362 71),Z1536,Z2615,Z3510⟩,⟨Z703,Z1731,Z2786,Z3832⟩,⟨Z991,Z2049,(R u57 Z2920 57),Z3975⟩,⟨(R Z1230 u84 84),(R Z2380 u106 106),Z3209,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4152,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1411,(R u44 Z2436 44),Z3298⟩,⟨(R u90 Z478 90),(R u91 Z1580 91),(R u60 Z2661 60),Z3617⟩,⟨Z774,(R Z1866 u108 108),Z2815,Z3882⟩,⟨Z1106,(R (R Z2221 u108 108) u123 123),(R u121 Z2977 121),Z4006⟩⟩,⟨⟨Z261,Z1489,(R Z2484 u108 108),Z3324⟩,⟨(R Z596 u108 108),Z1603,(R u101 Z2729 101),Z3710⟩,⟨Z800,(R u37 Z1910 37),Z2859,(R Z3940 u84 84)⟩,⟨(R u71 Z1165 71),(R u37 Z2278 37),(R u57 Z3116 57),Z4063⟩⟩,⟨⟨(R u71 Z321 71),Z1520,Z2564,Z3439⟩,⟨Z664,Z1655,Z2767,Z3803⟩,⟨(R u90 Z908 90),(R u101 (R u71 Z1988 71) 101),Z2901,(R Z3960 u84 84)⟩,⟨Z1199,Z2348,(R Z3182 u64 64),Z4103⟩⟩,⟨⟨(R u71 Z367 71),Z1540,(R Z2641 u123 123),Z3522⟩,⟨(R u7 Z714 7),(R (R (R Z1760 u66 66) u97 97) u106 106),Z2792,Z3858⟩,⟨Z995,Z2055,(R u57 Z2926 57),(R Z3980 u84 84)⟩,⟨(R u90 Z1325 90),Z2392,(R Z3233 u64 64),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4157,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u91 (R u90 Z1421 90) 91),Z2450,Z3305⟩,⟨(R u91 Z525 91),(R u91 Z1584 91),(R u60 Z2665 60),Z3645⟩,⟨Z780,(R u37 Z1879 37),Z2832,Z3895⟩,⟨Z1124,(R u60 (R u44 Z2226 44) 60),(R u60 (R u57 Z3001 57) 60),Z4011⟩⟩,⟨⟨Z287,(R Z1496 u89 89),Z2488,Z3335⟩,⟨Z602,(R Z1628 u64 64),(R u101 Z2745 101),Z3754⟩,⟨Z804,(R u101 Z1934 101),(R Z2881 u64 64),Z3946⟩,⟨(R u71 Z1172 71),(R u101 Z2310 101),(R u121 Z3136 121),Z4069⟩⟩,⟨⟨(R u7 Z335 7),Z1528,Z2574,Z3469⟩,⟨Z675,(R u37 (R u1 Z1666 1) 37),Z2771,Z3823⟩,⟨(R Z938 u27 27),Z2011,Z2909,Z3966⟩,⟨Z1210,Z2359,Z3188,Z4110⟩⟩,⟨⟨Z386,(R u90 Z1545 90),(R Z2646 u123 123),Z3531⟩,⟨(R u71 Z740 71),Z1787,Z2796,Z3862⟩,⟨Z1028,(R u57 Z2070 57),(R u121 Z2932 121),(R Z3988 u84 84)⟩,⟨(R u90 (R Z1336 u89 89) 90),Z2404,Z3239,(R Z4132 u106 106)⟩⟩⟩,⟨⟨⟨⟨Z158,Z4163,Z158,Z158⟩,Z1447,Z2465,(R Z3312 u124 124)⟩,⟨(R u91 (R u73 Z535 73) 91),Z1589,Z2676,Z3665⟩,⟨Z788,(R u101 Z1892 101),Z2839,Z3915⟩,⟨Z1129,(R u60 (R u44 Z2233 44) 60),(R u57 Z3013 57),Z4053⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1503,(R u57 Z2499 57),Z3353⟩,⟨(R u73 Z626 73),Z1634,Z2755,Z3776⟩,⟨Z810,(R u101 Z1938 101),(R Z2885 u64 64),(R Z3951 u106 106)⟩,⟨Z1183,(R u101 Z2317 101),(R u121 Z3143 121),Z4075⟩⟩,⟨⟨(R u7 Z341 7),(R u90 Z1532 90),Z2591,Z3501⟩,⟨Z697,Z1712,Z2780,Z3827⟩,⟨Z971,Z2030,(R u57 Z2915 57),(R Z3971 u106 106)⟩,⟨Z1223,Z2371,Z3205,(R Z4115 u106 106)⟩⟩,⟨⟨(R u73 (R u65 Z424 65) 73),Z1555,Z2651,Z3596⟩,⟨(R u71 Z751 71),(R (R Z1817 u67 67) u97 97),Z2800,Z3873⟩,⟨Z1058,(R u44 Z2128 44),(R u121 Z2942 121),(R Z3993 u84 84)⟩,⟨(R u91 Z1373 91),Z2414,(R Z3258 u123 123),(R Z4136 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z4143,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2432,Z3292⟩,⟨(R u73 Z467 73),Z1568,(R u60 Z2658 60),Z3614⟩,⟨Z768,Z1845,Z2808,Z3879⟩,⟨Z1076,(R (R Z2217 u108 108) u123 123),(R u57 Z2951 57),Z4001⟩⟩,⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),Z1471,Z2477,Z3319⟩,⟨Z583,Z1595,(R u37 Z2703 37),Z3691⟩,⟨Z797,(R u37 Z1907 37),Z2855,Z3931⟩,⟨(R u7 Z1149 7),(R u60 (R u44 Z2242 44) 60),(R u57 Z3110 57),Z4059⟩⟩,⟨⟨(R u7 Z316 7),Z1514,Z2541,Z3385⟩,⟨(R u73 Z644 73),Z1651,Z2764,Z3787⟩,⟨Z877,(R u37 (R u7 Z1971 7) 37),Z2895,Z3956⟩,⟨Z1194,Z2341,(R Z3179 u64 64),Z4087⟩⟩,⟨⟨(R u71 Z364 71),(R u90 Z1537 90),Z2616,Z3512⟩,⟨Z704,Z1732,Z2788,Z3833⟩,⟨Z992,Z2051,(R u57 Z2923 57),Z3976⟩,⟨(R Z1231 u84 84),Z2382,Z3210,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4153,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u60 Z1412 60),(R u44 Z2440 44),Z3299⟩,⟨Z493,Z1581,(R u60 Z2662 60),Z3619⟩,⟨Z775,(R Z1869 u108 108),Z2817,Z3883⟩,⟨Z1113,(R Z2222 u123 123),(R u121 (R u90 Z2979 90) 121),Z4007⟩⟩,⟨⟨Z264,Z1493,Z2485,Z3327⟩,⟨(R Z597 u108 108),Z1606,(R u101 Z2734 101),Z3742⟩,⟨Z801,(R u37 Z1913 37),Z2863,Z3941⟩,⟨(R u71 Z1167 71),(R u37 Z2291 37),(R u57 Z3117 57),Z4064⟩⟩,⟨⟨(R u71 Z330 71),(R Z1521 u26 26),Z2565,Z3441⟩,⟨Z668,Z1656,Z2768,Z3805⟩,⟨(R (R (R Z913 u66 66) u81 81) u84 84),(R u101 (R u71 Z1997 71) 101),Z2906,Z3961⟩,⟨Z1200,Z2349,Z3183,(R Z4105 u106 106)⟩⟩,⟨⟨(R u71 Z368 71),Z1541,(R Z2642 u123 123),Z3524⟩,⟨(R u7 Z720 7),(R (R (R Z1763 u66 66) u97 97) u106 106),Z2793,Z3859⟩,⟨Z996,Z2056,(R u57 Z2927 57),(R Z3983 u84 84)⟩,⟨(R u90 Z1326 90),Z2394,(R Z3234 u64 64),Z4129⟩⟩⟩,⟨⟨⟨⟨Z141,Z4158,Z141,Z141⟩,(R u91 (R u90 Z1423 90) 91),(R u44 Z2453 44),Z3306⟩,⟨Z526,(R u91 Z1585 91),Z2666,Z3651⟩,⟨Z783,(R u37 Z1880 37),Z2833,Z3897⟩,⟨Z1126,(R u60 (R u44 Z2229 44) 60),(R u60 (R u57 Z3002 57) 60),Z4013⟩⟩,⟨⟨Z289,(R Z1498 u89 89),(R u57 Z2490 57),Z3339⟩,⟨Z609,(R Z1629 u64 64),Z2748,Z3756⟩,⟨Z806,(R u101 Z1935 101),Z2882,Z3948⟩,⟨(R u71 Z1174 71),(R u101 Z2311 101),(R u121 Z3137 121),(R Z4070 u106 106)⟩⟩,⟨⟨(R u7 Z338 7),Z1529,Z2588,Z3472⟩,⟨Z677,(R u37 (R u1 Z1672 1) 37),Z2773,Z3824⟩,⟨(R Z943 u27 27),Z2023,Z2910,Z3968⟩,⟨Z1212,Z2365,Z3194,Z4112⟩⟩,⟨⟨(R u73 (R u65 Z415 65) 73),Z1546,Z2647,Z3534⟩,⟨(R u71 Z746 71),Z1799,Z2797,Z3864⟩,⟨(R Z1044 u5 5),(R u121 Z2102 121),(R u121 Z2933 121),(R Z3989 u84 84)⟩,⟨(R u90 (R Z1337 u89 89) 90),Z2409,Z3241,(R Z4133 u106 106)⟩⟩⟩,⟨⟨⟨⟨Z160,Z4164,Z160,Z160⟩,Z1449,Z2470,(R Z3313 u124 124)⟩,⟨(R u91 Z538 91),(R u91 Z1590 91),Z2679,Z3666⟩,⟨Z790,(R u101 Z1901 101),Z2841,(R Z3921 u106 106)⟩,⟨(R u7 Z1139 7),(R u60 (R u44 Z2235 44) 60),(R u60 (R u44 Z3062 44) 60),Z4054⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1504,(R u121 Z2516 121),Z3372⟩,⟨Z628,Z1635,Z2757,Z3778⟩,⟨(R u1 Z814 1),(R u101 Z1939 101),Z2887,Z3952⟩,⟨Z1187,Z2329,(R u121 Z3144 121),Z4077⟩⟩,⟨⟨(R u7 Z342 7),(R u90 Z1533 90),Z2592,Z3506⟩,⟨Z699,Z1724,Z2781,Z3828⟩,⟨Z972,Z2031,(R u57 Z2916 57),Z3972⟩,⟨Z1224,Z2375,Z3206,Z4116⟩⟩,⟨⟨(R u73 (R u65 Z431 65) 73),Z1556,(R u60 Z2652 60),Z3602⟩,⟨Z754,Z1818,Z2802,Z3874⟩,⟨Z1064,(R u44 Z2132 44),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R Z3994 u84 84)⟩,⟨(R u91 Z1384 91),Z2415,(R Z3259 u123 123),(R Z4138 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4145,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2434,Z3293⟩,⟨(R u90 (R u73 Z469 73) 90),Z1569,Z2659,Z3615⟩,⟨Z770,Z1848,Z2810,Z3880⟩,⟨Z1102,(R (R Z2219 u108 108) u123 123),(R u57 Z2952 57),Z4002⟩⟩,⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),Z1475,(R Z2482 u108 108),Z3321⟩,⟨Z593,(R u91 Z1597 91),(R u37 Z2710 37),Z3696⟩,⟨Z798,(R u37 Z1908 37),Z2856,Z3935⟩,⟨(R u71 Z1161 71),(R u60 (R u44 Z2243 44) 60),(R u57 Z3111 57),Z4060⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1515,Z2562,Z3386⟩,⟨(R Z649 u69 69),Z1653,Z2765,Z3789⟩,⟨Z880,(R u37 (R u7 Z1973 7) 37),Z2896,Z3958⟩,⟨Z1195,Z2345,(R Z3180 u64 64),Z4091⟩⟩,⟨⟨(R u71 Z365 71),(R u90 Z1538 90),Z2618,Z3515⟩,⟨(R u7 Z707 7),Z1734,Z2790,Z3835⟩,⟨Z993,Z2053,(R u57 Z2924 57),Z3978⟩,⟨(R Z1234 u84 84),Z2385,Z3211,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4154,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u60 Z1413 60),(R u44 Z2446 44),Z3300⟩,⟨(R u91 (R u73 Z522 73) 91),Z1582,Z2663,Z3620⟩,⟨Z777,(R Z1870 u108 108),Z2824,Z3884⟩,⟨Z1114,(R u44 Z2224 44),(R u121 (R u90 Z2981 90) 121),(R Z4008 u106 106)⟩⟩,⟨⟨Z267,(R Z1494 u89 89),(R Z2486 u108 108),Z3328⟩,⟨(R Z598 u108 108),Z1608,(R u101 Z2736 101),Z3746⟩,⟨Z802,(R u101 Z1932 101),Z2866,Z3944⟩,⟨(R u71 Z1169 71),(R u101 Z2304 101),(R u57 Z3118 57),Z4067⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z1525 u26 26),Z2567,Z3446⟩,⟨Z673,Z1657,Z2769,Z3816⟩,⟨Z917,(R u101 (R u71 Z1999 71) 101),Z2907,Z3964⟩,⟨Z1202,Z2351,(R Z3184 u64 64),Z4106⟩⟩,⟨⟨(R u71 Z369 71),(R u90 Z1543 90),(R Z2644 u123 123),Z3525⟩,⟨(R u71 Z736 71),Z1765,Z2794,Z3860⟩,⟨Z1023,Z2057,(R u57 Z2929 57),(R Z3984 u84 84)⟩,⟨(R u90 Z1331 90),Z2398,(R Z3235 u64 64),Z4130⟩⟩⟩,⟨⟨⟨⟨Z155,Z4160,Z155,Z155⟩,(R u91 Z1426 91),Z2463,Z3310⟩,⟨(R u91 Z529 91),(R u91 Z1586 91),(R u60 Z2667 60),Z3661⟩,⟨Z785,(R u37 (R Z1888 u5 5) 37),Z2834,(R Z3899 u84 84)⟩,⟨Z1127,(R u44 Z2230 44),(R u57 Z3010 57),Z4015⟩⟩,⟨⟨Z293,Z1500,(R u57 Z2493 57),Z3341⟩,⟨(R (R Z621 u5 5) u9 9),(R Z1631 u64 64),Z2753,Z3757⟩,⟨Z807,(R u101 Z1936 101),(R Z2883 u64 64),Z3949⟩,⟨(R u71 Z1175 71),(R u101 Z2313 101),(R u121 Z3138 121),Z4071⟩⟩,⟨⟨(R u7 Z339 7),Z1530,Z2589,Z3489⟩,⟨Z678,(R u37 (R u1 Z1677 1) 37),Z2776,Z3825⟩,⟨(R u91 Z961 91),Z2025,Z2911,Z3969⟩,⟨Z1217,Z2369,Z3199,Z4113⟩⟩,⟨⟨(R u73 (R u65 Z418 65) 73),Z1550,Z2648,Z3545⟩,⟨(R u71 Z748 71),(R (R Z1813 u67 67) u97 97),Z2798,Z3866⟩,⟨(R Z1046 u5 5),(R u121 (R u73 Z2106 73) 121),(R u121 Z2939 121),(R (R Z3990 u84 84) u106 106)⟩,⟨(R u90 (R Z1338 u89 89) 90),Z2411,Z3251,(R Z4134 u106 106)⟩⟩⟩,⟨⟨⟨Z161,Z1468,Z2471,(R Z3315 u124 124)⟩,⟨Z546,(R u91 Z1591 91),Z2685,Z3668⟩,⟨Z791,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2843,Z3923⟩,⟨(R u7 Z1145 7),(R u60 (R u44 Z2237 44) 60),(R (R u60 Z3074 60) u64 64),Z4055⟩⟩,⟨⟨(R u7 Z305 7),Z1508,(R u121 Z2519 121),Z3380⟩,⟨(R u73 Z631 73),Z1636,Z2758,Z3780⟩,⟨Z864,(R u101 Z1940 101),Z2888,Z3953⟩,⟨Z1189,Z2332,(R u121 Z3149 121),Z4078⟩⟩,⟨⟨(R u7 Z343 7),Z1534,Z2593,Z3508⟩,⟨Z701,Z1726,Z2783,Z3829⟩,⟨Z975,Z2033,(R u57 Z2918 57),Z3973⟩,⟨Z1228,(R Z2376 u106 106),Z3207,Z4117⟩⟩,⟨⟨(R (R u73 Z436 73) u89 89),Z1557,Z2654,Z3604⟩,⟨Z758,(R u44 Z1829 44),Z2803,Z3875⟩,⟨(R (R Z1070 u69 69) u81 81),Z2142,(R u60 (R u57 Z2947 57) 60),(R Z3995 u84 84)⟩,⟨(R u91 (R Z1388 u89 89) 91),Z2418,(R Z3260 u123 123),(R Z4139 u106 106)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
