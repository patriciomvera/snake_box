import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2446302 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 16174686383) (lf 15369789603) (lf 70926621089889)) (node (lf 46730922074131) (lf 140750240481440) (lf 16846282987) (lf 3326271)) (node (lf 1812111373) (lf 119311307530437) (lf 132507057856721) (lf 3539321)) (node (lf 96218610196643) (lf 6510321749) (lf 16712130775) (lf 96218610196643))) (node (node (lf 11074117765) (lf 134152365310100) (lf 9003056068993060733092) (lf 3285391)) (node (lf 47832447000599) (lf 181426532859980) (lf 893029) (lf 3342673)) (node (lf 14966579351) (lf 119311441649815) (lf 974931) (lf 92369177608216)) (node (lf 89464347826477860678582308) (lf 69825498701915) (lf 113643749955258445145505848) (lf 89464347826477860678582308))) (node (node (lf 92368641532036) (lf 1107986125593821334) (lf 9076870068535266164902) (lf 3211535)) (node (lf 1253401) (lf 15906611405) (lf 13503584177088541573166) (lf 3514795)) (node (lf 15100813457) (lf 66526426865689) (lf 2056403) (lf 117659958689846)) (node (lf 1400875) (lf 1144036915530088606) (lf 208915800096860) (lf 1400875))) (node (node (lf 5436219409) (lf 69823216672799) (lf 136905372803303) (lf 3375401)) (node (lf 119307817394313) (lf 6107603027) (lf 62129722499121) (lf 3408241)) (node (lf 125905424130211) (lf 14967087323) (lf 16443547861) (lf 125358687682646)) (node (lf 7449600047) (lf 141302345474257) (lf 9445881521099734106334) (lf 7449600047)))) (node (node (node (lf 10872832132) (lf 16174686353) (lf 1876069) (lf 141304358904033)) (node (lf 5704425477) (lf 1459212463857246212) (lf 62129722712165) (lf 3227973)) (node (lf 6375612447) (lf 119311307415701) (lf 132506789224625) (lf 3391869)) (node (lf 127005338443943) (lf 6241820749) (lf 17114783927) (lf 127005338443943))) (node (node (lf 13221798021) (lf 93696104730989123407855654) (lf 108203214782563847118798918) (lf 3424517)) (node (lf 100615582834835) (lf 15705260236) (lf 132507057823949) (lf 3359063)) (node (lf 2214846489) (lf 9076770979996205891734) (lf 679987) (lf 117657945423896)) (node (lf 89464347826477860678565896) (lf 69825498701855) (lf 9445854497302812360920) (lf 89464347826477860678565896))) (node (node (lf 385041) (lf 66524279136281) (lf 66527500755045) (lf 3358995)) (node (lf 84628054144109948558278664) (lf 62128917192781) (lf 140203907735783) (lf 3457381)) (node (lf 12013838499) (lf 119311441764505) (lf 1728691) (lf 139650191573046)) (node (lf 129204361715875) (lf 106390194929471084095537232) (lf 70927023726655) (lf 129204361715875))) (node (node (lf 11879587985) (lf 17114325175) (lf 132506789388457) (lf 3457325)) (node (lf 972865490711134344) (lf 14295916691) (lf 111225898279995991730552880) (lf 3359091)) (node (lf 125905424130181) (lf 14967070931) (lf 8523817079) (lf 139652339056726)) (node (lf 16040452263) (lf 9445746397716005191840) (lf 9445881518900173848766) (lf 16040452263)))) (node (node (node (lf 4630585349) (lf 1499315) (lf 107598678076773038304034852) (lf 17249018081)) (node (lf 10268876933) (lf 116561924366468) (lf 7315742821) (lf 3342663)) (node (lf 6375596055) (lf 9002984002601856041108) (lf 9445818464107209818288) (lf 3506557)) (node (lf 127005875364007) (lf 123709890928845) (lf 9372063017957162926262) (lf 127005875364007))) (node (node (lf 22541666230281) (lf 93696104730988573316399126) (lf 131407277777063) (lf 3514795)) (node (lf 118209782161559) (lf 7315628109) (lf 62129856929895) (lf 3244383)) (node (lf 53328528744465) (lf 53332287348821) (lf 2007267) (lf 100066832859176)) (node (lf 97318121824393) (lf 140202833862871) (lf 1153058410315186392) (lf 97318121824393))) (node (node (lf 1433759) (lf 172627486720026) (lf 66527500754985) (lf 3408153)) (node (lf 88520954929301) (lf 1513271052884082704) (lf 140203773452463) (lf 3539303)) (node (lf 2751766563) (lf 136904298930389) (lf 8121131109) (lf 1867876)) (node (lf 7315218469) (lf 123710025212113) (lf 14093889002893308837950) (lf 7315218469))) (node (node (lf 1812127763) (lf 140200551833759) (lf 1117024664621465768) (lf 3424567)) (node (lf 221203) (lf 1744981) (lf 132507192107217) (lf 3539315)) (node (lf 30239321546787) (lf 9224371956933029675162) (lf 8523800679) (lf 136354743648356)) (node (lf 7583703087) (lf 1859683) (lf 8658083953) (lf 7583703087)))) (node (node (node (lf 10000343173) (lf 12282388627) (lf 128108474179749) (lf 3195139)) (node (lf 954846693886673028) (lf 21878325319) (lf 7584194637) (lf 3342667)) (node (lf 14966595743) (lf 103367511432038939215151174) (lf 958563) (lf 3408255)) (node (lf 1384489) (lf 121510666338508) (lf 113643749955258445950943320) (lf 1384489))) (node (node (lf 92918464454789) (lf 135801968320663) (lf 9076870068535266394310) (lf 3211529)) (node (lf 819742003801809042) (lf 15906513101) (lf 69826572574767) (lf 3375457)) (node (lf 15100813471) (lf 53332287348761) (lf 2023651) (lf 131952670539816)) (node (lf 1044931881915957412) (lf 140202699612319) (lf 139654822969562) (lf 1044931881915957412))) (node (node (lf 3288473609) (lf 8523341879) (lf 66528037642281) (lf 3522845)) (node (lf 119307817394327) (lf 123159329734800) (lf 1974385) (lf 3285391)) (node (lf 6778331173) (lf 1117015867454570708) (lf 7852564565) (lf 2080894)) (node (lf 7449485359) (lf 123710025113761) (lf 140204578693311) (lf 7449485359))) (node (node (lf 12013723795) (lf 2105535) (lf 16040960235) (lf 3359035)) (node (lf 119857371898002) (lf 102762089264516544363790356) (lf 132507192074417) (lf 3424633)) (node (lf 56628540153895) (lf 6510321755) (lf 7986798647) (lf 136355548954736)) (node (lf 7583703057) (lf 7181492323) (lf 70927023743073) (lf 7583703057))))) (node (node (node (node (lf 1204357) (lf 11879653521) (lf 15772475619) (lf 141304358969585)) (node (lf 5704425491) (lf 1613893) (lf 16846250155) (lf 3350935)) (node (lf 1279072873855795220) (lf 121510330785941) (lf 132507057856689) (lf 3187075)) (node (lf 100616656707747) (lf 6510321749) (lf 16712130743) (lf 100616656707747))) (node (node (lf 13221601413) (lf 1499191) (lf 9003074083391570215076) (lf 3326211)) (node (lf 10256777031044749778962) (lf 1794253) (lf 7315693645) (lf 3391829)) (node (lf 14966841503) (lf 9076798002144061571270) (lf 974899) (lf 100065759117336)) (node (lf 89464347790445215167578120) (lf 53332690034719) (lf 113643749955257345633878072) (lf 89464347790445215167578120))) (node (node (lf 139277) (lf 1107989974220062870) (lf 9076870067985174806694) (lf 3244303)) (node (lf 18143619768341) (lf 14832738445) (lf 13503584176538450182190) (lf 3375461)) (node (lf 1335331) (lf 66526963769369) (lf 2056371) (lf 123157516910646)) (node (lf 385067) (lf 1843297) (lf 208914994790492) (lf 385067))) (node (node (lf 10805715081) (lf 11732696719070564040734) (lf 132506789404841) (lf 3408169)) (node (lf 720660063086346376) (lf 5704933395) (lf 111225898279995991999184976) (lf 3441009)) (node (lf 15369281699) (lf 14832853203) (lf 2007269) (lf 126458199326806)) (node (lf 11879702695) (lf 123709890896033) (lf 9445881521099734106302) (lf 11879702695)))) (node (node (node (lf 1089541) (lf 450611) (lf 107598678076773038304280644) (lf 17249067249)) (node (lf 10268876947) (lf 1459221259950268420) (lf 7584194667) (lf 3342661)) (node (lf 2080595991) (lf 121510330671253) (lf 9445818464107210014928) (lf 3416479)) (node (lf 127005875314855) (lf 761941) (lf 16577781975) (lf 127005875314855))) (node (node (lf 1122313) (lf 93696104730989123407855638) (lf 108203214782563847118798886) (lf 3449251)) (node (lf 118207768879251) (lf 5436448837) (lf 131957302051020) (lf 3424599)) (node (lf 2214797329) (lf 9076798002144061472918) (lf 13651122103079349665842) (lf 123155503644696)) (node (lf 97318121824421) (lf 12913153249393756520478) (lf 1153058410315284712) (lf 97318121824421))) (node (node (lf 148437157003280) (lf 66524279021593) (lf 57731273498665) (lf 3424531)) (node (lf 84628054252200188107210772) (lf 53331750395921) (lf 132507192058031) (lf 3359079)) (node (lf 12013854883) (lf 136904298930391) (lf 9224480056518695862450) (lf 1736788)) (node (lf 15704899755) (lf 106390194929471084095537184) (lf 69826438225983) (lf 15704899755))) (node (node (lf 14027071633) (lf 17114325167) (lf 136904835899561) (lf 3522861)) (node (lf 972865490711117960) (lf 14698602707) (lf 111225898279994892218925104) (lf 3391859)) (node (lf 15369281669) (lf 16846151899) (lf 8121147495) (lf 131956428636256)) (node (lf 16040583343) (lf 9445746397716005126304) (lf 9408965512754617893054) (lf 16040583343)))) (node (node (node (lf 4630618117) (lf 1466531) (lf 128108474425541) (lf 17248952545)) (node (lf 117108257235077) (lf 125358017388676) (lf 893035) (lf 3195211)) (node (lf 6375858207) (lf 9003002017000365523092) (lf 9445818464106941382832) (lf 3539325)) (node (lf 819750800968704162) (lf 1008927827197329612) (lf 2039929) (lf 819750800968704162))) (node (node (lf 1188963496839159812) (lf 105015642841239) (lf 135805324288167) (lf 3547567)) (node (lf 100615985488019) (lf 100344827939109294114897932) (lf 69826572574827) (lf 3277151)) (node (lf 10625756950164884619280) (lf 66526426882133) (lf 2007251) (lf 1376296)) (node (lf 128104447402121) (lf 123710025162911) (lf 1153058410180968664) (lf 128104447402121))) (node (node (lf 11678236816) (lf 1564735) (lf 66528037642341) (lf 3490073)) (node (lf 84122774184073) (lf 132506252353741) (lf 1080995317913796782) (lf 3359083)) (node (lf 55528088969251) (lf 123709622493337) (lf 8121131093) (lf 1884262)) (node (lf 1351139265060618276) (lf 141302345490653) (lf 14093884494345342271550) (lf 1351139265060618276))) (node (node (lf 82814444134824463330082835) (lf 1144019320927797406) (lf 7449976939) (lf 3473719)) (node (lf 745499) (lf 48933972369477) (lf 132507192107185) (lf 3252619)) (node (lf 56627600613411) (lf 1810525) (lf 8523800663) (lf 139653278580836)) (node (lf 62125695688745) (lf 6913040483) (lf 8658083937) (lf 62125695688745)))) (node (node (node (lf 11074084997) (lf 1466533) (lf 130307497435301) (lf 3219847)) (node (lf 1237015) (lf 1753287) (lf 925805) (lf 3457357)) (node (lf 10671579287) (lf 103367511432038939215151126) (lf 958547) (lf 3441023)) (node (lf 57728185999399) (lf 123160135106764) (lf 113643749955258445950943288) (lf 57728185999399))) (node (node (lf 92919001325701) (lf 855784546461073558) (lf 9076870068535266394278) (lf 3227913)) (node (lf 963857191877664914) (lf 14832738501) (lf 69826438324327) (lf 3408225)) (node (lf 10805780625) (lf 66526426882073) (lf 2023635) (lf 136350717116456)) (node (lf 1044928033423917192) (lf 140202699579551) (lf 1711438234930479196) (lf 1044928033423917192))) (node (node (lf 5435957257) (lf 8523341871) (lf 132506789404901) (lf 3178785)) (node (lf 119307280507017) (lf 131955422757008) (lf 62129856946257) (lf 3309935)) (node (lf 55528088969221) (lf 1117012018962530456) (lf 16712114405) (lf 125358553464916)) (node (lf 7449468971) (lf 123709890961617) (lf 140204310388927) (lf 7449468971))) (node (node (lf 7748434236364146507923) (lf 17248542897) (lf 15906726115) (lf 3391803)) (node (lf 2214813717) (lf 102762974726248130400632852) (lf 141303419363505) (lf 3449251)) (node (lf 56628540137507) (lf 6241869909) (lf 7986667575) (lf 139654083887216)) (node (lf 62125695639569) (lf 6913024035) (lf 8658034801) (lf 62125695639569))))) (node (node (node (node (lf 1335429) (lf 16174686377) (lf 15504007331) (lf 141304358969569)) (node (lf 1677893637) (lf 55531042086981) (lf 9224444023324234498218) (lf 3547567)) (node (lf 1279072873855746060) (lf 121510599237829) (lf 132507057660081) (lf 3219847)) (node (lf 127004935774371) (lf 6510321741) (lf 17114783975) (lf 127004935774371))) (node (node (lf 11074183301) (lf 34638441930791) (lf 1892455) (lf 3350935)) (node (lf 10256777044239291965458) (lf 1925325) (lf 893005) (lf 3424597)) (node (lf 8191210140627843104918) (lf 8191327264458147414166) (lf 811091) (lf 1245208)) (node (lf 89464347826474012186542088) (lf 69825498701911) (lf 141303956299993) (lf 89464347826474012186542088))) (node (node (lf 106501) (lf 31339772715033) (lf 1908841) (lf 3260687)) (node (lf 48929945346057) (lf 15906480269) (lf 132507192090855) (lf 3391845)) (node (lf 87650737709102135901454371) (lf 123709622509781) (lf 1859795) (lf 126456051843126)) (node (lf 352291) (lf 53332690018385) (lf 1711438234930479196) (lf 352291))) (node (node (lf 11879456905) (lf 12819292335) (lf 136904835915945) (lf 3457321)) (node (lf 972865490711134356) (lf 14430150867) (lf 111225898279995991999184944) (lf 3457393)) (node (lf 11342749829) (lf 16846135515) (lf 2007253) (lf 131955757547606)) (node (lf 16040468655) (lf 123709622460577) (lf 9445881521099733975230) (lf 16040468655)))) (node (node (node (lf 1409359877) (lf 3691405331) (lf 107598678076773038304280612) (lf 17249067233)) (node (lf 117108257235091) (lf 125908377247941) (lf 7584194667) (lf 3211591)) (node (lf 6375596059) (lf 9003002018649834406084) (lf 9445818464107210014896) (lf 3441021)) (node (lf 100617059360931) (lf 761933) (lf 16577781943) (lf 100617059360931))) (node (node (lf 13745036271621) (lf 93696104703966975552176150) (lf 108203214755541699262988326) (lf 3482023)) (node (lf 100615985504407) (lf 7315497029) (lf 130307833233612) (lf 3359067)) (node (lf 6509830169) (lf 9076798001593970114710) (lf 2023669) (lf 131951596797976)) (node (lf 92919941079177) (lf 123710025195735) (lf 1153058410315284696) (lf 92919941079177))) (node (node (lf 1302673) (lf 1405154423445192728) (lf 66528037642343) (lf 3277079)) (node (lf 84628054252200188107210760) (lf 62128917192721) (lf 140203907735727) (lf 3408231)) (node (lf 8338730055520019054755) (lf 123709622509721) (lf 2007157) (lf 1753174)) (node (lf 3288686629) (lf 106390194929469984315408416) (lf 14093889002893308969054) (lf 3288686629))) (node (node (lf 14027202705) (lf 17114325151) (lf 136905372803241) (lf 3359031)) (node (lf 1269787) (lf 14430134419) (lf 132507192107241) (lf 3424627)) (node (lf 1026913085091496068) (lf 14698569883) (lf 8121147479) (lf 139653010145376)) (node (lf 8781505959783715651750) (lf 9445746397715736690848) (lf 2105473) (lf 8781505959783715651750)))) (node (node (node (lf 2483200005) (lf 1466515) (lf 128108474425509) (lf 1157564758855909600)) (node (lf 14295441557) (lf 1630279) (lf 7584194661) (lf 3244363)) (node (lf 10805829783) (lf 1761367) (lf 9445818463007429755056) (lf 3359103)) (node (lf 1035923583082487970) (lf 123160135155924) (lf 70926620893241) (lf 1035923583082487970))) (node (node (lf 1188972292932182020) (lf 105015642742935) (lf 128108608413863) (lf 3383707)) (node (lf 118209782145171) (lf 14027432133) (lf 69826572574823) (lf 3293535)) (node (lf 10805829785) (lf 48934106603545) (lf 2007219) (lf 116559507521576)) (node (lf 128104447385737) (lf 140202833862815) (lf 17114816747) (lf 128104447385737))) (node (node (lf 1187857) (lf 4228309039) (lf 62129454227497) (lf 3522841)) (node (lf 119307280507029) (lf 132505178579089) (lf 1144046262788374702) (lf 3211631)) (node (lf 6778298403) (lf 136903762026649) (lf 958565) (lf 1966192)) (node (lf 1351139265060569100) (lf 123710025212065) (lf 141304358985967) (lf 1351139265060569100))) (node (node (lf 10134659219) (lf 1564849) (lf 7449960491) (lf 3522871)) (node (lf 120407194820755) (lf 48933972254741) (lf 141303419363561) (lf 3375481)) (node (lf 30239724216359) (lf 53332555817045) (lf 8523800631) (lf 136354877866086)) (node (lf 3288670225) (lf 7181475939) (lf 70927023808625) (lf 3288670225)))) (node (node (node (lf 13221568645) (lf 1351829) (lf 9003074085041039229124) (lf 3227907)) (node (lf 30238247673875) (lf 1884359) (lf 7584194637) (lf 3178833)) (node (lf 12819095707) (lf 122610110881991) (lf 958515) (lf 3506559)) (node (lf 57728185999397) (lf 1826911) (lf 113643749955258445950812216) (lf 57728185999397))) (node (node (lf 92919001391241) (lf 1107989974220161190) (lf 8781695141208057757862) (lf 3326217)) (node (lf 963870386419859607) (lf 15906480325) (lf 69826438291503) (lf 3440993)) (node (lf 123705863905425) (lf 66526963769429) (lf 2023603) (lf 1490998)) (node (lf 1044931881915957384) (lf 1008928926708973726) (lf 208915800162412) (lf 1044931881915957384))) (node (node (lf 3288604689) (lf 8523341855) (lf 136904835916005) (lf 3359011)) (node (lf 88520954912905) (lf 1728595) (lf 62129856946225) (lf 3342703)) (node (lf 6778298373) (lf 6376104027) (lf 16712114389) (lf 131955623329876)) (node (lf 4228243495) (lf 141302345474265) (lf 140204310257855) (lf 4228243495))) (node (node (lf 1220629) (lf 2105521) (lf 16846266603) (lf 3440955)) (node (lf 2214813709) (lf 102762974726248130400518164) (lf 132507191877809) (lf 3473785)) (node (lf 56628540203047) (lf 761947) (lf 17114800375) (lf 56628540203047)) (node (lf 11879702697) (lf 15504023779) (lf 8658034785) (lf 11879702697))))) (node (node (node (node (lf 1335443) (lf 132503030800529) (lf 15772442787) (lf 17249067257)) (node (lf 5704458261) (lf 55531042021381) (lf 1941613) (lf 3178821)) (node (lf 4228128799) (lf 121510599237781) (lf 141303419314353) (lf 3375485)) (node (lf 100617059377319) (lf 794717) (lf 17114783959) (lf 100617059377319))) (node (node (lf 13221666949) (lf 93694038668630720082395158) (lf 61029942616103) (lf 3416479)) (node (lf 87421443301523) (lf 1925339) (lf 132507057873125) (lf 3490133)) (node (lf 1318945) (lf 9076798002144061571222) (lf 811059) (lf 116558433779736)) (node (lf 89464347826477860678582280) (lf 53332690001951) (lf 141303956185305) (lf 89464347826477860678582280))) (node (node (lf 13691363460) (lf 66524279136297) (lf 62129454243941) (lf 3326223)) (node (lf 48930482233353) (lf 1712209) (lf 140203907735787) (lf 3424613)) (node (lf 11208532131) (lf 136903762043093) (lf 1859763) (lf 131953610063926)) (node (lf 876587) (lf 53332689952801) (lf 2089087) (lf 876587))) (node (node (lf 14026940553) (lf 12819292319) (lf 136905372803301) (lf 3522857)) (node (lf 972861642219094152) (lf 14698586323) (lf 111225344864161882050265136) (lf 3482023)) (node (lf 15369314469) (lf 14832853147) (lf 2023543) (lf 136353804124246)) (node (lf 12819226791) (lf 9445746397716005191888) (lf 9445881521099197104318) (lf 12819226791)))) (node (node (node (lf 2483101701) (lf 417827) (lf 107598382910851810972958756) (lf 17249018097)) (node (lf 14295408787) (lf 125908377182341) (lf 7315742821) (lf 3227975)) (node (lf 4228112407) (lf 9003002018649834406036) (lf 8892402629997261095088) (lf 3473789)) (node (lf 127005875298467) (lf 123709890978005) (lf 16577650871) (lf 127005875298467))) (node (node (lf 22541666164741) (lf 93696104730989123407757334) (lf 108203214782563847118569510) (lf 3490053)) (node (lf 118208171548823) (lf 5167947789) (lf 1957999) (lf 3211615)) (node (lf 6509830161) (lf 1777753) (lf 2056437) (lf 136349643374616)) (node (lf 128104447402149) (lf 140202833862875) (lf 1121531563521933528) (lf 128104447402149))) (node (node (lf 1433745) (lf 172627486720042) (lf 62129454243881) (lf 3326231)) (node (lf 84628054252200188107194376) (lf 1513262256791060496) (lf 140203773485287) (lf 3457383)) (node (lf 1351717) (lf 136903762043033) (lf 991349) (lf 1835104)) (node (lf 7315267627) (lf 123710025212121) (lf 14093889002893308969022) (lf 7315267627))) (node (node (lf 7674638256168252833928) (lf 140200551833775) (lf 1117020816129425576) (lf 3408183)) (node (lf 253979) (lf 14698569875) (lf 141303419363565) (lf 3473779)) (node (lf 1368103) (lf 16846119067) (lf 8121147447) (lf 131956697071716)) (node (lf 1450033) (lf 9445746396616225063072) (lf 8658083961) (lf 1450033)))) (node (node (node (lf 78582687194285503361908741) (lf 12282388643) (lf 130307766132901) (lf 3162371)) (node (lf 14295408773) (lf 21878194247) (lf 7584194661) (lf 3260747)) (node (lf 12819112095) (lf 48934106587207) (lf 974965) (lf 3383707)) (node (lf 1035927981531652258) (lf 123160135155916) (lf 66527500640313) (lf 1035927981531652258))) (node (node (lf 84122371432581) (lf 135802505322647) (lf 131407143526599) (lf 3178761)) (node (lf 118209782210711) (lf 14832771277) (lf 62129856897071) (lf 3318163)) (node (lf 123705863954585) (lf 66526963769431) (lf 2056439) (lf 117659019165736)) (node (lf 792726454291169416) (lf 140202699612375) (lf 17114816731) (lf 792726454291169416))) (node (node (lf 5435957261) (lf 4228309023) (lf 66527500738601) (lf 3490077)) (node (lf 88520954929289) (lf 132506252353681) (lf 1144045712696983726) (lf 3244399)) (node (lf 2751766533) (lf 136904298930329) (lf 958549) (lf 2031736)) (node (lf 4228259887) (lf 123710025179297) (lf 141304358887615) (lf 4228259887))) (node (node (lf 10403111059) (lf 1564833) (lf 13355938164705535475754) (lf 3178809)) (node (lf 14631026843) (lf 102762974726248130400632900) (lf 132507192074449) (lf 3408249)) (node (lf 56628003282983) (lf 6510321755) (lf 7986798679) (lf 139653412798566)) (node (lf 7583703081) (lf 6778806307) (lf 70927023808609) (lf 7583703081)))) (node (node (node (lf 10000375941) (lf 2007205) (lf 9003074085041039229092) (lf 3252619)) (node (lf 30238650343447) (lf 745549) (lf 7315693645) (lf 3244369)) (node (lf 12819095703) (lf 122610110881943) (lf 974947) (lf 3539327)) (node (lf 57728186064937) (lf 53332690034775) (lf 113643491687329514818043960) (lf 57728186064937))) (node (node (lf 83572548509828) (lf 1107989974220161174) (lf 9076843046387410583718) (lf 3162383)) (node (lf 963870386419851410) (lf 13758931085) (lf 13503521126143666995246) (lf 3490145)) (node (lf 15100813465) (lf 53332287332377) (lf 2056419) (lf 116560447045686)) (node (lf 1044931881915941000) (lf 1144037465621479582) (lf 208915800162396) (lf 1044931881915941000))) (node (node (lf 5436088337) (lf 69823216672815) (lf 128108608659625) (lf 3227943)) (node (lf 119307280490633) (lf 5839167571) (lf 62129856716849) (lf 3375473)) (node (lf 11342749859) (lf 12765570287955625000986) (lf 2040053) (lf 136353669906516)) (node (lf 7449468967) (lf 123709890961569) (lf 140203773386943) (lf 7449468967))) (node (node (lf 1677893651) (lf 2105505) (lf 15906726059) (lf 3522875)) (node (lf 6241394715) (lf 121510599237843) (lf 141303419347177) (lf 3506553)) (node (lf 10846928735012546469922) (lf 53332555767885) (lf 16712130791) (lf 10846928735012546469922)) (node (lf 132503030849705) (lf 15772459235) (lf 8657969249) (lf 132503030849705))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d3c3bec3370e99 0xcdc1a187288eff 0xde41cf83ca8f03 0xb241c283cc86f3) (w 0x5f425b842a870b 0xbe428d82fc873f 0x57c0b2800885f3 0x1d4c0c5873285fb)) (q (w 0x17823c1c44908ae 0x121626384850a72 0x1c243c2c70b0ded 0x16f43c4c59b0f0f) (w 0x9b416b80528f17 0x65a3c6c5fd0e9e 0x1e3e0de81bf028e 0x1144289873300ce))) (q (q (w 0xfb23c8c753088a 0xcbc3bf82d70282 0xdc416a82a88f27 0x121c1b98511090a) (w 0x16f42df81c101da 0x19e4384824f04a2 0x1bd437b86350c4e 0x82c3c887930b32)) (q (w 0x9b413580530412 0x16142c385670a76 0x162439e85e704a6 0x17842be87570a9e) (w 0x12b4153839885ab 0x1c942348353090b 0x167c12382490e66 0x170c38486270dee)))) (q (q (q (w 0x121c22283730582 0x144428983ed07d6 0x1e3410487930282 0x1d3c136826b00a6) (w 0x179c2a782d50bfa 0x15f43ab85870ace 0xb562f085890e7a 0xa8430e86f30d29)) (q (w 0x1c2c35145678002 0x1e4637386c88d47 0x187e000861f0c39 0x12c30c87050c81) (w 0x3c407787958002 0x1e5e0828103008a 0x5b23ccc46d0b55 0x19b23cdc003000e))) (q (q (w 0x1c5c365479d8e2e 0x103421586c30f3f 0x15e41f9815902f2 0x1e8e3ce86f48f43) (w 0x16b23d2c2d707d5 0x1c223d3c3550aba 0x157c3cc47a98e16 0x1eb631886a68f57)) (q (w 0x10323d7c34f0e99 0x9a42f247b18942 0xb7c3a547b38b12 0xcb4392874d0f4e) (w 0x8c416e82450136 0x1bac339852b0452 0x1b3436786270c5a 0x1d442aa83f30856))))) (q (q (q (q (w 0x16ac399846702f2 0x1bae2bc855f0f56 0x1baa3c7c03d0f1d 0x15f42f282530416) (w 0x13243a9829d095e 0x1bae3d9873d05aa 0x9b4102878f00a5 0x1ed61f6874e8f1f)) (q (w 0x17f43c687b7865e 0x1e362a7859b0b3e 0x17f40a0c1410e9d 0xaa23c6c59b0f1a) (w 0xfb41f482d3071e 0xccc029874b0272 0x1d3419787930efe 0x1dfe01e872487db))) (q (q (w 0x1e4e2a783ed0b3d 0x14a3dcc3870795 0x1ef609a87bb8276 0x9b4029854f0f19) (w 0x12c31286468f1b 0x1ec2323c6910c4b 0x53c0b3875107e6 0x153c3a981b70f63)) (q (w 0x53400447bf8eae 0x1ec42a2854905da 0x1c94050874d065a 0x400587bf007a) (w 0x12c320861b0c32 0x9440e080710216 0x5f40bd8733049e 0x8a404d816f02f2)))) (q (q (q (w 0x154104820b0456 0x19e4362826d00a6 0x1bdc31a86270cda 0x94c2ed878d0dea) (w 0x1d4c2bc829d099a 0x5ee3ab854f0992 0x2840bec20b0459 0x4ec3df872502de)) (q (w 0x1d4c2bc828100c6 0x6fc23487508c37 0x65c215815f07e6 0x1cf42bc87bf02de) (w 0x1bd431a86cb0ea6 0x1e3637b86270d8a 0x15e421585270459 0x81c01e878c8f63))) (q (q (w 0x1d34103861a8f1b 0x1b1437a86350cda 0x1d5c3c986f70c4e 0x186e3a9873d0af2) (w 0xd431f87030c6d 0xac06640358096 0x81414087bf024e 0x28419d87b102de)) (q (w 0xa02066c7570ea6 0x1c9431bc205026a 0x1d3430d8053019a 0x1bd431a86cb0cda) (w 0x194c37b86270d8a 0x1d5c3c986ff0c62 0x3363a9873d0af2 0x13cc0d0814f083d)))))) (q (q (q (q (q (w 0xa0230dc1ef09f2 0x1efe30d86ff8f7a 0xfcc05087510e4a 0x1ccc0bc842b0f62) (w 0x19b43658665019a 0x1bd437e86350c5a 0x14e42c3874d0f26 0x12bc0bd85e50a5a)) (q (w 0x1cf42bc84c7099a 0xb5426487530f66 0x14aa066c6eb0eae 0x18d416e817b8dd2) (w 0xcbc1f687070646 0xfb62a785990b7a 0x140108197036d 0x1d3c3d282c3008e))) (q (q (w 0xfcc25083ed0bfa 0x4ec105806f0ea2 0x13dc234878d007a 0x176c136878f00a6) (w 0x1ccc39282050dfe 0x1d5c06682470492 0x1ecc39e85790dd6 0xa7426384cd095e)) (q (w 0x33616a84c90ea6 0xa02161c2690f1d 0x81416186370f76 0x15f42ad85aa8587) (w 0x114422587570ea2 0x11143a982c30e66 0xfb615e82908587 0x107a2edc38b0b7d)))) (q (q (q (w 0x100431bc42107da 0x24404586cb8012 0x1d32375c563012a 0x1c5c383478d8666) (w 0x1ba629585bf0dd2 0xb5426484cd0585 0xb9419140cd819a 0xb562fe859c8587)) (q (w 0x10aa3c7c33b0e99 0x146428b879382f2 0x1ece37d86aa8f4b 0x19c23ddc5570e95) (w 0x5ac00447c18df6 0xe941e547c382c6 0x46c03b80b88f8b 0x1f263cf86f48f8f))) (q (q (w 0x8fa3e5c6fb0df1 0x2843a647cd8422 0x1f4638b87148f9f 0xc4233ac6330ce9) (w 0xa3c04b84210b4e 0x152410a82130012 0x1f4436f47d38a8e 0x1f5e27285cd0fab)) (q (w 0x17043ecc7a90dc1 0x12d41c3849b09ca 0x181c30887590e9e 0x1d540fb87db8bda) (w 0x11ac23387530e66 0x153c3ab844508ba 0x1d3a3eec5550ea2 0x17341d287df8c22))))) (q (q (q (q (w 0x15f43ac85ed0a2e 0x153c3ab85810e9a 0x17041c387de8fc3 0x1d523f1c5ed0e0e) (w 0x1f8425a87e58c1e 0x1d4c3f186350e2a 0x16bc2be857f0eb2 0x107c21084870612)) (q (w 0x25c00484010fba 0x1d2c3e98221011e 0x1d5c2aa87510aae 0xca238ac54d0a9e) (w 0x181c3ab47d385ca 0x1c2c35d47dd8a9e 0x1f8e1e587e18e12 0x126c1c3812d0b82))) (q (q (w 0x1d341d2860f0eaa 0xcbc1a883470e9e 0x1d2c2a787570bda 0x16bc3ee87590aae) (w 0x1f762a787570a9a 0x1f6a3f3c3550b5d 0x1c923edc1f7089e 0x1d5c2a687e70fba)) (q (w 0x1f762ab874b0a9e 0x169c3f4c4190621 0x183c3ed87548fd7 0x1afe36086be8fb7) (w 0x1f723edc7db0ea5 0x1f0c04782e90fd6 0x1d442ab874b0e2a 0x15342a787570aaa)))) (q (q (q (w 0x1f742bf87da8fbb 0x1d4438a81670e66 0x1c562a785550eae 0x1f6e2bf845d0b55) (w 0x8c4076809b00f5 0x18ac33d867104a2 0x174438c871b0c4e 0x1d3439e83a502f2)) (q (w 0x15f42c085830eb2 0x1e5a338c51d0a2e 0x7140e182cd0202 0x94412783cd03aa) (w 0x19e435d86690cae 0x18d4313862d0c62 0x1c1c384870f0e22 0x1d5424d81f70b82))) (q (q (w 0x16ac2d68467065e 0x1f6c3a9851d0ce2 0x153438a85550ea2 0x15f42d54101870e) (w 0x17cc3aa875908ce 0x1d4438a854d0bfe 0x12bc2f446318aaa 0x1b841e584e5073a)) (q (w 0x1c242dc86270d76 0x7dc1cb85c1054a 0x152c3aa83650936 0x1054233832f0626) (w 0x16ac2d684450832 0x15543a887150a9a 0x105631883870786 0x160c3ac82590e79))))))) (q (q (q (q (q (q (w 0x40412984150afa 0x4060a782e90c62 0x40220ac7e90b65 0xd543a78725025a) (w 0x59c399841506a2 0x153411085550ea2 0xba404782150e2a 0x151418084208203)) (q (w 0x90408f80ba882b 0xa9c1cb4635847a 0x108c18982c10956 0x242338351051e) (w 0x152410985ab0b5a 0x1f0c110853d0a8e 0x1c542a685550ea2 0x1c1434946578202))) (q (q (w 0x19c602582a10c82 0xe9c3eec4b70962 0xe141e584e5059a 0x1aec3708379079a) (w 0x7dc2e087090c4e 0x108c3998755090e 0x100423584670ea6 0x18c41c387510fb6)) (q (w 0x111438a854d0aaa 0xc243a7874d025a 0x16b41978351068e 0x87438a854d0b56) (w 0x25c00480950e4a 0x1742080c1010cae 0x1c6c318837984b2 0xce418d86ab0c56)))) (q (q (q (w 0x28428d8517074a 0x19b438b86de870b 0x12d42f8822b09ca 0x1d54122849b03ee) (w 0x1d4423584670e66 0x147428b855504b2 0x1d3c1a885b3088a 0x1d3439e80a1070a)) (q (w 0x16042c187590ea6 0x1c94080857d0afe 0x1c542a68657012a 0x16041a385ac8203) (w 0xe9e2a38420870b 0x16ca080c1010f75 0x160c2d6454d88d6 0x18c610285128c57))) (q (q (w 0x1ccc3a884690ea9 0x19b637d86c68caf 0x166a355c2e900f5 0x1a8c37b46bb889a) (w 0x1b7e04786aa8d8f 0xc3a3ddc08b00f5 0x1c2c36247e985ce 0x1fbe0fe80528fdb)) (q (w 0x19a2362c7850d89 0x1962334c70f0dce 0x61c0de46598c66 0x99411d47f183fa) (w 0x45e08b80528fe7 0x90a3fac6c10e21 0x1fcc13287f78a7a 0x178a3fcc1870fe7))))) (q (q (q (q (w 0x6da3fdc2690b12 0x1b9c38747fd8306 0x75433485bc8fff 0x200625085bc8cd3) (w 0x189e31386f70b31 0x16ba401c62d0df9 0x9c411f48058ab6 0xff420e42718b12)) (q (w 0x16c429685b2900f 0x16ce0ff81bc8b63 0x14a404c5830b5d 0x51c0df480b830e) (w 0x9b4029480d837a 0x1f44383480f84d6 0x1672409c5d11023 0xe942e84815866e))) (q (q (w 0x20662c4823e902f 0xa8240dc1670441 0x100420f481d8d26 0x208625a84e2903f) (w 0x8aa411c205037d 0x1a92412c57504b2 0x209e38686a58df6 0x20a60f481e50379)) (q (w 0x1032415c2df0635 0x166a416c55107e6 0x14a417c5f50ad2 0x178a418c2090402) (w 0x14fc2f1483384d2 0x20de0498310906b 0x1c1a41cc1ff00a5 0x2b4029483b8f3a)))) (q (q (q (w 0x13142018438907b 0x21062b4859c907f 0x15840b4828f0841 0x2116146830c9087) (w 0x1664423c7870b79 0x212e22984951093 0x213609d82030501 0x16aa354c7170d51)) (q (w 0x213e2ad84670c1e 0x16fa400c5551001 0x5e411448519022 0x145c2d148538af2) (w 0x2c412045a18b42 0xaf400e82908b47 0x6ec42ac41f0842 0x2166421816910af))) (q (q (w 0x8a207cc11b01f1 0x1a5a08dc17504aa 0x6a2310c2a10c42 0x35c0db469782ae) (w 0x216e22f841e81af 0x8fa42ec34f0b59 0x1dc07c485f8162 0x3e6058832880ef)) (q (w 0xa82430c3f30815 0x2d412046958d2a 0x219622d841e90c7 0xb7c2cf86c705f5) (w 0x62c11e46c78ada 0x21a63d1859e90cf 0x1992435c0ab00f5 0x200c332462d8c5a)))))) (q (q (q (q (q (w 0x200e12982808ccb 0x12a436c3f30851 0x18cc32a46418c82 0x155424a85bc8c67) (w 0x194e3fa86528cab 0xf32364c7ff0d91 0x11ac21047ff825a 0x2842bd822a90df)) (q (w 0x21ce0c1863490e3 0x16f443ac7d909d5 0x14bc307879890ef 0x209c17d47998a6e) (w 0x21ee2ab85c310f3 0x21f604f809d0f29 0x1bcc30e807f0001 0x21fe1c082fa8c3b))) (q (q (w 0x1b2420648818aae 0x220e2aa85270b86 0xc42442c5370479 0x221e2b282210a92) (w 0x209e44088270b7d 0x8fc0d6852d0441 0x1e142ce41ad8476 0x79c08b47858e12)) (q (w 0xc3208bc241047e 0x1a6415048898a76 0x222e1c385be8d33 0x18c00c80dd007d) (w 0x1ddc2bc874881bb 0x161426484388e93 0x18ee379863a8eef 0x223637c86fb0dc5)))) (q (q (q (w 0x2344c6f30d11 0x166230bc7030c2e 0xb52447c56d0bfa 0xff43bb48918f0e) (w 0x22563c285be9127 0xe5244bc5ef0ad2 0x166a1cac39b0546 0x16fa1cdc5fb08b2)) (q (w 0x1be637c86fb0e1a 0x1a9e35387f50b89 0x179e2f485370bcd 0x17122f4c03d00dd) (w 0x62c26947858f0a 0x17942a18481047a 0x1fba3fac5890bce 0x11443a947ef8406))) (q (q (w 0x99402948998e66 0xd84191489b84ce 0x12bc2e7489d86c6 0x2b4405489f84a6) (w 0x1c22405c23f047a 0x7421046278c4e 0x228616f82fa8e13 0x228e2b6856f0e81)) (q (w 0x1cae19e83410e55 0x20d626488350eed 0xcaa322c6d90c89 0x9ca192c3250a76) (w 0x196a195c04f009a 0x196e025863f0e06 0x1b6630584c90a19 0x167c452c7870b85))))) (q (q (q (q (w 0x52e0a5854a914f 0x22a62b5844d0b31 0x22ae15b82c10a21 0x20ba456c7870b75) (w 0x21e42df48af88b2 0x17ec2f7877a90f3 0x194632880ca8ef7 0x22c62c780b7047d)) (q (w 0x22ce19983410e51 0x1b5245ac7d10de9 0xa8425f86930e0a 0x29c177807a8543) (w 0x5ee38b817a8d27 0x1e1245bc0b5047d 0x1c5c33c47858ad2 0x19fe342867e8cf3))) (q (q (w 0xe0419e88910b75 0x115c22c876e9123 0x22e601c81b68edf 0x12a30cc6190001) (w 0xfcc21546458c8a 0xa0245ec4b51177 0x1f6a45fc2690c16 0x15741c247db8ab6)) (q (w 0x1f362c187cc870b 0x16aa460c55d0fcd 0x156c2a648c38abe 0x209610588248a9b) (w 0xb52416c4491059 0x15e41cf42d58a9e 0x223e19b888e873f 0x225a1cdc54f0735)))) (q (q (q (w 0x15743f548978a9e 0x1e8622587a08fd7 0x1e12363c3330d8d 0x155c37c47858a9e) (w 0x212e2aa884a918b 0x5a000c6230001 0x18a400b46238c5e 0x18a6321804a802f)) (q (w 0x1ca025c63f0095 0x1924039462f8c96 0x51632e814480e7 0xd7a159c69b0565) (w 0x1b4c23b435f8d5a 0x18fe376852a88ef 0x14aa321c6f10a55 0x1c5c039452b8dde))) (q (q (w 0x51638b814480e7 0x11da1afc71706bd 0x1b9c36744778e2e 0x192e37386e48c93) (w 0x188a159c6e70565 0x1c2c33d46238d82 0x5e37d80168cbb 0x18fa317c6fb0c5d)) (q (w 0x1a14335463f8df6 0x199e34286668cd7 0x1862025c7030095 0x1c1440e46198e0a) (w 0x1a16379868e8cf7 0x1ad232fc6f30cbd 0x1a0c31e468f8d6e 0x193e341864e8c7b)))))))) (q (q (q (q (q (q (q (w 0x2340c6830d01 0x153c44740018d06 0x1a6e2a986c68d07 0x212a356c5ef0f09) (w 0x14e422046b58bf6 0x1584211443d887a 0x1b0601c806e8d6f 0x152a363c08d10d5)) (q (w 0xa72367c56107fe 0x1b4e19283270b16 0x1c92372c3430e49 0x150418746e78f1e) (w 0x15d411446ed8a5e 0x1bc623085a88ddf 0x1bce22e83fd0c6d 0x1e5237dc17110f9))) (q (q (w 0x5d437d47038386 0x1c1623085aa8df7 0x752385c2c90ce1 0x1ca38bc1f50086) (w 0x692039c2e3013a 0xfec0a24785805e 0x4c40674145838a 0xea433841318062)) (q (w 0xfcc216481d8742 0x212e2bc81790896 0x21ae2b884b50b9d 0x134a40bc573102d) (w 0x7a426a488f83ca 0x262463c439087e 0x232e00388c9800a 0x23361fe845d083d)))) (q (q (q (w 0x21fa467c1e70329 0x2ea43fc33f010e 0x56420648d180ea 0x232e465822091a7) (w 0x235614a84af0871 0x1cf446bc5830b55 0x1f563ea84e491b3 0x3b6076839d06e1)) (q (w 0x1f5e22784b50fad 0x103246dc25d0ba1 0x1732244c48907ea 0x10ea46ec4b50ae2) (w 0x12e42e748df895e 0x4242e848e184b6 0x44446d4107820e 0xdd41d0835e8213))) (q (q (w 0xd7417d411185c2 0x424065437585c2 0xdd41af4109820e 0xdd617080f306f6) (w 0x69a1bdc1570c31 0xfec21648db83ee 0x68400781a691c7 0x239609783cc801f)) (q (w 0x19020a9c1530819 0x8fa12fc26104be 0x33a473c31b0136 0x6a2474c0310256) (w 0x9a411e48eb83ea 0x8aa476c5890422 0x1bec11548ef84ae 0x5c40d0422b8452))))) (q (q (q (q (w 0xbc34b46fb82a2 0x10a234bc6fb0c3e 0xfdc0a946fb8962 0x23c624d85bc82a7) (w 0x1684479c6f70f52 0x2066134881891eb 0x173a02ec05d019d 0x63c21d40cf84b2)) (q (w 0x178247bc58d080a 0x23ba47cc4c70b6a 0x46a477c20b013e 0x7640d0411b8416) (w 0xfd446941d983be 0xcf41c0889483bf 0x211c2ce48fb8a9e 0x1c3435282f891fb))) (q (q (w 0xbec290859c91ff 0x176c38686a50f96 0xd042a780870716 0x3cc08849018496) (w 0x1d2c48087248223 0xbbc10a854a9203 0x95c12a86289207 0xc6c06183ca84ab)) (q (w 0xb7c2b983a51102 0xb243ee40c38702 0x1f7627584e5059a 0x241607781290205) (w 0x22450c3351141 0x242610a89078426 0x21da485c2110441 0x235a43bc49b03ee)))) (q (q (q (w 0x7a40c9490d8abe 0x15fc21f8439121f 0x244e25088d29223 0x21c1c588ff0bb5) (w 0x23542e648ff8aae 0x15cc35487d10632 0x16f43ec84e291ab 0x15cc1d285cc922b)) (q (w 0x1e4438785bc922f 0x139248cc9130942 0x2248dc5bd0fb2 0x90248ec2170432) (w 0x12440ef491f8422 0x8fc0c8883c83bf 0xa4a248c89b047a 0x2e2490c30f004e))) (q (q (w 0x191c14b4923822a 0x249e2af85ac924b 0x10ac21481771249 0xa5c3428694924b) (w 0x24ae108823c9253 0xa5a103c2071071 0xb0a41cc6190d1a 0x1082496c581068e)) (q (w 0xe2c43c492f82ce 0x1c3243cc557010e 0xa3c00449318c7e 0x24d62a4830e9267) (w 0x24de04d839d0da5 0x24ca49cc3fd087d 0x88444382150426 0x24ee3ea89169267)))))) (q (q (q (q (q (w 0x11ac110853d0b55 0x84c439493d82ce 0x20862fc882090e7 0x1a2a49fc49709c9) (w 0x11942d549418002 0xa414849438afe 0x142c0f284d6928b 0x119c20e82b50a2a)) (q (w 0x1c2e166870a83cb 0x24c188801d01cd 0x252604d8324928f 0x2fa4a5c2e50619) (w 0x253607480eb00ea 0x23344a2c9450839 0x48403a80b8929f 0x102a4a8c3290646))) (q (q (w 0x25444349538506 0x255e456859892ab 0x111c45e49598a3e 0x15c425a886c917b) (w 0x1f841e4495b888e 0x1194220495d8b76 0x1ee609687b892bf 0x258600e80290375)) (q (w 0x9600c80250375 0x209a3f1c7e30b7d 0x19c2413c2df0702 0x13a2259c4b90966) (w 0x16f225cc44f096e 0x119c2d549638be2 0x21d42e249658ab6 0x21d623585aa8b8b)))) (q (q (q (w 0x9c24b3c55b0b06 0x9c62f385430242 0x9a441884f91066 0x25a62c187a69067) (w 0xb7c043838b10f5 0x25b609080be92d7 0x25be2be86070f4d 0x25c62bf845d1009)) (q (w 0x25ce1a78581124d 0x1a52378c57f0de1 0x16fc2de82b106ee 0xff4200819686ef) (w 0x25de235880492eb 0x25e62be86030f55 0x25ee2be8607124d 0x64a3eac7d50b9d))) (q (q (w 0x1ddc220840503ce 0x1792220c4c9106a 0x150417680b9023e 0x20d61d88323064a) (w 0x1e524bec581109d 0x22820b8c17502e2 0x124c2de41758716 0x25fe1a385ae8f2b)) (q (w 0x20b44c0c6c50b3d 0x261616385129307 0x10aa4c3c1871255 0x262642981790a4e) (w 0x262e2b584510b35 0x13aa449c45b1125 0x38a4c6c05900b6 0x100c21d40a7814e))))) (q (q (q (q (w 0x8140dc498f898a 0x264e32f86289323 0xf2c03081130c51 0x39a4cac1d7079a) (w 0x178a4cbc0eb022a 0x10324ccc4d104d6 0x1a1c14446c58d8a 0x163424846178c2e)) (q (w 0x684332859e8923 0x266e1be85be8ccb 0x16724ccc5851331 0xd243e9499d8686) (w 0x90a4cfc0b10b1e 0x7f444d8053015a 0x1b142cf42438406 0x8ea362c5230a4e))) (q (q (w 0xe4029423b8fee 0x8f4004811f03d6 0x10fc2a384050482 0x1fde0c5846512be) (w 0x26860b481610011 0x10ec19085470481 0x257e0c5846512be 0x100c11e85d709a9)) (q (w 0x86443145d78a8e 0x268e1c387e290c7 0x175c3fb84fb0379 0x250c0c58465086e) (w 0x6e403281ba886f 0x175e21a829c89f7 0x1fde072801901d1 0x9024d2c04101d1)))) (q (q (q (w 0x17324d3c217031e 0x111c25a8821078a 0x1c3c32587070fa2 0x100c2628442878b) (w 0x1c2c26f84769353 0x26ae059823e88ef 0x3224d6c7a91001 0x4642f240c98ca6)) (q (w 0x466029880f0502 0x86444d89ab00a5 0x176e2ab85da8ca7 0x183c3ae49ab8f52) (w 0x1dae307876a8ebb 0x209a45ec5711179 0x13841e448278aae 0x1c743d486bf0b76))) (q (q (w 0x13744ae49af8e32 0xe944d7891709be 0x111c20644dd8bfe 0x137e2aa849507e6) (w 0x178a461c6071185 0x21ea4aec26b099a 0xb7c043838b0942 0x19b43868800935f)) (q (w 0x23c00449b189be 0x96443549b3861e 0x26de3078764936b 0x21c1c586a705f5) (w 0x125448d46a78aae 0x96440b49b98aaa 0xf2426d89169377 0x1c3435e871b0b76))))))) (q (q (q (q (q (q (w 0xcc41c08557074a 0x26f60b481be89b7 0x24ee22384b51275 0x1792120c18b0481) (w 0xc4a4dfc5ab0a5e 0xc4a4e0c2e900ea 0x6c0de49c38a8a 0x9bc11e49c58372)) (q (w 0x1f842e0426f830e 0x1f860968387079a 0xc4418782bb0525 0x272636485c0938f) (w 0xc3c14183730816 0x152411049cb8622 0x21d24e6c2e905fa 0xc742f048758ab6))) (q (q (w 0xc763bb84c90536 0x6400e83a70441 0x10ec29885ae874f 0x1dde0c5858312be) (w 0xcb24afc55d12fd 0x21ca196c2ed016a 0x16044af4873800e 0x25fe4d6871892bf)) (q (w 0x273e20281850875 0x65a408c81110d5 0x6fc21081e307fa 0x1400c8025004e) (w 0x107c18483ec93a3 0x24f429c89d10842 0x11ac2a6887502ce 0xe40df43ed8abe)))) (q (q (q (w 0x152419140398406 0x6ea4e8c23d127b 0x14a4e9c4fb007e 0x1fc2458c89b1162) (w 0x253a4eac04f007e 0x10e446382a508f2 0x6c0dc494f87fa 0x1fc40c381fd13aa)) (q (w 0x24e622f89388fe3 0x24a61d283a11251 0x24e245cc2031171 0x107a49cc18b0b1a) (w 0x1d9a4eac5390a5a 0x11da4ebc75f05ca 0x18c020447789c2 0x3a2270c0e501ce))) (q (q (w 0x2766026803d017e 0x1d624a9c9530619 0x1b242e149db8afa 0x277e2ff85c093bb) (w 0x2fa4f0c11f0179 0x11b42d849e3932e 0x279e0b2822093cb 0x27a60df81e3032d)) (q (w 0x3a2093c12701c9 0xd841e049eb80ea 0x21c433a864293db 0x1a6414b86fa8c87) (w 0xb8417180010d22 0x1bee2ad88cc85c3 0x2022466c55f1215 0x18443b548098abe))))) (q (q (q (q (w 0xcb62c7832c8ed7 0x1b1a431c58f10c5 0xff443246c785da 0x3e62c780f890cb) (w 0x2572137c58904dd 0x834039495d8c16 0x516107814480e7 0x12e2489c5551225)) (q (w 0x259c1f644b983e6 0x26fe2be89be87db 0x24ca47dc5fd11f5 0x14644ac49338ac2) (w 0x11062c2844092b3 0x26ca413c331104d 0x147436249b38aca 0x26e62f889b88d8b))) (q (q (w 0x246a448c5fd1121 0x155448c49ef8be2 0x1f5e2b887d69233 0x16ea4c4c5791311) (w 0x17e449d49f18aae 0x30e19880c29277 0x20ca0f2c55b03c9 0x156c4a745078a0e)) (q (w 0xf162fc83c49067 0x8aa18ec5850639 0x91434b422b848a 0x253e2fc886a8d2f) (w 0xb424e5c5551395 0xaac025869d096a 0x17c31486850532 0x20ac08783cb0792)))) (q (q (q (w 0x1c4435f881703c2 0xc6438686a505ee 0x1aa416f8573074a 0x1c1c3e889170662) (w 0xe042ab85f30b7e 0x1ce0408072821f 0x1bca040c4650eed 0x155c44842998ab6)) (q (w 0x30e2f980c28633 0x141a0f2c4a903c9 0x15fc41945078b12 0xf162b883c48ae7) (w 0x16a234ec03d01c5 0x5bc46f46f393b6 0x271c00180b88eef 0xb9416189510242))) (q (q (w 0xfcc4c088d29067 0x26640c948918aa2 0x10e429f84050ff6 0x29246fc585087a) (w 0x2102052c6450c9a 0x129c20f464d8686 0x26063d489f09083 0x17324ccc53f0bc9)) (q (w 0x19a24f9c5d103c2 0x27d62aa84a102b2 0x27de25384c70a21 0x27e61c0833d12ad) (w 0xae628982b90a19 0x1f2c206851f0735 0x1bba4fdc4590cda 0x157c4a146ef84b2)))))) (q (q (q (q (q (w 0x27fe1a7829a93fb 0x28063aa84550ea1 0x8a2417c847105d 0x89a114c5270a3e) (w 0xa6a113c22f0a46 0x1e8c2cd422f92be 0x148e10585ef0dde 0x276106809d0459)) (q (w 0x2642423c58110b9 0x24ca42ec46902ce 0x9a42f34a03812a 0x156c30788d6940b) (w 0x161c41a4a0788ce 0x28261c38896906b 0x2812505c6f90b41 0x82c3774a058c16))) (q (q (w 0x28360bc82268ddf 0x174242fc58f10bd 0xba40044a0f8fa2 0x284e0b1816b1423) (w 0xd5446089330fd6 0x5c411647eb812a 0x126c1c385c082e3 0x280a460c7190f52)) (q (w 0x9244384a038692 0x239616688e4942b 0x1f9a50bc05b09d1 0x234a3f3c4650afe) (w 0x1032469c49708aa 0x145c4694a1988aa 0xdac2a545178a3e 0x234e23287328a3f)))) (q (q (q (w 0x286e033806d0379 0xff44d0885913a5 0xc34013830e90b3 0x216622f88589343) (w 0xca2241c4830299 0x1d02419c2e51066 0x1d0c3a288350aee 0x1ccc22587528e87)) (q (w 0x28762bb874c906b 0x132421d4a1f8ea6 0x288e0a381929443 0x184630886070ed9) (w 0x1db63a7834b143d 0x18d250fc4590ea9 0x10042a54a25831e 0x28a614682a8944f))) (q (q (w 0x152a515c4570ea1 0x28a42104a2d85da 0x1d542298750945f 0x62c4e2891c9463) (w 0x1d9c2bb87749467 0x15ac2b687628aef 0xa6c22145778aee 0x1dd61a0874a8ec7)) (q (w 0x22de48e88b70011 0x1d1251ac4650539 0x1d163a485710aea 0x1d3201bc03701d5) (w 0x28a23a4c74b0662 0x63c21f4a378d9e 0x142c036850c9473 0x156c23386f280db))))) (q (q (q (q (w 0x2bc01e80528de7 0xaa251dc0e501d6 0x28fe2548a3d894e 0xc44520c01d138d) (w 0x90e0c582429487 0x1fca41bc28f106d 0x20da522c7bd0322 0x1fdc48e48378ac2)) (q (w 0x22523c0b10692 0x251e0588349128e 0x292604780970011 0x28e2512c0071449) (w 0x5944e34a39880a 0x15ca525c5650442 0xa842e6457388ba 0x1340204a4d93e6))) (q (q (w 0x2440044a4f8036 0x102529c08b14a3 0x16344d34a558036 0x154422b8598934f) (w 0x233e467891e94af 0x130248fc4490c4d 0x189c2df44c18daa 0x39403181168c4f)) (q (w 0x18e2c780b101ce 0x45e1f9844b1225 0x2252cc08b0011 0x1f4446e4a5b8126) (w 0x297e0af800894bb 0x29864e380290621 0x10fc00281470531 0x243a14cc3fd1222)))) (q (q (q (w 0x243e21f8439028e 0xa62531c8990ead 0xa4a14cc57f08ba 0x14f449e40238046) (w 0x24f600780328527 0x252245dc1791175 0x114421787b1052a 0x1c2c274494982f2)) (q (w 0xa6614d829894cb 0xa8436e82cb0c49 0x1742165c70b097e 0x1464208470b926e) (w 0x1124436440f881e 0x1466490894a8823 0x21b611081671495 0x882490c5651399))) (q (q (w 0x88249bc2150116 0x1cac39349cd8a8e 0xb241e6472b8686 0xa1417c4a4b86fe) (w 0xb8e171817a94cf 0x10aa31ec63d0d41 0x2d419341dd83ba 0x58c40f4a6985da)) (q (w 0x1bbc3bb85ce903f 0x219a3bbc79d0fa2 0xccc17d48678b1a 0x12d44f74a6b85be) (w 0x26e2537c49b14db 0x3aa538c4b5088e 0x27a44b04a73807a 0x9601289d292c3))))))))) (q (q (q (q (q (q (q (q (w 0x16ba0f2c2a503c9 0x168a4f4c57f08ca 0xadc1cc45a38b1e 0x29de22c81a694eb) (w 0x1f9a011c2bf0045 0x163451c42bf8aba 0x28e60cc8a628fcf 0x1caa40fc563103d)) (q (w 0x163c534472b8786 0x1a7609d869c94c7 0x105240bc5f3102d 0x154c53544158ac2) (w 0x136e2f884da94d3 0x2892326c5f70c99 0x16341214a25842e 0x29ae2f9888a8487))) (q (q (w 0x23ea45dc44b1175 0xb944a34a798ad2 0x22de2c788b6928f 0x27e24fdc54f13f5) (w 0x112c44849f98bfa 0x20be2a7882e8897 0x1e2a291c5750a45 0x1d0c3a2478b8a9e)) (q (w 0x1d162b2886c8e87 0x190a21bc58d086d 0x91c4a4457b8af6 0xb8629082e08c87) (w 0x22ea436c58d1449 0x12544fd48918af2 0x25262ab89f89177 0x20ba225c56b0895)))) (q (q (q (w 0x153c291482f8bea 0x190e2bc86428a47 0x902170c2df05c1 0x1c405242418b1a) (w 0x11243a840a58216 0x2440b582208217 0x27ee01d89c693f3 0x27ca049c093006d)) (q (w 0x104c2a549f38fa2 0xa40044413861a 0x296e0468a5a944b 0x20ca420c3ff1081) (w 0x29ee2ae83470b02 0x209253ec9a11365 0x1c2e3e8879d0e16 0x1dda53fc16f1179))) (q (q (w 0x113c39947778aea 0x2a0e1fc84289503 0x1a62542c4a90839 0x29f2252c4a50926) (w 0x1f122a2c545080a 0x84442f46998672 0x25164a2841e8f8b 0x3ee07f80fb05f5)) (q (w 0x3fe10781c5049d 0x18da107c6250949 0x5cc0a242fb8ac6 0xee42f2414582a2) (w 0xdfe1bf8a6682e7 0x5d21dcc48710f5 0x167a0bac0870aae 0x1e8c50a47c98f92))))) (q (q (q (q (w 0x21430e4a158b3e 0x1bc414e8a7a810b 0x18762ae83470de6 0x20ca378ca291509) (w 0x15744af8977146a 0x180c30e46f3868e 0x12a428a461d8b8e 0x299e2b586ba946b)) (q (w 0x5260a381490479 0x1be62fd86f91151 0x29ee0b38469037d 0x279a542c1150175) (w 0x278c0734a878422 0x258600e896081cf 0xc00f80bf0d39 0xe1c2fe862693c7))) (q (q (w 0x94c1ce89d09513 0x21ac46e816f052a 0x1e7c3e888bd12b6 0xa8c15384ac93a3) (w 0x1f2c28b859a9517 0x2882546c4550cda 0x76c2e74a218b0a 0x167a547c25b049e)) (q (w 0x16044bb4a918686 0x84440d4977869e 0x270e4e186b69037 0x1662258c4b11505) (w 0x4342e8488d911a 0x29f2086c25d04a2 0x162c172854b0426 0x155c3d485be9507)))) (q (q (q (w 0x2a56344869e9527 0x19c254bc49b0b81 0x39a0f9c1fb03e6 0xa7407c40e7803a) (w 0x16b42d8853308c2 0x1a621a7c583069e 0x23bc0b845338d7a 0x1eb417c41718416)) (q (w 0xe2c2dd8711010e 0x2a6612c870a8d7b 0x5de25b8177085d 0x128c0ea82af081d) (w 0x34403a8922855f 0x128e296888881a3 0x12de10a808f0e89 0xc6e18d85251225))) (q (q (w 0x271c188800301cd 0x222625089dc81cf 0x14ec233809501cd 0xe143d389690b62) (w 0x39e307855d06aa 0x248e2f9897f102d 0x183c23084c911bd 0x25a6418828091bf)) (q (w 0x1c124bfc7f71349 0x39c3a547058afe 0x3c438140e78eaa 0x1c0e128824f01de) (w 0x22262aa8889022d 0xa3c0b589cd0d6d 0x17fc54b49a58aca 0x28cc43349cd870e)))))) (q (q (q (q (q (w 0xff442d49dd88c6 0x153c4ac840c90b7 0x28ce3c385c092b3 0x1c1a54dc7a90b85) (w 0x19524f9c5bf13e6 0x233c11f4a9d8bf6 0x233e10880070152 0x88254fc5ef0f15)) (q (w 0xe2c5344aa1811e 0x14ce35285329547 0x1e2a552c3830ffd 0x412553c56f0492) (w 0x19bc438412b8256 0x2aa61c5889690e3 0xe624ccc5391331 0x10644e34aab86c2))) (q (q (w 0x14ec11083110052 0x4a406540298a7a 0x3c403940cb813e 0x154422b8a9080e7) (w 0x1b7e10a86de8253 0x16c23f5c7eb0f4d 0xec4de49c786aa 0x2a4604680e4937b)) (q (w 0x3663de80d90ff1 0x16fa0b0c1610ff9 0x1c442dd47fd8702 0xc1418580ea955b) (w 0x2abe0f584d6860b 0x692558c4950f15 0x145202cc66500b2 0x142a332c20508d2)))) (q (q (q (w 0x15f44614ab3894e 0x164621285909187 0x11c23edc7db0ea5 0x11843a94471884a) (w 0x116e22d875288c3 0x135a14ec4250539 0xff43a944d7884a 0x100e201875287fb)) (q (w 0x1d4a264c4c90ea5 0x10fc3a944398872 0x10ee21d8752887f 0x1d4a21ec43d0ea5) (w 0x10940cb44438886 0x134e21284d2832f 0x1d4a0cac4250329 0x1094237458d8b1a))) (q (q (w 0x1196232875288df 0x1d4a22fc45f0ea5 0x15fc3a9446388c6 0x162e2c587528aff) (w 0x1d4a2c2c5850ea5 0x11743a944338866 0x62e0c5875288bb 0x1d4a202c4050ea5)) (q (w 0x133c3a944c5898a 0x13462688752899f 0x1d4a218c4310ea5 0x63c3a944cb8996) (w 0x6160c28752831f 0x1d4a21ac4350ea5 0x6443a941898312 0x226621288988323))))) (q (q (q (q (w 0x1d4a47bc8f70ea5 0x1b643a946fb8df6 0x124624887528db3 0x1d4a488c9110ea5) (w 0x224c3a948d591aa 0x79621281e49127 0x1d4a4b8c9710ea5 0x21943a949439286)) (q (w 0x263e4c7875290cb 0x1d4a463c8c70ea5 0xc743a944418882 0x26a64d48752863b) (w 0x1d4a040c0810ea5 0x27f43a94437886e 0x216642c875293fb 0x1d4a15fc2bf0ea5))) (q (q (w 0x1d8c3a948d391a6 0x1f9e3f387528ec7 0x1d4a403c8070ea5 0x109441a4a45948a) (w 0x1d0e2128742906b 0x1d4a2bbc4250aed 0x90c3a9486d90da 0x1db6212876c8487)) (q (w 0x1d4a4d3c9a70ea5 0xa643a945738ae6 0x243e48787528533 0x1d4a51cc4251471) (w 0x27a43a949399272 0x219e433875293d3 0x1d4a120c2410ea5 0x20fc3a949cf939e)))) (q (q (q (w 0x15162a28752907f 0x25823bbc7770ea5 0x28843a94961884a 0x237e46f87529443) (w 0x1d4a4eec9dd0ea5 0x216c3a94a839506 0x1c16382875290b7 0x223a3a9c425119d)) (q (w 0x1094557488f884a 0x21ee294887a884b 0x233e266826b0bcd 0x17bc557c54f0b35) (w 0x169c4634ab58ad2 0x41c1e54ab78c1e 0x61421e41078752 0x238e14b88e29573))) (q (q (w 0x2aee2a983410b3d 0x2af648e80b10fed 0xe1c2fe8a331029 0x2afe0f18192902b) (w 0x2b063bc80e70e59 0x2b0e172858b0a95 0x14a437c55b10dd 0x254072406980d2)) (q (w 0x23dc44f823c958b 0x22d435d489f831e 0x22d6056823a8d77 0xa0213dc27b0fde) (w 0x3fc3814ac79136 0x203c0b980529593 0x2b2e26485e082e7 0x8824fcc21113f1))))))) (q (q (q (q (q (q (w 0x1f0c20a43098612 0x13643b5441585d2 0x2b362af89e88ed7 0x113c24d81f713dd) (w 0x9e43e64acf896a 0x12d42f887d495a3 0x1f56227849b03ee 0x12b2569c0ad12fd)) (q (w 0x276c43a4ad58572 0x14c44ff843e95af 0x116c1fe8a2095b3 0x25c44ff857295b7) (w 0x2b7e200800895bb 0x38a570c5ef0b7d 0x1a743de889b035a 0x4ca0d6c2110ff2))) (q (q (w 0x26b437b41338cb6 0x78c511465b94ae 0xff436c841f15c7 0x1efc2f346d995b6) (w 0x29ca3dfc999119e 0x82c0bd413b8276 0x219c27d889a9333 0x2a5416744fb8316)) (q (w 0x882539c2ab0512 0x264254ac21302be 0x26460af818508c6 0x18a2572c1950479) (w 0x2b9e34b81a70062 0x2ba63d4838b0b85 0x5ca575c0950441 0x35c3fc41738b6e)))) (q (q (q (w 0xa0206bc7bd030e 0x148a576c60704d2 0x1dda291c45102f2 0x11e4403477784b2) (w 0x1d3a577c439118e 0xd443a746058c0a 0xd2e1a5874e86a3 0x1d3a306c60d0e9d)) (q (w 0xd4c3a7435786ae 0xf761ee874e86a7 0x1d3a309c6130e9d 0x18243a743cf879e) (w 0xe461c8874e8c13 0x1d3a169c2d30e9d 0xec43a743d387a6 0xebe1d7874e8763))) (q (q (w 0x1d3a1dac3b50e9d 0xf443a743b38766 0xf561ea874e87a3 0x1d3a1ecc3d90e9d) (w 0xf943a742d785ae 0xf6e1ed874e87cb 0x1d3a1f1c3e30e9d 0xd343a743e187c2)) (q (w 0xd161a2874e869b 0x1d3a1ebc3d70e9d 0xf7c3a7413f827e 0xe3e1c7874e87bf) (w 0x1d3a1d6c3ad0e9d 0x4dc3a741398272 0x4f609e874e826f 0x1d3a1f7c3ef0e9d))))) (q (q (q (q (w 0xfa43a743e787ce 0xfae1f5874e87d3 0xef21cac3c30729 0xf0c1df43bd8786) (w 0xb661e182d8877f 0xe5a1c9c3c30725 0xf0c1ac43978786 0xf0e1e1861486b3)) (q (w 0x195230ac60b119d 0x15d41bc474f8be2 0x33e2ba80ce86f3 0x1f520bbc44f02ed) (w 0x15e43a147d58ae2 0x1bc615186f08e87 0x2ada467c5551535 0x12545564a9b8c0e))) (q (q (w 0x1b6622d86d8955b 0x5c2385c5750e15 0x132c2894171848a 0x178255bc0531062) (w 0xd2c2d64af18762 0x23e257ac58115e7 0xf9a47cc5870762 0x146257bc3e900d6)) (q (w 0x4fc072451985ca 0x158c0b3893695f3 0x117c0b384fa95f7 0xed42f344fb8422) (w 0x2bfe4188afd84da 0x2c0636687ed022d 0x22c6458889b130d 0x1a1433d82970961)))) (q (q (q (w 0x2732258c6b10d5e 0x261e37b86af8f52 0x80e101877f037d 0xdb61b6836f0a95) (w 0x23721b4c3690a3d 0x218c14d451f874a 0xfba3bfc9390316 0xecc1f5493985a6)) (q (w 0x2c160a381949607 0xaa2583c357124d 0x2c2e1c88b09871e 0x2b2a541c5451505) (w 0x13145594acb8b0a 0x8442c6854a9567 0x2410a807a961b 0xd9c2b1842102c6))) (q (q (w 0xd442d64b0f86c6 0x3c403f81029623 0x282e2a78a0a80ff 0x92c3ac8a2b1569) (w 0x114455a87589627 0x21045174b158496 0xf445594a2f8ac2 0x1bbc39e8a630c26)) (q (w 0x24154898f02de 0x1e74517816302d6 0xe441c78ae10e0e 0xd0c197854f06e6) (w 0x162c55a844507fa 0x1cf2559c0c10dce 0x1c1c3e88a99113e 0x84c40f84870b7a)))))) (q (q (q (q (q (w 0xb942c58ab314fa 0x2ad422287550dce 0x1d642b485ef115e 0x3042a78561162a) (w 0x1dd4589832f0496 0x15a42f7859c915f 0x4e455b4ab38a9e 0x1d6255bc6130282)) (q (w 0x2c4e12588af1566 0x29840758a41110d 0xb94443c0950aca 0x2b4e0268ad29483) (w 0xa6a35dc6bb10d5 0x81c2894b158696 0x161c1d885e4840f 0x17f43c4888a962f))) (q (q (w 0x2c661c388888f13 0xf9616b83e5158d 0x2c6e11d82170329 0x1ed258ec04f05b1) (w 0xbac53a4b1f85ae 0x29d619183e90f6a 0x59c2b1845f10ad 0x1c342dd485787fa)) (q (w 0x14a590c4951176 0x1932591c1390282 0x91c3c5464d8492 0x91c2cd478b8ade) (w 0xec41914b258ade 0x173e2f785ce964f 0x29ca594c29b0871 0x103c275898d0022)))) (q (q (q (w 0x125c0ac81f70352 0x1bdc37186670fda 0x1e2a008ca8d0e02 0x442cd44eb8bf6) (w 0x159a008c4530aa2 0x6fa2b3c0f101e6 0x23cc2cc46e3843a 0xdf42e5835e931b)) (q (w 0x43425987030ace 0x149c29280570026 0x54c157840f13de 0x24644fa851703be) (w 0x5640fb845510ee 0x1f4433c85f1092e 0xfa415b87b4855f 0x4e41d987b48967))) (q (q (w 0x172e16084ac8a2f 0x2b2a381c83b0ddd 0x91c291483b875e 0x99c059823a8a47) (w 0x107415a850a90ef 0x2bb41eb85e6856b 0x107613481e303d2 0x1a2285c2590fa9)) (q (w 0x215c075899703c6 0x108400e8027137a 0x158c1fe845f02ce 0x22c05481ac80d3) (w 0x6ec0ff81968fab 0x1401d89bd13f2 0x13020ddc1670ac6 0x84c11041ff8cf6))))) (q (q (q (q (w 0x118c0c5898e8983 0x16ce0c485b2932f 0xf9247ec54f11f9 0x163c45843e58c26) (w 0x27be1fe843a9163 0x8aa0adc15b0f09 0x1a14471422b8cde 0x28404f862910fa)) (q (w 0x139e26184e68f0b 0x11a471c2151459 0x183c38242c5858a 0x184c09f82808e0b) (w 0x17e02f83c893eb 0x8821e4c5f71115 0xf22483ca5f120e 0x17dc4dd87190f52))) (q (q (w 0x2bec48343c98a9e 0x49e09383ca9377 0x1ce622f845b0e71 0xf2a20fc3fd083d) (w 0x7f43de405f80be 0x10e451189d483fb 0xfaa1e5c3fd087a 0x162c4f749d5956e)) (q (w 0x5bc22284af084e 0x4f409b8052884f 0x5a414789c2826f 0x161c593413d8ac2) (w 0x2b1a0b4c34505ca 0x270e0db80d7007a 0xbf24f7c2110921 0xf44f74a2d8faa)))) (q (q (q (w 0x62c1218a2d036e 0x27be013891c8487 0x20641e183530e95 0x153c4244a5f8b26) (w 0x15ac19785ed090e 0x22424c4450486 0xd841de413d827a 0xf0c26985ea94e7)) (q (w 0x108c539853f07fe 0xd4c2b0813d060a 0x5840c382390e96 0x2b406d80d5036e) (w 0x164c06c82430152 0x84413c885f04fa 0x11a452f884908d2 0x37c0d640d58422))) (q (q (w 0x9f406a81bf01b6 0x36604a81ac81ab 0x3641ac89f514bd 0x9e442f827d0b26) (w 0x20043a840d98422 0x153c2cc86f70f52 0x36406d81bf088a 0x15ac19785ed01aa)) (q (w 0x1be206ac27d0486 0xd644fa87550716 0xcbc06a82f10aa6 0x217c13e82430b26) (w 0x6da06ac21104f2 0x36613d823b01b6 0x4f606a83570ead 0x160c1ac8a5b0359)))))))) (q (q (q (q (q (q (q (w 0x84442f813d047e 0x1d5a06cc0d90306 0x36c3f781bf0b4e 0x9e406a80d9015a) (w 0x14b4069822081ab 0xf444d880b0476 0x34e108827b036e 0x1ef409d883d01c9)) (q (w 0x1fdc3ea800881b3 0x34c0c387bd0306 0x60c52840db81aa 0x36c06a80d90152) (w 0x35a069c0d3030e 0x213402940d583fa 0x22d206bc0ad046a 0x34c4e187ef04ea))) (q (q (w 0x61c06980d681b3 0x6c456340d781b2 0x36406a80d3007a 0x38c0c18a5281a7) (w 0x34c06a80d901ae 0x3563d7875681a7 0x3aa069ca2d01a5 0x22d206bc13f06a6)) (q (w 0xb5c1f740d984ce 0x4f62b28a8681b7 0x16b2066c5df0199 0x16240b0c3570c0a) (w 0x6c62b2890a835b 0xaa20fec08d0d55 0x84412042358582 0x90629382508473)))) (q (q (q (w 0x90e07980ef0ce1 0x8ec11f8b050b19 0x8441a680628477 0x1144510876e84f7) (w 0x12bc48d4305888a 0x1aae1a28a828bd7 0x32609680c914d5 0x120e20384830a95)) (q (w 0x10923b7c335135d 0x1ebe289851508f2 0xa023eac81111e1 0x1f4a1eec3dd07be) (w 0x2c8c14047d3868a 0xef2408c6131017 0x1fec2f3883d8b6e 0x1834405484984d2))) (q (q (w 0x10c1058ac89017 0x17c43ea48b5808a 0x203c2ef8b1e8fab 0x184c2668b231022) (w 0x270e1a98af8935f 0x1c34335866d055d 0x15543a787070e26 0x20c41da89be855f)) (q (w 0x1f7c13488bf0a0e 0x28b61a8862a8e9f 0x1bea26ec4dd1275 0x10e4463890f08f2) (w 0x21cc52448c787fa 0x84417e8221012a 0xb94174853b0aca 0x185459183ea85fb))))) (q (q (q (q (w 0x1fbc40548738c16 0x219c53f823c921f 0x294610b8a269277 0xb8a2fac5f50d75) (w 0x11443c9420d841a 0x11443e482e38ade 0xe2c35646bb8ade 0x12c625883aa8f27)) (q (w 0x3600680150349 0x1b4a00ac5351269 0x116c25547c78f8e 0x108e1fe84210846) (w 0x153c2fe83871129 0x225649e8a768f93 0xc3a47cc60911f1 0x267249ac2e5068a))) (q (q (w 0x2fa49ec56f0492 0x1ffa4cec2e905ca 0x3b41bc47ff870e 0x3b6105825904a2) (w 0x17321bcc189036d 0x1236246849d1252 0x1843128261129d 0x1a44246882109ca)) (q (w 0x1d8a030c4b5052e 0x986202818f0b1a 0x772246c3451531 0xe842e641dd83c2) (w 0xb0e1a282c28743 0x2c42246c2e50919 0xa14170449d8aba 0x264c0bf42e187e6)))) (q (q (q (w 0x245e2fc89169043 0x97a198c33105ed 0x4844bf494f8c32 0xc724c9c04d026a) (w 0x1c1423085310a5e 0x20f42f1431d8c06 0x2c6c40c483d8bce 0x9a402881211033)) (q (w 0x297e105893094b7 0x1382487c3b5121d 0xe044f84a738136 0x15fc22e88c693e3) (w 0x29fe23c843894ef 0x1b3a541c3fd15dd 0x2a6c21c891d0902 0x169c2bf83fd051e))) (q (q (w 0x62c42c428f8602 0xe044c043018efe 0x16041a585a88b4f 0x82c12c824e8b53) (w 0x1dfe37a8b248d9f 0x216609f860d0501 0x15a448fc91f1001 0x126c27249818bde)) (q (w 0x2a5c3ec8a878bf6 0x65a3ecc4590bf6 0x13c033880d901a 0x144c15c82d91436) (w 0x137624a84dc9437 0x1d2a537c1f714dd 0x27ac09d4a8d8702 0x2b6c3aa49d993b2)))))) (q (q (q (q (q (w 0x111446149eb8ea2 0xa6c21e4ac78eae 0x13164c784c50b16 0x4b41d283391345) (w 0x964491498f8be6 0x16c456c85aa9247 0x231c50049a38afe 0x11140cc8705045e)) (q (w 0x2b1c111855d0afe 0x1c62463c1790eae 0x1d641c080cf1526 0x6645008299084e) (w 0x1c144638ac70446 0x11142d587df0bda 0x5e43ab857f0abe 0x1bd214cc8c70e96))) (q (q (w 0x11142f78b130eee 0x115c4f587590336 0xa6422c816f07fa 0xd0c50448c782f2) (w 0x231c2c5874c9527 0x231e14c8a2b02f2 0x1d642f7819b0eed 0xff42c5845713d6)) (q (w 0x5e40b78459088a 0x5ac5394ac78532 0x19d420f8825043a 0x33c2de871f090e) (w 0x1c1c2ce832f0ac6 0x109c3928ac70dea 0x15bc0cd84450332 0x1d642f7854f118e)))) (q (q (q (w 0x11640b7845713d6 0x28ac3a681790532 0x26c4e144278532 0xccc3a58095104a) (w 0x1f2c5898ab30e4a 0xf2438f871b0cea 0x12bc2f780cf0eb2 0x66c14d843d0eb2)) (q (w 0x288421383150532 0x5e41fe816f088a 0xa645158299143e 0x122c0f98a648337) (w 0xd3409f8a4083e7 0x207449481768533 0xe941d4892507f2 0x113c25a82cd0592))) (q (q (w 0x10462b5841082ef 0x2b0a213c64f0949 0x12a415a443d8aca 0x122e0fb893e856b) (w 0x2242327c2470d75 0x153c54446bb9602 0x1a8631286a08e3f 0x167a40ec00f1071)) (q (w 0x28419d822d0a3a 0x1bd436886750ade 0x3409848258f3e 0x1a3434886190c4a) (w 0x1bf43d2859e8263 0x15bc330862d0f3e 0x17241cc451048e 0x1864312802f001a))))) (q (q (q (q (w 0x18cc14b868d0d22 0x199c40e81d7013e 0x36123845102f2 0xa5c0d2837b0d19) (w 0x26241fd800d018a 0x2743d882e3085e 0x1c043ce879f0cce 0x1144123856f0dea)) (q (w 0x1b9a006c72502f2 0x167c3ba829d02d2 0x15bc2a7800d1626 0x363928451048e) (w 0x20943d887a510d1 0x91c2b780a10676 0xa5a02ec17908a2 0xfec40e81d70262))) (q (q (w 0xb8c2178989013e 0x1e7c319809d0f62 0x15bc37a87010f3a 0x20e40bc8451048e) (w 0x1c9402e800d0686 0x174006834305aa 0x36123856f0e4a 0x176123856f05a9)) (q (w 0x11442b787a51511 0x17602e86f50f3e 0x166a062c5fd06ed 0x192437a81318f4a) (w 0x91c2b786730f3a 0x1e7c3bf41d788a2 0x214c4c482d58a3a 0xdde0eb8451048e)))) (q (q (q (w 0x15bc1bdc6f5155d 0x31228ec451048e 0xcdc14b868507f2 0x1e9459286f70f52) (w 0x14743cf842f05c6 0x1742b7845102f2 0x186c57f405d8bfa 0x27dc1b08234818b)) (q (w 0xb5c3da83ef0a22 0x8d614089af101e 0x20c413a83b50f7d 0xcbc2f6813f046a) (w 0x167c2cd8ab50eb2 0x91c2b786610dea 0x20e211ac5630a9e 0x3141da84fd0f6e))) (q (q (w 0x20c4291876915fe 0xfc42b1813f0502 0x1e7c4c4825305c6 0x17411a879d048e) (w 0x184c2288179001a 0x1aec3b0423580ba 0x1d4211ac765046a 0xfe636687ed022e)) (q (w 0xfe61fc88910ea1 0x3a44bf806513e9 0x8b4429809b04a6 0x193c37a85270f3a) (w 0x91c0cc856f0b3e 0x17409f817908a2 0x106c28a451d801a 0xc4410482d70832))))))) (q (q (q (q (q (q (w 0x58c0b58a110082 0x1d2c04a893301ae 0x153c0cc851d0666 0x17411a87550c26) (w 0x8d61fc8563001a 0x27d40628aa90eb1 0x149c3ce885304a6 0x193c3a586f507e2)) (q (w 0xcbc1a988390b3e 0x153c0068563046a 0x15bc123845102f2 0x1741fc87550c26) (w 0x1c0433388da818b 0x3142b782470736 0x285a11ac45102f2 0x18f444a41fb83f6))) (q (q (w 0x13942748499059e 0x199c0fb85fb03f6 0x34060805d0e02 0x15bc1cd86fd0c96) (w 0x8d40bc824708a2 0x1bf409840c5818a 0x15bc330862d0f3e 0x3aa098c451048e)) (q (w 0x25fa03ac0e900ea 0x94c1958a0d0136 0x4fc0cc822313ea 0x20c4057897e83f7) (w 0xd340cc81fb0412 0x34123877b027e 0x1ec20fdc0c500ba 0x3a404d822d05aa)))) (q (q (q (w 0xa040f781a70056 0x7ec1bb813104a6 0x5e422882470ade 0x17409f80c5069a) (w 0x20c43bd4131801a 0x69c01580e9015e 0x7d4007402b83de 0x1ac4359861f0c8a)) (q (w 0xeac2e98758801f 0x3c407781c3001e 0x94c120824f01e6 0x149c1fd802b0502) (w 0x18b4324871b05c6 0x19cc3e081d70cba 0x15bc09f81310cde 0xc540bc8451048e))) (q (q (w 0x3402e80c5069a 0x7440e781a0801f 0x1ea4316824f0b86 0x214c33786730cba) (w 0x223a015c20b02f2 0x21642f385b509fa 0xdcc0158253162e 0xd3409f87b507d2)) (q (w 0x91c2a780e98762 0x314007800d08a2 0x1e7c1bd400f80ba 0x91c2b783b10c86) (w 0x174062834d08a2 0x3c2f681d7001a 0x343778758801b 0x91c00785ed03ae))))) (q (q (q (q (w 0xe340ff400d82f2 0x266c2de85bf08e6 0x46c37b87a911e2 0x1bd40bc879d0dde) (w 0x15bc2a78247001a 0x1762a78788801f 0x3162b7824708a2 0x1144123856f155d)) (q (w 0x58c512400f801e 0x4fc56289330156 0x159404a82e50622 0xa5c0bf842e8263) (w 0x2c820bfc6850cbe 0x4d451d41a18bf6 0x7240a6413580a2 0x3920c0c4070302))) (q (q (w 0xadc16d41a78156 0xd5c0e4c7b507d2 0x9bc48787f4839f 0xfa20e8c60d04d2) (w 0x59c49941d7869a 0x7fe490888683f7 0x2b9a11ac2490f91 0x8b404f887d03ea)) (q (w 0x2740ab81e10416 0xa5a0f0c15102f2 0x8a4113842d0142 0x54430c868d03c2) (w 0x5460bc809d02ae 0x764017878502f9 0x154c0a881a500b2 0x199c3cf800d0682)))) (q (q (q (w 0x2aec37a879d0e02 0x92c2b7817908a2 0xc601888ea805f 0x94202cc58715e1) (w 0x1e1c592415184aa 0x24da0abc5530bb6 0xb04186417d8f36 0xb7c2bd41a5857a)) (q (w 0x1c943a68733048a 0x7862af8aea83b3 0x2282120c28705c1 0x92450a42558a66) (w 0x11a4420426f8ade 0xb563d78280856f 0x9a442482710ff5 0xb862ff875484e3))) (q (q (w 0xb8e003821915c9 0x26fa1bbc2691031 0x2ec45f8a5b0a0e 0x13341718377150a) (w 0x9a414d827111be 0xc7c29785ac84e3 0x20f21bbca050ff6 0x2574266852f108e)) (q (w 0x180c37f89f500a2 0x2c14465437b8afa 0xe141bb84cd032a 0xc742af857d0c06) (w 0xdde476821112f6 0xddc138841d1021 0x25ec2be87cd11da 0x2a3444443778c06)))))) (q (q (q (q (q (w 0x157c57a87050e66 0xfe6111861d0c06 0x180c230831d0b61 0x25cc1fc8750863b) (w 0x20340de43f98c06 0x17641eb8280837b 0x2c64399440790e6 0x157c42787050ea2)) (q (w 0x76220ec57d12f2 0x12743a58101160e 0x766105857d0c06 0x11b4230875107e6) (w 0xec416b851308ce 0x203c418873d083a 0x178c2f0825304da 0x10762be86030ff6))) (q (q (w 0xfcc405825303b1 0x1cf40cc875107f2 0x15f44ae8b230e9e 0x15f4427841d0992) (w 0x9a41a7837683b3 0x213c30183f90e7a 0xdec13843778afa 0x9c62be860304d2)) (q (w 0x107430180cd06f5 0x2740ad8170819b 0x199c39282450142 0x224436880cd0cea) (w 0x2874138873d02f2 0x15441a83770e9a 0x76442781190ea2 0x12bc2be895d0c06)))) (q (q (q (w 0x1560cc841d0992 0x180c02a87ab0e65 0x13e446140558afa 0x101a02ac41d00aa) (w 0x9a4315850707ba 0xaa439e88d905a6 0x16dc2da852f0c06 0xb7c29540cd80aa)) (q (w 0x1274105874d0e96 0xe1c3b680cd15ea 0xfcc08b87911112 0xc743a887330202) (w 0x14bc3cc884f12f6 0x1562be860300aa 0x1d64066c10f01a9 0x164c49387a70e96))) (q (q (w 0x160c39e411980aa 0x1ed208cc60f0232 0x4fc41885091326 0x13408f897e82b7) (w 0xf041a7827282e3 0xb5c3da83ef06c2 0x27d40b88055009e 0x4fc4f285b102b6)) (q (w 0x76608c83570ed6 0x27d40ec889b0e79 0xd5c4f285b102b6 0x1d208cc1190ed6) (w 0x2c1a03ac0030082 0x25fc03a80bf0b02 0x4fc0b881190446 0xd5c2d8815b13ea))))) (q (q (q (q (w 0x16c40ad89f50656 0xd5c08c822300aa 0x5c602a875882b7 0x211c0b889230e99) (w 0x5c60ad81190abe 0x39c08789730ec1 0x15426c81710ee6 0x268a073c60f02b6)) (q (w 0x88c0f381eb1436 0xd5c102846d0232 0x56e073860f13ca 0x3842d988291435) (w 0x464111815b0502 0x27941ab820508da 0xae2070c0e70c1e 0xf416c82a5084a))) (q (q (w 0x1ef410281bd05aa 0x3844a183570dfe 0x157c30789e5040a 0x46411180e708da) (w 0x1f4406740e180aa 0xe5407640e78e0e 0x1f4408787410552 0x155c2dd87070cf2)) (q (w 0x211c3a585f30702 0x121c4ed85370a76 0x7944e38945094e 0x16c41ab85ab0a72) (w 0x183c2ad8705140e 0x38602a80e108ce 0x2832076c1e70501 0x1b0c48c879d0b92)))) (q (q (q (w 0xfcc25089130f42 0x1cf412287510142 0x18ac399844508ce 0x1c9430789e50b62) (w 0x40402a875901c2 0xee44a241198e0a 0x119c4b2853903ca 0x21c1c5876f0ea2)) (q (w 0xcbc1a8874b05be 0x1c9430787050232 0x4663a6805501c2 0x4620adc3e50a29) (w 0xd2c49341198abe 0x46630781190b02 0x15c1688a8f0d41 0x14a42908905020a))) (q (q (w 0x21fc043837f154a 0x1afc1c2874b067e 0x19e43e886590d4a 0x1c4c38687110e9a) (w 0x404445898f0e0e 0x183c1c3812d0be6 0x464070872509b2 0x1d3202bc0550eb2)) (q (w 0x1d444be8171931e 0x1d64080811900ae 0x15607080550e4a 0x28d202bc3090841) (w 0x1bc44d40e185a6 0x6f625088ce8233 0x9fc0a4803702d9 0x844466849104f2)))))))))) (q (q (q (q (q (w 0xde2bf85ad01a6 0x125432a86c91431 0x29fc37d41498aaa 0xff44b887db1536) (w 0x144b0416d8afe 0x14e41a8886f0c6e 0x250c43a88d70a9a 0x766235855b0fbe)) (q (w 0x5820f2c28f1505 0x1f7c2d641618afa 0xd4458a857283d7 0x29da138c0550c0a) (w 0x15fc02a822f03ca 0x7963ed897108ba 0xa3e1a082491551 0xb463d484a10b75))) (q (q (w 0x132c2e782531021 0x3aa16ac569095e 0xe62184c0910076 0x15a4470417382e6) (w 0xcae2478670863b 0x102c0ae81550c2d 0x153c48f434b881a 0x284c188434f8ad6)) (q (w 0x289a1a8c5611216 0xa740b443778426 0x157c3ef8af486f7 0xee63ef8b0686ff) (w 0x26521fcc3531265 0x1f7414b83c70d0a 0x173443583a109c6 0x1afc26e81070852)))) (q (q (q (w 0xf143cf87d10c96 0x16ec383870f0e22 0x125425a8571070e 0xf16223855507e6) (w 0x147c3a689770ea1 0x1d5417087070fa2 0x1d544ef82bf00aa 0xf141c3849b00aa)) (q (w 0xb843ac8755057e 0x5dc27442bf80aa 0x1c1c387879f0c96 0xf1e22784b50ae2) (w 0x1e7c325817709c5 0xe1c4ef87070e1e 0x15c402a82e10936 0x101e4b8844f096a))) (q (q (w 0x2374206c6af0e31 0x1cdc3b08971080e 0x101e02a82e1136e 0x1f4428f81e50ea1) (w 0x15417087590e0e 0xe1c24d89df0aba 0x1543aa441d857e 0x101c20e8754884b)) (q (w 0x101e02a82bf0eb2 0x221a216c5810fd5 0xb94216842f84fe 0x293c0f04407880e) (w 0x39401b8549133a 0x254217827f01d6 0xb843ac83c50aba 0x101c2048055057e))))) (q (q (q (q (w 0x1542c980c11582 0x12d446080ce806f 0xb840698acd0e7e 0xf1c4e641e180aa) (w 0xabc3ad89710fae 0x126c0f0873503ee 0xdc3ae805505c2 0x10743a640378eb2)) (q (w 0x1d6402a82e1078a 0x15fc3d341e1870a 0xdc3a58ac103c2 0xde2c980550182) (w 0x1d2c3d380950051 0xa63ef85b10abe 0x13403383c10f69 0x35c1878041071e))) (q (q (w 0x27b43da41e1827e 0xdc014427f87de 0xa41aa874a8053 0x1afc04d81268053) (w 0x220438e882b00fa 0xe9428f86a50f66 0x1d543a684db05be 0xbc43a485710702)) (q (w 0x7ca01bc05505c2 0x5dc27184b90932 0x297432583a10752 0x1c1c387879f0fa2) (w 0x1d444bb87330b7e 0x16bc2228425096a 0x1d642b880370b02 0xe0402a82e10aae)))) (q (q (w 0x2b743a840378052 0xa402a82f1006e 0x156c0f540378abe 0x134033894c824f) (w 0x160c02a81cf0f6a 0x5de3ef813f0b02 0x5dc1ce885111b9 0x1d642f880290aae)) (w 0x49e014838b024e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224852409729028),(6,544996034964021289),(7,576527279669567529),(8,2596448046424401974000337325326377),(10,990910679572963476),(11,127241951433774327643832325),(17,15302434957),(18,8560050449808729768085),(20,139654688088148),(21,287233524985961848573643907113),(23,4464575983332266156057),(24,89464347826474012052234257),(26,1697280615260121800708),(27,9372067504509191749729),(28,1044928033289543813),(37,213858098855952),(42,2040049),(43,604184865318429941228973211812),(44,9445881521099197046880),(46,545000433077985336),(47,106390194929471084095537169),(48,34897455102637512558328735901640953458842948526126),(49,7969961814379671527572),(52,69218973121233402782064742),(54,9445818464107210014865),(57,1860033379039387667),(58,7969750132551123624080),(59,14631002263),(63,1279072873855787027),(64,9187550523628453175398),(66,218255340019733),(73,7969952794534355280005),(78,93696104703966974746763283),(82,3173083200348500451344),(83,5903674260050381267080),(97,871613163358842744930745098265),(98,544992186270670889),(100,314471832406320094882677555208),(101,84628054252212832893607956),(102,8006576048559975309397),(103,1720445434923434039),(104,100066363891861),(105,12282306713),(106,119307280253014),(107,959350843202666592),(108,100616455315609),(109,77380144776890471200989280),(110,10805747849),(112,77380144830940816575168608),(115,1715941835296063543),(116,348491517230503540279761029888074832076841),(118,1153018273375510688),(124,7969961829224420925593),(125,102762974708232082421981211),(127,21072691235),(128,2039925),(131,7748752017072907241802323309821983),(132,63476316190369793204533556160288202772),(133,125352446599271),(134,115464000905005954993897503),(135,69825498636373),(136,1860056471602683989),(139,195719982784553),(140,62871190100452373704048776),(141,11437512781245968670761),(147,628948804038825837713590902880),(148,930967483902535827544567259161),(149,10478164978777981067276),(152,8449581681490282094688),(153,3541982045879048273936),(154,7969961806681815064724),(155,95668317397088),(156,10805829728),(157,972870438513442961),(158,959367337286467717),(159,10805780576),(160,10805715040),(162,227056063684643),(164,4722875445159452287012),(165,75566940623001156505100451),(168,14611235466900884635664),(169,107598678076773038303813667),(171,4722911475604866392105),(173,633898146602654639369879945312),(176,1148554810552950880),(180,1148536116775272544),(182,9187523509728276938854),(184,963840147031072793),(185,633902378211908629702911574160),(186,186922815889433),(189,15237542093418371104818),(190,1099003664679510163),(191,540427884016858366440562942252649489432610),(192,8670771451595771379875),(194,92919941062758),(196,96218610196582),(197,100616656707686),(199,100616522457190),(200,100617059360870),(202,783718705347706983),(203,819750800901554279),(205,57728051781671),(208,299616552525249925573670936612),(210,9003078579843499704525),(211,7969961801733610045587),(214,9408961008051787341920),(216,117110270623892),(221,72846340952448842677133415),(222,27985223772),(228,77380107892409523036618848),(232,9408920442119700947040),(235,77379443800615120482279520),(236,1121522212639375456),(238,108203214755541699262930991),(239,13134604256868827963433),(240,2854841152842546837412493474304265372457533536),(242,76775977123081877405892710),(253,1031443076219216020),(254,7859114700806605160595),(255,68916741670833345585684628),(257,1044928033289543704),(259,77380144857964063808102558),(262,124825944829283296292036627),(263,490941840493887504),(275,11437260579666835849238),(276,11437427216151650689062),(277,8437774567708745817184316021669892),(279,136904768659655),(282,4464643543925961187353),(284,100616656568422),(285,57430728741762265953640598),(288,7261382443992048301885083051663394),(289,477423345030357008),(298,21270224085809726688531402261012881428),(303,1765480877145907216),(304,1071974371340607590),(311,2454458795566284658305981558964249),(312,9482747976102569623648),(317,968374535467466848),(319,633902074873617554223677030496),(327,572023678834237465),(329,999917878962077875),(332,1026938926835900512),(334,1630311),(336,33854018603831622046941230),(343,69826572492841),(345,128452353245149422426816524),(346,633899053481513820926045339853),(347,9003096604688443056292),(348,9445818464106941358256),(353,9076798001594171441248),(354,15905955972),(357,274854729019146898384798203934),(360,1878071421143130204),(361,132505178579040),(362,945859036612998682025399205984),(363,132505178087520),(364,114912656490593),(368,16107184225),(369,74355948493302104469954663),(380,12544200349672429617172),(381,8560320698774942154884),(382,117112149827753),(384,9003042532901585616998),(386,77077433733635004814925865),(388,972870438983245957),(396,4464643549973879365688),(397,59157582688698490284829819015803510806),(398,14093889002893510320175),(402,999917878962077846),(405,32946955232167285332623376),(406,999917328065290387),(408,841834289141910140477302784068),(418,119311441764448),(421,7220825053633943386428761430392850),(422,119311441272928),(423,576527279669944408),(424,8449581680389629862036),(425,119311307055200),(427,136903761535072),(428,1117012018962530401),(431,15237433993832704917530),(436,9076897086833958805682),(438,9076897086833690034331),(442,124834135183648175243829268),(443,9224480056518897189027),(444,6494042136800291520614),(445,1148536116774494304),(447,16711868512),(455,121510733455456),(456,121510330736736),(457,995415378645057633),(458,14832795745),(459,121510666272865),(461,13872496543863264444457),(463,108203030288100962167349295),(464,115457138711701987074515035),(467,9003056068988899500165),(470,122610245099616),(471,140202699612256),(472,140202699579488),(473,122609976205408),(474,140202699120736),(476,136905707692128),(478,1004422578033639521),(479,1144036915529629793),(481,1157564758855909473),(484,572023679639806007),(485,4827797863493787298636242756108390),(487,122610379333728),(488,122610379268192),(489,141302211256416),(490,122610378874976),(491,122610110439520),(492,122609573568608),(493,121510599204960),(494,995414827412619360),(495,121510598811744),(496,141302076940384),(497,121510061940832),(498,8892308039558390743136),(499,9445732885817342951520),(500,9445732885817342558304),(501,9445732885816805687392),(502,140754200338601),(508,8449568142649826902112),(510,15369789542),(513,15772442726),(514,15235047526),(518,25703620705),(519,13134568226422339960868),(520,13208413752811003355206),(521,41543364945226286889026084396324241586),(522,1044961022195704019),(527,9003074085041038721126),(529,73753109104155353735790694),(530,2039920),(531,18724266074),(536,131407277252710),(537,135805323763814),(538,128106460668006),(539,5050924178290130569174974330978406),(540,9076870068534930620518),(541,9076870068534930358374),(542,9224389968582357172326),(543,9076843043636752203878),(544,633902378027490720863659294822),(545,9076870065234516426854),(549,36573991003988746660413481),(557,132506789388390),(558,136904835899494),(559,128108473950310),(561,132506788896870),(562,136904835407974),(567,1117020815994716263),(568,1117024664620957799),(571,68623687437347062049255885942741614622),(577,609140252474319156062939545763),(578,1067478470845169868),(580,107598678099292685909925924),(581,111225898279995991730724905),(582,8377167544905055431592324907860023),(584,824256598612508774),(590,1153058410315030624),(593,1112510068736827588),(594,27381309530),(600,487303957835891515062869943829951505072158),(601,9445732883617581105248),(603,972894631594631315),(608,134151425777812),(610,1085496718383169638),(612,140203907735654),(613,132507191599206),(615,140203773485158),(616,140203772993638),(617,1080995317913337959),(619,1144045712696524903),(623,1603343596663906340),(624,7969750128702631608452),(627,500956458844291995273170048441107347800110),(629,4464621031976212029481),(637,125906363687014),(645,572019281995685929),(651,9445705861470262386784),(652,73752887702700670920073420),(657,572023680042197033),(674,9003033546046450606182),(691,477423344225050628),(697,76775977105067478829547622),(699,136353804116071),(703,16712130662),(706,17114783846),(709,16577650790),(710,16577388646),(712,9372063017956088922215),(720,13872528070709319761976),(721,968374537145335961),(723,1878071420606226517),(724,9445854496202495287392),(728,140754200363224),(738,316947713075276781219136274480),(741,130307833233629),(743,14093884495995146715198),(747,15637995687),(749,25502416981),(755,1153061708313116862),(756,62870636635070971071570060),(757,72238040610936649264463920),(762,314473344338484013438461263928),(772,141304358903904),(774,17249067104),(776,141303955308640),(777,17248952416),(778,140203907596463),(780,216056316706820),(783,218255339962372),(784,220459195646028),(785,129659803073003585993244677),(786,224853215133712),(787,38690090871222505986293848),(788,217706389553168),(789,1153058410180837559),(791,127242468005662085500534803),(792,9445818464106941382825),(793,3547417),(794,74356833937019841417511058),(795,73753035317191154599231620),(797,3252489),(799,15532689998597723930674),(800,215507366297616),(803,179773238394896),(805,3481969),(806,113643713061769197744742425),(808,125731532119097580047220756),(809,1107986125325230224),(810,208915800137829),(811,128100621647912),(812,3547421),(813,4722911483302521798697),(818,9445818463007228428457),(819,3547433),(820,4722888959803269611532),(821,3547437),(822,3449189),(824,3911115109377417396240),(826,3547447),(828,3383611),(829,216061149134924),(831,3547451),(832,3350847),(833,1693419987324903511),(836,3252549),(839,3318111),(841,66195256380948201331654803),(842,217710416576588),(843,983013855540413912530955739154),(844,871548477969045276132028710937),(845,36573843380488864300204052),(846,761192459732680849),(849,3416405),(850,3449173),(851,4722852920013617774617),(852,3383639),(853,75566866727932423496843360),(854,4686017989656940576824),(858,545000433681997912),(859,8707894651364685938852),(862,38689906358730378179018777),(863,3514721),(864,62870636635070970534658181),(866,299614134341569300789526421540),(867,7933059316282608001171),(869,73753035317183454796464260),(871,172631848837162),(873,999917878962176150),(876,631423173402934051524570316902),(879,117108324352147),(881,1044931881915818120),(882,83571004678233),(883,117657945710681),(884,38689980181740968064204850),(885,1044961018638442645),(886,1130524467246309524),(887,1396185707231764518),(888,604187585586018543077418508493),(889,75264709037485961313067160),(892,4464634545523806404696),(897,1715941280775069734),(900,73753035317191151377784965),(901,8377170021392622182696822807920695),(906,2105461),(907,1351139264590807057),(911,545000433077985368),(917,954846692007223385),(924,1049464614775734312),(929,633890589414104282615820116064),(930,7969952822023823892628),(932,117661972045913),(937,9076622335366153789543),(945,9076870065235590168678),(951,55531176370201),(954,116556353445913),(955,8377244302933504334685852137881655),(958,117655865139289),(960,963853891261964377),(961,824250549150752869),(965,4722911477805164716073),(966,117655865073749),(967,117655865073689),(969,4686017989656672116792),(970,208915800162411),(971,85837127600732510665998352),(973,125355601207443),(974,3383607),(975,3383655),(977,3088695),(980,3416445),(982,3514709),(986,9445732883617782431840),(988,12987084341976450662425),(989,7748434236364347850899),(990,11678261401),(993,15369281682),(994,118210252169369),(995,67103352950441142543147160),(996,545000432608149560),(997,3449209),(999,117651435364375),(1000,3383679),(1001,9076766475296261193824),(1002,572020931934609470),(1004,4464621033074918293545),(1005,140754200338534),(1007,17249017952),(1008,4722852924961621409817),(1009,38689906309194081282752544),(1010,17249017968),(1011,1044943977483362406),(1012,9003002020299303198868),(1014,3416421),(1015,11879653534),(1016,1044935730609332376),(1017,100617059352726),(1019,972865490711134341),(1020,100617059377302),(1022,1711438234930389077),(1023,12987084341976047943705),(1024,25502416997),(1025,140749300826175),(1026,1121531562716602584),(1027,9003074085041038983270),(1028,136904768684215),(1031,17114325136),(1032,1085471975613513824),(1033,14056995514745889734718),(1034,36574359997420864902193208),(1035,1720444883154165822),(1037,1099004215442088084),(1039,129757943210147),(1040,16322195845417702990790672),(1041,1085495064887853192),(1043,576514084456538132),(1046,13134626775416653520932),(1047,4686017992406793519160),(1048,16174686366),(1049,4990076946154223869729911235592344),(1051,8449581680390569140357),(1053,77380661420846271743967328),(1055,9076883580983482826854),(1057,8560320698775009304709),(1058,73752924596188818204934349),(1059,1153058410180829337),(1061,13208332683067693391913),(1062,1153025969554137233),(1065,93695551328666912121307177),(1066,73753035317191154599231625),(1067,1031440874243145830),(1069,9003074083387744747622),(1070,132506520461478),(1071,968378385771675801),(1072,107598678076773038438522948),(1073,118209782268051),(1074,9003096605238198829158),(1075,855784546461098086),(1077,14093889002892973367358),(1078,963870936511217766),(1080,125731495252644226545369113),(1083,100616455315603),(1084,576509136519970841),(1085,3984911099471197528084),(1087,12544308441011288948761),(1089,3984965149814021316644),(1090,1130507972357013670),(1091,8412688192243150094489),(1092,56631627579433),(1094,111528129770932844895207512),(1097,1148550411500175462),(1099,572023679304269880),(1100,92367097765991),(1101,12819292304),(1102,9076793500193768792262),(1103,63475626845951724394519942347268997222),(1105,117659958976631),(1106,207265727348828),(1107,299617157098871729127393263672),(1108,113643749955257346237980760),(1109,9445818464106203160752),(1110,1697927436048367708),(1111,13873095524261361426457),(1112,968374537145360528),(1113,963853891261898837),(1114,172627486760973),(1115,968378385771544708),(1116,761199607497760901),(1117,127243907135467845337817124),(1118,13208440776058035019814),(1122,207266532524117),(1124,954852741401976978),(1127,229255422976092),(1128,963857191877664917),(1129,136904834859048),(1130,562187348620339343439843333866102169722962),(1134,14093889002892973367390),(1136,14093889002893308993583),(1137,9224480056518695903379),(1138,106390195001530327400906769),(1139,56829486763040181729826283276793995346),(1140,84628054252205135909519377),(1143,11437512781245968539673),(1144,208915800162417),(1145,207266532720753),(1146,38690090862213657464078392),(1147,1071984266945257574),(1148,1148550411902967904),(1149,545000432608124984),(1150,4722911483302991560760),(1151,576509136519856153),(1152,954846692477181993),(1153,9224480056518695936147),(1154,1279072873788678164),(1155,1098971227744256132),(1156,1466500),(1157,134152700854420),(1158,140754200363191),(1160,616564265600477159501667254374),(1161,1603338648727339049),(1162,38689906381260472487575632),(1163,14093884491596563226711),(1164,576517933686865961),(1165,38689906381260472487575600),(1166,12282388612),(1168,117112149713044),(1171,140754200477912),(1173,135252682399910),(1174,1121518367436087494),(1175,9003056068993060733097),(1176,14056950472700959801394),(1178,9003002018100078084192),(1180,77380144776890474221011040),(1181,7261711762037355160627880752193637),(1182,113643749955257345163845657),(1184,178672921362436),(1186,73753182904656193365115084),(1187,73752408055811411581018258),(1188,4464643549974349226069),(1189,9003002018649968648388),(1191,38385719310234436111564804),(1192,609131789255712101706524459157),(1193,484602636411952779189355834112227136020578),(1194,972894630655066265),(1195,316949224417054771239547797592),(1196,7220854768124042736767942190104612),(1197,13208440776058035019846),(1199,136904768676053),(1201,1711437685174706284),(1203,1153058409173934249),(1204,1153054008509989022),(1205,486437144106803225),(1206,1004420376862843026),(1207,140204444393625),(1210,1031449121452834983),(1215,7969750132551123648656),(1216,4686017994055725391960),(1217,20106967047814817423504619951154987044),(1218,9445818464106941120593),(1219,25300967521),(1221,113643749955257345566507049),(1222,38690090871222506590371928),(1223,572020930860736537),(1224,132502493880422),(1225,1004421475435012249),(1227,9076883580980194254950),(1228,15237542093418371104823),(1229,208915800162395),(1231,968391031162069145),(1232,9003002018649834406021),(1234,1062975420436217989),(1235,100616253915238),(1236,9076883580981200863334),(1237,27985444949),(1238,27985444965),(1240,576522881623433252),(1241,8117540287063797284996),(1242,14093889002892973367351),(1244,4685981961960238653488),(1245,9003042525203930448004),(1246,8560320671284265689221),(1248,9003002016999425630355),(1249,959350843336982624),(1250,1044931881915957381),(1252,196271416377436),(1253,40545835399340253686292219034466033762),(1254,25502294113),(1255,9076870068531105128550),(1256,68626385290013863735756757141923094629),(1257,8560050449808729768068),(1258,633898146455035652434874384480),(1259,1117008714118381652),(1260,534854781218009700555769913480),(1261,16712130686),(1262,8892186428074330759270),(1264,963875335832797335),(1265,529893349174646373061598748805),(1267,1098976176955883653),(1268,1121530462130741350),(1271,108314177724565),(1272,1711438234393518165),(1273,38690312232151389829824559),(1274,1085471975613341792),(1276,1099004215441956997),(1277,4949472509238775234862699766775945),(1278,140754199847014),(1279,136903761911961),(1280,131956697014313),(1281,1031442526463361177),(1284,572023679639814200),(1285,4722911475605336424504),(1287,15237587135463301038142),(1288,117112149655684),(1292,881448370989410184924271812644),(1295,131949516365865),(1297,819750800968704165),(1298,108312969625746),(1300,1053968221517553861),(1301,125352446599209),(1302,9445854496201219956832),(1303,72846340952480183121256612),(1304,131956697145449),(1305,207266532655196),(1307,619044377030187124733630783666),(1308,136346489118761),(1310,1085497817693896908),(1311,132507057823962),(1313,73752887684684622807072905),(1314,824247252763721830),(1315,7933059319033064849561),(1316,14295515285),(1317,871548477452536439869004161056),(1318,63473233261631437767684383914425270348),(1320,75566940623002805772673187),(1321,10872889493),(1322,92370050875529),(1323,113643749955258444944179241),(1324,89070710726788),(1327,14056950472700959801399),(1328,73752887684684622807212180),(1329,999917878961954963),(1331,113643749955257346237980728),(1332,12544330956260780974100),(1333,208915733053537),(1334,38387674926355715413827632),(1335,4685995474408388223017),(1336,572019281996062768),(1338,5192905992137508986067989826895968),(1340,572023679639789624),(1341,1085493416090214536),(1342,9003002018649834406050),(1344,92366560895079),(1346,963858841145106578),(1347,13577348635934931615792),(1349,15906668763),(1351,115464000905005954993897519),(1352,7969952794534355320979),(1353,572023679639552025),(1354,134151761322132),(1355,208915800137820),(1356,8377170021392622182696826566017079),(1357,636376444901808522801557586022),(1358,208915330375781),(1359,4686017995155572588600),(1360,1098995419013480595),(1361,1531290399598616596),(1363,4722911477805164716057),(1364,572023679035809848),(1365,122610379292876),(1366,15790989451626938146908),(1368,38690090871220856718925880),(1369,1693423287000563768),(1370,1693423287000694840),(1371,8892375593001568485472),(1372,8781695123062290407526),(1373,113643491687322916472946713),(1374,7969961814379738693785),(1375,819752450236145826),(1377,75566866754954021261688934),(1378,972894628239057046),(1380,1414164371210371076),(1383,572020931934609449),(1384,141303955775638),(1385,7969817690944050552985),(1386,633898146676464143011992600752),(1387,1153058409173819518),(1390,76775977105067478829178982),(1391,125909316288644),(1392,1711437685510275164),(1393,819752450236145829),(1395,402911603534287470364605340761091014336530),(1396,229255959904341),(1401,9445854497302812221536),(1403,9445732885817342435424),(1405,125905424031891),(1406,1153061708312600672),(1409,77379369991116979216572512),(1410,783718705347731559),(1412,1053963823135424608),(1413,128657693253728),(1414,9224471039422762508390),(1415,4706086072897643498024874691166340),(1417,1693493105988542489),(1420,56631627620393),(1422,114912656744545),(1425,11678261344),(1426,113643749955257345633607721),(1428,9076870068534930751590)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2446302,get4 s2446302 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2446302 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d420bbc03d13b1 0xee2093c037024e 0x1d54093857f006e 0x169c38c403780aa) (w 0x12d406a89170936 0x1d542fc875115ba 0x164c3ac803706ae 0xde01482f100aa)) (q (w 0x21ac0ee80610e79 0x15c41f989d112b6 0x1d343e8879f0bf2 0x18415788d280c3) (w 0x1d342c085af088a 0x164c08780d50abe 0x27c4387864b0e0e 0x11da030c5f9092e))) (q (q (w 0x1f52093c1cd0752 0x11144dc81ef1006 0x15fc25a87df0b62 0x1841ab813f0772) (w 0xdc01487590ab2 0x1d62014c0550eaa 0x13d413f40379076 0x1f0c11040618992)) (q (w 0x58401441cd8ac6 0xb5c169817282c3 0xd343da83e90c2a 0x5ce30685870762) (w 0x70c07980ef041d 0x1c3412782510b86 0x20c44fa41cf8cfa 0x22453483aa83d7)))) (q (q (q (w 0x1b5c36d861f0d1e 0xd601a80c883e7 0x2182064c2090ca5 0x634408420f8892) (w 0x16e42e8848304a6 0x29441ce83ad1062 0x29f4161821d016e 0xb942c789350652)) (q (w 0x63610887590aca 0x9740bf81f90c51 0x1f5418e84b514da 0x1c1c3e8879f0936) (w 0x15ac2fd854f11e2 0x6c384425d889a 0x25b213fc5350a8e 0xafe07580e3063e))) (q (q (w 0x11242b585511305 0x9440e18242863b 0x24e41544243849e 0x2ae42c5829a86ab) (w 0x24d405e4357939e 0x1d0205ec11501a2 0x132c28640d18676 0xe162db883a822b)) (q (w 0x15541c4849f0b85 0x75e1d681d68713 0xee62fd84531561 0x12641ae81130961) (w 0x17d441788dd15c2 0x11342b585fb0a9e 0x1d0410881d086bb 0xd0c12582490e6e))))) (q (q (q (q (w 0x23cc53341d18676 0x17ec26c854f03a2 0xd041a1874b06f6 0xb3c14f83aa83a3) (w 0x21ac34f86b10226 0x1e7c3e8817f11ba 0x16f40fc81f10e0e 0x12d424d8a6d122a)) (q (w 0x1ea41ae417f8446 0x1bd437b879f0fa2 0x92439e429f94ce 0x17ec2a7829f059f) (w 0x191a14fc33b0686 0x237443582970226 0xfec3cf87d10852 0x5fc0fc81f10e0e))) (q (q (w 0x126c5378a6d0b7a 0x15ac2fd854f096a 0x7443ac417f889a 0xcec1a1817f03a3) (w 0x5fc14f81d082ff 0x16d4267805882ff 0x2c8c26885e680b3 0x183457b83e9101e)) (q (w 0x5a414e80591616 0x18343c783b10eea 0x1dd202cc343065e 0x2e20b4c403087a) (w 0x1e608f823300f2 0x292410e81850905 0x1f2c45787330e8a 0x14bc2df81d18e1a)))) (q (q (q (w 0x1dd4172832f0a86 0x1d642f7854f0b16 0x96438541f180b2 0x2c3439e82490467) (w 0x2b8438381690a6a 0x1dd4172832f03e2 0x1d642f7854f0806 0xaa40b4c37300b2)) (q (w 0xa741a18775071e 0xa5e2a78ae083e3 0xd0c14fc5650d55 0x175c241435d8eea) (w 0x26844d98163103e 0x150c297847d0a32 0xa742c582e5065e 0x1dd41a1829f0eea))) (q (q (w 0x10ea1bdc1f1053a 0x146405e845b0322 0x132c1ae853f0a5e 0xf9c1f482db1646) (w 0xaa41d6832715ee 0xd0c19780c106f6 0xa742c5877505ca 0x1642dc40bd83e2)) (q (w 0x2f605e82a50546 0x7c63ac85690771 0x1cca1aec3911089 0x1f2c39e88af0602) (w 0x23c4383870d091a 0x1c542f687590ad2 0x184c3aa81f10ea2 0x14bc0608059017a)))))) (q (q (q (q (q (w 0x1bb20f8c3430eea 0x7c44a882c307a6 0x1dd41728343065e 0x28a20f8c0c10a6e) (w 0x1bb418883ad02d2 0x2f44a882c31066 0xd0c19780c103e2 0x14dc297877505ca)) (q (w 0x8cc38385be817b 0x1bb41b9854f0bde 0x1cf405e829d12a2 0x1dd4172832f0182) (w 0x2f602c87590a6e 0x1f2c45787450e65 0x1bb41b985bf0e1a 0x153c2e3832f0a86))) (q (q (w 0xd720b4c7250bde 0x83c14f41f18ac2 0x2004386866d0b72 0x159418682830942) (w 0xa8c02c87590bde 0x1d442a88391054a 0x1b9c172834303e2 0x7c619787750182)) (q (w 0x1dd4172832f14f9 0x1dd42b280c10dce 0x11140c18024841f 0x3044578ab50e66) (w 0xa740c640258b8e 0x23c440f875508b6 0x1f443d485bd090e 0x153c01286f50dee)))) (q (q (q (w 0x24d42f785690b8e 0x7c428c820f02c6 0x304373832f0aca 0x1d52012c3430eea) (w 0x60c180825d10ba 0x1464012824b0e66 0x1dd419d832f0aca 0x304373822303e2)) (q (w 0x1d62012c20f0286 0xdc2012c02500b2 0x195a0a1c3ad0f8e 0x1d540a18a2f0a46) (w 0xd0c05e829f02fe 0x1d64012873d0492 0x10040b1840900b2 0x159428c82e514fa))) (q (q (w 0x304373832f03e2 0x92454c40258eea 0xa5c3838b0d0e7a 0x30437382e5065e) (w 0x15a43ba802506e6 0x151c02c87590bde 0x20ca05ec5430a6a 0x14d405e829d0422)) (q (w 0x1dd406086e7065e 0x1c1c1298a0e817b 0x1d5441888010502 0xecc1ea83d302fe) (w 0x1b9c14e82c3073a 0xd0c3ba80250182 0x1643ac85ef0ad2 0x74414b41438ea2))))) (q (q (q (q (w 0x1b9c172832f0286 0xe3c15483730182 0xd0c3ba802503e2 0x159405e80590eb2) (w 0x2a6437a40bd8eea 0x42c39e8249156a 0xcbc05e858b0b1e 0x1dd406086e705ca)) (q (w 0x1643ac85ef0ad2 0x10840bf845e817b 0x7ec15b830b0eaa 0x1f2c457873302ce) (w 0xdcc19782970e1a 0xffc2b080590eb2 0x941c782a9017a 0x960f883430eea))) (q (q (w 0x264c4a380f70d8d 0x1b4c4d3891d06d2 0x163417280b1106e 0x2a4202cc56107fa) (w 0x1ef441b80090152 0x1bc415481e905ce 0x20fc21c843f0fce 0x16341fe80590536)) (q (w 0x287c51584510ac2 0x2202cc199088a 0x291407287f7011a 0xe2419540bd934e) (w 0x23bc47483750b86 0x18cc35187a90236 0x1bd438086f70f3a 0x5cc39283411576)))) (q (q (q (w 0x1d341d886151646 0xe2c2f7869b0eb2 0x154c178805d02ae 0x1d5c22b82470ade) (w 0x3a439240e580aa 0x1d6436c802f1132 0x170c570874d090e 0x88c35187a91546)) (q (w 0x184c1c585630aa6 0x1d5c123856f11f6 0x15439980e50ea2 0x11442208758805f) (w 0xccc34d8aa9088a 0x1d5c399874d0536 0xaa2072c38b00aa 0x2bf447c883101c2))) (q (q (w 0x11041c284c90536 0x1e7437740e98c26 0x1d643818ae08287 0x28ac228819b01d2) (w 0x1543ab8553088a 0x3a61c581990446 0x1543ab85ef02ad 0x25020abc75501d2)) (q (w 0xab4449828b07f6 0x6f417b85c30ea2 0x1bdc0bd86a30f52 0x224041859f0dea) (w 0xa6c072833305be 0xbc409f81730e9a 0x1d5c2b782230aa6 0xe2c309819900aa))))))) (q (q (q (q (q (q (w 0x1bda072c0e90416 0x1c940438abb005e 0x1543ab856f01ca 0x55c3ac80e90332) (w 0xdcc44b402f8eaa 0x2c34123873c81cb 0x3961b1836501ca 0x87417780a900f5)) (q (w 0x1f9c31b800906da 0x1cf44fc858d0422 0xff412582470e4a 0x251424387930ac6) (w 0xccc1fe85630546 0x3a618a829b0e96 0x29a0abca3d1289 0x107c512813f043a))) (q (q (w 0x29e2b18807103e 0x29c55b835b06a9 0x8240b582bb0082 0xb4c20f88071062) (w 0x55c15284a901c2 0x164c0cc831501d2 0x29e309856307fa 0x20c455b82bb1605)) (q (w 0x12a407082d3100e 0xbc39e40e18c26 0xd940728b0d0b2e 0x2402072c45908a2) (w 0x3a62f7861303ae 0x1c941a0824b0f25 0xbac07280e9027e 0x3844a28157090e)))) (q (q (q (w 0x1d643a580a70e9a 0x111422883fd0ac6 0x29e51584590eaa 0x1d3405a82ed0f75) (w 0x27e4087836d0012 0x1f442c68211113e 0x91c38387250e7a 0x121c18c89f10496)) (q (w 0x158c2b4894502ae 0x3863a585f707fa 0x43c3a6858b11c5 0x107c4038a250b72) (w 0xa8c15284a9103e 0x158c3ac874b01c2 0x2d439440e187fa 0x16341b6807b0152))) (q (q (w 0x38405340e585de 0x28ac22c84450eaa 0x2ac27040a788a2 0x9419b87250e9a) (w 0x24504808f065e 0x1d64053816b02c6 0x1d32055ca2b0332 0x9419b87251406)) (q (w 0x28ac05380ab1412 0xdb436f40ab8eb2 0x20fc05486f10552 0xd240b1829b0012) (w 0x163402c82111216 0x1c9439e809513f2 0x287c055824b048e 0x28ac053856107fa))))) (q (q (q (q (w 0x162055c44508a2 0x1c9439e805986a6 0x322070c24b048e 0x121c4d9815b0402) (w 0x5a444b88fd06e6 0x11142c68b0d00b2 0x184c2f7856908a2 0x23c50880e1143e)) (q (w 0x50c37a40598012 0x3263ac873d1626 0x1c941a9813103c1 0x16439e819b0192) (w 0x58c5088009011e 0x384309856102d6 0x29c0cc87590156 0x287c2288a2b07fa))) (q (q (w 0x32604a83f880b3 0x324392802511f9 0x15a402c8865090e 0x38450f85ef0ac2) (w 0x1d642288a2b0156 0x2a043aa4059814e 0x1543ab40a78332 0x2aa074ca010157)) (q (w 0x158402b413180b2 0x15840cc81e480af 0x3a409880a70eae 0xce446a413180b2) (w 0x15940be4143874a 0x56e1fe8b0c82af 0x3bc0ea84270145 0x6740cf80f300e2)))) (q (q (q (w 0x8c445a8251048a 0x19d433f866b0dde 0x82c12c85750336 0x28e02c875680e3) (w 0x226c13a82d70a29 0x5a63ef85a881df 0x1ddc0b9cad10e79 0x17b44f8870707fa)) (q (w 0x156c0b4857f0b56 0x5a4122817282d3 0x20143aa83210936 0x15fc14d87250b56) (w 0xa4053874b0ae6 0x111405180550ab6 0x3a2051c1310eb2 0xc3a02cc0a300b2))) (q (q (w 0x28e1738353071e 0x82c45a812b1591 0x29400980348257 0x14a40818105151e) (w 0x23fc43c8087025a 0x196433c8a790496 0x1c1c3e881070e26 0x16fc38886bf0ad2)) (q (w 0x221201ac3410702 0x153c31340a58a86 0x5a61d887588263 0x1d620b9c9310b79) (w 0x158c365417b8c12 0xa94378417d95f6 0x4b4082418d8ac2 0x233c115419d810e)))))) (q (q (q (q (q (w 0x1142b3419f9106 0x1cb2081c103020a 0xc9a082c72f00aa 0x2de2c780b70766) (w 0x1d5a0e8c3af0eb1 0x25bc01441d7884a 0x7960d58ae283c3 0x3a20f8c05505c1)) (q (w 0x84443340e99456 0x8ae2b1881a841f 0x265a118c56313f1 0x6b401442338b1a) (w 0x4f604b813c8053 0x26ca0d6c0d30fe1 0x159453e425d9422 0xa8e2988544853f))) (q (q (w 0x162156c0971349 0x158c1bb4059860a 0xb4e2c086f28577 0x4a2170c2e9096d) (w 0x15a454f41298496 0x6ee23481ba85cf 0x5b2175c4550915 0x155c3fe416d88ba)) (q (w 0x6761c1819c85df 0x1be2180c9210e89 0x34c4f143058a9e 0xc662d28a9a8617) (w 0x25aa195c531086d 0x15545564339866a 0xd762ab8ae886ab 0x26021b8c45909d5)))) (q (q (q (w 0x7dc3ec43758a9e 0x9be19d826e86ef 0x3ba1bdc61313a9 0x158420940ef84f2) (w 0xe262ab86bc870b 0x1821d6c54f1029 0x864072406189ee 0xebe10b889e81cb)) (q (w 0x1d621d8c24515cd 0x161c3ac43b38b12 0xf162da87588773 0x1d621e3c5b70eb1) (w 0x181c3ac43d38b0a 0xfbe2ea875887cf 0x1d621fcc60b0eb1 0x13243ac43ff8bbe))) (q (q (w 0x101e26387588803 0x1d62209c4cd0eb1 0x9a43ac441d8bba 0x109e268875884d3) (w 0x1d621ddc3bb0eb1 0x9ac3ac43b7876e 0x9b6136875884d7 0x1d62214c4cf0eb1)) (q (w 0xed43ac442d8c1a 0x10be2f38758876b 0x1d6221bc5e30eb1 0x17843ac44418bca) (w 0xf062e383c088c3 0x135a233c5c709a9 0x171c1df446b8b8e 0x11b62e38590877f))))) (q (q (q (q (w 0xf0a139c5c704e5 0x11e440f43c38b8e 0x10e448881e908ce 0x11742bf8055087e) (w 0x1844579447387fa 0x9643ea447793b6 0x110c0b4829a8917 0x1236201842908c2)) (q (w 0x10ba198c2df0661 0x4841df448f895e 0xdcc0de41218652 0x12661c787e8877f) (w 0x52a24fc20513b9 0x80408a414b880a 0xaa407a8692822b 0x52c181822081eb))) (q (q (w 0xe64258c2130aca 0x9ac1b08a230326 0xfe41e9843708c2 0xf1415444b98802) (w 0x12e625c84c7878e 0x88404a87810e3d 0xec2264c8a3072a 0x46e3ce809d0236)) (q (w 0xed41dd84c90ead 0x84c21b842f0a5e 0x20c40f28abf04da 0x15422284b91156) (w 0x79620083f907a6 0x10bc21c83bb0535 0x20c455f826d080a 0xec620083f907a6)))) (q (q (q (w 0x288c0c984b10725 0x1184135836107a2 0x22ac28984c7086e 0xfe420081e50762) (w 0xa3c39241e587a6 0xa6c21e8398851f 0xe4e20282130872 0x79c1cb83e30501)) (q (w 0xe4e28983930326 0xe3c0a58b1d0325 0xe4c1b185130aca 0xc9c5944395872a) (w 0x9cc0c9811f080a 0xf8c1ed828103ce 0xe4c1b08363072a 0x412139c51303ca))) (q (q (w 0xb9a193c7670672 0xc9a1c9c757048e 0xc9e356805509b2 0x22cc3b383350209) (w 0xc9a19ac05509b2 0x1cca193c335090e 0xe5639283358496 0x11021cbc0550eae)) (q (w 0x144a1d8c3b304d2 0x99413a82d708d6 0xa6405f43bb9136 0xaec3a980088973) (w 0xd8c54580370462 0x295a15dc3b306ca 0xb462a782d10dee 0x56a264c54f12ad)))))))) (q (q (q (q (q (q (q (w 0x17bc098415b8ac6 0x4940f541318ad2 0x37c4854125827e 0xb5c03784170f6a) (w 0x4fc44d82750776 0x49206fc5630c26 0x56c06f81eb015a 0x2a2c15d8231008e)) (q (w 0xe64153836506ce 0xb0455586130582 0xa740c7800881bf 0x291c07c85a30d8e) (w 0x24c07b87b50782 0x9a444d826705ae 0x24e1a9813f0c26 0x24c0f580ad1589))) (q (q (w 0x4fc06f838f06a6 0x7ac056823e81bf 0x1ed207cc53b0a92 0xe641a982e50782) (w 0x9a444d826705ae 0xb0406f836301f2 0x24a06fc613027e 0x2af403183990606)) (q (w 0xb5c3da83610782 0x4fc134889b04ce 0x37c39e40638c26 0x1ccc1cb80ab048e) (w 0x144a07cc0d30127 0xf72092c1af0356 0x3dc530807b046e 0x814309812510ee)))) (q (q (q (w 0x4941ed84b6824b 0x57c10e80090a96 0x4f4108856505fa 0x11ec23c847d054e) (w 0xa9c1cc8093094e 0x59c25641258582 0x24c16081250357 0x6be209842e824b)) (q (w 0x9a4140881107aa 0xa4c45842378c26 0xa7401f80030176 0xf540c387f3036e) (w 0xa0440881410272 0x814309849f07ba 0x6e4222813084eb 0xa4e10280550eae))) (q (q (w 0x7c54581b10731 0xb0401c86c108d2 0x60c004401f840a 0xc1c0d840398526) (w 0xa7401c832d06b6 0x81411b837300aa 0x184c3da832f003e 0x9d413b889b05ae)) (q (w 0x6c604980f9024a 0xa4e231818b0371 0x15a42ca8813052d 0x2d417683288577) (w 0xf042c782bb0072 0x6c41ce8361079e 0xb5c00f8293053a 0x94c44d826704ee))))) (q (q (q (q (w 0xdcc102823704ea 0x3e404980550eae 0x17bc4ab401f824a 0x6fc16b803e8073) (w 0x153c01c40f98a26 0x49610280928073 0xaa414d83630da5 0x18dc0fe80088363)) (q (w 0x14b4211801d01f2 0x4740d884390a7a 0xf6c1408053023e 0x144c1e883e305ae) (w 0x6140c481bf07fa 0x49430984630372 0x59c1608093094e 0x47e2e5811d8126))) (q (q (w 0x10dc1e88123040d 0x49623183d308c2 0x290a0d8c4630c61 0x6fc2b280971242) (w 0xe620fec1650732 0xd5c0fe800905c2 0xb040d8850507b6 0xa9c08e809308c6)) (q (w 0x65a08ec613023e 0x144c4e283e301da 0x7c0498613040a 0x1d5a076c005023a) (w 0x290c197811f8072 0x6dc2b280971242 0x79c2b881650732 0x121c1b9805504d6)))) (q (q (q (w 0x129c15380930582 0xcbc2b8811e8363 0x24840298a4304da 0x6dc45c8565012e) (w 0xdcc02a81650732 0xa9c04982c1090e 0x1400f8197094e 0xe208fc2810362)) (q (w 0x14f423080ab0dce 0x159404b81650442 0x2e41cc83250e86 0x4e41ea83df027e) (w 0xb042438373023e 0x11f4153801f0126 0x140c27f84450006 0xe608e829d01da))) (q (q (w 0x3b61cc809503fd 0x47e136826b00a5 0x4fc07683530731 0x24c15384a701db) (w 0x48c02941b18582 0x2044591806f0f6a 0x5340c085010366 0x24109815f01f2)) (q (w 0x11ec16082e1008e 0x814309803908fe 0x47a091c0930362 0x152c0da846d00de) (w 0x2a5400482150442 0xd1418382ff0a26 0x48c1ef83db07ba 0x81402383990aca)))))) (q (q (q (q (q (w 0x11f423d80390c26 0x24c1608055054e 0x65a01cc11d003e 0x217407c81e7000a) (w 0xa04256846902ce 0x12b2023c2050c26 0x11c1f1851308d2 0x24c1608613040a)) (q (w 0x11e01c811d003e 0x2b7c21080c90521 0x12b42b181bb15f6 0x6ac023811d0a06) (w 0x47616080930072 0x48e06489bd02f9 0x474256817d88d2 0x24c01c81ab008e))) (q (q (w 0x25d442a40398582 0x6fc0dc85631616 0x6ac0dc81e9095a 0xe4276847909e6) (w 0x7e1608093003e 0xcbc3da83610551 0x13b40d581228073 0x229a023c4f308f2)) (q (w 0x1ab4200409388a2 0x1ed41a688a30126 0xe6401c80df06c2 0xbc42a9813f0e66) (w 0x13bc00f848706e6 0x12b402380ab09e2 0x1d2a023c2c108f2 0xb0402380df9612)))) (q (q (q (w 0xb04584404788f2 0x13020c0c479023b 0x158c04c800902c6 0x217404987328133) (w 0x2c8c2b581970072 0xdcc11b84130802 0x13c4279801f090e 0x154c23c82c1095a)) (q (w 0x2ac27781810e96 0xa5c07387228127 0xd044598a630bde 0xdcc04986ad065e) (w 0x2ac257801f090e 0x6041cc83610e96 0x1e00382c1008e 0x24a073c45105cd))) (q (q (w 0x6040038099000a 0x11e416084ad008e 0x2c8c01c86ac800f 0x13c400f848706e6) (w 0x11e416084ef0156 0x39c3994047800e 0x11c0f484cb10ba 0x12b400f8487000e)) (q (w 0x1e05584790582 0x204201cc1370071 0x140c2808b230232 0xa6c31a883f0322) (w 0x2400d802101ae 0xc0c17482610442 0x8442c68b0d087a 0x11ec23e8565000e))))) (q (q (q (q (w 0x1b9c2cf4021823a 0x6f43b840478a9e 0x19bc3ce86f5008e 0x15439e85750dde) (w 0x2e43e9801f06e6 0x5bc02881e713ea 0x64c51184b08127 0x140c23181e50126)) (q (w 0x129c41f89a9088a 0x24e010811d08fa 0x5640cf86630061 0x41439d8771077e) (w 0x14c0f6825305ce 0xc44521802300de 0xf54004800b012e 0x2e436982130aea))) (q (q (w 0xb9456185170e7a 0xa6c24683450532 0x140c2808463086a 0xdcc02a84d9088a) (w 0x184c003801f090e 0x11ec23e84a70aca 0x24c010811d08fe 0x208c55f82728017)) (q (w 0x2404b8a4314c2 0xa6c1a282e50296 0x2c21d85650c26 0x129c00382c10126) (w 0x8408e847b08fa 0x1ccc07483928017 0x129c243873d00aa 0x8e1e98021023a)))) (q (q (q (w 0x1dc43b383bf10e1 0x15426c82e7020a 0x82c12c801f090e 0x1dc40de866e8063) (w 0xc40cd80590dde 0xc600f837300aa 0x279a011c0230015 0x15944c88009012e)) (q (w 0xc4173873a80b3 0x7c24380550e7a 0x4fc1a988868063 0x14f402c802280df) (w 0x55c018400b8016 0x129c22284630866 0x152c1e9843d0042 0x85423d856505d2))) (q (q (w 0x8608e847d0016 0x23c253879b0441 0x47400582150aca 0xc041ed85128047) (w 0x23c0108023040a 0x184c003800b042a 0x108c00e80f88017 0x12b409181bf0ac6)) (q (w 0x8141cc82a70356 0x2c30980070582 0xc9c03c86d28043 0x7401380eb0442) (w 0xff42b184230c6e 0x1d42c589e08047 0x874004854b161e 0x106c0b581630436))))))) (q (q (q (q (q (q (w 0xd8c2b183fd0046 0x47c44d82a706ca 0xf6c14083991516 0x14141e883e305ae) (w 0x1d2c00f82c106e6 0x8e01086130016 0x240c3da858b06b5 0xe6404c836106ca)) (q (w 0xb0402a83fd0ac6 0x86c10e80f48063 0x5ac0b180310012 0x144c4188ab70016) (w 0x1c25386130046 0x14f421d40318582 0x144858221157e 0xc42118637004e))) (q (q (w 0xb04253856307fa 0x8c28980210016 0xb0424280070c26 0xb0424240058016) (w 0x1c92011c00b0043 0x116c01140278eea 0x9c3ab4005800a 0xe9c07c402380aa)) (q (w 0x814234816714f6 0x2ad2018c5630c26 0x1662a785ef115a 0x15451c84870eae) (w 0x1e6012844a80eb 0x1ccc018810b00b1 0xdcc02a80750eae 0x14003801f090e)))) (q (q (q (w 0x2a2c0d5817c8063 0x129c5844059854e 0x81402c839901da 0xdcc03a40598582) (w 0x1643998005003e 0x82c13740058062 0xf540d78b228063 0x118203ac2770c26)) (q (w 0x4941e9873702d2 0xee4161409382f6 0x121c452409782d2 0x11c02c87328133) (w 0x7c1b9810b0132 0x2ac2b683150a9e 0x229402340998016 0x42c04b873700b2))) (q (q (w 0x264049829d0ad6 0x153c00f848706e6 0x12b423c847d0156 0x22243a840598582) (w 0x2e1b980590016 0x1660b483b908c1 0x11e427884130071 0xccc011874d00b2)) (q (w 0x131c3a5817b0156 0x2c01040238582 0x2c25380de8017 0x24bc44c40218582) (w 0xbdc2cf8283088a 0x170c38686a50f96 0x14b4011874d05be 0x118402c856b0a72))))) (q (q (q (q (w 0xdcc1b08365006e 0x2c0bd801f090e 0x842a982f1000e 0x129c16082a90156) (w 0x28cc2cd40078016 0x1600280068017 0x1428683e10a1d 0x10c42d18060803f)) (q (w 0x18c07788ab08de 0x154569883103d6 0x8609f8613000a 0x1444152846b08b5) (w 0xb5c031826901de 0x8442f81e71062 0x2af42d18ad312fe 0x184c00280d30162))) (q (q (w 0x3dc03d4021827e 0x8e04582ed01ca 0xde134842d0501 0xe620083f9086d) (w 0xa02030c36d01ed 0xa6a031c20907f2 0xf1402cc43900b2 0xf4c20f84ab0852)) (q (w 0x5a4220407b87fa 0x47c26380388117 0xecc21b409387a6 0xe74247409984d2) (w 0xae416b80928173 0x8b206fc4010a26 0xcec050859f0f46 0x1002072c2490ade)))) (q (q (q (w 0x89a073c4af001a 0x27e12f8179013e 0x1442074c169085d 0xfaa002c3eb000a) (w 0x19452a40ed87fe 0x3d60e883b080cb 0x127206fc42d01bd 0x37a082c42d13b6)) (q (w 0x2ea085c20508c6 0x29410c83b102d2 0x2c8c0c387f9047a 0x10b406983b30272) (w 0x157c0b040a584d2 0x12402d84e68177 0x12631c86d50066 0x15b42fd84950991))) (q (q (w 0x102a02dc38b0666 0x114c02d411985e6 0xe2c290895680b7 0x144a08ec3410d4e) (w 0x1d32091c40108c6 0x2ec1bf87250ede 0x4143ab87510e96 0xf1458586ec824b)) (q (w 0x12e209bc09506a6 0x4fc1a98ac5009a 0x49609287568273 0xe3c00684290551) (w 0x10bc1f484af0722 0x5861c889388297 0xf4c1e28429086d 0xe2c0d0802e82fb)))))) (q (q (q (q (q (w 0x154412381590e96 0x462fd80108303 0x88c0c081570271 0x1c943a88125023e) (w 0x6060c087508273 0x2b141da8169017d 0x88c216814b02ae 0x4940c08353027e)) (q (w 0x39c07488b2817f 0x68437b872d0b3e 0x15bc2a8838b037a 0x52e0ac8457048e) (w 0x10b421783b512d1 0xaa42a081a482af 0x6061e9817d0072 0x1e7c42583171331))) (q (q (w 0xfcc08b831d0d86 0xf5c1ec85110302 0x20c4394856502ae 0x10bc1da816903a2) (w 0x1c9c008872d01ce 0x56409c80bf0296 0x15bc2a8842d048e 0x1ccc3a884a1024a)) (q (w 0x65410b823e8023 0x1cf205fc0ad01b2 0x18ba06cc01104d2 0x12430c808301e2) (w 0x14941fa83f7008a 0x26c0d1870d0a4e 0x52433489b10e96 0x4dc11f816f153a)))) (q (q (q (w 0xecc04c82111256 0x1b8427284af0e7a 0x17ec0fb89ad0cc6 0x115c2508551085a) (w 0x7ac3aa404982b2 0xecc108823f015a 0x1d4406c80490e7a 0x1c943998011024a)) (q (w 0x22ec38685bc8023 0x17ec2a881590496 0x8a439e40498942 0xfc414d844302de) (w 0x1bdc3ce87ed1226 0x94225859f0dea 0x92c22b84a10aa2 0x228c1ff841d04a6))) (q (q (w 0x1206cc26902d2 0x1d5416b84011062 0x50406c80250896 0x1284216826d023e) (w 0xc6a06cc0490496 0x1bd437b86a90fda 0x1d9419d80a10b3e 0x92c22b85510e8e)) (q (w 0x3943a640a19146 0xa6c29f844302de 0x112c36283d3086e 0x154421680e7004a) (w 0x92c0ac84570942 0x5a4050873d01b2 0x2863a88049073a 0x1d44073c0490ea9))))) (q (q (q (q (w 0x1e603c84008273 0x10b4050842f0272 0x1d4406c824b0942 0x149410888e68143) (w 0x1bdc35487ed1226 0xcec2b6859f0dea 0x92c22b85510eca 0x49401280108273)) (q (w 0x110c0c888108293 0x100401c853f0536 0x4e441881490896 0x12841ce83b502d2) (w 0x1d4406c80490496 0x49400880a10766 0x10bc03c80e68073 0x10b412580d90072))) (q (q (w 0x1d442508011024a 0x111422480de8023 0x4600887328073 0xa8c21381890ec5) (w 0x31c311404987a6 0xa1430c82f902ba 0x1e5c121864101fa 0x24140e281c70386)) (q (w 0x1cc32c824f04a2 0x1c1c38987110cf2 0xe2c0e785c30d4a 0x12841058555010e) (w 0x1e60c28a4880e7 0x5da050c32f02ed 0x28426440c786a6 0x228c02d838b0e52)))) (q (q (q (w 0x31a02dc4530bf6 0x16c3a587250282 0x34202dc4a10282 0x114c02d86b5154e) (w 0x16e25088a30bf6 0x1fbc2f4830b0589 0x1d34018873c818f 0xb5c28880c70e4a)) (q (w 0xffc02d87550072 0x1d442aa842d02d2 0x1fbc1348253024a 0x47c0a0801104da) (w 0x12bc26384608063 0x1704387864b09c6 0x12cc3da8373058e 0x1d42063c3b915ee))) (q (q (w 0x474392405b80b6 0xd341a2874b01a3 0x17ec229805b018e 0x4942aa8011085a) (w 0xc408f814104d2 0x1c9202dc7510942 0x6dc01e80c7859e 0x20b42cf816f029e)) (q (w 0x1e7c33687cb0856 0xdcc2e187070e1a 0x1ed41f584af065e 0xb5c002856b07e6) (w 0x16c3aa810b0072 0x1fbc0a080310942 0x10b4134826d023e 0x4943a885550022))))))))) (q (q (q (q (q (q (q (q (w 0xed42f5842e800b 0x10b414081ef0fde 0x17ec00285550022 0x1d4424a812508a6) (w 0xb7433689528063 0x82c2de81730e1a 0x1241f9817f0e46 0x1554459874b0aca)) (q (w 0x228c24a84530bf6 0xf541eb88a30d6a 0xf6591813f02d2 0x126373856b0d69) (w 0x1e7c19182950821 0x2a7435a8707065e 0x1241dc84410a82 0x10bc25784270ad6))) (q (q (w 0xc409f8b23007a 0x494008842d0ea2 0x150421b403d800a 0x1d2c2b284a3061a) (w 0xa0c392874d02ea 0x1bdc35187ed0816 0xfcc2b58555008e 0x144424380c70ea2)) (q (w 0x10bc0b483d707b2 0x27d4140841300ea 0x81408580391022 0x10b43a8803d0eaa) (w 0x1600281250022 0xdc10280310ea9 0x160088005014a 0x1cf2008c3b90115)))) (q (q (q (w 0x24844e5403181a6 0xf619e84c88073 0x12842fe838712ad 0x126120887e808f) (w 0x14a023c551008d 0xecc3de8063017e 0x16e209805384d2 0xb742b280951395)) (q (w 0xf1c1de40638e96 0xe1c4e4811680eb 0xa02045c4a10bfa 0xb7c52f40a58402) (w 0x17fc3a580d505de 0x276c0f089270202 0x1cf42bc875707ce 0x2ac3aa83f301a6))) (q (q (w 0x2fe3998751000a 0xcbc19e80630dd1 0x17f402383870416 0x142a880310942) (w 0x15ac3a8844907e6 0x1458c8733017e 0x1241a540318ea2 0x1a94336807f0816)) (q (w 0xb240aa879f0cb2 0x26c438387130e1a 0x7c44e683870fc2 0x157c2d6832f0aaa) (w 0x125c1f9875713b6 0x126392812d088e 0x124031c3e70ead 0x1401880ab0eaa))))) (q (q (q (q (w 0xd0c02340498ea2 0xe0401e407f8e4a 0xc403f8004807b 0x1242b587510892) (w 0x118418f83bc8063 0x2a2c136869d0276 0x143414082d9098e 0x100410281230572)) (q (w 0xf4c00283f908c6 0x217c1de40498062 0x1d5a03fc543078e 0x18c399803113fa) (w 0x31e134820e817f 0x1ac03386e30091 0x81415c85130126 0xc41fc840108c6))) (q (q (w 0xf42b7873c8093 0x1fbc1bc87bc807b 0x29844fd813501d6 0x2484035c74d0692) (w 0xf43a58565012a 0x273438687cb0d06 0x1243aa8a31092e 0x31c3a880bf000a)) (q (w 0x238c004403d8062 0x6fc14d8165043e 0x131c033883f0806 0xae428984ad0126) (w 0x100423182050a1a 0xc41e983f91322 0x35649e87248093 0x273438687cb0e7a)))) (q (q (q (w 0x31c2a88005007a 0x1243aa80bf0062 0x1243aa86010ea2 0x1f1201ec0bf000a) (w 0xf4399404984d2 0x1cf4024874c807b 0x26b437b8683164a 0x75c2fe84570aa2)) (q (w 0x1263a88005007a 0x1c3433686e512b1 0x56402483870b7e 0x128401e84570aa2) (w 0x140eb85fd0ea2 0x68c11282628093 0xd7c01983a30352 0xa24079887f04a2))) (q (q (w 0x1a2431d867b0d02 0x130c36b86d50dba 0x103c0ed80450a4a 0x74c0ea8a190912) (w 0x19e4335866d05d6 0x1b8416682c90f5a 0x1c1c389870d0cc6 0x26b444185c506aa)) (q (w 0x15542ff8387139a 0x125c0ac8031000a 0x1240fb875108aa 0x1fc2174005807a) (w 0x14c02d80510132 0xce56a850c8063 0xdd4399832f0071 0x159400284a11232)))))) (q (q (q (q (q (w 0xe63a8844907e6 0x22d416582850565 0x33c0e184750542 0x128408882590d9e) (w 0x1f4408386790e1e 0x29ac38886bf0e0e 0xcf41ba85f70aa2 0x75c00285690ea2)) (q (w 0x1ccc069873d0706 0xe0c2b485f705a2 0x143a881d7067a 0x10c01a403d8e4a) (w 0x9243898659033a 0x21c12a8a0914d6 0xcf41c1803d025a 0x75c2fb87510aa2))) (q (q (w 0x115c5924035800a 0xa0c4aa8724807b 0x20b4205832f029e 0x12841f9844906ea) (w 0x14535870d0cda 0x1c92021c7510aa2 0x116490856500d6 0x17c083804b0ced)) (q (w 0xcdc1d6824d13e6 0x292402283c9074a 0x17dc3a580431322 0x1f441c385690942) (w 0x29ac38886bf0e0e 0x6643a88551000a 0x4f443180088087 0x1d2c3a6873d0f06)))) (q (q (q (w 0x193402383751322 0x15a40218343131e 0x14535870d0f96 0x1cca021c7510aa2) (w 0x154401e40478116 0x142fb87510e66 0x1cf405880bc807b 0x1a0c19787250e9a)) (q (w 0xf439984570cb6 0x15a42fb874b008e 0x14535870d0f96 0xf602187510aa2) (w 0x10c01e81290e65 0xd4535870d0f96 0x75c2b487510aa2 0x25fa01ac755000a))) (q (q (w 0x24844fd403d81b6 0xd4c04a80eb012a 0x46431f40438aca 0x12fc1f98449069e) (w 0x71c07880f303e6 0x1b3c128810d151e 0xe2c39e80ff0416 0x1a9433c84a1006a)) (q (w 0x173c2aa870d0cda 0x200438387d10ba2 0x142b487510bde 0x11c021874a808f) (w 0x4fc06989f504a6 0x1c940558035040a 0xb5400f829e8087 0x2a3c0998102803f))))) (q (q (q (q (w 0x220c14282f5021a 0x1c5c0ef8153081e 0x1ccc0ac845714ae 0x12842aa80350716) (w 0x1c1c3e886790ad2 0x19b4389866b0cb2 0x17bc400870d0f96 0x2842023c751000a)) (q (w 0xaa44d4801b028e 0x152429d80390442 0x58406b84990536 0xd4c04a8299110e) (w 0x4fc023874b0aca 0x2ac2f780350c26 0x6e3928043000a 0x1cf416a82330065))) (q (q (w 0xcd41248445040a 0x1f443e58ab30b32 0x16f41ba87070e1a 0x75c2b485ef004a) (w 0xd4002801b0c26 0x1d543a884a10aaa 0x138c1d081268037 0x137c46e839f09ca)) (q (w 0x125c25a83f3088e 0x1e7c00d85f10ea2 0x1c3433687070fa2 0x142ba870f0c96) (w 0x125c38389628067 0x1d4400d80050aaa 0x5740fc894e806b 0x29c4435820d02aa)))) (q (q (q (w 0x1f442aa83f31362 0x1d442f886550e0e 0xe600285750036 0x574143802d002d) (w 0x9640958073116a 0x196438386790e1a 0x1d442f886550e26 0x21c1c580050036)) (q (w 0xcc4f480cd0e4a 0x27c439987570abe 0x6c24b80050be2 0xcac21f40178ea2) (w 0x62c0408321016a 0x21ac4f484650472 0x30c12982650e9a 0x34c10887251276))) (q (q (w 0x1afc00b873d0b06 0x1aa43cf87d10d4a 0x27c4383870d0e22 0x157c3a884970e96) (w 0x142f887330eae 0x5c439240178036 0x1ccc11182d303c2 0x143ab801703c2)) (q (w 0x27a2016c7510aaa 0x205c435874d068e 0x160c108893b04a6 0x17c42af87510e7a) (w 0x1e7c3e8802d000a 0x1d5c00b89cd0e0e 0x208200bc01b0e66 0x29c4245815503f2))))))) (q (q (q (q (q (q (w 0x23740ee81131362 0x1e7c3e888bd10d6 0xfcc2238571006a 0x17c400b87df13fa) (w 0x6c3a887330aaa 0x6a00bc757000a 0x143a88017055e 0x15a44a4874a802f)) (q (w 0x294c0d38008805b 0x1b3a019c74d0612 0x614202814d0382 0x19e4019821302be) (w 0xe4383832f0666 0x6c3a88a9d0d6a 0x1cf400280170ad2 0xb43a580d3027e))) (q (q (w 0x1d4424b80171462 0x1ccc002801b09b2 0xf242458044805b 0x25439e80c10aa2) (w 0x1d4400d8017000a 0x254490806f01a6 0x94392802d0e66 0x6c3a886b5002e)) (q (w 0x5e00280170ad2 0x5c3a882af0009 0x48419140058036 0x252a00dc89d002f) (w 0x5629a801513de 0xb604680a91385 0xce12582470e45 0x173a01ac7df1459)))) (q (q (q (w 0xe62b4825b097a 0x10e47481090ce1 0x1cfa022c9a714b1 0x12023c7270492) (w 0x2a8400440498812 0x210c0b389911212 0x1584124873100a3 0x1439c875507fa)) (q (w 0x21940b3873280b7 0x1bdc3d485bd090e 0x15a42f780250b3a 0x143aa854f0ac2) (w 0x17f416387e080bf 0x37c2898487004a 0xfe4049820900da 0x63402d805f0802))) (q (q (w 0x143aa83fd0e72 0x16c028873a80b7 0xff42b087550e72 0xb3c2ce4051800a) (w 0x126c4b1870d0f96 0x17ec2a78569004a 0x1f2c49e873c80b7 0x17ec2a789cd0e1a)) (q (w 0x1084146807a80bf 0xff42b0845f02ce 0x17c2168733000a 0x14602884d900b6) (w 0x2424110807913a5 0x16e22f884302ce 0xff42b080510e76 0x28ba028c0050182))))) (q (q (q (q (w 0x13c511829b076e 0x131c21d843908c2 0xf4c20083f90126 0x141fe845b031a) (w 0x1d1c2b787c880bf 0x1682035ca0900be 0x17f40358459130e 0x30401981990686)) (q (w 0xf2c27e82d480d7 0x116c309811506f6 0x1f440cc829b0eaa 0x121c44b83730dea) (w 0x1bdc3d485ef0b7a 0x9406080331566 0x32a036c0050a9e 0xc5449a83ab00fa))) (q (q (w 0x18841ce86b300da 0x266c1b9838d149a 0x153c2b088970f2a 0x1bd43e885ef0ad2) (w 0x1bdc3d487010c66 0x9406080331566 0x1ae39e800500d6 0x664035805f0ea9)) (q (w 0x11642fd88f480d7 0x153c019802500d6 0x1de2028c0510182 0x1443ab406b8156) (w 0x1b60128ab280a3 0x131c21c8ac30535 0x158422d8401031a 0x1be00283d307fa)))) (q (q (q (w 0x141fe856100b5 0x117c42189ba80b7 0x1404a83fd0ac2 0x1f2c038859a80e7) (w 0x29ac12387130e1a 0x153c2f983c90e66 0x1d5c39e80718ad2 0x1e6028872500e6)) (q (w 0x12bc3ab83770ea9 0x1b1c262829b0796 0x24511841b0832 0x2c2c027831100ee) (w 0x2844399821b06e6 0x5ac0b1825d0082 0xd4c05180d71386 0x25403980790192))) (q (q (w 0x1402885610e4a 0x1cb424d837080ef 0x1cbc02d872100be 0x287c02e405b8e46) (w 0x1cf42b78733048e 0x86c2a5405d8eae 0x4dc0b581631422 0x1cc02f805d0192)) (q (w 0x158403b83d300b6 0x146002805107fa 0x3d202dc3730b7d 0x2a4a02ec42d078e) (w 0x20c202fc7250496 0x2044512823b0166 0x219408a880701de 0x1ea41d785bd090e)))))) (q (q (q (q (q (w 0x163437a86f70fa2 0x1ce002861308b6 0xa7a036c06d0e49 0x16f402d8487103e) (w 0xebc00f405b800a 0x20c402d87070fa2 0xcbc37382e5016e 0x1cc03680e10b32)) (q (w 0x15842f7856900be 0x84427d87330b1a 0x18200fc00508b6 0x22dc05a86df04ce) (w 0x2924485816b0f86 0x16e00282110ac2 0x53424184cb0395 0x16c0b1818f11ee))) (q (q (w 0x158417889d70ece 0x116c108858d07fa 0xb5c1bd405b800a 0x132c1c783690ca6) (w 0x7c035405f8552 0x1584002401f89b2 0x1ae2ad800480c3 0x12036c5630009)) (q (w 0x11a4002407382ce 0x1e620c800480ef 0x1203ec41b0009 0x124145407f8952) (w 0x22e37580048103 0x12046c1630009 0x1084002409382d6 0x12602486568157)))) (q (q (q (w 0x12059c6b70009 0xfb400240b592ce 0x2f65018004816f 0x1205fc85d0009) (w 0x18dc00240c39452 0x32e3e18004818f 0x12066c3850009 0x28dc00240cf928a)) (q (w 0x36e53d800481b3 0x1206fc22b0009 0x28fc00240e1855a 0x3ae3ed800481cf) (w 0x12077c45d0009 0xff400240f188b6 0x3d642d800481e7 0x1207ec45f0009))) (q (q (w 0x8c400240ff89f6 0x41e4de80048207 0x12084c4150009 0x2b5c002410b90ae) (w 0x44657d8004821b 0x12089ca2f0009 0xad400241158376 0x1a60348004822f)) (q (w 0x1208cc1fb0009 0x5b4002411d86a2 0x15e02b80048243 0x12091c1cd0009) (w 0x9c40024125856e 0x4a60ec8004824f 0x12095c6650009 0x11cc002413384fe))))) (q (q (q (q (w 0x4e60c68004826b 0x12064c0c90009 0x56c002407b80f6 0x4f617d80048277) (w 0x1a62002cadf0009 0xe1c09681430d72 0x10e20a0c0f30be6 0x50414d883f00be)) (q (w 0x21b4524890b0196 0x153c397805b062a 0x3c409c801f0a36 0x8442c680f300c2) (w 0xb9c24d8754803f 0x3fc3998a1f0496 0x1204233405b8e4a 0x3cc21f84390322))) (q (q (w 0x16c3ab405f8b1a 0x2a436f401f803e 0x40c1b7805b8012 0x4e407b805a8273) (w 0x1340468a110276 0x25408184911216 0x1441088061003e 0x92c1a18a0a803f)) (q (w 0x287c39283870bfa 0xe444e080ca80b7 0x18452482a91216 0x10b402e817d0186) (w 0x1bc07f873300b6 0x24ac0c78211047e 0x16e3ab858d04d2 0x40c037c0a90011)))) (q (q (q (w 0x24ac11f818f00b6 0x8442c6801f04d2 0x1cc09a401f80a2 0x3ac11783e70242) (w 0x17c1f7405181de 0x424117854b0872 0x1444048211121a 0x7c02a80ef0afe)) (q (w 0x1cca00fc0f300c2 0x943924051943e 0x17e03b875480b7 0x3d2030c01f0e95) (w 0x38a054c06d00e6 0xec1ac87ef015e 0x241848091020e 0x4440c481850f7a))) (q (q (w 0x255a01dc01f0216 0x17f447e40918936 0x11c46280d4815f 0x153c2fe8387015e) (w 0x7c39584870ade 0x17f41c440478152 0xa0c023873f0e46 0xec05584870e56)) (q (w 0x3cc07e80730152 0x1cca01dc06d003e 0x23ec0304047848e 0xec39e80470ade) (w 0x5ec02c403b8eae 0x1661e980f30802 0x10040bd8117098d 0x3c402c852f01e6)))))))) (q (q (q (q (q (w 0x4f4034828e80b3 0x1d2c1c586ad065e 0x3cc07e80a9090e 0x36a034c01f00e6) (w 0x7c102813d003a 0x1cc07980fd0156 0x9f41f540af80da 0x74083813f057e)) (q (w 0xa3c04582db0006 0xa9c1018399027a 0xaf400f80af0956 0x1cc07980fd0156) (w 0x1a4030824900da 0x7601d873d0152 0x15a4399839b005d 0xe2c14b870d0f96))) (q (q (w 0x7c01d801d0e96 0x7639e801d008e 0xaf402c842d00f5 0x3f407980730156) (w 0xec00e80a900da 0x1f2c592873c808f 0x11641c58a970e1a 0x17ec2a7874b0e66)) (q (w 0x11c00f80590eaa 0x763ab803b003a 0x1f2c01383951565 0x1d2c1c582970e1a) (w 0x194201dc0ff003e 0x21c096824b1356 0x1cac3a587250bfa 0x8fc399809b003e)))) (q (q (q (w 0x3fc108858d04d2 0x126c22c80d0808f 0x1643aa874b0bf6 0x3fc00f8733008e) (w 0xee00e854f0076 0xebc05880230011 0x1c7c08784450e9a 0x1b42c680f3067a)) (q (w 0x124402681030182 0x16fc38387d10422 0x17bc2b485530716 0xb54289402380c2) (w 0x144309820905ae 0x11413d4047888a 0x4c4199874d0162 0x1c1c3e88023008e))) (q (q (w 0x40c2f7838b0b7e 0x154c06982110922 0x63c037402380c2 0x8c134892b047e) (w 0xec08182110b1a 0x33a00ec757003a 0x10e418c82a508f2 0x2384025402393fe)) (q (w 0x4c04083a90d0e 0x6743dc8a4b0a42 0x239409688790712 0x196435f87250706) (w 0x1c1c38987110fa2 0x1d2c009c9cd0936 0x17b402a801f0eaa 0xcbc2d583e7024e))))) (q (q (q (q (w 0x1ac077857f0b5e 0x16ac2d78023003a 0x3bc035801f01e6 0x46a00ec01d0afe) (w 0x1c1c38982570cce 0x9140bc88f10056 0x7422781f70af2 0x14c1fc80a4803f)) (q (w 0x8e00e826901a6 0x16aa015c9b50039 0xee03589db07ce 0x11600e844d0121) (w 0xf3409780fb02a1 0x1a2c19880810556 0x187c33c86a50d7e 0x1c3438883fb0002))) (q (q (w 0x1ba404480830e0e 0x155c1c388270bb6 0x600e820b05be 0x11aa005c49b0015) (w 0xfe4018404783d2 0xc600e826901a6 0xd3405880210079 0x3b2010c613027e)) (q (w 0xb5c0958513000e 0x1e102842d023e 0xa743738097004d 0x1fc2884027803a) (w 0x14fc06180b2807b 0x9a421783b1080e 0xcbc4468a868097 0xed421781c9095e)))) (w 0x213414081ef0fde 0x136409f842d0ad6 0x13600e85fb089a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,38689980096167077250506807),(2,15234908292),(3,72846340781312057306759264),(5,316949224417054773988326867000),(6,544996034964021289),(7,576527279669567529),(8,9445858983856384753760),(9,45943904083858059877351509),(10,8117540288163510411443),(11,609132393755537921764811071585),(13,609133300449902632736692101217),(14,102),(15,38689906381250573325639705),(16,8892299018064478019680),(17,1085468126248902782),(18,8120901657),(19,684616420713824345),(20,1121530459916017760),(21,1720445434923458615),(22,959367336212717664),(23,4132503064808169857065),(24,1085468125778919521),(25,819738703185780777),(26,1121530461929529440),(27,824255499570495584),(28,1720444884764909615),(29,16712007806),(30,9445818464105330745520),(33,285871913941801182911636872705581842772690309900083220),(34,38690090871222506590273624),(35,1076488965010219111),(36,15637282856),(37,5192893616968577875356675093069950),(38,470468297689594429180709052512),(42,2040049),(43,8560307183028324941988),(45,10201538649),(46,120408805195872),(47,15637749872),(49,17248010360),(50,97318054699145),(54,245),(56,756674564507574327),(57,1384613),(58,9261269945377446936673),(59,16175145129),(60,15637979301),(62,15906414757),(66,218255340019733),(69,127554355929237),(70,1351843),(73,1351813),(75,968391031161602144),(76,1153058959533727870),(78,93696104703966974746763283),(79,65138459654905911674742692904305893392),(80,64684246725421799348248665),(81,9002997513396912554080),(83,131948442607657),(90,140754199961769),(91,17181909161),(92,1153025966668111967),(93,16711360608),(94,118211795517593),(95,16174620838),(98,544992186270670889),(99,9003056067342853505156),(100,117108995465312),(102,619044377177770086172030812338),(105,12282306713),(106,113644635430500830668398647),(107,959350843202666592),(108,75566940505900419368132786),(109,132502963691656),(110,10805747849),(111,12282306708),(112,15839436933),(114,299616552193145461510748028953),(115,16175177946),(116,9445804940660856307808),(124,42540184515161370876887769013589934176),(128,2039925),(129,12282175621),(130,136903492878432),(134,140754199847038),(136,11342651539),(137,8892375602900999250084),(138,1085460429197582439),(140,118761551372436),(142,972894630655221908),(143,12818972798),(145,11946590354),(146,1099010816001515684),(148,136900540399712),(152,572023680109609048),(153,127555362431109),(155,1130520614727041120),(158,1044959372592316548),(159,10805780576),(162,227056063684643),(180,122609975935072),(184,963840147031072793),(202,783718705347706983),(214,127555631177897),(235,983152),(240,16711852185),(248,16711164001),(282,4464643543925961187353),(283,8892326039662778892384),(302,990910679572824196),(308,12819292286),(331,208915733094492),(334,1630311),(369,74355948493302104469954663),(386,544997684231766104),(410,92367097372697),(412,59379467067417),(422,119311441272928),(425,119311307055200),(430,27985281109),(473,16577388670),(474,122606217838688),(476,16577650814),(481,1157561459783229537),(482,16846250110),(492,122609573568608),(498,8892308039558390743136),(499,17249017982),(508,17248952446),(518,25703620705),(521,132507191599230),(526,135804652871806),(530,2039920),(534,17248010336),(535,1153052361390276734),(539,9445859000902036734078),(565,1076488965479981159),(568,1117024664620957799),(571,1121530462063280224),(581,572020931934609463),(594,27381309530),(617,1080995317913337959),(645,572019281995685929),(699,136353804116071),(757,72238040610936649264463920),(777,17248952416),(786,224853215133712),(789,1153058410180837559),(793,3547417),(819,3547433),(829,216061149134924),(842,217710416576588),(843,983013855540413912530955739154),(863,3514721),(911,545000433077985368),(932,117661972045913),(937,9076622335366153789543),(958,117655865139289),(965,4722911477805164716073),(966,117655865073749),(974,3383607),(980,3416445),(986,9445732883617782431840),(994,118210252169369),(999,117651435364375),(1000,3383679),(1007,17249017952),(1009,38689906309194081282752544),(1010,17249017968),(1023,12987084341976047943705),(1032,1085471975613513824),(1059,1153058410180829337),(1065,93695551328666912121307177),(1085,3984911099471197528084),(1100,92367097765991),(1108,113643749955257346237980760),(1115,968378385771544708),(1124,954852741401976978),(1128,963857191877664917),(1145,207266532720753),(1150,4722911483302991560760),(1155,1098971227744256132),(1157,134152700854420),(1165,38689906381260472487575600),(1174,1121518367436087494),(1199,136904768676053),(1218,9445818464106941120593),(1219,25300967521),(1221,113643749955257345566507049),(1222,38690090871222506590371928),(1223,572020930860736537),(1229,208915800162395),(1231,968391031162069145),(1261,16712130686),(1288,117112149655684),(1298,108312969625746),(1308,136346489118761),(1333,208915733053537),(1338,5192905992137508986067989826895968),(1346,963858841145106578),(1369,1693423287000563768),(1383,572020931934609449),(1410,783718705347731559),(1426,113643749955257345633607721)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2446302 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x5a41dc834d14e9 0xdac00a80cc80a3 0xd1c4af80170036 0x562c1892d05ca) (w 0x8d200bc075085d 0x6e39281d700b6 0xae2f9840d0055 0x4540458111120d)) (q (w 0xac3aa80490036 0x15c4036873300e6 0x664038401b803a 0x2b3a015c73d0036) (w 0x1d5c024c1d70202 0x7439e801b0056 0x46410980568037 0x140638009012a))) (q (q (w 0x1b43aa805f022a 0x74399811100e6 0xae023801c8013 0xc00c81330245) (w 0x81406d802b01f2 0x1cc02f8125017e 0x1b43aa86130e66 0x153c24540038036)) (q (w 0xe001873d003a 0x1ccc03981290ead 0x22001c01b0006 0x1cf400e854f0916) (w 0xc05d87570006 0x27c31240038036 0x1c9404e869703ea 0x19ec00e81790ae2)))) (q (q (q (w 0x266c15884a50d2a 0x12f425d878b052e 0x1bd43ce8451001a 0x1bdc3d487010cce) (w 0x153c00180331316 0x75c39e801d0bde 0x384046825c808f 0xe2c3a580c906a6)) (q (w 0x1e2c14b848706e6 0x28e459286f70f52 0x6c00180470176 0x1cf400e854f0bde) (w 0x142c00e401b83ae 0xe39e80030036 0x16c2b582350e49 0x9dc003401b803a))) (q (q (w 0xfc0998220800f 0x2044140804f01ba 0x17c10280db000e 0x1e1fc806d00e6) (w 0xc3aa801b0e66 0x11e00e80c50037 0x39412980e90e99 0x5e4392820b10a6)) (q (w 0x1e74216800d095e 0x1144013859f0dea 0xcc023801d0ad6 0x362a780030036) (w 0x17ec2a7898701a9 0xce47988a88037 0x17ec2a7801b004e 0x1cf40068003003a))))) (q (q (q (q (w 0x1d3405e874a801b 0x15ac38f8337067a 0x243998073089a 0x11200dc01d001a) (w 0x1341c5811f0142 0x144004856b0bf6 0x1d2c2a9829d027e 0x3439980730192)) (q (w 0x6c00e8003085a 0x742fe800f0013 0x107406c400f8e7a 0x86c14087b50622) (w 0x19402080671422 0x35c051808d0126 0x4dc04a80c906a6 0x6e216813f00da))) (q (q (w 0x6c3a58247005d 0x17ec005402f8332 0x15ac123838b005e 0x66400d874b08a2) (w 0x2439e801d0a9e 0x26001800f001a 0x2e004800300c5 0x1ccc00580b70ead)) (q (w 0x240eb400b8012 0x1d5c080801e801b 0xe1c00580090e4a 0x1d5a005c00d0bfe) (w 0x1f3c116400d8012 0x21c1ae887b0cde 0xe2c0bc8579048a 0x1d2c1978725003a)))) (q (q (q (w 0x1ccc082849b0b5a 0x10944ed810d08ee 0x2c216806d001a 0x1d32005c73d0006) (w 0x7c43a587490002 0x340f083e7108e 0x15e4005800300da 0x5c21b4001803a)) (q (w 0x6000873c8007 0x2c00080bb0ead 0x22dc3a640018012 0x263c0c1801904f2) (w 0x2fc10280db01be 0xf0c38f88990e4a 0x16c2b880010a9e 0x11ac4c24009803a))) (q (q (w 0x1cc09282050ffe 0x1c943aa86bf035a 0xc1438884451132 0x153c1c38a6b0e3e) (w 0x17dc2b8800100da 0x19c01f400b803a 0x37c01580190a26 0x2fc102807701b6)) (q (w 0x40368073024a 0x16c004800a801b 0xcfc39240098eae 0x7c43f2874b0026) (w 0x4040b8400b8012 0x2400580150e4a 0x2e00e829d0002 0x122007c557159d)))))) (q (q (q (q (q (w 0x1ccc009c01d0b26 0x4004800b016a 0x1d344cf874a8013 0xa7438f8337067a) (w 0x34c3998a390ae2 0x1d5c00e80010012 0x406987330026 0x1143aa40098012)) (q (w 0x17f42a7856b070e 0x374140400b803a 0x410280db01be 0x4c44c871e8027) (w 0x15ac02d800b07f2 0x74000800904d2 0x2e448d40138eae 0x4b424d81f70fc6))) (q (q (w 0x9a439281d70202 0x2d4399803b088a 0x7c4036862b065e 0x4c1f383870b26) (w 0x2a009c0010012 0x1f1401887570efa 0x400482690026 0x126c0fb85ea8017)) (q (w 0x1d2c3aa80030aae 0x2c0f083e703e2 0x84411f80ad0f8a 0x34c0188733014e) (w 0x413483b30026 0xca001c01d0012 0x2600e854f0bde 0x18cc01c80850085)))) (q (q (q (w 0x124c34a87d1028a 0xdf415886f50e02 0x22640988ab311fa 0x184c00683350e66) (w 0x942f780090eaa 0x15c400187250eae 0x1f428a4009803a 0xc3c18983e500f2)) (q (w 0x4036890b0006 0x1d2c00787328017 0x1f7c01a80b50eaa 0x4036800900aa) (w 0x2a004c01d0006 0x2c145088201046e 0x10b4036890b011a 0xecc134823d0006))) (q (q (w 0x2e00e80010422 0x12a006c0e701c1 0xed408980370a06 0x23c4688005150a) (w 0x25c006800b043a 0x8fc216805d053a 0x41d9821104d2 0x7426c8003000e)) (q (w 0xf6401e82a88017 0xdc04c842f078a 0x17421682010826 0x3600082690006) (w 0x65417188c91215 0x1c005800d160a 0x84411e806d09b2 0xc00083b304d2))))) (q (q (q (q (w 0x17ec4c64007803a 0x153c0038755089a 0x740018009004e 0xa7404b85770eae) (w 0x2e00e80090006 0x10bc1e281e909a5 0x3600e81690022 0x1d5401385fb0089)) (q (w 0x2c3a5838b0aae 0x8f4003800d0aee 0x9a421682110766 0x7400180090002) (w 0xce43a6400b8eae 0x1d543a5849b0e4a 0x1c006800b020a 0x9a41d9842d047a))) (q (q (w 0xc00082110012 0x4740468a24800f 0x2540648353005a 0x4c2004c0030002) (w 0x1d2c3ab838b0f1a 0x34c3998a390042 0x403680030052 0x2e00e80070012)) (q (w 0x362ab854f0ebd 0x1ccc0058acf0ea9 0xa4004800d01a6 0x40368003000e) (w 0x2c1409e400b803a 0x1d4c0f18471000a 0xecc01b8023047a 0x4fc004800b04d2)))) (w 0x1c014810301a6 0xc000821100da 0x3a 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h14 h22 h36 h92 h93 h94 h100 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u94 Z1500 94)
  have u96 := (R (R u94 (R (R (R Z1550 u78 78) u86 86) u93 93) 94) u126 126)
  have u90 := (R (R u94 (R (R (R Z1551 u78 78) u86 86) u93 93) 94) u126 126)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3915 u36 36) u100 100)
  have u67 := (R (R Z3916 u36 36) u100 100)
  have u29 := (R (R (R Z4053 u36 36) u93 93) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u39 := (R (R Z4103 u36 36) u100 100)
  have u103 := (R (R Z4104 u36 36) u100 100)
  have u62 := (R (R (R Z4112 u36 36) u100 100) u126 126)
  have u26 := (R u90 Z1288 90)
  have u61 := (R u62 (R u57 (R u29 Z3112 29) 57) 62)
  have good : Claims4 f s2446302 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u96 Z1217 96),(R u121 Z2523 121),Z3281⟩,⟨Z444,(R u96 (R Z1657 u92 92) 96),(R u101 Z2740 101),Z3612⟩,⟨(R u14 Z657 14),Z2145,Z2897,Z3864⟩,⟨Z944,(R u62 Z2341 62),(R u121 Z3028 121),Z944⟩⟩,⟨⟨(R u65 Z67 65),(R (R u90 Z1338 90) u92 92),Z2591,Z3324⟩,⟨Z503,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u62 (R u22 Z2771 22) 62),Z3696⟩,⟨(R u71 Z749 71),Z2205,(R u57 Z2921 57),Z3940⟩,⟨Z992,Z2385,Z3077,Z992⟩⟩,⟨⟨(R (R Z190 u67 67) u100 100),(R Z1391 u92 92),Z2645,Z3384⟩,⟨Z546,(R u101 Z1939 101),(R Z2830 u39 39),Z3763⟩,⟨(R u96 Z804 96),Z2239,(R u121 Z2940 121),Z4042⟩,⟨Z1023,(R Z2434 u103 103),(R u62 (R (R Z3182 u30 30) u61 61) 62),Z1023⟩⟩,⟨⟨(R u7 Z344 7),Z1572,Z2678,Z3508⟩,⟨Z590,(R u57 Z2070 57),Z2875,Z3827⟩,⟨Z894,(R u101 Z2304 101),(R u121 Z2980 121),Z4141⟩,⟨(R u7 Z1149 7),Z2475,Z3258,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u96 Z1228 96),Z2541,Z3298⟩,⟨(R u14 Z458 14),(R (R Z1734 u33 33) u36 36),Z2754,Z3635⟩,⟨(R u7 Z714 7),Z2158,Z2904,Z3874⟩,⟨Z950,(R u62 Z2346 62),(R u121 Z3038 121),Z950⟩⟩,⟨⟨(R u65 Z71 65),Z1363,Z2615,Z3332⟩,⟨Z522,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2791,Z3716⟩,⟨(R u14 Z759 14),Z2220,(R u57 Z2928 57),Z3952⟩,⟨Z996,Z2392,Z3099,Z996⟩⟩,⟨⟨(R u7 Z305 7),Z1404,Z2649,Z3401⟩,⟨Z568,Z2025,Z2837,Z3780⟩,⟨(R u65 Z845 65),Z2253,(R u121 Z2944 121),Z4049⟩,⟨Z1062,Z2456,Z3220,Z1062⟩⟩,⟨⟨(R u71 Z368 71),(R u96 Z1586 96),Z2686,Z3531⟩,⟨(R Z597 u92 92),(R u121 Z2100 121),Z2884,Z3833⟩,⟨Z906,(R u101 Z2313 101),(R u57 Z3000 57),Z4146⟩,⟨(R u71 Z1174 71),Z2484,Z3262,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 (R u90 Z1265 90) 121),Z2567,(R u96 Z3309 96)⟩,⟨(R u90 Z480 90),(R (R Z1760 u97 97) u100 100),(R u22 Z2760 22),Z3651⟩,⟨(R u7 Z723 7),Z2167,Z2909,Z3878⟩,⟨Z961,Z2366,Z3050,Z961⟩⟩,⟨⟨Z158,Z1367,Z2627,Z3337⟩,⟨Z529,(R u37 Z1913 37),Z2807,Z3753⟩,⟨Z776,Z2224,(R u121 Z2932 121),Z3982⟩,⟨Z1002,Z2414,(R Z3103 u92 92),Z1002⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R u29 Z1470 29) u30 30) u61 61),Z2656,Z3433⟩,⟨Z573,(R (R Z2034 u36 36) u39 39),Z2850,Z3792⟩,⟨(R u22 Z865 22),Z2261,(R u57 Z2948 57),(R (R Z4108 u36 36) u100 100)⟩,⟨(R u22 Z1083 22),Z2463,(R Z3234 u61 61),(R u22 Z1083 22)⟩⟩,⟨⟨(R u1 Z398 1),Z1598,(R Z2698 u100 100),Z3575⟩,⟨(R u29 (R u14 Z605 14) 29),Z2117,Z2888,Z3841⟩,⟨Z919,Z2325,(R u57 Z3010 57),Z4155⟩,⟨(R u22 Z1186 22),Z2488,(R u62 Z3266 62),(R u22 Z1186 22)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z1277 121),Z2583,Z3319⟩,⟨(R Z488 u78 78),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),(R u62 Z2767 62),Z3670⟩,⟨(R u71 Z740 71),Z2191,(R u57 Z2916 57),Z3882⟩,⟨Z970,(R (R Z2380 u78 78) u126 126),Z3073,Z970⟩⟩,⟨⟨Z179,Z1387,Z2641,Z3352⟩,⟨(R Z540 u67 67),(R u101 Z1934 101),Z2815,Z3758⟩,⟨(R u96 Z794 96),Z2230,(R u121 Z2936 121),Z3995⟩,⟨(R Z1018 u92 92),Z2424,(R (R Z3155 u93 93) u126 126),(R Z1018 u92 92)⟩⟩,⟨⟨(R u7 Z340 7),(R u29 Z1566 29),Z2665,Z3458⟩,⟨Z579,(R (R Z2059 u100 100) u103 103),Z2859,Z3823⟩,⟨(R u22 Z877 22),(R Z2270 u100 100),(R u57 Z2954 57),(R (R Z4113 u36 36) u100 100)⟩,⟨(R u7 Z1139 7),Z2470,Z3253,(R u7 Z1139 7)⟩⟩,⟨⟨(R u65 Z427 65),(R u96 (R u94 Z1636 94) 96),(R u101 Z2729 101),Z3589⟩,⟨(R (R Z651 u69 69) u93 93),Z2139,Z2892,Z3860⟩,⟨Z926,(R u14 Z2333 14),(R u57 Z3014 57),Z4162⟩,⟨(R u22 Z1198 22),(R u57 Z2499 57),Z3272,(R u22 Z1198 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 Z1225 96),(R u121 Z2525 121),Z3295⟩,⟨(R u14 Z447 14),Z1712,(R u101 Z2746 101),Z3613⟩,⟨(R (R u14 Z675 14) u30 30),Z2150,Z2898,Z3866⟩,⟨Z945,(R u14 Z2342 14),(R u121 Z3029 121),Z945⟩⟩,⟨⟨(R u65 Z68 65),Z1341,Z2592,Z3327⟩,⟨(R Z515 u3 3),(R u101 Z1891 101),(R u22 Z2772 22),Z3708⟩,⟨(R u71 Z751 71),Z2217,(R u57 Z2922 57),Z3943⟩,⟨Z993,Z2386,Z3078,Z993⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),(R Z1392 u92 92),Z2646,Z3385⟩,⟨Z547,(R u101 Z1940 101),(R Z2832 u39 39),Z3775⟩,⟨Z811,Z2242,(R u121 Z2941 121),Z4043⟩,⟨(R u29 (R u22 Z1025 22) 29),Z2435,(R u62 (R (R Z3183 u30 30) u61 61) 62),(R u29 (R u22 Z1025 22) 29)⟩⟩,⟨⟨(R u71 Z365 71),(R Z1578 u32 32),Z2680,Z3509⟩,⟨(R Z593 u92 92),(R u57 Z2074 57),Z2880,Z3828⟩,⟨(R u90 Z899 90),(R u101 Z2307 101),(R u121 (R u90 Z2981 90) 121),Z4142⟩,⟨(R u71 Z1161 71),Z2476,Z3259,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨Z35,(R u57 (R u29 Z1248 29) 57),Z2562,(R u96 Z3299 96)⟩,⟨(R u90 Z469 90),(R (R Z1735 u33 33) u36 36),(R u62 Z2755 62),Z3641⟩,⟨(R u7 Z716 7),Z2161,Z2906,Z3875⟩,⟨Z952,(R u62 (R u14 Z2348 14) 62),(R u121 Z3039 121),Z952⟩⟩,⟨⟨Z141,Z1364,Z2616,Z3333⟩,⟨Z523,(R u37 Z1906 37),(R (R Z2803 u86 86) u126 126),Z3719⟩,⟨(R u14 Z769 14),Z2221,(R (R u57 Z2929 57) u61 61),Z3953⟩,⟨Z997,(R Z2404 u39 39),(R Z3100 u92 92),Z997⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1414,Z2651,Z3405⟩,⟨Z569,Z2026,Z2839,Z3784⟩,⟨(R u65 Z851 65),Z2255,(R u121 Z2945 121),(R (R Z4105 u36 36) u100 100)⟩,⟨(R (R (R Z1073 u69 69) u86 86) u93 93),Z2458,Z3231,(R (R (R Z1073 u69 69) u86 86) u93 93)⟩⟩,⟨⟨(R u71 Z369 71),(R u96 Z1588 96),Z2688,Z3534⟩,⟨(R Z598 u92 92),(R u121 Z2102 121),Z2885,Z3835⟩,⟨(R u90 Z910 90),(R u101 Z2316 101),(R u57 Z3001 57),Z4149⟩,⟨(R u71 Z1175 71),Z2485,Z3263,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u121 (R u90 Z1270 90) 121),Z2570,(R u96 Z3310 96)⟩,⟨Z481,(R (R Z1761 u97 97) u100 100),(R u62 (R u22 Z2762 22) 62),Z3663⟩,⟨(R u7 Z725 7),Z2168,Z2910,Z3879⟩,⟨(R Z964 u67 67),(R Z2376 u126 126),Z3052,(R Z964 u67 67)⟩⟩,⟨⟨(R (R Z163 u3 3) u36 36),Z1379,Z2629,Z3339⟩,⟨Z531,Z1931,Z2808,Z3754⟩,⟨(R Z783 u32 32),Z2226,(R u121 Z2933 121),(R (R Z3987 u36 36) u100 100)⟩,⟨Z1006,Z2415,(R Z3104 u92 92),Z1006⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1553,Z2658,Z3437⟩,⟨Z574,Z2051,(R Z2855 u103 103),Z3801⟩,⟨Z868,Z2262,(R u57 Z2949 57),(R (R Z4109 u36 36) u100 100)⟩,⟨(R (R u22 Z1098 22) u30 30),Z2464,(R Z3237 u61 61),(R (R u22 Z1098 22) u30 30)⟩⟩,⟨⟨Z410,(R Z1605 u93 93),(R u37 Z2703 37),Z3577⟩,⟨(R u29 (R u14 Z609 14) 29),Z2119,Z2889,Z3854⟩,⟨Z921,Z2329,(R u57 Z3011 57),Z4157⟩,⟨Z1189,(R u57 Z2490 57),(R u62 Z3267 62),Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u94 (R u90 Z1319 90) 94),Z2586,Z3320⟩,⟨Z493,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R u62 (R u22 Z2768 22) 62),Z3675⟩,⟨(R u71 Z742 71),Z2193,(R u57 Z2917 57),Z3883⟩,⟨Z979,(R (R Z2381 u78 78) u126 126),Z3074,Z979⟩⟩,⟨⟨Z181,(R Z1388 u92 92),Z2642,Z3353⟩,⟨(R Z541 u67 67),(R u101 Z1936 101),Z2817,Z3759⟩,⟨(R u96 Z801 96),Z2233,(R u121 Z2937 121),Z3996⟩,⟨(R Z1020 u92 92),Z2427,(R u62 (R Z3179 u61 61) 62),(R Z1020 u92 92)⟩⟩,⟨⟨(R u7 Z341 7),(R u29 Z1568 29),Z2674,Z3469⟩,⟨Z581,(R (R Z2060 u100 100) u103 103),Z2862,Z3824⟩,⟨Z880,(R Z2273 u100 100),(R u121 Z2974 121),Z4134⟩,⟨(R u7 Z1145 7),Z2472,Z3255,(R u7 Z1145 7)⟩⟩,⟨⟨Z436,(R u96 Z1641 96),(R u101 Z2732 101),Z3591⟩,⟨(R u14 Z653 14),Z2140,Z2894,Z3861⟩,⟨Z932,(R u14 Z2336 14),(R u57 Z3015 57),Z4164⟩,⟨Z1201,(R u57 Z2503 57),(R u62 Z3275 62),Z1201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u96 Z1226 96),(R u121 Z2529 121),Z3296⟩,⟨(R u14 Z451 14),Z1729,Z2748,Z3620⟩,⟨(R (R u14 Z678 14) u30 30),Z2154,Z2901,Z3868⟩,⟨Z947,(R u14 Z2344 14),(R u121 Z3036 121),Z947⟩⟩,⟨⟨(R u65 Z69 65),Z1346,Z2594,Z3328⟩,⟨(R Z519 u3 3),(R u101 Z1892 101),(R u62 (R u22 Z2773 22) 62),Z3710⟩,⟨Z754,Z2218,(R u57 Z2926 57),(R (R Z3948 u36 36) u100 100)⟩,⟨Z994,Z2388,Z3084,Z994⟩⟩,⟨⟨(R u22 (R u14 Z264 14) 22),Z1402,Z2647,Z3386⟩,⟨Z555,(R u101 Z1941 101),Z2833,Z3776⟩,⟨Z833,Z2250,(R u121 Z2942 121),Z4045⟩,⟨(R u29 (R u22 Z1028 22) 29),Z2440,(R u62 (R Z3184 u30 30) 62),(R u29 (R u22 Z1028 22) 29)⟩⟩,⟨⟨(R u71 Z366 71),(R u96 Z1584 96),Z2682,Z3512⟩,⟨(R Z595 u92 92),(R u121 Z2093 121),Z2881,Z3829⟩,⟨(R u90 Z904 90),(R u101 Z2310 101),(R u121 (R u90 Z2982 90) 121),Z4143⟩,⟨(R u71 Z1165 71),Z2479,Z3260,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z1251 57),Z2563,(R u96 Z3300 96)⟩,⟨Z470,Z1755,(R u22 Z2757 22),Z3644⟩,⟨(R u7 Z720 7),Z2164,Z2907,Z3876⟩,⟨Z954,(R u62 (R u14 Z2349 14) 62),(R u121 Z3040 121),Z954⟩⟩,⟨⟨Z152,Z1365,Z2618,Z3335⟩,⟨Z525,(R u37 Z1911 37),(R (R Z2804 u86 86) u126 126),Z3733⟩,⟨(R u14 Z771 14),Z2222,(R u121 Z2930 121),Z3956⟩,⟨Z999,Z2409,(R Z3101 u92 92),Z999⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1415 u26 26) u32 32),Z2652,Z3427⟩,⟨Z571,Z2031,Z2841,Z3786⟩,⟨Z859,Z2256,Z2946,(R (R Z4106 u36 36) u100 100)⟩,⟨(R u22 Z1077 22),Z2461,(R Z3232 u61 61),(R u22 Z1077 22)⟩⟩,⟨⟨(R u71 Z370 71),(R u96 Z1589 96),Z2691,Z3572⟩,⟨Z599,(R u121 Z2106 121),Z2886,Z3837⟩,⟨(R Z913 u86 86),(R u101 Z2320 101),(R u57 Z3002 57),Z4152⟩,⟨Z1177,Z2486,Z3264,Z1177⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 (R u90 Z1271 90) 121),Z2571,(R Z3311 u126 126)⟩,⟨(R u90 Z482 90),Z1765,(R u62 Z2764 62),Z3665⟩,⟨(R u71 Z736 71),Z2170,Z2911,Z3880⟩,⟨(R Z966 u67 67),(R (R Z2378 u78 78) u126 126),Z3071,(R Z966 u67 67)⟩⟩,⟨⟨(R (R Z164 u3 3) u36 36),Z1384,Z2630,Z3341⟩,⟨Z535,(R u101 Z1932 101),Z2811,Z3755⟩,⟨(R u96 Z790 96),Z2227,(R u121 Z2934 121),Z3990⟩,⟨Z1012,Z2418,(R u121 Z3142 121),Z1012⟩⟩,⟨⟨Z334,(R u29 Z1564 29),Z2660,Z3439⟩,⟨Z576,Z2053,(R Z2856 u103 103),Z3820⟩,⟨(R u22 Z871 22),Z2265,(R u62 (R u57 Z2951 57) 62),(R (R Z4110 u36 36) u100 100)⟩,⟨(R (R u22 Z1102 22) u30 30),Z2465,Z3239,(R (R u22 Z1102 22) u30 30)⟩⟩,⟨⟨(R u65 Z415 65),(R u96 (R u94 Z1634 94) 96),(R u37 Z2716 37),Z3579⟩,⟨Z638,Z2132,Z2890,Z3858⟩,⟨Z922,Z2330,(R u57 Z3012 57),Z4159⟩,⟨(R u22 Z1194 22),(R u57 Z2493 57),Z3269,(R u22 Z1194 22)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u94 (R u90 Z1331 90) 94),Z2588,Z3321⟩,⟨Z496,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R u22 Z2769 22),Z3689⟩,⟨(R u71 Z745 71),Z2201,(R u57 Z2918 57),Z3885⟩,⟨Z985,Z2382,Z3075,Z985⟩⟩,⟨⟨Z184,(R Z1389 u92 92),Z2643,Z3359⟩,⟨(R Z544 u67 67),(R u101 Z1937 101),Z2824,Z3760⟩,⟨Z802,Z2235,(R u121 Z2938 121),(R (R Z4038 u36 36) u100 100)⟩,⟨(R Z1021 u92 92),(R Z2430 u103 103),(R u62 (R (R Z3180 u30 30) u61 61) 62),(R Z1021 u92 92)⟩⟩,⟨⟨(R u7 Z342 7),(R u29 Z1569 29),Z2675,Z3477⟩,⟨Z583,Z2064,Z2863,Z3825⟩,⟨(R u22 Z883 22),(R u37 Z2278 37),(R u121 Z2975 121),Z4136⟩,⟨(R u7 Z1146 7),Z2473,Z3256,(R u7 Z1146 7)⟩⟩,⟨⟨Z440,(R u96 (R u94 Z1647 94) 96),(R u101 Z2734 101),Z3593⟩,⟨(R u14 Z654 14),Z2143,Z2895,Z3862⟩,⟨Z935,(R u62 (R u14 Z2339 14) 62),(R u121 Z3026 121),Z935⟩,⟨(R u96 Z1213 96),(R u121 Z2516 121),(R u62 Z3276 62),(R u96 Z1213 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1227,(R u121 Z2532 121),(R u96 Z3297 96)⟩,⟨(R u14 Z453 14),Z1732,Z2753,Z3632⟩,⟨(R u7 Z713 7),Z2156,Z2903,Z3873⟩,⟨Z948,(R u62 (R u14 Z2345 14) 62),(R u121 Z3037 121),Z948⟩⟩,⟨⟨(R u65 Z70 65),Z1362,Z2601,Z3331⟩,⟨Z520,(R u101 Z1901 101),Z2780,Z3713⟩,⟨Z758,Z2219,(R u57 Z2927 57),Z3951⟩,⟨Z995,Z2389,Z3095,Z995⟩⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),Z1403,Z2648,Z3390⟩,⟨Z564,Z2011,Z2834,Z3778⟩,⟨(R u65 Z840 65),Z2252,(R u121 Z2943 121),Z4046⟩,⟨(R u29 (R u22 Z1032 22) 29),Z2444,Z3211,(R u29 (R u22 Z1032 22) 29)⟩⟩,⟨⟨(R u71 Z367 71),(R u96 Z1585 96),Z2684,Z3515⟩,⟨(R Z596 u92 92),(R u121 Z2096 121),Z2882,Z3830⟩,⟨(R u90 Z905 90),(R u101 Z2311 101),Z2999,Z4144⟩,⟨(R u71 Z1172 71),Z2482,Z3261,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 (R u29 Z1253 29) 57),Z2564,(R u96 Z3308 96)⟩,⟨(R u90 Z476 90),Z1758,(R u62 Z2758 62),Z3645⟩,⟨(R u7 Z722 7),Z2166,Z2908,Z3877⟩,⟨Z958,Z2356,(R u121 Z3041 121),Z958⟩⟩,⟨⟨Z155,Z1366,Z2619,Z3336⟩,⟨Z526,(R u37 Z1912 37),Z2806,Z3752⟩,⟨(R u14 Z773 14),Z2223,(R u121 Z2931 121),Z3957⟩,⟨Z1000,Z2411,(R Z3102 u92 92),Z1000⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R u29 Z1469 29) u30 30) u61 61),Z2654,Z3430⟩,⟨Z572,(R (R Z2033 u36 36) u39 39),Z2843,Z3789⟩,⟨Z864,Z2259,(R u62 (R u57 Z2947 57) 62),(R (R Z4107 u36 36) u100 100)⟩,⟨(R u22 Z1080 22),Z2462,(R Z3233 u61 61),(R u22 Z1080 22)⟩⟩,⟨⟨Z386,Z1597,(R Z2697 u100 100),Z3574⟩,⟨(R u29 (R u14 Z602 14) 29),(R u121 Z2109 121),Z2887,Z3839⟩,⟨Z917,(R u101 Z2322 101),(R u57 Z3003 57),Z4154⟩,⟨Z1182,Z2487,(R u62 Z3265 62),Z1182⟩⟩⟩,⟨⟨⟨Z61,(R u121 Z1276 121),Z2580,Z3317⟩,⟨(R u90 Z486 90),(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),(R u22 Z2766 22),Z3666⟩,⟨(R u71 Z739 71),Z2172,(R u57 Z2914 57),Z3881⟩,⟨(R Z969 u67 67),(R (R Z2379 u78 78) u126 126),Z3072,(R Z969 u67 67)⟩⟩,⟨⟨Z178,Z1386,Z2632,Z3351⟩,⟨Z538,(R u101 Z1933 101),Z2813,Z3756⟩,⟨Z791,Z2229,(R u121 Z2935 121),Z3991⟩,⟨(R Z1017 u92 92),Z2420,(R u121 Z3143 121),(R Z1017 u92 92)⟩⟩,⟨⟨(R u7 Z338 7),(R u29 Z1565 29),Z2662,Z3456⟩,⟨Z577,Z2057,(R Z2858 u103 103),Z3821⟩,⟨(R u22 Z876 22),Z2268,(R u62 (R u57 Z2952 57) 62),(R (R Z4111 u36 36) u100 100)⟩,⟨(R u7 Z1137 7),Z2468,Z3246,(R u7 Z1137 7)⟩⟩,⟨⟨(R u65 Z424 65),(R u96 (R u94 Z1635 94) 96),(R Z2722 u61 61),Z3581⟩,⟨(R (R (R Z649 u69 69) u78 78) u93 93),Z2138,Z2891,Z3859⟩,⟨Z924,(R u62 Z2332 62),(R u57 Z3013 57),Z4161⟩,⟨(R u22 Z1195 22),(R u57 Z2497 57),Z3270,(R u22 Z1195 22)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u94 (R u90 Z1332 90) 94),Z2589,Z3322⟩,⟨Z499,(R u37 Z1875 37),(R u62 Z2770 62),Z3691⟩,⟨(R u71 Z748 71),Z2203,(R u57 Z2920 57),Z3886⟩,⟨Z988,Z2383,Z3076,Z988⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),(R Z1390 u92 92),Z2644,Z3382⟩,⟨(R Z545 u67 67),(R u101 Z1938 101),(R Z2829 u39 39),Z3762⟩,⟨(R u96 Z803 96),Z2236,(R u121 Z2939 121),Z4041⟩,⟨(R Z1022 u92 92),(R Z2432 u103 103),(R u62 (R (R Z3181 u30 30) u61 61) 62),(R Z1022 u92 92)⟩⟩,⟨⟨(R u7 Z343 7),Z1571,Z2677,Z3501⟩,⟨Z587,(R u57 Z2067 57),Z2869,Z3826⟩,⟨(R u90 Z892 90),(R Z2299 u61 61),(R u121 (R u90 Z2976 90) 121),Z4137⟩,⟨(R u7 Z1148 7),Z2474,Z3257,(R u7 Z1148 7)⟩⟩,⟨⟨(R u14 Z441 14),(R u96 (R u94 Z1648 94) 96),(R u101 Z2736 101),Z3596⟩,⟨(R u14 Z656 14),Z2144,Z2896,Z3863⟩,⟨(R Z938 u3 3),Z2340,(R u121 Z3027 121),(R Z938 u3 3)⟩,⟨Z1215,(R u121 Z2519 121),(R u62 Z3278 62),Z1215⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
