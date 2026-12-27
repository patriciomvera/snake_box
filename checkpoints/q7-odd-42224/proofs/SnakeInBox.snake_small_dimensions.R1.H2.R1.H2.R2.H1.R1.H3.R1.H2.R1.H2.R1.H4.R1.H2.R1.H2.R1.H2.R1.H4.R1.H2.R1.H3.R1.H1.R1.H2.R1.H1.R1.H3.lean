import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 139653412798566) (lf 286725) (lf 286725)) (lf 97318390276241) (lf 1843297) (lf 3342673)) (node (lf 7674638256168252833928) (lf 139100905906333) (lf 136905372803273) (lf 14362402902)) (node (lf 53328528744465) (lf 745551) (lf 958547) (lf 102266124582956)) (node (lf 97318121808009) (lf 53332287348761) (lf 8121098305) (lf 15302418532))) (node (node (lf 1122437) (lf 31339772796967) (lf 107598678076773038304280644) (lf 3375461)) (node (lf 30238247673875) (lf 1144019321196298398) (lf 62129722662957) (lf 13087473688)) (node (lf 55528088969251) (lf 14832738501) (lf 2039991) (lf 13087719478)) (node (lf 1053937981860438178) (lf 136903762043081) (lf 3293449) (lf 131954818023496))) (node (node (lf 22541666230281) (lf 66524816023593) (lf 13208364209916567142438) (lf 3482023)) (node (lf 101715631349897) (lf 46734412161093) (lf 139104127590573) (lf 12483526714)) (node (lf 125905424130181) (lf 123709085524113) (lf 2072701) (lf 13893058618)) (node (lf 8707709976289488486540) (lf 122060556427418) (lf 3309863) (lf 16912449615))) (node (node (lf 1302673) (lf 104466222637226) (lf 66527500738601) (lf 3383707)) (node (lf 8117414157133615939724) (lf 127008023060679) (lf 140203773485287) (lf 102265856147496)) (node (lf 8486322024707362447494) (lf 14832804037) (lf 8523849841) (lf 14362001472)) (node (lf 16040452263) (lf 139103053717661) (lf 3211583) (lf 138552827412566)))) (node (node (node (node (lf 1597573) (lf 138555109113976) (lf 1597573) (lf 1597573)) (lf 797232803100295312) (lf 123709890961617) (lf 3473749)) (node (lf 1286291) (lf 35738356211759) (lf 9150666052579047833768) (lf 16107233392)) (node (lf 123705863938201) (lf 1794253) (lf 811091) (lf 13892943916)) (node (lf 8560118005452542083208) (lf 66526963769429) (lf 3195139) (lf 16644595832))) (node (node (lf 1613957) (lf 11437233557518980268054) (lf 107598678076773038304034852) (lf 3539301)) (node (lf 47832447000599) (lf 4362592289) (lf 139104396091627) (lf 116558433779736)) (node (lf 55528088969221) (lf 663631) (lf 1892567) (lf 116560447045686)) (node (lf 90671650296583557193433100) (lf 136903762026697) (lf 3244303) (lf 14227767375))) (node (node (lf 79791760605864921497911300) (lf 16711622839) (lf 57731273498697) (lf 3252619)) (node (lf 102814874558611) (lf 55531042086981) (lf 8855504637150434525356) (lf 1695900)) (node (lf 1368103) (lf 5839167571) (lf 16980476124) (lf 125356808634426)) (node (lf 4228259887) (lf 123709890978005) (lf 3457321) (lf 117661971955796))) (node (node (lf 1695903) (lf 1548349) (lf 132506789404901) (lf 11543830572)) (node (lf 4228112407) (lf 57729259970569) (lf 62129856946257) (lf 11274936360)) (node (lf 22542605918217) (lf 12617996333166656897094) (lf 8523817057) (lf 16107044928)) (node (lf 35737416622121) (lf 69825498701911) (lf 3211591) (lf 131956428636256)))) (node (node (node (lf 1597587) (lf 3691405347) (lf 1013431976714698912) (lf 3424599)) (node (lf 1253509) (lf 96114251527134608856825886) (lf 7181459499) (lf 17046683655)) (node (lf 1335331) (lf 1794243) (lf 8389599349) (lf 125355869110316)) (node (lf 58827831877675) (lf 66526426865689) (lf 3293443) (lf 17047249022))) (node (node (lf 581639) (lf 1515577) (lf 127558718357668) (lf 3506535)) (node (lf 7896026202252887867526) (lf 96716463925156082222497824) (lf 139104127639725) (lf 126454038577176)) (node (lf 95119098552483) (lf 1712335) (lf 16712016089) (lf 126456051843126)) (node (lf 130304007577771) (lf 136903761928345) (lf 3408153) (lf 15034081376))) (node (node (lf 6198790635083801870468) (lf 136901614182553) (lf 62129454243881) (lf 3473785)) (node (lf 981886983952621714) (lf 125908377215173) (lf 69826572574823) (lf 15302099044)) (node (lf 56628003266595) (lf 1744981) (lf 139104060407996) (lf 138550948364346)) (node (lf 11879702699) (lf 139103053766813) (lf 3309873) (lf 131955623329876))) (node (node (lf 3288473609) (lf 12685107373) (lf 132506789404841) (lf 1105984)) (node (lf 14966595743) (lf 119310502109321) (lf 132507192074417) (lf 123156577386536)) (node (lf 89464347826477860678582308) (lf 122609976533143) (lf 8523620417) (lf 13422362691)) (node (lf 62125695672361) (lf 123710025195735) (lf 3408201) (lf 126459138850916)))) (node (node (node (lf 872488965) (lf 1548473) (lf 6913024035) (lf 3277149)) (node (lf 1745053) (lf 140200551866543) (lf 130857723322538) (lf 94568200896536)) (node (lf 11476983971) (lf 6241755205) (lf 7852564565) (lf 139649520484396)) (node (lf 129204227498147) (lf 123709622509781) (lf 3547567) (lf 117661166649416))) (node (node (lf 1630343) (lf 31339772715033) (lf 57731273482311) (lf 3309935)) (node (lf 10330573028833030774806) (lf 811075) (lf 139104396091597) (lf 139648178307096)) (node (lf 15369281699) (lf 1712209) (lf 8389615675) (lf 139650191573046)) (node (lf 130304812916909) (lf 6376087579) (lf 3178789) (lf 16107044943))) (node (node (lf 647185) (lf 94905178124558541550665754) (lf 66528037642341) (lf 3219847)) (node (lf 12684861595) (lf 8412670172895966150788) (lf 132507192090855) (lf 16912711804)) (node (lf 100616656707747) (lf 12544308436063486623812) (lf 17114718399) (lf 13422362688)) (node (lf 11745452199) (lf 139103322218701) (lf 3506487) (lf 123159664394326))) (node (node (lf 11879456905) (lf 139100906021021) (lf 132506789388457) (lf 1695751)) (node (lf 8191210140627843104918) (lf 8560262138234951729288) (lf 1085498367650955440) (lf 136350717116456)) (node (lf 97318121824421) (lf 48934106603593) (lf 8389533793) (lf 14228676692)) (node (lf 91882494649641645491191824) (lf 140202833862815) (lf 3195211) (lf 139653278580836))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 136355548954736) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 132503030833321) (lf 53332690051105) (lf 3375445)) (node (lf 1269907) (lf 1564735) (lf 136905372803241) (lf 15033491552)) (node (lf 53330676293657) (lf 876623) (lf 958515) (lf 11543248940)) (node (lf 128105521225897) (lf 66526426882121) (lf 8120967233) (lf 16107044931))) (node (node (lf 11074084997) (lf 31339772698647) (lf 107598678076773038304280612) (lf 3391845)) (node (lf 47830433718291) (lf 1144019320927797406) (lf 68726792429613) (lf 109961363914776)) (node (lf 55528357404707) (lf 15906480325) (lf 2089191) (lf 109963377180726)) (node (lf 1053944579064430763) (lf 123709622493385) (lf 3326217) (lf 136352864600136))) (node (node (lf 40134926082057) (lf 66524816023577) (lf 1071984270166769830) (lf 3359091)) (node (lf 7969822190145161576584) (lf 55531042054213) (lf 130307497500845) (lf 1278016)) (node (lf 11611185285) (lf 132505178546321) (lf 8389615709) (lf 116560715481146)) (node (lf 8707709974640019669132) (lf 1810525) (lf 3326247) (lf 16913129596))) (node (node (lf 1433745) (lf 104466222637210) (lf 57731139051561) (lf 10201653272)) (node (lf 1302559) (lf 8486430125394151096454) (lf 8855513644349823500462) (lf 11274813480)) (node (lf 8486322024707295297670) (lf 120960776315076) (lf 8523849825) (lf 15033172032)) (node (lf 16040583343) (lf 139103053652125) (lf 3350935) (lf 139652339056726)))) (node (node (node (node (lf 1204359) (lf 139654620758136) (lf 1204359) (lf 1204359)) (lf 1080961229026328720) (lf 123709622460577) (lf 3539285)) (node (lf 1745043) (lf 35738356211743) (lf 7449976939) (lf 16643981319)) (node (lf 123705863938193) (lf 1925325) (lf 811059) (lf 116559775957036)) (node (lf 8560118009301034123400) (lf 53332287332377) (lf 3227907) (lf 16912449603))) (node (node (lf 73735) (lf 11437260579666835849238) (lf 130307766132933) (lf 3359079)) (node (lf 47832446984211) (lf 4362575929) (lf 132507057873069) (lf 117657945423896)) (node (lf 55528357404677) (lf 647239) (lf 1761463) (lf 117659958689846)) (node (lf 90673421238059478307651620) (lf 136904298930377) (lf 3293455) (lf 14228774996))) (node (node (lf 110511187435657) (lf 12416524441) (lf 57731273498665) (lf 3375481)) (node (lf 120409073885339) (lf 55531042021381) (lf 9298226494919463764140) (lf 14228357204)) (node (lf 30239321546787) (lf 5704933395) (lf 16980476092) (lf 126456320278586)) (node (lf 7449485359) (lf 139103322218715) (lf 3522857) (lf 123159530176596))) (node (node (lf 1695919) (lf 35738222026797) (lf 128108608659657) (lf 12214919222)) (node (lf 6375596055) (lf 99135754527527676485877828) (lf 111225344864161882050265136) (lf 13892911144)) (node (lf 31338833174537) (lf 12617996333166656897046) (lf 8523817025) (lf 16643981376)) (node (lf 62125695688745) (lf 69825364451415) (lf 3227975) (lf 136354475212896)))) (node (node (node (lf 1597603) (lf 3691405331) (lf 1013431976446263456) (lf 3473751)) (node (lf 14295441541) (lf 105015911309487) (lf 16040960235) (lf 17046757502)) (node (lf 2886000675) (lf 1925315) (lf 8121131109) (lf 131952938975276)) (node (lf 96218878664867) (lf 53332287234073) (lf 3350935) (lf 13422420040))) (node (node (lf 1122439) (lf 35737953558569) (lf 129757741613220) (lf 3539303)) (node (lf 1253401) (lf 565315) (lf 139104396091621) (lf 131951596797976)) (node (lf 11342749859) (lf 1695943) (lf 16712016057) (lf 131953610063926)) (node (lf 130303739125925) (lf 8265118743802991411352) (lf 3473689) (lf 15301640271))) (node (node (lf 7379382255801213173892) (lf 1116994424628641944) (lf 66527500755017) (lf 3506553)) (node (lf 10805813403) (lf 125907571875973) (lf 69826438324327) (lf 15436316774)) (node (lf 56628540137507) (lf 102762974726248130400632900) (lf 2089087) (lf 139650460008506)) (node (lf 11879702695) (lf 123709890928845) (lf 3359031) (lf 136353669906516))) (node (node (lf 5435957257) (lf 12685107357) (lf 136904835915977) (lf 1597575)) (node (lf 10671579287) (lf 8560262142083443769540) (lf 1085498367919587536) (lf 125355600674856)) (node (lf 89464347826474012186542088) (lf 999917878962077846) (lf 8389599345) (lf 13423370312)) (node (lf 35737416572945) (lf 140202833862875) (lf 3424585) (lf 131956697071716)))) (node (node (node (lf 2483101701) (lf 1515685) (lf 1876069) (lf 3211615)) (node (lf 1745029) (lf 140200551866527) (lf 1941613) (lf 100065759117336)) (node (lf 93469629776035) (lf 14027432133) (lf 2089209) (lf 102266795671606)) (node (lf 102816082649251) (lf 119311441764553) (lf 3383707) (lf 123158724870216))) (node (node (lf 1122313) (lf 66524279136297) (lf 13208364209916567371846) (lf 3342703)) (node (lf 10330573028832560988168) (lf 1614019) (lf 139104396091565) (lf 11275567144)) (node (lf 11611218085) (lf 101553901350691461298487312) (lf 8523833403) (lf 12482773050)) (node (lf 130303739076749) (lf 14967087323) (lf 3309861) (lf 16107823216))) (node (node (lf 647199) (lf 94905178124558541550600218) (lf 62129454227529) (lf 3375485)) (node (lf 14832345243) (lf 1630279) (lf 140203907735787) (lf 17046929534)) (node (lf 127004935774371) (lf 12544308438262711230532) (lf 140203773386943) (lf 647232)) (node (lf 12819226795) (lf 123709890863261) (lf 3522871) (lf 125358687682646))) (node (node (lf 14026940553) (lf 12684992669) (lf 136904835899593) (lf 1695879)) (node (lf 1318945) (lf 8560262142083443769480) (lf 1085497268139327664) (lf 138549740404776)) (node (lf 128104447402149) (lf 66526426882133) (lf 8389533761) (lf 14362894422)) (node (lf 97318524526761) (lf 122610245099679) (lf 3244363) (lf 131956831289446))))) (node (node (node (node (node (lf 1106053) (lf 138554572243056) (lf 1106053) (lf 1106053)) (lf 132503030833297) (lf 123710025212121) (lf 3391829)) (node (lf 10403111059) (lf 35738356244535) (lf 132506789159081) (lf 15301640199)) (node (lf 123705863954589) (lf 12175328519692063703106) (lf 1007699) (lf 13087637548)) (node (lf 8560118009301034123428) (lf 48934106505241) (lf 7584096321) (lf 16107724912))) (node (node (lf 13221568645) (lf 11437260579666835947558) (lf 107598382910851810972958756) (lf 3457381)) (node (lf 30238650343447) (lf 4362592313) (lf 59930162339885) (lf 10201194520)) (node (lf 24741763391493) (lf 15906611405) (lf 2089175) (lf 12214460470)) (node (lf 1053944579064422562) (lf 136904298930389) (lf 3162383) (lf 138551887888456))) (node (node (lf 79790579942186610048679940) (lf 66524279021593) (lf 1908841) (lf 3391859)) (node (lf 1269787) (lf 46734143692805) (lf 139104127393965) (lf 1597596)) (node (lf 15369347237) (lf 132506252353681) (lf 114852565098911132447113276) (lf 117660227125306)) (node (lf 8707709976289488437388) (lf 68725987057749) (lf 3375401) (lf 17046683727))) (node (node (lf 1695889) (lf 855787295844155546) (lf 66528037642281) (lf 1278087)) (node (lf 4228128799) (lf 8486466157489704943750) (lf 9372022478413690945710) (lf 13087604776)) (node (lf 1384489) (lf 1761367) (lf 8523849793) (lf 15301640256)) (node (lf 1450033) (lf 8265136760400524181660) (lf 3522881) (lf 125359358771296)))) (node (node (node (node (lf 1335431) (lf 139654889193596) (lf 1335431) (lf 1335431)) (lf 1080961229026295952) (lf 1013431976714764496) (lf 3359063)) (node (lf 1286297) (lf 69823350956087) (lf 7315742763) (lf 16644104312)) (node (lf 123705863905425) (lf 1794255) (lf 679987) (lf 117659287601196)) (node (lf 8560118009301034107016) (lf 66526426865737) (lf 3252619) (lf 16913031292))) (node (node (lf 188423) (lf 12416639143) (lf 129757943210180) (lf 3408231)) (node (lf 6715326495144419672198) (lf 4362575905) (lf 139104127639781) (lf 123155503644696)) (node (lf 10773096719422698307588) (lf 778319) (lf 2039929) (lf 123157516910646)) (node (lf 90673421238059478307602444) (lf 123709622395033) (lf 3326223) (lf 14362001487))) (node (node (lf 110512261177481) (lf 16711622825) (lf 66528037642343) (lf 3408249)) (node (lf 837756402579759250) (lf 117111747322053) (lf 9298240007367613317292) (lf 14362574934)) (node (lf 30239724216359) (lf 6107619411) (lf 16980345020) (lf 131953878499386)) (node (lf 7449468967) (lf 123709890977949) (lf 3440941) (lf 125358553464916))) (node (node (lf 927837191354318982) (lf 68723839311931) (lf 136905372803303) (lf 12483354682)) (node (lf 6375858207) (lf 99135754527523827993837576) (lf 132507192107217) (lf 116559507521576)) (node (lf 57727112241161) (lf 12617969311018801217558) (lf 8523751521) (lf 16912449600)) (node (lf 35737416605737) (lf 69825364418591) (lf 3342663) (lf 138553498501216)))) (node (node (node (lf 873787397950718084) (lf 3959840787) (lf 1013430876934635680) (lf 3490135)) (node (lf 1745049) (lf 105015911309471) (lf 15906726059) (lf 10470227992)) (node (lf 11208532131) (lf 1053962173398220994) (lf 8121131093) (lf 136350985551916)) (node (lf 102816082665643) (lf 66526963769369) (lf 3416479) (lf 13893173320))) (node (node (lf 1237127) (lf 35737953558553) (lf 1062977070777794724) (lf 3162479)) (node (lf 31337759301641) (lf 581699) (lf 132507057823949) (lf 136349643374616)) (node (lf 11611185315) (lf 1827023) (lf 16711884985) (lf 136351656640566)) (node (lf 130304812884139) (lf 9150562459341049888920) (lf 3490073) (lf 15302516836))) (node (node (lf 95118293082253) (lf 94902964506261946789871642) (lf 66527500754985) (lf 3539321)) (node (lf 103914654638235) (lf 7822338331541218279556) (lf 69826438291503) (lf 16107405424)) (node (lf 56628540203047) (lf 12544200349672429731908) (lf 8523735135) (lf 548928)) (node (lf 12819243183) (lf 139103322218709) (lf 3408183) (lf 138552693194836))) (node (node (lf 3288604689) (lf 16980091067) (lf 136905372803301) (lf 13422362631)) (node (lf 12819095707) (lf 7969930299079227113608) (lf 1085498367919587504) (lf 126455112319016)) (node (lf 89464347826477860678582280) (lf 1777753) (lf 8389599329) (lf 1695811)) (node (lf 62126769446953) (lf 140202833862871) (lf 3457353) (lf 136354743648356)))) (node (node (node (lf 4630585349) (lf 12617973924) (lf 59930162520133) (lf 3318163)) (node (lf 954848893111255172) (lf 860289795624386718) (lf 59930565189677) (lf 102264782405656)) (node (lf 1351717) (lf 14832771277) (lf 2040039) (lf 12214337590)) (node (lf 129205167022243) (lf 123709622509769) (lf 3178761) (lf 125357748158536))) (node (node (lf 22541666164741) (lf 66524279136281) (lf 13208364209916567371814) (lf 3375473)) (node (lf 84628054252200188107210760) (lf 1630403) (lf 132507057627309) (lf 11544002604)) (node (lf 11342749829) (lf 132506252353741) (lf 8255266875) (lf 13087752250)) (node (lf 6936768500368374268044) (lf 14832853147) (lf 3211559) (lf 16643981391))) (node (node (lf 647215) (lf 105016045559979) (lf 62129454227497) (lf 3416479)) (node (lf 14832378013) (lf 56630687899719) (lf 140203907735783) (lf 94569274638376)) (node (lf 127005875298467) (lf 14832836821) (lf 140203706269886) (lf 1695808)) (node (lf 16040452267) (lf 139103322218653) (lf 3359035) (lf 131955757547606))) (node (node (lf 11879587985) (lf 16980091053) (lf 136904835899561) (lf 14228185172)) (node (lf 35736342749209) (lf 8560262142083443753096) (lf 1007733) (lf 139649252048936)) (node (lf 101716705222823) (lf 48934106603545) (lf 8389402689) (lf 15033983072)) (node (lf 132503030849709) (lf 8265145767599913156766) (lf 3260747) (lf 136354877866086))))) (node (node (node (node (node (lf 1335429) (lf 139654083887216) (lf 1335429) (lf 1335429)) (lf 132503030800529) (lf 123710025212113) (lf 3424597)) (node (lf 1253523) (lf 69823350956091) (lf 136904835670185) (lf 15301927012)) (node (lf 123705863954585) (lf 1695949) (lf 1007667) (lf 109962706092076)) (node (lf 8560081976655523119240) (lf 66526426882073) (lf 3162371) (lf 16643981379))) (node (node (lf 1351813) (lf 11437260579666835947542) (lf 107598678058756990325784612) (lf 3506533)) (node (lf 47830836387863) (lf 35738356162593) (lf 132507057873125) (lf 13892780056)) (node (lf 55528357437477) (lf 1695823) (lf 2089143) (lf 13893025846)) (node (lf 1417261) (lf 123709622493337) (lf 3211535) (lf 139651399532616))) (node (node (lf 79791760533807327459983364) (lf 12416639145) (lf 66527500755045) (lf 3539315)) (node (lf 102815008792731) (lf 55530236715013) (lf 9298240007368016167084) (lf 13423050824)) (node (lf 15369281669) (lf 8265082710607389065360) (lf 139104127525053) (lf 123157785346106)) (node (lf 1433647) (lf 12839492374438441861196) (lf 3408169) (lf 17047347326))) (node (node (lf 1433759) (lf 103366643761306) (lf 62129453998121) (lf 11275395112)) (node (lf 6375596059) (lf 1646665) (lf 1974385) (lf 109962437656616)) (node (lf 31338833174565) (lf 48934106488855) (lf 8523817073) (lf 15435874368)) (node (lf 26941189365801) (lf 1826911) (lf 3547567) (lf 126458870415456)))) (node (node (node (lf 1335443) (lf 3959873587) (lf 1013431976714764448) (lf 3408215)) (node (lf 14295474329) (lf 69823216705591) (lf 7449960547) (lf 16912539772)) (node (lf 725166411895472272) (lf 1925327) (lf 13651140117477859147826) (lf 123156845821996)) (node (lf 1400875) (lf 48933972287513) (lf 3285391) (lf 17046683715))) (node (node (lf 319495) (lf 855785096552431766) (lf 129757943210148) (lf 3457383)) (node (lf 7895918115861830975622) (lf 4362543153) (lf 130307900350637) (lf 125354526933016)) (node (lf 10773348923200854310916) (lf 909391) (lf 13872496542763149099064) (lf 125356540198966)) (node (lf 97318390292621) (lf 136904298930329) (lf 3375385) (lf 14362992726))) (node (node (lf 110512261243017) (lf 16711622809) (lf 62129454243913) (lf 3449251)) (node (lf 981871590655615122) (lf 125907840344261) (lf 1957999) (lf 15033663584)) (node (lf 56628540153895) (lf 5839151123) (lf 139104060407996) (lf 136351925076026)) (node (lf 7449600047) (lf 139103053766869) (lf 3522861) (lf 126458065109076))) (node (node (lf 1187857) (lf 68723839311917) (lf 132506789404873) (lf 524295)) (node (lf 12819112095) (lf 99135754527527676485877768) (lf 132507192107185) (lf 117659019165736)) (node (lf 89462576903014139050622984) (lf 12617996333166656798742) (lf 8523751489) (lf 17046683712)) (node (lf 26941055115281) (lf 105785658228184424664121374) (lf 3375433) (lf 139653010145376)))) (node (node (node (lf 1089541) (lf 12685090981) (lf 6913040483) (lf 3539287)) (node (lf 1286277) (lf 140200551866551) (lf 16040943787) (lf 92369177608216)) (node (lf 11476967587) (lf 5436448781) (lf 8389566549) (lf 138550008840236)) (node (lf 102815948431523) (lf 66526426767385) (lf 3482023) (lf 116561655005256))) (node (node (lf 1368199) (lf 66524816023607) (lf 1892455) (lf 3244399)) (node (lf 48929945346057) (lf 680003) (lf 132507057823917) (lf 138548666662936)) (node (lf 125905692565667) (lf 1958095) (lf 136904768684216) (lf 138550679928886)) (node (lf 103915728511141) (lf 1794139) (lf 3522841) (lf 15436734566))) (node (node (lf 112711552966797) (lf 94905178124558541550665770) (lf 57731273269289) (lf 3187075)) (node (lf 10537361549) (lf 8412634141899923931268) (lf 110621361578709332567638062) (lf 16644276344)) (node (lf 88858040197222780681601030) (lf 12544308438262711230546) (lf 69826438225983) (lf 1597504)) (node (lf 16040468655) (lf 123709890928797) (lf 3473719) (lf 139652204838996))) (node (node (lf 10805715081) (lf 103916399599773) (lf 132506789388489) (lf 13422878792)) (node (lf 14966579355) (lf 8560226109437932765320) (lf 1085498367919390896) (lf 131952670539816)) (node (lf 89464347826477860678565896) (lf 53332287348821) (lf 8389599297) (lf 1695939)) (node (lf 62125695639569) (lf 123710025162911) (lf 3490121) (lf 138553766936676)))) (node (node (node (lf 4630814725) (lf 1499191) (lf 59930430971973) (lf 3514795)) (node (lf 1237015) (lf 1144019321196298414) (lf 68727060930661) (lf 10201071640)) (node (lf 24741763391523) (lf 15906513101) (lf 2040023) (lf 12214362166)) (node (lf 837765199746654370) (lf 136904298930391) (lf 3211529) (lf 126457259802696))) (node (node (lf 40134925950981) (lf 35737953443865) (lf 13208337187768711561254) (lf 3457393)) (node (lf 10330573028833030774792) (lf 1613893) (lf 139104127590605) (lf 12215091254)) (node (lf 15369314469) (lf 132506252353737) (lf 8255135803) (lf 109963645616186)) (node (lf 8707709976289488486564) (lf 14967070875) (lf 3227943) (lf 16644694136))) (node (node (lf 9961593105864873607174) (lf 105016045559963) (lf 66527500738633) (lf 3441021)) (node (lf 14832345229) (lf 98530627489893313900199942) (lf 140203907735727) (lf 100066832859176)) (node (lf 6715398561535624495238) (lf 14564368581) (lf 8523849849) (lf 14227767360)) (node (lf 12819226791) (lf 139103053717709) (lf 3391803) (lf 136353804124246))) (node (node (lf 14027071633) (lf 16980091037) (lf 128108474212521) (lf 14362001415)) (node (lf 35736342700049) (lf 647245) (lf 958563) (lf 100067101294636)) (node (lf 128105521160359) (lf 66526963769431) (lf 8121098337) (lf 15301640259)) (node (lf 132503030849705) (lf 9371950412022486253726) (lf 3178833) (lf 138553901154406))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1776054836a8b131624001459b829e05ca278c199037d10a6328859b0851075633085dc80fb01f40ea42058cc213c20fec20503fa01b2150c19704c10a7e1508067053d239e293869291cb15cc2af880691c7117c29743ed87da0fac41948e1899e13d246fc3bd04c5236e3a3875307d21d1246bc8d711b50b6615d82d891bb0d241ab48db89f213ec192849306290c76190831d05e5236615f82f291af0aec15e82f291ab0cdc19884f891a70d241b648d1892e0682467c131032e06f2466c1970235161e32b85870005232e1b4860d0bdd232625c8548918f17942e248c5890614da461c41708962204452842291830f3c1e048bf86920de416183590c4a108245ec27304390f1628b83c506ad22ee24088b9875614da45bc50506ad22d605280a10b1920ee161883a916702a411345b785ba10fa2ccc5990b6d169e2d3805e91630b7420b843a90af1f5c04c86da81a303dc06845c990ae17222cbc5970b910b26164852e915f07440d148ad8b061fba455c4270c4a0d62454c27d0aa1229e35c8605811a1b6a2d8c5b10c09229642685c6914709fc36d483b882e1082321c41706920d6441d86030cc2190a201c403017122861c581030171227e2848358913b010c05f4895871a17f6229852e8b1f04940bb4305860a163c2fe488d80ae0712443c0970db516d630f85b4910b053c11248818896053c0b8482d829e115c0b9460d8cc21832270c083077a033a078c0f100fa01b20a0c6c50cca050428985150da21b2c41681410a261b4428886d9110213844424881828214543658361110122160a085110a921b62440c1410a261b4421981410a261b4428886d909c312cc443437f85a211ac218414186fe0504363845311021b4a0a0c88509c2223436786c90d8a050444a888a913712cc2a4489586fe225436884470a461b4a44ac37f0a9212cc44a489989b6225a440c8810a461b6a270c37f111a1b3c270833f112b1b5422686d30a462252270c37f088a1384369844d088e1b5436884a709e6136c44544e186fe111427085230db6159c2af86d50db2225e25484f289c3136427086d5112b159c36d4893812a1b2a448c1ff00d9223e253842c911b160c361437f86fe222e36d88818ad61b0a1bfc52f06ea1494366837f07060dec36786c70d96220444583d51109222e206833f110d22262c086d4910314bc29286cd06fe1b3c1bd86cb1102221e36a85810d8522061f986c90d8a2204442c6d9110715dc361488187aa152425484b90629123e28984170845122e245848f084121fe1a4836a90fb0bb403982ea90f707840eb818a8c0f193c3034855851e089a149c23710a906560ca806d018e0a541314195832a0a4a43cc33f082521de354887581321a522fcc5f9060921ce138826285270a4c130487185320a6c036486f8eca12cc3b4486d851e1dba435c19704cd07ee0fd806c90d309e42a6486584a2121c43248678b0616043f44115831604540c64865876214da431c03910a5218609a885890bf12cc217485d89360f0c2a4485b86460c842a4485984fa087242bc5970ca1215614282b090a7147428f82e490a30b44218484f882e111c213481985760af417c46258c4a190430441d583aa03bc03646239032188a426c65d0c45212e099821c909312ec2a5484785f60be418d82d8908b0dec421c34906b1210638182030ed120fe260854a907b0d6412f864c8ef31de400a483b86921464287473d867e0bea336c73d0cda005241cc47f049604fc0c44837849a11f429b48358ba61712419c05f060a169c32c85f890630f842a6482d811620b22edc5990bb520be2f2864a815b03cc04280ac905b04e40a380148c23193c308482b89fe2092414c49b067213aa412c14f087920861c387988b6319742d844f18c86143a049c09310421e92277c1e509e213bc0b8811d085d16b621e850b0451164e02f85930b59205e08c816290230afc1ac479f896e05142174771868a1042383c0990d8d0b262e9864a8127024c164854d0ceb09fc36342c989b61e543b982c88c57105c093814f084610f431085e58cc218aa2e9c6610ba51636001805f0b1219642d3458b800616342c5459b8c8218922cac5990bc90b2640886c684bf1974302414187960f6418a40938f2a1dcc28d85230f461e7c41087a50126111422384550f3a1b9c259842f085a152427a84f302820c6c10382d507aa0d1a049c51b0f461d6404985830f35024e29387230a361e8c3ac823710421e9440b87070a461e7c29287990aba0a0c3ca87730f261dc433a88251052126c25984a909721e7418a83b7079615341e08269018a097c39f820f05921e5c2ca852f06ea0e1c1b186a301260b5a2cac64b0b36174c11380a9012a1a8a164c20f082e0dec297864b0c9a166c2ca85d30bba188c112822704b2108c2108153015614f409582c90bf7000c182858b0c9217ea414c51b0f4620843d288250a4e1c8c3ac82370a4a1e642a483c307aa1e5c413c37b069214bc32685950c0a0d5a412c5130a2a1e743cb882389660f542a448218a36206c3d1481f827e10ba40ec345040e13e240bc51b0f46205c25d87a5103715dc3ac48198cba193240bc51b0f461d642bb87a5102b09f42a54813821604140364313862600521adc0a907020db21aac3550a020d6a408c3d107c60c52407c2d106c5) (ReplayFast.packedGroup 6 0x145404a87428bbb25342ee87050e9921461b585af01711c164a386e10a0613fc28d85210a3a147c3a9871b0e961d1411c80a908a2053c2688229126610f22eec851128e1b8428188790a36148428e851f0e361d2c3a282390152053c38282290e7e17641d586150bb921e642888db0a421c6c4a386e10a06140428d851d0a3e1d2c3a2814f015208a438285d90e7e16d430a80b906d6177407d83e710f121464a7873f10a2250c3a748db928e1b8411c88da90a3144c28a874910a21d0a4a1c9511285214609c885092a30df428f8744929f0e3c4a14947928e25363a785151285251e4a3847d12971d2428c8942928f093429b89470e9214643a1873b074a252628d87470ae21d4a4a3c24d027e087442a89458ea2145c4a1c74312830264360493f8966152a49ec6150c6112fe2a6854b079612fa49dc3d50a9924e612688c491b7148438d44bf8e8212b425f87768e0b140c280814f05ba1c122eec5010e8a236c2ee485f88f2217a49ac24d126924de2c485e905bd07660ec89368193032413149239166248c330493782320682448c207112124d609d8271043924ce2fa85d6926300a416b458d869a0d3c2fd40a7833a046a051c0a701461632497c211042616223bcc1271102230c2e285030ef124b614582890b4d24ae29b851f076516c61ac85b1017524a6210850906a5249e19f83ab0829249623d88b88e0b1c1411449238c2a1762490c6bf012e193a421c37d1085237611c823f0e391dee1be88dc8287205c0a181350ef5227e44f8420923f022431f477d843607121a5c0970ef9085610a834b0b51072e0e681cb02e11746107888483f317440fc491d80ea02fa48dc719123309ec36d4917872e1e5a48ac6cf1227022404b86669223187c04486bc90671ecc3bf86851065163e0a5858b007a163a0a5c11f029605c2487c47700a1197604b865c921b1f0c00980090022197233dc7ab0cf51e36482878c92171e2425c876892130cf420849078976131400a4905896612fc00ac7bb0026002400880148f1b1fcc3da84b9002600243c644c189761302389c33f08211c4638984b30e21240e36a84b30da124060f881f50e0519b604480970cd9223602080ff017d0c6609a888d00250c1618c8304803705c400d817491ff022404b865891fb106421f461984fa09fc35e44c189821fca1e3c5f906330d5c18c8358860b0c1430c83c685670adc159835891f713042a748f98dd623e231ac0970c6923e60048013002218d247bc0b506d923d613f86d691e71e1436b467b801219ea478c27f0a9923be13f86ca8f131d743c4477380121dca476c51b0a421ce2475c02d005602ea46bc2ed084e22fe42685f08847049c21148b58e4e004c00480110c9d16be30685ae90ab09fc360482784fe1b0a410c8a10fdd205e124821c8f2309fc34a477780121dda3abc0090ead04060208101017d1e3600886408f13004c00880090c911e1604b80890cad1e0609a821c8efb0224332477b811200523bcc5d311090b8617082f48eef004c008866c8ee7004c00886448cf7004c33d47578026004432b47218a32128431547058bb218541b646e58296047c0b946c5846608d434b46a18d7a09ac3604689886210bc343c32300a105de09381768d070d1420a46818d720e5c3d345298a522084351452987060e5c355429586e614a41714265818e0a54132467d852e098233dc0110cc919de25b84ab002619020cac277032919ce28a88268cd30ccc42a40158d120052333c6830d411976347865c8cb3198c32c46578d1a195a327c66b0c9d192633886488ccb19f43bc46478d02191a322c6650c89190634386408c7f1a4c31f46358cce18d230fc6690c3d187633b861c862b19ec18a42bd80720af216ac33305a900de01b881685cb0ccc17242e386660b8a2f1c67b0bc50b7e19582b505bd0c5633983148027004c18a400980120c52008c011062900563c280148d431df400a465d8f1a005232cc6a10029195e3c480148c9f1c8400a46498eae0052323c77b0029191636280148c831e0400a463f8f22005231ac6e50029187e38280148c3b1dcc00a45e38eee0052188c31100290af615e801485770aec00a45c38bc6170a2d1c5e30b45017e30e805e8007187400145a18c3a16822dfc6490b7d17ae32485ea8bf319642fc45898cb216222d2c6570b49179e32b86348b97179c2e545cf8bce173a2f9c64f0be516a632e85a88bbf19742ef46158c3e18522fbc61f0bed18be320863e8beb190431745ab8c8217d2287c6470a1d16a6322850e80bf16ac02f45a58b4a017a2c8c5a900bd000e2c88002912b235446b4863805a22d2321c5190c85211e28c88be90332064423462b889618aa330c37d0cc1215615e8862891f111c24748538a2a2252422c5151089213e10788549073013c41c44d78a26213a0abc02f02ad0fbe19784d6868f0cb41f7404980560122023c02b008d0116015804485bf00c416f433b86520cea078c33501e10b5615e885280a30aec16a403380660142029c03300a502be1988346806b00d4057481783b2205a0b0c03702c1138e19b84e282bf00dc0af4163806e058a16bc2bb05ad0ffe19a83fe87fb0cd41fe42e5857a0b92272c33709c90b8e15e82e2816300d405848d183ba2342270c0db09c102b601a80ac91d3105c21e46618692)) (q (ReplayFast.packedGroup 6 0xa421840e38e6608d43b440d9812e02c635f82350d85008e22484170b6d0086241851b064608c429b83750046079410382030a42147428f80d901f2224407180b10292008408e8133027a04fc14f86a30d561ac434d86590d5e0b741118449082e0c5c1a683a50d52146408a88d2869b022c1d943178586022c354429f8906147c118851d0a6e02144b9873912ee078427286ff0c9e0c5c161829e862f08c424183ed0a3a25dc0f084170892147c4b982dd0a6e0dd41f5843b09a60d3425284250c52189c2e785f7035a0c5c17543eb8c5a18c442685f70c2a109c176850111ed0d36118848307da1c7c392851d12ee0784224851f12e60b74017853706ea059426a834d02ae0fac08985cd0356128c4b243ed84d2158a1f5c5f30c2221f417683ed12d90d362de85c10bf2017c1f5834d119621f2272c375046a19240b1829f811625ba0b1c41708920b0c28c8945022b25ac21340f98ce219ac11a866281b31d7435382350e4d02c624185210a3e08c428e8023040e14dc28d83230162008408e813f01b21abc35186b90d561ac434f8449082e0b7421f862d109a15c435683a50d520b0c28c842681b30dd404289730e7225dc16e81e10892105c06c843f12de18c41d2861512e20fa41b780a90ae21c7206cc2dd0586146422484170229008601081888163120c290851f0462147401181ff0a6e0dd428d832302c605e40078007109602c4272808512e61ce44bb82dd09ea24ac04e896f04fe09cc08280d90692257414f851701f20f9c1b4860f04be210c15f82c30862078227ac2dd06ea0e941af809912e210c41f484f50eca1c7422484170152215227ac2350d7d139643a869f0d72027413f85650d6d045621f80af8c5a097c42140238a3a120c11885370a360c8c01183a5022a0ce419e80af027e10c40148050822b13ec43d84f8815f120c118853700460e7c1d2837506461484057808512e625bc4bb811503c31d9411a872e822b0b0c28c82dd0892105c45f870109362382057c6a30d521abc35586b1015e146416182dd0892105c26788bf093613d2057c6a30d521abc35586b105860b7422484170e01008e24182310a360c8c290802309ea13e418f80af00c60452011c87b09f6139403181e100451396272830b015e045603d811490f7124c27684e512b6018c011c87b004606124acc4fb12b213e24bcc5790af61d8a4bbc767046a1cc2364c0990d9125d6413854a92e71d8411a872a92e31cb411a876292df1ca411a875e92db02d41b7496b8c2a189a4b3c5191075257639b82350ed902163ac82350e4500d604280348647121c118832312ba14844b383230462121c29b83ab0a361ce42b6876292d3025c3614967846a0c8c2b788ec92cb207c39b496384ea098a40fc6bf04fe158e35f8089043a04cc4904323890e158c28d82310a6e0eac290881f064615c435c481f846a1ce42b8872c8ac7121c118853707560ea4290851f12be1a7c2b187610ec61db43af871d07d21984307825f103e14643bd8961904e0f0c2a6481f8eca21bc40f45638462257c24385370756158c3b1495f8a361dba191c6b311761ab216cc32305b11ce63b782350e71062e32480890d8504560c5811502c5257629b83ab0d5a146c2b686b892b713ec27c81e112b3124c272438b8ebe0dde04c86c2831b06341bb87cb07021f221bbc38b06fa1f620c6c6a90d5a0ddc35540f3890e013c0c6403581e600d2012c02505b1255e2be858510091dce364877292ab1efc25c84a90ead077e0ed81df0235254e09c821c92a31494323494f895613c20b4c0a1042605a4114494d82e217262e4852e92970f8c25c854e8eef1d041e883e30eed2526029874f0aee1cea21ec885029e142c21e49418c4614ba18dc82f08810b5e028830b0635014e16b89410ea1008601080528047008c029416982d202ea499c2bf06c51436054838505ba25241b6850d0a1208a4499843e9293185c30985db0bea08a4285843e877724bc2d3407787560cfc17982fb004a00cc03b8079124e104c1dd8894928f14341b6494581520b74469412185160a2411c85db0b9605cc0ba8129024207cc43185a7125e08a24a0c73b0a36250245fc421117e0baa4a1c4750a6d25062b287528c1317d430448b189a222c246dc475086121e615f842090ab10fc49e836e8e970c8416c473f82762162382c34906d11c06175843b0bca17ba370c50908750b5e39d82d712911a762f2843a863711d4216831b09f613cc0eb84e48cdb040c11f8393113912fe12f877a8857097c30742d785ae10ac3a183a507aa21e429b442b885614743a5442b897e0eac39f87050936147c3a2842b0cda1d22215c449085512fe16b851b0ea61cec290871b051a14dc382849b097e153434e87490966236a34ec231049a09f4370870103da1de225fc74107b20f2c3bb84a911b50b5e382849b0e76111428f874505ae1d0c42a84bf0e9214743a5842b0d3a1cfa312c62506a510ae20b884685af1c1439d83a507aa0d8c215832300521a7416b48db8ade1d3243cc2190a991c1642a854a8d3b12043a6851b0ade1d4a336c855097d17762ee866d0d8117764a689450bba1d344a087430a321d2442a84bf0e8e161439d45dd8bba11d44a545dd8bba1a7404a85dd0d3a1c143a787430a2e14643a88749049e04e442a821c8e0b) (ReplayFast.packedGroup 6 0x205c47281fb100505860a181e904ee00340cb80570b6e0a840dd807d02c204c40f181c3018e163a100c5b9097a08022dcc6e30af61bda0ddc197119e070425e81ba854309dc15045b782ca058613b819700ae04d40de81610235158e3b082070eb105860e98160828709dc0cb8057028608020efc8351101050e0cb8135023609dc150805703be099c06381e3028607a42b1867d03f5050e0a180cb002612ac3b441438196004c25581e90b1a050c2bb88028287032c00984ab0b1a09dc02b819704ce031c0f182a1026a050c08d81df0ac7158c29181608b67255c3f441bb826a065c08d81df02c219f40dd420d837a046c0e9820c8b1b15ec0f4456180860e3c16181750b8e097c42683ba864707a413b80070196065c02b8137001e04d40e183230af61fca17ec3ab08e60bf20aec19702ba04d408d41fb8af615843b741e980ae065c06582770b1a032c26181fb0b0e07a4404458f864a03820f4c1e90ed91546285822485c30e8417041fb819609dc2c785b303f615fc2c085870aa20f743b145b384ee2014145855107ba219c3b4458f80ae065c06582770b1b08042c38442898709dc0cb8057040304d40e141fb8b021db202bc27700ae0a820bbc15b02ed078e00688cf040207ea0ddc6f70ac21bf209bc1370386065625784c280af065c00680cb04ee015c02a801310e2099c07a81950546077c0f181bb0931161e26284b10025130e26180128ac7077c15144678ac61174233879c8ac71fcc23187a08a6b152c192854c8a670a3c1124531850223ea065c277019621aa23fc47f00a114ae1ee854c8a1b035c3be44f5833a099a278c4a709b613da272c2c3071a0eea26ac05f0c710c86219842f0642243a269c4a7085d13360658262898f125413044c18a96252c1e884a9116912b6254854a893b1fe4146872e889f12d4253890c8847144c20b8941084507ce261843283d3201428d856f101905de09888cc8253118c0bb4121829e010c090814f0086176c2e58885045620b40ba8211025207cc0f48862888712f4255890c84a30ebc12888c4885b0f3c2a4442586660cdc221430b898e0c2c26642398472163a1ddc519113d028e01680a2863309ec18c4163870a058a1a5c2b70b190c8e25e867685cb0de44a24077890201da0a1c27b028500462578010840f08e410342e38892259a042c0b3010903ce12880f285ab02641a542d3811a23fa145c4b1120d0a2625689048447130438842038f7e1d5a01cc03905c905be01c82e2825f014c3a74011826e13c2004c7c700120042057c51b0ede04bc476851b0a3e1f8c19180a90166088c3eb869305aa14744008235015e05940a782070f4e05bc281851904521fe42eb85d908f6165c2da8203100e01dc410420388a207d40b8416f8a3623b411187d70646147c3f180a9025e08d428e8801015e053c1be87c50d221e3c101822904560a24145835f0b66165c169817302de1114228844b03da201c3fc879f0e310b4e02082d286bf08d405d888d05a700f41dd42038a3623b428e88010a3e1f8c1918235015e081c3d382230fae0df405485d50bb2097c2da86150ef602e44508661078603ec3f783e70756103a057c51b0dfa23b4191851b04461f5c28f87e30692147440080af027e1fe428c84170db608d4101827f04e620343a9820f050a14e40b4c8b30bb6143a057c24d11da0c8c11a851b04461f5c28f87e306fa0d2428e8801043a228c40685170db622f43a9820f050a15ec29c88b3100e175424180ae825f0c8c05985210a3604bc37e876f010a146c11187d711da147c3f1832306fa04bc37e811d049a0874451880d0a2e0d7c1a4851d10021b6c45e8753041e0a1429c88b30baa02be12f85a9082e02bc3fc412f8a361b6c28d88ed0a3a200428f87e3064608e410387a7084a1fe408e835f08620b4c16782bf085e053c11187d706fa02a41a487c50d221e3c044863f0ede113c088880d0a2e16c41ac842d007a180c305812f0ba616642dc81690b0d113e25688f107a20042216c11f024a08e42d883590082180c30585d30b3205a411585891259109628d81270e3204742168535084910b628d851d1002088c3eb88ed0a3e1f8c1918239040e1e9c0b2835f06fa02a41a4869305aa221c28c841b0166206401d80330b6201ec46c4425923208721afc51b023a088c3eb851f0fc60c8c28e880111da11142988533043a0d7c37e814f047214343d3847b0ff2049c48d43ed8586152c2a6849b0786189441d43eb882e14641a482dd06f20b0c21f860906b10d7e2228837090e120c3fc87a7100e105c42384a1093e1c6442c880c869b0de41a48519082e112416188aa85af051c16b842c8647146c453431780f600ca14fc49d07dd088e04c851b0db5081e0a784570a1900463e38013002218fa101c24d0112212c04b863e83c318342f286e106d9038e161835881b3126c43c40358a5600d2058c4ad0a9502be284881108610216010851b064608c4042873901c614744bb811503c202bc4bc895d103e02c411a827f1096022406c8648815f113c268851f12e622c43168631109a17dc30a80af12de081c1d289330405081e1ea856112b9080e16e8385082e113c38082ed067202d41b7836d07ce1404206842107aa127c4ae40af8a320b0c057411588fa20dc09f80f9086210bc1af868681f3))) (q (q (ReplayFast.packedGroup 6 0x23436143278ae202343674323811a1b2a18fc08d11250c662b787e8862b0a04424430f8a96153429a87e909520f44100400989520022186c4b308ee10ba183c0870122192217ec02d0062234c33f42f783da2532178c08d0dad0bb604c87d2853b212c14e821c808b0bb443e804485c315dc16cc5830fd90a8e2bb858110090a862578432853b009c32b427782be0194009864084cb0a0c26783e70ab900261e88008831f153429a854b0db6063c38c422f8722245a111c3df040108360af80650026191a100c06502be004c33341fd862a019400982ba83d3137423784f28383004c30e41bd8ed212a448541bb8f960f7436541378fde0f7436d40e98a9a12c41e8867a817b03a405e400f801e04da02bc00f00ad06d60078586832b003c0ca41b3801e22420d8c00f0631004e007801280fb003c03e41a3801e21c20d0c00f03f901b6007806c832f003c409418f87a212c4004418d84f220c20c4c02906c506061b1885b126105fe1cd880e82fb2294213417b90121fb41cf87e082f3088c38b84b7100905de3fe84830ff5003e00781770f7d003e057800f0ade1d720bbc00f0b021d72096c23d1165000e00185bb0259058616e836882bf025c3b9415d807605d201ac035045d01ae1e1877a80d30f0c339406581121dca007c75d00d2003c3dd8331066e019424184f280cb01ac03287c280d701a42b280ae80cb003c3dd806b00ca0cc419b84f7102a082209dc13f10bd01a63df875d02761f0c0b0856b001e01ac0348335066e1f1c2ae829d028709d42a5413b82861efa094c14f045504861078532801f0c3409d87bf02ba057c09d87bf0242003c3dd87b50eba05dc3848127025105de09d87bf0eba1eec186828b0aee110a094c7bf0f6a0c3c18381a7099604a42c187b0825307b4120844509360cc419a81290d4e05e43ca81770f560f541d3840c82f3090424d846f0f6e230c39381618ad60582094c44502521eac1c8842302ee1edc237879482530cc419a83d5081a0dd41d18795008617240944177871a0b0c214852e82bf04ec3df800f02ca1eec186806b00ca0cc419b875d0aee13e43e1828b0411057614481430f8504ee3dd830d061e05743da878d0276113a0aec00f09361eec0bb815f0a4211b43db870902ba07b43ae415d8e4e1c2419a83370eba08cc3bc8283051a05720afc16500d60194198833702bd05de3dd830d0516110c09dc18d015d003e375800f02ee04ec186830f060e09ec3b9413b8f7e04ec126821c82ef1eec007830d0516050c22141618a4e1f1a0a1c5770eb9003e00786ea82430c3418785110a261e343e1400f8eba1eec00781210f7e0c3418781430f6a1e342bb844e8287058418783070836050c265416182fe05f446a414382860c34187830702f605820a1c8d502f2050a0b0c18f0439048600787bb090604843e188d502f205f40a1c197043904863ae824d061e0c1c2a084cb022a24942be87b0801f1eec00787c3061e0c1c265875d0242050a0aec55d0f8d048623c813f02ba10c2007c7bb02c21edc007830d00d601a41878335066e1e340908741032e05dc393829d041e15340c4855d0f7e1f1c241851f0a7623543d7848309660ccc1988939049a0dd410e8181027a0d743d582d90c860bdc161879482ef1d74290852702ee1efa0c4c75d00d601a419a8337043e0a740c44197860e0c34187818f84fe1dca090c27504ce01a4270854c801f0c34035830f060e048414581a30342003c3ae8275031e1efc2c187b10a9a0f743b9418f8eba0c340358069015e14842a9857105461ec4131852b019d06262ae81778ad61f1a0b0c471084904863dd830f060e1f0c09084cb0eba050c187806b0342076408b806506620cdc46d847502ba057e10484f882bb11d41268189022a0bc441b41218f7606c446a87c30f7612dc3da81b5036605740af849b02c2063c393875d02ee1bac36487ab028611143ba8679064e12043ca82e30c520484353824f043905de0bb87ba8143084c0508228831f149c3e3818d8aca1d720bbc483028505860da81b3032e058424187bf0eba090c35380870122178a0b0c6eb02c21c9c119875c82c31bac3ae8241102e1efa0afc7bb0f6e05dc1878307099606d40d9815d032e05842368425126a01ac40b815e82c305843df4177861e12dc23481d9084905863db87c30abe148c3e3415d8f86063c035830f034a068c08b8119036a1d743a0853904da05743db85770f7e032c40b86eb04ca1c9c142820f110a095c2ef85d482bb109423681438aee1efa09bc3e307a2004a065c24d1095015e13b819700ae07a40a1816102ee08040a1816103760704261831f097a001c13b80cb032e015c09b809905b2126c0bb815d04ca07a409a81bd0236083410e81e5029201e412782a10ebe1c743b4869f08ba15843ac847305c20bf417b818d0ec21d8c16d8349078a10ac1ad42a1826a06ec13b821d049e065c02b81bd02c205dc0a181c1098612f41068079023605240f2831f000e032c09b809905b2126c13281e90b1a1f4435982a108ce15843d042a18a820bf42d9426584621e020e0c2770196065c02b813706461d920ddc16102ba05dc13b8135011a094c10e416184ee00340cb80570286058413281c10375078e0fd88070aca1da20e0c1fd097a07020ddc277032e058433e81e9026a) (ReplayFast.packedGroup 6 0x12c35a804b05e1014e12688bb0229012e0258053061e02760be811480a7012c079830f06a2038c04e851d0fe215bc3f982510a421abc28f872f0fb600e405481630f3a0b9430b85db109e014c13a85b282c7120c18a409d861e038c04e851d0b9a1b4a04ec30f01c6012c04e816305a60c3218ac3ab067e130c179885b00490c3649c83ab08c50b4e224838f0096148420b851901e60934169834907da09d402984430a76207c107816885a70c3c2e6851f0d99058e28f804b061e058c2b7817d0f41074e24388b882c7148402580f30b8e093440f80a905ca058c30b811d0bb60d6c4278052813b0c3c071804b0a3e027412882d2813b0c3c02580e302fa148428c856f0f421ccc3ee8449058602720dcc49b05c505f6243824d1171038e07185650fed038e187804b0372159412886b7063a0df4126851d0a4222ec3ff87370f4a0b94215860e81830de4071404b80960c3c18a85cd0d7502761a4837903a5012e187831502fa012c0598077013a12bc2a6854b0796180204ec315061e05f402580b300ee0d4404e8053050e14ec28e80f30be61464290856f0ff61ccc20b820f110a17542d483490a3e1f7204ec3af04ea15342a585350796099c258809c80970c54187817d0756030423d89250cd20d7c19f8077127e12cc18682fb09e613ec02581b703ae08221afc24f06bd0306187817d06a211cc03b8669018111ce234808d06bd099e264849504ce020c239417d861e0c540be855306a20b5c2f146018ade0a22257c27f08d315bc36a417d861e0c54257817d08c719d429586c6838301940af81c082fb0c3c18a80f308d205f430085b282fb146416186090a5605f442486bc82fb118c0be460988c609fc30c817d82fa1474369460184fe1b42234c4e70c021484234460184fe148435f409d80ca057c04e45f980ca18722f9c56f0fe512be2f9831483bf09a435081df0a9a12bc2a541df87b2077a2f9c30f0bc715bc36a85cd84fe14aa2e4c2830886258c130854d0a9614d41de84951169171e2b787dc82b707b4093877902b6126c107854b04ea014a2d9c54b0a9a14d425483cb04ed0b5e23a84b30a3a0b5c217417d882e07b4093817d110112be258842488fb15bc3d0442587961dca1d7c3dd10d10d7e2b786b2862b0c3c0dc8565063a0c5435b86fb00ee1e942908737040e14743ff431d8a3e1f8218ac5650df60c3c0dc851f0fc2093c1af85210a3a22ec3fb87370ffe1e940a7831481830cfc1d5848111760bcc17d80c1004a0c7449340778cd201da1afc3af049e250a119c5b30db105360a6835e8443010c0ba402b806200ac017842502e9082e1f586b281e70c3c079824304160884119820b01e6090c2b78802869b200c119c8f502cd0886079820b016615942dd418582b20612105c0f3047e08d4290858e837315942b7880481e715ac079817785e21ad20b3c54d079625542a540f38ade14840dc8231061e0ebc29b84450ade15942b583510a3e14740b3825110ca03cc0bb87330fba20143d087f306920b0c1bc851903a70fb413a860100a5059e187851d0462147c1d78537088a15bc2b285f30bc617342e488bb12860d2411085f905860de41a6851907da09d4029853b02cd06e62e380210d6503ce12883af027e11f411980f3085e19a4027883903a612bc17d81b90682082a119c13f08fa03e411946018a76083c3214233827e11f434442218e4608cc3734167862a190c0b382210dbd17e639782330de517ce39882330de9178e37d82330e6d173639982330ded172639582330ddd171e362869a8987121439e445d811a1b4215cc2b5057210ea214c34906f205821f5c08d0da90c5622483ea827b1aec09e864484e309c413986bc861f15c418a8571085215c418786f101962452187c571061e0c562b284c30fd90c3e2b8830f062a049c3f285650ade11743f643158ae21c3c2b287ed0ade1fa418a86ce8b7b04e4217430f8ae2154c18785650fd906d606f83d1001e06d40cc81c28b771adc12188088b7308fc12086b48b6f1bfc35f808900ae24822b0c26f04da1582218c4310e2916ce044865c886310c436b45618dae1c54097843180ae1e12187c4310ae21584367827f0b0e16cc378823f061d16ce06589128b0f0a34290872c861f15c437886cf04fe10c42c381ed0a421cb42b7830f08ba1d1c3f2820f02b614743f345878d9e1c3c18a8318860b0c142c3458f810a1b7a2c6c58d0dba1aec430858e8b1b163440f44698e6611a435f45a38d761b7402b858f811218d22c6c0cb102e163401389108b1b091c39f458789fa22da2b0c3270ae21ab2169c69504fe032c16944c5898a1e22299c5a30c0111be1f183d10f1109e613c846e89c3153429a88df07c9132e1f181df898a153a024c59f0091061e23d842e82b7077c44241318262056c0c344c384fe1b3a187c279061d130622f848a866b023435e424b91de092c4258334895f092c09f821c88e7098413380f5019d11be2a685350a960f44236c4a90cf511a6260854c88cf053c47440478036011a111c3cf0445117649f87e888870a34143871a85ef053c17b44318ae210a2215c25f01c510a62b587ea884b231c22040e386921464071439f86860bea1cdc2d108ee0bca1adc27504390cde2c485bd02ad0cd604380910cc90cce28885130fed0c9e30283270663)) (q (ReplayFast.packedGroup 6 0x32414d82990346065c21880830a0e150c45984bf0ba9020e39a80a90a2e0df41a4836506a202cc08c83e701360dac07e86170b2a020a08cc3450ee2104c1e183b50a8a126c251855909e611dc3fa409b868a1cd4054868d06fa0d2400783e70ab6248c1b586170c1e16642ed884d0456026c0d9881d075e13dc23c84710f46126c3fa82e30ff9026e39a868b0f0e1ef40a686f881070d1428b837d06920d94007835101660ac4041877108260f0c1da85450936026a064c0a90aee15f43f586d70d161e1c3de857b0a2e0df41a4800f02b604641f3892306d6084c30b860f0b32176c12f822b0192148c07e80ff0ffa0d6405d8155003a0b3a035c7350d1a196c32f860d0c0e19841f381190532068c0cb806b0ee10ebe242881c83bb1c4c1da840e8233098c13084cd018e1a342ae8523092e077410184e3023201b21c9c9490ea10d761ed890881ef14943f085770fbd003e0ad80af001e056c07b880a86b71614403418f84d209ac0c740f7915a003c0ad80f7101a0c4e2e686da85b3145422f852f0c461392166c4b90ee5003e00782a98a4e0bc2145c51b0b7500de2a6854b07a22552007c2cd006e149c154836505060b64189828505161604007428b86a21b0413a84e0801f09fc478854b07a20a2c007874d09521dda007c8f107a209fc2a5896304c2131c063800f07fa23442ae43138b061cb216cc2a90b02173435f83130796153413a82d886270a14141835b0e9a09d413085350a961254189435b8b9a076416cc2850d810aa629382830a361cd4142812f04ea098429a854d0a96237c24a820284a309f441f41d984ea020201bc2cd006e0d6a053c2510df611843fb40378a4e029c2c08036814f03dc16c403781ee201436c80f70e6e148c142875101520df41a4828304e6098401b81170552029a08bc1170465029e13984cd0d1e08cc42880a700260f9c0ec435b81ee20241a6c15b015d0b36166828506331494293872a86270a2414584c885fb1b641ed87ec859b0bf41668581025d0b3617e82cd0a4a16143ec42cd81ee0a0c29287e104ea14d42a5854d04c2125416642fd85fa14943ee42fd850603dc29287e10e8a09d42a685350a96237c254820c859b0f2c10642a586fa0d9417e85af11d5076619e83db0aba104426f81968233065c1ed877081ef15dc0ad811901ee04bc142815b015e149c39a404d8366013207bc57702b603dc08cc0af101503de15482a50af615f42bb815b02320c3a01ac3bf01ee00d208cc28302b603261398263018e0984064809701b6034c05787eb0cae1a3440182d7033601b43b8834906fa0f9c29382cd0e69033e02b8097123d020e1f38850806b020c067402791ce08c418c826304c200d4041811903b223cc1898027102d0c66139830f8db6146c36b42f1848608d4178873485af14943ef42cf8b4e162408880af11e509c613885a2859b02a4428427184e210c449a80cb1222025c35e42878db6149436640818a96153429a83af050d01360268080853b0b3c21a4287895210920fec48509f1074e00580050cb1059e19186a882b715ac071413d8d3a192a071c0210ade200c23286d704fe059c187409b83ca07b427d84850df100860e9829d0042059412680cb0116026409e821c8043147c0fe844b0a3a038c0598021059a00e404d81d30a420bc40fe82870aa615c418c835b0fca1f9c396884902b61c3a04dc3a901350b3627e81fd850e074c01080e3016601dc49d84c2831306241b182cd03f9026e23d807b85a20be4179807b013600ca0e9c28703a6113a14ec1d309f90a1e0e9856508e5074e16b802101c602cc04c8469009722ec1268076804300840258482813b0a7437c404b88ca00842b7834c8043147c025811501c6119402583b3013a0e4c14380b303a624e401085210a3a0d74097842b0ae21e6a215c5710fb21f9439687e7041e02a420b844905ba22cc2eb85d90bea185421d855506dd0d7613a835d0a99074e232804b07660c6404ec24d013a0e940e943b385ae147c02580e301660ecc49c84c285af1304232404b8a3e012a133c4b104cd012e23280e308560b5c025844388861bb216bc2d708fa24fc227c27f089d11f618c82d78aa611f441182d688fb130c29080990a3a143423e44c38ade132a215c46501c61414383850508561414200852101321474261850d8d9a1afc10386d28a0b130427ec57100961f2a260c04b0981132e02587d0863315c418c44c18b9a1b2a143c465050e130409744c38de20e941ea818089830a3429082750b9110d625a8434890715c43f5446588ca120a257c5a50bfe0cea241c565101111ce2b887ec88cb159402584650fa90e4e1c9879b07260e043cc44638152118a233c0990d79118e2e9860d08c50bc611a82f088cb026436c4463928e22ca227c5710d9d112e2b886f08887026435d442b8ae20264367439387260e143ec442380ae0b520e9c3d503a60602071c423012a038c191842381c621da1f6c453088e1e721c7c031005e10fa1afc5c30c750a7636b827f01120a7207cc0f90d11058e27e816286b7161c3f7431d8896108a18ac6190b19086610c850c836b0a040da42798a2613020c6c18d04f10c362258466860b0a0426542f191ba163a169c3d10a61088e1ea822282f3106c0bc42518966113a0bec46502e9058e282830481c7) (ReplayFast.packedGroup 6 0x1912102c2750a99067632c800901321992047c645011e196207bc43701ed036e06d819c826304c40ce41e983d20672100c37f033907de26c819c83c3148c0ce41df88d606720eec4dd033900e621b803882df10dc0b741db886e12220ecc51d0339074e07180ae801b00240064071929a01c40b941b98086166a0a2c1450541003616a8644801719840548402800b0034002800b0c920034002800b0c8a003404681d300120b520d2c013034906760ce86d2822f144c2308116815b02b41b940ff8a2603fa0cec19d011a1ac20cec767001202643e7419b894e12d40af4077847a114c16e8076832f15d43b6418f88be116c0b6c0370ed503461df80d082d31f4404786d4800f001c09c832082c707dc0ba4053882e053c0294155893625d20a6c539040903e625884c48183115c11040538a1e176c114404b8d8612a423740378ed225a401b87590902014c29b833100961484126851d0a3e02bc34f87630e3a1d8401c851b018200cc07bc07900c60d0c4ac40c181520fa43b4837707021d7c07b881880a700dc3ac83a90ebe0e843b083ab0ec60ec434f83750ed2148438e80a900a61d9406080f7869221fc307825f078a1db4413893e80a700dc3ac83a10ec20ec434f85210e3a0ea43af83ab0ec60dd428c80530c06183433080c187d2257a029c349078a1dec4b0876c806f0ddc02980c1006e0c9a060c05301821d94173876901ee11d449540f78ed203043b2847505ce03e2060c5210a3e1d84060838a80ef02a4306846303c209941b740538662014c28f876080a701dc3af80530eca148406040778ed20e9407b82490ed20e9407b871d0a3e1d84126807680a71da428f87610a421c74198805300ed0306198869f0e3a0304301860d05ca14743b340f9843603e2042c08511ba1b8a03bc6e30d3e01dc28e8759040e1d9a07bc8c501ed04be198869e825b038c3eb80090d71046612e81db033d045e1ca852e81ff0e5c47140fd8abe1db2074c0af0a3a148428f87670e3a1d8405480e881ef1b8c34f851d0a42147c03b87670ac61c72074c5e50ba61344228814f0b59039614285d081b70dfc09c81470579035e06b86e3048a1a7a06bc24304821a5a067c477073d02f607280bc81930e0c28980c7004502ee19784d507dd027615a82b706d902061078285025901ae00780090aee1f52026c4b509f501263658281060a03a42a5400f8a361b5c28d800e806f154c057402781321f42007c2ed0013003c026815b00121d4c136818f10190026007815b0db6056c007804d04d2009c2e687ef06b6252c47880090a95009e007815b009a203413780c8801f01340ad80b3001e08d411f824305e208c4013812f04da09ac14583150139009e14b806b004d003e026808100921a84007803704d221240ef88668103020402480370b061b3a040c00f009200dc026858104d2020436a4049801e00dc02682690a5603da00ec1830b79003e00780490db1003e293801d009a01243a88737041e00dc1c8800f055a14943f080a9019e04b2024c577006d007601b82e1009a012400e83db079a09a404b808901b602ec27a8012809300dc02b857704650076026852701fe013429280fd01ae00dc28a852d04d20d4405980970112007405d83e70a4a045c14c81a3032e012208bc5230a4a098c130855d01a606740cd81dd09c502ee05d823281ff16dc137873681fb1f84137870c81af002c002800d0d1e02ee137861e806f0d3436b80bb009a09a4295803701ad033e2ec85b5017102ee05d851b101102ee026851b0ac101360ad804d019e203405d858306261fba04dc51508be14bc326825f109a026a067c5770175032606787188177056c026834d10150126208840f06820ed200ec2a501520d241c8800f06d6214449186170c1e183407f8213042216642ed825f0c9602ec1158845056614bc00e858905d205b402440c7905e14ba026c2a9018e0134367834d0b061b5a026c0c70192013413f80f791e20f442c085350a96160c10084a90fd1039e144878d09521fca064c0c7009a056c05780c901af1fac2c28802819309fc28d8036818f056c02685cd061e149c02685cd1112056c02685cd0d7e0a1c2e681410c96174c007812d03b2083c360409b88be0b0c272885d06a9020e0dc87da809b056c057804c80d7069c138404d809a149c03586d9101209cc3e087370f161d442c1820f0a2a0e4400785250fc20d24054809a80d715dc28b800f02b61ef43c386d70e6a09cc13d812f0e2a14e4107857d05ae0d241be8923116617542ef825f04ae09640c883b901ce020a026c527001e02cc07b834906fa01ac3e0878b10121cdc28a80a905c2160c151804d0ea2083c04dc12d0baa17642e9825f0c2a192c469852f013605a4053c53d0a7e058a04dc4390a461ffa026c8090a2a0d9436c868f06920d4402682990346065c1a2809b0ee20d7420983c3079a24341da84db075e148c37d87ff08aa19ca04dc34507ce0fcc2ad836b0c1a192c2978445103a029c279404d8db21a3c1318261018e045c10e82530466036c06980d7033601b41a28683009a0ed2035c0f706fa0d24007815b0a2e15dc2be87bd0f0e1cd4035812f0a72083c49188b302d217542ef825f04b2095c1dc80e70922020e1a383c70c3501ae2bb857b100615f43f587350dae1a3428b800f00d6)))) (q (q (q (ReplayFast.packedGroup 6 0x192409a81b509ce00dc3b58253032e002c25e84ab0f11002e04480970c9204d413d80110342002c0d7801c802304d413d894f0361002e03384e7006e1dac02b81c303320694005801080a309ec028876100a6037406980b9062a0f0205cc0dd0a9a029a029c0510112025c324813504f6014c0da80a78eda065c3b58579006d014e13d808d062615343b6805309ce00dc3b582530abe149c3b740538ed21d8418a831304f614943b7856703f615340bd833c80a30c241188089012e192409a808d0d3e0d241be805305a601443b684b701471da402ac57303f6146c3b5405380b2023434f837d069208c43718089012e192408887550eca077c3b680530ed6065c230821b04ba0c4c32a82cb058616643ac805501f6041408580b9017e01b402081c7014501562b9855f0ed21dbc16b82b5067d014e04480970c92015c39d876503be1db429c8519069208c43718135011a1a7c13d88170e3a083c054805303b1014632483510b7a10cc22282bf00a2061c12e876a803f03a401b401d845a046a008c2b1020a0384068833e80170f8c0cb82a880070524046805d0112025c324813504f60d44001849b001600740088765003e127c0da876c803f09ec04480970c9204d44208769129e06c410c81c5037e015406f819300da0fec1e0401d8112025c324827b1095002e0a4808d00ba09ec04480970c921d8442583490006126c04681490d3e017413d8089012e1924065876b0722145402b873b0eaa0d4411882470e3a02a400887650016111420f8459088e16c4420803b0261002e02c820f06920e4428a867304ba086c20e864b0caa19342d4860d0b32097c00580a6802304d400885bd08660c2423f4003811a052434f805d04f6022404b864901961dac100876d0ae6000a008c27b12a6065400e85bd0306004200ec27b12a6065400e81b080071db413d80cb0ed61da4001855f0edd000e132876504f6015c39d853901961dac1c8816502221d5433781e104c2000c326821b0462212a001c4170a2a097c426848f0776085400f800284cb11e43cf4261888a111c3cf8764840302340a4805d03bf09ec04480970c9204d40dac1b50a990526046805d0112025c0048659026a077c0468009012e022432c813502b609ec1308201102e0522100c0af0401098600480cb0291080635a825310c215dc35b41df8d6e06d447841498aee1ad202ec69900121c0a02cc75b00ba1ef402c85770f8104ee325821a81b7091444e40b583be0a2c06d82d104020be4179813f028e025418b407f867a01fc19340598eb601640ad80b481b306242548548816b14943e2405d8eb6056c28d87c480b301643de8281015d016602c85830eb501663d680b50eb601640e987bc80b30cb419580590f521454004834906f61a941b486130c1a17d432585810f7204ec3c982d702920bdc19382230622041c130405980b2017202dc29500b60c9a02ec295064e16043dc854900b70b5c259818080b30a54144830306020bfc02e805b00b20dd414582970f261a94229824304de192c2c082210f72144c2a484b3106502d606c80b50f8a15ac3ad40d9816a0a043e240b58aa602d405787bc816b0ad415d82890f5a0cb419580b50f260984136826f0c96036427f850104c909be196832b04dd09b61bd838706850366196832b029218b4318884d0c2a1c141b487a90a120a2c14a880f0a920d8c06c87b284c30a242228455089a111c37487b901ce00140b5c2d709f50526144830306020bfc02e805b00b20cbc195852f04c2110420b814910661d6c12082430dd220e435240b58f5a02d430985f502761ee42c0875a816b0ca414484530f5a0e0c195826d0bde0bbc325832d02c20dbc19b85010d4a02d4110413b86520a242298383065609b42f782ef0c960c0c18082ff00ba016c02c832f04c209c422084ff1066088409d816b0dd10cde3d6832d06561c1419b426d865a18342f2826d02c10a263ad828903b21ef21a2c2950a990d0e3528337812a1ea2053c539014d01de1c280768373115c0dc402f805e0cda0c4c28b0311032622480c883770a540dd434188020f92111c41304450cfe2088222867b103c1114327881a088a190c415044504360868222820b04141114107820e088a18ac3f104450c4e1e6822286230f2c111430f8792088a185c39904450c161ce822285ef0eb411142ed8812088a174c40b04450b861a2822285af0cfc11142d5880e088a167c3f704450aee1fc8222856b0fcc11142b387ea088a158c33d04450ab61e9822285530f6c11142a587b2088a151c3d70445042608482228217042c11142a187ba088a14cc40504450a5e1d38222852b0f54111428b8746088a144c56b051107de0fb8896851307843e242878756088a140c0e30eb509c620b844904c109be30685e506d209b6284826084cb098449e836884c70e0c0b0426186560cbc21d4239847205d40208590829b083c0a640db8116036a111c2230ec5097628a883d0a5d088e367808d0d5a002404c87ca8313088c0c44259888e078212bc1a7061506ce19283bd0029001600281b2847f001415d4235800a0c42119c005052901f6002807c834700140d141a1800a0682078c00501e101b6002806c84430e0c2fe421b8a2a0e44297421385be23f2047c45505ed0036006808e8423149c327419d833a) (ReplayFast.packedGroup 6 0xc343b24117829e115411d821b0a5e140c199851310561f34319817b052a176c3ed8205110a177414785250ff1040611d8101022e160c3b24101872a053c22a823b0c9619542e985e50b32172c050843d0b5a0ae40e38441005a02a4052841902c2072408081ab05bd04062f6810100ad06ae2f2830d0b3219b43b241a98b02053c22a823b0eca0c340bd8567035106963f08525034906a63b085250edd05ee2f2864b0c66176c05483870452140c29740bf817e15dc3b240bf8a22055c11d8417061a031c2f283910c9602fc07041778a4a1d820b0c0c1003624da03dc47700f5055e34f815702a3054435b41578aee1a7a063c23b018d05462c181228257056c34f412382461e442a6412385421a52005c4a90972002a089c28b101d041e430805c81ef07940f684fb096e0172075c3df0a9103660048176819f004c0af80650579030e00486ae813b1e7c02e40678d5600243e440618a5a147c05780e30ec1003e007869680bf017c15282fc80bf24341508772809f0b5c193404585ae05ec06c403f829e174c2f288250b5a106400e402f8bd60142011c62b00b9006623b82f7127e0b5c2a484fb09e60c4415281d70f12041c26984db03ee088c0db8019041201b402782cf0071006623b806101ee0ffc0678371042e030a000c2dd0706105c289845f005e000409581bf0402235c0ef86210c5200fc00c82370bca173c0ab8023087616042df81cd0ad60aac31b81a9035a12341f7402f85ba0e0c20b851308be00bc100842703be18843148627046e090412185e50b9e17dc0fd8045004610ec2c081130b3a05442b582ab0356179c14f402f85ba0e0c20b851308be049c091805f005e184c30685ab0c96088411b824303f5017e16e83830b06105c289845f0c5a18c42f2884d0bee192c21082eb10fa08842c084a504860cec2998044805f048c09382dd0706105c289845f004610ec0e6802f10fa17c42fb884d0ca609e411085810ad608dc1f7835f02ad00be01182dd08be105c21d81cd0246049c1c185830a2600bc11b852f0c9a017c42684a1084100be16e843b039a0e3c1c18157005e170415b809d00a603ac0b0405f85ba0e0c20b851308be192c32686530c1a179442685f7071e10ec21082eb04f2129402f806702c203ac1b642018706144c15781de8177105c32585e5071e056c05d41bf8a26117c0df402f85ba10ec0e6838f02ae00bc2e0834f00a60db4075826283f7055c02285a10b81037608280dc82fb02643af40b9851602e2023c04702f9077e223894109ad01de03b864a818f115406381c788aa20920e2c2a10a91070e185836282af10ec21f81cd02ad06c615380da816b0b5c14580b500720e6a02ec1b101660174233870a83630cd434c4181879e06020d2c56701a220320d0c485009d06663b580e30a4e202a0cac2b506220cfa0a4c0e30c09013e02782f70291064e12a850704b506362b387a68307159c472880c820f0434083806c82cf0cfc19e82d70769058e13a873a827b02a40528051003a17ac10940418082058a09ac13f09a5032e42b860501961ae205dc2dd082e0b0c28c864b0c9a194c30685e5109a17dc21488d3004610ec171887d05d603ac0e6848b09d202ea088c25f109a24a207dc2950a9103a6229822105ba04f2070c195011e069206ec10b00d901ae1e888f0809301ac024408f82ce1d7c0cc87d7011e003a064c4b30285023e3af80490aee1f54035c4b301c101260c987d3009201ac2af81e10fad01ae3af81930fa61f5408884e702690126024870b00d61d7c19186a903261f4c12287cd024e144c0d087d70a4a1f241c3808f0389020618882a50cf501ae3af81930fa6160c0d883230d521bb40c987d3048601ac07d811101921e5c3e684470a26139c16b80e901ba05ac2a38275056a0c9c0c18743060a14bc3e4864b0ba602040e240fb83621bb419186a901921e5c0c987d30f9a111c289811109ce012438581e5000a1d7c121806b031a03ec2c180dd04ea1d0c0e1852f0caa165414981c58a4e1ca20e1c387020714943e440fb81f6040c16b82bb03760cfa0c6c6cb04d606343a141b583a21262064c0c90ebd04d6477858301b9032606487c902b604d20d0c1930ad61f4a064c0c903320682064c0c9036306643eb40c98f9a064c3e9872901921bb428981b10442192c03b86a9036a1d7a0dfc12b058e109a0dac57704961f520d8c72903261f4c11b875e819308ec0a780c8832714b40c9411182221d7a0d7c487050e14da088c111034b1f442c0875e8223074c3e94049822201243ea41a18a4e1f5a0ccc15b0ebd044608881958fa6064e28d875f01c61f5a0c3c305064d00d6211803483070dd41c3822f072a1f2416b817b862a0c9a0b5c4b908d903763e8854b0a9a14d425480dc82930b5c17d41358a4a1f5a098c14f008606e406086e5024a079c0f7801c822315dc3af40e9890a05aa070c8ef0a95037e18882a500150376188867a81a7157c068c5770edd032e004876e817f02640a040b9861e203a010c2530dc614b4010405980b208e2051c0590bf5019e02c84ae80bf01641a5405780b2164a029c05900bd014602c8590803b016443140118ace1da2005c15b0f11000e0448097011a017413d81490c9204d4001821d04f6022404b8649026a06d43b680510146023413d8089012e)) (q (ReplayFast.packedGroup 6 0x37a00dc0150ede1d4c00d87f90a2616042bb8807101a008c0a1401b802a1d4c3b785810aee201c064880c802b08ec1078015110a175c2fa81c7041e08ec00a88850ba6192c2eb8597002e053c22a84170036159c2b5855f0ed21d943b6838b022e214c3ac401b882e005c3fc876f01a216044068807026e226a00ac28510d9001e00385810ec2053c22a80330476010400d8175000e00bc0158581002e00540598755006201740a583770ebe14541bd803f018e14bc285864b0ca2174c3178229015616242cf804700e605542754041829e115411d85c50202174c2f2844106ce16b2017c0070b0200bc3b64033800e1604017801703e21db402e803184fa20542a6831101f100be2b98007800e00bc01880150aee1d9404a8032806300541f5802f000e005c00a804105ee00c2020c23b08aa053c288803f103500c60178039002e0b5c23b80b505e60afc047845504760dec1a4825c805f001c00cc5770ec1001e00388050eda1f8401c8017002a053c22a823b005e1f5428a837b007e040406387a5082e0bdc16b87f708ee03dc0ae82fa800f005400387dd0ed205a422a823b0a2a0dec29780c70c96142c20b85d30fe6221407282830e9a09d44b18205028602c40d94007800e00c400c8417018e15ac00a876106f60c7a00cc14f08aa08ec020815b00321d8401f87588033005c2598019002901060ad87648063005c22a823b0a061454289882b01c218cc14a85db113622141468764800f005c00387e30062005c0a78455047600fc3d3802301f61f5c019837b0ff2040408b4023893612cc25d80230ff100c628a851301c21fe425980fa800f005401880070082145418f404189760174259849b002e00540a78455047600fc315879d01ce0bdc016c311056a013a003c01701f600cc003802c807f0b7418d8220800f005c44d8311054a0f0c2a580fb029e115411d80e10a2a0d241bd81010a5e045c325864d0bca097c220835305ba0afc2198007006a051c2fc402d802e03ec22a823b0f9a14541bd852f0c96174c2f2843d050600b43b280e50e9100ce2898417018e0dec0704031802a005c01887c90a2a00cc0e286cc806b136c24c80c904a2001c0cf811903a2157416a84f08067126c25984bb00461f6a018c29701f6016c25484b9056a083200bc01707120c7c00a402f812a005200bc583002e15d4413876c802f00bc00b864b0bca0c34326825f002a15d43b680310a9e0f0c183813908660afc04a83550ebd00c62bf886e805f005c32585e5061a117400a402d84ea081429a854b11be131c13b401788aa08ec29785830a2a0e2a00ac4550476055c00b8015005a00c42c18376805b08ec32585e5029e11542e985ad02ae0ae400b8015072a110432a80a1038e106421e857f0069005e0a78455047602a41c3817b0b5a20ac1644015808a055c22a823b02ca00bc2888573002a034c10d85770a5e1d7c00b85250071005e1ba85250a5201ec3ee401582ae00bc2b98045029e115411d81650c9619542e985e50b9602842d682b9038e110421e802d014a106416d8161039200d41ba8397016e0b7c0b985e90bda04742c48057002e0494037805d006600fc02082d103e60052020c5290a4a157c340401585a202e403d8145002900fe1c88375045e1f4416b847705f500d611d8455029e172c0168161039202942cc803505be17a42f6858900ae00f448e40358392029401685cb0b32115411d8131007e06c401a403f80ea036a01ac05303f100be0ab802f072200d4022803f01c20a5402081130a51010614a817f0a4a159c340403f834a00d2017c03509ce00bc3f08525030500be11d845502ae053c080804109ce01140b2852d009200c432585e5005e0ae417380c10372076c0f5811d0d12005c01f403184360382017c23b08aa053c02085d30bca028415c81c7088216b420c803102c20b7c05281eb005d012614a804902261e64292818c8093053c11d80c103ea0dda01ac0450836055c11d8165043e14b4024810102f202fc17381b902de047401a829511361f740ed830b085e039c18a80ad118100d60228179017e0b9c1a88455029e055c024810104761e2c3f08525061620340d48503105618cc2ed888504520484141809f02621774119805d006a21ca0d4c525101a08ec22a852f0c96174c2f2843d051a1db20bcc15702f21f54004876c82f3055c0228049035205e444d81ab0a2a03820d5c3c308aa08ec29780c70c9a142412f835701c105e6080804502ae053c22a823b02ca14b43e887a10f06076c10d81b90c9604742e985e50b5a10bc0988178835301140808157029e115411d8117024f1f440048768822f12cc23b82d709e613bc27d410188aa08ec2e285970bca1944415852e80930e5c1c880bf0fa201243ea40bf82020a5444d80be82031e943f0880508ee0b4405c817f111e0ab448640bf8fba05fc3d0404582ae115411d81ab0c96086c070823b08aa06ac32580bf02ae06a4080821b022e0dd41cb8387008a144c31081270fba1f8407d849b0976008a093c127100a06b415186d8835b0e5c3d282d706ea0c9c159880d0ad61db2093c4170a26115414a81c3057e135c2108127093622a402e40458fe61fdc3e6879d0fb60a5402241ab82ae053c22a823b043e174c2f2843d0b5a0c3405487db0356149424e41ab8bca) (ReplayFast.packedGroup 6 0x13e1398022808f0acc06540338046011c0468032808f02643e6402d8626008a014c3d10045009e02880e0802f01043b6400d862a061a005c2d709f1000603580010196002c044400180021524047800d0a82017a006c00106221522000c001011e12e4013807b001a019c3c482b500b6013c193807f0ebe1d6419c801700b1009e25c80010092255415a831100b6013c193807f00b21f4c3d1833909da149c0d1802906f2018a006c4b909660004047807b001a090411b802d004e0ad4188818101260c9c02c820501c20ce42938062804f004c0af8065042100360f0807b008e111c2898027097212cc24d8001011e0c74297864d109a00b4040801302be01940e0800d05c61992040c2b5030203841718092805b023c016801302be019401588f9057a068203dc4b90002023c03d808300b6013c18880810026057c032837b12a1020e15982b5041a0dec0c4867a80f712e4047807b05660ad41068383038101ee000805b01260e0c1c68102808f12e42598001011e09dc15a831100b6013c193807f00b21f343ce8339002f149c0d180628003023c02484e7002e0acc15a82991136011c25c8027037a083401582f7052e07040b5800103c1011e00b82990a91005e1ba804706720ac417082d705da149c00b8297012601640d180e100c70a0c44d81e1011e01242ac85490a9a00a424d802704d20b7403187f50e5e1a143bf87490eca083c28a845305ba00041db83c1018a08dc110864b0ca6174c0ea85f7044e08940c982eb0156054c0c882c50582028a031c4170892146416188be8003080c000827680b315742768548802f011c17682b105d2023c2a0804909ce018c26785250aba059c02c83c10056005a031c123008e0bb444d81e105ae0124031876b0eca1c743ac84170a2608f4074817680c7149402382b1011e00ac17682e90092059c07d88c109da157402cc0f5068a23c402c4047811e150403d80470aba137c03c405984ea022c0664047811e0164031804700ce01e419f404780b2023c2a080470012048c086807b867e065402f404780b2023c0238297021a020419f4047811e01ec02380e080f70164031808f097200ac0ca807981ba008a02cc08f00b203841a2829501f60a5c19f84b901de043c06a817d118200aa02cc08f0a820164188805e80b301e4004812300b20cfa03cc08f00ce0cfc464854d0f120f0406a802280cf0c441528788807f00fc3ac400185860002014c52500521e640418760805314941a882d700f612a444c81e909ee11dc01c81b501220aec078806d0ec201e403382f7064200a417a40918a4a157403e809f044501ee292807b0122013c04fc76105ee019a048c525056a024204bc0670ec1024603d88c90419023e2548089810e1522041c0490a4a1f7c0f08319046e214c326884d0106021e15080228107226c041854880f70c44152820c806307b4018876880ef038c3b5406f80de1b8a039c0730dc501d604b802280430224011400f8a5a092401086e3001e032a039c1d30df101c601a80d680df0024221406b80d6008a02ec1e101950166084802280af0a8c011405384fe008a028c099004500d604680238d86015c36180510dae160c02886d700ba1b4428980590d8600d436585770b021b6436a81bb0a92149403786cd056a016c14b828b0d2a1b1c121802300a501be2a484a905990176361803500a21b5c2bb85830b021b6436a81bb1135016602c86c2806b014436b888b006a078202cc15b03c21b6a02bc15b0db500d636180510dae160c36180510dae222401a849b00a21b5c3618059046e0504326884d02b61b6c02b86d900121a5427384a90972240c3b982e306220ad436382f7009d00d602b86d900ba1b0c1a8815b0db6014436b8059046e050400486950a96152418882a50ee6160436a80350a4a1b44366803904b20dec05d81a10d8d017602b86c300a21b5c02c82370282192c2e986bb01ca1b0436c8275040a152c29a831100be12a4058826680b31b0c0ad80530db5015e02888830dad014e29386be80a314b428d86db01c61b0a026c2b100990126273852d0a3600dc07186db09ce00dc28d80490a5a026409640498a3614b42738149006d011e21680eb0055010635b80090fa900fe35180090f2d00ae009803e80530d84014874a8007010407080030d860104070800900061a5401580470afa1b62023c0870122093c020802b0c32041c29a854d046a0d02022c71d0e52002434d404380661f32020c34d06ed00fe032815f033900ae28d802a807b0024070403381861d92015c34d0ede00dc01584e703c61db200ac377002a1d7a015c6190a9a037c015854a8063069c480402f834e22ba015c4b100b9009e25d805c803b049c1054007848a053c22a821b0c96174c05086550b9616642f2860d000e0e4428a8027003a05cc03881cb007a04f40948229125e00aa00ec14f0142049408f85890bd200742a8822b087e02a416f401d823e053c05081250b12073c0158229014a00740f780588057073c2f085e90012142c107843f05be19842ab80ed0521009e0a78043037204c406086e5024a04a40f781e70b1602f4028401b8daa023400d86b2804701dc110401b8ed2002401340178eda06f407d401580061b0a003c0070a4a005c00a801b0ace15ac2af87690e761db40b18205095a))) (q (q (ReplayFast.packedGroup 5 0x121416b8223064e008c01680051129010601c804101061db2020c0ff0c9a097c251807e801700e42228447031e022c00587588007000c020807100e5010600180710072000c01a80af0b71000e01a800300de1a5a001c003006a017c0204003800601143b64003806a00cc02080030d3e014425180e107220c7402e4041806a00e4013c045004e01440204027806a0194058802680cb00e401383510af60072030c1230d6d000e01a8003002a017e01383510012048c2bb801680af01d40ce4003806a009c01c800900061ad2022c0870087014c2a64039801e1daa012c093067d00060008256803315a402e401382660612000c001002600640ad876c8033004c2af80ac8027017c044802d015a000400980190fc1004e0098069004a0174056845500c9009602e806105ae13e405680a5064a00e402182f700ae0092021c00106660b5c05980a301260264042807d0122088c1ba828b01c2010c00b80450692105c223852f0c9605341c940b38df615dc3714069888a019605680a50786015c33980e08027018416b8325094e11dc0cd80cf0026019411f82f305ee00aa030c069094e0c940168001121a02b403484a7064a0182034c06900ae1f3405980ad014a0f0c04486730fb502ce05980ac80d302b403480b387da0172034c0ad014a015c05980890f3201a43cb40b3800202b402b833301660e3407040b3815a0294297864d01660b0c07040b389360f0c08880e0815b015c02487d3006a02c202fc0ad064a124c016806100bd02c602484e700b200243b540ad864a124c024802d040502960528049006a02ae031869f0d3608dc35a40a9805a00aa052c0490332000405280a90abe0212054c5bb0ed900ae0158788814b025407080490332000404280f301f901862bb8788804b0bcc01282fa8077002401340378ed200043b640318ed2000407e400f8716003c0ec401f80ea062a007c0af01520184198801f0dc6003c0d7401f806e11440018049006202bc2688061050e04bc290871d00c6053c390876508f619a400f85c50c7a05c40ba811d007610bc41482fa80c31d640978003006e148438e80a50eca128417186210c1a0b9403040a5822a1b8c29080a4815315b401b40a58eb204bc38e820700c1028e00281fc80db023c0364023820a008a050c10b0045027e154802281370f8401140998aba032a049c2bb0195024614d80ca811f137c065408d89b6032a045c1dd0195022629280ca810b149c0654083871a026a040c04902cd01fe1c682d880f711e409a406b88ee0a72007c24d001d019e024895480c70bc438e8085047a1daa02dc2b50195016635a80490d65) (ReplayFast.packedGroup 4 0x144070869f001e1dac00d802d0012000401f88530c96183404280890e3a0b9404b4001800a0004054400580220b5c00284fb006613e4014802b011e016c00680790101002e007876b0016065a002c1ff000a01e401240118256006401d80110039004e00b804f02b2004c017811a8033139c00e815b006215a400e400383b2017403b8019008a000a00bc017003d000e02e80510abe000a00cc01900a21f4c06c876a8037008400d400180d60002019c04d000100b603d80008053129c0004023813a0002010c4790001002609f8001801200042b38001003b038c01c40098036000402480770abe0024000815b006d002600485690001002600080e302d900060048001003a00842bf803b0015008601c803b003b04bc00085830012008402980430a9600a404d80670039008609785850001005e01080568017209c3b480430096152a004c0090076002a004c00910ea0254004400b814e0002004c001014e15f4001c035002d00060288001006a038400480610aee0024030857b00b100060428051008a00cc0018015006a1a7c00780ab0e3a038402087590eda011c3b080550ed2121416b800b0002020401180a100da028a000c015005a027c0008789011a13ca005c03907ce024c33080050c1a002c09d40478072011c18285730ed2)) (q (ReplayFast.packedGroup 2 0xc01380010006014401e858500b1000e0288003000200f40a840038aee0006001800f0ed6000402285730ed9000e007876b0afe000634f800f0ed61da4000823101ae018c00d8009043a00b400980228003000c008800f0ed60144070869f002a19bc3aa80010dc6001c042871c8003000c3b480110016) (ReplayFast.packedGroup 0 0x350002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478461 : (runProg 6 (evenMask 217) (s2478461,get4 s2478461 0) p2478461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  intro h14 h64 h74 h90 h96 h122 h123
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4161,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1220,Z2435,Z3696⟩,⟨Z386,Z1546,Z2690,Z3924⟩,⟨Z776,(R u37 Z1879 37),(R u57 Z2917 57),Z4001⟩,⟨Z1008,Z2230,(R u64 Z3282 64),Z4092⟩⟩,⟨⟨(R u74 (R u65 Z63 65) 74),Z1343,Z2562,Z3775⟩,⟨Z496,(R Z1602 u96 96),Z2766,Z3947⟩,⟨Z868,(R u101 Z1936 101),(R u123 (R u121 Z3029 121) 123),Z4037⟩,⟨(R Z1072 u69 69),Z2257,Z3357,Z4110⟩⟩,⟨⟨Z158,Z1412,(R Z2619 u59 59),Z3830⟩,⟨Z589,Z1723,Z2797,(R Z3964 u14 14)⟩,⟨Z906,Z2055,Z3158,Z4055⟩,⟨Z1126,(R (R Z2325 u105 105) u125 125),Z3505,Z4128⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1495 u89 89) u125 125),Z2662,Z3881⟩,⟨Z702,Z1799,Z2843,Z3983⟩,⟨Z968,(R u74 Z2161 74),(R u64 Z3266 64),(R Z4071 u96 96)⟩,⟨(R u71 Z1174 71),Z2374,Z3608,Z4145⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4165,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1229 u96 96),Z2472,Z3712⟩,⟨(R u90 (R u74 Z472 74) 90),Z1558,Z2698,Z3932⟩,⟨Z797,(R u101 Z1891 101),(R u57 Z2926 57),Z4007⟩,⟨Z1020,Z2235,Z3319,Z4098⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),(R Z1365 u59 59),Z2567,Z3783⟩,⟨Z503,(R u64 Z1616 64),Z2781,Z3951⟩,⟨Z880,(R u37 (R u7 Z1962 7) 37),(R u123 (R u121 Z3039 121) 123),Z4041⟩,⟨Z1097,Z2263,Z3385,Z4114⟩⟩,⟨⟨Z164,(R u90 Z1424 90),Z2650,Z3854⟩,⟨Z631,Z1729,Z2802,(R Z3970 u14 14)⟩,⟨Z917,(R u57 Z2067 57),(R (R (R Z3205 u122 122) u125 125) u128 128),Z4059⟩,⟨(R u7 Z1137 7),Z2356,Z3512,Z4132⟩⟩,⟨⟨(R u71 Z331 71),Z1500,Z2674,Z3902⟩,⟨(R u7 Z722 7),Z1834,Z2862,Z3988⟩,⟨Z973,(R Z2191 u59 59),(R u64 Z3270 64),(R Z4075 u96 96)⟩,⟨Z1187,Z2388,Z3644,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1250 57),(R Z2485 u128 128),Z3719⟩,⟨(R u90 (R u74 Z480 74) 90),Z1577,(R u37 Z2719 37),Z3937⟩,⟨Z811,(R u101 Z1898 101),(R u57 Z2947 57),Z4011⟩,⟨Z1032,Z2239,Z3325,Z4102⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1394,(R (R Z2591 u113 113) u122 122),Z3791⟩,⟨Z543,Z1627,Z2788,Z3955⟩,⟨Z891,(R u101 (R u71 Z1988 71) 101),(R u123 Z3086 123),Z4045⟩,⟨Z1106,Z2269,Z3433,Z4119⟩⟩,⟨⟨Z188,Z1440,Z2654,Z3862⟩,⟨(R Z651 u69 69),Z1752,Z2811,(R Z3974 u14 14)⟩,⟨Z930,Z2117,(R (R Z3210 u122 122) u128 128),Z4063⟩,⟨(R u71 Z1158 71),Z2365,Z3550,Z4136⟩⟩,⟨⟨(R u7 Z340 7),(R u90 Z1531 90),Z2680,(R Z3910 u96 96)⟩,⟨(R u71 Z740 71),Z1859,Z2892,Z3992⟩,⟨Z992,Z2214,(R u64 Z3274 64),Z4079⟩,⟨Z1195,Z2409,Z3653,Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u90 (R u74 Z1326 74) 90),(R u57 Z2503 57),Z3746⟩,⟨(R u90 (R u74 Z485 74) 90),Z1594,(R (R Z2748 u113 113) u125 125),Z3941⟩,⟨(R u65 Z849 65),(R u37 Z1910 37),(R u57 Z2954 57),Z4016⟩,⟨Z1056,Z2250,Z3339,Z4106⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1402,Z2597,Z3824⟩,⟨(R Z569 u10 10),(R u37 (R u1 Z1678 1) 37),Z2793,Z3959⟩,⟨(R u90 Z899 90),Z2011,(R u57 Z3112 57),Z4049⟩,⟨Z1117,(R u37 Z2291 37),Z3488,Z4124⟩⟩,⟨⟨(R u7 Z306 7),Z1470,Z2658,Z3868⟩,⟨(R u74 Z684 74),Z1763,Z2833,(R Z3978 u14 14)⟩,⟨Z945,(R Z2141 u10 10),(R u123 Z3255 123),(R Z4067 u96 96)⟩,⟨(R u71 Z1167 71),Z2369,Z3578,Z4140⟩⟩,⟨⟨(R u71 Z366 71),Z1536,Z2686,Z3918⟩,⟨Z754,Z1868,(R Z2910 u128 128),Z3996⟩,⟨Z997,Z2225,(R u64 Z3278 64),Z4086⟩,⟨Z1206,Z2418,Z3663,Z4157⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4162,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1221,Z2439,Z3707⟩,⟨(R u74 (R u65 Z418 65) 74),Z1553,Z2691,Z3926⟩,⟨Z777,(R u37 Z1880 37),(R u57 Z2918 57),(R Z4002 u96 96)⟩,⟨Z1014,Z2231,(R u64 Z3283 64),Z4095⟩⟩,⟨⟨(R u65 Z64 65),Z1349,Z2563,Z3776⟩,⟨Z497,(R Z1604 u96 96),Z2771,Z3948⟩,⟨Z871,(R u101 Z1937 101),(R u123 (R u121 Z3036 121) 123),Z4038⟩,⟨(R Z1073 u69 69),Z2260,Z3359,Z4111⟩⟩,⟨⟨Z161,Z1413,(R Z2643 u113 113),Z3833⟩,⟨Z597,Z1726,Z2798,(R (R Z3965 u14 14) u96 96)⟩,⟨(R u90 Z907 90),Z2056,(R u64 Z3161 64),Z4056⟩,⟨Z1127,Z2329,Z3506,Z4129⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1496 u89 89) u125 125),Z2663,Z3896⟩,⟨Z705,Z1814,Z2855,(R Z3984 u96 96)⟩,⟨Z969,(R (R Z2164 u105 105) u122 122),(R u64 Z3267 64),(R Z4072 u96 96)⟩,⟨(R u71 Z1175 71),Z2375,Z3613,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4166,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1232 u96 96),Z2479,Z3715⟩,⟨(R u90 (R u74 Z476 74) 90),Z1559,(R u37 Z2703 37),Z3933⟩,⟨Z799,(R u101 Z1892 101),(R u57 Z2927 57),Z4008⟩,⟨Z1021,Z2236,Z3321,Z4099⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1366 u59 59),Z2579,Z3784⟩,⟨Z509,(R u64 Z1619 64),Z2783,Z3952⟩,⟨Z883,(R u37 (R u7 Z1971 7) 37),(R u123 (R u121 Z3041 121) 123),Z4042⟩,⟨Z1098,Z2266,Z3388,Z4115⟩⟩,⟨⟨Z185,(R u90 Z1434 90),Z2651,Z3858⟩,⟨Z635,Z1732,Z2804,(R Z3971 u14 14)⟩,⟨Z919,(R u57 Z2074 57),(R (R (R Z3206 u122 122) u125 125) u128 128),Z4060⟩,⟨(R u7 Z1139 7),Z2358,Z3515,Z4133⟩⟩,⟨⟨(R u71 Z332 71),Z1502,Z2676,Z3906⟩,⟨(R u7 Z723 7),Z1839,Z2882,Z3989⟩,⟨Z978,(R Z2193 u59 59),(R u64 Z3271 64),(R Z4076 u96 96)⟩,⟨Z1189,Z2394,Z3645,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z1251 57),(R Z2486 u128 128),Z3721⟩,⟨(R u74 Z481 74),Z1590,(R u101 Z2729 101),Z3938⟩,⟨(R u1 Z823 1),(R u101 Z1899 101),(R u57 Z2948 57),Z4013⟩,⟨Z1050,Z2241,Z3328,Z4103⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1399,(R (R Z2592 u113 113) u122 122),Z3792⟩,⟨Z546,(R u37 (R u1 Z1666 1) 37),Z2790,Z3956⟩,⟨(R u90 Z892 90),(R u101 (R u71 Z1997 71) 101),(R u123 Z3087 123),Z4046⟩,⟨Z1109,Z2271,Z3436,Z4120⟩⟩,⟨⟨Z189,(R Z1445 u96 96),Z2655,Z3863⟩,⟨(R u74 Z679 74),Z1754,Z2817,(R Z3975 u14 14)⟩,⟨Z932,Z2138,Z3211,Z4064⟩,⟨(R u71 Z1161 71),Z2366,Z3572,Z4137⟩⟩,⟨⟨(R u7 Z341 7),(R u90 Z1532 90),Z2681,Z3914⟩,⟨(R u71 Z742 71),Z1865,(R Z2906 u128 128),Z3993⟩,⟨Z994,(R Z2218 u105 105),(R u64 Z3275 64),Z4080⟩,⟨Z1199,Z2411,Z3654,Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u90 (R u74 Z1328 74) 90),Z2541,Z3752⟩,⟨(R u90 (R u74 Z486 74) 90),Z1595,Z2753,Z3943⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1932 101),(R u123 (R u121 Z3026 121) 123),Z4034⟩,⟨Z1060,Z2251,Z3341,Z4107⟩⟩,⟨⟨Z141,Z1403,(R Z2615 u59 59),Z3825⟩,⟨(R Z570 u10 10),(R u101 (R u65 Z1692 65) 101),Z2794,(R Z3960 u14 14)⟩,⟨(R u90 Z901 90),Z2035,(R u57 Z3118 57),(R Z4050 u96 96)⟩,⟨Z1121,(R u101 Z2304 101),Z3495,Z4125⟩⟩,⟨⟨(R u7 Z315 7),Z1471,Z2659,Z3873⟩,⟨(R u74 Z685 74),Z1765,Z2834,(R Z3979 u14 14)⟩,⟨Z947,(R Z2143 u10 10),Z3257,(R Z4068 u96 96)⟩,⟨(R u71 Z1169 71),Z2370,Z3579,Z4141⟩⟩,⟨⟨(R u71 Z367 71),(R u90 Z1543 90),Z2687,Z3920⟩,⟨Z758,Z1869,(R Z2911 u128 128),Z3997⟩,⟨Z1000,Z2226,(R u64 Z3279 64),Z4088⟩,⟨Z1209,Z2421,Z3665,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4163,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1224,Z2462,Z3708⟩,⟨(R u65 Z424 65),Z1554,Z2692,Z3927⟩,⟨Z788,(R u37 (R Z1888 u5 5) 37),(R u57 Z2924 57),Z4004⟩,⟨Z1018,Z2232,(R u64 Z3284 64),Z4096⟩⟩,⟨⟨(R u65 Z65 65),(R Z1363 u59 59),Z2564,Z3780⟩,⟨Z499,(R u64 Z1613 64),Z2772,Z3949⟩,⟨Z876,(R u101 Z1939 101),(R u123 (R u121 Z3037 121) 123),Z4039⟩,⟨(R Z1075 u69 69),Z2261,Z3382,Z4112⟩⟩,⟨⟨Z162,Z1414,Z2647,Z3835⟩,⟨Z599,Z1727,Z2799,(R Z3967 u14 14)⟩,⟨(R u90 Z908 90),Z2057,Z3183,Z4057⟩,⟨Z1128,Z2341,Z3508,Z4130⟩⟩,⟨⟨(R u71 Z322 71),(R Z1497 u125 125),Z2665,(R Z3898 u14 14)⟩,⟨(R u7 Z713 7),Z1817,Z2858,Z3986⟩,⟨Z970,Z2170,(R u64 Z3268 64),(R Z4073 u96 96)⟩,⟨Z1182,Z2377,Z3619,Z4147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4167,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1233 u96 96),(R Z2482 u128 128),Z3716⟩,⟨(R u90 (R u74 Z478 74) 90),Z1560,(R u37 Z2710 37),Z3934⟩,⟨Z802,(R u101 Z1895 101),(R u57 Z2928 57),Z4009⟩,⟨Z1022,Z2237,Z3322,Z4100⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u123 Z1376 123),(R (R Z2588 u113 113) u122 122),Z3786⟩,⟨Z540,(R u64 Z1622 64),Z2784,Z3953⟩,⟨(R Z885 u26 26),(R u37 (R u7 Z1973 7) 37),Z3052,Z4043⟩,⟨Z1102,Z2267,Z3390,Z4116⟩⟩,⟨⟨Z186,(R u90 Z1435 90),Z2652,Z3859⟩,⟨(R Z646 u69 69),Z1749,Z2805,(R Z3972 u14 14)⟩,⟨Z922,(R u57 Z2076 57),(R (R (R Z3207 u122 122) u125 125) u128 128),Z4061⟩,⟨(R u7 Z1148 7),Z2359,Z3530,Z4134⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1504,Z2678,Z3908⟩,⟨(R u7 Z725 7),Z1842,Z2888,Z3990⟩,⟨Z980,(R Z2194 u59 59),(R u64 Z3272 64),(R Z4077 u96 96)⟩,⟨Z1193,Z2401,Z3651,Z4151⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z1254 57),(R Z2487 u128 128),Z3722⟩,⟨(R u90 (R u74 Z482 74) 90),Z1591,(R u101 Z2736 101),(R Z3939 u14 14)⟩,⟨(R u65 Z840 65),(R u101 (R Z1904 u69 69) 101),(R u57 Z2949 57),Z4014⟩,⟨Z1051,Z2242,Z3331,Z4104⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1400,(R Z2593 u122 122),Z3818⟩,⟨Z554,(R u37 (R u1 Z1672 1) 37),Z2791,Z3957⟩,⟨(R u90 Z895 90),(R u101 (R u71 Z1999 71) 101),(R u123 Z3088 123),Z4047⟩,⟨Z1111,Z2273,Z3437,Z4121⟩⟩,⟨⟨Z287,Z1468,Z2656,Z3864⟩,⟨Z681,Z1760,Z2824,(R Z3976 u14 14)⟩,⟨Z935,(R Z2139 u10 10),(R u64 Z3219 64),(R Z4065 u96 96)⟩,⟨(R u71 Z1163 71),Z2367,Z3574,Z4138⟩⟩,⟨⟨(R u7 Z342 7),(R u90 Z1533 90),Z2684,Z3915⟩,⟨(R u71 Z745 71),Z1866,(R Z2907 u128 128),Z3994⟩,⟨Z995,Z2223,(R u64 Z3276 64),Z4082⟩,⟨Z1200,Z2414,Z3656,Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u90 (R Z1336 u89 89) 90) u122 122),Z2547,Z3756⟩,⟨(R u74 Z488 74),(R Z1600 u96 96),Z2760,Z3944⟩,⟨Z864,(R u101 Z1933 101),(R u123 (R u121 Z3027 121) 123),(R Z4035 u96 96)⟩,⟨Z1067,Z2254,Z3351,Z4108⟩⟩,⟨⟨Z155,Z1404,(R Z2616 u59 59),Z3826⟩,⟨Z571,(R u101 (R u65 Z1698 65) 101),Z2795,(R Z3961 u14 14)⟩,⟨(R u90 Z904 90),Z2051,(R u57 Z3123 57),Z4052⟩,⟨Z1123,(R u101 Z2311 101),Z3500,Z4126⟩⟩,⟨⟨(R u7 Z316 7),Z1475,Z2660,Z3875⟩,⟨(R u74 Z691 74),Z1773,Z2837,Z3980⟩,⟨Z958,(R u74 Z2156 74),(R (R Z3261 u125 125) u128 128),(R Z4069 u96 96)⟩,⟨(R u71 Z1171 71),Z2371,Z3589,Z4143⟩⟩,⟨⟨(R u71 Z368 71),(R u90 Z1544 90),Z2688,Z3922⟩,⟨Z764,Z1870,(R u57 Z2915 57),Z3998⟩,⟨Z1001,Z2227,(R u64 Z3280 64),Z4090⟩,⟨Z1212,Z2430,Z3666,Z4159⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4164,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1227,Z2463,Z3710⟩,⟨(R u90 (R u74 Z469 74) 90),Z1557,Z2693,Z3928⟩,⟨Z791,(R u101 Z1889 101),(R u57 Z2925 57),Z4005⟩,⟨Z1019,Z2233,Z3317,Z4097⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),(R Z1364 u59 59),Z2565,Z3782⟩,⟨Z500,Z1614,Z2780,Z3950⟩,⟨Z877,Z1958,(R u123 (R u121 Z3038 121) 123),Z4040⟩,⟨Z1076,Z2262,Z3384,Z4113⟩⟩,⟨⟨Z163,(R u90 Z1422 90),Z2649,Z3841⟩,⟨Z628,Z1728,Z2801,(R Z3968 u14 14)⟩,⟨(R u90 Z910 90),Z2059,Z3204,Z4058⟩,⟨Z1129,(R Z2353 u14 14),Z3509,Z4131⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1498 u89 89) u125 125),Z2666,Z3900⟩,⟨(R u7 Z720 7),Z1818,Z2859,Z3987⟩,⟨Z972,Z2179,(R u64 Z3269 64),(R Z4074 u96 96)⟩,⟨Z1183,Z2382,Z3620,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1248 57),(R Z2484 u128 128),Z3718⟩,⟨(R u74 Z479 74),Z1566,(R u37 Z2712 37),Z3936⟩,⟨(R Z805 u96 96),(R u101 Z1896 101),(R (R u57 Z2929 57) u59 59),Z4010⟩,⟨Z1023,Z2238,Z3324,Z4101⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1388 u89 89),(R (R Z2589 u113 113) u122 122),Z3789⟩,⟨Z541,(R u64 Z1624 64),Z2786,Z3954⟩,⟨(R Z889 u26 26),(R u37 (R u7 Z1974 7) 37),(R Z3076 u59 59),Z4044⟩,⟨Z1105,Z2268,Z3432,Z4117⟩⟩,⟨⟨Z187,(R u90 Z1436 90),Z2653,Z3861⟩,⟨(R Z647 u69 69),Z1750,Z2806,(R Z3973 u14 14)⟩,⟨Z926,(R u57 Z2080 57),(R (R Z3209 u122 122) u125 125),Z4062⟩,⟨(R u7 Z1149 7),Z2361,Z3534,Z4135⟩⟩,⟨⟨Z334,Z1515,Z2679,(R Z3909 u96 96)⟩,⟨(R u71 Z739 71),Z1843,Z2889,Z3991⟩,⟨Z991,(R Z2195 u59 59),(R u64 Z3273 64),(R Z4078 u96 96)⟩,⟨Z1194,Z2406,Z3652,Z4152⟩⟩⟩,⟨⟨⟨Z35,(R u90 Z1325 90),(R u57 Z2490 57),Z3724⟩,⟨(R u90 (R u74 Z483 74) 90),Z1592,(R u101 Z2742 101),Z3940⟩,⟨(R u65 Z843 65),(R u37 Z1909 37),(R u57 Z2952 57),Z4015⟩,⟨Z1054,Z2243,Z3335,Z4105⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1401,Z2594,Z3821⟩,⟨Z555,(R u37 (R u1 Z1677 1) 37),Z2792,Z3958⟩,⟨Z897,(R u101 (R u71 Z2000 71) 101),(R (R Z3104 u122 122) u128 128),Z4048⟩,⟨Z1113,Z2276,Z3439,Z4123⟩⟩,⟨⟨Z293,Z1469,Z2657,Z3866⟩,⟨(R u74 Z683 74),Z1761,Z2830,(R Z3977 u14 14)⟩,⟨Z938,(R Z2140 u10 10),Z3231,(R Z4066 u96 96)⟩,⟨(R u71 Z1165 71),Z2368,Z3577,Z4139⟩⟩,⟨⟨(R u71 Z365 71),Z1534,Z2685,Z3916⟩,⟨(R u71 Z746 71),Z1867,(R Z2909 u128 128),Z3995⟩,⟨Z996,Z2224,(R u64 Z3277 64),Z4084⟩,⟨Z1201,Z2415,Z3658,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1341,Z2553,Z3763⟩,⟨Z493,(R Z1601 u96 96),Z2764,(R Z3945 u96 96)⟩,⟨Z865,(R u101 Z1934 101),(R u123 (R u121 Z3028 121) 123),Z4036⟩,⟨(R Z1070 u69 69),Z2255,Z3352,Z4109⟩⟩,⟨⟨Z157,Z1411,(R Z2618 u59 59),Z3829⟩,⟨(R Z572 u10 10),Z1712,Z2796,(R Z3963 u14 14)⟩,⟨(R u90 Z905 90),Z2054,(R u57 Z3124 57),Z4053⟩,⟨Z1124,(R u101 Z2317 101),Z3501,Z4127⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1476,Z2661,Z3876⟩,⟨(R u74 Z696 74),Z1787,Z2841,Z3982⟩,⟨Z964,(R u74 Z2158 74),(R u64 Z3265 64),(R Z4070 u96 96)⟩,⟨(R u71 Z1172 71),Z2372,Z3591,Z4144⟩⟩,⟨⟨(R u71 Z369 71),(R u90 Z1545 90),Z2689,Z3923⟩,⟨Z775,(R u37 Z1873 37),(R u57 Z2916 57),Z4000⟩,⟨Z1005,Z2229,(R u64 Z3281 64),Z4091⟩,⟨Z1215,Z2434,Z3689,Z4160⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
