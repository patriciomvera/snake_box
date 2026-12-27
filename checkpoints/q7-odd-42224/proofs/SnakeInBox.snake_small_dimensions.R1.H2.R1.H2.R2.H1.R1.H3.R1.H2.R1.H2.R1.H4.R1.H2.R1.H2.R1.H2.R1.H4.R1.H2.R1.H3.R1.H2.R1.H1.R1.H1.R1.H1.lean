import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2333975 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1153027620231053472) (lf 68726792478821) (lf 3441023)) (node (lf 46730922074131) (lf 15906480325) (lf 111830139851395718072385586) (lf 102266124582956)) (node (lf 106113677910173) (lf 6510288981) (lf 115457138711704186634747966) (lf 106113677910173)) (node (lf 106114751783085) (lf 106390194929471084095537232) (lf 3293511) (lf 106114751783085))) (node (node (lf 11074117765) (lf 97926090784102505085681668) (lf 139104127590605) (lf 1105987)) (node (lf 117110136283269) (lf 53331750363153) (lf 7852564565) (lf 13422362678)) (node (lf 11476967587) (lf 14967087323) (lf 70927023743073) (lf 11476967587)) (node (lf 12148162724) (lf 59930430971973) (lf 3359063) (lf 12148162724))) (node (node (lf 110511187435657) (lf 1646665) (lf 1974385) (lf 10201096216)) (node (lf 87421711769747) (lf 14295916691) (lf 8523849851) (lf 13087801408)) (node (lf 88859811120685952352403462) (lf 68725718556749) (lf 3252619) (lf 88859811120685952352403462)) (node (lf 34638710399003) (lf 8781695141208057757862) (lf 3359079) (lf 34638710399003))) (node (node (lf 1433759) (lf 1925315) (lf 9445818464107209818288) (lf 12885426216)) (node (lf 6375612447) (lf 1761367) (lf 16846250171) (lf 131956697071716)) (node (lf 4228259887) (lf 139103053717661) (lf 3359011) (lf 4228259887)) (node (lf 69823216705583) (lf 57731139051561) (lf 3449251) (lf 69823216705583)))) (node (node (node (lf 1335443) (lf 581699) (lf 62129722662957) (lf 10201653272)) (node (lf 46732801187861) (lf 15906480269) (lf 2056419) (lf 12080144436)) (node (lf 106113677893785) (lf 6510288921) (lf 140203773386943) (lf 106113677893785)) (node (lf 132504104607889) (lf 123710025212065) (lf 3244363) (lf 132504104607889))) (node (node (lf 13221798021) (lf 125908377215173) (lf 1957999) (lf 1695879)) (node (lf 963857191810515078) (lf 132505178579145) (lf 974935) (lf 14362001462)) (node (lf 55528088969251) (lf 16846151899) (lf 8657969249) (lf 55528088969251)) (node (lf 12148048020) (lf 107598678058756990325784612) (lf 3359067) (lf 12148048020))) (node (node (lf 24740957921293) (lf 114912455614601) (lf 111225898279995991999184944) (lf 117657945423896)) (node (lf 981886983952621714) (lf 48933972254741) (lf 8523833451) (lf 13422362691)) (node (lf 58827831877675) (lf 139103322218715) (lf 3547567) (lf 58827831877675)) (node (lf 105015911211163) (lf 1908841) (lf 3285391) (lf 105015911211163))) (node (node (lf 5435957257) (lf 5436448837) (lf 1007733) (lf 647208)) (node (lf 12819112095) (lf 103367511432038939215052822) (lf 114852675792889672658288700) (lf 12819112095)) (node (lf 12819243183) (lf 1826911) (lf 3522857) (lf 12819243183)) (node (lf 106115691405487) (lf 132506789404901) (lf 3187075) (lf 106115691405487)))) (node (node (node (lf 1089541) (lf 1630403) (lf 139104396091627) (lf 11543830572)) (node (lf 99516339658901) (lf 909391) (lf 1859763) (lf 116560312827956)) (node (lf 106113677861009) (lf 123709622509721) (lf 9445881521099197104318) (lf 106113677861009)) (node (lf 3691405331) (lf 6913040483) (lf 3178833) (lf 3691405331))) (node (node (lf 319495) (lf 8412634141899923931268) (lf 69826572574767) (lf 16107233392)) (node (lf 972865490711134356) (lf 132506252353681) (lf 8523800631) (lf 16107044918)) (node (lf 55528357404677) (lf 53332555816989) (lf 141304358772929) (lf 55528357404677)) (node (lf 3691307031) (lf 1044961022799544484) (lf 3440993) (lf 3691307031))) (node (node (lf 95118293082253) (lf 8560262138234951729288) (lf 132507192107217) (lf 10469425180)) (node (lf 85837127663781805736230924) (lf 102762974708232082422267924) (lf 8255135803) (lf 16107724912)) (node (lf 1053944579064422562) (lf 139103053766813) (lf 3162383) (lf 1053944579064422562)) (node (lf 68723570860085) (lf 7584161895) (lf 3482023) (lf 68723570860085))) (node (node (lf 14027071633) (lf 6241755205) (lf 974947) (lf 15033172008)) (node (lf 12819095703) (lf 1777753) (lf 139105067180253) (lf 12819095703)) (node (lf 12819226791) (lf 69825498701855) (lf 3359035) (lf 12819226791)) (node (lf 140200686117023) (lf 1925227) (lf 3416479) (lf 140200686117023)))) (node (node (node (lf 10000343173) (lf 55530505183301) (lf 139104396091621) (lf 1105974)) (node (lf 117110136316053) (lf 1712209) (lf 958565) (lf 12482723894)) (node (lf 8264866511433774596240) (lf 123709622395033) (lf 70927023841393) (lf 8264866511433774596240)) (node (lf 12148170899) (lf 15504023779) (lf 3391829) (lf 12148170899))) (node (node (lf 1368199) (lf 98530627489893313900199942) (lf 140203907735783) (lf 98966247473176)) (node (lf 1269787) (lf 5704933395) (lf 16577781975) (lf 13087752250)) (node (lf 125906229436549) (lf 68725987057749) (lf 141303419248833) (lf 125906229436549)) (node (lf 450585) (lf 108203214782563847118798886) (lf 3391845) (lf 450585))) (node (node (lf 385055) (lf 12175328519692063703106) (lf 132507057660081) (lf 11543085096)) (node (lf 990879889489084564) (lf 990910679573217428) (lf 16980598971) (lf 15302516836)) (node (lf 90673421238059478307602444) (lf 139103322218701) (lf 3195163) (lf 90673421238059478307602444)) (node (lf 68723570745373) (lf 62129454227529) (lf 3252619) (lf 68723570745373))) (node (node (lf 10134659219) (lf 14832771277) (lf 1007667) (lf 16912449576)) (node (lf 53328528777241) (lf 6510288983) (lf 139105000063196) (lf 53328528777241)) (node (lf 62125695688749) (lf 8265145767599913156766) (lf 3227973) (lf 62125695688749)) (node (lf 106115624206496) (lf 16040960235) (lf 3539325) (lf 106115624206496))))) (node (node (node (node (lf 1204357) (lf 140750441808032) (lf 59930565189677) (lf 3473791)) (node (lf 46731190509587) (lf 13758931085) (lf 2056439) (lf 13087637548)) (node (lf 106113677910169) (lf 5973385289) (lf 115457138711704186634616894) (lf 106113677910169)) (node (lf 132504104607919) (lf 106390194929471084095537184) (lf 3342663) (lf 132504104607919))) (node (node (lf 13221601413) (lf 97926681079912863791333380) (lf 139104127393965) (lf 1597575)) (node (lf 7822122132367603810436) (lf 62128917192721) (lf 2023543) (lf 647222)) (node (lf 12013854883) (lf 14832853203) (lf 8658067569) (lf 12013854883)) (node (lf 12148162708) (lf 107598678076773038304280644) (lf 3408215) (lf 12148162708))) (node (node (lf 684626317392527492) (lf 44535120453701) (lf 62129856946281) (lf 13087473688)) (node (lf 102815008792731) (lf 14430134419) (lf 8389615723) (lf 13893107776)) (node (lf 95668720124038) (lf 51132995575837) (lf 3326211) (lf 95668720124038)) (node (lf 94905178124558541550665770) (lf 9076843046387410583718) (lf 3457383) (lf 94905178124558541550665770))) (node (node (lf 927837191354318982) (lf 1925339) (lf 9445818464106941382832) (lf 548904)) (node (lf 6375596059) (lf 103367511432038939215151174) (lf 2072701) (lf 138554572243056)) (node (lf 7449468971) (lf 139103053652125) (lf 3211559) (lf 7449468971)) (node (lf 69823216705567) (lf 7584161865) (lf 3473785) (lf 69823216705567)))) (node (node (node (lf 1597587) (lf 680003) (lf 68727060930605) (lf 10470088732)) (node (lf 99516071190675) (lf 663631) (lf 2056403) (lf 13087703092)) (node (lf 123705863938201) (lf 5973286937) (lf 9445881521099734106334) (lf 123705863938201)) (node (lf 1080961229026328720) (lf 9445746397715736690848) (lf 3293515) (lf 1080961229026328720))) (node (node (lf 1105927) (lf 117111478853765) (lf 62129856929895) (lf 14362001415)) (node (lf 1253401) (lf 132505178579089) (lf 974903) (lf 15033172022)) (node (lf 55528357404707) (lf 1810525) (lf 141304359002353) (lf 55528357404707)) (node (lf 4228309043) (lf 107598678076773038304034852) (lf 3318163) (lf 4228309043))) (node (node (lf 24740957888517) (lf 119310502125705) (lf 111225898279995991730552880) (lf 123155503644696)) (node (lf 1286173) (lf 102762974726248130400632900) (lf 8523833435) (lf 13423370312)) (node (lf 10994736881380318601250) (lf 123709890977949) (lf 3383707) (lf 10994736881380318601250)) (node (lf 1126004372998078634) (lf 62129454243941) (lf 3309935) (lf 1126004372998078634))) (node (node (lf 5436088337) (lf 6241787981) (lf 958563) (lf 1695784)) (node (lf 14966595743) (lf 9076798002144061571270) (lf 114852675792889672121417788) (lf 14966595743)) (node (lf 16040468655) (lf 69825498701915) (lf 3309867) (lf 16040468655)) (node (lf 106115691405471) (lf 132506789404873) (lf 3219847) (lf 106115691405471)))) (node (node (node (lf 4630585349) (lf 1728707) (lf 132507057873069) (lf 12080021511)) (node (lf 117108525703317) (lf 1695943) (lf 1728691) (lf 117659824472116)) (node (lf 123705863905425) (lf 119311441666201) (lf 9445881518900173848766) (lf 123705863905425)) (node (lf 3959840803) (lf 7181475939) (lf 3211601) (lf 3959840803))) (node (node (lf 581639) (lf 8412670172895966150788) (lf 110620845065368920025317422) (lf 85772107743256)) (node (lf 972861642219094152) (lf 1728595) (lf 7986798679) (lf 16912449590)) (node (lf 99517413499043) (lf 68725718605909) (lf 141304224686305) (lf 99517413499043)) (node (lf 450613) (lf 57731273482311) (lf 3490145) (lf 450613))) (node (node (lf 95118293049477) (lf 8560262142083443769480) (lf 132507192107185) (lf 102265050841116)) (node (lf 86322065875085) (lf 102762974726246480931749908) (lf 17114833147) (lf 116561655005256)) (node (lf 1417261) (lf 123709890928845) (lf 3211535) (lf 1417261)) (node (lf 33539064438813) (lf 62129454243881) (lf 3359091) (lf 33539064438813))) (node (node (lf 14027202705) (lf 7315628109) (lf 974931) (lf 15301640232)) (node (lf 14966579351) (lf 53332287348821) (lf 1153060609606910172) (lf 14966579351)) (node (lf 16040452263) (lf 140202833862871) (lf 3350935) (lf 16040452263)) (node (lf 1144019321196232862) (lf 7449976939) (lf 3441021) (lf 1144019321196232862)))) (node (node (node (lf 11074084997) (lf 55531042054213) (lf 139104396091597) (lf 12483354682)) (node (lf 99516339626117) (lf 53331750395977) (lf 958549) (lf 12885426230)) (node (lf 1335331) (lf 1008925627905638552) (lf 70927023841377) (lf 1335331)) (node (lf 12550824099) (lf 15772475619) (lf 3424597) (lf 12550824099))) (node (node (lf 1630343) (lf 98531217785703672605851654) (lf 132507192058031) (lf 10200989720)) (node (lf 32437539397651) (lf 6107619411) (lf 958569) (lf 109963645616186)) (node (lf 1026915284114751620) (lf 53332555767837) (lf 1157564759124345024) (lf 1026915284114751620)) (node (lf 434217) (lf 108203214755541699262988326) (lf 3424613) (lf 434217))) (node (node (lf 9961593105864873607174) (lf 1679555) (lf 9445818464107210014928) (lf 12080021544)) (node (lf 990879889489084556) (lf 972894631594852500) (lf 17114816747) (lf 16107823216)) (node (lf 792728653582860428) (lf 123709890863261) (lf 3522845) (lf 792728653582860428)) (node (lf 1564735) (lf 62129454227497) (lf 3375481) (lf 1564735))) (node (node (lf 10403094675) (lf 15906513101) (lf 811091) (lf 17046683688)) (node (lf 53328528777233) (lf 53332287348761) (lf 140754468831452) (lf 53328528777233)) (node (lf 26941055115281) (lf 9371954918371161129118) (lf 3293509) (lf 26941055115281)) (node (lf 140750441922736) (lf 15906726059) (lf 3359103) (lf 140750441922736))))) (node (node (node (node (lf 1335429) (lf 1597507) (lf 68727060930661) (lf 3506559)) (node (lf 46730922074117) (lf 15906611405) (lf 2023651) (lf 12080037940)) (node (lf 123705863954585) (lf 5973385241) (lf 115457138711704186097745982) (lf 123705863954585)) (node (lf 106114751766673) (lf 106390194929471083827036192) (lf 3162443) (lf 106114751766673))) (node (node (lf 11074183301) (lf 117111747322053) (lf 8855504637150434525356) (lf 13422362631)) (node (lf 118207768879251) (lf 101553310987325458780586000) (lf 1040503) (lf 1695798)) (node (lf 1351717) (lf 16846135515) (lf 8658067553) (lf 1351717)) (node (lf 99517749035156) (lf 107598678076773038304280612) (lf 3424599) (lf 99517749035156))) (node (node (lf 900799099506311300) (lf 48933703852101) (lf 62129856946257) (lf 109961363914776)) (node (lf 120409073885339) (lf 1744981) (lf 8389615707) (lf 116561118134336)) (node (lf 89464347790445215167578120) (lf 68725718556701) (lf 3416479) (lf 89464347790445215167578120)) (node (lf 94905178124558541550665754) (lf 9076870068535266164902) (lf 3359083) (lf 94905178124558541550665754))) (node (node (lf 5435957261) (lf 1053962173398220994) (lf 9445818463007429755056) (lf 1597480)) (node (lf 4228112407) (lf 103367511432038939215151126) (lf 114852675792889672658419804) (lf 4228112407)) (node (lf 7449600047) (lf 8265136760400524181660) (lf 3227943) (lf 7449600047)) (node (lf 69823216672815) (lf 7584161833) (lf 3506553) (lf 69823216672815)))) (node (node (node (lf 1597603) (lf 811075) (lf 68726792429613) (lf 327687)) (node (lf 99516339626131) (lf 647239) (lf 2056371) (lf 109963242962996)) (node (lf 106113677893777) (lf 119311441764553) (lf 9445881521099734106302) (lf 106113677893777)) (node (lf 1466419) (lf 9445746396616225063072) (lf 3342667) (lf 1466419))) (node (node (lf 73735) (lf 125908377182341) (lf 69826572574827) (lf 14362402902)) (node (lf 119307280490633) (lf 132506252353737) (lf 8523800679) (lf 15301640246)) (node (lf 55528357437477) (lf 53332555817045) (lf 141304359002305) (lf 55528357437477)) (node (lf 3691405335) (lf 1062977070778040516) (lf 3375457) (lf 3691405335))) (node (node (lf 42334217805837) (lf 8560262142083443769540) (lf 111225898279994892218925104) (lf 131951596797976)) (node (lf 18143888236565) (lf 102762089264516544363790356) (lf 8523833403) (lf 14362894422)) (node (lf 102815948431523) (lf 139103053766869) (lf 3227913) (lf 102815948431523)) (node (lf 1126004372998078618) (lf 7047274597) (lf 3408241) (lf 1126004372998078618))) (node (node (lf 11879456905) (lf 7315529805) (lf 958547) (lf 14227767336)) (node (lf 10671579287) (lf 9076770979996205891734) (lf 114852565098911132447113276) (lf 10671579287)) (node (lf 12819226795) (lf 69825498701911) (lf 3457325) (lf 12819226795)) (node (lf 140200686117051) (lf 132506789388489) (lf 3375485) (lf 140200686117051)))) (node (node (node (lf 2483200005) (lf 1859779) (lf 139104127639781) (lf 12080701492)) (node (lf 99516071190661) (lf 1827023) (lf 1126035161941164210) (lf 125356405981236)) (node (lf 123708011454617) (lf 123709622493337) (lf 2105473) (lf 123708011454617)) (node (lf 12550840499) (lf 6778806307) (lf 3244369) (lf 12550840499))) (node (node (lf 1122439) (lf 1630279) (lf 110621361574202983892762670) (lf 10200875032)) (node (lf 972865490711134344) (lf 5839167571) (lf 17114783975) (lf 17046683702)) (node (lf 125906229436579) (lf 51133398294557) (lf 141304224686273) (lf 125906229436579)) (node (lf 532535) (lf 61029942616135) (lf 3514795) (lf 532535))) (node (node (lf 112710479093893) (lf 8560262142083443753096) (lf 132507191877809) (lf 13087506460)) (node (lf 121506572230805) (lf 102762974726248130400518164) (lf 16980599019) (lf 117661166649416)) (node (lf 90673421238059478307651620) (lf 139103322218709) (lf 3244303) (lf 90673421238059478307651620)) (node (lf 68723570860077) (lf 7047274569) (lf 3391859) (lf 68723570860077))) (node (node (lf 7674638256168252833928) (lf 100344827939109294114897932) (lf 1007715) (lf 15435874344)) (node (lf 14966841503) (lf 5973401685) (lf 140754468946156) (lf 14966841503)) (node (lf 16040583343) (lf 140202833862815) (lf 3547567) (lf 16040583343)) (node (lf 1581121) (lf 7449960491) (lf 3473789) (lf 1581121)))) (node (node (node (lf 13221568645) (lf 55531042086981) (lf 139104396091565) (lf 12886007872)) (node (lf 117108525670533) (lf 62128917192781) (lf 8389566565) (lf 548918)) (node (lf 87650737709102135901454371) (lf 1794139) (lf 8658083953) (lf 87650737709102135901454371)) (node (lf 1482805) (lf 15504007331) (lf 3473749) (lf 1482805))) (node (node (lf 79791760533807327459983364) (lf 127008023060679) (lf 140203773485287) (lf 102264782405656)) (node (lf 50031738724379) (lf 14430150867) (lf 13872528069060857757784) (lf 116560715481146)) (node (lf 56627600613411) (lf 53332555702301) (lf 3195139) (lf 56627600613411)) (node (lf 532521) (lf 9076870068535266394310) (lf 3457381) (lf 532521))) (node (node (lf 1302673) (lf 1794253) (lf 9445818464107210014896) (lf 442408)) (node (lf 990879889489035404) (lf 990909030104334484) (lf 17114816731) (lf 117661971955796)) (node (lf 1062946280693907596) (lf 139103053717709) (lf 3178785) (lf 1062946280693907596)) (node (lf 69823350956087) (lf 7047258185) (lf 3408249) (lf 69823350956087))) (node (node (lf 10403111059) (lf 14027432077) (lf 811059) (lf 98967589650476)) (node (lf 87045020344130017658339344) (lf 5973401673) (lf 2089087) (lf 87045020344130017658339344)) (node (lf 62125695672361) (lf 9371950412022486253726) (lf 3211591) (lf 62125695672361)) (node (lf 140750441922720) (lf 1941613) (lf 3383707) (lf 140750441922720))))) (node (node (node (node (lf 1597573) (lf 565315) (lf 62129722662989) (lf 10200743943)) (node (lf 46731190509573) (lf 14832738445) (lf 2023603) (lf 102266661453876)) (node (lf 123708011454623) (lf 6510288969) (lf 115457138711701987074490430) (lf 123708011454623)) (node (lf 132504104607917) (lf 123710025212121) (lf 3195211) (lf 132504104607917))) (node (node (lf 13221666949) (lf 112713432342661) (lf 9298226494919463764140) (lf 13422878792)) (node (lf 711652314142883974) (lf 101553901283135817486237712) (lf 974951) (lf 14227767350)) (node (lf 24741763391523) (lf 14832853147) (lf 70926889525345) (lf 24741763391523)) (node (lf 99517749035156) (lf 107598382910851810972958756) (lf 3490135) (lf 99517749035156))) (node (node (lf 1155085) (lf 119311039013063) (lf 62129722695761) (lf 116558433779736)) (node (lf 981871590655615122) (lf 46734814781461) (lf 8389615675) (lf 123158187999296)) (node (lf 32438613270563) (lf 123709890978005) (lf 3514795) (lf 32438613270563)) (node (lf 105015911276699) (lf 9076870067985174806694) (lf 3211631) (lf 105015911276699))) (node (node (lf 3288473609) (lf 1679437) (lf 974965) (lf 13422362664)) (node (lf 10805829783) (lf 103367511405016791359471638) (lf 114852675792889672658419772) (lf 10805829783)) (node (lf 11879702695) (lf 9298154428528259072156) (lf 3408169) (lf 11879702695)) (node (lf 69823216672799) (lf 7047028777) (lf 3539321) (lf 69823216672799)))) (node (node (node (lf 873787397950718084) (lf 1614019) (lf 59930162339885) (lf 1105960)) (node (lf 117110136283283) (lf 778319) (lf 1859795) (lf 13893009460)) (node (lf 123708011454621) (lf 119311441764505) (lf 9445881521099733975230) (lf 123708011454621)) (node (lf 3959873587) (lf 1859683) (lf 3457357) (lf 3959873587))) (node (node (lf 188423) (lf 7822338331541218279556) (lf 69826572574823) (lf 15301927012)) (node (lf 720660063086346376) (lf 132505178546321) (lf 8523800663) (lf 15435874358)) (node (lf 55528088969221) (lf 68725987057755) (lf 141304358904001) (lf 55528088969221)) (node (lf 4228309015) (lf 1062977070778040484) (lf 3408225) (lf 4228309015))) (node (node (lf 9887797112474236461060) (lf 8560226109437932765320) (lf 132507192107241) (lf 10469310492)) (node (lf 85837127663781805736280084) (lf 102762974726248130400632852) (lf 8255266875) (lf 15302418532)) (node (lf 1053937981860438178) (lf 121510733455517) (lf 3178765) (lf 1053937981860438178)) (node (lf 1126002723126591642) (lf 57731273498665) (lf 3457393) (lf 1126002723126591642))) (node (node (lf 11879587985) (lf 5436448781) (lf 1007735) (lf 14362001448)) (node (lf 12819095707) (lf 9076798001593970114710) (lf 114852675792886373586534460) (lf 12819095707)) (node (lf 16040452267) (lf 53332690001951) (lf 3522861) (lf 16040452267)) (node (lf 140200686117039) (lf 131957033566408) (lf 3391869) (lf 140200686117039)))) (node (node (node (lf 4630683653) (lf 1613893) (lf 139104127639725) (lf 442375)) (node (lf 117108257235077) (lf 1958095) (lf 1024117) (lf 138550545711156)) (node (lf 123708011454609) (lf 119311307448473) (lf 8658083965) (lf 123708011454609)) (node (lf 12148170915) (lf 6913024035) (lf 3375445) (lf 12148170915))) (node (node (lf 1237127) (lf 56630687899719) (lf 132507192090855) (lf 94568200896536)) (node (lf 972865490711117960) (lf 6107603027) (lf 17114783959) (lf 12482797626)) (node (lf 99517413499013) (lf 53332555767885) (lf 141304224555201) (lf 99517413499013)) (node (lf 450601) (lf 108203214782563847118798918) (lf 3375461) (lf 450601))) (node (node (lf 918828891648401540) (lf 745549) (lf 132507057856689) (lf 116558702215196)) (node (lf 720662262378037388) (lf 990910679573217476) (lf 16980599003) (lf 125357748158536)) (node (lf 90673421184014633310388236) (lf 123709890928797) (lf 3260687) (lf 90673421184014633310388236)) (node (lf 68723570860061) (lf 7584161893) (lf 3424627) (lf 68723570860061))) (node (node (lf 1812111379) (lf 14027432133) (lf 1007699) (lf 16107044904)) (node (lf 53328528793629) (lf 53332287348809) (lf 140754468946140) (lf 53328528793629)) (node (lf 1450033) (lf 140202699579551) (lf 3195205) (lf 1450033)) (node (lf 106115691323553) (lf 109412288176133265261609002) (lf 3506557) (lf 106115691323553)))) (node (node (node (lf 10000375941) (lf 55531042021381) (lf 132507057627309) (lf 1597447)) (node (lf 117110136348821) (lf 62128917192777) (lf 8389566549) (lf 1597494)) (node (lf 11208532131) (lf 104576584825608357357961242) (lf 8658083937) (lf 11208532131)) (node (lf 99517816152213) (lf 57731139264581) (lf 3490133) (lf 99517816152213))) (node (node (lf 110511187370117) (lf 7896134315035445444742) (lf 9372026984762365821102) (lf 105563317338136)) (node (lf 10404224882845128286226) (lf 14698586323) (lf 2056315) (lf 125356808634426)) (node (lf 56628540137507) (lf 68725987057693) (lf 3227907) (lf 56628540137507)) (node (lf 335897) (lf 9076870068535266394278) (lf 3506533) (lf 335897))) (node (node (lf 1433745) (lf 1794243) (lf 8892402629997261095088) (lf 12482723880)) (node (lf 4228128799) (lf 990910679573102740) (lf 17114816699) (lf 125358553464916)) (node (lf 1062946280693858444) (lf 121510330736797) (lf 3277089) (lf 1062946280693858444)) (node (lf 69823216705591) (lf 7047258153) (lf 3424633) (lf 69823216705591))) (node (node (lf 1220629) (lf 14832738501) (lf 679987) (lf 11543167020)) (node (lf 87046201075363972919787536) (lf 53332287332425) (lf 115457138711704186634747998) (lf 87046201075363972919787536)) (node (lf 62125695672337) (lf 1843297) (lf 3227975) (lf 62125695672337)) (node (lf 1153027620231053472) (lf 62129722712165) (lf 3408255) (lf 1153027620231053472))))))
set_option maxRecDepth 524288 in
private def p2333975 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xec41d782810151176602e818a8baf1aac184863a8bab0c241838644890b0e4c2e342dd89260b721e0c3c1090a0f122e8c20f05b9173e29187168867125c219400f8c62003a2e2c6090ba9170e30c85d08b6b18742e745ab8c2a17122d4c62d0b85169e30585b48b1f18bc2d545738c1e16a2149c6110b4d0996313858e847f18a4132402b805615ca108c03b04210816310820484770a4c11f4209851a082211cc28d04710826104823a8473082411c42658c460992006c00d04c9001e00382648017002c132400f8da2003a2eac643001d174634f800e8b9f1b0400745c58d16003a2e1c6cd001d16d632a800e8b571b3c00745a98cca003a2d3c683001d163e365800e8ae7187c007425f84be003a108c211001d0816102800e8427084c007425b84b6003a107c20f001d085610a800e800315cc00042598b5609622bdc5ab0af516062d585808acb17642b2457f8bb215fa2bbc5eb0e7914f62f5853c8aeb17ac2bb405b8bd2016a2b4c5750ad115be2ba856e8903178424045518be215422c5c5b50b4d09d62e882748ac317442e745558ba2170a1fbc5fd07ed0c7e2fe831e823b17f408e44818bae12022a8c5d509010fde2e283f6863f16a418f42758b1e09d212cc58b04b104762b0811c80b7154402d45438aaa016a000c5430001090e17b82428b0b0a2c2c24717893a1d4a2ccc49f0b31161e1488586886b083c39a42778e2e09da163c46d058d10ce17c878087b312841ec42d589321dfa153c49b05a90a961e68748828300c40a0429785160a9a111c20704450a56148843284430a4421a403d840e0882016c02d007908ee019823a847300cc11c422f85160a920b5c29702d501be14a806e8287065c39540a9841e08ba022c0350089010e01a8042806f00dc05440a7806e029a01cc03902850dee14a837a8463083c118443f852e10fa1bec29506f90de614a8378847f084411f40d581aa1d523cdc4b9047a0ef22abc55700b514f629e80008ba70f7c1f286e08ae317f42b845c78bfa174a0a6c14d0395161e12c84330b0e17ac2e347998bf6176a0aec285050e05723a0c74109d11e5e37484e48f2b09e414284608f27129c1e884bc8f23061c101478f824612523c6c2c70595157619380d684870e0412182e281fb016c07e85510bd215723c5c05f00ba07ca2e4c4c109d1155e2e485568e9f10e43a7877a8c970c04182864a8f1312a425586a88f0f13042814233841e08ca3c2c3eb0872118a1b3c0cb06cd0b1e23d82c7075117be0ed81f88a8b15142f74763894a1d8a3c1c0f100c51bfe191832105d5177e21486fe8a2706cc0dd865c8a23144c24185108b33177c2ee85e10be217cc2cc84e908ee0b2a173c2b505cd1e062548525097915e62ec85788eff12a41eb84bc8a9b17642a6477d824a06a23bdc4b508720ef23bcc4c70eef0cfc274458d8b1a09623bac1a509260b6a23cc49d08f211f427685bd07491dce23b82ce8ee3127c27687418e820b3a3b7c4e70e371c142264181830a060403145bd8e3616f23b6c49d080a139a2a9c55300b51dae04c81a28ed3027c0d14767897a16e43a4475987d20eba33dc7590cf516262c482588ecb12340d0476389561ad23b0c4d30cf6134c3acc1b70d690f6610d83d9075501f603e87588113022419d875c8ebf10241d2475d85fe086c166475b83b605dc0fc475981da03223abc4ed08ea0e9239bc3a508ea139a390c49d0e411cd639a84f504fe1cda2c2c29d0546096402785850bd2153a2d0c5fd0b411d5603d80c7864e031a3a9c3d7080a12f4075c6e909cd01be075806f00c51d46208845a8df71bec2b84097812e0b6a3a7c4890a191c9e26987268e9b06240c180628e970abc031416b80de05ac031474989320e441d24747854611323a2c4c109cd1cd627d84f70822106c39a4507856a0b92282c50708de14123a1c4cd03851d062f9859b8bc2166a177c23d05dd1cfe206856c8e7b161c12c473b832a068239cc1b30d51152e2a5857103891c560f487148e3f0db428146c7811a068a085c10902161c7c363473789aa1cd626b82648e6707bc0f880628e63196c0d9865c8e5f0e641d6472d836a1972395c13303411ca6140827f09e51c9e21c850c8a8b1514392c5dd09791c8e11e84b905d91c86260840d09cd0b0616082da8e3f06d4355471d898e13a22b6c1590ada139a38dc5d10be91c6610180e903f51c5e107821104a11c560f580628b3b16f42e8859c8dcf06cc356455b83661a9a2a4c5490ab515b62fa85d10ad916e637385b88e271734388c5f10b711c3e0cb81a084ef094c128827704650b5619d830105a915662f585588d73066404581a28b7717842dd461b8d72186c007470d8132121c0d1470b83be140a384c05b04b2154c2f585868b6716d42d94707870617bc2f885ae8e0b17042e647038332023c0d145fb8bfa17ea380c5e10bbd1bfe1b484fe8b4b18042f085a48dfb0ff427a46fb8bfa17b237cc1110405174e2e984808b3f0cfc1c145478a8e167a0a8c15f02ba04840a845c18be217ba2a0c5fd0b8100260018009027514fe00085410a7d1bde2e885bc8deb106427a46f383661a82378c5f10b311bbe00082590a7e17642c446ed8d4206dc33346eb898e139a374c5ef0dcf17c42ee41c983920572130c261001d0b36166846d05a91b9617c83090c91) (ReplayFast.packedGroup 6 0x13ea01ac6190d4a1ebc2898685006a14e41ad810f0e661d340c381890f6a07f2399c035021e14e410140358c321a9401a86d18d6a0d7e297874b0e6604043a640358a261a143d78035069f068c0b2c1970da103b6281816509fd00d627e87630d5600d435383010ef6146c260849f0a261a143d7832b035204e409b86ad0cfe197420683df0f3900d628986850f5e0d3c1af87a10f7a1f240cb81990b86074431d81a9006a1eec01080af01da035a3e4c7af0f8f144c0d186848f7b06540d147bb8352068c38181970192170c01080d68f4304243d04733840607f40c487328f6b03bc0d480d70042015a203c40d0436101a384c6f10b821c223bdc6b30a6a0d441b1877b09ea135430f435f86be0d3c30f477b850a1dea046c08d0266170a3d7c5130d0a02443d0c1d10c7513e6289868483a306fc32e400389f21acc002800301961a640ea81d10cfe1a1409b809b035113e629a84f90836104430f84d70f0513e629a84fb0f820d4430f84d509f11e0e1a884f689f314d427b84f509f21dee1a887538822187a01ac03503521c0c00d82610ccb065c0d14631806a080c0fe816900da1e0a283c4870f010a46258863084870ce424f851b098213a42f685fb0ea60bcc2d082b5095e0db417185f30b360b2c2fb85b30486182c0b2850701ca0a440178383070201ac2a1857f041209a402d8591085e0a5a318c6650c61184629086108ef312743da45df8972177a203c49f0f790a6e2508406851f0a3c14d472785e61eba168c4a105a11c2624f872685470a44384428b85160a8a37bc49d0ded1d1628c87448b4b12bc2d2417b851e05ea3acc5190f7513be24e84ee878b12d41e2452b88d61e82034c52b00d11d260eb87788e5f12743a446cd8a6a1b3208ec19302390e661cc875881c3132c07046cb85ea1b2a347c3eb0ef5186e20c872e8b070244347400f882a003a125c535072d00ee01d824a876f065430d4239856e0ae400085830b1a08e41db47858f0a00da20bc41709e913b62de84ec8f8b00dc05a47c383d2073c090814e87ef1334204842d07260ffc0a483f70b6d05e62048179089108ee01d823a8f830d8c27d42a185420e123dfc4c10a3613fa3a5c20303f607bc3a547bd89da17cc2cd85bb0e791ed616d82d9042e0cac1d185f58b7a13aa118c2db05b209fc11844ef880a17d43da44eb89de11a427545df847a1e6c2ef82ea8c2b077c30a47bb893a10143a247b989b206540e64741893e1d023dbc2d905ae023c10747b5893a10143d847b389621b0c2a983710a051ec61c883cb07491ebe257836d0b4217ec28381af0c151eb600e82328e0f0cfc383477789821dda125c24b04751eae09a870e8f53074c0e2477384561dd2393c77309c90b46168847b07451c4e14f838089a70e4c389433186620dac1c0406989a61d3c25a87270e9a07bc03447a78b720e923c2c0b701ce02ca397c3e90e5d13e61b1841b09f11d2e086874a8ef710dc1cd879a8e97040403140698f0a1d3c3a5406780ce01a4226474f887212d428580f50a191afe0db865e8d031a0420686be8c37065c0cc861a878b10e43a7877b078a0e740b880388e371c6c27747a588ea1392384c431085a1c22383c70709d1167e07c859e8f4716cc12182ca8f4311c423a879d8f2e12f22a7c2ed05d603cc03c80a6809f016c2a7804e899313243ce479f856a0b8a3cec4cb0e111e0604881a28bc30d3416c40978456025a151c2a30bc11dfe26b834d09ed168e15a82cf05c61bc42d1459d87461674165476f89ae13da1d6c41909ea10d424483ac845b06943ba8199032e08b23aac31705b508b6116820e89031a6426386b2833712042f9414d83360532091c48709220f1c09180388e57100c39547458e8a1c1422446f78e9210342fac6f70bea139a3a9c4af06da13fa3a4c40d0c4105ce0b980388e7b0e8c23d82ca8e6b102c0be876e8137194404d85c28e570e4c310471f83260e542a8471787260e8a389c589072a14fa318c5770d8618c438446db8282051236cc1df0a011b460cc85c28417082c10382ca82530e5409446cf8d8218ba366c4f709f6106c20884d70c5118be31a842b83721972177c4b905dd0ede21583b6880f0ffc31784070aed17f620c84f2884317f4007c41908421b6c00680070016003a2fec6e10db2106c00680070bf91b2e25485068d8f135426b85aa8d87079c0f28552825304a41d246c1837e1a7e0db863a8c23113430882a30aa51a3e046809b0b891a2e32a818f0d391a0e109821509290c7e105820705a1038615b832d06d60c7a06fc0df01c2140a332c291051e13fa32ac20b041a171a311c4cd06e2188a308c44d08920a743084643899a0784318c4310a0118be1ff83ab043a15da314c66b0c5118b609b81a88c53001c006800b0ae50ffe1ff83930749189e15b832d059d188e0f185028bd71b0c2f545ab8d1e16aa310c12d0749187e352800d000e002c2e1461d8e26112230ac4cd0c1510fe1de83c302e610fa2d2c4ff0b4a0b8a14dc2a1053605ea308c42d0aed182e257871e895b12b421785008c13150c2bf8208872f107427d417b86d60dc4384411d828e0e5c08e404982f601240ac45fd8016163a2f8c68f09f613dc208841b09ae16ae006800b000e16aa2f5c00d0016001c2da45e983321b1a2f0c29d0e110ebe0be844c8503)) (q (ReplayFast.packedGroup 6 0xfe409e423f811a1d4c27a413d847e002c1404127824e04f408e41938326051c3a143fb89c20fea247c49907ba0bf425e441f891e0e740e643fb87f6073a0e6c1cd0f6d0eee0ca8768805300a4107408f88361d4a019c0a1011e1712018c03300620eea20cc6b7099a1a2a140c007001a1a0a013c027050108e615a8238809f05f4027439985fe0e62061c49f018508de17e823685e70bcc20c43cf8a6a09f211cc47304710bde17b841e80a31484028404f879e013a1ccc4a10731030e29280c289a7127439b44b38a3a175a11bc4b3046d083610684d2889b03c422645c989361722097c4a1025d12be28d8776883312bc20c409d893a02720aec49b02b90a36019828c812f0c5c04b41a586fe0692169c47b05a517be20e844484cb002c00382648bd3081c10683a28bc31ca411945d7895a1e643c945d38e761ae42b645d18686087416545c9860612f20b7c42f07961d62027c12d0812013a0aec2b505ea0b3a016c02d028904ce32c8137026615ca0a8c15d050e1e540b781508527066414945b58572171a054c5fd0152186a139c4cb06d6140a138c27104e60e9a0d2c3090c96191a045c1990116069215fc2bf0bc1169e35381b50d890eae19d85a6874f0e9c23583aa87530db417b843484ef0254316425184ee00a4128412f825e0ea20dec1b5037a19722aec1350ab9163e04f80db837a036a2c2c3c3077a047c0b943a9843e0ea22b6c139026a15ca2aec1390b8508c6118802905b5152e24d84990dbd039607282e48a2b0e441e7872e88ff151427443d5879a151211bc3d5046e11fa109c2130ba111fe30286010b161c04171846d097900be017803305d111c620d85aa88cf12641ef84bc88bf022c04a85b488bb197c3a4864e8543176c25e40fb81f60a8220cc36d0f3d0a36146860885cf00bc01982e70c5502a613f80a88733086c38886f10f1a1d72054c61b083202a40148398889b017407480af008b006c022444589b213d221ac5210e25090e33782430cd9107e15a85ff0c0a1bc42c587a28827006c014824e87ef06ec1d8c4ab0cb9009e01383b087cf062423243ad8222040c031401d803a08c21afc007001600342c7434f800e002c00685a886970f9c1ef86d685bb002c006820e84cb003413242d988360aa422d4289823e00e20b6c16d0c6101a60b6806884fb05b41d6400782da001a005c16d001506060b68180801b05b4006427b82da1d32135c16d086907de0b6871480c705b403141cd85ae009c16c41c788e2119c0e341c987b60e920e3c40907b618820e0c38304d60e120cfc40b09cd062e3e181cc82ef02540d44175832a1e02056c07f0ef900660568019008505b633581b70d49056e2e9867681df1a541ef865a809f013c3d840db836e1a6a06cc0910351034e03f8708819306dc34240c58e6202e60db81bb0d09027e3968660813b10141d5409b8456027416d408d89ea0a1427b4055869a0d7430f405189960dac27f84450701004600186b1019600443538703013e01440d18493032a059434c8137027200a433f86ad05ba0b6c32e840907b60cac1ab836105e21aac35984810a4e075429586f6809f10bc30e401180221ebc0d14011819617a40288003032a067c0b2813700420044355810f01ba035c1a580c900c20174077818b03f1004600186b1019617a40288165026e19fc32e817d02721ab425083db0812008400881950d32067c09286190d4a1a8c30b83010136023402786b50e9602e40fb80550aba037205cc48d090e14340fe810102d5023606580030d6217a40288125032a059400881370cfe04e4356865d013605f425083db0812008434c819f091a121c30c86a50c2e1a740ea86b309ea13dc1428351084a0fc41fc808d0a520c0426684a50171026e294830102fa12841ed84090d32185c34e809b03aa1acc29686b50ec613341fb80b9897a176c2f185fb0ac2190c311844d05160dac07081c10a05026e294830102fa12841ed84090d321a8c30b804f0d6a14b435983390a56120437b404f8a52129425e85db0bce178c2fd856f0ac2190c3118159089a0194137804e811b1ad43a5850d00ab07dc0f880c901ad014e2c2815680a306a40d081970135000e3d08002806b118c13d845c803f1ba4390400380aa061c0fc800300aa061c01a86190d4a1c5402880db0392031420f84130c3d000e27c8055030e00d430c86a5003e02e4001835f03f21e2c077805300c6034c046816d02b502e600f80b900aa061c2f78174803f015401a80db01b2007c0b2808d034105d601a805504961acc24b84810d321864352835f0f221ad428a85390d56014c03f809f01221a9c2eb83390b921d042f6847f0a95014e06e8053069d015630c86a50da213f402a80350f5e03640c481f90f16071c3e340c386720c043ce40c184360c0c16840558f5e015202bc49d081a04b42b640558cfe00d430c86a501ba0364023805704ba0154144827d0e661acc1af86b50982030c34c807d03aa05d406080ef0b8607e40fe81770a2a19740dd84970d0a06a43d581250e7e1ab20bac1d50d6a1864352874d00c6080c0fc85150a7205d422f84970ec60f243bd86ad0e4217cc38084bd05e202c42eb477b87da011432e80af037e18ea061c71501861d340fc47338a6a1f0202bc03501ba015c01a80dd004206a427c435b8822) (q (ReplayFast.packedGroup 6 0x15d4111832b065a0ce419b833b0cf2162432786cd07e2141c21f40c78c6a0be428f84bf099a09a432f819502ea1cec3de85d30d72193c012807f0ce615cc19d815d02421bc406385dd0d9a12f416a815a84d3130433c4223859e0b2c1c0839f04d2088a1d0c2b5036e0be428f84ab0ce619e426083390e4e165c2ed85ed059612f41d084e4812f06cc0db865b036e06e404b86b90c69025e25581b3036e06e423f82f90a3e0b8430a86010e02025c25e423b8a3e18d433686790132036411d86650ae5036639d80d908b908ee04c856d003619cc05983dd062e199a04bc3c90c6a19b43b585cb0922121c2498197035215cc2c280970475185630a858d0cda172e04c86348b1b1ef432f447f8932126c32d86350cda19cc35c80990ada06a2035c06b0701080629c811504010f4e342801180221942169c307097904be25383d309320e4409684090f4e119a043c087043e0b4c097437f86fe04a42728475074604bc10e868a83d70eb405b40c78396073c0f580c68687149418383dd08fd0cd638886f107ae101416840158efa08ca000c30307ba086c25083a301820e9c38b847b072a005404182cb00020cd41a1858c8af702b41d344f389421bc438882cb059a0adc15c8087058e04ac345443d8de21c4439e41ff83fe10f41bc435983aa1baa110c41b06b213ca00fc1d9003d02f61b28114807b088401e857b0b9502ee05d80bd0d151ad628b850087df08f41f746af878e08f437f44ff8f3213fa355c66d036e1a9a352c0af016e0c4401b46a385620e2a347c55d0de916061a483590bd515e604c80b085bb131c16e401d813208c405b801d0ee910ee2c085ca83ff0fa40ff441f86d20bae1e382bd05d50d4e01e85790b11058620f8160868f0d4c1a3861e81ef10ec07b468b88761bba106c43b041903f621d80fc847310ec11c468388761eca308c43b0c211a0621d86c2853710ec14d4259887609622bbc43b0aed163621d858c8aaf10ec2ab45538876154a02dc43b00b5162621d85888a8710ec2a1466b837616aa2aec55d01721cc42aec55d0cd518b629b862c8cd719ac2b686b90c5d15762ae866a8ceb06dc350455d8d821ae40db855c8ce306dc358466b8eca03122ecc0610bb117ae0de85ea8cd319dc13e866685d708f4175462d86b213ea21dc669036e1a8a1aac35509ed071626381c4838713340e140e3899a038a1f0c49d07c11006234862c85db127417642c386260b0a1f6c4b107d9067e258819e86ff1274200431b86fe0c6a08cc37f02310d961bf836486f70dfc1bd437986fe0de21c5c38b08750e361c6843a8227044c21d4117822e10ea082c1050875041e083843a86930d2421d4347868e10ea08ac11508750c46188843a86330c6421d42b1856210ea156c2ad08750e261c4843a86eb0dd421d437386e610ea1a9c35308750d661ac843a86af0d5c21d4387870e10ea29cc53908750c5618a843a86ab0d5421d45338a6610ea298c5310875043e087843a8a6f14dc21d43eb87d61d4232cc3c7047a0ea22a7c3c7047a153a325c1b906e118c617882da8c5b11bc23a87a70979059e0b382888c57119c26985dc803f145c00f848e8c3b00a416d4619868a101a307c10304f5062e0c583ce887719c40db86aa858708f416141ff870a142a073c30d0875029e05380f101ce07fa0e6c2bd078e12520b0c161039908960b082248053058401444ed82c213b220fc161083d084e0b08212875b05841d6406982c201a2116c161045906060b08180841f0584107421582c2085212fc16104bd09860b0826084b7058412d416b82c205aa13dc16104f501be0b0806e83ef05840fb406382c2018a2fec16700710dc634d80038ca2000c35840df86e2037c1c142eb861a0baa2efc17d089107360e685fc883f107c2fe40a9815217f22c2c5850bf90bbe17785fc8973177c2fe44b58f3617f21e2c3c50bf910fe21f85fc88971a3c2fe443d8e9e17f2034c0690bf9048e09185fc88771c8c2fe423d847a17f221cc43b0bf910de21e85fc87d710dc2fe439d873a17f21f4c4b50bf90f1e25c85fc87870fac2fe43c1878e17f21dfc3c10bf90ef61df85fc87530f0c2fe439b877a17f21c2c4390bf90cc61cd85fc83170fa42fe41618c3206dc30740fb898e062a07bc29f06620ea41b6833d070a03ec07b82a302c2112a304c33b0c11186e262832f09c90fee20583ae833f1334385418b83aa067a013c1a90342124401340d5832a1ef439d81eb01aa0fec0c5405d80ba01b43e2460981ee0e0a2fec675036e1aba0e2c1c50df6139a2ebc5230ed913ae246878089a71704388812d09a50bb638885c10ead0a0e37484ea8447005c1114233892e14ac1d2402380460a0c11942c38586029417645b9867e149c26142dd893a0b7428a44ed840607ec08881f687c30f8416ec40d09d90896115822505b90fb626686d884fb0fb413e4503857a1de2261c40b03b213aa200c4c3080213920f1c2af08c5073625c82bd092a065c0e640e383c6071407185028a0b12ac31d44e987ae02720f0c5b9074d070e0f081c302c6140212ec25d04c61092264c4d909ed109e12e8263084d058627f850502c213221f0c3e10e5d134e20684d281671e1405944e189d213ac2638680893f1c0c09944218e3e088a140c7a50749003e007842108221b8209ec08d09ea) (ReplayFast.packedGroup 6 0x5720a2c0830411043e087815c817b095c05e4067828a019c1174209880a0d1410442cb83ae1c72160c3df0c5506ae1ee82d280bf017c0d540e7857a039a060c3d70e221bc41ec80ad01810ae62e087110e5e10343d24293899e12120d9c1b306e103f624e84050eda16f40e440bd81a613d424681bd058202f431f814308be068a05ec2c10572034c27a84d509ae0a4c07e82a109d602f40a742c1837e034c27a81bd09aa135c33080fd0c510ae606984f509aa135c2468293056f0d743b582a104ef06fc31441f7825a10340ec82ec81f3076407c407580ea13b40c481f680eb07f430784ec8047008c03a40838572020c167425d836e170a0f3c25b04c2097c2e18185836e18a2066c21f03cd028605080cd0ee500ce04c803282a313540c2408b8012022a07ec15101f9054e0a9825c8243054c09042578bde03f2116c1530bb1079613b80fc81ab054c06a4185882e03f20c0c153084d00260a9800882bf054c270414d829a03f20a7c79101f904ee0c080fc826f054c212413582a604ea070c153029d037e0af80fc81a7107407e40cd826e03f205fc18501f9005638880d3002902a63788711059e11ec31040778ce219da035c30307ba086c2cc85c8802f0adc24d836b0996095c252852104da12f421885db0bba17942fd80e10de216cc06f80a90c4e079409a806b0706150c2ba8559002e033403b853f084202fa09ac3070869029604c82bd05b604542bc822d014a04d401440b7816a01e405b4227844e1782125c5290bbd077627b808d06c9061e25083dd0b92086c2ee84f30e22077438b4151884614d40c38151049500b60a0802c857710241d742a18c760a5e0db8634852b0f0c25a4143828603f2149c39701f90a2e0ec84d2805f0ab4017426d89fe12f207fc5570abe03fa00ec311022a0af400e426986620f1c20883f907820fbc1de425586da0ad42d240f98982146c07c836d05f61c1a108c00d000e002c1084215873a085211dc3e50a46130c38285230816112211cc517094a0f5439040e586de0392017c02f071501462f285b30bba17042ed85fb065e014430d40ed831e077c3a140a981da01ac2a940858aba02a2040c0850102083211bc18701f908ae2088470845314f4340420989ca13141bf41eb822a14dc0fe41e78722086c10e823882bb057432841e5865a0b2a02dc05b0c71077620784030de212641ee821b041613ca0c9c1d3099a1ea40c980ba839705fc3a341c1836e19ba0dac6dd003e1a9a090c489066213d4046842481fb19fc07e867f037219fc31b86b9024206dc09941af8632045405b41218352068404a81208357026402081ea832308ac05082da820f041c0b581fa82eb026416f4121832e0a4a082c3dd05a60e642ee40fd836619f206cc1910b69008e0118254813714e40fe81fb020e09ea04bc115062a02da03dc32106f100be089810500c5007e0d9807b003e125c0d8401f824201ec06c802f0242007c04b81df013606e402d409b8136194c32b81950ed5026e0ba86bd0d761da418b849301360eda02dc6470c7a0eec319402f824206e404b81af035606dc00f807b03ca079c0ee84ab0cf20db417c851f09820cfc01785ad0b5e16c42d085fb0b821c0417487bf09ca12f41f98443076a082421d8294805f0cfc260836d05f2147c0358381036a16842fd8655005e0b9417487bf00b60aec146859101fa0ed414b84bd04da1e5a0dac4c10bb617b425e84e5088e09b414b85910c1a016a00fc07b01b21aac03d8703003e06c60db8678803f06c404b81df095606dc32f873b0ada04cc00f86728363025c0ef81b1058a06dc0c541b180f606dc06c866c8317197c32783bb0cd905760db864e824306dc32d40c78e76197a03dc1b70372025c0ef81db036606bc0da8597031601ec0d880c680f7197c26c81950f721cec3de81cb024201fc03d80250b060eac0ae41b586da168436581b480d701ac1c140fd885a0a8c14581c107020cf407e41b5818e196c0d8c1950c6a06b63b5866c818f1a1c35e863d0132163204bc36d05f2147c25581b5036e025c063846908d611b424c84bb0c161814301858b0aaa0b940d883b9085e06b4111c6610cee19cc29a868e835b125c33c40c7818e025c0dc81b7036a0be428f84ab035a130411184bd0bb617ec30a818a84470f241e683d1044619e20d6c0c705c2025c0dc81b7036606d41b682f90a3e12ac30584b30bfe180411b85c10e0212f41e483cd0cb606b4111c6610cee0f3c33941ad879a18d433686670ce6026418b8229058208ea063c1b305f2147c255849b018e088c34b84c10e4e06b41504223818e03620d6c2b50936025c1b6851f0956182c2ff86050b161b2c17981ad0766154206cc49b037206dc28f86350cf20e8426087270bda1ae42b680d8818f126c04b81b9036e06d41b682f90a3e12ac0c58661018e182c39384b3046e176c33b84bd0a6a0f343348672831706dc0d9865a812f06dc0d9865b0316025c25581b5036606dc0dc847f018e19820c5c223012e12ac0da81b3036e06e423f836d0a3e182c39385db0cc20be425e8667091e0bdc1f18673067219dc0c586788447025c15a84ab036a06cc0db81b908fe0db417c851f09fa090433086630c6a031c30587270bfe18142cb85ad0bb6162c25e86cb05e60f240d68235041215442be857f071e)))) (q (q (ReplayFast.packedGroup 6 0x21a00cc71900c5001600783c30a6a00140158019030a002c20d82d9087200e427a848909060ea200cc0050056003c1e18535030a002c154841b08b6032425f8088800b14d40028185011a0032002c39d000a003c29a827d010a152c1e1808f090612fc26a800d0552106c129820f08ca116c0c1842901120934127858505e2010c00c83ad04d607f40ed81330a3e14043008701097a144c077408988520214007808f046a08f4073402b810a003c29a83c3011e00ac04480bd030a001c154841b08b610a40648489090612fc1d4823501cf06d428f830104aa070435440c98a6a023205ec535017a0aa40c28006817b0f0c29a83eb000e106c2fe84648113003c29a83c3078e112c00382a90836116c21c808900721962044c489092204f2015c00f0786098410a825b00560a5432c8439007100ae015808e810b003c04785350efe02141ae808909ea1044054834f003e0152054c0e702320baa044c535001e02141ae877f0786122424184d5042200341d48173073502163bf808f06b613ec27b82250836122c16b830d00570d3c00f861e801f14d4042877f0a6a02142898089017a023c22080a90836003c20882650016001c006802b042609dc01940878406061c0fd402b894a147c0d585db0bf615c4102802b042a178c1b084f100aa007c2d481cd031a0edc0e981df07da067c07681c304e6052414780870b0d02a629a80850a26022427a84fb091a135415b40898be20d741a686c7045613d2043c40f067a013410c827480e301c410140858a6a1aac0648087011202142a5844103ea02a41ee82228153135c29a80a9011e0bfc19d84a50a3e12f42ee86f10e22082c29a844103ea13d41fe860d0002088a064c087011214d4042808f03761aac0d9833b0d56088404784a50a3e14d4082812d017a03220d9c4d70a6a02a60ff84f6810f022426b8535010a023c36b86d3094a147c18080870cce0d2c23385dd015206ec34640a98a6a02f427b84f506560ff40544087811e147c25286d3011214d4042854b010e199a0c3c0e903e5021e04783010c4a1b5c26b831d0a6a0d2c23385dd0de21c440dd868d017a13dc27a812d065607fc1fe82c70106021c1d282e50419022629a81850a6a021404780890d5606cc1af826504360f74252851f060e06ac2ee86f10e22061c1fe857b05a1061e0d585dd0de213d40c381050eba049403f826a836714d404286ed0a6a0234246841b011e1aac0c384a50a3e0684092810501bf1ab40db8672811314d404280df0de614d404280df0ab614d404286e707ee023c22081f50a3e06ac2ee86f1011206ca0c3c32b09f5037e04786130d121a442d5868d0d2a08ac252851f04ce023c29a84fb06560a1c1b18105030e049411b80de83c70f0c0f142df8a3e129431183df081205f432180170c21024e049820905bd07de19581f704110d9615e84b8857f0af407382eb0a9e03cc15f836e823303cc1b740f78a4203da065c0cb0231057606583648147032c05140d781ae0572080c10102b90436086815c821304240ae436186c20572048c09102b90d8e1b1815c83e713f40f9437189fa14ea1b7c4fd06f50dae27e837c86af142c33d43538a1e19ea1a8c50d0cf50d26288867a86870dd433d43318a6219ea197c4370cf507c60f8867a83df07bc33d432d86ee19ea0f6c1ed0cf50ca61c2867a864b142433d43118a5e19ea185c52d0cf50bf61f4867a85f7137433d42f789b619ea179c4b70cf509fe26f867a841f13d427d832509aa09fc0058007001a083a0c3c303030d02a625080a885df12842ce40518a4e0142136c4a504d90416250810485db12641a142e983b21862043c4a1010d08ee0be823a84d31054134424b87ca092a11cc497047106ae24c81aa85cb12842e84207840e0d4a15dc3db057500be18c802e85c3130435a42c3878e0b0a0bac31502e90b4e047807681a30ca417540cf819e034402580ba8337066c273427986e619ea00bc32d002d09ae24681a681bb03740ae4167830609ac0fd4123875a080c22983bf0246059c0d0426b887205c41df4253855e0f9a0f3c1430e06079a113c1b70d6508860db86ac83ff0d440ae41dd8e561a2a0ccc491042a068c01281a083231aa435085c3057a06420a3c14702921a2a047c533011e0d243b7408f811e14cc0cc85eb0b02106c27d408f811e066629981858822135427a408f811e18b40478533030a123427a4185800e003429981850d1e02f409a81a0830b19ac047862d0c51023e20d8185011d06260c4801f09f1062639c869282670fdc2588684803b199c183801c814b06e431a401d8cce0bf4185866f0c6a029400e40fb892e148c07d83e30a8902c61268253044e1eb201dc0b1007602ba053c27b040101e6092875f026501a633380790f06057403483490d9a027a03cc079055a0fac110862880f3197403c867b03fe08f41e24079803e19bc225808d0c5101a6065866700f219ec034809e80f30b1433380bd037a1984366818903ba13d419083230cba007c33783c7047a1bfc177831304d6029c0cc800900f2069a135c23d0306114c25a83bf073a00e20c4c6cd0cce123426a84d709e218a4135827908ca0624169866f003e1972169c23d049a093c18980190086104c0d3405d816e0172085c10b02b9095e0b680b08127024c0ae420986ae) (q (ReplayFast.packedGroup 6 0x6406f8241018a008c2948009025e0bc418082f9036e1aac35c80418ed6065c0c840098032008c29484a701be0f2c20480c50722010433c800903b200ac178830105f219b433780990a0500260208679018a0064011852901be12641e5840907220224092800900f201b42dd83010be60d640c54041818a0064011852901be1024220858f06161d8427b804d0082017e0448361024a19b4180806c808300dc02f870d01cd008e2c7801901be028c0118041014a1b8c053c40d03b2149419f85f50a290296188807380ea06dc35980a50d310106185876109ee06dc3588761061608fc19080c903fa07ec1a4810302d5008e25380df079a126406280a30722163c00c8677062201d432f865d03a6063c0118679081a149401584c705e20c040cd86ab056602643bc40238cee163c18880c50cba01d432f860d0cc6129c051801901be1d8436684f5011a0cac1fe84110c520c841a6866d0602029c0928073056a19bc179831306a60d5c021844f08a6114408880410045029e35c81a9034202540cb825e814b074c19f82dc8147163c0598076810f0c2c0fe402b893210340ec8525067e00aa00ac301002901ce1c883cd05de087c10e818f09320a942db85bf0526171c2a384d101060354345406d89320f34253876680d3126425e840101d501860b2876a80bb087421e4037811a13d405284f6806b158415d40198032023c3b0858f0662037c1aa803503e2010c062811709ea13dc3558203011a0ff405f8137009a01a4022878905a61b3c034806d09420cac35c805d006e0bc41c380af06ae01fc04a848705fa09840d08391023604941d285b70b7e16842a0854705ce0c7c16780cd059900d63b0833103fa00d41a4838909ed013627a808d07f204da022c0df07ae056a01ac10703f9006600c8035085500960558024806b06fc00cc0730d6601cc31d80730cba163c05a807301be0f7c00c8045006a1ac405b8201014e02c41a18455014500d609683df081a0cc40dd852302fa0a2c2e683fb08920a64214834904f2148c0ec811506621a1435480b700c200d41c684810d560d1c27780f4808b02d42c78073066206ec02286848033037c05a812d07be103403984990b1e0cc40ed81ed010e1a6424086170d3a031402280b700321ac4291817d01fa015c23e8393072a012c02680bb038902de178831506321aac07486a0816b01cc31d80e10b1d01ce0d880f10956163c19880df036e18d408a80c5008a01840ec865f03fa080c26381f1008609ec039806d0cee173c178838b016a02dc13c8036803307c413d801881eb0bf417b832f06a103c62c7829701c30cc408a80e08033045419881f100860ac40788279003102f6206812d0e2207dc1d3821702e901860f681fc808b043c04881a900c202f40fe8009089a0114352405d80da0172078c1130d4503be1eb8405005503a61a281d905d211dc07440018bba1bc4388800081031c4418283d7080a126419a8081074500d61a2803481d3103410d840708ea0bba01ac2f50952148c2028014800f0c441e181e3006a001a073c04306a1038610181fd03e204ea06ac13f0239034e0f683508197136426480d5088903260f8804304f61be2022c06d008902f608a831904ae06ba00cc0190719017e18b805e81670c4408481fd040607c413d40b186220d241a180a6814b054c0ae40a3822a14e41c5400785fa0ca402180070109022604881a8810f1acc0ea8698810b0ca4188835080e30c340b086af0151006600c838b08c20c841b5832480d309e4179835680c7089c33c4061821e080a021c1f103de018a017c4970982145c3ce402b850612f200cc6cf0b1e031408a8539050a023c005809b040609ec22c80f500560c5400c8366805704541c5832101e615e41b34015892e0054392402787be125c15c85dd08cd002e08a809b0406060c005827a804b00340e84019813614e404780e90406053c22b81810d9e1eac29c809b00c200bc35c802704be0094226400d836e0292005c0f5005e024422681a8800f0bf424482fb05ee08441cd40058a6a001419482fd0ec20d5c003832109ed001e29a800506520bf43b0835103e209ec0f78063003200ac00382110016003410a8039078100ae00282fd0a6a1d84194835103e209ec0f78063082201c4230401988360aac230400f861a0afa002c00509ae14d427a80d3000a135c29a84f7010e080c0fd80e901120354007843903e5003e29a8085001e00ac04380890d56080c0fd80e9000a135c27b81ff065608f411a827d0a960f0c120808f08c6078c12382490032032c0b886b900d2066405983bd00fe010a044c00f005608f40c4808e810f001429a84d709ee07fc069800f005608f4042827d0786023c0c18453010e06240448491090e065c01c83bc811306840d18009004a028a043c27b0306001429a84d709ee0c8c195800f005608f411a827d010a152c1e18241011e0eb40fe80f1007601fc0c486ab012a1ae4034825f042a065c24a80438946010c0db86a880870db417c85a28057001426b8085001e14d413e83c3011e00ac1e384f502ce0064058831b0246062200cc2af08b20062015c00509ae14d427b83230056010c00785350786059c01c4043873a1e3a015c00509ae003c29a83c309ea0efc27b8327075212440698263073a10e407081cf08a6) (ReplayFast.packedGroup 6 0x5fc114400b8a6e04540f58203045a05a40f9400580ee009415080050b1e14e40fa80c5022a01d4005802b002a1aac18a80990af205b404b401581be0054001851703b21c842f987010b7617e42b785490bda17ec2b884a5081a1274002834500d6189436486bb0cce04b41ef846700921cac09483a708f2087416480e3038603fc067402b81be00540018517000a03142c785390016076439085ed0bf604542528319055a0e2c1b4878703b6026a014c21b03c2172200ac077000a023c031400580ee000c28f84a501be12640628015000a00a426081d9067e12bc17685f70b6600ac18480f9037e08e42cf866d0cce107c337402b81be12640ec8003095e17cc38085bb0bda17ec19f84a509820bb4206851f0d5600ac018865d025a0f7c16086f7074e10cc178838f042e1a841e1803306ca1922019c0990eaa0af435440318006007c0db86350cce19bc3b5848d00e100ae20680a7054a029431a4029800a00a401586ab037e19e4366834d00621b341ae8628806314d40c2402b837a1a6c0dc80288013074c0044029818a00142c782a100520a840458003003e06dc0114029818a001435985350d561dfc3b5848d047d008e336866f0ed6026415e830f032e18740d44009831e077c076800907d90016012801506760c04001851f094a037c00280270c6a037c24c8015000a076400184af0bda17ec252830100560f2411c833b09820bb428f8027081a0b1406282430cce0c4c161823d078e008c0d4858504a200fc10a402385860c4c260807f012a1dc410a82b309710016150858f002a031403183010006147c06f8535000a01d401181a90346049424686fd00d9008e18080df09320cec00184a50a3e0f3425e85dd0de2020c1c885db0a8200c40038711083201fc1538627043e008c32e8699024e0772011c30101be126419d8003094a147c1e684bd0bba1bc404183910bb6150401880070ae21afc0e9814701d900660148754802b00540de864a802b0a84062801b0b1d00261fa8192800f0cdc207805c8007000c0df842b0007163c00180c501be002424e80190a4a001c19f803907be005432086070a0a00f423385dd0de21c442e082cb0c7a09fc0f68195029a00dc32684050076008c32381250066069a01bc1ed006d00f600a82f1060e069432280a10e06050c2e2401587be0cfc0f2808700ee1014021803d0a4a127400a846f08e613942f9859b0b760b3c056823280870794180803d836e00f201cc0090032001c00180c501be163c01c80450cee013431a833f0a4a12740f28055008600f40eb84ab01dd015620280ba809b18d400180c503ca079c00c83010d55010e0f283b7035900f603086a680730c4405140078072001a008c0c5036e0042003c0190012000c0628525033a163c06f8007008a19dc202803d002a12ac1e9403d8c6a022424f866c800f0c44003403b867e0f7c292849d0602051201bc311046e07ea011c5c10e2212741404009818a002411380c50cf2002601181bf0006008c3b0858f0616023427b8019001200dc0ae81b7028618ec0f286b904bd00de01187610b1e0c2c00184f702a206dc02a4023800610ac0a182a103ca008635c857280130c2c01180bf008604ea003c2370045000e2c7801901be0024062819d00d2000c01081b707a614a424c817d07b6102409681d9067e16e4003871b047617e42f9829d0ade16ec0aa8159038e0ffc1d381630096005401e402180d200840db86b30b1e0c2c01b4021807601a4113858f0616008201dc069007303140ce80b50b1d00de0018441018a002417e858f00321d8427a8121011a013427b813706a20d5c0f881ef007201ea010c003088200643b080368037042404881a30f7a06a40cb81350036008405780dd01ae0c9c03e40078a4a0f7c206812d060e10040ec833f0a560f82001c077003201cc29280df081a01a41ef8499025a031400482fd0b1e0c44194805f000e00ec0db800303b20cfc0af85f30b761754119403b81be00642c78009018a01a4039800705fa0c44194805f0a4a10341ef8499025a02cc0ec833f02be17cc0db85bb04660c1c350400785fa0c44194840d07be0f0c003827b030607c40428349091212fc079806f065a0e6c360803b0f12026405bc0c30d5501ce03b80090b1e001411380698c5e00642c780c501be01cc33c840d016e011429280bb0cda022c04c87bd0ed606a432f8493032e1974092802903aa12ac3188068817714941d88014816f0c4432e81b90147028c31a40878622028a039c0c500120bf42c7801906161d8427a84f7000a0a14090804d026e0d441ab81f103de01ec0398037007307340cb803904d101ce32e826905120224006405f84fe034a021c0430202021a00ac3390029002600486c1001218ba011c20303f60434021400981be163c00c800900be02dc0968675060e02ec01186e3062201cc05940bb8a5204ba05bc05f018a002400c80df079a129c3338679060e1034292802b00da02c6092808880bf163c062819d0012006418587610146013402f80b1006e02d60db83d28163163c185876109ee006404c876b0e1a06a4249835106ae1134118830f00f5017e062858f0616028c3b084f507fa13dc004801901be19dc294866700be0c1c01b806d014b02643be40a3819207ec30781fc80471034292806c8013))) (q (ReplayFast.packedGroup 5 0xc002844101be102402280070016000409684c10a3a1264055800f03b200542eb8735002317cc12285bb0139003e00780110001005606f8499000a000c28e8001009e05f4096800709821104022840903b20a2c0db80570e6a1bdc3a2856704de01940258395086208bc2ca854d0aca00b2007c0db0001002605c80018006001c26080050a3a110402284a501be102404f8009018a003c07d802f0b9e07640c58499001e12f42ee860d0cc6086c00083330682020431a400f84820bc4181801d0cd9002631780c500120264333808b0ed606a424981970031002604f80c5000e0014220804501be1024001800b0cce19b400481d9003500263068663013e045400180070982001425280df0bae173c2f685f305ea15c42fd85bb0cde197400a82c3078e08f40078017085200240d480950e1e15ca004c65d0c1a198c04f8007000a000c28e8441008a037c24c812500f213a41c7821f043a002432f83c1023e17f414481e903f1005e06f8003000e130400285d70bda17ec2208045094a1d643ad82e0801f006c04f400b8982129405b4007800a000c28e84a501be0314003800b037e003c00f80170541007e0d5829f006a178a007c0db001718bc0058678800300a400080b08017027c007800b0189003e06f80050812126422080450006129428e80070356177438885e90bc615842f285b30bb617ec183809f018a1ae4060860d003603dc011400d800a000c28e8441008a007c06f400180021722003c00d0d82003c0068007018a005e113800b800a11040058002801f036c006c65d0cf2027c00380c5000a1104001800b0019001e0628007036e1acc01281b70056037c24c80050006147402786a10c2e1a743548017001e1a9a012c6b9036e00ac35086170d3a1aa400b831300821a9a003c65d000e003200fc43102f1001e062809f0006007c002851d0882011425280df09321ae4331860d0036008c1808025097a049409885db0bba031c2b885fb000e0022015c0df09320014001851d009e04b42208045094a10241b682f905aa10042ed85dd0bc609b42d085fb0e221584218860b0056072200bc00502fa037c09680030a3a110402284a509321024180801708ce176c2f385dd0bca178c2fd856f0e22001c2d9856105be04a439583a704b2092c0e582bb043e15ac21882a302f6052c30480528057072c23d82e301ca0a32012c0df000a102424c8441008a000c252851d060212f42ee87110bd2005c2f185610396001c2ed85fb08020ffc14d829100b21a0a005c5370016032c0f54015800612c4260800501be14643b685ed0bf612741c884ef02de12b406c812b0262) (q (ReplayFast.packedGroup 4 0x13a410b8009058a002c008805b062a024a005c009058a000c25280df0002001428e800f08ce178c2b0800d000e009c0968441008a1774388827109d212643958409025217a42f38569009e05f40db801f00a2081c2bb80130ac61b6a004c0df000204b400280030a3a110402284a50812002400886470052002a008c1bf0001002e0048003000a110406f8409008a001c00584a50002147400784670bc6158400683fb004e04b42ee871104e2126409485e90bce15a4027817d0c8e0ccc0db829b0ac6164c0a080668013000c002844101be102402280070012002c25280010a3a003c23385e30ac20034013812d0bba1c4413884990e5604a42f485e70ade0b040ea81d9065605f4048810b01ba011c0ab814b0ad60964199801b0b4d003e00081bf036e18ec06f80050006001c0008017037e003c004812d098214742208045017a17341fd801903b2005400885d680330004003800508820114001851d01be005c0078009017a17341fd829905e2138c104801b02160dc41c64017801e002406f8499000a000c28e8001009e129400f8309002e1b9432280a901a201c200bc2f901be001400184a50a3a000400f81b70012003c1788007037a04b404c869b003616e42f985bb09d2085c01982db057a1b52007c001037e003c34f8000801f) (ReplayFast.packedGroup 2 0x31400286cf00021ae412e800302ed000600286b90ae605dc2b68000800b1eac00040038272000600286c10006031400081e502861ae412e4003818a00040014005800218bc289865b000707940a180208003000c06f8005094a14740038001025a06ec0078467058217740ec81d50e22)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2333975 : (runProg 5 (evenMask 217) (s2333975,get4 s2333975 0) p2333975).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h60 h84 h91 h94 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2333975 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1657 u92 92),Z2758,Z3883⟩,⟨Z444,(R u101 Z1937 101),(R u57 Z2929 57),Z4001⟩,⟨Z787,(R u60 Z2235 60),Z3233,Z787⟩,⟨Z1210,Z2456,Z3649,Z1210⟩⟩,⟨⟨(R u65 Z67 65),Z1734,Z2796,Z3913⟩,⟨Z486,Z2029,(R u57 Z2954 57),(R Z4038 u91 91)⟩,⟨(R u65 Z843 65),(R u101 Z2304 101),Z3272,(R u65 Z843 65)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z2553,Z3716,(R (R (R Z1336 u92 92) u94 94) u122 122)⟩⟩,⟨⟨Z185,Z1818,Z2859,Z3946⟩,⟨Z626,(R u121 Z2100 121),(R u57 Z3106 57),Z4066⟩,⟨Z943,Z2346,Z3322,Z943⟩,⟨Z1450,Z2643,Z3784,Z1450⟩⟩,⟨⟨(R u71 Z330 71),(R u101 Z1899 101),Z2909,(R Z3984 u84 84)⟩,⟨(R u7 Z714 7),Z2170,(R u121 Z3149 121),Z4154⟩,⟨(R u7 Z1137 7),Z2374,Z3477,(R u7 Z1137 7)⟩,⟨Z1568,Z2663,Z3861,Z1568⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u37 (R u1 Z1672 1) 37),Z2766,Z3896⟩,⟨Z459,(R u101 Z1941 101),(R u121 Z2939 121),Z4020⟩,⟨Z796,(R u60 Z2242 60),Z3257,Z796⟩,⟨Z1228,Z2465,Z3665,Z1228⟩⟩,⟨⟨(R u65 Z71 65),Z1752,Z2806,Z3920⟩,⟨(R Z545 u91 91),Z2049,(R u60 (R u57 Z3002 57) 60),(R Z4042 u91 91)⟩,⟨Z868,(R u101 Z2316 101),(R u60 Z3281 60),Z868⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z2565,Z3733,(R (R (R Z1340 u92 92) u94 94) u122 122)⟩⟩,⟨⟨Z261,Z1851,Z2881,Z3952⟩,⟨(R Z651 u69 69),Z2132,(R u57 Z3116 57),Z4079⟩,⟨Z1032,Z2358,Z3339,Z1032⟩,⟨Z1487,Z2647,Z3823,Z1487⟩⟩,⟨⟨(R u7 Z341 7),(R u37 Z1906 37),(R u57 Z2915 57),(R Z3988 u84 84)⟩,⟨(R u71 Z739 71),Z2195,Z3181,(R u71 Z739 71)⟩,⟨(R u71 Z1163 71),Z2382,Z3515,(R u71 Z1163 71)⟩,⟨Z1581,Z2674,Z3866,Z1581⟩⟩⟩,⟨⟨⟨Z35,(R u101 (R u65 Z1698 65) 101),Z2781,Z3902⟩,⟨Z478,(R u37 (R u7 Z1974 7) 37),(R u121 Z2943 121),Z4025⟩,⟨Z801,Z2256,Z3261,Z801⟩,⟨(R u57 Z1251 57),(R u57 Z2490 57),Z3689,(R u57 Z1251 57)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1761,Z2815,Z3932⟩,⟨(R Z595 u92 92),Z2057,(R u57 Z3012 57),(R Z4046 u91 91)⟩,⟨Z883,Z2333,Z3300,Z883⟩,⟨(R u28 Z1349 28),(R Z2591 u122 122),Z3760,(R u28 Z1349 28)⟩⟩,⟨⟨Z287,Z1868,Z2888,(R Z3963 u91 91)⟩,⟨Z678,Z2141,(R u57 Z3124 57),Z4096⟩,⟨(R Z1075 u69 69),Z2365,Z3382,(R Z1075 u69 69)⟩,⟨Z1507,(R u60 Z2652 60),Z3830,Z1507⟩⟩,⟨⟨(R u71 Z369 71),(R u37 Z1910 37),(R u57 Z2920 57),(R Z3992 u84 84)⟩,⟨(R u71 Z748 71),Z2223,Z3192,(R u71 Z748 71)⟩,⟨(R u71 Z1172 71),Z2392,Z3589,(R u71 Z1172 71)⟩,⟨Z1589,Z2700,Z3875,Z1589⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1724,Z2790,(R Z3906 u91 91)⟩,⟨Z482,Z2011,(R u60 (R u57 Z2948 57) 60),(R Z4034 u91 91)⟩,⟨Z806,Z2267,Z3266,Z806⟩,⟨(R u121 Z1271 121),(R u121 Z2516 121),Z3708,(R u121 Z1271 121)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1787,Z2837,Z3942⟩,⟨Z599,(R u57 Z2074 57),(R u121 Z3039 121),Z4052⟩,⟨Z910,Z2341,Z3310,Z910⟩,⟨(R u60 (R u28 Z1404 28) 60),Z2616,Z3776,(R u60 (R u28 Z1404 28) 60)⟩⟩,⟨⟨(R u7 Z314 7),(R u37 (R Z1888 u5 5) 37),Z2901,(R Z3980 u84 84)⟩,⟨(R Z701 u94 94),(R Z2166 u122 122),(R u121 Z3138 121),Z4121⟩,⟨Z1102,Z2369,Z3443,Z1102⟩,⟨Z1520,Z2659,Z3854,Z1520⟩⟩,⟨⟨(R u65 Z415 65),(R u101 Z1933 101),(R u57 Z2925 57),(R Z3997 u84 84)⟩,⟨Z771,(R u60 Z2229 60),(R (R Z3209 u94 94) u122 122),Z771⟩,⟨Z1186,Z2430,Z3635,Z1186⟩,⟨(R (R Z1653 u92 92) u94 94),(R u101 Z2729 101),Z3879,(R (R Z1653 u92 92) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1658 u92 92) u94 94),Z2760,Z3884⟩,⟨Z447,(R u101 Z1938 101),(R u121 Z2935 121),Z4004⟩,⟨Z790,(R u60 Z2237 60),Z3234,Z790⟩,⟨Z1217,Z2458,Z3651,Z1217⟩⟩,⟨⟨(R u65 Z68 65),Z1735,Z2799,Z3914⟩,⟨Z488,Z2031,Z2999,(R Z4039 u91 91)⟩,⟨(R u65 Z851 65),(R u101 Z2307 101),(R u60 Z3275 60),(R u65 Z851 65)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z2562,Z3718,(R (R (R Z1337 u92 92) u94 94) u122 122)⟩⟩,⟨⟨(R Z188 u84 84),Z1819,Z2860,Z3947⟩,⟨Z628,(R u121 Z2106 121),(R u57 Z3110 57),Z4069⟩,⟨(R (R Z964 u84 84) u91 91),Z2347,Z3327,(R (R Z964 u84 84) u91 91)⟩,⟨Z1469,Z2644,Z3789,Z1469⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u101 Z1901 101),Z2910,(R Z3985 u84 84)⟩,⟨(R u7 Z720 7),Z2191,Z3158,Z4163⟩,⟨(R u7 Z1145 7),Z2375,Z3500,(R u7 Z1145 7)⟩,⟨Z1569,(R u60 Z2664 60),Z3862,Z1569⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u37 (R u1 Z1677 1) 37),Z2768,Z3898⟩,⟨Z469,(R u37 (R u7 Z1962 7) 37),(R u121 Z2940 121),Z4021⟩,⟨Z797,(R u60 Z2243 60),Z3258,Z797⟩,⟨(R Z1231 u84 84),Z2486,Z3668,(R Z1231 u84 84)⟩⟩,⟨⟨Z88,Z1753,Z2807,Z3923⟩,⟨Z546,Z2053,(R u60 (R u57 Z3003 57) 60),(R Z4043 u91 91)⟩,⟨Z871,Z2329,Z3292,Z871⟩,⟨(R u28 Z1342 28),Z2567,Z3756,(R u28 Z1342 28)⟩⟩,⟨⟨Z264,Z1853,Z2884,Z3953⟩,⟨Z652,Z2138,(R u57 Z3117 57),Z4080⟩,⟨(R Z1049 u5 5),Z2359,Z3341,(R Z1049 u5 5)⟩,⟨(R Z1495 u94 94),Z2648,Z3824,(R Z1495 u94 94)⟩⟩,⟨⟨(R u7 Z343 7),(R u37 Z1907 37),(R u57 Z2916 57),(R Z3989 u84 84)⟩,⟨(R u71 Z740 71),Z2217,Z3182,(R u71 Z740 71)⟩,⟨(R u71 Z1165 71),Z2385,Z3524,(R u71 Z1165 71)⟩,⟨Z1582,Z2679,Z3868,Z1582⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u101 (R u65 Z1703 65) 101),Z2783,Z3903⟩,⟨Z479,(R u101 (R u71 Z1997 71) 101),(R u121 Z2944 121),Z4026⟩,⟨Z802,Z2258,Z3262,Z802⟩,⟨(R u57 Z1253 57),(R u57 Z2493 57),Z3690,(R u57 Z1253 57)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1763,Z2829,Z3939⟩,⟨(R Z596 u92 92),Z2064,(R u57 Z3013 57),(R Z4048 u91 91)⟩,⟨Z895,Z2335,Z3304,Z895⟩,⟨(R u60 (R u28 Z1398 28) 60),Z2597,Z3762,(R u60 (R u28 Z1398 28) 60)⟩⟩,⟨⟨Z290,Z1869,Z2889,Z3964⟩,⟨Z683,Z2142,(R u121 Z3132 121),Z4105⟩,⟨Z1076,Z2366,Z3384,Z1076⟩,⟨Z1508,Z2654,Z3833,Z1508⟩⟩,⟨⟨(R u71 Z370 71),(R u37 Z1913 37),(R u57 Z2921 57),(R Z3993 u84 84)⟩,⟨(R u71 Z749 71),Z2224,(R Z3205 u122 122),(R u71 Z749 71)⟩,⟨(R u71 Z1174 71),Z2414,Z3613,(R u71 Z1174 71)⟩,⟨(R Z1605 u91 91),(R u37 Z2703 37),Z3876,(R Z1605 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1726,Z2793,Z3908⟩,⟨Z483,Z2022,(R u60 (R u57 Z2949 57) 60),(R Z4035 u91 91)⟩,⟨Z811,(R Z2272 u124 124),Z3267,Z811⟩,⟨(R u121 Z1279 121),(R u121 Z2525 121),Z3710,(R u121 Z1279 121)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1788,Z2839,(R Z3943 u91 91)⟩,⟨Z605,(R u57 Z2076 57),(R u60 (R u28 Z3067 28) 60),Z4053⟩,⟨(R Z913 u84 84),Z2342,(R Z3312 u124 124),(R Z913 u84 84)⟩,⟨(R u60 (R u28 Z1409 28) 60),Z2618,Z3778,(R u60 (R u28 Z1409 28) 60)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u101 Z1890 101),Z2906,(R Z3981 u84 84)⟩,⟨(R Z702 u94 94),(R Z2167 u122 122),(R u121 Z3142 121),Z4125⟩,⟨(R Z1123 u94 94),Z2370,Z3458,(R Z1123 u94 94)⟩,⟨Z1553,Z2660,Z3858,Z1553⟩⟩,⟨⟨(R u65 Z418 65),(R u101 Z1934 101),(R u57 Z2926 57),(R Z3998 u84 84)⟩,⟨Z773,Z2230,(R (R Z3210 u94 94) u122 122),Z773⟩,⟨Z1194,Z2432,Z3639,Z1194⟩,⟨(R (R Z1654 u92 92) u94 94),(R u101 Z2736 101),Z3880,(R (R Z1654 u92 92) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1659,Z2764,Z3885⟩,⟨Z455,(R u101 Z1939 101),(R u121 Z2936 121),(R Z4017 u91 91)⟩,⟨Z791,(R u60 Z2239 60),Z3235,Z791⟩,⟨Z1222,Z2460,Z3661,Z1222⟩⟩,⟨⟨(R u65 Z69 65),Z1749,Z2802,Z3915⟩,⟨Z523,Z2033,(R u60 (R u57 Z3000 57) 60),(R Z4040 u91 91)⟩,⟨Z864,(R u101 Z2310 101),(R u60 Z3276 60),Z864⟩,⟨(R (R Z1338 u92 92) u122 122),Z2563,Z3719,(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨(R Z190 u84 84),Z1829,Z2862,Z3948⟩,⟨Z635,Z2117,(R u57 Z3111 57),Z4070⟩,⟨Z993,Z2348,Z3331,Z993⟩,⟨Z1470,Z2645,Z3801,Z1470⟩⟩,⟨⟨(R u7 Z338 7),(R u101 (R Z1904 u69 69) 101),Z2911,(R Z3986 u84 84)⟩,⟨(R u7 Z722 7),Z2193,Z3179,(R u7 Z722 7)⟩,⟨(R u7 Z1149 7),Z2377,Z3501,(R u7 Z1149 7)⟩,⟨Z1571,(R u60 Z2665 60),Z3863,Z1571⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u37 (R u1 Z1678 1) 37),Z2771,(R Z3899 u84 84)⟩,⟨Z472,(R u37 (R u7 Z1971 7) 37),(R u121 Z2941 121),Z4022⟩,⟨Z798,Z2251,Z3259,Z798⟩,⟨Z1235,Z2487,Z3670,Z1235⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1758,Z2808,Z3924⟩,⟨Z587,Z2054,(R u57 Z3010 57),(R Z4044 u91 91)⟩,⟨Z877,Z2330,Z3294,Z877⟩,⟨(R u28 Z1344 28),(R Z2588 u122 122),Z3758,(R u28 Z1344 28)⟩⟩,⟨⟨Z267,Z1865,Z2885,Z3956⟩,⟨Z653,Z2139,(R u57 Z3118 57),Z4088⟩,⟨Z1054,Z2361,Z3353,Z1054⟩,⟨(R Z1496 u94 94),(R u60 Z2649 60),Z3827,(R Z1496 u94 94)⟩⟩,⟨⟨(R u71 Z366 71),(R u37 Z1908 37),(R u57 Z2917 57),(R Z3990 u84 84)⟩,⟨(R u71 Z742 71),Z2220,Z3183,(R u71 Z742 71)⟩,⟨(R u71 Z1169 71),Z2388,Z3531,(R u71 Z1169 71)⟩,⟨Z1583,Z2685,Z3873,Z1583⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u101 (R u65 Z1704 65) 101),Z2784,Z3904⟩,⟨Z480,(R u101 (R u71 Z1999 71) 101),(R (R u121 Z2945 121) u122 122),Z4028⟩,⟨Z803,Z2262,Z3264,Z803⟩,⟨(R u121 Z1268 121),(R u57 Z2497 57),Z3691,(R u121 Z1268 121)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1765,Z2832,(R Z3940 u84 84)⟩,⟨(R Z597 u92 92),(R u57 Z2067 57),(R u121 Z3036 121),(R Z4049 u91 91)⟩,⟨Z899,Z2336,Z3305,Z899⟩,⟨(R u60 (R u28 Z1401 28) 60),Z2600,Z3763,(R u60 (R u28 Z1401 28) 60)⟩⟩,⟨⟨Z291,Z1870,Z2895,Z3967⟩,⟨Z685,Z2143,(R u121 Z3136 121),Z4106⟩,⟨Z1098,Z2367,Z3385,Z1098⟩,⟨Z1509,(R u60 Z2655 60),Z3835,Z1509⟩⟩,⟨⟨Z386,Z1931,(R u57 Z2923 57),(R Z3994 u84 84)⟩,⟨(R u71 Z751 71),(R u60 Z2226 60),(R (R Z3206 u94 94) u122 122),(R u71 Z751 71)⟩,⟨(R u71 Z1175 71),Z2418,Z3620,(R u71 Z1175 71)⟩,⟨Z1606,(R u37 Z2716 37),Z3877,Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1729,Z2794,Z3910⟩,⟨Z484,Z2025,(R u57 Z2951 57),(R Z4036 u91 91)⟩,⟨Z833,Z2276,(R u60 Z3269 60),Z833⟩,⟨Z1288,(R u121 Z2529 121),Z3712,Z1288⟩⟩,⟨⟨Z163,Z1799,Z2843,Z3944⟩,⟨Z609,(R u121 Z2093 121),(R u60 Z3073 60),Z4056⟩,⟨Z921,Z2344,Z3319,Z921⟩,⟨(R u60 (R u28 Z1412 28) 60),Z2641,Z3780,(R u60 (R u28 Z1412 28) 60)⟩⟩,⟨⟨(R u71 Z320 71),(R u101 Z1891 101),Z2907,(R (R Z3982 u84 84) u91 91)⟩,⟨(R Z704 u94 94),(R Z2168 u122 122),(R u121 Z3143 121),Z4132⟩,⟨(R Z1126 u94 94),Z2372,Z3469,(R Z1126 u94 94)⟩,⟨Z1560,(R u60 Z2661 60),Z3859,Z1560⟩⟩,⟨⟨(R u65 Z424 65),(R u101 Z1935 101),(R u57 Z2927 57),Z3999⟩,⟨Z779,(R u60 Z2231 60),Z3211,Z779⟩,⟨Z1195,Z2434,Z3644,Z1195⟩,⟨(R (R Z1655 u92 92) u94 94),Z2753,Z3881,(R (R Z1655 u92 92) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u37 (R u1 Z1666 1) 37),Z2765,Z3895⟩,⟨Z458,(R u101 Z1940 101),(R u121 Z2938 121),Z4018⟩,⟨Z794,(R u60 Z2240 60),Z3236,Z794⟩,⟨Z1223,Z2462,Z3663,Z1223⟩⟩,⟨⟨(R u65 Z70 65),Z1751,Z2804,Z3916⟩,⟨(R Z540 u91 91),Z2034,(R u60 (R u57 Z3001 57) 60),(R Z4041 u91 91)⟩,⟨Z865,(R u101 Z2311 101),Z3278,Z865⟩,⟨(R (R Z1339 u94 94) u122 122),Z2564,Z3722,(R (R Z1339 u94 94) u122 122)⟩⟩,⟨⟨Z247,Z1849,Z2871,Z3951⟩,⟨(R Z647 u69 69),Z2126,(R u57 Z3112 57),Z4072⟩,⟨Z1028,Z2356,Z3337,Z1028⟩,⟨Z1485,Z2646,Z3820,Z1485⟩⟩,⟨⟨(R u7 Z340 7),Z1905,(R u57 Z2914 57),(R Z3987 u84 84)⟩,⟨(R u71 Z736 71),Z2194,Z3180,(R u71 Z736 71)⟩,⟨(R u71 Z1161 71),Z2380,Z3509,(R u71 Z1161 71)⟩,⟨Z1572,(R u60 Z2667 60),Z3864,Z1572⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u101 (R u65 Z1692 65) 101),Z2772,(R Z3900 u84 84)⟩,⟨Z476,(R u37 (R u7 Z1973 7) 37),(R u121 Z2942 121),Z4024⟩,⟨Z800,Z2253,Z3260,Z800⟩,⟨(R u57 Z1248 57),Z2488,Z3675,(R u57 Z1248 57)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1760,Z2811,Z3928⟩,⟨(R Z593 u92 92),Z2056,(R u57 Z3011 57),(R Z4045 u91 91)⟩,⟨Z880,Z2332,Z3299,Z880⟩,⟨(R u28 Z1347 28),(R Z2589 u122 122),Z3759,(R u28 Z1347 28)⟩⟩,⟨⟨(R Z269 u5 5),Z1867,Z2886,(R Z3960 u84 84)⟩,⟨Z675,Z2140,(R u57 Z3123 57),Z4092⟩,⟨(R Z1072 u69 69),Z2362,Z3372,(R Z1072 u69 69)⟩,⟨(R Z1498 u94 94),Z2651,Z3829,(R Z1498 u94 94)⟩⟩,⟨⟨(R u71 Z368 71),(R u37 Z1909 37),(R u57 Z2919 57),(R Z3991 u84 84)⟩,⟨(R u71 Z745 71),Z2222,Z3184,(R u71 Z745 71)⟩,⟨(R u71 Z1171 71),Z2389,Z3534,(R u71 Z1171 71)⟩,⟨Z1588,(R (R Z2699 u84 84) u124 124),Z3874,Z1588⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1712,Z2788,(R Z3905 u91 91)⟩,⟨Z481,(R u101 (R u71 Z2000 71) 101),(R u60 (R u57 Z2947 57) 60),Z4032⟩,⟨Z804,Z2264,(R u60 Z3265 60),Z804⟩,⟨(R u121 Z1270 121),(R u57 Z2503 57),Z3707,(R u121 Z1270 121)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1773,Z2833,Z3941⟩,⟨(R Z598 u92 92),(R u57 Z2070 57),(R u121 Z3037 121),Z4051⟩,⟨Z907,Z2340,Z3306,Z907⟩,⟨(R u60 (R u28 Z1403 28) 60),Z2615,Z3775,(R u60 (R u28 Z1403 28) 60)⟩⟩,⟨⟨(R Z296 u69 69),(R u37 Z1875 37),Z2898,Z3971⟩,⟨(R Z699 u94 94),(R Z2164 u122 122),(R u121 Z3137 121),Z4108⟩,⟨Z1099,Z2368,Z3386,Z1099⟩,⟨Z1510,(R u60 Z2658 60),Z3837,Z1510⟩⟩,⟨⟨(R u1 Z392 1),(R u101 Z1932 101),(R u57 Z2924 57),(R Z3995 u84 84)⟩,⟨Z762,Z2228,(R (R Z3207 u94 94) u122 122),Z762⟩,⟨Z1182,Z2427,Z3633,Z1182⟩,⟨Z1640,Z2722,Z3878,Z1640⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1732,Z2795,Z3912⟩,⟨Z485,Z2028,(R u57 Z2952 57),(R Z4037 u91 91)⟩,⟨(R u65 Z840 65),Z2299,(R u60 Z3270 60),(R u65 Z840 65)⟩,⟨Z1322,Z2544,Z3713,Z1322⟩⟩,⟨⟨Z182,Z1813,Z2856,Z3945⟩,⟨(R Z620 u5 5),(R u121 Z2096 121),Z3105,Z4059⟩,⟨Z932,Z2345,Z3321,Z932⟩,⟨(R u60 (R u28 Z1414 28) 60),Z2642,Z3782,(R u60 (R u28 Z1414 28) 60)⟩⟩,⟨⟨(R u71 Z321 71),(R u101 Z1898 101),Z2908,(R Z3983 u84 84)⟩,⟨(R u7 Z713 7),(R Z2169 u122 122),(R u121 Z3144 121),Z4134⟩,⟨(R Z1128 u94 94),Z2373,Z3472,(R Z1128 u94 94)⟩,⟨Z1566,(R u60 Z2662 60),Z3860,Z1566⟩⟩,⟨⟨Z440,(R u101 Z1936 101),(R u57 Z2928 57),(R Z4000 u91 91)⟩,⟨Z783,Z2234,Z3232,Z783⟩,⟨Z1198,Z2435,Z3645,Z1198⟩,⟨(R Z1656 u94 94),Z2754,Z3882,(R Z1656 u94 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2333975 ok2333975)
