import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2472821 : Store4 := (node (node (node (node (node (lf 286739) (lf 91882494649641645491191824) (lf 7047028777) (lf 286739)) (node (lf 10403094675) (lf 69823350956079) (lf 2023651) (lf 10403094675)) (node (lf 6375596059) (lf 181426532859980) (lf 3326231) (lf 6375596059)) (node (lf 127005875364007) (lf 53332555702301) (lf 3285391) (lf 127005875364007))) (node (node (lf 22541666164741) (lf 1499191) (lf 15906726059) (lf 22541666164741)) (node (lf 1237015) (lf 105015911309471) (lf 2089087) (lf 1237015)) (node (lf 53328528777233) (lf 1712209) (lf 3457327) (lf 53328528777233)) (node (lf 8560118005452542083208) (lf 1008928926708973726) (lf 3359103) (lf 8560118005452542083208))) (node (node (lf 95117487743109) (lf 3825655849) (lf 16175177901) (lf 95117487743109)) (node (lf 18143619768329) (lf 1153027620231119008) (lf 70927023611969) (lf 18143619768329)) (node (lf 11476983971) (lf 9076798002144061571270) (lf 3547567) (lf 11476983971)) (node (lf 59927477723173) (lf 1859747) (lf 131952670539816) (lf 59927477723173))) (node (node (lf 5435957261) (lf 1414164371881811994) (lf 140203773485287) (lf 5435957261)) (node (lf 981871590655615122) (lf 57729796874311) (lf 3350935) (lf 981871590655615122)) (node (lf 1384613) (lf 123159866687640) (lf 3490135) (lf 1384613)) (node (lf 16040468655) (lf 1612349146718330918) (lf 139652339056726) (lf 16040468655)))) (node (node (node (lf 1335443) (lf 97318390276241) (lf 15638257833) (lf 1335443)) (node (lf 14161240211) (lf 69823216705583) (lf 17114783975) (lf 14161240211)) (node (lf 10805829783) (lf 15705260236) (lf 3195163) (lf 10805829783)) (node (lf 1384489) (lf 15101305037) (lf 3457393) (lf 1384489))) (node (node (lf 92919001325701) (lf 1396146674501730326) (lf 62129722466349) (lf 92919001325701)) (node (lf 30238650327059) (lf 140200551833775) (lf 141304358953151) (lf 30238650327059)) (node (lf 53330676293649) (lf 62128917192777) (lf 3473719) (lf 53330676293649)) (node (lf 10994736881380318601250) (lf 106390194929471084095537184) (lf 3473791) (lf 10994736881380318601250))) (node (node (lf 95118293049477) (lf 4362543129) (lf 1957999) (lf 95118293049477)) (node (lf 7969714099905612644488) (lf 178125984563269) (lf 70926084087873) (lf 7969714099905612644488)) (node (lf 24741763391523) (lf 9076798002144061472918) (lf 3211591) (lf 24741763391523)) (node (lf 90673421238059478307651596) (lf 15906660549) (lf 1572928) (lf 90673421238059478307651596))) (node (node (lf 5436219409) (lf 12550750362) (lf 1974385) (lf 5436219409)) (node (lf 51131384569877) (lf 99135754527527676485877768) (lf 3547567) (lf 51131384569877)) (node (lf 11611185285) (lf 6376104027) (lf 3342687) (lf 11611185285)) (node (lf 12819226791) (lf 9076870068535266394278) (lf 12819226791) (lf 12819226791)))) (node (node (node (lf 78582687194285503361908741) (lf 8855301943827497320616) (lf 16175145161) (lf 78582687194285503361908741)) (node (lf 86321931657363) (lf 106115691405487) (lf 16577781943) (lf 86321931657363)) (node (lf 14966579355) (lf 6241755205) (lf 3326241) (lf 14966579355)) (node (lf 26940786647049) (lf 1826911) (lf 3424633) (lf 26940786647049))) (node (node (lf 110512261177481) (lf 1107989974287311014) (lf 16175177963) (lf 110512261177481)) (node (lf 10256777044239291965458) (lf 1581121) (lf 1153061708849987774) (lf 10256777044239291965458)) (node (lf 106113677910169) (lf 12396716465226405969936) (lf 3522875) (lf 106113677910169)) (node (lf 129205167038635) (lf 141302345490653) (lf 100065759117336) (lf 129205167038635))) (node (node (lf 918828892453707908) (lf 12416639129) (lf 62129856897071) (lf 918828892453707908)) (node (lf 50031738724379) (lf 112163609419908) (lf 141304358772929) (lf 50031738724379)) (node (lf 11342749859) (lf 53332287348761) (lf 3457353) (lf 11342749859)) (node (lf 1062944631225090188) (lf 129757943185572) (lf 139650862661696) (lf 1062944631225090188))) (node (node (lf 14026940557) (lf 1564735) (lf 111225898279995991999184944) (lf 14026940557)) (node (lf 720662262378037388) (lf 128107668906183) (lf 3162383) (lf 720662262378037388)) (node (lf 30239724216359) (lf 14832853203) (lf 3514795) (lf 30239724216359)) (node (lf 35737416622121) (lf 9076870067985174806694) (lf 35737416622121) (lf 35737416622121)))) (node (node (node (lf 13221666949) (lf 1507476) (lf 7315742763) (lf 13221666949)) (node (lf 10537345173) (lf 140200686117047) (lf 17181802716) (lf 10537345173)) (node (lf 53328528793625) (lf 15906480325) (lf 3522857) (lf 53328528793625)) (node (lf 89464347826477860678565896) (lf 12913153249393756520478) (lf 3539321) (lf 89464347826477860678565896))) (node (node (lf 42332338626565) (lf 1515577) (lf 1974509) (lf 42332338626565)) (node (lf 118209782161559) (lf 96718788228421268019740704) (lf 8658083937) (lf 118209782161559)) (node (lf 123708011454617) (lf 119861130453138) (lf 3440961) (lf 123708011454617)) (node (lf 1053944579064430763) (lf 141302345474209) (lf 139648178307096) (lf 1053944579064430763))) (node (node (lf 1433759) (lf 12953526425) (lf 13503584177088541573166) (lf 1433759)) (node (lf 120409073885339) (lf 179227241136199) (lf 1157564758318907584) (lf 120409073885339)) (node (lf 11611218085) (lf 6510288921) (lf 3178833) (lf 11611218085)) (node (lf 7449468967) (lf 1892455) (lf 1884262) (lf 7449468967))) (node (node (lf 7674638256168252833928) (lf 69823350956091) (lf 141303419363565) (lf 7674638256168252833928)) (node (lf 990879889489035404) (lf 8560262142083443753096) (lf 3293455) (lf 990879889489035404)) (node (lf 127004935774371) (lf 14698569883) (lf 3178857) (lf 127004935774371)) (node (lf 35737416572945) (lf 7047274537) (lf 35737416572945) (lf 35737416572945))))) (node (node (node (node (lf 141839281831940) (lf 97318524526761) (lf 13282160193960348811304) (lf 141839281831940)) (node (lf 14161191059) (lf 34638576148527) (lf 2023635) (lf 14161191059)) (node (lf 6375596055) (lf 1794253) (lf 3424537) (lf 6375596055)) (node (lf 819750800968704162) (lf 1567303803656044572) (lf 3309935) (lf 819750800968704162))) (node (node (lf 22541666230281) (lf 34638307581975) (lf 16040943787) (lf 22541666230281)) (node (lf 30238247673875) (lf 140200551866551) (lf 1720445434923434078) (lf 30238247673875)) (node (lf 53330676293661) (lf 53331750395977) (lf 3309873) (lf 53330676293661)) (node (lf 8560118009301034107016) (lf 1144037465621479582) (lf 3383707) (lf 8560118009301034107016))) (node (node (lf 95118293082253) (lf 3825655833) (lf 1941709) (lf 95118293082253)) (node (lf 84628054252200188107210772) (lf 1153027620231053472) (lf 8657969249) (lf 84628054252200188107210772)) (node (lf 15235113123) (lf 8191327264458147414166) (lf 3178821) (lf 15235113123)) (node (lf 90671650296583557193433100) (lf 15772475619) (lf 1409068) (lf 90671650296583557193433100))) (node (node (lf 5435957257) (lf 1414163272302936090) (lf 1080995317913796782) (lf 5435957257)) (node (lf 1286173) (lf 44535120453641) (lf 3375365) (lf 1286173)) (node (lf 11342749829) (lf 119311374549144) (lf 3391835) (lf 11342749829)) (node (lf 11745452199) (lf 1612345848116068390) (lf 139653010145376) (lf 11745452199)))) (node (node (node (lf 10872832132) (lf 132503030833321) (lf 132506789404873) (lf 10872832132)) (node (lf 945840594210685075) (lf 69823216705567) (lf 17114783959) (lf 945840594210685075)) (node (lf 12819112095) (lf 1679437) (lf 3522845) (lf 12819112095)) (node (lf 57727112241189) (lf 15101304989) (lf 3482023) (lf 57727112241189))) (node (node (lf 110511187370117) (lf 11437260579666835849238) (lf 1639371844329750572) (lf 110511187370117)) (node (lf 47832446984211) (lf 140200551833759) (lf 141304358887615) (lf 47832446984211)) (node (lf 87045020344130017658339344) (lf 53331750363153) (lf 3506487) (lf 87045020344130017658339344)) (node (lf 102816082665643) (lf 106390194929471084095471648) (lf 3506559) (lf 102816082665643))) (node (node (lf 112711552966797) (lf 3825541145) (lf 62129856929895) (lf 112711552966797)) (node (lf 7969822186296669536392) (lf 178125984538628) (lf 17249067249) (lf 7969822186296669536392)) (node (lf 24741763391493) (lf 9076798001593970114710) (lf 3227975) (lf 24741763391493)) (node (lf 90673421238059478307602444) (lf 15906709701) (lf 117660629778496) (lf 90673421238059478307602444))) (node (node (lf 9731940489) (lf 35738222026797) (lf 62129856716849) (lf 9731940489)) (node (lf 85837127537679366701088780) (lf 114912455614661) (lf 3383707) (lf 85837127537679366701088780)) (node (lf 1351813) (lf 6376087579) (lf 3375457) (lf 1351813)) (node (lf 16040452263) (lf 8781695141208057757862) (lf 16040452263) (lf 16040452263)))) (node (node (node (lf 13221568645) (lf 8855234388183685070992) (lf 16175145129) (lf 13221568645)) (node (lf 10268876947) (lf 106115691405471) (lf 16577650871) (lf 10268876947)) (node (lf 12819095703) (lf 14027432133) (lf 3195173) (lf 12819095703)) (node (lf 89464347826477860678582308) (lf 69825498701915) (lf 3449251) (lf 89464347826477860678582308))) (node (node (lf 110512261243017) (lf 1107989974287310998) (lf 1941739) (lf 110512261243017)) (node (lf 100615582834835) (lf 96716463925156082222497824) (lf 1153061708313116862) (lf 100615582834835)) (node (lf 88521223381137) (lf 132506252353737) (lf 3350935) (lf 88521223381137)) (node (lf 129205167055019) (lf 123710025212065) (lf 105563317338136) (lf 129205167055019))) (node (node (lf 148437157003280) (lf 106115288719513) (lf 69826572574767) (lf 148437157003280)) (node (lf 10404368998033204142098) (lf 1630279) (lf 17248952545) (lf 10404368998033204142098)) (node (lf 11342749859) (lf 5973401625) (lf 3490121) (lf 11342749859)) (node (lf 1062946280693858444) (lf 127558517031076) (lf 1638472) (lf 1062946280693858444))) (node (node (lf 10805715081) (lf 35738356244535) (lf 111225898279995991998988336) (lf 10805715081)) (node (lf 990879889489084564) (lf 119310502125705) (lf 3211535) (lf 990879889489084564)) (node (lf 56628003282983) (lf 14832853147) (lf 3359079) (lf 56628003282983)) (node (lf 35737416605737) (lf 1908841) (lf 35737416605737) (lf 35737416605737)))) (node (node (node (lf 13221798021) (lf 12349374612) (lf 7449960491) (lf 13221798021)) (node (lf 10268876933) (lf 140200686117039) (lf 2097388) (lf 10268876933)) (node (lf 53330676293663) (lf 15906611405) (lf 3195179) (lf 53330676293663)) (node (lf 6789194545579406164104) (lf 140202833862875) (lf 3187075) (lf 6789194545579406164104))) (node (node (lf 24740957921293) (lf 35737953558569) (lf 16175177933) (lf 24740957921293)) (node (lf 118209782145171) (lf 96718788228420168508112928) (lf 8658083905) (lf 118209782145171)) (node (lf 8264866511433774596240) (lf 52232775720983) (lf 3473729) (lf 8264866511433774596240)) (node (lf 1053944578930204834) (lf 8302034753247350751392) (lf 1277980) (lf 1053944578930204834))) (node (node (lf 11678236816) (lf 12416524441) (lf 13503584176538450182190) (lf 11678236816)) (node (lf 102815008776339) (lf 127008023060679) (lf 3195139) (lf 102815008776339)) (node (lf 95119098552453) (lf 5973286937) (lf 3244369) (lf 95119098552453)) (node (lf 91277957943850287122169894) (lf 61029942616103) (lf 1966192) (lf 91277957943850287122169894))) (node (node (lf 1204243) (lf 35738356211759) (lf 141303419314353) (lf 1204243)) (node (lf 1302559) (lf 745549) (lf 3326223) (lf 1302559)) (node (lf 100617059377319) (lf 999920078253867162) (lf 3457387) (lf 100617059377319)) (node (lf 62126769446953) (lf 7584161865) (lf 62126769446953) (lf 62126769446953))))) (node (node (node (node (lf 1204357) (lf 132503030849709) (lf 16175145191) (lf 1204357)) (node (lf 10403111059) (lf 34638576148511) (lf 1859795) (lf 10403111059)) (node (lf 6375858207) (lf 1925325) (lf 3490073) (lf 6375858207)) (node (lf 1035923583082487970) (lf 15101305051) (lf 3375473) (lf 1035923583082487970))) (node (node (lf 40134926082057) (lf 1396149973103861798) (lf 1071986469458690218) (lf 40134926082057)) (node (lf 30238650343447) (lf 140200551866543) (lf 1720445434923434046) (lf 30238650343447)) (node (lf 53328528744465) (lf 62128917192781) (lf 3359031) (lf 53328528744465)) (node (lf 1400875) (lf 1843297) (lf 3408255) (lf 1400875))) (node (node (lf 112710479126669) (lf 35737953443865) (lf 1941677) (lf 112710479126669)) (node (lf 84628054252200188107210760) (lf 1153027619828400288) (lf 8657969217) (lf 84628054252200188107210760)) (node (lf 1017906985415508131) (lf 9076798002144061571222) (lf 3195205) (lf 1017906985415508131)) (node (lf 90673421238059478307651620) (lf 15504007331) (lf 1490998) (lf 90673421238059478307651620))) (node (node (lf 3288604689) (lf 12752216234) (lf 1144046262788374702) (lf 3288604689)) (node (lf 51129237069845) (lf 48933703852041) (lf 3449251) (lf 51129237069845)) (node (lf 11611185285) (lf 123159866572952) (lf 3195229) (lf 11611185285)) (node (lf 12819226795) (lf 13208364209916567142438) (lf 139654083887216) (lf 12819226795)))) (node (node (node (lf 2483101701) (lf 132503030833297) (lf 132506789404841) (lf 2483101701)) (node (lf 1220629) (lf 69823216672815) (lf 17114783927) (lf 1220629)) (node (lf 10671579287) (lf 6241787981) (lf 3522847) (lf 10671579287)) (node (lf 57727649128487) (lf 14832738461) (lf 3252619) (lf 57727649128487))) (node (node (lf 92919001391241) (lf 135802505339063) (lf 1639371844329504812) (lf 92919001391241)) (node (lf 47832447049751) (lf 9371810785588751483038) (lf 1153061708850118878) (lf 47832447049751)) (node (lf 87046201075363972919820304) (lf 62128917192721) (lf 3522871) (lf 87046201075363972919820304)) (node (lf 102815948431523) (lf 106390194929471083827036192) (lf 3539327) (lf 102815948431523))) (node (node (lf 918820095555379332) (lf 12953526455) (lf 69826572574827) (lf 918820095555379332)) (node (lf 7969822190145161560200) (lf 13758963909) (lf 17249067233) (lf 7969822190145161560200)) (node (lf 1315075282931302404) (lf 1777753) (lf 3342663) (lf 1315075282931302404)) (node (lf 130303739076749) (lf 15906414757) (lf 123158187999296) (lf 130303739076749))) (node (node (lf 10805715085) (lf 35738222026781) (lf 62129722695761) (lf 10805715085)) (node (lf 121506572230805) (lf 119310502125765) (lf 3227913) (lf 121506572230805)) (node (lf 1368103) (lf 1558297154291458074) (lf 3440993) (lf 1368103)) (node (lf 16040583343) (lf 9076843046387410583718) (lf 16040583343) (lf 16040583343)))) (node (node (node (lf 10000375941) (lf 8855301943827363070096) (lf 15638012073) (lf 10000375941)) (node (lf 10537312403) (lf 106115691372719) (lf 1693423835615526968) (lf 10537312403)) (node (lf 14966579351) (lf 14832771277) (lf 3375401) (lf 14966579351)) (node (lf 89464347826474012186542088) (lf 69825498701911) (lf 3473785) (lf 89464347826474012186542088))) (node (node (lf 1155085) (lf 1107986675685179542) (lf 15906726061) (lf 1155085)) (node (lf 118207768879251) (lf 96718788228421268288241712) (lf 1148553160883421374) (lf 118207768879251)) (node (lf 123705863938193) (lf 14698602707) (lf 3375425) (lf 123705863938193)) (node (lf 129205167022243) (lf 141302345474265) (lf 1245208) (lf 129205167022243))) (node (node (lf 1302673) (lf 101717107875993) (lf 69826438324327) (lf 1302673)) (node (lf 102815008792731) (lf 179226167279687) (lf 17248952513) (lf 102815008792731)) (node (lf 11611185315) (lf 6510288969) (lf 3195211) (lf 11611185315)) (node (lf 1433647) (lf 129757540286628) (lf 1753174) (lf 1433647))) (node (node (lf 11879456905) (lf 35738356244527) (lf 111225898279995991730552880) (lf 11879456905)) (node (lf 990879889489084556) (lf 114912455598217) (lf 3244303) (lf 990879889489084556)) (node (lf 56628540153895) (lf 14967070931) (lf 3457383) (lf 56628540153895)) (node (lf 62125695672361) (lf 7584161895) (lf 62125695672361) (lf 62125695672361)))) (node (node (node (lf 7231862348606289805445) (lf 1343636) (lf 1630363545496281130) (lf 7231862348606289805445)) (node (lf 10537312389) (lf 140200686117023) (lf 2097372) (lf 10537312389)) (node (lf 35736342732825) (lf 14832738445) (lf 3391789) (lf 35736342732825)) (node (lf 8560118009301034123428) (lf 140202833862871) (lf 3219847) (lf 8560118009301034123428))) (node (node (lf 24740957888517) (lf 4362543159) (lf 16175177901) (lf 24740957888517)) (node (lf 819742003801809042) (lf 141300197744825) (lf 70927023743073) (lf 819742003801809042)) (node (lf 11208532131) (lf 1540282755513507910) (lf 3506497) (lf 11208532131)) (node (lf 1417261) (lf 1892579) (lf 100066832859176) (lf 1417261))) (node (node (lf 1187857) (lf 864792845495894168) (lf 132507192090855) (lf 1187857)) (node (lf 120409073901723) (lf 14362935495) (lf 3227907) (lf 120409073901723)) (node (lf 11611218085) (lf 119311441666201) (lf 3342673) (lf 11611218085)) (node (lf 11879702695) (lf 57731273252903) (lf 2080894) (lf 11879702695))) (node (node (lf 1812127763) (lf 35738356211743) (lf 9445818464107210014928) (lf 1812127763)) (node (lf 2214846487) (lf 876621) (lf 3195157) (lf 2214846487)) (node (lf 127005875314855) (lf 1810525) (lf 3195245) (lf 127005875314855)) (node (lf 62125695639569) (lf 7584161833) (lf 62125695639569) (lf 62125695639569))))) (node (node (node (node (lf 1335429) (lf 132503030849705) (lf 15638257865) (lf 1335429)) (node (lf 14161207443) (lf 69823216705591) (lf 16510632146) (lf 14161207443)) (node (lf 86441664369572614550798358) (lf 1925339) (lf 3522841) (lf 86441664369572614550798358)) (node (lf 1035927981531652258) (lf 14832853149) (lf 3441009) (lf 1035927981531652258))) (node (node (lf 9740205143287027277828) (lf 1396149973103861782) (lf 1941613) (lf 9740205143287027277828)) (node (lf 47832447000599) (lf 140200551866527) (lf 1720445434923302974) (lf 47832447000599)) (node (lf 53330676293657) (lf 53331750395921) (lf 3424567) (lf 53330676293657)) (node (lf 10994520702001000833058) (lf 106390194929471084095537232) (lf 3441023) (lf 10994520702001000833058))) (node (node (lf 112711552868493) (lf 4362543145) (lf 15906480301) (lf 112711552868493)) (node (lf 6789122479188201341064) (lf 1613893) (lf 8657838145) (lf 6789122479188201341064)) (node (lf 1351717) (lf 9076770979996205891734) (lf 3162439) (lf 1351717)) (node (lf 90673421184014633310388236) (lf 15772442787) (lf 1523770) (lf 90673421184014633310388236))) (node (node (lf 5436088337) (lf 12752216218) (lf 1144045712696983726) (lf 5436088337)) (node (lf 33537319477269) (lf 99135754527527676485877828) (lf 3457285) (lf 33537319477269)) (node (lf 1417381) (lf 1794139) (lf 3318163) (lf 1417381)) (node (lf 16040452267) (lf 9076870068535266394310) (lf 16040452267) (lf 16040452267)))) (node (node (node (lf 4630585349) (lf 106114751733905) (lf 128108608430249) (lf 4630585349)) (node (lf 1243008891927830546) (lf 69823216672799) (lf 16577781975) (lf 1243008891927830546)) (node (lf 12819095707) (lf 7315529805) (lf 3178785) (lf 12819095707)) (node (lf 57727112241161) (lf 1008927827197264028) (lf 3375481) (lf 57727112241161))) (node (node (lf 110511187435657) (lf 101717107859607) (lf 16175177963) (lf 110511187435657)) (node (lf 10256777031044749778962) (lf 9371810785588483047582) (lf 1153061708850118846) (lf 10256777031044749778962)) (node (lf 88521357631641) (lf 12396644407632368042000) (lf 3359035) (lf 88521357631641)) (node (lf 129204227498147) (lf 106390194929469984315408416) (lf 92369177608216) (lf 129204227498147))) (node (node (lf 918828891648401540) (lf 12416639145) (lf 69826572574823) (lf 918828891648401540)) (node (lf 1269787) (lf 13490495621) (lf 17249067201) (lf 1269787)) (node (lf 95119098552483) (lf 6510288983) (lf 3424585) (lf 95119098552483)) (node (lf 1062946280693907620) (lf 129757943185604) (lf 131954281152576) (lf 1062946280693907620))) (node (node (lf 11879456909) (lf 35738221912093) (lf 111225898279995991999184976) (lf 11879456909)) (node (lf 121506572181645) (lf 110514274869385) (lf 3326217) (lf 121506572181645)) (node (lf 30239321546787) (lf 14967087323) (lf 3490145) (lf 30239321546787)) (node (lf 1450033) (lf 9076870068535266164902) (lf 1450033) (lf 1450033)))) (node (node (node (lf 11074183301) (lf 1507492) (lf 7449976939) (lf 11074183301)) (node (lf 86321931657349) (lf 106115691372703) (lf 17248919773) (lf 86321931657349)) (node (lf 1318945) (lf 14832738501) (lf 3424553) (lf 1318945)) (node (lf 89464347826477860678582280) (lf 69825498701855) (lf 3506553) (lf 89464347826477860678582280))) (node (node (lf 15944059559941) (lf 1107989974220062870) (lf 15906726061) (lf 15944059559941)) (node (lf 100615985504407) (lf 96718788228421268288241696) (lf 2105473) (lf 100615985504407)) (node (lf 106113677861009) (lf 14430134419) (lf 3408193) (lf 106113677861009)) (node (lf 1053937981860438178) (lf 141302345474257) (lf 117657945423896) (lf 1053937981860438178))) (node (node (lf 1433745) (lf 12953526441) (lf 69826438291503) (lf 1433745)) (node (lf 102814874558611) (lf 179227241021511) (lf 17248821441) (lf 102814874558611)) (node (lf 1351843) (lf 53332287234073) (lf 3244363) (lf 1351843)) (node (lf 3154468903) (lf 129757942939812) (lf 1835104) (lf 3154468903))) (node (node (lf 11879587985) (lf 35738356244511) (lf 111225898279994892218925104) (lf 11879587985)) (node (lf 990878240020267148) (lf 8560262142083443769480) (lf 3260687) (lf 990878240020267148)) (node (lf 100616656707747) (lf 14967070875) (lf 3539303) (lf 100616656707747)) (node (lf 62126769446957) (lf 62129454243881) (lf 62126769446957) (lf 62126769446957)))) (node (node (node (lf 1122313) (lf 12349374612) (lf 16040960235) (lf 1122313)) (node (lf 702645114753925252) (lf 105015911309487) (lf 1933532) (lf 702645114753925252)) (node (lf 53328528777241) (lf 15906480269) (lf 3522861) (lf 53328528777241)) (node (lf 8560081976655523119240) (lf 140202699612375) (lf 3416479) (lf 8560081976655523119240))) (node (node (lf 42334217805837) (lf 31339772715033) (lf 16175177933) (lf 42334217805837)) (node (lf 1253401) (lf 1153027620231119024) (lf 70927023743041) (lf 1253401)) (node (lf 11476967587) (lf 1540282755513507862) (lf 3522881) (lf 11476967587)) (node (lf 33538393350181) (lf 1925347) (lf 1376296) (lf 33538393350181))) (node (node (lf 2214731789) (lf 1531963) (lf 140203907735783) (lf 2214731789)) (node (lf 120409073868947) (lf 1646665) (lf 3252619) (lf 120409073868947)) (node (lf 11342749829) (lf 123159866687688) (lf 3359063) (lf 11342749829)) (node (lf 12819243183) (lf 1612349146718330950) (lf 131955757547606) (lf 12819243183))) (node (node (lf 10134659219) (lf 69823350956087) (lf 8892402629997261095088) (lf 10134659219)) (node (lf 2080595991) (lf 876635) (lf 3277079) (lf 2080595991)) (node (lf 127005875298467) (lf 53332555816989) (lf 3162479) (lf 127005875298467)) (node (lf 62126769446929) (lf 62129453998121) (lf 62126769446929) (lf 62126769446929))))))
set_option maxRecDepth 524288 in
private def p2472821 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x16fa15bc335090d008615b84dd0042194215bc14902de064a024c41105a10076024801c83ff16d424e81ff07fa0a262ed82778872127a13ac127056d07fe2e3849f03fe177412584270b36111421c84430b86176c18481f506ce09d42e484d70bae0d6424a858f0b2a168428682890b3e162a13ac1f5056209e432b84d90a6a14e429d85a10bf21434253849508ee0e441a68321077507fe12584cf099a132c2e485d70bb607ec1ac8679024e09dc24a826b04da17ac2cb85950b8609c413982750ade14342e2849f091a109c223843703fe11dc23884f3064a11242a984b507220ea41c183670611126621c84988bf707cc08e85fa8cf7110c184467987fa092c0fd8677824e17ea33ac24d042d162e23b858b065a13ca335c26d02460ada006c193001a065a13bc24704ee046c2f5465784f215f22f1c24d0431174626784d70bc517362e685d08bd70ff40fd85eb092917962f285d10996173a2f2c4cf09aa1792241c445093d04b6241812c8b3f0e5c2cf458b88ee11c4192858a85130a2422984a48c9f11241f4464584f2129a300c2790b0d167e14584a6859b0b3433543cf859a101c1e7459d889e161c30084708b3710cc24f459384f2195a2c6c009000e027a1c9c3e707da07ac232432b83c2118a191c32b06460e4a2c5c44d060113d61de84f50a1a11dc23a842708920f3c1f382c70b130b4c1734587889e12922bfc4e70a960b5a2a7c54f0b0d0e4e1c983970c05121616d83e7090a0d022bec1f30c9d0d5e01283570c8915ee0b7814903290b6627d82d88aeb0f4c1e8831905a1084e02a82128ae3122423083e68acf19c418445658a66099a2b1c2a304c90fbe1b9826887d70fac24083ee8a67037c00544e586aa139223cc1ed08f1144629985108a0314cc28044ef8a6613ba029c56700a5152e2c6854a8603167418040038b3a000a2b0c59d0af9154e2ce85648a8b16742a244fd8b3a13f2278c59b09e1151e2cd857e8a83166c2a341078a82041a28cc5410a31147e2a0851e8a9f164c2a7436d8b3e0db22a8c5710ac114862b88552883b162c20e41db8b16076a008c58b002114362c5858889f3162c2ba44f58b16154220ec57b08390db62b1836c83b714840ed41078a1a041a029c4f900a513c6278805289cf13d4029401189ce0042271c4e3002111e6255841f08f2119205bc255016d13961fd84e48ccb09bc33241ff899207fa325c4370c95182601986088be3078c2f8463781da18da27bc48f05b60f9a26dc4f700a5000e26d80028b470e4425a45318a8214c2297c5a30a5d077e03b81de841b0f040a24205841a081402d4673835a0992338c1b104c9120e24180528cdf122c25a450f80a604ac241c4f10b36143a1a4c48f0bed0d0e1a184830691144e2ce85128b03123c16d834889ef160427b462186e6099a05bc233046202dc31040c78166031a14bc37106de0d0214ac297052a016a155c2a90556016a336c32908ed19ae20883ce8cd30ef433445918b22164c2c344ed8b1a13b2334c48908be0f9a179c34505e60d2a272c4c30652125427285908ccf007c0b681968cb3029c113450786ae1962281c5930a0513a627485068cc707dc124866289e713cc029466586b209240fb86608cc713142fd4661898e048c2fd45178b26145a32fc16104ae085a32ec1670439196e20283d08cb30ca41d7465784da047415b4655817208ca329c40907a119460a581988c9f09ac15a428382e20a0c1124505892a030c2cb85710a09193616783d28c9706c40e8464983420f441e9831900260b42323c355092919161ff832905d1190e05c82348c830d6c24a463f877a123c16d840707d918f60ba82248c7710240ce410d821a038231cc27f097e0ad231bc08106e6038231ac43108f918ce05b805a8c6301dc0f0805a83ff07fc19684768c5f099c1bb84b483cf107c23281ed03ce0992316c5db09a7134c2eb462b850e089a06ac62701aa016a313c1ab0c4d18a6267849a8aab0f041e843018aaa0c02313c29f04c918960b0821a854f0a94153805a8c470a1c2e8461d835a09a2149c27104cd035606a82a104cd0a46148829288330e5425341cb84ce09a4085861c8353070c0e5841903510a7614d829d00b518860bd805a8c3f06b40e7461d83ca016a30dc153034118661de83ce8c2f055410e461582ce184e22283d08c2310e41e8456d8532123425742938526016a0efc1df0216016a285c4e90a1505460a882168883110424d44e5875e13942b645eb8bd60ae2284c59d0a1114762cf851c8c1f024c10c460d888a126a305c15d082a067a28dc59d0a35173626685cc8c13105412d81610341181e2d0856a8c0b0444070445188a2112c301c053060213cc2ce85548a7b14f42b7c5710add18062d085848a5b13a429645a18b4616822ffc245057117ee2fd82ba8bfb0ad42fdc5eb092917e62c985908bef0ef420483e88abf0f842b9858e86f703641bd44eb89d6157c19f45f5872a0ea22f9c11d0575149e2d385930a4d13ee2a684e180a6138427d45f18282061a2f7c43d02ce0f422b9c5a30ae50ace11d81f302ea0acc11285ed8a6a14962d185248bd716442c9853889bf000c02984db0b3a13ca26ec00309be137229fc4e90a7d155e001830109ba16342ab45e98872126a2f3c17507c10e061928381075d16de1a783590b6d) (ReplayFast.packedGroup 6 0x17f60fd83fd0bf9056610e815904310e7e046850486eb0dd4243437b873e0dea302c3770c09027604e865982d608722fac42305291096128842486a30d442fa415982b20972295c0a706a214ac32c4421884209a2217c4330611010e02186510cb905461df842e81ff006c00540b181fe01f4058401784ce093c10b821902a2005c040800a8d6b056410e46b38c3e0ce600c821c81f3022419c40bb817603e2358c52502e20892325c52501fe089a308c64b002a184223ec40908f902de24680b6855b12441564611860a1842346c23b0d19118626484608b4f131c2d343c389120f0a34dc4090d350d161c384828557124c1a240978916025a0f1c4910555060e0f1818288fb0ef423e419b805a066a349c3fd032d190e2388475061e0cba25fc4930c85043e25f810e890b123c242460f842e183c167464f828e085a2c5c0ed0c9d155629285a10d06162c25241af82ae1552077c0ef070e05ec34981af03a105a60b48184868b0cdc05d83448d5b0e343564253849e094a357c439082611fa1bdc38706f51ab6221849e8abb13bc2ae4647870e191a355c3bf07a1111e1c68447093d1aa61ac85b48d4f026c0b5821e89f713ec005468d82ea1a32351c0930435187e1df86a28c2310dc0d8864b039e0824026440d881a0ef4308456984b6054430785690015149e2868474821f08ec13f852681c30994134810f01c110c624e869109360e1c218830887c305d41fc83e08c2b055430f413d801a009a015c16b00150076015801c8123024409e43ed880e0ef430a412983e609bc15a411b823604a20f5c4eb0b8904f605a80f880d30fb41f3813d03d501960328068859f05ac0ab800a81f30cdc07c401d859e05a400e46a582c2085a30ec51703310ce61bc833889d71874049809b04a21a140054205892a13ac2c7413384de1a92034c069075904be0978132830b10f410281d2828305040c24237887210441e84141846e05041324185846e09940f181848d4b091c0f982ba8c27174421c82d1003610ea303c21702ca055430e809300150f160bd80f285570f1415540f981ae022a022c38d008a03e2175c4cb05d5169e20085a6895b04dc098805a812f0e7c256401d812e007223ec15d0c2504ce099805a85d7181c21c85d105ba0bac23e42ab82fe0fb205bc2ab016d186e0bb861a88c307ec1ff43c388c20f0c0ce46a388660f52350c337090d1a7e1e0848688fb117c205847c8d3b175c1c585ba8d370ef40ae83d28b4709c42d1469983ee049c26482ba8b03117c1f4442d8c420c220d1c1ef03450dee19a837a845f18fc11785808857120c2e1430d87520c341d642fd88560bf4216452b872a14aa34bc4c503ee09ac11e827305691a5609386628cd7018c23a40e984861962073c0e901ce0ea232ac0990c3913ee04d821e830705040c1423582c213ea059c0b3046918761288218884b124c32a43c784e619aa148c271056904a609484e082b7056c00a81d283c3092415a41cd849e085a051c0a3045105ee1c68145870e0c2206ac11302f6016a025c1e108c9010e0aa861d035a010c34981d0808719cc0d6861d0096010c1848291054e0f1c134810f01aa0abc0a281ed039a1092349c447086e0c22348c49b06361272347c0f301ee01b40274683850e089230ec0d90c39196e20a82d08c9f06d4134464781b203d22dec1570439160e029858289ff092c2de404987aa0f4418b8048885f10bc1e844db81b2099a058c4db09fe02c22d3c2470c8d162e0b6864e842b12fc2d342118422015c10a423f897a162a010c23f00410b2e20382ca85531234154443b877a196a1e7c3bd079d0b3621d82cc8c0312fc300434b89260d2a2e8c4390d0517362e885cc8ae30f0c2b8468d87ee07ec0c945698136057e0af821a8acb06c413440c3814e0d440614245848a15a2178c0df00120014183856505e209a2345c427093d19e62048678846310cc24d417b82f60a7c118434b866e02ec1a54113846a044c11842a982f60aa411842ad82fa0fa4118823502260ab20b1c163034518460b086108d1317240fb85c285e307940db419d87d20bc41f84075833a01d40d041e982c6054c005414583ca07a40a2468789160ada342c157042d060612c860e821312440c040cb819a04240654683880a1862081c405020510fe1c6843f093d19a607980f1063a013a165c3bd0c7e07ac27b400f801e0b2a303c4050cd1153e2a7847689bf05c40b784de88a7051c1e943478a4a15cc11483e301420b4c1a34223894e181c1d440c5847e13a428c822301891136229844d0c050ab625581ed05590d061688443022b0c5c24f40bd86520eb203fc3470682045403f80bc8b4f169c20c43ff86520ffc23a45ff824e17fa061c11f01851a062d084188cff0c5c1eb467d886619ea33cc3bd07d918ce1aa86608be713542f444fb88261842260c34f0cc10a560f1829487bf035c1334295828206da13ac4c104e9094e0ac821684670f841ef817309f60b520c0c253052a08c411981810c6514ae2958551067d17be0ba819683d707ac0c14095812a08722b4c1fb0be5114623b8471065a0c9422845278c7a149c2c34103877a17ba07ec0fd02060ea21ccc0af073214042b44651813a025400542238446065a2f5c167042d0d6e1ad85d28b3f113425244dd877a101c1e841ff83fe)) (q (ReplayFast.packedGroup 6 0xca423b80c7884e126a05cc5e90c1a01142e4845d06c100be12680b906c20d7c08486a7080e04dc01781e3018e002a05cc24d012204243538299097e02e402a817f0016024c19b834b0176022a048c3fd069a130c1de85b506ca092c20385f109ee12540b684490b32165428c850d032611c40a3842709b901162ed83fd0b8607d41a684c3077a091c24a85990a7e0aec2dd80450b8a19542da836506c201c42ff84070be213dc2e382710bea0992022c1f50986091c1fe834d092a166429f82bb0b7617e4158818904421a5c2e3809d01b2026410e8157001602441ef85d504e2011410a85dc81b309741b282cb06c1021e11d82730b0617b42be4033877a058412d86bd00661a8c0bc800a80e702fc35484c70ced01162e2823d04e20a9c15a826f008a16ea038c26b0d2901b6128860680d7123c16d8296809f036426d804f00d6072c323404580ae01ac038812f01320364022830900da166a038c0d902b203b42cd86ad061101ae027806a80db0c1c182808680d7055403580f1071a162c07a406b84d2015402b82b103be04bc09a8073098e01ac0db829502f604fc24f80f3093a085c046806d01c619ea036c49f054610e426c404f82aa170c13585c7009e01b40e5404f82aa170c13585c7009e01ae18283070842021c24f404f806a05542e1826b0b8e09a40f281a504e20ac40db829502f6001c09f8143078a127c24e8217011a0264213831f08f212dc11c85b5009e0c2402a806f00e201ac07182a3049e08b42ee85bf090e0dd40f980ff066a17541a984950b32165429f851f0a1a17fc0e383bb0c5a06fc1b1844f0339038e2da82390562038c2e2825d055e067c11b837b07e61aa409384b0871b191c07a838d0611055632e865102aa03bc24144b18a0a029c2ea4159856212c406b85c704d605642e144b18562086410e81e904b912a62658430846f133411b4499877a058420486090c91117612c860e87871aec184439d89160e7425840318062067a0b2c2670ce6059406d800a874712442eb433386a6175211bc69d093906be1c28389061103fe1f983f907fa10042ed85d3077a0b3407f833309a6126422e8385061103fe1fc83bd0802174c1fe85db059a0fcc2e48247097610e411b861907da170c0d780ff057a171c13c86570a6a168420c84a50baa112427b42bd893e0bc4043838e80930f0402440bb86ee0e8a043c309077e162c04e82190cba087411c814702c2055c2df800b01ae0f7c134842103ca02ec0c08655012204bc2e485c5030617540788669071601ac02a834f098e0abc24d84cb0952176c24383fd010e1254064859906be146434683c281770c2404e858b043a055c00580d707be10840b0865d0b86086405d85c9057a126a05dc5b506120f7c13885bf0b160df415881f304ba02ec15185d50bba12ec1c581270bfe14f41a8458b8b161942264c4c90cd918d622483e68bef05842df45d782fa17da109c05904250d6e2e485bb0b6a170c25d835b0bf50e960b086a286070ef40b0840907a1058e181816286bf0e941af4365874a0d921b0c3a506c104ee1d2813a871f0e941c744d9874a13621d1c3a507450e861d283a087770eec2eb4385870a175a1dcc3b90bad04e609c85d6876f0edc2eb43338666175a1d9c3b30bad0e6e1cd85d6873b0e742eb43b18762175a1c4c3890bad04d609a85d687170e2c2eb43b5876a175a266c4cd0bad134626885d689af135c2eb431b863619fa22ec45d0c690f3e22183ce8aab1a242ed4209850e1552101c2090406016a03fc48f05b601fa010c021032e008c27346bd882a193235dc1b50015160620283bd0b0112be1de848682cb059425746598136196221dc43908751a9e12886a68d630f0411a469b8922121a0dfc1c1037e11c233cc07700b5176604d818100150f8e0ca81bf032d0f6616a83e283db0f640f6432b87b20caa212c4250bb100ce01985d88b0316042ec42cb859617621a4c3490bb115562aa85d8890b12142ec447d88fa1762206c40d0bb105061ec814080d301a42ec43ed87da1762309c6130bb117de2fb85d887870f0c2ec42eb85d61762329c69b0bb1078e0f185d8845f08bc2ec42ad855a17620cec19d0bb118fe33c85d88207040c2ec44f789ee17621c9c3930bb1186630c85d8887710ec2ec45d18ba21762084c1090bb10f3e1e785d889bb13742ec45718ae2176227ac4f50bb118ee31d85d88be318fc2ec417982f217620bfc17f0bb10b6e16d85d888bb11742ec417d82fa1762244c4890bb1123e24785d8881310242ec449189221762203c4070bb1102e20585d88aaf0f642f8446387b2118a0c3c3d9030d0fc61f885d887d70fac2ec43e987d217621f3c3e70bb1117e22f85d8877b0ef42ec4405880a1762233c4cf093907b60f6846682c7036434740298052058a257c09b04390a3614686b0881f122c25740c78126031a0cdc25502ee066c05b40338066103c0d04425877a194a0a4c1490296155a14cc29908490126003815700911ae60fb84c50d6f12542c884768d5707f40cb428b8102099a080c28b04c2040425342bb824609bc15d4625849e18922c0c4890b0106ee1df81bb036e07941334565810215922bfc33f067a02b42bf458384e618f20afc24f02bd11662c18458886b09cc07440f7886a1aaa079c0f700da03ca165c6850595) (ReplayFast.packedGroup 6 0x101c32640f1893a09dc26c40ed887a170a073c44f097a15cc2d084a307ee113c194832d072a0e5c119400f85d2003c17340e583021a1416785d9043d038e1a285c281b305742e140d58ae6179a068c2a504c9033e12c813909ae0b02066c3af06d20eb2065c38b0905031e2ea80390b89030e24e86ad04620512017c4d7005d029608c828f014901ae121811f09c9016602c829b081e01ac25940bb827a1a4a052c0a50c960e5c08340b3822202ea056c42707960f2431a846e80eb0954248840902fa02cc06a81e900e902ae15181408137115c0b981f10502076a048c247098a17f2047c09b02bd01ae1b783a080cf0a8c26d406182da0fcc22483db091e01aa01cc011050e171c138827f09720d3c01c85c9072a117432f85b50b7e090c05383fd040900e62e4803909aa176a01cc49d0936188433e4003832208040a5857b00050046008823d048200e202fc5690b6900e62e480378cbe16fa008c395069e12e401b856b0b0a163c24a83f3083216b42d5852d0aa2089419e816d05a60f74008806701220df41f58449093e0a24213832d08e5004625c80370b1e0d3c20c85ad0a5a08940b6849500220e542d58551067a0b4c1ee83f307d6128401c805f05f612e429580370b1e0d3c20c85ad0a5a08940b68495072a16ac2a8833d05a60f741f983eb044e02b42d2856b0942088c1d3836d05c215fc16b81d50a9a152c288855b066211a4232841f0846033c24d826909b2171c15880d10255017e25c834f006e163c20c85ad0a5a08940b6849507e60e542d58551067a0f7416983eb089200442d4856b00be0e9c170857f05ae075c2a485410af2100c2368325083a0c0202fc4b9006e163c1a784190b5a14b4112816d092a00441ca85ab0aa20cf416983dd07e60fac250803986fa0d3c2cd8277093a119426c81d50cbe15fc1fd85c0806f12e4340401182de05c40ba816d097209042958395069e0fcc1fe8401031a062c0c784190b5a16ac2d485a10a62147c2a8856f067e02ac2bf833d05a60b5c1f585490892151427e800300720b24033803706fe023c008805f00c20eb201bc5530a36158401b830080cf088c03383a6806f0e0c01b84e301ce039413081a9034e0bf420e4039864e0c3401c83a702420c4404784e2812f065c1f18200812312e41ca806480ff07e42f74077814e0294273854b07b101ae1de83e880af008c355404b82c20542014c25b0749004e014802f0b9217a42ed801307ea18342e1804b0b6a126c10c849d0d0a10cc32881af0cca16ea025c0290c1d011618282d10c3d00a606382390bd2183401785c90026176c1fa85c3008a171412885b5093a1a4424d8433035e0c2433280290b7501162f485db005e1724262860d0aaa004c1fa85c3093a1a4424d8433035e0c241b380290b7609bc15d8665024614ec2da850d0ad211442df827d056500be2f485db00260fd430685c3093a1a4424d837d084e10cc0d7830909860d9c01485bb08ba16d4354811f005e08e412b824d092a16fc2e2858f0b2e16540fa81750a4a15bc28683a908a203f4082822a805f117424e8691093610cc18480290bd206bc306802f057e0b0403b813b0cbe084a017c49d093610cc0d78691061200a42dd845d0b6a047c35485e90bb6130c213801307ea18342e18045058a042c09d805708c6012c2b680970b8a1754121802e809709c42ee865f0b3a07d42df404584e217a42ed849d093610cc0d784c3084e004c1fa81ef008a16742ee4045893610cc2f48013065612740d78691061200a42dd845d0b6a047c35485db09860fd414e856d012e083c2e285d50b7e0904017c0a7073e0862009c013093a0e2424e838504620c22009c2310bd2176c00985bf07fa18342e181f5005e130c1de849d0d22126c184842700520dc42dd869b0b8a090402585c9008a174c19483550d6d01161de83710d361714120842707fa130c203806b0baa0d3c24a85990b2a13a428c850d08ee11c4190844900fe024417c83cd008a096410b4091803e0bbc229819880ff0fac33382f6809709bc26086330baa01ac2e940138d4a17a42ed860d005e004c1fd85d30066058421283bd08120f4c18c84c30b8608e412782570b9215542198309005216ec15d85390a061274022c5c50b6a0dc410e807f011a030c2ea4029870e1272009c161084a0ef420483d30632176c2e180130ba600cc2da86a9005208e412b85c90aaa01c433280730b8e16ec027842e805305841de86bd006610241e984250bb6130c10d802903420bbc31f83eb0912107c025863a8053023435485b502fa05e42e2800b0ca2090c04185bb00fe047c258401382c2109421383bd08120f4c26182df06520d542ba8019002618942e280290b6a090c32086b90b2a17242868257034611da014c3bd081205841e980130032096c0148499019a032c0ee8678805f17a42ed84c3077a18341a6802f05a6024416d85d306ca0fec19480450b7e0584204825b084a0f4c2ba8427058e00a417381ef0a9d011602280b988ba1722048c3bd05ba0d8420382ed00660f4c2df815702d6011400581810b9100be01785bf01220d84019835e812300bc2df8161084a0ef420483d3063217a424783e7083e0e4c3438308805f0d342f485db098618342e181f507fa01142e4802f0b8a090424a85950a1a02e4048835d0ba6))) (q (q (ReplayFast.packedGroup 6 0x1f419d8398812b017c2df407784be01bc2df8249002618b413c84bb00ee16b429f859303c216ec0fb80ca80ef0924009862d04f212ec25286010892044420483bd074607dc2e282b50a6a1494104862b091e029a037c2490b8e09e42508013096e02e403b806f0a6a14e42d085f90c8a12943208121072211242e9834d06b20ccc0138407090901de2e384a10562004c136826b0b7601dc23484d9019501de2e3826b094202e41248279002612dc2ed862d01da049c1ac84950b1e16642cb85a10a7e15bc32284a50bfe11240f781f100ee0ebc190847f080a104422a83230ba501de1be849e80df092425b81e104ea07ec3164025812a0334012807700de0a9a05cc0b90b920ff42f985da8173177415880fe814f175405385c4815f12ec2fd40ad85620e2c26c80c2815704742dd40a3858e165428685970a4216240564041815e123405180cd04ce02ac02080850219011e1328267003a037c06d805b017204d4023806282970b641ab850e81070ef433a85e30d36020c1674145882a0c6c310838e8287104c0a8414181fa01641ea40418082170a065c0cb0b85010e02185c2827f1ad42e1413d837a0af209dc1650b8501b603685c2827306f41ad4137837a155209ac2030b8504c632985c2825f06f40b141038206170a095c3ed0b85047e2b285c2823706f40dd4119837a1a3a07bc0f70b85045e30885c2822311f42e140ef81de170a087c4470b85042612985c281ab06142e140d38cba170a067c15b0b85033633985c2818b06f410840c1837a0bc205ec1bd052902ee2f585c28173159c2e140af8ce2170a051c6270b85028630585c280a306f402840978362170a04ac1ad0b85021e0de81b680ff06f40dc407783a2170a023c0470b8501960e785c280c7074c2e14059888a170a02bc14f0b85014e10585c2804b18542e140218626186200ec1ab0b85000e012802104820fe40018495001a17240098583010e14942e1853502ce009c1aa83c70ba616ec00e8099012a185c0054027899a18b422785dc804b16d41fc8241000612541ac810e804704bc2ee4021800611742da824107f212541ac802e8007163c12085250b06172401180030b1e008412085250c7a09c402c40238b1e09040ba85250d061772001c1750482163c29286830bba16d401383f902ea163c2b980210482149431e828504e208a434182830b06165c2b785990a3214bc12f800d08920624051835900c612cc1c88023022e0494060805309e6065c0ca8523000611ac1d3837d03fd008e0ba82850a320eb4186802300ae014c27884f308b2148c2ac850905fe106c19880d3004a025c131406382ea09042c785250452029c31e82710b0600342248063072219bc26785ca80c700841ac824102ea163c29283f90ae608a434182830b06165c2b785990a32018a011c02300ca0312031c1750312088426785e504ba015c060864f0329015e0ba8057017a01da013c0210482163c292863d050a09c40ba82290d060a0c2c185970ade166428c8573001a11241fc807f0b66009c05383590b96103c03185e480ff01fc01082410b1e149431e82710b2e15bc0068449099e103c25985b7072216d408f83a906fa119a03fc24107f200842c785250c7a0a140ba82290d060a0c2c185970ade166428c8573001a16e41ac80630bca004a031c11f02ea112c02b838100ee180c19480cc804309042c785250c7a0a14138817504521a0c2c185990a32003422483f900c601fc2ee82410d061734259839b04820a0c2da80a30c52127434883b306120b0c21b81ef0042170a03fc2710b66009c05385cd073a172a031c2410b1e149431e827100c6033c01340638482163c29285830b921344009402784e6188a006c00d00c61314013400d80c605d41fc8241023201fc006819680ff04640318001022202fc0ba83f9048202bc050858f0b2a15cc28683e500fe11d417180bb0aba190a050c1190002044405f817507f2090424a85e70ae6161403f847108ea0c3c17280a0815f018c006c1fb0b920444000813903de003413884d705850286197855d017501fe0fe866a80c7176c08580018002009e05c8110801b01fc120863c8003090403f863d098e04241aa8111017e05d41fc824104fe09f413d800107ca15dc2b9853f0a32161400680630bb500360fd8475001a065c196802709da139a031c0a103e6170c03184408143018c26384410862170c15d85ba80c7132c2ee400180fe018c0ba83f90482179c11485770a32000203fc3f90a5213e42f3406387f203542b5400182120d541a782d50a9a140413e8111017e02bc00080a104f6138412083f900fe018c0ba81f9001a064c08d85490a260b4c13f84c7069a0f842bb85730a7e1614095814d057616ec098834307220eac1be82888263177c25485e08257130c1ff847505aa0cb42a684ef0175041e2138445020e11c2084c10902550166267846704b20b0415f84ad026218c402c412b82220fe41208495096e131c26185e908ba173a088c3f9048216d408783590255043e088812f0bba043c01785c8825f1334009412b8212048624a84b7002504661fc80d50a2904462ed810b89a617a2084c17507f2157a083c1f50b85037615180168083099c31780dd0a66118c02d804102d1041620584f681fb059c2e140f58b4e164423040f382d6) (ReplayFast.packedGroup 6 0x5dc0a9861b041a1054022807e8023001406e85dc801f00142ee800f002600441de8489090e101c09583cf003203e4133826909560a8c1f480bd030610cc1814011802612dc0078011000a177415885c7002e176c09583cf099a04dc00c85d5069e006c29a85390a4a17e424a83fd0b7e058401985b5086a01f200dc26b000a177400984cd096e1a6415d86970b6a16ec32a85c480330ef4079840709120b6c350857100160c2419a869e802f003c1de80050bba117c08282ea801f00440078015800a008a008c3bd056208e4123823d049216fc00985c50b6a102403a82ac801f174c1aa84c7000a1774244800f0b7e102400885db06520fec24a859509ea07dc06c813101461092008c00f081a16fa007c5d3002a004430985d3002a169c2ca850d0b2e15bc2cc85190a7e10041aa84c7000a177424485db065207ec2648427002e10a40078193093e07041be82b50b460e9a00bc5d3002a00441de80fd02820ce41684015800a1774224845f01ea176a008c30b0b4e166428c8401002a0044007c5a70b2a14342cb852108020d541de80050bba12240b6858107e2176c169832901ea132400781d9082e150c2a3845a802b07bc0fd81f30bb603b4202802108fd00461de8193028e110c08a83d4801300740684007891a095402b81770336044c09a40058032042c2ed8015000e16fc00885c70976128400b85690b6a05840028217093e093c0f385c5001214d429285a10b0e03a411285d502da0d22004c0110b8e0ac400385bf003200142cd849f08860c242b485b5002e042c0048137002a12ec15c801b0155002600c80070b7e00442e38009027d006e00885c70976013c26d827103c1006600885c700320ac4250801309b210fc00385bf008602743588439027a002a00cc0070b7e017c00385bf0022171c25082b1017e004c26c801900a604240b0813f01da163424f806300ca033c18e804d003a002c02a82af008d006615884a10026136423480110b8e001c2df80f1003205843588413040e054418d808707de0c2200bc0110b8e001c2df827104fe005c2e2401982c2085c127821d0026176c3168439046a1034358841304ee012c328831b07ae10b41c7801903da0fbc1b983410d5e155c08d82f50141005600385bf0492017a002c161002606bc1c48497003e0efc30f83d1000a196a004c1610856010c08b81ae800f062400885c709420ac400980150bb61364004801b003e127c2cd8443061200ac003809d025e013c26d800b013209c41e085b504ba0244199822d056d001e00885c70562004c250801509b2002400f859b093e110c184801b0bb602e412384bb0b7609bc003826504d209c41bc8129012214d429d85250b4214340838027094e0ef434d84af0b8a123c113833b0ba9001e004802b000e00d401dc5bd001500ae10b8685005500d615880150bb600442e3801309421364004801b003e127c345859b08860c241b385bb034a00d42e2800704a2027a01ac26f03f6128405c8247097609fc31c85350a6e14ec29285a10a3a14342cf81c50392041c01f803b029211340548226800f0ac400885c70026128400a84d90012006c2dd826f003e166c24f84430612176c05c8247031212ec0038659010e16d409c825d03ca02bc1228267069a0ccc29d8377045e14340138106803f06bc1c2838b01c206d4005816b0d65006e2158043035e0e1404b80e08013004c15884a1002a136400885c7001210ac069811f035d002600885c700260ac4250801509b200242dd807b000a176c0fd80b9048e062425d826f018a030433e849f035e0e241da83b107720edc1df8051003e024c04085b5003602bc0a38333042e0aac12e401f84de01ec0fd80110b8e128405c82470976087410c8147003602140448487003e094424985b50baa0d4c057401f83f6128405c824703120ac42e2825d0c72032429c801f0c39006e137826704d209c40d281b3025214dc29c851d0a2e070c0cc8193007600f400f807900b603ec15084df0b890026004800500861ab432880d70716046200ac0110b8e004c085843904ee012400a800b003616ec02186ad0279006e21c80110b8e09dc024801302160054005837d094202e4123818909760ac4091801b01a602ec07e8103011a024c145808104ba16d435482a1053e09a411081210a0a035402d81a50b32165c2ca803500ba026c285856f01d60d44058401b821610e400885c704ee012400980150016128405c824704de07cc09e8661098218cc18b8315069a1aa42ea85d3012602d419b8411059a022c17c848101660bca00ac4a10172091c25d816b013a196410e85bb0d52005400c812302420f5c2cc847b0a7e04cc03140118976128413c801b04da09ac2dd80610b6a15a4036842b019616fc2e280110159018600d826b04da16ec158825f002601bc2df81610942032c07186ad09b2050c184401b84be09e425d807700360924037827506b216fc29a85390a4a16842fc84a5083212542ea80610bee089403ec1cd0b89006e1588013094201dc26c85b5003616fc2fb802904b61ac427d401b8b6a0ac400984a100ee136413c84bb03d6004600180110ba210ec1de85d50036055c24786a1001501de0098279097618b403b85b5012a091c04881fb056a14d4292852f0b421914080826106d6183c12885c50c56)) (q (ReplayFast.packedGroup 4 0x5400385c5098e003c00085c7000616fc2b485b5024e1aa40b08013047a00142ee84cb0bb60fd409080710b32165c215853f0ade0df41e385070b76174c20a80168003004c00285dd000e171411e8015098e003c26585db07ea002429a85390a4a145c2fc8495069a1aa41a7860f04b617542df848b000205d431e868d08920d1c1388293028e0cdc25a821d01321812004c2b1000a177400984cb0bb6001c2e2823d002a003c005804301fa034c05d800900b210ac01285bb030e0df409184e50ba6004413381450c6e04ec12e4011800e171411e8015098e00142ee8271054e0ae40f781fb0b7e1054018400b800a177400984cb0bb6001c2e2823d002a131c0fb82bb0b761ab4005830909b6013c148400b813a10cc2cd858b027a00ea003c00f000a1774003800b00220a8c02180408023004c2e3800b000a1774265801104da10ac2dd80fd01a603bc3284011800e16fc2ed81fb0016003c1fc8247002a01cc03685b48017003c00385bf07f2091c00a81f3001601cc27585b4801700142ee826b04de171c2dd82a30ac6019c1ef86ad013a0f0a003c015001e00142ee80110b8e004c00385b50d52049c084826b0015005e071810f01ee0c22005c4cb0bb60fd43314007802200142ee808f000e00a40054007816e00b412a82a9000e) (ReplayFast.packedGroup 3 0x1000600bc00385f30bb60024126865f017616fc2da824b0b7e07d400283f5089e12e41ac84950b1e16540738526801317cc2ed8005089e17140068036800b00140418000800b00140178000800b00040028007800e004a002c001000a08e432f80e50011001600185c50cbe17cc2ed82b100721aa425c80c70b6a16fc1fe81210b1e16642cb8595051a0294290856f0a1a001421384430866016418481f506ce08fa002c5bf093e002c1be85d30a0e01ac09280048017123c1de840705b601a426e4009801213fc2d840098482090c2d74007899e1772002c14b0259000e22e80018b92))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472821 : (runProg 5 (evenMask 217) (s2472821,get4 s2472821 0) p2472821).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h58 h60 h89 h94 h106 h125
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3921 u42 42) u106 106)
  have u67 := (R (R Z3922 u42 42) u106 106)
  have u90 := (R (R (R Z4025 u26 26) u42 42) u106 106)
  have u33 := (R (R Z4085 u42 42) u106 106)
  have u97 := (R (R Z4086 u42 42) u106 106)
  have u39 := (R (R Z4114 u42 42) u106 106)
  have u103 := (R (R Z4115 u42 42) u106 106)
  have u114 := (R (R (R Z4134 u42 42) u50 50) u106 106)
  have u126 := (R (R (R Z4138 u42 42) u62 62) u106 106)
  have good : Claims4 f s2472821 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1206,(R u60 Z2667 60),(R u1 Z15 1)⟩,⟨(R u65 Z418 65),Z1562,(R u121 Z2936 121),(R u65 Z418 65)⟩,⟨(R u7 Z720 7),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3430,(R u7 Z720 7)⟩,⟨Z961,Z2344,Z3823,Z961⟩⟩,⟨⟨Z155,Z1341,(R u101 Z2736 101),Z155⟩,⟨Z493,Z1591,Z3211,Z493⟩,⟨Z773,Z2011,Z3540,Z773⟩,⟨Z1020,(R Z2430 u103 103),Z3880,Z1020⟩⟩,⟨⟨Z285,(R u60 Z1403 60),(R u126 Z2794 126),Z285⟩,⟨Z551,(R Z1655 u94 94),Z3274,Z551⟩,⟨(R u65 Z849 65),Z2217,Z3620,(R u65 Z849 65)⟩,⟨Z1094,(R u121 (R u114 Z2523 114) 121),Z3995,Z1094⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z1470 u25 25) u61 61),Z2843,(R u7 Z338 7)⟩,⟨(R Z647 u69 69),Z1824,Z3328,(R Z647 u69 69)⟩,⟨(R u114 (R u90 Z905 90) 114),(R (R Z2272 u106 106) u124 124),Z3722,(R u114 (R u90 Z905 90) 114)⟩,⟨(R u71 Z1165 71),(R (R Z2616 u49 49) u59 59),Z4146,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1220,(R u114 Z2677 114),(R u65 Z31 65)⟩,⟨(R u65 Z431 65),Z1568,(R u121 Z3036 121),(R u65 Z431 65)⟩,⟨(R u71 Z736 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3443,(R u71 Z736 71)⟩,⟨Z970,(R u126 Z2369 126),Z3829,Z970⟩⟩,⟨⟨Z181,(R (R Z1365 u25 25) u59 59),Z2769,Z181⟩,⟨Z505,Z1597,Z3244,Z505⟩,⟨Z778,Z2028,Z3577,Z778⟩,⟨(R Z1049 u5 5),Z2458,Z3884,(R Z1049 u5 5)⟩⟩,⟨⟨Z290,(R u60 Z1413 60),Z2806,Z290⟩,⟨Z594,(R (R (R Z1733 u33 33) u42 42) u50 50),Z3284,Z594⟩,⟨Z865,Z2221,Z3644,Z865⟩,⟨Z1100,(R u114 Z2573 114),(R (R Z4070 u42 42) u106 106),Z1100⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2859,(R u7 Z344 7)⟩,⟨Z671,Z1843,Z3339,Z671⟩,⟨(R u114 Z909 114),(R u37 Z2278 37),Z3757,(R u114 Z909 114)⟩,⟨(R u71 Z1172 71),Z2642,(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨Z61,Z1230,(R u114 Z2685 114),Z61⟩,⟨Z467,Z1581,(R u121 Z3040 121),Z467⟩,⟨(R u71 Z746 71),(R u37 Z1910 37),Z3475,(R u71 Z746 71)⟩,⟨Z982,Z2382,Z3860,Z982⟩⟩,⟨⟨Z186,(R Z1389 u89 89),(R u126 Z2781 126),Z186⟩,⟨(R Z519 u3 3),Z1606,(R Z3260 u125 125),(R Z519 u3 3)⟩,⟨Z790,(R Z2034 u39 39),Z3596,Z790⟩,⟨Z1058,Z2464,Z3943,Z1058⟩⟩,⟨⟨(R Z298 u69 69),(R u90 Z1423 90),Z2813,(R Z298 u69 69)⟩,⟨Z609,(R (R Z1760 u97 97) u106 106),Z3300,Z609⟩,⟨(R u90 Z892 90),Z2230,Z3656,(R u90 Z892 90)⟩,⟨(R Z1127 u94 94),(R (R u114 Z2589 114) u122 122),Z4078,(R Z1127 u94 94)⟩⟩,⟨⟨(R u71 Z364 71),Z1553,Z2881,(R u71 Z364 71)⟩,⟨(R Z699 u94 94),Z1852,Z3382,(R Z699 u94 94)⟩,⟨Z922,(R u101 Z2307 101),Z3763,Z922⟩,⟨Z1187,Z2646,Z1187,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R u37 Z2710 37),(R u65 Z70 65)⟩,⟨(R u90 Z478 90),Z1586,(R u126 (R (R Z3205 u122 122) u125 125) 126),(R u90 Z478 90)⟩,⟨Z765,(R u101 Z1937 101),Z3515,Z765⟩,⟨Z996,(R Z2404 u39 39),Z3864,Z996⟩⟩,⟨⟨Z260,Z1394,(R u126 (R u114 Z2790 114) 126),Z260⟩,⟨Z529,Z1631,(R u60 Z3270 60),Z529⟩,⟨Z803,(R (R Z2112 u97 97) u106 106),Z3616,Z803⟩,⟨(R Z1073 u69 69),Z2477,Z3959,(R Z1073 u69 69)⟩⟩,⟨⟨(R u71 Z330 71),(R u90 Z1432 90),(R Z2830 u39 39),(R u71 Z330 71)⟩,⟨Z635,(R (R (R Z1791 u3 3) u33 33) u39 39),(R Z3315 u124 124),Z635⟩,⟨(R u90 Z901 90),(R u60 Z2242 60),Z3689,(R u90 Z901 90)⟩,⟨(R u7 Z1148 7),Z2594,(R (R Z4135 u42 42) u106 106),(R u7 Z1148 7)⟩⟩,⟨⟨Z386,Z1557,Z2887,Z386⟩,⟨(R Z704 u94 94),Z1870,Z3388,(R Z704 u94 94)⟩,⟨Z947,(R u101 Z2320 101),Z3793,Z947⟩,⟨Z1199,(R u60 Z2656 60),Z1199,Z1199⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1209,(R Z2670 u50 50),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R u65 Z422 65),Z1564,(R u121 Z2937 121),(R u65 Z422 65)⟩,⟨(R u7 Z723 7),(R u101 Z1891 101),Z3434,(R u7 Z723 7)⟩,⟨(R Z964 u67 67),(R (R Z2354 u42 42) u62 62),Z3824,(R Z964 u67 67)⟩⟩,⟨⟨Z158,Z1358,(R u101 Z2742 101),Z158⟩,⟨Z496,Z1592,(R (R Z3232 u59 59) u61 61),Z496⟩,⟨Z774,Z2022,Z3550,Z774⟩,⟨Z1022,(R Z2432 u103 103),Z3881,Z1022⟩⟩,⟨⟨Z287,(R u60 Z1404 60),(R u126 (R u114 Z2796 114) 126),Z287⟩,⟨Z569,(R Z1656 u94 94),(R u60 Z3281 60),Z569⟩,⟨(R u65 Z856 65),Z2218,Z3632,(R u65 Z856 65)⟩,⟨Z1097,(R u121 Z2525 121),(R (R Z4008 u42 42) u106 106),Z1097⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1472 u25 25) u61 61),(R Z2855 u103 103),(R u7 Z341 7)⟩,⟨Z652,Z1825,Z3329,Z652⟩,⟨(R u114 Z906 114),(R (R Z2273 u106 106) u124 124),Z3735,(R u114 Z906 114)⟩,⟨(R u71 Z1167 71),(R (R Z2618 u49 49) u59 59),Z4152,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1221,Z2679,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R Z436 u89 89),Z1569,(R u121 Z3037 121),(R Z436 u89 89)⟩,⟨(R u71 Z739 71),Z1905,Z3458,(R u71 Z739 71)⟩,⟨Z974,(R u126 Z2371 126),Z3830,Z974⟩⟩,⟨⟨Z182,(R Z1366 u59 59),(R (R Z2775 u50 50) u62 62),Z182⟩,⟨Z509,Z1598,Z3246,Z509⟩,⟨Z779,Z2029,Z3578,Z779⟩,⟨Z1051,Z2459,Z3885,Z1051⟩⟩,⟨⟨Z293,(R u60 Z1414 60),Z2807,Z293⟩,⟨Z596,(R (R (R Z1737 u33 33) u42 42) u50 50),(R u126 Z3292 126),Z596⟩,⟨Z876,Z2222,Z3645,Z876⟩,⟨Z1102,(R u114 Z2579 114),Z4071,Z1102⟩⟩,⟨⟨(R u71 Z361 71),Z1502,Z2869,(R u71 Z361 71)⟩,⟨Z674,Z1845,Z3341,Z674⟩,⟨(R u114 (R u90 Z910 90) 114),(R u37 Z2291 37),Z3758,(R u114 (R u90 Z910 90) 114)⟩,⟨(R u71 Z1174 71),Z2643,(R u71 Z1174 71),(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1231,(R u114 Z2686 114),(R u65 Z65 65)⟩,⟨(R u90 Z469 90),Z1582,(R u121 Z3041 121),(R u90 Z469 90)⟩,⟨(R u71 Z748 71),(R u101 Z1932 101),Z3489,(R u71 Z748 71)⟩,⟨Z992,Z2385,Z3861,Z992⟩⟩,⟨⟨Z187,(R Z1390 u89 89),(R u126 (R u114 Z2784 114) 126),Z187⟩,⟨Z522,Z1627,(R Z3261 u125 125),Z522⟩,⟨Z795,Z2054,Z3613,Z795⟩,⟨Z1064,Z2465,Z3945,Z1064⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1426,Z2815,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R Z621 u5 5),Z1765,(R u126 Z3304 126),(R Z621 u5 5)⟩,⟨(R u114 Z894 114),(R u60 Z2233 60),Z3658,(R u114 Z894 114)⟩,⟨(R Z1128 u94 94),(R (R u114 Z2591 114) u122 122),(R (R Z4105 u42 42) u106 106),(R Z1128 u94 94)⟩⟩,⟨⟨(R u71 Z365 71),Z1554,Z2883,(R u71 Z365 71)⟩,⟨(R Z701 u94 94),Z1853,Z3384,(R Z701 u94 94)⟩,⟨Z924,(R u101 Z2311 101),Z3784,Z924⟩,⟨Z1193,Z2647,Z1193,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R u37 Z2716 37),(R u65 Z71 65)⟩,⟨(R u90 Z480 90),Z1588,(R u126 (R (R (R Z3206 u94 94) u122 122) u125 125) 126),(R u90 Z480 90)⟩,⟨Z768,(R u101 Z1939 101),Z3519,Z768⟩,⟨Z1017,Z2411,Z3866,Z1017⟩⟩,⟨⟨Z261,Z1399,(R u114 Z2791 114),Z261⟩,⟨Z535,Z1632,(R u60 Z3271 60),Z535⟩,⟨Z806,Z2177,Z3617,Z806⟩,⟨(R Z1074 u69 69),Z2483,(R (R Z3971 u42 42) u106 106),(R Z1074 u69 69)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u90 Z1434 90),(R Z2832 u39 39),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z637,Z1799,Z3319,Z637⟩,⟨Z902,(R u60 Z2243 60),Z3691,Z902⟩,⟨Z1151,Z2601,(R (R Z4136 u42 42) u106 106),Z1151⟩⟩,⟨⟨Z387,Z1558,Z2903,Z387⟩,⟨Z705,(R u37 Z1875 37),Z3390,Z705⟩,⟨Z948,(R Z2325 u125 125),Z3806,Z948⟩,⟨Z1200,(R u60 Z2664 60),Z1200,Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1212,(R u114 Z2674 114),(R u65 Z21 65)⟩,⟨(R u65 Z424 65),Z1565,(R u121 Z2942 121),(R u65 Z424 65)⟩,⟨(R u7 Z725 7),(R u101 Z1892 101),Z3437,(R u7 Z725 7)⟩,⟨(R Z966 u67 67),(R u126 Z2358 126),Z3826,(R Z966 u67 67)⟩⟩,⟨⟨Z161,(R (R Z1363 u25 25) u59 59),(R Z2748 u125 125),Z161⟩,⟨Z499,Z1594,(R (R Z3233 u59 59) u61 61),Z499⟩,⟨Z776,Z2025,Z3572,Z776⟩,⟨Z1023,Z2435,Z3882,Z1023⟩⟩,⟨⟨Z288,Z1411,(R u126 (R u114 Z2797 114) 126),Z288⟩,⟨Z571,(R Z1658 u94 94),(R u60 Z3282 60),Z571⟩,⟨(R Z859 u89 89),Z2219,Z3633,(R Z859 u89 89)⟩,⟨Z1098,(R u121 Z2529 121),(R (R Z4041 u42 42) u106 106),Z1098⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z2856 u103 103),(R u7 Z342 7)⟩,⟨Z659,Z1836,Z3333,Z659⟩,⟨(R u90 Z907 90),(R (R Z2275 u106 106) u124 124),Z3743,(R u90 Z907 90)⟩,⟨(R u71 Z1169 71),(R Z2619 u59 59),Z4164,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1224,Z2680,(R u1 Z38 1)⟩,⟨Z440,Z1571,(R u121 Z3038 121),Z440⟩,⟨(R u71 Z742 71),(R u37 Z1907 37),Z3467,(R u71 Z742 71)⟩,⟨Z977,(R u126 Z2375 126),Z3854,Z977⟩⟩,⟨⟨Z184,Z1374,(R (R Z2779 u50 50) u62 62),Z184⟩,⟨Z512,Z1603,(R Z3258 u125 125),Z512⟩,⟨Z782,Z2031,Z3579,Z782⟩,⟨Z1054,Z2460,Z3886,Z1054⟩⟩,⟨⟨(R Z295 u69 69),(R u90 Z1421 90),Z2808,(R Z295 u69 69)⟩,⟨Z598,(R u114 Z1750 114),(R u126 Z3293 126),Z598⟩,⟨(R (R Z889 u26 26) u50 50),Z2223,Z3651,(R (R Z889 u26 26) u50 50)⟩,⟨Z1121,(R u114 Z2586 114),Z4072,Z1121⟩⟩,⟨⟨(R u71 Z362 71),Z1503,Z2871,(R u71 Z362 71)⟩,⟨Z685,Z1846,Z3353,Z685⟩,⟨Z917,(R (R Z2299 u41 41) u61 61),Z3760,Z917⟩,⟨(R u71 Z1175 71),Z2644,(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1234,(R u114 Z2689 114),(R u65 Z66 65)⟩,⟨(R u90 Z472 90),Z1584,(R u60 (R Z3077 u59 59) 60),(R u90 Z472 90)⟩,⟨(R u71 Z749 71),(R u101 Z1933 101),Z3508,(R u71 Z749 71)⟩,⟨Z994,Z2388,Z3862,Z994⟩⟩,⟨⟨Z247,(R Z1391 u89 89),(R u114 Z2786 114),Z247⟩,⟨Z523,Z1628,(R Z3263 u125 125),Z523⟩,⟨Z799,(R u121 Z2102 121),Z3614,Z799⟩,⟨Z1067,Z2473,(R (R Z3951 u42 42) u106 106),Z1067⟩⟩,⟨⟨(R u71 Z320 71),Z1428,Z2817,(R u71 Z320 71)⟩,⟨Z628,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u126 Z3305 126),Z628⟩,⟨(R u90 Z895 90),(R u60 Z2240 60),Z3663,(R u90 Z895 90)⟩,⟨Z1129,(R (R u114 Z2592 114) u122 122),(R (R Z4132 u42 42) u106 106),Z1129⟩⟩,⟨⟨(R u71 Z366 71),Z1555,Z2884,(R u71 Z366 71)⟩,⟨(R Z702 u94 94),Z1857,Z3385,(R Z702 u94 94)⟩,⟨Z926,(R u101 Z2313 101),Z3789,Z926⟩,⟨Z1195,(R u60 Z2652 60),Z1195,Z1195⟩⟩⟩,⟨⟨⟨Z87,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R Z2722 u49 49) u61 61),Z87⟩,⟨(R u90 Z483 90),Z1589,(R u126 (R (R (R Z3207 u94 94) u122 122) u125 125) 126),(R u90 Z483 90)⟩,⟨Z770,(R u101 Z1940 101),Z3528,Z770⟩,⟨Z1018,Z2414,Z3868,Z1018⟩⟩,⟨⟨Z264,(R u60 Z1401 60),(R u114 Z2792 114),Z264⟩,⟨(R Z540 u67 67),Z1639,Z3272,(R Z540 u67 67)⟩,⟨(R u65 Z840 65),(R (R Z2191 u41 41) u59 59),Z3618,(R u65 Z840 65)⟩,⟨Z1076,(R u121 (R u114 Z2516 114) 121),Z3982,Z1076⟩⟩,⟨⟨Z334,(R Z1445 u124 124),Z2833,Z334⟩,⟨Z641,(R (R (R Z1813 u67 67) u97 97) u103 103),Z3321,Z641⟩,⟨(R u114 Z903 114),Z2258,Z3696,(R u114 Z903 114)⟩,⟨(R u71 Z1161 71),Z2604,(R (R Z4139 u42 42) u106 106),(R u71 Z1161 71)⟩⟩,⟨⟨(R u1 Z398 1),Z1559,Z2906,(R u1 Z398 1)⟩,⟨(R u7 Z710 7),(R u37 Z1876 37),Z3413,(R u7 Z710 7)⟩,⟨Z952,Z2329,Z3811,Z952⟩,⟨Z1201,(R u60 Z2665 60),Z1201,Z1201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1215,(R u114 Z2676 114),(R u65 Z22 65)⟩,⟨(R u65 Z428 65),Z1566,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125),(R u65 Z428 65)⟩,⟨Z728,(R u101 Z1901 101),Z3439,Z728⟩,⟨(R Z969 u67 67),(R u126 Z2365 126),Z3828,(R Z969 u67 67)⟩⟩,⟨⟨(R Z163 u3 3),(R (R Z1364 u25 25) u59 59),Z2753,(R Z163 u3 3)⟩,⟨Z503,Z1595,(R (R Z3234 u59 59) u61 61),Z503⟩,⟨Z777,Z2026,Z3575,Z777⟩,⟨(R Z1044 u5 5),Z2456,Z3883,(R Z1044 u5 5)⟩⟩,⟨⟨Z289,(R u60 Z1412 60),(R u126 Z2799 126),Z289⟩,⟨Z593,Z1712,(R u60 Z3283 60),Z593⟩,⟨Z864,Z2220,Z3642,Z864⟩,⟨Z1099,(R u121 Z2532 121),(R (R Z4056 u42 42) u106 106),Z1099⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z1496 u89 89) u94 94) u125 125),(R Z2858 u103 103),(R u7 Z343 7)⟩,⟨Z664,Z1839,Z3334,Z664⟩,⟨(R u114 (R u90 Z908 90) 114),Z2276,Z3756,(R u114 (R u90 Z908 90) 114)⟩,⟨(R u71 Z1171 71),Z2641,(R u71 Z1171 71),(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1225,Z2683,(R u1 Z39 1)⟩,⟨(R (R Z463 u26 26) u42 42),Z1572,(R u121 Z3039 121),(R (R Z463 u26 26) u42 42)⟩,⟨(R u71 Z745 71),(R u37 Z1908 37),Z3469,(R u71 Z745 71)⟩,⟨Z980,(R Z2377 u106 106),Z3858,Z980⟩⟩,⟨⟨Z185,Z1375,(R u114 Z2780 114),Z185⟩,⟨(R Z515 u3 3),Z1604,(R Z3259 u125 125),(R Z515 u3 3)⟩,⟨Z785,(R Z2033 u39 39),Z3589,Z785⟩,⟨Z1056,Z2461,Z3940,Z1056⟩⟩,⟨⟨(R Z296 u69 69),(R u90 Z1422 90),Z2811,(R Z296 u69 69)⟩,⟨Z599,(R u114 Z1754 114),(R u126 Z3294 126),Z599⟩,⟨Z891,(R u60 Z2229 60),Z3654,Z891⟩,⟨(R Z1124 u94 94),(R (R u114 Z2588 114) u122 122),Z4075,(R Z1124 u94 94)⟩⟩,⟨⟨(R u71 Z363 71),Z1514,Z2880,(R u71 Z363 71)⟩,⟨Z696,Z1848,Z3359,Z696⟩,⟨Z919,(R u101 Z2304 101),Z3762,Z919⟩,⟨Z1182,Z2645,Z1182,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R u37 Z2703 37),(R u65 Z69 65)⟩,⟨Z477,Z1585,(R u126 Z3198 126),Z477⟩,⟨Z758,(R u101 Z1936 101),Z3510,Z758⟩,⟨Z995,Z2392,Z3863,Z995⟩⟩,⟨⟨Z258,(R Z1393 u89 89),(R u126 Z2788 126),Z258⟩,⟨Z525,Z1629,Z3264,Z525⟩,⟨Z801,(R u121 Z2106 121),Z3615,Z801⟩,⟨(R Z1072 u69 69),Z2475,Z3952,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z321 71),(R u90 Z1431 90),Z2824,(R u71 Z321 71)⟩,⟨Z631,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u126 Z3306 126),Z631⟩,⟨(R u114 (R u90 Z899 90) 114),Z2241,Z3665,(R u114 (R u90 Z899 90) 114)⟩,⟨(R u7 Z1141 7),(R (R u114 Z2593 114) u122 122),(R (R Z4133 u42 42) u106 106),(R u7 Z1141 7)⟩⟩,⟨⟨(R u71 Z368 71),Z1556,Z2885,(R u71 Z368 71)⟩,⟨(R Z703 u94 94),Z1869,Z3386,(R Z703 u94 94)⟩,⟨Z945,(R u101 Z2317 101),Z3792,Z945⟩,⟨Z1197,Z2654,Z1197,Z1197⟩⟩⟩,⟨⟨⟨Z141,(R (R (R u90 Z1340 90) u94 94) u122 122),(R u101 Z2729 101),Z141⟩,⟨(R Z488 u106 106),Z1590,(R u126 (R (R (R Z3209 u94 94) u122 122) u125 125) 126),(R Z488 u106 106)⟩,⟨Z771,(R u101 Z1941 101),Z3534,Z771⟩,⟨Z1019,Z2420,Z3875,Z1019⟩⟩,⟨⟨Z267,Z1402,(R u126 Z2793 126),Z267⟩,⟨Z546,(R Z1654 u94 94),Z3273,Z546⟩,⟨(R u65 Z843 65),(R (R Z2193 u41 41) u59 59),Z3619,(R u65 Z843 65)⟩,⟨Z1087,(R u121 (R u114 Z2519 114) 121),(R (R Z3990 u42 42) u106 106),Z1087⟩⟩,⟨⟨(R u7 Z336 7),Z1447,Z2837,(R u7 Z336 7)⟩,⟨Z644,Z1818,Z3322,Z644⟩,⟨(R u90 Z904 90),(R (R Z2270 u106 106) u124 124),Z3716,(R u90 Z904 90)⟩,⟨(R u71 Z1163 71),(R (R Z2615 u49 49) u59 59),Z4143,(R u71 Z1163 71)⟩⟩,⟨⟨(R u65 Z415 65),Z1560,Z2908,(R u65 Z415 65)⟩,⟨(R u7 Z716 7),(R u37 Z1885 37),Z3427,(R u7 Z716 7)⟩,⟨Z958,Z2333,Z3818,Z958⟩,⟨Z1202,Z2666,Z1202,Z1202⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2472821 ok2472821)
