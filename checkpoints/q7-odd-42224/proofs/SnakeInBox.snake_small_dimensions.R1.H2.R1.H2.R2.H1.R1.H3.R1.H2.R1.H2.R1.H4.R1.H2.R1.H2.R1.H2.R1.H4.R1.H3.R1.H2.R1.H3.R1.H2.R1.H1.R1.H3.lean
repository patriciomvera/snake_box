import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2452352 : Store4 := (node (node (node (node (node (lf 286739) (lf 106115691421873) (lf 7584096321) (lf 286739)) (node (lf 84628054252200188107210772) (lf 102762089264516544363790356) (lf 3490133) (lf 84628054252200188107210772)) (node (lf 56627600613411) (lf 1013431976714764496) (lf 138548935098396) (lf 56627600613411)) (node (lf 12617810068) (lf 132507057627309) (lf 14228111444) (lf 12617810068))) (node (node (lf 11342585993) (lf 14295834821) (lf 3326223) (lf 11342585993)) (node (lf 51129237020685) (lf 48934106603545) (lf 3408231) (lf 51129237020685)) (node (lf 32438747504683) (lf 107598678076773038304034852) (lf 105565599039546) (lf 32438747504683)) (node (lf 12953526441) (lf 1085498367650955440) (lf 16107159664) (lf 12953526441))) (node (node (lf 1433759) (lf 745551) (lf 3506473) (lf 1433759)) (node (lf 1318945) (lf 14832853147) (lf 3473785) (lf 1318945)) (node (lf 4228243495) (lf 66527500738633) (lf 138551351017536) (lf 4228243495)) (node (lf 68723839311931) (lf 8389566565) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 1253525) (lf 1827023) (lf 3547567) (lf 1253525)) (node (lf 7084274890716363292816) (lf 139103322218709) (lf 1032199) (lf 7084274890716363292816)) (node (lf 132503030849705) (lf 59930565189677) (lf 14227767375) (lf 132503030849705)) (node (lf 35738356244527) (lf 8523735103) (lf 35738356244527) (lf 35738356244527)))) (node (node (node (lf 1613961) (lf 869299194036617376) (lf 3252619) (lf 1613961)) (node (lf 119307817394327) (lf 121510330671253) (lf 3473751) (lf 119307817394327)) (node (lf 1384489) (lf 1013430876934635680) (lf 109962437656616) (lf 1384489)) (node (lf 35737953443865) (lf 1957999) (lf 15033368672) (lf 35737953443865))) (node (node (lf 92919001391241) (lf 56630687899719) (lf 3375385) (lf 92919001391241)) (node (lf 121508719730843) (lf 66526426865737) (lf 3309933) (lf 121508719730843)) (node (lf 1417261) (lf 1062977070777794724) (lf 12483280954) (lf 1417261)) (node (lf 34638576115739) (lf 958547) (lf 34638576115739) (lf 34638576115739))) (node (node (lf 10805715085) (lf 1925325) (lf 3522863) (lf 10805715085)) (node (lf 35736342732825) (lf 51133398294557) (lf 3391869) (lf 35736342732825)) (node (lf 11879702699) (lf 132506789388489) (lf 983107) (lf 11879702699)) (node (lf 35738221912093) (lf 8523849851) (lf 35738221912093) (lf 35738221912093))) (node (node (lf 14295474325) (lf 132506252353741) (lf 3457353) (lf 14295474325)) (node (lf 24741763391523) (lf 139103322218653) (lf 109961363914776) (lf 24741763391523)) (node (lf 106114751766673) (lf 68726792233005) (lf 16107044943) (lf 106114751766673)) (node (lf 11732696719620923834398) (lf 8523849825) (lf 11732696719620923834398) (lf 11732696719620923834398)))) (node (node (node (lf 1613989) (lf 811075) (lf 3416479) (lf 1613989)) (node (lf 7969822186296669536392) (lf 120960574849172) (lf 3514795) (lf 7969822186296669536392)) (node (lf 89464347790445215167578120) (lf 7181492323) (lf 11275272232) (lf 89464347790445215167578120)) (node (lf 1405158271937216536) (lf 132507192090799) (lf 15301804132) (lf 1405158271937216536))) (node (node (lf 24740957921293) (lf 99135754527523827993837576) (lf 3522845) (lf 24740957921293)) (node (lf 6375858207) (lf 123709622493385) (lf 3391859) (lf 6375858207)) (node (lf 90673421238059478307651620) (lf 1908841) (lf 13893107776) (lf 90673421238059478307651620)) (node (lf 94905178124558541550665754) (lf 1007667) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 7674638256168252833928) (lf 7315497029) (lf 3391803) (lf 7674638256168252833928)) (node (lf 106113677910169) (lf 68725718556701) (lf 3359103) (lf 106113677910169)) (node (lf 16040583343) (lf 128108407095464) (lf 116561655005256) (lf 16040583343)) (node (lf 16980091067) (lf 8255135803) (lf 16980091067) (lf 16980091067))) (node (node (lf 47830433718291) (lf 132506252353681) (lf 3244363) (lf 47830433718291)) (node (lf 11611218085) (lf 1826911) (lf 131951596797976) (lf 11611218085)) (node (lf 132503030800529) (lf 132507057873069) (lf 16912449615) (lf 132503030800529)) (node (lf 12953575599) (lf 8523817025) (lf 12953575599) (lf 12953575599)))) (node (node (node (lf 1122313) (lf 55531042086981) (lf 3211535) (lf 1122313)) (node (lf 32437539397651) (lf 12617969311018801217558) (lf 3457381) (lf 32437539397651)) (node (lf 6789194545579406164104) (lf 107598678076773038304280644) (lf 131952938975276) (lf 6789194545579406164104)) (node (lf 1515673) (lf 132507057660081) (lf 16912449638) (lf 1515673))) (node (node (lf 647215) (lf 8560226109437932765320) (lf 3375401) (lf 647215)) (node (lf 12819095703) (lf 1794139) (lf 3375481) (lf 12819095703)) (node (lf 8707709976289488437388) (lf 62129454243913) (lf 125357211287616) (lf 8707709976289488437388)) (node (lf 104466222637210) (lf 13651140117477859147826) (lf 104466222637210) (lf 104466222637210))) (node (node (lf 46730922074131) (lf 663631) (lf 3375425) (lf 46730922074131)) (node (lf 106113677861009) (lf 123709890977949) (lf 15301640199) (lf 106113677861009)) (node (lf 26941055115281) (lf 16040960235) (lf 131954818023496) (lf 26941055115281)) (node (lf 16980123837) (lf 16980476092) (lf 16980123837) (lf 16980123837))) (node (node (lf 10604445847) (lf 5839151123) (lf 3375445) (lf 10604445847)) (node (lf 1417381) (lf 1843297) (lf 105563585773596) (lf 1417381)) (node (lf 103366442385556) (lf 132507057823949) (lf 125358553464916) (lf 103366442385556)) (node (lf 4362592313) (lf 8389599329) (lf 4362592313) (lf 4362592313))))) (node (node (node (node (lf 1161964990027153414) (lf 106115691421857) (lf 3187075) (lf 1161964990027153414)) (node (lf 84628054252196339615170568) (lf 102762974726248130400632852) (lf 3539285) (lf 84628054252196339615170568)) (node (lf 56628003282983) (lf 1013431976714764448) (lf 10470015004) (lf 56628003282983)) (node (lf 12819161239) (lf 139104127590605) (lf 983126) (lf 12819161239))) (node (node (lf 11342651529) (lf 15369576645) (lf 3522835) (lf 11342651529)) (node (lf 85837127663781805736280084) (lf 66526426882121) (lf 3457383) (lf 85837127663781805736280084)) (node (lf 32438613270563) (lf 129757943210180) (lf 131953878499386) (lf 32438613270563)) (node (lf 12953526425) (lf 1085497268139327664) (lf 16912449656) (lf 12953526425))) (node (node (lf 113261375897744) (lf 876623) (lf 3522857) (lf 113261375897744)) (node (lf 18144022470681) (lf 122060556427418) (lf 3539321) (lf 18144022470681)) (node (lf 7449468967) (lf 66527500738601) (lf 12885934144) (lf 7449468967)) (node (lf 33539064438813) (lf 8389566549) (lf 33539064438813) (lf 33539064438813))) (node (node (lf 14295441557) (lf 1958095) (lf 3178821) (lf 14295441557)) (node (lf 2617548835) (lf 123709890928797) (lf 92369177608216) (lf 2617548835)) (node (lf 132504104607919) (lf 68726792478765) (lf 704591) (lf 132504104607919)) (node (lf 35738356244511) (lf 14093884496544365527102) (lf 35738356244511) (lf 35738356244511)))) (node (node (node (lf 1220749) (lf 869298094524989600) (lf 3293443) (lf 1220749)) (node (lf 119309428072601) (lf 120960776315076) (lf 3539287) (lf 119309428072601)) (node (lf 22542605918217) (lf 6913040483) (lf 116559507521576) (lf 22542605918217)) (node (lf 66524816023593) (lf 69826438324327) (lf 138553498501216) (lf 66524816023593))) (node (node (lf 110511187435657) (lf 1687751) (lf 3424537) (lf 110511187435657)) (node (lf 2214846487) (lf 48933972287513) (lf 3285391) (lf 2214846487)) (node (lf 24741897609229) (lf 13208364209916567371846) (lf 12885450816) (lf 24741897609229)) (node (lf 67624193450011) (lf 958515) (lf 67624193450011) (lf 67624193450011))) (node (node (lf 14026940553) (lf 1925339) (lf 3309873) (lf 14026940553)) (node (lf 53328528777241) (lf 68725718605853) (lf 3416479) (lf 53328528777241)) (node (lf 11879702695) (lf 132506789388457) (lf 16912449603) (lf 11879702695)) (node (lf 68723839311901) (lf 8389615675) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 14295474325) (lf 132506252353737) (lf 3490121) (lf 14295474325)) (node (lf 55528088969251) (lf 139103053717709) (lf 10201194520) (lf 55528088969251)) (node (lf 132504104607917) (lf 110016824881924623630434348) (lf 16107823216) (lf 132504104607917)) (node (lf 12953575611) (lf 8523849793) (lf 12953575611) (lf 12953575611)))) (node (node (node (lf 73735) (lf 1613893) (lf 3482023) (lf 73735)) (node (lf 7969822190145161576584) (lf 990910679573102740) (lf 3375461) (lf 7969822190145161576584)) (node (lf 89464347826477860678582280) (lf 6913024035) (lf 138549740404776) (lf 89464347826477860678582280)) (node (lf 1405189058732695576) (lf 131407344681134) (lf 138553766936676) (lf 1405189058732695576))) (node (node (lf 42334217805837) (lf 99135754527527676485861384) (lf 3359011) (lf 42334217805837)) (node (lf 10805829787) (lf 123709622493337) (lf 3424627) (lf 10805829787)) (node (lf 90673421238057828838834188) (lf 66527500755045) (lf 116561118134336) (lf 90673421238057828838834188)) (node (lf 94905178124558541550600218) (lf 811091) (lf 94905178124558541550600218) (lf 94905178124558541550600218))) (node (node (lf 82814444134824463330082835) (lf 14832771277) (lf 3440955) (lf 82814444134824463330082835)) (node (lf 123705863954585) (lf 68725718491165) (lf 3383707) (lf 123705863954585)) (node (lf 1450033) (lf 1925227) (lf 13422477384) (lf 1450033)) (node (lf 139100906021037) (lf 2072701) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 47830836387863) (lf 5839167571) (lf 3293515) (lf 47830836387863)) (node (lf 1384613) (lf 69825364451415) (lf 10201530392) (lf 1384613)) (node (lf 132504104607889) (lf 139104127639781) (lf 16913129596) (lf 132504104607889)) (node (lf 12953575583) (lf 8523751489) (lf 12953575583) (lf 12953575583)))) (node (node (node (lf 22541666230281) (lf 11953868503918762827842) (lf 3244303) (lf 22541666230281)) (node (lf 50031738724379) (lf 1777753) (lf 3506533) (lf 50031738724379)) (node (lf 8560118009301034123428) (lf 107598678076773038304280612) (lf 11543707692) (lf 8560118009301034123428)) (node (lf 12953526441) (lf 1085498367919587536) (lf 1032294) (lf 12953526441))) (node (node (lf 9961593105864873607174) (lf 8560262138234951729288) (lf 3408169) (lf 9961593105864873607174)) (node (lf 14966579351) (lf 6376104027) (lf 3408249) (lf 14966579351)) (node (lf 1433647) (lf 66527500755017) (lf 12885737536) (lf 1433647)) (node (lf 1548349) (lf 8389599349) (lf 1548349) (lf 1548349))) (node (node (lf 46731190509587) (lf 647239) (lf 3408193) (lf 46731190509587)) (node (lf 123705863905425) (lf 139103053766869) (lf 16107044871) (lf 123705863905425)) (node (lf 91882494649641645491191824) (lf 15906726059) (lf 13422755912) (lf 91882494649641645491191824)) (node (lf 16980091053) (lf 16980345020) (lf 16980091053) (lf 16980091053))) (node (node (lf 1253401) (lf 1744981) (lf 3391829) (lf 1253401)) (node (lf 15369347237) (lf 123710025212121) (lf 13892812828) (lf 15369347237)) (node (lf 12617973924) (lf 132507057823917) (lf 131955623329876) (lf 12617973924)) (node (lf 4362575929) (lf 8389599297) (lf 4362575929) (lf 4362575929))))) (node (node (node (node (lf 1220745) (lf 869299194305118384) (lf 3195139) (lf 1220745)) (node (lf 84628054252200188107194376) (lf 102762974708232082422267924) (lf 3359063) (lf 84628054252200188107194376)) (node (lf 10846892702916925472774) (lf 1013431976714698912) (lf 94569274638376) (lf 10846892702916925472774)) (node (lf 104465954029718) (lf 139104127393965) (lf 16912449622) (lf 104465954029718))) (node (node (lf 13490135177) (lf 15369674949) (lf 3211543) (lf 13490135177)) (node (lf 85837127663780156267462668) (lf 48934106505241) (lf 3391851) (lf 85837127663780156267462668)) (node (lf 58827831877675) (lf 129757943210148) (lf 12483231802) (lf 58827831877675)) (node (lf 12416524441) (lf 1007733) (lf 1032312) (lf 12416524441))) (node (node (lf 1187857) (lf 12175328519692063703106) (lf 3522861) (lf 1187857)) (node (lf 35736342749213) (lf 1810525) (lf 3219847) (lf 35736342749213)) (node (lf 7449600047) (lf 57731139051561) (lf 15301640259) (lf 7449600047)) (node (lf 68723570860077) (lf 7852564565) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 14295441557) (lf 1712209) (lf 3227973) (lf 14295441557)) (node (lf 87650737709102135901454371) (lf 139103322218701) (lf 102264782405656) (lf 87650737709102135901454371)) (node (lf 106114751766697) (lf 68726792429613) (lf 15301640271) (lf 106114751766697)) (node (lf 69823350956091) (lf 8523849849) (lf 69823350956091) (lf 69823350956091)))) (node (node (node (lf 1351829) (lf 565315) (lf 3326211) (lf 1351829)) (node (lf 6789122479188201341064) (lf 120960776315028) (lf 3359067) (lf 6789122479188201341064)) (node (lf 31338833174537) (lf 7181475939) (lf 11275124776) (lf 31338833174537)) (node (lf 66524816023577) (lf 69826438324271) (lf 15033417824) (lf 66524816023577))) (node (node (lf 110512261177481) (lf 1646665) (lf 3473689) (lf 110512261177481)) (node (lf 4228128799) (lf 66526426865689) (lf 3482023) (lf 4228128799)) (node (lf 59926403964965) (lf 13208364209916567371814) (lf 109964048269376) (lf 59926403964965)) (node (lf 94902964506261946789871642) (lf 1007715) (lf 94902964506261946789871642) (lf 94902964506261946789871642))) (node (node (lf 11879587985) (lf 128657491869900) (lf 3309881) (lf 11879587985)) (node (lf 35736342732817) (lf 53332555767837) (lf 3441021) (lf 35736342732817)) (node (lf 12819243183) (lf 132506789159081) (lf 1032259) (lf 12819243183)) (node (lf 68723570745373) (lf 8523833403) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 1745045) (lf 123709085524113) (lf 3162443) (lf 1745045)) (node (lf 55528357404707) (lf 139103053652125) (lf 10201251864) (lf 55528357404707)) (node (lf 106114751733905) (lf 132507057873125) (lf 983119) (lf 106114751733905)) (node (lf 106115691405487) (lf 8523817073) (lf 106115691405487) (lf 106115691405487)))) (node (node (node (lf 188423) (lf 55530505183301) (lf 3514795) (lf 188423)) (node (lf 7969822190145161560200) (lf 12617996333166656897094) (lf 3391845) (lf 7969822190145161560200)) (node (lf 89464347826477860678565896) (lf 7181459491) (lf 11275321384) (lf 89464347826477860678565896)) (node (lf 1581241) (lf 1974385) (lf 15301853284) (lf 1581241))) (node (node (lf 647185) (lf 8560262142083443769540) (lf 3457315) (lf 647185)) (node (lf 12819112095) (lf 123709622395033) (lf 3473779) (lf 12819112095)) (node (lf 90673421238059478307602444) (lf 57731273498697) (lf 12885606464) (lf 90673421238059478307602444)) (node (lf 94905178115550791936065562) (lf 811059) (lf 94905178115550791936065562) (lf 94905178115550791936065562))) (node (node (lf 1220629) (lf 14832738501) (lf 3309887) (lf 1220629)) (node (lf 123708011454623) (lf 123709890978005) (lf 3408255) (lf 123708011454623)) (node (lf 26941189365801) (lf 7449960491) (lf 125357748158536) (lf 26941189365801)) (node (lf 12953559213) (lf 114852565098911132447113276) (lf 12953559213) (lf 12953559213))) (node (node (lf 10256777031044682629126) (lf 6107603027) (lf 3342667) (lf 10256777031044682629126)) (node (lf 15369314469) (lf 123710025195679) (lf 138548666662936) (lf 15369314469)) (node (lf 3959840803) (lf 139104127639725) (lf 1032271) (lf 3959840803)) (node (lf 1581121) (lf 8523620417) (lf 1581121) (lf 1581121)))) (node (node (node (lf 40134926082057) (lf 11953940561512800755778) (lf 3260687) (lf 40134926082057)) (node (lf 1286173) (lf 48934106603593) (lf 3539301) (lf 1286173)) (node (lf 8560118009301034123400) (lf 107598382910851810972958756) (lf 138550008840236) (lf 8560118009301034123400)) (node (lf 12953526425) (lf 1085498367919587504) (lf 16107110512) (lf 12953526425))) (node (node (lf 1302673) (lf 8560262142083443769480) (lf 3424553) (lf 1302673)) (node (lf 14966841503) (lf 104576584825608357357961242) (lf 3424633) (lf 14966841503)) (node (lf 3288719399) (lf 66527500754985) (lf 131954281152576) (lf 3288719399)) (node (lf 35738222026797) (lf 8121131109) (lf 35738222026797) (lf 35738222026797))) (node (node (lf 46731190542357) (lf 778319) (lf 3440961) (lf 46731190542357)) (node (lf 123708011454617) (lf 139103053766813) (lf 983047) (lf 123708011454617)) (node (lf 106114751783085) (lf 130857723322538) (lf 138551887888456) (lf 106114751783085)) (node (lf 16980091037) (lf 139104060407996) (lf 16980091037) (lf 16980091037))) (node (node (lf 31337759301641) (lf 46734814781461) (lf 3424597) (lf 31337759301641)) (node (lf 1876133) (lf 123710025212065) (lf 131951865233436) (lf 1876133)) (node (lf 12617973908) (lf 139104396091597) (lf 14228062292) (lf 12617973908)) (node (lf 4362543153) (lf 8121098305) (lf 4362543153) (lf 4362543153))))) (node (node (node (node (lf 1351817) (lf 869299194305118368) (lf 3227907) (lf 1351817)) (node (lf 88520954929289) (lf 102762974726248130400518164) (lf 3408215) (lf 88520954929289)) (node (lf 11745435815) (lf 1013431976446263456) (lf 105564391079976) (lf 11745435815)) (node (lf 1515577) (lf 9298226494919463764140) (lf 1032278) (lf 1515577))) (node (node (lf 13490266249) (lf 1630279) (lf 3277079) (lf 13490266249)) (node (lf 85837127663781805736230924) (lf 66526426882073) (lf 3441003) (lf 85837127663781805736230924)) (node (lf 128655344124075) (lf 129757741613220) (lf 138550948364346) (lf 128655344124075)) (node (lf 106115288604825) (lf 958563) (lf 16912466044) (lf 106115288604825))) (node (node (lf 1140957193) (lf 1794253) (lf 3359023) (lf 1140957193)) (node (lf 18143888220177) (lf 68725718605909) (lf 3375485) (lf 18143888220177)) (node (lf 91277957943850287122169894) (lf 66527500509225) (lf 16107044931) (lf 91277957943850287122169894)) (node (lf 68723570860061) (lf 13872496542763149099064) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 1286293) (lf 101553901350691461298487312) (lf 3408201) (lf 1286293)) (node (lf 1351717) (lf 123709890863261) (lf 105563317338136) (lf 1351717)) (node (lf 132503030833321) (lf 59930162339885) (lf 15302516836) (lf 132503030833321)) (node (lf 69823216705583) (lf 8523849841) (lf 69823216705583) (lf 69823216705583)))) (node (node (node (lf 1613973) (lf 680003) (lf 3350935) (lf 1613973)) (node (lf 7969822190145161576596) (lf 118761551593620) (lf 3318163) (lf 7969822190145161576596)) (node (lf 89464347826477860678582308) (lf 6778806307) (lf 131952670539816) (lf 89464347826477860678582308)) (node (lf 66524279021593) (lf 69826438291503) (lf 131956697071716) (lf 66524279021593))) (node (node (lf 110512261243017) (lf 99135754527527676485877828) (lf 3522841) (lf 110512261243017)) (node (lf 4228112407) (lf 66526426767385) (lf 3359091) (lf 4228112407)) (node (lf 59926403915789) (lf 13208337187768711561254) (lf 12885549120) (lf 59926403915789)) (node (lf 94905178124558541550665770) (lf 1007699) (lf 94905178124558541550665770) (lf 94905178124558541550665770))) (node (node (lf 14027202705) (lf 6241755205) (lf 3359035) (lf 14027202705)) (node (lf 35736342700049) (lf 51132995575837) (lf 3473789) (lf 35736342700049)) (node (lf 16040452263) (lf 131957033566376) (lf 13422420040) (lf 16040452263)) (node (lf 12953559227) (lf 8255266875) (lf 12953559227) (lf 12953559227))) (node (node (lf 1237015) (lf 132505178546321) (lf 3195211) (lf 1237015)) (node (lf 55528357437477) (lf 9298154428528259072156) (lf 125354526933016) (lf 55528357437477)) (node (lf 132504104607913) (lf 139104396091627) (lf 1695864) (lf 132504104607913)) (node (lf 106115691405471) (lf 8523817057) (lf 106115691405471) (lf 106115691405471)))) (node (node (node (lf 319495) (lf 55531042054213) (lf 3547567) (lf 319495)) (node (lf 32437673631771) (lf 12617996333166656897046) (lf 3424613) (lf 32437673631771)) (node (lf 97318121824393) (lf 1876069) (lf 105564659515436) (lf 97318121824393)) (node (lf 1515689) (lf 132507057856689) (lf 983142) (lf 1515689))) (node (node (lf 647199) (lf 7969930299079227113608) (lf 3211559) (lf 647199)) (node (lf 14966595743) (lf 119311240331416) (lf 3252619) (lf 14966595743)) (node (lf 6936768500368374268044) (lf 57731273498665) (lf 123158187999296) (lf 6936768500368374268044)) (node (lf 104466222637226) (lf 679987) (lf 104466222637226) (lf 104466222637226))) (node (node (lf 15944596496403) (lf 15906611405) (lf 3350935) (lf 15944596496403)) (node (lf 123708011454621) (lf 139103322218715) (lf 12885426183) (lf 123708011454621)) (node (lf 35737416605737) (lf 109412288176133265261609002) (lf 13422608456) (lf 35737416605737)) (node (lf 12953559197) (lf 16980476124) (lf 12953559197) (lf 12953559197))) (node (node (lf 10671562903) (lf 5704933395) (lf 3211601) (lf 10671562903)) (node (lf 15369314469) (lf 122610177917086) (lf 10201579544) (lf 15369314469)) (node (lf 3959840787) (lf 139104396091621) (lf 1695870) (lf 3959840787)) (node (lf 4362592317) (lf 8389599345) (lf 4362592317) (lf 4362592317)))) (node (node (node (lf 10268844169) (lf 125908377215173) (lf 3293455) (lf 10268844169)) (node (lf 51129505521691) (lf 66526426882133) (lf 3359079) (lf 51129505521691)) (node (lf 8560118009301034107016) (lf 107598678058756990325784612) (lf 11543756844) (lf 8560118009301034107016)) (node (lf 12416524441) (lf 1085498367919390896) (lf 138554572243056) (lf 12416524441))) (node (node (lf 1433745) (lf 647245) (lf 3457321) (lf 1433745)) (node (lf 8191210140627843104918) (lf 14967087323) (lf 3449251) (lf 8191210140627843104918)) (node (lf 7449485359) (lf 57731273269289) (lf 12885884992) (lf 7449485359)) (node (lf 35738222026781) (lf 8121131093) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 10537345173) (lf 1695943) (lf 3522881) (lf 10537345173)) (node (lf 123708011454609) (lf 123709890928845) (lf 16912449543) (lf 123708011454609)) (node (lf 106114751783081) (lf 1941613) (lf 13422805064) (lf 106114751783081)) (node (lf 1564735) (lf 8523735135) (lf 1564735) (lf 1564735))) (node (node (lf 84628054144109948558278664) (lf 102762974726248130400632900) (lf 3473749) (lf 84628054144109948558278664)) (node (lf 1368103) (lf 123709890896033) (lf 10469965852) (lf 1368103)) (node (lf 12349374612) (lf 139104396091565) (lf 138552693194836) (lf 12349374612)) (node (lf 96716463925156082222497824) (lf 8120967233) (lf 96716463925156082222497824) (lf 96716463925156082222497824))))))
set_option maxRecDepth 524288 in
private def p2452352 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xea231cc221052518de0ea85ce8c6b0194146462584e60a522e1c31f0032170a30cc49f0655042e19a830b02151226114832a8217121c24485dd088e112418f823102160cba307c27305060a542ffc5b1090d17ce2f2827e865300441914297852e0ca404045f188ba07fa2f6c34b0bd917560b885fe8b87084c11b428b8516003c14644d386c2134a039c07300e210222b5c16b03aa082a2b3c3650851159610b83450aaf0c641d9827e8aa7062402e80c90c25154615085d48a8b0a842ab44ed812e030c05144d9899a11bc13f44d3861a10a2265c391073d10ce0ba830f086513160bb82770865050e0a1813f021d02ae055808288970c3418c417b88e20c3c20340fb81f605ea0adc44b02b512fe270854d0b9112d61578550895b06542e144a5861e12b2009c013094a1722259c5650a8a13642e444a3832a082c251820681c704540718112896315cc126446d870611b2247c48f06fa14f200dc01b018e02121c1c377070615ac126446d8b1e159c23644ad81d60c6a253c01b019e0212231c1d90751100e0ec81dd09f10ea60ca817c843b11d4201840d08c605d41d4821c849f0a0c1278284857709d404d82c905760af2252c20f041a0a1215dc27505760a0a212c27304ee109403a427d82ea03ac187827d0841128e0f985f6892307741ed41b5813206d2247c53104990c4e1558312802700540098082885303bc18d4329890a10a2111c22306510436086823086270d1410b85e682b30dfc1ee40e582460c4c072403182b200c409a448d84ee0a0a239c121081111ae077811488c313dc157855e80a301442a984e880a30a8c15784ec804300840284457861a10821d4c30f0841097e1df83a88457097c115440d88ae1032122c48f048900ee247803a8007123c00141ef898a07ba202c4c50809051e230814680a71184029444388c2110a222c461088910d625f84348867132c21944238996108a228c4cb08a111a6248846a883712b420d4449895a128a223c4ad08d10af626982bc883f134c20f40e589a603921dcc4b5077110d625983b8886712c41dc4357894e0d5a211c4a506ad0af624682bc848b11cc12241478892051a20fc447028d039621980e4883710d407240538846014a01dc41f0075102e20d803a8007102c001440d881a000a257c3c5095d179e1e286188623084418845c1878a18921d4c29f0b8109f61d4827c8baf0ccc2f94393877e183a17bc3bf0bad04760cd811c84cf0ef42f34105802e041210ec20d0439086e106821a84b309641334075802a01d2130c26105ed098e1318392883b107401d4425800617c42124405880a000a227c4d3089d178e02685e28c670d1c1e3442189a610821adc3f707ca16820dbc35b036d12ae1a083c6883b12ac20e42ef813a0bba2efc1a7041509f61d9827d063d155e139828284ab0154047425384aa094c11a450d83e607c402145098a120d1c19d850c8a13142419e855682db05b42ef4631890a12e2317c273053112de003808c88cb12dc232462d86fa0f5a2f0c19b0bc118ae1fc85a688eb11d4122462987f6150a313c1d702f11896139829d042e0a142f2831886230c4418985ac875f0ebc14145cd842e173223ec3c307aa11f4141462381fe044a267c229065d05a60b4815d00851266267849882f707540bd442b897e10aa217c19702fd105e20b842e8833106401d462186160caa30fc0650c3b03cc0bf443f81f2147a209c413087d186e1ff858c8ba7069430d45bf83b216fc2e7c19502f516fe0ca81d90b7d170613983c70b9e0a0a21ec4bf087911ee0ec85c088230f1423d84110ba5186e07985ba88e311c4122449587fa168223dc3c508f6125430c45cd86160c62257c30b04e60a142e6847909a612ba30cc31f07660a12200c4010b41185e10b85d48c2b084c14046138556184600e80848c1f0aa4306c33b078d021e04381188c170d341d143ad87aa0eb418d448181a61202242c4d30909182606c816d034e0822303c1cf02f518161bb83d68c0714041f285028c0308d4004823c8bff058402145fd86da0c8a2fdc3770b5117e60ec83da8bef05cc0b180428beb0dbc236c37d0499100e201846d048917ce1de830b063517c626284048bdf09cc14b41af879a06ba23ec4cd08df12fc23e41ef88de09120f6c1ed03dd17b61bb83248bd70d7c16283d68bd3076c0bd441388261302267c4ad099d179e1858333063d07be0f780428bcb1264256847e8bc3041c2f045e3829a02d402145e183e2061208ec15f020e0472218c41708610a1e14384948bbf057c02145dd899612522edc1cd0386149a2ecc37f07b1175e14f85d584e60a122e9c4bb078d174614285cf8b6212ea2e6c273078a0ee224bc4bf092d172e0b783a08b7b0dcc2de45c98076091420c84c508dd171e036817e8b8b03f40bf45c381fa05ea268c4d309a117060bd85bf801a05f225ec4bf097916f61c1824c8aa70a9c2a945bb80c205fa240c0db0085108625783b8881f00ec2078420882b105424044c9899613222dcc1a1040916de249849f89a6127a025c34b02e2047c02583a28813000c01d8405098a1062203c0030812101a2dac4ad093116ce0ff845f882e117a2d8c4cb08f503de07b83248b5f08642d6c003048a101c25b84708b570b841eb45a983b20f62143c4cb09750a0614083a9050d) (ReplayFast.packedGroup 6 0xc2c1da856d0a9213742048453087a10d4087827504ee040406640c587e616741ae81db0a36055c0dd8493093a03142d9440986ba076c28d81d10a4a077427f81bb076a15b42a484dd035e06c409181250132026c066867d0b210336185833701de16bc18f40c587e616741ae81d10a4a076c28d81570876113c0ee84ff03760ed42b6854909ba0314066843902ea05dc204443b8242040c1c7841e887306bc0d8812102460264204431389e60c4c1c9c3eb0b450e1619a83c50be5084619b8564827f084409f4357817210fa19cc3bf0a090cc60848392843b0dfc10e432186ee17c2189c5f50ae50be6064805d010109660cc867c84670a742f441fd86fa0932067c1e5079a085c1a2801d055601f41d782f902ae03bc21284390876110421e85b10bba11a422e8313064208cc0ff827d0c820d9c067847704b107ee172838507b904360e883d907b612341b782d7049901f61d78187021a06240c6807d0ab607f4007c511001e07ea013c3a107460dbc131400f801e09ac1a68027045608e20fec10d031a046e1f9859c80fb04340c681890a22046c1d783f30b3a17b41ae859103ba13fc02e82170556165c07b8583045217a423c847f090a111c317807d0461046e086807b07d601d2016c34d0baa00b4083811a805b0d342ea802d008507ee310817e83f30b941eb410d87e60fc41f585a303f207ec0fe83af0b3a13cc2e9810c82fb0e2c1ab410d830e19f42cb851106ba0744292818702fa146c2b784ff076a15b426e854904f61644336810d06160cdc077855b056a09ac0a482f100c200ac2c1804104e6098415c82d707ae0d7c2148493093a1344210844507c605d40bb8135071600cc2d6410d830e05f428d859101de0cdc185827b0cda085c18f84930936127c234810d0c7a160a07bc59706620cd419c85910b3a0ddc07b402b856a1204047809500ee00aa33fc2cf043209fa1dac3cd0a4a07441aec3db07b20b5c1da414986020c1c17282d7090219741da8391073e05241ae467d80c21712086c29b0b0608a408684ce8cf7156c2ce82b5005e0d34135822b047919e6139829d05290cbe19a832e8c4303cc288450584e60a7c141446781e603e428243af83ea12da03ac4f5031a168a00ac01500e90e961d283ae8283050419643a786de185218ec3330c410bae18e83a7064108ee133853a845f119c1174011802208ea16dc2db05d50e4e2848597067e156a143c393042e0a1a33bc21704cd19b6336857c8af30efc1de85788c2f0cd42ad45e9878a185a1dcc41b077105f60ed85e9001a05f233ac011052508d618583370acd087e10f8349046919ce1fa83ef0a7d19c61dd83bd0b25188e3118184896f12dc2a1858d0cdf0ffc2d244b78cde14fc33784b68be70c2c10b85f3063d19be1fa83f10b1119b61e2859085db0bb430a466b87e2163225bc3ef0a6d001e003817e887f02d425b438181ce04540ab843e81b30364068804286f3146c1c083710cb90a3e1bc836d0cb9074e0e983d884430884147401f803e0252015c02b008519a61ed848d07b2140c334851e896b0ab425a42eb85d60932311c107008514c60a98622891f14f41b7848e82db14c40b645d58a621752251c53109450936298824c82d314c40b4450d8a6214322f1c5310bc517de29885f6890314c424041ed8a6207b2021c531008519a616e83750c29199e155855a8adf07742b74665842608e232cc0650cb1019e03386268cc703d42e3429584520a521d4c0670751198607c8636821708a408582948bdb03d42f64659804602522bbc19902fd15ce030817c8adf017c0bec19902f914c62b786590a6215ba035c06b075114c629885bf0aee15ca32fc5dd070515de1f28576880b0d2c07a84048cb30fc42bb4655882a1102143c28704cd12361ec825707b5016602c848c8c8f0ba41ed417b842e0aa40bd442786ca085c2ab441d86da0c9203ac41d084e01d22f8c37906da12c22b2c3bd0616191c214446b887a17c2212c34508d508761c083710961083e1078424841b083410e427d878a09f22abc3c30aad0f46106865882f70f140bd4073802a01ca1d5c3c50ac90aee1e882ba82730eac09c4425802a109225fc575097d17360cd86548acf0f042b344a78312129a072c17501c90e0e19a85cc86e70dcc1c1465d8ade093230ac57704990c8e16286150645112615f8260865f0c2c1e2827304520a7410b832f08920a1231ec29d045209cc1e2830b066a085c18f8493093612142348415053208c4142806f0032015404844678c7a119a24cc49907a90c6e18583350635196e10b82848cab0474083815f0ca9133e19a830b099d196610a85ac8caf085c1e2831e8cab001c08d465384e60b4402e847c8aaf0f54266846f092e155a2e6c3c50b99194618f805501ce05fa1d4c1d70751193e0f582048c9b0d64131464b805e047a016c02d023d17d60e881d90a4a079429f4005811e001404945bd85a2151227dc4fb049910de2b785bc876b15bc2fa430d8a52071c281417b850a0ecc18c4139876a04e41e3413f861a05ea09ec10f08260f1a09cc287063504de09f813d0659049e09c813706e2049a202c16f0342046a082c405086e0412324c5d70c8f0a1c1e3464580ba097a321c00502fd10b62da842c8c830164202463f894218f62d8827e8893112423f463b80da)) (q (ReplayFast.packedGroup 6 0xd7206ec0dd06b90ad615a835c85ff0bfc1ae427184e20d72136c26d06b909ae135835c85fb0bf41ae42f585ea0d72134c26906b90b7e16f835c85cb0b941ae42e385c60d72174c2e906b90bee17d835c85670acc1ae42e185c20d7206bc0d706b90ac6158835c876b0fc42ba43af87de15d214ac1270c620c52093c2a30529021e06c8107010e1782024c049024d05960b281d50b7106e605981b8875b0d34325432586960c92163c4c90b62073416882c6874f06540bf43a58bae091a11dc19504750d761ae858907ca1632194c34b06da0ca420e439380ee00121c6c2d1084d0d761ae858886ab02f410340d186aa03442fb435d8cd60d7429b437583b218ea1b9c3bf0ba20f1a1aec5bf0b150b6e16d828a86ab05cc10281f101b10d16286820882e70674103820b02e61432191c07703090c6e0388082862b0a8c3064313877e0ab41e342c7874a0f52142c2c705090c460a8826284df081c105817303d90776137803f069a0e8432681dc83970ef40e542cd832a03cc3034247859a091c0ca847b0b310be6105820703e605b2173c2d106710b362cb83e50b35025e08d8096855f07642b942478b2e14ec1f8859a847703f42e341fb8bba13241d641b1868214fa074c0e90b5906be1e081fb0469025e1e681b1035e025c04c8472837f06fc0fdc365093107e626785b70635079629a85070a7e139c29d8539054e063c10841d383b2173a0dbc1ed036d072e15784aa83930f942a041c1848e092c1c341bf868a159a0dec5390a2e03bc283418d831a141c0c784e6831b06340c584e2823f08ec29c407381ea0d2c08f4047808e03140398529038206f42d34073818a01cc28181bf0b1a011c0e4851f0396169c1898400837f031402380730a06072c2d381c90a3e06ec0fc81d280e7031418a8158808f0314023818d0b49011e06281e50b4e05641df82ad008e01cc28a83ff07fa16342d082e7037e140c0ed80c900ba147c0ab81ff08b611742d8842b097a154c2af81fb0b2a0d0c1e341fb8c0a0ddc1a4832280e703140f285a702b20efc156804707fe0ff42c685a10bda0b9c2ca850301920174166826b069a01cc0a981ff08ba12f40fd859a80e716342f6859505ce0e8c1af850300ba16340398586837f06fc1ec838d07b50b36056855e83f70ccc1e340ad877e0d041e384bb0b62177405641f987b607ec1ba82d70c2907de02e83c30b790776137860a837f0df40fc41ab8242107a0d4c37308da0dbc2c740ad8682085c0bd85eb0501029e188832d06aa106a023c1f7008d028e0ee83d8808f06fc06285a5031a0a840f285a706ba032402e839303a2076c294851f07fa168402382c5059a163430283d70b2a0d7c03985150422166a039c3bf0542166c115833306160f1c2e084c30976157c20b85b104d60d34042855100321992023c1e1031a06fc13982a100ba02b406483bf018a15342ba84e10a8a11e4241841708620be404280a3014e06ac04d81a9008e00cc0398420872703142d280c503ca169c1ec83db091a0ffc1fe858d0b420e3616b83a686bb03142d28503018a0c560f285a703ba191c30d40a38192017405141bf818a161a0dec1bb037a06fc33442e783ba191a142c2750505088e074810101c902c628082e70b1502b605880ac815f08cc2ff867880e7172418a8072815b02b4057829684430fec2d241e587f6056606285a4823705d409181ae821f065c01640cf8046047a062c3f1001d01f630c84b8801f003c087402b80da0882007c0c50726003c15882e100da18e2007c0c507e61674007834907260ddc07b400f821e15f4015800f0542160a007c57d0cda033c2c8858307e61674062807d07260ed41ae81bb03a2076c0ee85250a3613fc08d8511032e003a08dc02b00ba0324139856d09ba1524062822d02ae07fc22c845b08ba16c4219842b050a093c15d82f9094e01c4039820d027e04841b0838d0845033e0f280cf0a4904360cb86210b8d03de07e8222818b043c1c9810d01ee033c29281e5072603142ad802b0376076c0ee851b09fe03241f9859d06ee17b4288815703fe117421585530b5615f207bc0c50056061c0c4807d0a22198c2be40cf821e046c1c940c5821e033c0318393019e16442ad802b0b060a942be83f30b3a0d740ee84ff00ba08cc2d8859701ee0c2c11480c482370744086c35d0235033e0878393019e156c01585110b220b84086852503ca046c1ae81bb003a06240ac81dd0a3613fc06483f4821b0e4c06782e103a20f6a067c5110b22156c26e8549072600ac2be866d07e60ebc2ce835d021a06ec0ed8525019e146a0acc1db02b10fd60ab846b08490fae0cb85c6866f0da41b1847480c7065c036861c803f018c00f402b80560664279431383b61762015c02b03ea0fac279857d0b4601940bf8313096e0b8433a4313856612da0a4c33b06661552087c3f50b1100ae189802b0b2d03362e98510805713cc0cc84f307d6168c1f9859d075e09ec01585110cf617b42c180f70cda164414e82290616085c06285b10bba194411940c58942121c19583df0c4900ae13d867d0cda0ebc1f9859d06ba076c28d867d0b2203bc19b830b02ae0744292856d0a92137403e80c5063e134c10b855b04d60ad4030802b021e0524020817502ee098415c80cc821f0d740ed851b0cfa164419b84d301de) (q (ReplayFast.packedGroup 6 0x5a097c1450281046610b82a90502120c23f84310b6a19dc1c180ed06ce04bc07880a4819b0194149400d819a065408c851f019a146c00683e503b21472006c51b0a3e00340d980cc801b05b428d80cd001a118c1fc851c836706b41f68518835b081c10280d50bed05b628f851b019a074c1f2851c82b3067c02080790bc10466066851f03e2146c1f783ed07ca103c28c851d03b2128a016c0e70059045e0848466821b0ac4145410784d60ac4115821e819b145c062851e8097144407981170a2204640838159021a0334279840f0b0616940e985a307920fac2be819b054206b40dd81d503ae146c27f816d0ca616441f3835f04121674025850c835b074c051825482b3045c0d681590b4506b61f485a4833f103c104418b82e214320c1c34b04e205fe1d083a306b20c4208cc621023105b615083650ca5046608b8511033604343218118822f144406684f30a7e011c031857c821b03342798511022e14fc023810d0af9045e288811702b318840e941178b4a168c0b782428123056429f402f869a00ba008c1990b4a00442c0806502fe0fec2d383ff05660b8433a4011875e045c2d2851502da157c00883ff0569004628a816d0abe039c2d28343077e062c337809100de161c14f83c70972130c25d8485088617743178381044e00640088247062e099c1a782130835024628a85a506860efc0c5819900c202442c3824700320a7c1ae84c308860e020b6c0e70b4a062c1438246822f06642dd402f805e0ad411e40db835a0ec40d940d984c20afc2868271061102360f98322810f0374146840b0a19010e18583350cad00a60798029033e021c021808c80530364043819f0052045c1a2404381b2041c02140d9810e0be40cf80db02da0804191404380ee060c3048042810f0364043408d80c2023206dc19f0232021c014834481a7036c0698042856f0c14181826b056d0bb6158826b0611057e159865881b3057c06c42dd83a20764290428d81ba08220b2c06505660a32051c19b02de0594102406780ce0dbc05142cd80921452033c49105ba0bb2024c0f30ba613dc024804707d61602024c54300ce150c18785a7059a0122187c5bf0a8501262a185a50a060c341fb85a10092161c29483f70b42147c18783cb064a174c27b865300c61602187c35f06ca0c3c2ca43258ba613dc1538586861f03d419242cf85c6140a033c1a101e6019a164c3f90b490a561b38361083905ee1548341042e0f1418c817b08960ecc187805b04fe103416482cf052910760768354862b0b841eb407d86760c54114807c883709ac11b441985ba12420eec2c5060902d60ca81cf0946193c05a85f682e305c40ee4409898612ec22185dd0b8604520b3c5810afa10242be83e50b7e15fa0b2c50d01be0be2078c09901360d52024c16701e2075425181650a1a07c4024440f81aa037c021423d84d608f2205c271060d10061a6840088130fc429943dd80ca171205cc0b9047e0e3612c84f681730fe411f84f70b2a0d0c05c83fb0a8603741ad80d1037607540e781d70a3e14a428183cb07ba0e341358309058a0fd60d78246871b16541ee80dd033a157c1c68581000f0194003809487bb0acc15a8581071a157a05cc0b90b020a7c2c340b98b2a0f7414d83f9047e13dc12383fb0a8603741ad826b06120b5405c819d00ca023c03b826087bb157c151858687a301940d1808e875f09642ca439183ae035c251423f8776063c1d7835d048d06de16f82d50c2902e6135823f060202e418382c505c60b5406a85030c2a17dc0218391073e0dc428f81cd035e0f2c29481cf036d0ebe15383e50b0d0d7619e83c6812f16840238543031e07642fc83d9091a0b141bb836f0b2a18541a182dd0a06017412f85868027006c0094035806a025a074c03501d1000601a8000866f00d419b4355806a16b200ac035002904fe01a813e85fb00d41e842db806a1722106c0350419004e01a8012848b00d412241ef806a07ba14ac03508e909b601a840e84d300d420c403b806a00ea12ec03508e1096e01a840a82e7037c28640d181a205ca12ac5a30b4a090e1f3859c82d3081c10581f302d1090602a805d0c4e13f211fc26d01be0c1a0fdc18f0c2106e616a828a829b0b5412640b984d20b7c18040358ada00d42b883e50ae9013e0dc836f07ad00e617281fa806f0b941ee40358ada0ebc12385630486090411f8039006e00d412e825b05fa0b6c29781d90ada013c27582a7076a15843128485097202e42b483f506260ccc2fd84b281730fb42ba404f85b614bc12381d904ba013c15a82b30a9e15841df8273052a0fd41ae8574809f0b6c29781a303b20374103820b029a097412d85f9060e0b14170804f0ac2010c1df829f0172095430742fd8ada15d417e83f10a5d0bf60ec819507b60b5c17e835504c1100613583a287eb061c1f9c4a301aa037c2fb850d04090ed617085f886bb0fb42b442db876a15b20fdc2d7049906fe17083da814f0ad406e83088003000405340978386025a082c3c1037d005e00b8104834f0f040fd4087834e021a068c19d01a106e615882da816b02d40dc42f983360be2183c30706b90c16182835c86070c0c1ae430186020d72184c30906b9036e06d835c81bf037c1ae40d381a60d7206ac0d506b90b6616c835c85af0b5c1ae42d585aa) (ReplayFast.packedGroup 6 0xf3410c812e826309cc1e685b104fe19fc097c12f01b1041e26b852b06160ccc1de811f052a0c62058c037016200e612680390c5902c6008835306de0c540b380c5020e14b41a8810900620f5c1ec82c5080602c402e8345052504be078811385e60af2083c01101fa031c0a480c50a5a004406382a9042e0c2c1de836f020e0e6c1c483d7058a05b429a4107842e004406383bd06de0f5c13282a9058a14d41398229045d03f60628538806f0a0401b40eb81de0a1a072c40f05fe132a071c0dd0bbd036610b82190419035e02e82ba806f07f40ec80370499032e28380470a15032619983bd0c9102c60dd853f0a56135c16e81190a71027604e80b0818f003c29f40c3877e0a7c1e384bb0bba16c410b817b015a08f418f40b980ae141c0ec8513010e144204fc5f70519021e1f2801080af031400840498616091a019c449060d0056171803a8023169400885a70c5216940248515002a015c2c040158b4a169c1ad85a5002a13dc1fc81a30566021a008c09f0b020044019409f8022150c2d280490a2a16fc02b409781f2074a035c0d7007500462d2801109ee005424a401180920042034c3a90075015e2d380b909760d6c1fc8015072213dc01d80dd05a2015c2ca80150719019e06c81ac80b30f3c22b403b807613e40628502807713fc2df8602800312ec2ee85b10972127c260843304fa12940ba810101d609d42f3825101ca00041b58245095100c60d581db07b1005600a85a500ce18aa00ac5a50062019c2d38015009214541fd8543047e12ec2ca80c100760b141c880578b4a0d0c0ca80b5064a0c340778365034d00ee2d2803100ce169c00a80490a2a0fec11f84bb0992130c22184b9089e16540c780c100d6140c06180c704de1604176855f003a150c0608195064a00ec212401580b2150c00a851502de07b40c1850c802b01ec2d280150b02041c230818f0abe007403385a7047e130c20b80310182025c02c8543068e161c034850300ae031c06184bb099212e42278195064a00ec071405780ae0c6a01dc1cd0a8616941dd80c10a9a13840a98155007609b422a81e9032a02d4104852903e614341e58271060a098415c833707aa027c16980db024a12fa034c0590752150a02cc0150b02025c01880c90a0608940348290802b019c2d3804700b20b4400a8059008e150c03385a7006203042d2855f0b0e09ac1a481f70b6212ec05c851502de066c0bf40598a06011c1c88542802b16940248515068e007415680670b4e08fc25d85b10776016425c849f0986063c01884e1072a030c06381f700ba038c14183b3002a091c09b815a802b105c00e808302aa005204bc0cb0b02019c2d385a50062025c2a180490a2a08fc25d85b10722140c0fb858681c713842a684430092145407184070226096c0818246819700c404b8543036e0db407e832705120e9a04bc04701920b3c2c040678b4a0e540338581012e0b32033c03100ce140c06580c9076a150a040c07100ae0202018c5a50092145401883950592169c04b858107fe00ce1ba85428063169401885a707f6150c01980b50a5100ce02485150b4a00c42d3823f097613242ee84c3082e08840358503039a0eec14283cb025e16541b283d505a60b2c019412f8062169c2d280490a2a08fc26183fb0a86105c142807b020e157c23081fb00aa04ba019c27b0a9a13841a180ef09a610a4175825d08ca161c153821b027e015c0fd4031844201ac28182850b4a012428a818f0a9a13840a282e106460c540df85290bf216541af837d06de06ec2a180ef0c2a0ae4018849d074900c60ab845f088a07fc01881350262078c0f08269006604940f74221850a08842d381db037d088612a82210a8501ae14285a500ce169c0358628850b1604023854304de0e44281426f809214542d28395012e169c11f84bb0b620174173858683db05bc1a5819b0b9a067a06cc1ed01be09ba043c0dd072617dc14680d9010d09e60e780d084ef13d4023857e83830cfc244417f82fe08220c8c05d00b60644001c0030899060613b805b050505a62df859280db076c03680f9030100360b4800c825304a40e041bd825206f210ec21d001903ee07d800c82bb0574006421f82520e1a0eac371001906ae1bf800c81f303e4006414383aa0032097c0fd074d03a62ce80138682004c27882af0a7a03142d040138026167c2bd80470b7e14f2009c2470af6011c29e81950132143c0c782ad077e151c26d833d062612e426184bb082e10c422185b10bba09e411a858f043e0a1414c81bb03ae073c27e852305a20b1c276805905060d8c1b480e90766004c24f814302aa040c09781aa8533011c256853c84f3003407c857b008e14f431b800c813302642df83410b39026629e80630af6011c2e984f080a705dc04c805704f2014c2458298869f049409943458ba6141a1a0c35b0b3d0cae06e81a3064b15ac006432386ee0c52187c1a307b90c0e29585470bf6152a0adc03b02b50be6189816685cb0314273429389ee0a2e06285bf09cd0a061b785a884ab198400641db83b60032120c37b001908f602d8294836709ac0d940b185b202c210fc58f01fa0902053c26b014d074622884d507c502c60e882e50161074625882e909f506ce069830682d705ac006416d845209cc31f832a828b07440df414184f2)))) (q (q (ReplayFast.packedGroup 6 0xe00181090096009400f800b010e01d42a0400b8152007c0018187014602fc286820304e205bc010800b085d02fe0b78158815303cc001401f8ba6000e0658003030e007a048c0dd060e0afc05d83d105dd00ce06e850d03e609c4019401f81ba017c159801f00ef0e4c04f401f8566037400f850c80bf095c012832b000a016e02d82ee8007000c02bc057004a021c2a040038006024202dc02504b204a2001c5110006032a002c0dd01a606b4105805f0bed000e06e81f509ba152401285a300f6061c1af82c501a206ec00281df002214340f581f1079209c4292807701860c1c2ad829b056615f42c183c304e60f5423e84c7099a113c237849707561644120828f023600ec02d8003032501de00281f30891001606880dd004a095c146809f073201dc05482fb000902a618380bf056602a416082ee8197061c1af802501960b5401d810b01fa14442be81890a7e00dc071801081fb03f40c6410b804a13d404384f2820f14340f8820104e2098c1d040cb84ae0094126810705de032c279804f0319032e08580cb01fa1442085c189031e013c29f410783aa0db40c382c5004a005408585a30b22144427981cd031214fc01b81070a49042e00a82c5004a063407e84f509c613bc0e680b509ca041e1e583f481fb063c07cc0b900cd017e02f835702f1038e2d18525038e03362d1858309e60f24066405980b2168a070c53d004a150206cc229054a08c2031c06302cd02ae155801d0156184a01dc2d90075034e0eb803a80bf017c01d40a9815200ea038c1c30231014e0388052819b0a8432940c3856a06ca05bc3c50cb502ce0b7840080a30c5c028408d833a0232058c39f073617541a840af85660332013c1f507f60ff41ff8593004e163a056c16f01c502862bc866c813b096c16d8407024a05dc0da409b842e0a74257406180c203e42bb408b87d202262df85a28103143410082710745019e0ca83f280b30714292405183520c842cf404f872200ea026c3ef002101261f480108073027401d4037839e019a018c07b00a100be13b8540804b009c012802d85ae17e2013c02f00f6009416b83d706be106401d83db0062004406386050572013407e8167018a0b7429a83cd005a0bc415b80c1004e09cc26b805d055a0ef403d80b9031a06f41a1831306e604e425c84c300b2105c04080d8804f009416b802f00f600b4178804d056e18140088167018a14d420c803b00ba03f41eb835f0072031c123833306161704013402d809a009416b86050022059c0628535005e106401d805d01fa01ec01c80c7005a0adc01b818d048e02bc013c52d04d6009a01bc02f00f6013401282d70c0a00440b380c5018e0f6c16e8535005a0adc0608273079a135c20c803b00ba0ab407e83bd07ae0d7c0188039057202b414b852d00e209ac01380b9037a0d0c2088313043212e409f81390841009e1a6802702e200da016c02505ae181400880c701fa00b41998246805b009416b86050022031c01883db07ae0d7c017804d01fa059c0628535009e065c17a8419007601741568039049600b424385ef00de01242e0852d04d60d340b883a10622188a016c1970b62177411983a5005a14b2027c07b017206340de83430626022425d404d805e009416b83db07ae0d7c0188605021a0044063804d07e214e2026c011018e0fc400880c7077a01ec02881bb0a560b7429a852d036201341d284930bba113c242849f09760f1c0c7824703f208a418e838f07be0f84093811b0281013607383eb037900be01282d705260594149802505ae0f5c1af8419007600c401c8011018e181415c80fd018a059c29584d7009e04240d28535005e039c07683ad0a5a06c4123830b0b820644061402f809e009416b83db05ba06ec1eb835f083200ec0188011018e0ae429a804d005e14b2026c4d70a5606c4026404f8022031c01282d707b602e40188605037a0b741e684d70a560ef40dd83d706be106401d82b90a6a09cc14f83a50926127424d8497088a105433f82470616047c2108177009e0364092817c809f0a7c13982f704fe02841a78354809b09cc1de821705520bac24e849b088a105417b867f04fe016c0508133024604941aa40398022031c01282d70c0a00e41eb83db07320c24182829b05e20bd42ea80b9009a0a4c15982b501fa03140b383bd009d013601282d700720f5c1cc830505ea17541af80310022031c302807b07e2079201cc02505ae0f6c026802505ae106401c80e1016602dc1614039804a0b5c1eb839707320d7c01885e3002218140698161029602e401c830105e218d406380fd018a059c1de80ef0a6a0a7c0278601044e189424380898bba0e92027c53504e614b41238217021500e6044808b030900de02080e0804b091c012837707b200dc008860505c2031c2f681670172031429a833d04b20ba401d82c505160634322402581620094170804e804b02c40088037072a031424780390022059c06280fd018e00c41a983d707b20b1416e8403004a14d402e83cd09ae14ac18583bd04e6151423c847f084216d40bb8175025e041c04d8112804b0a4c012802f845600ba012c293056a004407e8167018a0f5c16280c7006209ac012411f82ea048c08083b8804b06f41de822b0a6a047c1098025046d047e139829f04fe179408f412f84e6) (q (ReplayFast.packedGroup 6 0x16400883c905a20fd2001c1a300b60374001815f0af9000e02d80030ab602b4069800107a609e402c80110792009c1b283c1042e0b442c1829d0011000e05380030165005e000801107ca031a004c27300a9000602d8011018a0384007800100260ed42cf4001848e016c0138025002e144c077800900f6003c07e83bd06160004018855d06a20324019835f02a60e741c4807d0b09000602d8011018a03840008167002e009c00f810c8003091c02d8025002e144c007802706860ef4004807b01fa004418984bb0bba134c15685b1097203bc2a584df018a038418580c906ce02d40278527079a000406b84c506a9005e00b80628043016c012826b016600ac158812905da0c0406a8260802f091c02d8011018a03840d0816f0042002402e800f055a009401b8527079a176c084854b09be009c011855d005214342c2819f0452026c197813b00a605d400b4029804e085c199830b077a011401f803d01be09c40cf81df006a0c64014836105e2077403840358022009c249849b089e105401a83b7016d00a60138333061600441e683bd0632099c1af836706c203b409680b101e20e240e880da804706840b7802100ba0ab4059834d03160d7c0cf82090082178408e80c1021e01bc00c80e700fe10b42eb400980b6004406280e1004e014406e81a30052059c1598065012a008c00f8009015d00a6008805b004a03140708051004e00a400f8513014e03bc12380250aba009c28980110616010c2498485093e017c33c83df0381017e012858480b700441f7805a801f004400780890a7d016e008805b07d2168a02dc011001e16fc29f40578212012a02ac4d907a9014614984f4801b00340b98050804f009c29c8169010e1642028c205040e05742074027804e1642023c0c707ca150433980248077037418340398242040c0f3838f02aa051a019c01d031e072c2098424805f0fb4008401f804a168c1628513068603bc01c80dd003e061c017826b056a0c1c2c28449017a02ec046805707a2023c04980ff02a615fc02a80190222195419c402f804a00e4289801f030e03bc162855d005e0a6c159857f0b0a09cc1c28246805f03741c98033013d007e01c80dd004a144c18b85a3003e091c017855d06a203ac2bf82b301a206740408076805f08b40174039804a168c27a80fd007200942d184f501fa091c28980ef06860ef418b801f0aba0d4401880eb0c6600742bf84c305be0b5422184b1022a054c033819501ca0204104402f804a1574017857f05be00e401d84f48073091c11580250b0a144c077802f0afe0b7c16a84b1056209ac18585a306660ef400f82a7078e10240a980e5060e09840ca81f3041100be012827b0072092412582ef008e0ad4027802e808f009413d80390492092c177826b048e011c1158600808f08ac012834d0a260c2c2d1833300a203bc13580250b460ef40ab804708120f1a028c04f0a8100e601c8010808f009402885a2807300e41358247004a168c00f82c5018a1504059804700a30a7c2c240478a2603bc06285410b460ccc1de854b09be08441e3836106ce12e425d85b10302011c1cf81530bee04f407f8101011a02d41aa84f501ae149a023c5a3077a16c40c0849f0a2603142a0830b0666152c26f8389065a02d408085270262161200fc047004a00440288003003d01460628540808f021c023401f8022011c1f28011004a031400f8540808f0044063801f000700ac02d80510006007c0084003848e011c1b6800304ae0d7c162802504d6002c015834902ce0e840b180a905de0afc0618011016a065407181ad07ca02e427a8585067a191202dc26b008e016c1a483a10402019a02dc02b00a3095c012805b01e500ae008801f056200aa01dc26b004a068c06e82b5000a0c1c0488448803f00ec0d1801f05aa017a00fc03b0346007c00280f90656091c001835f058a00941ca80790b4601442c9855d04220a8c2c2401f8656068c12b816f003e0094125812900ea0d2c067403b848e000c16280250076059c16a80150142028c1f2804a814700941628003048e00ec0b382d5002a028412b835f072a13d42d184df0a9601442c9855d0962144c10e80310ce2052418580c903960d4c0d080ed0972130c25d8037089e10c42ee8527063208540788025034200dc2ed80e7058a10bc05f805503be029409580da81430d7c1ca807909ea168c0288593043a00c41084079879201e41f285910ab60de418581cd020901e61f2828e8077000c1af8025072a01e412080a10146168c147803b0197073406640a3858a0f9427a80510076017412f85848143091c012833100960f9419d855c80f3091c03c81490c2e164203cc27b01420184123800306be009403c83c707ca12ec065859280f309ec030835f058a00942d185910ab60f2410b85570376019a030c0610cce13ca030c4b5055213a202dc12905de013a02bc1a30519011e02b819500ae06641ac8257004a093416a81670146004417280470391015e02b83590c9a010403c826302a2053c0c2405786b2095c02b814d02cd015e12b8359015209ec12b802500b60d6412b80f300ae197403080a305aa059a079c14300cd032e32f855c815300ec12640a389e6011c29f407581ea087c08b402180d6034c105401f804a02b4069861f05dd002e1a6826b0b95) (ReplayFast.packedGroup 4 0x9ac004825300760afc177400780220f9c00183e50afa00a403480e9000e00240e680cd06be004a005c021001e002c0a7826280570f941214029809201342d140078012001a006c02d001a16a2003c26b02d6001c1d14001861e0002013c3030001009607d8000804717ec00040218652000200fc5fd0001005e12c8000802b01cc000401381ee0002007c4050001003621b800080130d24000400784820002002c0f50001000e11d8001800600441f780110002031429f8005012e168a002c0490007000c00880c50a7e00040a181950019000e0028003000200bc0798012800b0044062808707da0382001c0110006031c00883e5000600440628541000201b2001c2550003004400083ed000200441f3800e8003004400083e50b3a000400883e5048e000400281cd000e156c26e8017000600441e4802706160cd402b8511003a08d40d7849309360b2c05a849f08d214941118583054a08a406c81c100a60e2c17e4007800200441f282470002016c00b80070afa00240e680210a220ac413580110792009c0d782c505da0c0406a81b904c10026035801505d9001e001807b00220004013836507a6032c002c05b009e005a001c01100020f9402d801709e603740d180030afa0acc003400380b6068c00180050002144401383d304f2))) (q (ReplayFast.packedGroup 3 0x3e123800b07ca012c2a484dd09e606540128069039a0f4c00480370a4a160c1148053000615f41e180cd00ba0b440fb860f06d20d8c23c82f304ba088c203400b80020f942ad400980220fbc0454005800a06840b786430029001e000855d00461562000c5bf000e168c0048001001600bc074400b801208ac00740098022091c00384f50b46000c2bf83bf055a002c289833d031e0be426184bb082e110c2d8800900270fb40744009832a01a402e802904d60024033822b0b0a1544109801f0472041c00c8083010a01bc06081850a620822005c0070b4600a400583ed0131001e00b8006801f00a415a8069014e) (q (ReplayFast.packedGroup 2 0x4006800b0b4500060018013048e000c005800900a20654012800103ea0e54011804f00ce00dc0028167000e009c2d184df0376149c289850900c201741df80fd079a00741e384b9098612ec2278223082e16c405580830036035c107824f00720272005c0170022002c1f284f30056003c155800302cd) (ReplayFast.packedGroup 0 0x110006031400080c707da14f2001c0c5008e000600b80110012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2452352 : (runProg 5 (evenMask 217) (s2452352,get4 s2452352 0) p2452352).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h64 h66 h90 h91 h122 h123
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2452352 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1634,(R u64 Z3284 64),(R u1 Z15 1)⟩,⟨Z569,Z2139,Z3713,Z569⟩,⟨Z921,(R Z2482 u128 128),Z3978,Z921⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2795,(R Z4139 u127 127),(R (R u90 (R Z1339 u89 89) 90) u122 122)⟩⟩,⟨⟨(R u66 Z179 66),(R u66 Z1753 66),Z3390,(R u66 Z179 66)⟩,⟨Z670,Z2227,Z3786,Z670⟩,⟨Z1025,Z2567,Z4050,Z1025⟩,⟨(R u90 Z1431 90),(R Z2910 u128 128),(R Z4164 u127 127),(R u90 Z1431 90)⟩⟩,⟨⟨(R u71 Z330 71),(R u37 Z1879 37),Z3514,(R u71 Z330 71)⟩,⟨Z758,(R u101 Z2311 101),Z3862,Z758⟩,⟨(R u7 Z1146 7),Z2661,Z4077,(R u7 Z1146 7)⟩,⟨Z1504,(R u57 Z2951 57),Z1504,Z1504⟩⟩,⟨⟨(R u90 (R u66 Z480 66) 90),(R u101 (R u71 Z1999 71) 101),Z3620,(R u90 (R u66 Z480 66) 90)⟩,⟨Z805,Z2367,(R Z3937 u127 127),Z805⟩,⟨Z1215,Z2760,Z4114,Z1215⟩,⟨Z1555,(R u64 Z3220 64),Z1555,Z1555⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R Z1657 u128 128),Z3322,(R u66 (R u65 Z65 65) 66)⟩,⟨Z579,Z2161,Z3721,Z579⟩,⟨Z970,(R Z2487 u128 128),Z3987,Z970⟩,⟨Z1411,Z2806,(R Z4150 u124 124),Z1411⟩⟩,⟨⟨Z184,Z1773,Z3432,Z184⟩,⟨Z688,Z2237,Z3816,Z688⟩,⟨Z1076,(R Z2593 u122 122),(R Z4064 u127 127),Z1076⟩,⟨Z1459,(R u57 Z2917 57),Z1459,Z1459⟩⟩,⟨⟨(R u71 Z362 71),(R u101 Z1892 101),Z3543,(R u71 Z362 71)⟩,⟨Z770,Z2336,Z3874,Z770⟩,⟨(R u71 Z1158 71),Z2685,(R Z4097 u124 124),(R u71 Z1158 71)⟩,⟨Z1514,(R u57 Z3106 57),Z1514,Z1514⟩⟩,⟨⟨(R u66 Z484 66),Z2051,Z3656,(R u66 Z484 66)⟩,⟨Z865,Z2371,Z3948,Z865⟩,⟨Z1222,Z2773,Z4124,Z1222⟩,⟨(R Z1578 u27 27),(R u64 Z3267 64),(R Z1578 u27 27),(R Z1578 u27 27)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R u37 (R u1 Z1678 1) 37),Z3331,(R u66 (R u65 Z71 65) 66)⟩,⟨Z596,(R (R Z2168 u105 105) u122 122),Z3763,Z596⟩,⟨Z993,(R u57 Z2499 57),(R Z3996 u124 124),Z993⟩,⟨(R (R Z1415 u26 26) u27 27),Z2836,(R Z4155 u124 124),(R (R Z1415 u26 26) u27 27)⟩⟩,⟨⟨Z261,Z1842,Z3458,Z261⟩,⟨(R u7 Z725 7),Z2260,Z3835,(R u7 Z725 7)⟩,⟨Z1098,Z2647,Z4069,Z1098⟩,⟨Z1470,(R u57 Z2925 57),Z1470,Z1470⟩⟩,⟨⟨Z386,(R u37 Z1911 37),Z3591,Z386⟩,⟨Z790,Z2348,Z3880,Z790⟩,⟨(R u71 Z1175 71),(R (R Z2697 u115 115) u124 124),Z4105,(R u71 Z1175 71)⟩,⟨(R u90 Z1533 90),(R u57 Z3124 57),(R u90 Z1533 90),(R u90 Z1533 90)⟩⟩,⟨⟨Z497,Z2057,Z3665,Z497⟩,⟨(R u90 Z901 90),Z2382,Z3956,(R u90 Z901 90)⟩,⟨Z1227,Z2783,Z4128,Z1227⟩,⟨(R u91 Z1584 91),(R u64 Z3271 64),(R u91 Z1584 91),(R u91 Z1584 91)⟩⟩⟩,⟨⟨⟨Z141,Z1729,Z3384,Z141⟩,⟨Z605,(R Z2194 u59 59),Z3780,Z605⟩,⟨Z1017,Z2562,Z4013,Z1017⟩,⟨(R u91 (R u90 Z1423 90) 91),Z2901,(R Z4160 u115 115),(R u91 (R u90 Z1423 90) 91)⟩⟩,⟨⟨(R u7 Z316 7),Z1867,Z3508,(R u7 Z316 7)⟩,⟨(R u71 Z748 71),Z2276,Z3858,(R u71 Z748 71)⟩,⟨Z1128,Z2653,Z4073,Z1128⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R u57 Z2929 57) u59 59),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨Z444,(R u37 (R u7 Z1962 7) 37),Z3614,Z444⟩,⟨Z801,Z2359,Z3927,Z801⟩,⟨Z1194,(R u101 Z2729 101),Z4110,Z1194⟩,⟨(R u90 Z1539 90),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u90 Z1539 90),(R u90 Z1539 90)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u107 107),(R u57 Z2080 57),Z3707,(R (R (R Z541 u67 67) u73 73) u107 107)⟩,⟨(R u90 (R u66 Z907 66) 90),Z2435,Z3965,(R u90 (R u66 Z907 66) 90)⟩,⟨(R u90 (R Z1335 u89 89) 90),Z2791,Z4134,(R u90 (R Z1335 u89 89) 90)⟩,⟨(R u64 Z1613 64),(R u64 Z3276 64),(R u64 Z1613 64),(R u64 Z1613 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1635,Z3318,(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨Z570,Z2140,Z3715,Z570⟩,⟨Z924,(R Z2484 u128 128),(R Z3979 u127 127),Z924⟩,⟨(R u91 Z1384 91),Z2796,(R (R Z4144 u107 107) u124 124),(R u91 Z1384 91)⟩⟩,⟨⟨(R u66 Z181 66),(R u66 Z1754 66),Z3410,(R u66 Z181 66)⟩,⟨Z675,Z2231,Z3789,Z675⟩,⟨Z1028,(R (R Z2588 u113 113) u122 122),Z4061,Z1028⟩,⟨(R u90 Z1432 90),(R Z2911 u128 128),(R Z4165 u124 124),(R u90 Z1432 90)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u37 Z1880 37),Z3515,(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z759,(R (R Z2325 u105 105) u125 125),Z3864,Z759⟩,⟨(R u7 Z1148 7),Z2662,(R Z4078 u127 127),(R u7 Z1148 7)⟩,⟨Z1508,(R u57 Z2952 57),Z1508,Z1508⟩⟩,⟨⟨(R u66 Z481 66),(R u101 (R u71 Z2000 71) 101),Z3632,(R u66 Z481 66)⟩,⟨(R u1 Z814 1),Z2368,Z3940,(R u1 Z814 1)⟩,⟨Z1217,Z2762,(R Z4116 u107 107),Z1217⟩,⟨Z1556,(R Z3237 u59 59),Z1556,Z1556⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R Z1658 u128 128),Z3325,(R u66 (R u65 Z66 65) 66)⟩,⟨Z591,(R (R Z2164 u105 105) u122 122),Z3724,Z591⟩,⟨Z973,(R u57 Z2490 57),Z3990,Z973⟩,⟨Z1412,Z2817,Z4151,Z1412⟩⟩,⟨⟨Z185,(R (R (R (R Z1817 u67 67) u97 97) u107 107) u115 115),Z3434,Z185⟩,⟨(R u7 Z710 7),Z2238,Z3823,(R u7 Z710 7)⟩,⟨Z1082,(R Z2615 u59 59),Z4065,Z1082⟩,⟨Z1463,(R u57 Z2918 57),Z1463,Z1463⟩⟩,⟨⟨(R u71 Z367 71),(R u101 Z1901 101),Z3550,(R u71 Z367 71)⟩,⟨Z771,Z2339,Z3875,Z771⟩,⟨(R u71 Z1161 71),Z2686,Z4099,(R u71 Z1161 71)⟩,⟨Z1516,(R u57 Z3112 57),Z1516,Z1516⟩⟩,⟨⟨(R u90 Z485 90),Z2054,Z3658,(R u90 Z485 90)⟩,⟨Z868,Z2372,Z3949,Z868⟩,⟨Z1223,Z2777,Z4125,Z1223⟩,⟨(R u91 Z1580 91),(R u64 Z3268 64),(R u91 Z1580 91),(R u91 Z1580 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1712,Z3335,(R u7 (R u1 Z89 1) 7)⟩,⟨Z597,(R Z2169 u122 122),Z3775,Z597⟩,⟨Z995,(R u57 Z2503 57),Z3997,Z995⟩,⟨(R (R Z1417 u26 26) u27 27),(R (R Z2858 u115 115) u127 127),Z4156,(R (R Z1417 u26 26) u27 27)⟩⟩,⟨⟨Z267,Z1844,Z3477,Z267⟩,⟨(R u71 Z733 71),Z2262,Z3837,(R u71 Z733 71)⟩,⟨Z1101,Z2649,Z4070,Z1101⟩,⟨Z1471,(R u57 Z2926 57),Z1471,Z1471⟩⟩,⟨⟨Z410,(R u101 Z1933 101),Z3593,Z410⟩,⟨Z791,Z2349,Z3881,Z791⟩,⟨Z1182,Z2700,(R Z4106 u107 107),Z1182⟩,⟨Z1535,Z3158,Z1535,Z1535⟩⟩,⟨⟨Z500,(R u57 Z2067 57),Z3668,Z500⟩,⟨(R u90 (R u66 Z904 66) 90),Z2394,(R Z3957 u124 124),(R u90 (R u66 Z904 66) 90)⟩,⟨Z1228,Z2784,Z4129,Z1228⟩,⟨(R u91 Z1585 91),(R u64 Z3273 64),(R u91 Z1585 91),(R u91 Z1585 91)⟩⟩⟩,⟨⟨⟨Z158,(R Z1734 u2 2),Z3385,Z158⟩,⟨Z609,Z2223,Z3782,Z609⟩,⟨Z1018,Z2563,(R Z4014 u124 124),Z1018⟩,⟨(R u91 Z1425 91),(R Z2906 u128 128),(R (R Z4161 u115 115) u127 127),(R u91 Z1425 91)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1868,Z3509,(R u7 (R Z317 u5 5) 7)⟩,⟨(R u71 Z749 71),(R u37 Z2278 37),Z3859,(R u71 Z749 71)⟩,⟨Z1129,Z2655,(R Z4074 u115 115),Z1129⟩,⟨Z1500,(R u57 Z2947 57),Z1500,Z1500⟩⟩,⟨⟨Z447,(R u37 (R u7 Z1971 7) 37),Z3615,Z447⟩,⟨Z802,Z2361,Z3931,Z802⟩,⟨Z1206,(R u101 Z2736 101),(R Z4111 u124 124),Z1206⟩,⟨(R u90 Z1544 90),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u90 Z1544 90),(R u90 Z1544 90)⟩⟩,⟨⟨Z546,Z2117,Z3708,Z546⟩,⟨(R u90 Z908 90),Z2462,Z3970,(R u90 Z908 90)⟩,⟨(R (R u90 (R Z1336 u89 89) 90) u122 122),Z2792,Z4136,(R (R u90 (R Z1336 u89 89) 90) u122 122)⟩,⟨(R u64 Z1619 64),(R u64 Z3277 64),(R u64 Z1619 64),(R u64 Z1619 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R Z1654 u128 128),Z3319,(R u66 (R u65 Z63 65) 66)⟩,⟨Z572,Z2141,Z3716,Z572⟩,⟨(R Z938 u27 27),(R Z2485 u128 128),Z3980,(R Z938 u27 27)⟩,⟨(R u91 (R Z1388 u89 89) 91),Z2799,(R Z4145 u107 107),(R u91 (R Z1388 u89 89) 91)⟩⟩,⟨⟨(R u66 Z182 66),(R u66 Z1758 66),Z3424,(R u66 Z182 66)⟩,⟨Z677,Z2232,Z3803,Z677⟩,⟨Z1032,(R (R Z2589 u113 113) u122 122),(R Z4062 u124 124),Z1032⟩,⟨(R u90 Z1434 90),(R u57 Z2915 57),(R (R Z4166 u124 124) u127 127),(R u90 Z1434 90)⟩⟩,⟨⟨Z334,(R u37 (R Z1888 u5 5) 37),Z3534,Z334⟩,⟨Z761,Z2329,Z3868,Z761⟩,⟨(R u7 Z1149 7),Z2663,Z4091,(R u7 Z1149 7)⟩,⟨Z1509,(R u57 Z2954 57),Z1509,Z1509⟩⟩,⟨⟨(R u90 Z482 90),Z2011,Z3635,(R u90 Z482 90)⟩,⟨Z833,Z2369,Z3944,Z833⟩,⟨Z1219,Z2771,Z4120,Z1219⟩,⟨Z1557,(R u64 Z3265 64),Z1557,Z1557⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R u37 (R u1 Z1666 1) 37),Z3327,(R u66 (R u65 Z69 65) 66)⟩,⟨Z593,(R (R Z2166 u105 105) u122 122),Z3733,Z593⟩,⟨Z978,(R u57 Z2493 57),(R Z3994 u115 115),Z978⟩,⟨Z1413,Z2821,(R Z4152 u127 127),Z1413⟩⟩,⟨⟨Z186,Z1818,Z3436,Z186⟩,⟨(R u7 Z713 7),Z2239,Z3830,(R u7 Z713 7)⟩,⟨Z1083,(R Z2616 u59 59),Z4067,Z1083⟩,⟨Z1468,(R u57 Z2923 57),Z1468,Z1468⟩⟩,⟨⟨(R u71 Z368 71),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3586,(R u71 Z368 71)⟩,⟨Z772,Z2342,Z3876,Z772⟩,⟨(R u71 Z1163 71),Z2692,(R Z4101 u127 127),(R u71 Z1163 71)⟩,⟨Z1520,(R u57 Z3118 57),Z1520,Z1520⟩⟩,⟨⟨(R u90 (R u66 Z486 66) 90),Z2055,Z3661,(R u90 (R u66 Z486 66) 90)⟩,⟨Z871,Z2375,(R Z3952 u107 107),Z871⟩,⟨Z1225,Z2780,(R Z4126 u124 124),Z1225⟩,⟨Z1581,(R u64 Z3269 64),Z1581,Z1581⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1724,Z3337,(R u7 (R u1 Z99 1) 7)⟩,⟨Z598,(R Z2191 u59 59),Z3776,Z598⟩,⟨Z996,(R u57 Z2506 57),(R Z3998 u127 127),Z996⟩,⟨(R u91 (R u90 Z1421 90) 91),Z2859,(R Z4157 u127 127),(R u91 (R u90 Z1421 90) 91)⟩⟩,⟨⟨(R u7 Z306 7),Z1865,Z3483,(R u7 Z306 7)⟩,⟨(R u71 Z739 71),Z2267,Z3839,(R u71 Z739 71)⟩,⟨Z1102,Z2650,(R Z4071 u107 107),Z1102⟩,⟨Z1472,(R u57 Z2927 57),Z1472,Z1472⟩⟩,⟨⟨Z440,(R u101 Z1936 101),Z3611,Z440⟩,⟨Z794,Z2356,Z3882,Z794⟩,⟨Z1183,(R u37 Z2716 37),Z4108,Z1183⟩,⟨(R u90 Z1537 90),Z3183,(R u90 Z1537 90),(R u90 Z1537 90)⟩⟩,⟨⟨(R Z519 u27 27),(R u57 Z2070 57),Z3670,(R Z519 u27 27)⟩,⟨(R u90 Z905 90),Z2412,Z3958,(R u90 Z905 90)⟩,⟨(R u57 Z1253 57),Z2788,(R Z4130 u127 127),(R u57 Z1253 57)⟩,⟨Z1606,(R u64 Z3274 64),Z1606,Z1606⟩⟩⟩,⟨⟨⟨Z161,(R Z1735 u2 2),Z3386,Z161⟩,⟨Z652,Z2225,Z3783,Z652⟩,⟨Z1021,Z2564,Z4015,Z1021⟩,⟨(R u91 Z1426 91),(R Z2907 u128 128),(R Z4162 u124 124),(R u91 Z1426 91)⟩⟩,⟨⟨(R u71 Z320 71),Z1869,Z3510,(R u71 Z320 71)⟩,⟨(R u71 Z751 71),Z2299,Z3860,(R u71 Z751 71)⟩,⟨(R u7 Z1135 7),Z2656,Z4075,(R u7 Z1135 7)⟩,⟨Z1502,(R u57 Z2948 57),Z1502,Z1502⟩⟩,⟨⟨Z453,(R u37 (R u7 Z1973 7) 37),Z3616,Z453⟩,⟨Z803,Z2365,(R Z3933 u124 124),Z803⟩,⟨Z1210,(R (R Z2748 u113 113) u125 125),Z4112,Z1210⟩,⟨(R u90 Z1545 90),(R (R Z3210 u122 122) u128 128),(R u90 Z1545 90),(R u90 Z1545 90)⟩⟩,⟨⟨Z554,Z2126,Z3710,Z554⟩,⟨(R u90 (R u66 Z910 66) 90),Z2465,Z3976,(R u90 (R u66 Z910 66) 90)⟩,⟨(R (R u90 (R Z1337 u89 89) 90) u122 122),Z2793,(R Z4137 u124 124),(R (R u90 (R Z1337 u89 89) 90) u122 122)⟩,⟨(R u64 Z1624 64),(R u64 Z3282 64),(R u64 Z1624 64),(R u64 Z1624 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R Z1655 u128 128),Z3321,(R u66 (R u65 Z64 65) 66)⟩,⟨Z577,Z2143,Z3718,Z577⟩,⟨(R u91 Z948 91),(R Z2486 u128 128),Z3984,(R u91 Z948 91)⟩,⟨Z1394,Z2804,(R (R Z4146 u107 107) u127 127),Z1394⟩⟩,⟨⟨(R u66 Z183 66),Z1765,Z3427,(R u66 Z183 66)⟩,⟨Z678,Z2233,Z3805,Z678⟩,⟨(R (R Z1075 u69 69) u81 81),(R (R Z2592 u113 113) u122 122),Z4063,(R (R Z1075 u69 69) u81 81)⟩,⟨Z1437,(R u57 Z2916 57),(R Z4167 u127 127),Z1437⟩⟩,⟨⟨(R u7 Z335 7),(R u101 Z1891 101),Z3536,(R u7 Z335 7)⟩,⟨Z769,Z2335,Z3873,Z769⟩,⟨Z1151,Z2667,Z4095,Z1151⟩,⟨Z1510,(R Z3076 u59 59),Z1510,Z1510⟩⟩,⟨⟨(R u90 (R u66 Z483 66) 90),Z2035,Z3653,(R u90 (R u66 Z483 66) 90)⟩,⟨Z864,Z2370,Z3945,Z864⟩,⟨Z1221,Z2772,Z4121,Z1221⟩,⟨Z1568,(R u64 Z3266 64),Z1568,Z1568⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R u37 (R u1 Z1677 1) 37),Z3328,(R u66 (R u65 Z70 65) 66)⟩,⟨Z595,(R (R Z2167 u105 105) u122 122),Z3756,Z595⟩,⟨Z992,(R u57 Z2497 57),Z3995,Z992⟩,⟨Z1414,Z2824,Z4154,Z1414⟩⟩,⟨⟨Z187,Z1839,Z3439,Z187⟩,⟨(R u7 Z722 7),Z2243,Z3833,(R u7 Z722 7)⟩,⟨Z1095,(R Z2618 u59 59),Z4068,Z1095⟩,⟨Z1469,(R u57 Z2924 57),Z1469,Z1469⟩⟩,⟨⟨(R u71 Z370 71),(R u37 Z1910 37),Z3589,(R u71 Z370 71)⟩,⟨Z775,Z2347,Z3877,Z775⟩,⟨(R u71 Z1174 71),(R (R Z2695 u115 115) u124 124),Z4103,(R u71 Z1174 71)⟩,⟨(R u90 Z1527 90),(R u57 Z3123 57),(R u90 Z1527 90),(R u90 Z1527 90)⟩⟩,⟨⟨Z493,Z2056,Z3663,Z493⟩,⟨Z877,Z2380,Z3954,Z877⟩,⟨Z1226,Z2781,(R Z4127 u124 124),Z1226⟩,⟨Z1582,(R u64 Z3270 64),Z1582,Z1582⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1726,Z3339,(R u7 (R u1 Z100 1) 7)⟩,⟨Z602,(R Z2193 u59 59),Z3778,Z602⟩,⟨Z1002,Z2541,Z4002,Z1002⟩,⟨(R u91 (R u90 Z1422 90) 91),Z2898,(R (R Z4159 u115 115) u124 124),(R u91 (R u90 Z1422 90) 91)⟩⟩,⟨⟨(R u7 Z315 7),Z1866,Z3500,(R u7 Z315 7)⟩,⟨(R u71 Z740 71),(R (R Z2273 u107 107) u124 124),Z3854,(R u71 Z740 71)⟩,⟨Z1123,Z2651,Z4072,Z1123⟩,⟨(R (R Z1495 u89 89) u125 125),(R u57 Z2928 57),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩⟩,⟨⟨Z441,(R u101 Z1939 101),Z3613,Z441⟩,⟨Z800,Z2358,Z3909,Z800⟩,⟨Z1193,Z2722,(R Z4109 u115 115),Z1193⟩,⟨(R u90 Z1538 90),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u90 Z1538 90),(R u90 Z1538 90)⟩⟩,⟨⟨(R u91 Z525 91),(R u57 Z2074 57),Z3690,(R u91 Z525 91)⟩,⟨(R u66 Z906 66),(R (R Z2434 u107 107) u127 127),(R Z3959 u127 127),(R u66 Z906 66)⟩,⟨(R u57 Z1254 57),Z2790,(R Z4131 u127 127),(R u57 Z1254 57)⟩,⟨(R u64 Z1610 64),(R u64 Z3275 64),(R u64 Z1610 64),(R u64 Z1610 64)⟩⟩⟩,⟨⟨⟨(R u66 Z178 66),Z1752,Z3388,(R u66 Z178 66)⟩,⟨Z656,Z2226,Z3784,Z656⟩,⟨Z1022,Z2565,(R Z4016 u127 127),Z1022⟩,⟨(R u91 Z1428 91),(R Z2909 u128 128),Z4163,(R u91 Z1428 91)⟩⟩,⟨⟨(R u71 Z321 71),(R u37 Z1873 37),Z3512,(R u71 Z321 71)⟩,⟨Z754,(R u101 Z2304 101),Z3861,Z754⟩,⟨(R u7 Z1139 7),Z2657,(R Z4076 u124 124),(R u7 Z1139 7)⟩,⟨Z1503,(R u57 Z2949 57),Z1503,Z1503⟩⟩,⟨⟨(R u90 Z478 90),(R u101 (R u71 Z1997 71) 101),Z3619,(R u90 Z478 90)⟩,⟨Z804,Z2366,Z3935,Z804⟩,⟨Z1213,Z2753,(R Z4113 u127 127),Z1213⟩,⟨Z1553,(R u64 Z3219 64),Z1553,Z1553⟩⟩,⟨⟨Z568,Z2138,Z3712,Z568⟩,⟨Z917,Z2476,(R Z3977 u124 124),Z917⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),Z2794,Z4138,(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨Z1627,(R u64 Z3283 64),Z1627,Z1627⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2452352 ok2452352)
