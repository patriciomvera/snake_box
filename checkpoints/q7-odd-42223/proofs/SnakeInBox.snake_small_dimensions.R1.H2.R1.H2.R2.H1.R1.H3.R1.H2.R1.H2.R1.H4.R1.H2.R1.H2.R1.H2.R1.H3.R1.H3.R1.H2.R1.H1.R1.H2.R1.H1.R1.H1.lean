import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s1565726 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 3691405347) (lf 132507057873069) (lf 141839281831940)) (node (lf 86321931657349) (lf 9371810785588751483038) (lf 2089087) (lf 86321931657349)) (node (lf 14966579355) (lf 132506252353681) (lf 3473719) (lf 14966579355)) (node (lf 792726454291169416) (lf 1144037465621479582) (lf 3539315) (lf 792726454291169416))) (node (node (lf 1122313) (lf 104465886920854) (lf 140203773452463) (lf 1122313)) (node (lf 100615985488019) (lf 1153027620231053472) (lf 140203706269886) (lf 100615985488019)) (node (lf 123705863954589) (lf 122060287959190) (lf 3162443) (lf 123705863954589)) (node (lf 6936768500368374268044) (lf 9445746397715736690848) (lf 3473791) (lf 6936768500368374268044))) (node (node (lf 112710479126669) (lf 106115557073053) (lf 9445818464106941382832) (lf 112710479126669)) (node (lf 84628054252200188107210760) (lf 1044953874094915720) (lf 3326211) (lf 84628054252200188107210760)) (node (lf 2751766563) (lf 15101272217) (lf 3490135) (lf 2751766563)) (node (lf 12819226795) (lf 130857454854342) (lf 126455112319016) (lf 12819226795))) (node (node (lf 11879456905) (lf 106115691405495) (lf 7986798647) (lf 11879456905)) (node (lf 10478164982626875768844) (lf 14027432133) (lf 3211543) (lf 10478164982626875768844)) (node (lf 127005875314855) (lf 53332690034775) (lf 3408231) (lf 127005875314855)) (node (lf 106114751783085) (lf 16175145129) (lf 123159664394326) (lf 106114751783085)))) (node (node (node (lf 10872832132) (lf 34638441930791) (lf 1957999) (lf 10872832132)) (node (lf 47830433718291) (lf 35738356228129) (lf 14093884496544902529118) (lf 47830433718291)) (node (lf 1318945) (lf 1531274456747098180) (lf 3277119) (lf 1318945)) (node (lf 1044931881915941000) (lf 53332689952801) (lf 3219847) (lf 1044931881915941000))) (node (node (lf 92918464454789) (lf 35737953443865) (lf 1144046262788341934) (lf 92918464454789)) (node (lf 963857191877664914) (lf 565253) (lf 141304358904033) (lf 963857191877664914)) (node (lf 123705863938201) (lf 1777753) (lf 3342667) (lf 123705863938201)) (node (lf 8707709976289488437388) (lf 811043) (lf 100065759117336) (lf 8707709976289488437388))) (node (node (lf 148437157003280) (lf 35738356244527) (lf 974899) (lf 148437157003280)) (node (lf 88520954912905) (lf 1794253) (lf 3178761) (lf 88520954912905)) (node (lf 95119098552453) (lf 14967070875) (lf 3342687) (lf 95119098552453)) (node (lf 16040583343) (lf 1908841) (lf 1523770) (lf 16040583343))) (node (node (lf 7674638256168252833928) (lf 106115691372719) (lf 17181769944) (lf 7674638256168252833928)) (node (lf 8117414157133615939732) (lf 14832738445) (lf 3490073) (lf 8117414157133615939732)) (node (lf 127005875364007) (lf 69825498701855) (lf 3539303) (lf 127005875364007)) (node (lf 132504104607919) (lf 16040960235) (lf 132504104607919) (lf 132504104607919)))) (node (node (node (lf 2483134469) (lf 93696104703966975552176150) (lf 69826572574767) (lf 2483134469)) (node (lf 47832447049751) (lf 1441187619047669792) (lf 14093884494345342271550) (lf 47832447049751)) (node (lf 53328528777241) (lf 1761367) (lf 3440961) (lf 53328528777241)) (node (lf 129205167038635) (lf 12986944728738600517664) (lf 3441021) (lf 129205167038635))) (node (node (lf 11342520453) (lf 104466222637226) (lf 62129856716849) (lf 11342520453)) (node (lf 31337759301653) (lf 21878325319) (lf 17248821441) (lf 31337759301653)) (node (lf 123705863905425) (lf 6510288921) (lf 3375445) (lf 123705863905425)) (node (lf 4228243499) (lf 1603340847549022244) (lf 126454038577176) (lf 4228243499))) (node (node (lf 11678236816) (lf 35738356211743) (lf 811091) (lf 11678236816)) (node (lf 972865490711117960) (lf 1679437) (lf 3162383) (lf 972865490711117960)) (node (lf 56628540153895) (lf 794717) (lf 3490145) (lf 56628540153895)) (node (lf 62125695672361) (lf 7584161833) (lf 1884262) (lf 62125695672361))) (node (node (lf 10403111059) (lf 140200686117023) (lf 1007675) (lf 10403111059)) (node (lf 4228112411) (lf 1513262256791060496) (lf 3408169) (lf 4228112411)) (node (lf 1384489) (lf 12913288357382577635358) (lf 3375473) (lf 1384489)) (node (lf 132504104607917) (lf 7584194667) (lf 132504104607917) (lf 132504104607917)))) (node (node (node (lf 10000375941) (lf 104465886920854) (lf 140203907735783) (lf 10000375941)) (node (lf 118207768879251) (lf 141300197744817) (lf 140203773386943) (lf 118207768879251)) (node (lf 53328528744465) (lf 103367511405016791359471638) (lf 3547567) (lf 53328528744465)) (node (lf 11068532859376786292748) (lf 141302345490641) (lf 3359103) (lf 11068532859376786292748))) (node (node (lf 11342651529) (lf 104466155389082) (lf 13577312605488510795824) (lf 11342651529)) (node (lf 48930482233353) (lf 14564335753) (lf 3227907) (lf 48930482233353)) (node (lf 11208532131) (lf 14564384921) (lf 3539285) (lf 11208532131)) (node (lf 11879702695) (lf 108203214782563847118798886) (lf 1277980) (lf 11879702695))) (node (node (lf 5436219409) (lf 69823216705591) (lf 8523800679) (lf 5436219409)) (node (lf 120409073885339) (lf 5436448781) (lf 3293455) (lf 120409073885339)) (node (lf 100616656707747) (lf 761885) (lf 3391845) (lf 100616656707747)) (node (lf 62126769446953) (lf 1908967) (lf 123157516910646) (lf 62126769446953))) (node (node (lf 1946361877) (lf 140200551866543) (lf 25502367852) (lf 1946361877)) (node (lf 12819112095) (lf 132505178579089) (lf 3309873) (lf 12819112095)) (node (lf 89464347826477860678582308) (lf 140202833862815) (lf 3482023) (lf 89464347826477860678582308)) (node (lf 132503030800529) (lf 7584194637) (lf 132503030800529) (lf 132503030800529))))) (node (node (node (node (lf 1204357) (lf 3691405331) (lf 132507057627309) (lf 1204357)) (node (lf 83572884127876) (lf 9371810785588483047582) (lf 69827243663455) (lf 83572884127876)) (node (lf 12819095703) (lf 712787) (lf 3522871) (lf 12819095703)) (node (lf 1044931881915957412) (lf 1843297) (lf 3252619) (lf 1044931881915957412))) (node (node (lf 22541666230281) (lf 35737953558569) (lf 1144046262788374758) (lf 22541666230281)) (node (lf 118208171532435) (lf 1153027620096835744) (lf 17249067249) (lf 118208171532435)) (node (lf 106113677910169) (lf 118761685827734) (lf 3195211) (lf 106113677910169)) (node (lf 8707655931444491223180) (lf 9445746396616225063072) (lf 3506559) (lf 8707655931444491223180))) (node (node (lf 95118293049477) (lf 105565801250972) (lf 9445818463007429755056) (lf 95118293049477)) (node (lf 84628054252200188107194376) (lf 1044953874766020744) (lf 3350935) (lf 84628054252200188107194376)) (node (lf 3020234789) (lf 1777817) (lf 3539287) (lf 3020234789)) (node (lf 16040452267) (lf 130857454854310) (lf 131952670539816) (lf 16040452267))) (node (node (lf 11879587985) (lf 106115691405487) (lf 7986667575) (lf 11879587985)) (node (lf 103914386186389) (lf 15906513101) (lf 3277079) (lf 103914386186389)) (node (lf 100617059360931) (lf 69825498701915) (lf 3424615) (lf 100617059360931)) (node (lf 132503030849709) (lf 16175145129) (lf 131956831289446) (lf 132503030849709)))) (node (node (node (lf 1089541) (lf 93694038668630720082395158) (lf 62129856929895) (lf 1089541)) (node (lf 30238650343447) (lf 35738356162593) (lf 14093884496544902529086) (lf 30238650343447)) (node (lf 35736342749209) (lf 1531274456747098132) (lf 3350935) (lf 35736342749209)) (node (lf 58827831861283) (lf 53332555800657) (lf 3375485) (lf 58827831861283))) (node (node (lf 9731907717) (lf 1405158271937331240) (lf 1144045712696983726) (lf 9731907717)) (node (lf 963870386419851410) (lf 13691822212) (lf 141304358904001) (lf 963870386419851410)) (node (lf 106113677893777) (lf 6510288983) (lf 3178833) (lf 106113677893777)) (node (lf 3288719399) (lf 1603340847951921220) (lf 105563317338136) (lf 3288719399))) (node (node (lf 1302673) (lf 35738356244511) (lf 1007715) (lf 1302673)) (node (lf 972865490711134356) (lf 1925325) (lf 3227913) (lf 972865490711134356)) (node (lf 94569074278532) (lf 1810525) (lf 3375457) (lf 94569074278532)) (node (lf 8781505959783715651750) (lf 7584161895) (lf 1572928) (lf 8781505959783715651750))) (node (node (lf 1543675923) (lf 106115691372703) (lf 1040507) (lf 1543675923)) (node (lf 8117414157133615939724) (lf 1712209) (lf 3522841) (lf 8117414157133615939724)) (node (lf 1035923583082487970) (lf 69825364451415) (lf 3359083) (lf 1035923583082487970)) (node (lf 97318390276241) (lf 16040943787) (lf 97318390276241) (lf 97318390276241)))) (node (node (node (lf 4630683653) (lf 93696104730989123407757334) (lf 69826438324327) (lf 4630683653)) (node (lf 10256777031044749778962) (lf 1441187619047604256) (lf 141304358887647) (lf 10256777031044749778962)) (node (lf 35736342732817) (lf 65427317907479) (lf 3473729) (lf 35736342732817)) (node (lf 1053937981860438178) (lf 12986944727638820388896) (lf 3473789) (lf 1053937981860438178))) (node (node (lf 92919001391241) (lf 104466222637210) (lf 62129722499121) (lf 92919001391241)) (node (lf 31338296188951) (lf 15503909063) (lf 1157564758318907584) (lf 31338296188951)) (node (lf 123708011454609) (lf 15101272279) (lf 3391829) (lf 123708011454609)) (node (lf 4228243495) (lf 1603340847951675428) (lf 131951596797976) (lf 4228243495))) (node (node (lf 1187857) (lf 69823350956087) (lf 811059) (lf 1187857)) (node (lf 1269787) (lf 5436448837) (lf 3211535) (lf 1269787)) (node (lf 56628003266595) (lf 6510321693) (lf 3514795) (lf 56628003266595)) (node (lf 35737416605713) (lf 16175145191) (lf 1966192) (lf 35737416605713))) (node (node (lf 84672462880915) (lf 105015911309487) (lf 8523833451) (lf 84672462880915)) (node (lf 4228112407) (lf 1513271052884082704) (lf 3522857) (lf 4228112407)) (node (lf 26940786663461) (lf 140202833862875) (lf 3408241) (lf 26940786663461)) (node (lf 132503030833297) (lf 893035) (lf 132503030833297) (lf 132503030833297)))) (node (node (node (lf 11074183301) (lf 12752183462) (lf 132507192058031) (lf 11074183301)) (node (lf 100615985504407) (lf 869299194305052832) (lf 140754603065566) (lf 100615985504407)) (node (lf 53330676293657) (lf 119311441649815) (lf 3211591) (lf 53330676293657)) (node (lf 103915728511147) (lf 141302345375905) (lf 3383707) (lf 103915728511147))) (node (node (lf 9887797112474236461060) (lf 106115557187757) (lf 13577312604388730732592) (lf 9887797112474236461060)) (node (lf 84628054144109948558278664) (lf 1044953874766020804) (lf 3252619) (lf 84628054144109948558278664)) (node (lf 11476983971) (lf 14564384921) (lf 3359063) (lf 11476983971)) (node (lf 12819243183) (lf 108203214755541699262988326) (lf 100066027552796) (lf 12819243183))) (node (node (lf 9731940489) (lf 69823216705583) (lf 8523800663) (lf 9731940489)) (node (lf 981871590655615122) (lf 7315497029) (lf 3326223) (lf 981871590655615122)) (node (lf 127004935774371) (lf 123709890863261) (lf 3424613) (lf 127004935774371)) (node (lf 62126769446929) (lf 15638257833) (lf 126456051843126) (lf 62126769446929))) (node (node (lf 1677893637) (lf 140200551866527) (lf 25502367836) (lf 1677893637)) (node (lf 14966595743) (lf 16175079633) (lf 3359031) (lf 14966595743)) (node (lf 89464347826477860678582280) (lf 140202699612375) (lf 3359091) (lf 89464347826477860678582280)) (node (lf 132504104607889) (lf 7584194605) (lf 132504104607889) (lf 132504104607889))))) (node (node (node (node (lf 1335429) (lf 3959840803) (lf 131957302051020) (lf 1335429)) (node (lf 85771907383428) (lf 1581121) (lf 69826975096895) (lf 85771907383428)) (node (lf 14966579351) (lf 745555) (lf 3227961) (lf 14966579351)) (node (lf 1044928033423917192) (lf 53332690018385) (lf 3449251) (lf 1044928033423917192))) (node (node (lf 1188963496839159812) (lf 35737953558553) (lf 1080995317913796782) (lf 1188963496839159812)) (node (lf 118209782145171) (lf 1613893) (lf 17249067233) (lf 118209782145171)) (node (lf 123705863954585) (lf 999917878962077846) (lf 3244363) (lf 123705863954585)) (node (lf 8707709976289488486540) (lf 843875) (lf 3539327) (lf 8707709976289488486540))) (node (node (lf 112711552966797) (lf 1564735) (lf 1007735) (lf 112711552966797)) (node (lf 88520954929301) (lf 1044953874766004360) (lf 3449251) (lf 88520954929301)) (node (lf 2751766533) (lf 14967087323) (lf 3277151) (lf 2751766533)) (node (lf 12819226791) (lf 127558852591782) (lf 1409068) (lf 12819226791))) (node (node (lf 14027071633) (lf 106115691405471) (lf 2105577) (lf 14027071633)) (node (lf 121506572230805) (lf 15906480325) (lf 3408153) (lf 121506572230805)) (node (lf 127005338427555) (lf 69825498701911) (lf 3457383) (lf 127005338427555)) (node (lf 106114751783081) (lf 1908905) (lf 106114751783081) (lf 106114751783081)))) (node (node (node (lf 872488965) (lf 93696104730989123407855654) (lf 69826572574827) (lf 872488965)) (node (lf 47830836387863) (lf 35737953509409) (lf 14093884496544902398014) (lf 47830836387863)) (node (lf 53330676293663) (lf 1531274456344330260) (lf 3375425) (lf 53330676293663)) (node (lf 102816082665643) (lf 53332287299617) (lf 3391869) (lf 102816082665643))) (node (node (lf 92919001325701) (lf 1531963) (lf 1974385) (lf 92919001325701)) (node (lf 1253401) (lf 1630279) (lf 17248952545) (lf 1253401)) (node (lf 123705863938193) (lf 5973401625) (lf 3211601) (lf 123705863938193)) (node (lf 4228259887) (lf 1603340847951921188) (lf 117657945423896) (lf 4228259887))) (node (node (lf 1433745) (lf 69823350956091) (lf 1007699) (lf 1433745)) (node (lf 972861642219094152) (lf 1925339) (lf 3178765) (lf 972861642219094152)) (node (lf 1368103) (lf 6510321755) (lf 3408225) (lf 1368103)) (node (lf 1450033) (lf 7047274537) (lf 1753174) (lf 1450033))) (node (node (lf 10134659219) (lf 140200686117047) (lf 1007723) (lf 10134659219)) (node (lf 8117414157133615890572) (lf 62128917192781) (lf 3522845) (lf 8117414157133615890572)) (node (lf 1035927981531660455) (lf 69825364418591) (lf 3211631) (lf 1035927981531660455)) (node (lf 132503030833321) (lf 130857723322538) (lf 132503030833321) (lf 132503030833321)))) (node (node (node (lf 10000343173) (lf 93696104730988573316399126) (lf 13503584176538450182190) (lf 10000343173)) (node (lf 10256777044239291965458) (lf 11806208975238511067168) (lf 141304358887615) (lf 10256777044239291965458)) (node (lf 53330676293661) (lf 103367511432038939215151174) (lf 3506497) (lf 53330676293661)) (node (lf 1417261) (lf 123710025179345) (lf 3506557) (lf 1417261))) (node (node (lf 10268844169) (lf 855787295844155546) (lf 13577312605488510992464) (lf 10268844169)) (node (lf 18143619751945) (lf 15436792007) (lf 3187075) (lf 18143619751945)) (node (lf 8265006124671624773776) (lf 15101272279) (lf 3424597) (lf 8265006124671624773776)) (node (lf 7449468967) (lf 1892455) (lf 139648178307096) (lf 7449468967))) (node (node (lf 3288473609) (lf 69823350956079) (lf 679987) (lf 3288473609)) (node (lf 102815008792731) (lf 6241787981) (lf 3244303) (lf 102815008792731)) (node (lf 10846928735012546469922) (lf 6510321693) (lf 3539297) (lf 10846928735012546469922)) (node (lf 62126769446957) (lf 16175145191) (lf 2080894) (lf 62126769446957))) (node (node (lf 1220629) (lf 105015911309471) (lf 8523833403) (lf 1220629)) (node (lf 6375858207) (lf 15101206733) (lf 3391789) (lf 6375858207)) (node (lf 26940786663433) (lf 140202833862871) (lf 3441009) (lf 26940786663433)) (node (lf 106114751733905) (lf 925805) (lf 106114751733905) (lf 106114751733905)))) (node (node (node (lf 13221666949) (lf 12752183446) (lf 140203907735727) (lf 13221666949)) (node (lf 118208171548823) (lf 1153027620231151792) (lf 140754603065534) (lf 118208171548823)) (node (lf 53330676293649) (lf 122609976533143) (lf 3227975) (lf 53330676293649)) (node (lf 130304007577765) (lf 9445746397716005191888) (lf 3408255) (lf 130304007577765))) (node (node (lf 9887797121270329483268) (lf 106115557187741) (lf 141303419363565) (lf 9887797121270329483268)) (node (lf 84628054252200188107210772) (lf 972891882010476680) (lf 3260675) (lf 84628054252200188107210772)) (node (lf 93469629776035) (lf 1843417) (lf 3408215) (lf 93469629776035)) (node (lf 16040468655) (lf 108203214782563297027211302) (lf 1376296) (lf 16040468655))) (node (node (lf 14026940557) (lf 69823216705567) (lf 8523800631) (lf 14026940557)) (node (lf 1286173) (lf 5167947789) (lf 3195157) (lf 1286173)) (node (lf 100617059377319) (lf 121510666272924) (lf 3457381) (lf 100617059377319)) (node (lf 91882494582086001678942224) (lf 15638257833) (lf 117660629778496) (lf 91882494582086001678942224))) (node (node (lf 10182728842672787832836) (lf 140200551833775) (lf 208915397443676) (lf 10182728842672787832836)) (node (lf 10671579287) (lf 15101206673) (lf 3408183) (lf 10671579287)) (node (lf 89464347826477860678565896) (lf 140202699579551) (lf 3391859) (lf 89464347826477860678565896)) (node (lf 8855301943827497287824) (lf 893005) (lf 8855301943827497287824) (lf 8855301943827497287824))))) (node (node (node (node (lf 1335443) (lf 1499191) (lf 130307833036972) (lf 1335443)) (node (lf 1237015) (lf 35738356228145) (lf 69826438225983) (lf 1237015)) (node (lf 14966841503) (lf 679955) (lf 3277113) (lf 14966841503)) (node (lf 1044931881915957384) (lf 53332690018337) (lf 3187075) (lf 1044931881915957384))) (node (node (lf 1188972292932182020) (lf 31339772715033) (lf 1144046262788374702) (lf 1188972292932182020)) (node (lf 118209782210711) (lf 630853) (lf 17249067201) (lf 118209782210711)) (node (lf 88521223381137) (lf 122060220711062) (lf 3260747) (lf 88521223381137)) (node (lf 8707709974640019669132) (lf 876643) (lf 1245208) (lf 8707709974640019669132))) (node (node (lf 385041) (lf 35738356244535) (lf 974931) (lf 385041)) (node (lf 84122774184073) (lf 181426532859980) (lf 3547567) (lf 84122774184073)) (node (lf 95119098552483) (lf 14832853147) (lf 3318163) (lf 95119098552483)) (node (lf 16040452263) (lf 130857387475110) (lf 1490998) (lf 16040452263))) (node (node (lf 14027202705) (lf 140200686117051) (lf 2105561) (lf 14027202705)) (node (lf 8117288054694580748428) (lf 15906611405) (lf 3424537) (lf 8117288054694580748428)) (node (lf 127005875298467) (lf 53332690001951) (lf 3506535) (lf 127005875298467)) (node (lf 132503030849705) (lf 109412288176133265261609002) (lf 132503030849705) (lf 132503030849705)))) (node (node (node (lf 2483101701) (lf 93696104730989123407855638) (lf 69826572574823) (lf 2483101701)) (node (lf 47832447000599) (lf 1441187619047669808) (lf 14093884496544365527102) (lf 47832447000599)) (node (lf 35736342732825) (lf 1531274456746983444) (lf 3408193) (lf 35736342732825)) (node (lf 102815948431523) (lf 12986944728738600517712) (lf 3416479) (lf 102815948431523))) (node (node (lf 10268778629) (lf 855787295844155546) (lf 62129856946225) (lf 10268778629)) (node (lf 18143619768341) (lf 21878194247) (lf 17248952513) (lf 18143619768341)) (node (lf 106113677861009) (lf 53332287348761) (lf 3342673) (lf 106113677861009)) (node (lf 7449485359) (lf 1603338648525766692) (lf 123155503644696) (lf 7449485359))) (node (node (lf 1433759) (lf 35738356211759) (lf 1007667) (lf 1433759)) (node (lf 972865490711134344) (lf 15705260236) (lf 3195149) (lf 972865490711134344)) (node (lf 30239724216359) (lf 761947) (lf 3440993) (lf 30239724216359)) (node (lf 62126769446959) (lf 62129454243881) (lf 1835104) (lf 62126769446959))) (node (node (lf 10403094675) (lf 140200686117039) (lf 1007707) (lf 10403094675)) (node (lf 4228128799) (lf 62128917192721) (lf 3227943) (lf 4228128799)) (node (lf 1035927981531652258) (lf 12913288357932669026334) (lf 3285391) (lf 1035927981531652258)) (node (lf 106114751766673) (lf 1941613) (lf 106114751766673) (lf 106114751766673)))) (node (node (node (lf 11074084997) (lf 105015642742935) (lf 140203907735787) (lf 11074084997)) (node (lf 100615582834835) (lf 1441187618644951072) (lf 141304358756543) (lf 100615582834835)) (node (lf 35736342700049) (lf 103367511432038939215151126) (lf 3522881) (lf 35736342700049)) (node (lf 11068532859376786292772) (lf 123710025179297) (lf 3539325) (lf 11068532859376786292772))) (node (node (lf 11342585993) (lf 103366643761306) (lf 13577312605488510992432) (lf 11342585993)) (node (lf 31338296188949) (lf 14564253833) (lf 3195139) (lf 31338296188949)) (node (lf 2617548835) (lf 1777879) (lf 3490133) (lf 2617548835)) (node (lf 7449600047) (lf 108203214782563847118798918) (lf 92369446043676) (lf 7449600047))) (node (node (lf 5436088337) (lf 69823350956063) (lf 13651140118577370775602) (lf 5436088337)) (node (lf 102814874558611) (lf 7315529805) (lf 3260687) (lf 102814874558611)) (node (lf 10847144912193109418018) (lf 761933) (lf 3375461) (lf 10847144912193109418018)) (node (lf 35737416572945) (lf 132506789404841) (lf 105565330604086) (lf 35737416572945))) (node (node (lf 1677893651) (lf 140200551866551) (lf 208915397443676) (lf 1677893651)) (node (lf 10805829783) (lf 123709085556881) (lf 3522861) (lf 10805829783)) (node (lf 26940786647049) (lf 123710025162911) (lf 3457393) (lf 26940786647049)) (node (lf 132504104607913) (lf 7584194605) (lf 132504104607913) (lf 132504104607913)))) (node (node (node (lf 13221798021) (lf 12282282134) (lf 140203773485287) (lf 13221798021)) (node (lf 118209782161559) (lf 1153027620231151776) (lf 140754602934462) (lf 118209782161559)) (node (lf 106113677910173) (lf 122060287959238) (lf 3260743) (lf 106113677910173)) (node (lf 130303739076749) (lf 8302034753247350751392) (lf 3441023) (lf 130303739076749))) (node (node (lf 95118293082253) (lf 103916399599773) (lf 8892402629997261095088) (lf 95118293082253)) (node (lf 84628054252196339615170568) (lf 1044949476048404616) (lf 3285391) (lf 84628054252196339615170568)) (node (lf 1351717) (lf 15101272217) (lf 3424599) (lf 1351717)) (node (lf 11745452199) (lf 131407143297191) (lf 117659019165736) (lf 11745452199))) (node (node (lf 10805715081) (lf 96114251522628260181950494) (lf 7986798679) (lf 10805715081)) (node (lf 10478164982626875818004) (lf 7315496973) (lf 3277077) (lf 10478164982626875818004)) (node (lf 127005338443943) (lf 1826911) (lf 3359079) (lf 127005338443943)) (node (lf 97318524526761) (lf 1974505) (lf 123158187999296) (lf 97318524526761))) (node (node (lf 86321931657363) (lf 140200551833759) (lf 25502253148) (lf 86321931657363)) (node (lf 12819095707) (lf 16174948497) (lf 3424567) (lf 12819095707)) (node (lf 92919941079177) (lf 1008928926708973726) (lf 3424627) (lf 92919941079177)) (node (lf 3959873587) (lf 892973) (lf 3959873587) (lf 3959873587))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc62112c2250b4d 0x1796231808f065e 0x88c1dc84530419 0x48402845e782a2) (w 0xb341ae4121825a 0x12e42c1852486bb 0x14ca2f4c001058e 0x131c28b45eb8b1e)) (q (w 0x17b62bc855c8a2f 0x12e600084bb0971 0x12425b858909a5 0x161428844bb8002) (w 0x13ee2cd84fa8bdf 0x166c2af45f18a1a 0xee42fac5570be7 0xe940a18151075a))) (q (q (w 0x163c2c645f788c2 0x11ec2fdc50f0bf3 0xe422fec11b0522 0x130c26d45ff86aa) (w 0x161c26444c38092 0x1326024802709a2 0x14226dc57b08ad 0xd6423d41318262)) (q (w 0x15ec2cd858a8c03 0x13922bdc45708f6 0x161429f46038b1e 0x13fa302c3170b3e) (w 0xd7c24444ff8b0a 0x158c2c2859e8c0f 0x16662cd85988c13 0x158a281c4c70a05)))) (q (q (q (w 0x16642b845638b0a 0x18362fc85728c17 0x16362c6858f0a99 0x154c2a8460f8722) (w 0x18462fd82968aa3 0x86c10f81030151 0x1856082849e8c27 0xb1c26985890a45)) (q (w 0x166c2b846178092 0x186e2cc854a8c33 0x16142ad461d8912 0x13d62c784f48ab7) (w 0x153a30fc2b30789 0xb8415544c5898a 0x52a170c2c30582 0x18860c481870272))) (q (q (w 0x15cc2acc58f0ab1 0x18960f280508c47 0x142276c4c709d9 0x189e0dd80f981f2) (w 0x882314c5530b29 0x142315c15d04d2 0x9b424e462d84ca 0x18c60ac821e8c5f)) (q (w 0x4d2319c5790b25 0x113423d41358736 0x18d6238847a8737 0x147a31bc2b30645) (w 0x9fc10e451f8ade 0x18ee0f681888c73 0x14231ec34308d1 0x98410e463f82ba))))) (q (q (q (q (w 0x157e30c855e8c83 0x62230cc3510725 0x142321c1870272 0x162a138c26f04e2) (w 0xbd41d146458b32 0x191e1f2863c85eb 0x8660ae82730431 0x872324c27300a1)) (q (w 0x77c028464b84ee 0x19361b2848c83bf 0x8da316c2630c59 0xdd424f464f831e) (w 0x9e413d80508ca3 0x195613982308ca7 0xc9a291c523058d 0x103c21a46578566))) (q (q (w 0x19560c686548cb3 0x14406a82750465 0x3dc09a465b8caa 0x14d62c28534826b) (w 0x17ec149465d8b22 0x6f40c3465f88f6 0x11142474661838e 0xc0c18b448f8922)) (q (w 0x103c1e785e68923 0x8c22f3c45d04a6 0xfa421381c90386 0x199623584788cc7) (w 0x199e2078365091d 0xb1a334c09f0c6d 0x142290c4b50a42 0x142335c063037a)))) (q (q (q (w 0x7a4028466d85fe 0x5841e241e983f6 0x79e0f380508cdf 0xa3a338c4fb0b15) (w 0x15bc284467384a6 0x97e024825f09ae 0x134425a852b05e1 0x5e40d984b58092)) (q (w 0xd1c06d41b380ae 0x166c29d406f80de 0xf340a88178868f 0x1234322847a8a13) (w 0x11ac1b283510a77 0x544106467588b6 0x27c10f467788c2 0x49609281308cf3))) (q (q (w 0x149a098c5ef09cd 0x86a25fc2c7097e 0xf8c221452782b2 0x19ee04f821c8bdf) (w 0x19f6198811b0179 0x14ca278c55909e1 0x149416346038c06 0x19fe0b0821a8a4b)) (q (w 0x1a0628884ff0ced 0x1221dbc3a5076d 0x131c27544d389a6 0x139e2c284e6898f) (w 0x13a2275c3f508f1 0x18cc2ae44e98c52 0x7bc0f080508abb 0x8be06a822e8c53)))))) (q (q (q (q (q (w 0x118c107426584ca 0x183421d4633811e 0xc2a342c4790d07 0x1a2623e86878cba) (w 0x11a2345c44d0615 0x18ca346c3df067a 0xd4418545f18be2 0xf9401c82c08d1f)) (q (w 0x197423d46918686 0xadc19346938d1e 0x71407c43278642 0xeb207cc21f043a) (w 0xe941e6850909e2 0xb1e29482c689e3 0x11a2284c35508f5 0x17cc2c545298966))) (q (q (w 0x1a5e19a83208d2b 0x13161c884c50a7d 0x14dc2a9859508fd 0xf9401c82c48a6f) (w 0x160c265453f8686 0xa9429983088997 0xadc1e245338b1e 0x86a34cc161030e)) (q (w 0x1a6e0b083c3092a 0x11da34ec46b0919 0xdc0c3469f8b22 0xf0a351c1f90d43) (w 0x4f220dc15f0836 0x63c0d046a5831e 0xc0c18c46a7828e 0x1aae22683088d53)))) (q (q (q (w 0xb2c1ae46ad88f6 0x1abe019806886bb 0x142358c09f019d 0x189213fc27d04fe) (w 0x9a402846b383ea 0x1024303426984d6 0x1ad604383168c0f 0x99235bc039019d)) (q (w 0x6c0424265847a 0x86c04d863e8d73 0xc0c18546bb843a 0x1afe04c83208d7b) (w 0x1102360c2b3063d 0xb121eac3d50832 0x15bc26b46c38556 0x1b16159832489af))) (q (q (w 0x185a363c46b08f5 0x8ca1b5c36d06d6 0x14c30b436d81b6 0x6460c882308d93) (w 0x692343c68708f5 0x872174c2e705d2 0xd7c18f46cb814e 0x1b3e15283088d9b)) (q (w 0x142368c18f0461 0x136a0f1c1f303c6 0x29410e41f38b36 0x189e031862689b7) (w 0x12225bc4b70001 0x23c18b44d789ae 0xacc1e046d38606 0x1b5e1d283b88dab))))) (q (q (q (q (w 0x39403746d9881e 0x396256868c80df 0x4d21ebc3d70835 0xf8c351413580ca) (w 0x106e19686d287c7 0x109a2fbc3cd0bed 0x10f624a83e9087a 0x2260c4c10001)) (q (w 0x13540244001897a 0x13462688048897b 0xf9a024c4d90091 0x15f422b43e78ad6) (w 0x13662bf845689ab 0xf9a22bc58108ad 0x15e42b243e78b36 0x15ae2bc85768acb))) (q (q (w 0x13522a0c5530a81 0x161426c44d58b1e 0x13de28c84f689b3 0x1342279c51909e5) (w 0x162426744d18b0e 0x13762c484dc899f 0x148a25bc589096d 0x160c28e45198b12)) (q (w 0x13be2c184ee8a3b 0x2282c5830a09 0x151c02440018ade 0x130628584c08093) (w 0x106a21ec1c90879 0x8fc32d441b88c6 0x3be07781b28a17 0x6ce0d28401059d)))) (q (q (q (w 0x8be316822f00a1 0x7ca291c3f50b85 0x7bc11745478752 0x8c20f0c23b03c2) (w 0x9d411a41ef84ee 0x7ac0ef455381aa 0xe8c24b839e83bf 0x107e20f83ec873f)) (q (w 0x15be0e783f10c2d 0x15de11f803f0341 0x15e607e80710155 0x9142bec35f093d) (w 0xaf22bfc6330836 0x166424545818566 0x161617686168b07 0xf022c3c3d90785))) (q (q (w 0xc2a2c4c2b307b2 0xe941dd458f860e 0x1474158459b82a2 0x103c245465b897a) (w 0x116c326468d88b2 0x102422d848a8c9b 0xf140e384268d47 0xd4c18546d38782)) (q (w 0xc7a1a9c33100f2 0x10da36dc0a70702 0x1b405446238c46 0x1b7e0a183ac8dbb) (w 0x12f2370c33d0745 0xf02371c25504ae 0xc8a372c2ad0812 0x9ac31443238db6))))))) (q (q (q (q (q (q (w 0x10da135c2a3053e 0x12c0fe460b8c16 0x974246404f809e 0x103c22c848884bb) (w 0x1b9e27781568db7 0x11d412d84110915 0x11d41b4825c84b7 0x1304102854684bb)) (q (w 0xb4c18742c7858e 0x3c0bd42d585aa 0x4dc0ab400f82f2 0x8c08b80c282af) (w 0x5060a083ac82f3 0x87223ac2450939 0x76414744c1810e 0x5f409b817a8a8f))) (q (q (w 0x1ba608b84bc82fb 0x8720a0c3a90281 0x45c14b46eb84da 0xf0a377c1d70ddb) (w 0x17e423d46f182ce 0x764308847a8de7 0x17f237ac4710236 0xcc434745fd86a2)) (q (w 0x1be61ec85d08def 0xe4237dc269053d 0xd943478317015e 0x2be1a8830308b6) (w 0xc8c0e382cd084d 0xc8e15983c1078a 0xf0611483510de9 0xcc417781190c31)))) (q (q (q (w 0x1af619686bc8233 0x1bd62dc82410b89 0x14d42a880af0ba9 0x162c2c88595068e) (w 0x2be196835108ee 0x1b8230ec61d071d 0x1b7a17dc4ad05f6 0xa9c16346df87fe)) (q (w 0xc2403b807b074e 0x1af4231836103e6 0xd1c19883030836 0x1b9424442c783fe) (w 0x116c1a38599062a 0x116c1b28488874f 0x17b42c984788dc3 0x10da2f6c6df07fe))) (q (q (w 0x1b9633286df8c1a 0xee420484750419 0x11d6113846102a2 0x106a308c61108fd) (w 0x12da262c331098a 0x12ea37ec2010406 0x1492044c08d0112 0x134a046c2af0a3a)) (q (w 0x384078803d099e 0x7e40f3403d81be 0x64e09d819281e3 0x64a0f3c0d70465) (w 0x146c1574193837e 0xc0c18383bb096e 0x71c24e4447888e 0x17ec23c44bb838a))))) (q (q (q (q (w 0x1bfe0ea83fb0526 0x33c06681270109 0x136626c85908e03 0x8e4118823d01b5) (w 0x1c1608880bc8e07 0x43c18586030179 0x1c1e2f5853c8c07 0x1c2609581f50545)) (q (w 0x9a408f86250539 0x1b82312c7090df6 0xf7c31e46fb889a 0x1c3622883b08e17) (w 0x1612387c0670311 0x21c067458585de 0x1c4e19b82b48e23 0x9140438605091d))) (q (q (w 0x122a302c21b043e 0x11ce218858508e6 0xc82314c6290539 0x1c5604f821d092e) (w 0xeda36cc3cb0db1 0xede1e58459081e 0x163623b858d071d 0xa02322c6450cc9)) (q (w 0x17fa140c4950392 0x6c0c245ff8222 0x183c23d4717802a 0xc0c1a886928c1f) (w 0x1c6623684788d27 0x1c6e0e7856f0c2e 0x34238cc3f10e31 0xf7c234471d80ea)))) (q (q (q (w 0x156c2c886648e3f 0x1c8e22584768e43 0x11fa392c3db0cdd 0x9a431446838d06) (w 0x872314c12b023e 0xd8430b472781ee 0x47414b472986ce 0x103c305472b83ae)) (q (w 0x1ec25b472d8d1a 0x2fe05f84b780ee 0x122a397c4a508d1 0x186c1c8460b8c16) (w 0xcf4397448d891a 0xcc41a883908c37 0x11a2398c11b0e5f 0x12c42344733895a))) (q (q (w 0x76c1fc856e8e6b 0xd441cd86f68adf 0x19921cdc5f90bd6 0xf2c396473787ea) (w 0x1ce619e87348e5b 0xa5a39dc54506e1 0xf940c4473d8236 0x54422983b88e7f)) (q (w 0x41c24e44538cee 0x19aa3a0c4190936 0x9b414f829d0e4e 0xf543a0866c8cd7) (w 0x4ac08f805087ab 0x16407a84bc823f 0x19b60d683930722 0x1c9e06880f70199)))))) (q (q (q (q (q (w 0x12723a1c09b019d 0x8823a2c42104de 0x9a402882218136 0x11e23a3c1f503ca) (w 0x11da3a4c46d07e6 0x71409e474b8d16 0x11ac28441c18382 0xd561aa860e8a13)) (q (w 0x14414082990d41 0xf0c0e4821f0206 0x8b40b0821b07b6 0x1c0f5814a845b) (w 0x184c0c281870006 0xade10f831b056e 0xfac11b807101b5 0xf8c21340db859a))) (q (q (w 0x1a8206dc24301b6 0x172413080db03d6 0xadc234869b045a 0x72410f810300a2) (w 0x584337821b0786 0x1840c240db87b6 0x1ae4068422d8306 0xcc0c383430c4e)) (q (w 0x14411680db012e 0x87c10d81c90206 0x36e1ed81610786 0xb12116c3590d79) (w 0xac15542b785fa 0xb2c02882c30576 0x1b4c0e383770732 0xacc36a831f078a)))) (q (q (q (w 0xaee1a8847a8057 0x1b942c582870b05 0x11ac22c840f0cca 0x32c00a80ce8637) (w 0x19641c28488802b 0x162c2cc83cb081e 0x127a1c2c5930ad6 0x3f4054437386e6)) (q (w 0xf9401b81888733 0xf9401c81888913 0x196619685a68b07 0x2942e78377064d) (w 0x5640ae800900a2 0x8942d385c70662 0x62432c80310b9a 0x73424483e50306))) (q (q (w 0x196611285c686ef 0x175c39a83310bb1 0x8722ebc3290b52 0x284004466f8142) (w 0x1ae6134821d0d43 0x177c2ee81070d2d 0x284198832d043a 0x18fc35c80090b56)) (q (w 0x173a2efc03102b2 0xe1423b463f8662 0x117423583f506a2 0x16d42d885af0b66) (w 0x129c39a84af0c7e 0x11a4028815f0b96 0xf942ef85d70652 0x16bc19585ac8d73))))) (q (q (q (q (w 0xcc419685e08b5b 0xcb42ee45ad8b5a 0xca42d687350b56 0x18dc082831e8b57) (w 0x11dc1c285b10566 0x1174235835107ea 0x18fc2da85af0b66 0x172c2538735095e)) (q (w 0xca423485ab0d72 0xe161f285df0bae 0x16ae1d283cb0771 0x16b60ff82590429) (w 0x62424483770709 0xdde0e683e50306 0x15042cf86fb062d 0x103c2d585670ac6))) (q (q (w 0x17cc2d5438586ca 0x10aa2a0c40f0b16 0x110c22081c707d2 0xa8407d849e8857) (w 0x18e207dc05104e2 0x172c32c81590d42 0x175425d805101f6 0x16be33780508acf)) (q (w 0x5640ae827f0012 0x16ce32c85ca8b63 0x122425385b18b62 0x7340c480310306) (w 0x12242b385d507ca 0x7340c480310306 0x9a42d7456787ca 0x28c31b426982ba)))) (q (q (q (w 0x1502051c16f00a2 0x11da0b7c47708b2 0x57c1fa85d10a82 0x11ac0a683370146) (w 0x1872051c5c708ba 0xd94057842f0866 0xd4422e80a30b9a 0x120413485cf0b8e)) (q (w 0xc4004846b0962 0x16ac34a84768147 0x1164134c40f07ea 0x11ac2ec85db06a2) (w 0x17441a882688a83 0x11ac2a0845d0b9e 0x5340ac815b04d3 0x17341fa80ae8a83))) (q (q (w 0x150405145af8b9e 0x7340c481830912 0x16ba051c4b107ca 0x28c234833d066e) (w 0xddc24083e508d6 0xf2c18d40a38ace 0x15062e8831b87ea 0x28c2d981610b96)) (q (w 0xf940e681830ace 0x2dc2f586bc8147 0xd44326848d0b3a 0x159e22d846b06ca) (w 0x173a2dac4af0ba5 0x11c42e980e50d26 0x1cc2e485cd00ea 0x41c07f8275064e)))))))) (q (q (q (q (q (q (q (w 0x2402880a1043a 0x16d42d9815902ba 0x10ac2e940a18062 0xc9e2d885b302c2) (w 0x3ec2ea846b015d 0x110c22083ef038e 0xc9c2e985cd0b9e 0x11a419e83370572)) (q (w 0x60c24480a30142 0xf940e681890062 0x5ba050c5a706ee 0xd44051c3f508d6) (w 0x11dc219838e82df 0x16742d185f90aa2 0x10c4217858c8307 0x11ac1b281830dc2))) (q (q (w 0x89611285a88307 0xec215cc3510305 0x10fc30b83ef05a6 0x122c20481af0826) (w 0xeb2193c459074a 0xfd41bbc3a50796 0x104e13f821a8763 0x127c10e835f0d69)) (q (w 0x107424e442b84da 0x57408f426f84de 0x10be136821b0542 0x99c10a81ff0b91) (w 0x61c0a6849f048a 0xd7c1b280210baa 0xd1c263841b0176 0xd4c298853909f6)))) (q (q (q (w 0x23c23180790222 0x17342e785b90606 0xca42d381cd0b66 0xf942348337067a) (w 0xd7c39840bb8b8e 0x9dc2e5849f0223 0x17242e685d50856 0x1b1c15d844508e2)) (q (w 0x14d41a385910a9e 0x11a419483530a62 0x52a1a9c5b906a2 0x3dc054823b0006) (w 0x874150829d0272 0x173207bc2610436 0x11a419b83530606 0xcf42d380bb0b9e))) (q (q (w 0x2ba05dc3e508d2 0x10bc31286f507fe 0x3742e685cf0b96 0xcf42d381cd08e2) (w 0xf9423480bb066e 0xafc0b08712815f 0xa941758037030e 0x127c184839304fe)) (q (w 0x16541af85350aa2 0x175423d860f0b22 0x173c181856706a2 0x2bc143828d0b9a) (w 0xca42d381cd08e2 0xf942348337067a 0x152c1a38490815f 0xd7c2e8873108be))))) (q (q (q (q (w 0x87424f8161010e 0x159c2ea82770436 0x17342e582870b9e 0x73405785c901ee) (w 0xcf419485a70142 0x2be1f28469066e 0x8f4384862d0539 0x96433a40f78b66)) (q (w 0xb1a0a5c5c70baa 0x11f42c585910a6a 0xd442e386f507fe 0x3742e685cf08e2) (w 0x173c138814a84b3 0x1c240e6829d0b9a 0x3dc2e485b304b2 0xcf419b80bb015e))) (q (q (w 0xf940e685a708d2 0xa6c0e5811e815f 0xf140bf82e08177 0x156c1d885d10566) (w 0x17341fa84770b22 0xd442ea846b0306 0x28409f83e50662 0x174c25885cf094e)) (q (w 0x169c05785b3095e 0xcdc15c85cc81ef 0x12c42e780f70652 0x129c2ea84af0ba6) (w 0x16ba07bc0af0b66 0xb020a5c46b0622 0x173419b82690566 0xc40c3814d0296)))) (q (q (q (w 0x174c2ea80f7003e 0x16cc25384af0962 0x169c05081cd07ca 0x17cc1db40f7815e) (w 0xc8c23b85d10b16 0x1734157833707ea 0x147c19883510306 0x8ac25885070b9e)) (q (w 0x81c1f281710b96 0x52e2358481085a 0xac1e186a30b99 0x166434685d102c2) (w 0xcf41fa86650b16 0x52c14282870966 0x10b41f2848108d6 0xec434d85d08297))) (q (q (w 0xfd423f85910ab6 0x175425285cf06a2 0x52e09f83e50296 0x16415983270ba1) (w 0x15441c9831f05d6 0xda419b85990ab6 0x16442ca835f06c6 0x11ec30785cd0b16)) (q (w 0x11ac143828d0ace 0x17542e5833106a2 0x39425184af0b9e 0x7341f2814b0ba6) (w 0x1c1c248414b827e 0x874122866682ff 0xe142b180870b3e 0x60e207845b0b56)))))) (q (q (q (q (q (w 0x72e1fa87210761 0x2bc2d3814b0141 0x53430240a181ee 0x117c1b28183081e) (w 0xb9415540af8606 0x124405886bc81ef 0x152c2a683470bd6 0x52e19783510722)) (q (w 0x1a3a0c1c2890c1d 0x52c05b80b302fe 0xd6434340b38606 0x14dc18540b780f2) (w 0x1b920a5c07906b2 0xd94059417f87ea 0xfd4396425988b6 0x7c07b428d88d6))) (q (q (w 0x122415a82bf0886 0x3ec1ea803705fe 0x11a419b826f03ee 0x872157c3e50946) (w 0x7e4078827f0c2a 0xf9434c846883f3 0xb1e15987248573 0xacc36a8607063d)) (q (w 0x10dc306847685cb 0x16aa191c3f506a2 0x15c410d85f3029a 0xf2c1468437048a) (w 0xc9e22c840f07ea 0xe1607283538ba6 0x16ca215c0a10b9e 0x10be1f285cf0e72)))) (q (q (q (w 0x86c10f81030501 0xada140c1610786 0x14400182ab006e 0x109c08186130596) (w 0xf0c10d821f04e6 0x174401581610502 0x39419e873508d2 0x12041f2842b0b9e)) (q (w 0x9642e6442b885e 0x1c603883988867 0x11a419483370865 0xe6621585a707ca) (w 0x86c219c1610ba1 0x12bc050835304c2 0x187a130c5c90732 0xd4e2e885cd02c2))) (q (q (w 0x96c11585050979 0x4641a9845904ba 0x166412c820702e2 0x11ec2ca85510b16) (w 0xf942e9833106a2 0x169c13084af050a 0xa4a115c3990856 0x145c2e5824d0236)) (q (w 0x96e1a8847b0b2e 0xdc17f82c90d85 0x87413a80510702 0x86a10cc2190642) (w 0x190c0ac80370c92 0x86405280a70012 0x14413a86ca82b3 0x7c0ae82c505fe))))) (q (q (q (q (w 0x5640188189030e 0x96425985cd066e 0x1204198825b0b92 0x9620acc3e50706) (w 0x169c21582198662 0x29c083832084b3 0xcdc29480f10d96 0x8ac0ac82590b9a)) (q (w 0x169c05083e50732 0x56621583830902 0x174413482090519 0x11dc2c5859905ca) (w 0x12bc1a885d307ea 0x2841f2833708d2 0x11742d9842b0706 0x17320acc1590b8e))) (q (q (w 0x169c21581590432 0xf2c207817e82b3 0x566235815882ff 0x8262e384630165) (w 0x10bc10482710af9 0x11a419b85cd0652 0x17541f285b3094e 0x11da10cc5a702b2)) (q (w 0x7fc23882150ce2 0x127c12282670b92 0x118c047822b86be 0x171c104835107ea) (w 0xabc0c385d3029a 0x173410c803703ea 0x129c2348329066e 0xf942d985d5085e)))) (q (q (q (w 0x17420fac1590b4e 0xd7c0b080b308be 0x129c136849f0436 0x11c432f42098662) (w 0x86612282770b92 0x12e41d4818b07cd 0x92439484bd07e2 0x62e1b385c90526)) (q (w 0x1c421283eb0471 0x86c10e816102ba 0x1284204818b04b3 0x169c08d83110142) (w 0x16aa0c5c1f506be 0x146c25c82b102a6 0x146429285850812 0x111423686a90942))) (q (q (w 0xd9c1b082ed0316 0x2c403b807b06be 0x1bdc39881190c32 0x17cc28b85350aa2) (w 0x165c2c88595068e 0x86418183310b16 0x7d41a885a70236 0x9642e440b18142)) (q (w 0x11da0a9c4710942 0xd7c059418b87ea 0x62c22281530167 0x172c08d82190162) (w 0x175405083110412 0x7d4198835102b2 0x1532058c5d30b4e 0xc7439882c10a66))))))) (q (q (q (q (q (q (w 0x54e198835106be 0xef40c5c55f086d 0xc7c25082ad0812 0x54e222844d02a6) (w 0x10242a881110941 0x54c23b83230b2a 0x5340ae8051006e 0x864365821b043a)) (q (w 0x174408d83a50796 0x129c1fa869b0b96 0x2c42e6833708d2 0x169c05083e506a2) (w 0x174c0fa81590baa 0x127c22f80b2806f 0x173415c82190ba2 0x172c19b81f90236))) (q (q (w 0xdc25182af08d2 0x186c2e783510662 0x169c05083e50baa 0x62201bc1f502b2) (w 0x9f410d40a18292 0x17e435640b182ba 0xe5403440b38bd6 0x1e43444111872e)) (q (w 0x12720a9c30306b2 0x40c10d415984ee 0x56c1e141f5843e 0x171c11385bc83f3) (w 0xa7c0f2811e8413 0xa40c441e5853a 0x574139821a8053 0xd941b1808c8433)))) (q (q (q (w 0x8e407e8702811b 0xe74096835c81fb 0x96621282fd0742 0x1c1212dc3e10e65) (w 0x33212ec08f065e 0xe406882c3026a 0x9a639380aa84c3 0x180a139c06d019d)) (q (w 0x140c22b427586b2 0x5aa14fc63304fb 0x12ac13742af8276 0xae622e85ac84df) (w 0x1bba0bcc22902f1 0xce433442ed8452 0x8be11e822e863b 0x114a197c32b0d25))) (q (q (w 0x904314435388c2 0xd86228844686bb 0x1c6a015c3330055 0x103c179436783b6) (w 0xac416984d10a56 0xe3c02b84bd0a3a 0x6dc24880f30722 0xc242ca85510c9a)) (q (w 0xd9418a85910a6a 0xcac1a3830308b6 0x11ec2c585990dc2 0x9d202bc35108d6) (w 0xcac057427580f2 0x9660268258815f 0x1a9212dc34104b5 0x138c04a438f828e))))) (q (q (q (q (w 0x17e43a5409589ae 0x10c0d443958bd6 0xe662078622872f 0x163a1dec2670461) (w 0x36432743e780ee 0x15dc11740d9847e 0x59609c813b02ca 0xa0a117c3f50765)) (q (w 0xf2c2e043b383c2 0xf442f1442b8b86 0xeca215c42b079a 0x100c0d943b38376) (w 0x67c1f641b3834a 0x142c14181c10392 0x18b4329823701fe 0x8fc022803f059e))) (q (q (w 0x193201fc18f01b2 0x78c0d9404588d6 0x8dc07f803f01b2 0x3fe0c7823f0462) (w 0x171c2de84f10ba1 0x174c0ec85bc833f 0x1a320cfc19f085f 0xf6415a443f88d6)) (q (w 0xec2223c2c5057a 0x11ac346859d0ab2 0x4fc1d644518baa 0x114e0d281a107de) (w 0xe3a23ec1df0d4d 0xfc368438f82b6 0x1b9c371403f847e 0x12ae19b85808913)))) (q (q (q (w 0x184a268c1bd084d 0xb2c15582c50686 0x1400383b309a2 0x14160c7823f0462) (w 0xedc36d82ad0d99 0x1b421dbc5f30b32 0x23c18c4507848a 0xb9c07543198606)) (q (w 0x7bc331858681d7 0xc6619683188a17 0x14762e582230b8d 0x3fc02783b30da1) (w 0x8fc0d281e1028e 0xbd228fc18f007e 0xc8c2e7835b067a 0xf641e18409092a))) (q (q (w 0x10dc0a7841485eb 0x15b427d8575041a 0xeb428c85570ab6 0x1114225846f08da) (w 0x189c16882f5089e 0x107c11882cf048a 0x4fc2e3851f0902 0x14740e683b501b2)) (q (w 0xfc11f81a503c2 0x53e1e883f5031e 0xb3c368841f0765 0xfc11f81a501b2) (w 0x53c2e942d1831e 0x116c2e6414f81fe 0x1024159860b05eb 0x9141ec83c3078a)))))) (q (q (q (q (q (w 0xf442ea846b0436 0x53c0f785d307ea 0xfc0d281cd01fe 0x114a0a7c23f031e) (w 0x15cc19185590896 0x172c0ec85cf086e 0xcf41cf43ad87a2 0x72421383ad0242)) (q (w 0xba4204803f0366 0x63c11f80d9059e 0xfa416782e30da2 0x6741f783d90786) (w 0x67611f80d9029e 0x8fc08f82630da1 0xa6c21e858684c7 0x7840d281650546))) (q (q (w 0x98c0c7823f007e 0x98e0b3821a82cb 0xfc0d9850b0349 0x8fc06c818f02ce) (w 0x18403385048367 0x6f41e281fd0566 0x6cc0f1858707b2 0x63c0f7855302ce)) (q (w 0x6ce0b2838f047e 0x67609c81650339 0x6f619e83d90589 0x8fc0d38139029d) (w 0x1b420a7c03f031e 0x594026804b0506 0x7f2026c23f0366 0x6740d0813d0372)))) (q (q (q (w 0xfc0c7823f009a 0x82a026c165071e 0x8ba0fec2130892 0x82e1e881450552) (w 0x1bc0418341073d 0x126a037c005000e 0xb141bf83bf08ce 0x1be425581bd057e)) (q (w 0x18400280f7076a 0x68409e827b00ce 0x194c01f80d9033a 0x1340c7823f0462) (w 0x3641678401009b 0x7bc28e819e833b 0x91409f85d108a2 0x67414283ef0da2))) (q (q (w 0x8dc06a847d0802 0xfc0c780d9059e 0x11442e8419f847e 0x174414685d4837b) (w 0x7040b681ef0427 0x7640ce819f027a 0x35423e86d1048a 0x8fc01f818f046e)) (q (w 0x8dc06a847d0b7a 0x174c11f803f031e 0x4f606c82cf0802 0x36416784010ba5) (w 0x174421f85d482db 0x17420cec5570b32 0xef40b2819d06ee 0x8fc0c786d1048a))))) (q (q (q (q (w 0x4f42e5816d07de 0x6840f085ca82cb 0x5940b6c23f027e 0x4f601f818f027a) (w 0x35401f847d0b79 0x5960c7823f046e 0x8dc06a81b305a1 0x67609e818f047e)) (q (w 0x17442e383f509e1 0x7bc28e85d3033f 0x6ec0b2819d0852 0x4fc0e681e103c6) (w 0x4f40d381a507da 0xb3c368823701aa 0x8fc06c818f007e 0x172c0ec819e81b3))) (q (q (w 0xe3421d413d8a3a 0x145c1ca8571052a 0xeec2b485610be6 0xd441a182bd055a) (w 0x1d4041806f0b9e 0x189c32980ed00c2 0x1c1188237048a 0x13c0ec851d0856)) (q (w 0xfbc0b8842d0342 0x69c17182e701ee 0x5441d280d9027e 0x17440b685c708c2) (w 0x140c7803f027a 0x94c146404f847e 0x7642e3804f0baa 0xfc09e816d0ba2)))) (q (q (q (w 0x3fc2e9404f831e 0x8fc368404f809e 0x1be35385bc80c3 0x3aa07bc04f0b79) (w 0x51c23e81a701aa 0x184037862701ee 0x8fc0c7803f009e 0x4e405d404f81b2)) (q (w 0x8fc01f81e10342 0xd40414061831e 0x18b4095806901da 0x100c171842300c2) (w 0x7841de81a505d2 0x63c01f8007009e 0x364165823f000a 0x1860de85d2809f))) (q (q (w 0x174c0d081cd0425 0x174a034c23f027e 0x1a4030406f87ea 0xfc0c7804f03de) (w 0x100c0d24061847e 0xe641bb406983c6 0x1a428380608107 0xfc06c804f0aa6)) (q (w 0x174a01fc23f031e 0x3640a78403009a 0xfc1c785bd007e 0x7d410c8050807f) (w 0x1c2431681e4809b 0x75c149404f847a 0x5c00f82be80c3 0x1a604381fc802f))))))))) (q (q (q (q (q (q (q (q (w 0x7f205dc149072d 0x25c10f40d582a2 0x3ae32e847681b3 0x11e207bc1510db1) (w 0xfe423f40ff87f6 0x51e155853e827b 0x53e08e81db052d 0x1bda0b2c4ef0dc5)) (q (w 0x75439e40eb81d6 0x63e335862e82db 0x12ca0cec35d04d5 0x162418f84930056) (w 0x1074028419f8566 0x127c24e837d0343 0xd4407541a584fe 0x69e19986c081d7))) (q (q (w 0x1c00280350e01 0x714083816b00a2 0x27c33c821d0642 0x12b41e98468820f) (w 0x7d41f180508367 0x5841ed852907ae 0x51e16581468377 0x6f60ae81250d6d)) (q (w 0x334313801b0301 0x11e200ac02d002a 0xd402841c18dbe 0x75e13f86ba838b) (w 0xc7a0f0c33b0e29 0x111415d41e38926 0x93c0e7828e83cb 0x26604c80cc83df)))) (q (q (q (w 0x48e097812300a1 0x7d60b08747030d 0x1ca109c09b0c71 0xbd42ea407381ae) (w 0x17f4242860e845f 0x46c222833106a2 0x9ae0408008846f 0x4341c8427b80fe)) (q (w 0xa0e08a8354821b 0x8c410d81bf055d 0x112c24183b8851b 0x5c17f86ba8537) (w 0x3c40c38189042e 0x3e200bc09b0072 0x27c06680cb00be 0xaee0ec83268547))) (q (q (w 0x41c168c0570b99 0xb441a186690686 0x1fc06641078b9e 0x18c413542e3812e) (w 0xb9e04f82a304d7 0xb9a174c0f1030d 0xb82173c2a300fe 0x9ac0664017802e)) (q (w 0xf84174426b85c6 0xf9400b852885c7 0x41c17382b504d6 0x5e08380390686) (w 0x14fc164801f0555 0x18c03283810312 0xf9407c83210096 0xb82031c09f019e))))) (q (q (q (q (w 0x1a441308065803a 0x18c15a864707ca 0xe400b81070686 0xf8431d4017820e) (w 0x41c0dd801680c7 0xeba00bc5d50686 0xa9c1b540f98552 0x426f807c820f)) (q (w 0x6ee355848a8003 0x113c2458409078d 0x21c0fe820f029a 0x92130c2b30d8a) (w 0x982007c17b001e 0x3e2012c59909f6 0x7c16040f9828a 0x17d407c414585c2))) (q (q (w 0x138415686fd0776 0x80c0438093064a 0x544188867701aa 0x77206ac3a5079a) (w 0x164024847309f2 0x7760a886d68093 0x14ea00bc0170b8d 0x11ac0c1826188d6)) (q (w 0x140c2b285e68307 0x103c24785a50b42 0xa6c346426b84a6 0x14042b28151079e) (w 0x98214dc4ff0b3e 0x98600b825306a2 0x1a3414d860906a5 0x232160c40f079e)))) (q (q (q (w 0x11dc2cd83f307fa 0x13f428085f90aca 0x11ac1a883cd01aa 0xd7c1118253015a) (w 0x1b042e8408d86d2 0x17341a1808d06be 0x23600b826106ca 0xa6c160844f0ced)) (q (w 0xc0c183809281ab 0xa6e084829284c3 0x2362e5808d0b79 0x88c12980d504d5) (w 0x23604685ce81ab 0x1f40da80130375 0x138427184dd09ae 0x135a035c06b0126))) (q (q (w 0x98424584e3036a 0x1ae035830b089a 0x47414a80590725 0x1f61b4810c80b3) (w 0xc2c18482a90001 0x83a000c4550402 0x22035c20d00d6 0x1c341844093807e)) (q (w 0x262086c55b0a6a 0x4c184407f80fe 0x134c22a86fd0d1e 0x19cc02c81af00d6) (w 0x122c2cb851709f6 0x94c235858b0b32 0x154403e85910a6a 0x4e1a886c70b2a)))))) (q (q (q (q (q (w 0x53410a82030001 0xc84043809d05c6 0xd7c32380390966 0x16440c184fb0a6a) (w 0x2b436380130b16 0xc441a8801704a6 0x1fc0044001811a 0x7b403186430292)) (q (w 0x191c01c83e50966 0x61a180008027 0x17ac34780390e39 0x114246859d0212) (w 0x42e683650606 0x11ac1a1801704a6 0x1882000c08d06a2 0xe42c182c5003e))) (q (q (w 0x1140ca8048808b 0xbac21885d307c2 0xa4c1c981cd035e 0x166428b85510916) (w 0xda42c585970b2a 0x454141850906c6 0x5c423583510002 0x2341a1801704a6)) (q (w 0x21c37e82148003 0x1884190814d0016 0xf842698039030e 0x174c0e681af03a6) (w 0xda41c386ff0526 0x145c34e848b06be 0x162c2cb84fb0b32 0x11ac12985c50d8e)))) (q (q (q (w 0x17342dc80130b9a 0x4d429f400b811a 0x6c00f832101a2 0xe41f285830c42) (w 0x52400440138c8e 0xe41f285830c86 0xd7c0e686bf0026 0x166428b869d0526)) (q (w 0x454284858b0b2e 0x17341a8800b01ba 0x5c12980010656 0x173c2e5808d0686) (w 0x2e175853e8003 0x1a2000c0010ba9 0xf1432b85c7029a 0x432009c2b3058e))) (q (q (w 0x1cc200bc2d305ae 0xc8c2ca84870aa2 0x11ac1fa83d108ee 0x5c34f401f86a2) (w 0x11ac1c982f307fa 0x5e261852f06a2 0x11ac00085fd0b4d 0x145c3958016808b)) (q (w 0x46c19886c70b2e 0x10b412a825706a2 0x14c00b40498b7a 0xd942e686cb00a2) (w 0x10b408d83310e62 0x174c217801e802f 0x166379854c803f 0x7a031c35108d6))))) (q (q (q (q (w 0x169c2de80630092 0x174c02c8016803f 0x5340b085d10146 0x172400f821b0432) (w 0x93412b82550b8e 0x169c022824504a6 0x5e1a8846b0002 0x8a400fc0370b79)) (q (w 0x42d38017008b 0x30403d8026802f 0xa1400b40278cfa 0x25406040178902) (w 0xbb439e83e702ee 0x164428b84c70a6a 0xd4402b86c70b2e 0x169a024c3310236))) (q (q (w 0x9540244045808a 0x22024c25304ae 0x29407880510052 0x174c1f082d10d96) (w 0x149c0b085d10146 0x53402485bd0432 0x17242e3821b043a 0x4fc122824d04a6)) (q (w 0x1142d38351002e 0x17f414284810002 0x42d3846b008a 0x134a000c2850902) (w 0x42e74017822e 0x50c1fb80828003 0x2409d82388053 0x15e29380088093)))) (q (q (q (w 0x86c04080e30091 0x1724122821d012e 0x58c0e24049849a 0x18e01780598012) (w 0xfbc1e7840f0dc9 0x6340b481a30ba2 0x174c17e80510372 0x8e2034c0e5088e)) (q (w 0x37c02880d3031a 0x165c22384ed05fa 0x1ae2db835908f6 0x1a403581df0b05) (w 0x90c0428019003a 0xa1403a80c70092 0xd0423582870512 0x26c04b809f0002))) (q (q (w 0x9342e4821b043a 0x3942e94049848a 0x5a41c285d080d3 0xd0403180d1024a) (w 0xa1c02480638002 0x87404d80970436 0xb341b64049848a 0x24131828c80d7)) (q (w 0xabc1ec82b680fb 0xbdc202407f837e 0x64c0f581a90d5e 0x14403f825b00d6) (w 0x6400e8231037e 0x31c06283410102 0x87404b807c8033 0x25c10d801900ae))))))) (q (q (q (q (q (q (w 0x1724122821d0136 0x6fc1184019849a 0x6fc0e24057824a 0x15c06882450462) (w 0x86c04d80490032 0x42e48341043a 0x18a00cc245049a 0x26c09c80090036)) (q (w 0x6410e821b012e 0x662d38245050e 0x8cc11c819b0485 0x9cc00440498312) (w 0x15e0af815b024a 0x6612980190b8d 0x182031c34f08f5 0x41c18640618226))) (q (q (w 0x145c29a869d00c2 0x162c2cb85910b32 0x712030c3590c02 0x49406580d10136) (w 0xc6c034406b867e 0x16e203ec5d10002 0x1ac03a827b00c2 0x1bc42e681690606)) (q (w 0x103420886d50b0e 0xf441fa860b0812 0x11ac2e9842f0df2 0x41a081b3076a) (w 0x44c0ed829280c3 0xd6418682a706d6 0x9ec2db407f8606 0x5a4035807500fe)))) (q (q (q (w 0x103420885870de2 0x16fc245869d0812 0xc742cc85170a6a 0x19942c585970b22) (w 0x18429183d90b86 0xd04235807d0366 0x1862d380190002 0xd0404f81bd043d)) (q (w 0x740dc806a80fb 0x5141708583030a 0xd041f280390d22 0x169c000807d056a) (w 0x19c0a3406b80c2 0x61c2688717009a 0xe42c380d10502 0x36c1ed81290c7a))) (q (q (w 0x1360b0834104b6 0x4240828500d6 0x16f2030c0610b4e 0x19e03082850a3a) (w 0x15042e9406b806e 0x1ac033800104b6 0x1fc04085ba80d7 0x494068807500ae)) (q (w 0x103420883c302be 0x14d434e848b0812 0x165c2c885990a2e 0xfd400086650b16) (w 0xae42e4405788d6 0x40c2c5804909f6 0x2405586010036 0x21c2bc806d0b72))))) (q (q (q (q (w 0x49406880cf04f6 0xa140a6815f02b6 0x1261a083db08d6 0x1c5c21c82ab0015) (w 0xb2c2d080d10ad6 0x1984213848b024a 0x61c1e181cd0812 0xac2e680570092)) (q (w 0x174c1fa846b0072 0x6cc03383db08d2 0x1ac11284810682 0x66000801900c2) (w 0xae11480ad003d 0x132c00740198032 0x174415d85d2801f 0x1860b2815480af))) (q (q (w 0x2f202bc0570b79 0x3542e3406789d2 0x16f402b85d30ba2 0x8e01184b480af) (w 0x111a035c2f10871 0x1a1406882eb003a 0x241fa83d1005e 0xd0404f8097024a)) (q (w 0x86c0b481670b4e 0x11ac02b8001043a 0x94c2e3824503b2 0x143c2fc8736803b) (w 0x1f60ec806d851e 0x1b60ec801900d9 0x3a402180d70011 0x1f2021c03f01da)))) (q (q (q (w 0x762de8019003a 0x2e405a82d50045 0x8c244817a8047 0x94c1e881410d0a) (w 0x14d4279825704aa 0xa5c17685910ab6 0x11ac23c85970a2e 0x641da83f503b2)) (q (w 0x7402b80010706 0x8c21d401d80da 0x13cc29a856b02f6 0x8e2cb85910b26) (w 0x762e9801d0b79 0x202bc10b0dd1 0x7600e806d81ca 0x43c03c80670c01))) (q (q (w 0x134c04480be80cf 0x131c27982ed02fa 0x94c030407d8a2e 0x166436c848b026e) (w 0x162c0ed81cf0be6 0x11ac33281cb02fe 0x740b8840f07ea 0x1fe12985c680c3)) (q (w 0xcf401283190b99 0x17441a385c70cb6 0x10441af81db0216 0x122c34e828f0522) (w 0x165c2cc851700fe 0x6400086650b16 0x9603083f508d6 0xf0a00bc10b002d)))))) (q (q (q (q (q (w 0xd7c00980390092 0x1664245869d0812 0x6423c858b09f6 0x94c1ed83f508d6) (w 0x742d3804d0b8e 0x174414284810002 0x1914245400180c2 0x86c1e182450812)) (q (w 0x941ed846b02c2 0x184000801d0ba2 0x67c234400187ea 0x1b400085d28027) (w 0x45c0ed82948003 0x7622c80f68033 0x10a012c3cd03b9 0xf340144043847e))) (q (q (w 0x126231829e8053 0xa2012c4610049 0x294039402983a2 0x1be419b8012809b) (w 0x8bc22c85d1050a 0x4e21680010902 0x1742030c2290b79 0x169c2e3822f063a)) (q (w 0x422e84590902 0xe9413e867680db 0xd3c182868680e7 0x4e009806880ff) (w 0x2062dc823f0b89 0x2041c5f909d5 0x1b401585cf046e 0x81425b40018026)))) (q (q (q (w 0x1732009c6870af6 0x1712036c5d10566 0x10e03a85b90086 0x4f2031c46f00c5) (w 0xb6c25f408586ae 0x11ec23f80b308da 0xbb2044c5f900c6 0x1942046c1790262)) (q (w 0xff423f4099894a 0x18c3a4861706ae 0xe6c2a6872e813b 0x19c2268274814b) (w 0x3416f803c80cf 0x13b406180e100aa 0x11fc3458539098e 0x2ae1ac80790c02))) (q (q (w 0x15400682dd0079 0x14d406180e1061e 0x165c2c884c709da 0x361ac80790156) (w 0x17ac2fc868b0c01 0x1e400682970a1e 0x6dc035400d86b2 0x133c296803d808e)) (q (w 0x10e400882d90076 0x13dc2b58199032e 0x6dc1fd85970b26 0x4401d40478362) (w 0xf2008c199032e 0x133400884f50ae6 0x6c428c85210a5a 0x23403f86168023))))) (q (q (q (q (w 0x185c1b386ec8077 0x12741bc81a0807b 0x3ba02ac4a9093e 0x1a14011840b02ae) (w 0x165c27983f10382 0x1ec05a807c8047 0x92c2cb80230076 0x13bc145832d048e)) (q (w 0x1732011c24900ae 0xee2c583470836 0xa5a02bc0f10bdd 0x14642b7806b802e) (w 0x173420d85430a2e 0x1c64042806308f2 0x194424f835f0076 0x9141278251094a))) (q (q (w 0xa1405685b30b8e 0x1464035407d80d2 0x150c04283670a2e 0x23c1af84910076) (w 0x12942e6849f065a 0x11b401e406b8132 0x944035403d88de 0x2b42d98245049e)) (q (w 0x11bc2368445050a 0x1a6034807d0b8e 0x46c1a8857d0c1d 0x173c19885cf0946) (w 0x1ae03482450ba6 0x79c00480310141 0x16e404083e5007e 0x73421785c5001a)))) (q (q (q (w 0x165c28b873d02da 0x46c198835108f6 0x2b42d982450b9e 0x171c12785c9050a) (w 0xc6035842d00d2 0x11fc02882db0d91 0x17342fc80b306fa 0xd4439884c50a9a)) (q (w 0xd7c2e7811b0662 0x128c24f849d083a 0x17e4042803c807f 0xe4c2aa854d0a2e) (w 0x46c19883510b0a 0x174c237846d0b9e 0xc4237846d007e 0xa1405685b3048a))) (q (q (w 0x1a42e38251049e 0xc412385c68063 0xf61ad82fa8063 0xc0c05b85b9025a) (w 0x15404c85cd065a 0x12741b98417059e 0x84088403f894a 0xe8c14b80c1039a)) (q (w 0xd6c0208517098e 0x12442dc8543025a 0x86196835f00ce 0x84020c0870c95) (w 0x127c01f84710b92 0x105c16780550602 0x10642e8845f06e6 0x17342528031093a)))))))) (q (q (q (q (q (q (q (w 0x16e2010c2450132 0x84084810f007a 0x12741b98417059e 0x16aa010c245094a) (w 0x86c2e8814d08be 0x162c2f9803d8cfe 0x17340ed842f013a 0x20c287403f8ba6)) (q (w 0xfc034c29700ab 0x644212403f8ba6 0x1714040867f0caa 0x1ae2e981d5085e) (w 0x174402184210241 0x2f422f834b07f6 0x139c248847b08f2 0x143c28883470bf2))) (q (q (w 0x172403582970a1a 0xd7c24e824b01e6 0x174c01884a5093e 0xcb405b85b90042) (w 0x91404c85cd0606 0xfc0d680688087 0xc424e84090086 0x174c1228099094a)) (q (w 0x34035403f8042 0x174c12281ad03aa 0xd1c0208490801b 0x172400682970a1a) (w 0x127401f844508e2 0xc4252849f06be 0x91404c85cd065a 0xfe4011403f8042)))) (q (q (q (w 0xf42de83d1086e 0x162c2c985f30ad6 0xa2c1c18031048a 0x1c6404286168047) (w 0x412f802300c6 0x45c0858031040e 0x79c054864a8047 0xde42dc80990102)) (q (w 0x3fa01ec4a5093e 0x9242e4803d008e 0x17341c180ad0046 0xc424e84090132) (w 0x842e98245094a 0xfc1458117021e 0xfec04280108047 0x172412f803d008e))) (q (q (w 0x8c236846f08e2 0x43c08581170516 0x2b401085d3007e 0xc410382450002) (w 0x4605680450706 0xee2010c3e50c35 0x16f41e480c102ea 0x97c02b844301e6)) (q (w 0x7340d6844b07de 0x1cf430781e508fe 0xd44198811b0002 0x131c28b854b0be6) (w 0x1cc42a685f90aaa 0xd7c00885cf040e 0x17440298409093e 0xc4251849d0832))))) (q (q (q (q (w 0x183a011c2f9048a 0x105c167802308e2 0x6941af837b06fa 0x914251849f093a) (w 0xd44198811b0062 0x24a011c0110b9e 0x171404083ef0176 0x11fc02681cd085e)) (q (w 0x17e42dc873d02da 0x153403a80790a2e 0x46c39880a50aaa 0x18c39d403d86a2) (w 0xa5c28785f90112 0xd7c07a84a1001a 0xc41228001007a 0x173c1a883310236))) (q (q (w 0x442e680230ba6 0x132c013400d8b92 0x53c1f3866d012a 0x131c29a85510e7a) (w 0x165c2c885950a2e 0x92412583c108f6 0x8c2e9800d08e2 0x46c2e68031040e)) (q (w 0x442e783510662 0x1242006c0ad008a 0x152c22f83470982 0xd7c20c87310ba2) (w 0x914251849f093a 0x442e7800d065a 0xfec30840238062 0x19c119808103aa)))) (q (q (q (w 0xdc10e808700e2 0xfd43084027815a 0x46c0138061085e 0x172401185d306a2) (w 0xcb41888031048a 0x8e00885cf001a 0x12e418983a90025 0x12f426980370182)) (q (w 0xf0408c85bd0992 0x131c2a884a30ba6 0xd7c2cb8595093e 0x183c23d807700f6) (w 0x11c4124824b065e 0x173c08d83510046 0xc0c0088245015a 0x42ea800d065a))) (q (q (w 0xfac0e18424801b 0x21403183668023 0x1cc404583708027 0x2242a8820f0a8a) (w 0x1434287851509f6 0xa44227844508de 0x408d83510bfa 0x1fc1b74023801a)) (q (w 0x5c26184b70a92 0xa3c100810b0356 0x145c31981fd0522 0x42c5859709f6) (w 0x5e047832d001a 0x17f4148844f0be1 0x62013c00d0236 0x342cb80170a2e)))))) (q (q (q (q (q (w 0x9dc10d4017804e 0x9c19880228063 0xdbc23780168047 0x130c00985490076) (w 0x3400081ef051e 0x127c251806e8027 0x9dc23f873106be 0x14542e485f90aa2)) (q (w 0x17f414884710a1e 0x342e7811b06a2 0x9fc210849c802f 0x17c0c3402780a2) (w 0x1e4116403b8c4e 0x173a01ec4e50bd6 0x13aa011c5c70046 0x13ec2fc820f089e))) (q (q (w 0x8a01fc50d0a1e 0x8e0728017802e 0x72402881a704b1 0xcd434b81030936) (w 0x8c1ba8099094a 0x42c0094041802e 0x118c01f82910032 0x1722009c00d011e)) (q (w 0x10dc238840902b2 0x144c2fc856b08f2 0x10bc1e885470a1e 0x4c2e380210b7a) (w 0x17342e984a507ea 0x8c020800d0706 0x1752006c02b002e 0x3600680138002)))) (q (q (q (w 0x196a00bc2690199 0x6618b83150122 0x8616482cd080d 0x1272011c07904b9) (w 0x11da015c2310022 0x8a01fc46d07e6 0xcac3474023807a 0x115c2818210807b)) (q (w 0x192a020c3a502a2 0x129c24f4043813e 0x11bc1a68476808b 0x13619c86b0808f) (w 0x14e1c5838d0c21 0x48a02bc3510c69 0xe404f804d0c56 0x1862ae84ea80bf))) (q (q (w 0xad2031c2670939 0xf142e84067876a 0x1ae1da842480d3 0x1742037c3b502d5) (w 0x10842e8407787ba 0x1ee15985d080f3 0x174203ec15b0ba1 0x18dc2e8407f877e)) (q (w 0x20e1d385d08103 0x1742042c7410ba1 0x1b542e840878da6 0x22e1ea85d08113) (w 0x1742046c0db0ba1 0xb942e840918e8a 0x2562c485d08127 0x174204cc1f50ba1))))) (q (q (q (q (w 0x9c2e8409d83f2 0xae1da802a804f 0x24a008c3b50021 0x166419b83b70df2) (w 0xa6411086b28127 0x29611185468143 0x26603b80390131 0x342045c1e90115)) (q (w 0xcf42e740ab8686 0x1ee03d80688167 0x173a05ac4a50b9d 0x12c42e740b7866a) (w 0x2ee1ba85ce8173 0x173a05ec2fd0b9d 0xe742e740bf8266 0x30e1d085ce8183))) (q (q (w 0xe02062c38306fd 0x118403940c78706 0x106230804080e7 0x30a00cc4630031) (w 0xaf205fc0bd017e 0x2ec24f40bd817a 0x32e120819c8187 0x33e11186810a8d)) (q (w 0x302069c1ff048e 0x1b6c21a835f05d6 0xa9c2f440c1881e 0x11dc22583ab01f2) (w 0xafa01fc03f0282 0x1ea02dc05d00b6 0xd14062405d80fa 0x28401c818080f7)))) (q (q (q (w 0x160c3a186b280fb 0x1f40ae81230072 0x51203ec6470686 0x17c1f2834300ce) (w 0x17e03e80990072 0xfd423880610755 0x172a030c3cb074a 0x19ec2e6405f80be)) (q (w 0x173404f86b680fb 0x32400d873e8133 0x26431385cd0546 0x125c2ea401b80fa) (w 0x1f402f80010c8e 0x27c31880090d7e 0x173419d85cd0036 0x561a180148037))) (q (q (w 0x5406c86310011 0xf9403280cc802b 0xc4403383430d22 0x9fc00d80330866) (w 0x4e10e80150026 0x1aea00ac02d0155 0x149c0048015024e 0x27200ac013012e)) (q (w 0xf94170849500ce 0x149c18883430c8e 0x17540eb80330036 0x4c04b80090002) (w 0xb0c0a2870e8013 0x19c1a183e50d76 0x5200dc01b0622 0x10cc04680770e2e))))))) (q (q (q (q (w 0x56004802d0036 0xf9438b803b01a1 0x5410b827f0686 0x42ea8009005a) (w 0xb3406240098026 0x5623881528027 0xc0c19583650105 0xb613680448037)) (q (w 0xd2c2b8859f0181 0x7405185f30ac6 0x5441fa83d108d6 0xce0298682803b) (w 0xee0e581730145 0x14e13680fd0c81 0x2ec06180bf04e1 0x12bc38f405f816e))) (q (q (w 0x2bc1db85cc80cb 0x29c16680c680ef 0x1b4040831f010e 0x162c03b801b0b9a) (w 0xd441fa846b08ee 0x11a425380b90baa 0xd6401d40778ba6 0xc9c2e280cb0b72)) (q (w 0x71405e403b8052 0xb3405482ab018a 0x1ac00380050596 0x71c082805100de) (w 0x18bc37580450436 0x19c01d85d504da 0x1dc1f285bd08ca 0x17fc37a40058ba6)))) (q (q (w 0x165423885510bda 0x14c23f83310b92 0xd441af837b0b4e 0x11433d84db0022) (w 0x9b4317818f0186 0xee1d285d307ea 0x32c23b83590b71 0xa41db85c50b16)) (q (w 0x1401d85d508d6 0xf942de83f508ca 0x174c03b83c90df2 0x5440b7801c800b) (w 0x10242fb85c4803b 0x99c01580630476 0x53 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1040449),(2,131955892428983),(4,100616656592961),(5,107763482173521),(6,532505),(7,8052849504587107664941737706717200),(8,131957435752551),(9,1058468522341154913),(10,3984893084521187221529),(11,65289890285392777876488328),(12,6936836652629889282325049097175056),(13,124830150736484893251608663),(14,77379222020795391703179305),(15,10201014312),(16,15906594988),(17,3579060194257251049497),(18,1612349146650828841),(19,9445881484260188225638),(20,5192928280497533634793408110714921),(22,140202632290487),(24,140200283398310),(25,2292179711696774792756174149582896),(27,11342643257),(30,1531277205459058708),(31,940942028239799855785967951890),(32,302088502451006123684059750422),(33,1148536115030319257),(35,208914457829467),(36,2474696634190365848155684715511833),(38,968374535937269896),(39,1153027620029669533),(42,21542944881),(43,25502163003),(44,55314518171542767296127108),(45,1044943978355630221),(46,1044953322392674406),(47,1153061706769375328),(48,62129319739451),(49,1153061708312879291),(50,16175005889),(52,127556637737062),(53,1080995317913337959),(54,13355499606),(56,117658147291287),(57,302088502451033145831915405353),(60,140203772993638),(61,1004424227301081185),(63,131404995551334),(66,1153061708513927270),(68,130857454723174),(69,77380661380287483799126118),(72,1153061705292832870),(73,15237978948631150903409),(74,15973671014),(82,11806425149670295003177),(88,140200014897321),(89,1777760),(90,17249067104),(92,17248559200),(98,1004422578033639521),(103,34155954726160522684022825),(105,4169428067158065602601),(117,4501491996076703686676),(125,9445881489758954569872),(143,106114550341789),(160,1603340847951454243),(165,486437143770800153),(172,1153061708312830135),(197,13245271212161739063344),(224,4501514521223411597360),(240,1157565306396663961),(241,9482775003197825802438),(244,132504104607902),(249,15237560108916392214578),(260,100066832883737),(261,195720653381637),(265,140200014766233),(277,42540468357446761569639962616854265878),(306,869297543829512349),(311,140203907358895),(312,140200686117008),(317,89070979195029),(319,140200551833744),(333,1441240395807178800),(360,14362337377),(419,3383639),(432,108202698242193036625068036),(472,195720653889572),(475,124829560836994051875938407),(499,1531274456746631187),(521,140200014823568),(525,1540282755446136857),(535,131952670154801),(547,972895181216448648),(570,487335862208548784560362413479118942576665),(603,216056316764181),(604,218255339962372),(605,140754602549415),(606,217706389553168),(618,15385134061506068627506),(620,14056968488198980911154),(629,25502367857),(633,3547433),(651,3547457),(654,105565330546729),(666,3449173),(671,114362364010649),(680,3514721),(684,3416421),(685,3449189),(690,3481959),(693,3481969),(703,6937351684653888907418214047563801),(716,3383679),(725,13208400243661858463782),(754,103366736637259346346434585),(757,3416405),(761,3383655),(763,4058770141604397555753),(764,3416445),(765,3121473),(776,3984911086824867627040),(791,1153061708312879287),(809,140200551866512),(833,4169450606598893994032),(834,4501514520123631337520),(871,1531332181376041042),(878,963857191877664917),(880,14093884496544365551703),(885,140200686051478),(892,1908838),(901,17181843609),(904,972865490711019543),(913,208914457845852)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1565726,get4 s1565726 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1565726 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x156c0a0820b06c1 0x162c2c885f303e6 0x172423881ff08ee 0x175402f83510052) (w 0xf242e983f5003a 0xf942de815108c2 0x1be41d280050b8e 0xd4388402b88d2)) (q (w 0x9141388215025e 0x11d420485a7093a 0x135427e85610b56 0x544230847103fe) (w 0xa42e4403b874a 0x7418185d50076 0x16f41e485d307ea 0xac2e6846907ca))) (q (q (w 0x142e384690df2 0xedc37085cc803b 0xfd423b858b0b32 0x2e42e9840f06a2) (w 0x7425385d508d6 0x24c00d85cc8053 0xd441fa84770b16 0x11ac22e80290df2)) (q (w 0x7425380b90baa 0x1600285c70ba6 0x17e41f38047007d 0x6e1a885eb0ab2) (w 0x80428d84b701d5 0x17942bf82b1089e 0xcb400d84fd0a7a 0x6e1fa83d10606)))) (q (q (q (w 0x92002c0650009 0x102403c801d8316 0x961e88279093a 0xa623f85fb0149) (w 0x1732012c0250b91 0x102418380890032 0x82c0a084370972 0xd1c2ad856b097a)) (q (w 0x93c12882ef0712 0x18442c585910b26 0x11fc01980290d06 0x7641e883f506a2) (w 0x13cc00784bc8033 0x93c12882ef02a2 0xa434180190b2e 0x14741e881d908fe))) (q (q (w 0xfd405a8351001a 0x175423484a30ba6 0x81c00285cb0002 0x7341758682801f) (w 0x4fc15281890a7e 0x16442ad83b10756 0xe9401c83f508fe 0x9ec2dc40198796)) (q (w 0xa6084811501a2 0x173403a83030079 0xe4003805d002e 0xe4c152800a800f) (w 0x2e181832b0612 0x173403681e30129 0x154400380290016 0x642c885950a6a))))) (q (q (q (q (w 0x3c2de803908fe 0xd4400685a7040e 0x128c2e983f5016a 0x172c00085d508d2) (w 0x1b3c1624007800a 0x1a0c2c882eb0a6a 0x10bc1fa835108fe 0x174c00485bd07a2)) (q (w 0x173419583030946 0x169c00385c703c2 0x175423480b5001a 0x2600285cb0002) (w 0x87404b809b00b1 0xd4017827f0436 0x175400385c70012 0x172c00685a70002))) (q (q (w 0x34c0124007800a 0x175425d84130b8e 0x8e2004c3f50002 0x127c24e81010022) (w 0x84c2e3400b8ca6 0x14400585c901a6 0x174c00085d50012 0x91414d804c8013)) (q (w 0xbac28b849d088e 0xa942e385970812 0x34c27581c10d0a 0xf242ea847100c2) (w 0x2401a85d307ea 0x11941f285bd085e 0x342d386f907be 0x1c00285cb0002)))) (q (q (q (w 0x117c0c585aa8013 0x5640a685cd0812 0x152005c0310086 0x91406780a5089e) (w 0x171c00e8409093a 0xfd400485c90016 0x11942de842f0ba6 0xf2437c83e507be)) (q (w 0x175400685a7000e 0x600285cb0002 0x128c385800d0b4d 0x9bc042808a800b) (w 0x17dc2e340078946 0x12740828409043a 0x9c42de83ff093e 0x7ec0f481f70b8a))) (q (q (w 0x142e5800703e2 0x542e440098946 0x84095823b0b72 0x126406282a1053a) (w 0x2e1f7804b0b9a 0x3e0b8820900e5 0x7fc007801f0091 0x99c2e385c908e2)) (q (w 0x2c24f824504da 0x3ec17f84430882 0x169c181826f0012 0x1c2c1ef80b30b9a) (w 0x1c1d28329066e 0x425180050b96 0x1e00685ca800b 0x102004c62f0b8d)))))) (q (q (q (q (w 0x89c04781ff08e2 0x129c03185c90012 0x16f42e68303000e 0x2e08286ea8013) (w 0xb3403584bb0435 0x9b4016800b018a 0x15942d5400b894e 0x174c0ff82110a02)) (q (w 0xd24062400d800a 0x8f41328235093e 0x16e400685c904ce 0x82404781510046) (w 0x1024008800b0b8e 0x129c00285bd0012 0x262e6845f000e 0x15c23881ff09b1))) (q (q (w 0x8c2dc804f0b92 0x2e0038303094e 0x87403581050025 0x2c4136802d0c5e) (w 0xdc1d2800b0b8e 0x2b4002845f0012 0xcdc2e68007094e 0x16c08f80e68013)) (q (w 0xc0a582ab0b72 0x2a436e807f0592 0xfd401380c500f6 0x41410d80910c5e) (w 0x9b410e849f00e2 0x129c05680050ba6 0xe2e68303000e 0x106c29e85f908fd)))) (q (q (q (w 0x1a40a6822b06a2 0x118c0478007094e 0x142e983f506a2 0x6a006c5c70df2) (w 0x142e985bd0412 0x1e2e38007094e 0xfd400583510e45 0x2b400285d3006e)) (q (w 0x14f42fc800708c6 0x171c00682ad0bca 0xc0c00486f90006 0x2cc19483370b9a) (w 0xd0c00040038002 0x2ca001c0030b4e 0x1754000833705a2 0x6))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  intro h26 h30 h64 h92 h100 h122 h123 h124
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u42 := (R (R (R Z4025 u26 26) u90 90) u106 106)
  have u50 := (R (R (R Z4028 u26 26) u90 90) u114 114)
  have u62 := (R (R (R Z4032 u26 26) u90 90) u126 126)
  have good : Claims4 f s1565726 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u57 Z1250 57),Z2783,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z477,Z1603,Z3211,Z477⟩,⟨(R u71 Z746 71),Z2057,Z3577,(R u71 Z746 71)⟩,⟨(R Z1017 u92 92),(R Z2432 u103 103),Z3841,(R Z1017 u92 92)⟩⟩,⟨⟨Z141,(R (R Z1392 u92 92) u123 123),Z2850,Z141⟩,⟨Z531,(R Z1657 u92 92),(R (R Z3263 u123 123) u125 125),Z531⟩,⟨Z788,(R (R Z2219 u105 105) u123 123),Z3661,Z788⟩,⟨Z1123,Z2486,Z3884,Z1123⟩⟩,⟨⟨Z288,Z1540,Z2910,Z288⟩,⟨Z571,(R u100 Z1868 100),Z3327,Z571⟩,⟨(R u50 Z868 50),(R u124 Z2268 124),Z3722,(R u50 Z868 50)⟩,⟨(R u71 Z1169 71),(R (R Z2641 u113 113) u123 123),Z3994,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z366 71),Z1580,(R u57 Z3014 57),(R u71 Z366 71)⟩,⟨(R Z678 u30 30),(R u101 Z1932 101),Z3424,(R Z678 u30 30)⟩,⟨Z952,Z2383,Z3786,Z952⟩,⟨Z1210,(R u124 Z2691 124),Z4140,Z1210⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1346,Z2806,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z497,Z1612,(R Z3232 u64 64),Z497⟩,⟨Z758,(R (R u42 Z2138 42) u58 58),Z3610,Z758⟩,⟨(R Z1022 u92 92),Z2444,Z3868,(R Z1022 u92 92)⟩⟩,⟨⟨Z179,Z1411,(R Z2857 u103 103),Z179⟩,⟨(R Z541 u67 67),(R u50 (R u42 Z1732 42) 50),Z3298,(R Z541 u67 67)⟩,⟨Z797,Z2223,Z3670,Z797⟩,⟨Z1128,(R u57 (R u50 Z2497 50) 57),Z3943,Z1128⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1555,(R u57 Z2922 57),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z583,(R u101 Z1891 101),Z3351,Z583⟩,⟨Z902,(R u101 Z2317 101),Z3757,Z902⟩,⟨(R u71 Z1175 71),Z2647,(R (R Z4018 u26 26) u90 90),(R u71 Z1175 71)⟩⟩,⟨⟨Z386,Z1584,(R u124 (R (R Z3103 u92 92) u123 123) 124),Z386⟩,⟨Z701,(R u101 Z1940 101),Z3437,Z701⟩,⟨Z961,Z2392,Z3792,Z961⟩,⟨Z1217,(R u101 Z2729 101),Z1217,Z1217⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1365,Z2815,(R u1 Z41 1)⟩,⟨Z512,(R (R Z1629 u30 30) u64 64),(R Z3236 u64 64),Z512⟩,⟨Z771,Z2170,Z3616,Z771⟩,⟨Z1058,(R Z2458 u64 64),Z3876,Z1058⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z1495 u89 89) u125 125),Z2869,(R u100 Z183 100)⟩,⟨Z549,(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),(R u124 Z3309 124),Z549⟩,⟨Z802,(R u42 Z2236 42),Z3707,Z802⟩,⟨(R u7 Z1143 7),(R (R u50 Z2566 50) u58 58),Z3955,(R u7 Z1143 7)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1559,(R u57 Z2926 57),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z598 u92 92),Z1905,Z3382,(R Z598 u92 92)⟩,⟨Z926,(R u62 (R u42 Z2341 42) 62),Z3762,Z926⟩,⟨Z1195,(R u50 Z2660 50),(R (R Z4029 u26 26) u90 90),Z1195⟩⟩,⟨⟨(R u65 Z424 65),Z1589,(R u62 (R u57 Z3112 57) 62),(R u65 Z424 65)⟩,⟨(R u7 Z719 7),(R (R Z2033 u36 36) u39 39),Z3509,(R u7 Z719 7)⟩,⟨Z970,(R Z2408 u39 39),Z3826,Z970⟩,⟨Z1223,(R u62 Z2755 62),Z1223,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z1388 u89 89) u92 92),Z2837,(R u65 Z66 65)⟩,⟨Z523,Z1641,Z3257,Z523⟩,⟨Z776,Z2194,Z3620,Z776⟩,⟨(R Z1100 u30 30),Z2469,Z3880,(R Z1100 u30 30)⟩⟩,⟨⟨(R u100 Z187 100),(R (R Z1499 u89 89) u125 125),(R Z2883 u64 64),(R u100 Z187 100)⟩,⟨Z564,(R u100 Z1862 100),Z3321,Z564⟩,⟨(R u65 Z840 65),(R u100 Z2258 100),Z3715,(R u65 Z840 65)⟩,⟨(R u71 Z1161 71),Z2616,(R (R Z3962 u26 26) u90 90),(R u71 Z1161 71)⟩⟩,⟨⟨(R u7 Z344 7),Z1566,(R u57 Z3010 57),(R u7 Z344 7)⟩,⟨Z635,(R u37 Z1909 37),Z3388,Z635⟩,⟨Z945,(R u62 (R u42 Z2348 42) 62),Z3776,Z945⟩,⟨Z1200,(R u124 (R u100 Z2681 100) 124),Z4043,Z1200⟩⟩,⟨⟨(R u42 Z453 42),Z1594,(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64),(R u42 Z453 42)⟩,⟨(R u71 Z739 71),Z2053,Z3550,(R u71 Z739 71)⟩,⟨Z992,Z2418,Z3830,Z992⟩,⟨Z1227,(R u62 Z2767 62),Z1227,Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z1251 57),Z2795,(R u65 Z21 65)⟩,⟨(R (R Z490 u90 90) u106 106),Z1604,Z3225,(R (R Z490 u90 90) u106 106)⟩,⟨(R u71 Z748 71),(R u57 (R u42 Z2067 42) 57),Z3579,(R u71 Z748 71)⟩,⟨(R Z1018 u92 92),Z2435,Z3854,(R Z1018 u92 92)⟩⟩,⟨⟨Z158,Z1399,(R Z2853 u103 103),Z158⟩,⟨Z532,(R Z1658 u92 92),(R u124 Z3295 124),Z532⟩,⟨Z790,(R (R Z2220 u105 105) u123 123),Z3663,Z790⟩,⟨Z1125,Z2487,Z3885,Z1125⟩⟩,⟨⟨Z290,(R (R Z1552 u90 90) u126 126),Z2911,Z290⟩,⟨Z572,(R u100 Z1869 100),Z3328,Z572⟩,⟨(R u50 Z877 50),(R u124 (R u100 Z2269 100) 124),Z3724,(R u50 Z877 50)⟩,⟨(R u71 Z1171 71),(R (R Z2642 u113 113) u123 123),Z3995,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z368 71),Z1581,(R u57 Z3015 57),(R u71 Z368 71)⟩,⟨Z684,(R u101 Z1934 101),Z3427,Z684⟩,⟨Z954,Z2385,Z3787,Z954⟩,⟨Z1212,(R u100 Z2692 100),Z4158,Z1212⟩⟩⟩,⟨⟨⟨Z35,Z1362,Z2807,Z35⟩,⟨Z499,Z1614,(R Z3233 u64 64),Z499⟩,⟨Z764,(R (R u42 Z2140 42) u58 58),Z3613,Z764⟩,⟨Z1041,Z2446,Z3873,Z1041⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z1416 u26 26) u60 60),(R Z2858 u103 103),(R u100 Z180 100)⟩,⟨(R Z545 u67 67),(R (R (R Z1763 u97 97) u106 106) u114 114),Z3299,(R Z545 u67 67)⟩,⟨Z798,(R u42 Z2224 42),Z3689,Z798⟩,⟨(R u7 Z1135 7),(R (R u50 Z2562 50) u58 58),Z3945,(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z320 71),Z1556,(R u57 Z2923 57),(R u71 Z320 71)⟩,⟨(R Z595 u92 92),(R u101 Z1892 101),Z3353,(R Z595 u92 92)⟩,⟨(R (R Z915 u90 90) u114 114),Z2329,Z3758,(R (R Z915 u90 90) u114 114)⟩,⟨Z1177,(R u50 Z2648 50),(R (R Z4019 u26 26) u90 90),Z1177⟩⟩,⟨⟨(R u1 Z389 1),Z1585,(R u62 (R u57 Z3106 57) 62),(R u1 Z389 1)⟩,⟨Z702,Z2011,Z3439,Z702⟩,⟨(R Z966 u67 67),Z2394,Z3801,(R Z966 u67 67)⟩,⟨Z1220,(R u101 Z2742 101),Z1220,Z1220⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1366,Z2817,(R u1 Z44 1)⟩,⟨(R Z515 u3 3),(R (R Z1630 u30 30) u64 64),Z3245,(R Z515 u3 3)⟩,⟨Z772,Z2189,Z3617,Z772⟩,⟨(R Z1072 u69 69),(R Z2461 u64 64),Z3877,(R Z1072 u69 69)⟩⟩,⟨⟨Z184,(R (R Z1496 u89 89) u125 125),Z2875,Z184⟩,⟨Z552,(R u100 Z1799 100),(R Z3314 u126 126),Z552⟩,⟨Z804,(R u100 Z2254 100),Z3708,Z804⟩,⟨(R u7 Z1146 7),(R (R u50 Z2567 50) u58 58),Z3956,(R u7 Z1146 7)⟩⟩,⟨⟨Z334,Z1560,(R u57 Z2927 57),Z334⟩,⟨Z599,(R u37 Z1906 37),Z3384,Z599⟩,⟨Z930,(R u42 Z2342 42),Z3763,Z930⟩,⟨Z1196,(R u124 Z2678 124),(R (R Z4030 u26 26) u90 90),Z1196⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z1590,(R u57 Z3116 57),(R (R Z436 u89 89) u105 105)⟩,⟨(R u7 Z722 7),(R (R Z2034 u36 36) u39 39),Z3515,(R u7 Z722 7)⟩,⟨Z971,Z2411,Z3827,Z971⟩,⟨Z1224,(R u62 (R u50 Z2758 50) 62),Z1224,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2839,(R u65 Z69 65)⟩,⟨Z525,(R Z1653 u92 92),(R (R Z3258 u123 123) u125 125),Z525⟩,⟨Z777,Z2205,Z3644,Z777⟩,⟨Z1104,Z2481,Z3881,Z1104⟩⟩,⟨⟨(R Z269 u5 5),Z1528,(R Z2885 u64 64),(R Z269 u5 5)⟩,⟨Z568,(R u100 Z1865 100),Z3322,Z568⟩,⟨(R u65 Z849 65),(R u124 Z2259 124),Z3716,(R u65 Z849 65)⟩,⟨(R u71 Z1163 71),Z2618,Z3963,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z361 71),Z1568,(R u57 Z3011 57),(R u71 Z361 71)⟩,⟨(R Z647 u69 69),(R u37 Z1911 37),Z3390,(R Z647 u69 69)⟩,⟨Z947,Z2370,Z3778,Z947⟩,⟨Z1202,(R u124 Z2682 124),Z4045,Z1202⟩⟩,⟨⟨(R u42 Z455 42),Z1595,(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64),(R u42 Z455 42)⟩,⟨(R u71 Z740 71),(R u100 Z2054 100),Z3572,(R u71 Z740 71)⟩,⟨Z995,Z2420,Z3833,Z995⟩,⟨Z1228,(R u62 Z2768 62),Z1228,Z1228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z1253 57),(R (R Z2800 u114 114) u126 126),(R u65 Z22 65)⟩,⟨(R (R Z491 u90 90) u106 106),Z1606,Z3230,(R (R Z491 u90 90) u106 106)⟩,⟨(R u71 Z749 71),(R u57 (R u42 Z2070 42) 57),Z3583,(R u71 Z749 71)⟩,⟨(R Z1020 u92 92),Z2440,Z3861,(R Z1020 u92 92)⟩⟩,⟨⟨(R (R Z163 u3 3) u36 36),Z1400,(R Z2855 u103 103),(R (R Z163 u3 3) u36 36)⟩,⟨Z535,Z1712,(R u124 Z3296 124),Z535⟩,⟨Z791,(R Z2221 u123 123),Z3665,Z791⟩,⟨Z1126,(R u57 (R u50 Z2490 50) 57),Z3886,Z1126⟩⟩,⟨⟨Z293,Z1553,(R u57 Z2919 57),Z293⟩,⟨Z573,(R u100 Z1870 100),Z3333,Z573⟩,⟨(R u50 Z880 50),(R u101 Z2304 101),Z3754,(R u50 Z880 50)⟩,⟨(R u71 Z1172 71),(R (R Z2644 u113 113) u123 123),(R (R Z3999 u26 26) u90 90),(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z369 71),Z1582,(R u124 (R u122 Z3089 122) 124),(R u71 Z369 71)⟩,⟨Z685,(R u101 Z1937 101),Z3433,Z685⟩,⟨Z956,Z2388,Z3789,Z956⟩,⟨Z1213,(R u124 (R u100 Z2693 100) 124),Z1213,Z1213⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1363,Z2808,(R u1 Z36 1)⟩,⟨Z500,Z1623,(R Z3234 u64 64),Z500⟩,⟨Z768,(R (R u42 Z2142 42) u58 58),Z3614,Z768⟩,⟨Z1051,Z2453,Z3874,Z1051⟩⟩,⟨⟨Z181,Z1447,Z2859,Z181⟩,⟨Z546,Z1765,(R u124 Z3307 124),Z546⟩,⟨Z799,(R u42 Z2227 42),Z3690,Z799⟩,⟨(R u7 Z1137 7),(R (R u50 Z2563 50) u58 58),Z3952,(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z321 71),Z1557,(R u57 Z2924 57),(R u71 Z321 71)⟩,⟨(R Z596 u92 92),(R u101 Z1901 101),Z3372,(R Z596 u92 92)⟩,⟨Z917,(R u62 Z2332 62),Z3759,Z917⟩,⟨Z1182,(R u50 Z2651 50),(R (R Z4026 u26 26) u90 90),Z1182⟩⟩,⟨⟨(R u65 Z415 65),Z1586,(R u62 (R u57 Z3110 57) 62),(R u65 Z415 65)⟩,⟨Z704,Z2025,Z3458,Z704⟩,⟨(R Z968 u67 67),Z2401,Z3820,(R Z968 u67 67)⟩,⟨Z1221,(R (R Z2748 u113 113) u125 125),Z1221,Z1221⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1367,(R Z2832 u39 39),(R u65 Z63 65)⟩,⟨(R Z519 u3 3),(R Z1631 u64 64),Z3246,(R Z519 u3 3)⟩,⟨Z774,Z2191,Z3618,Z774⟩,⟨Z1076,Z2466,Z3878,Z1076⟩⟩,⟨⟨(R u100 Z185 100),(R Z1497 u125 125),(R Z2880 u64 64),(R u100 Z185 100)⟩,⟨Z557,(R (R (R Z1817 u67 67) u97 97) u103 103),Z3318,Z557⟩,⟨Z808,(R u124 Z2255 124),Z3710,Z808⟩,⟨(R u7 Z1148 7),Z2594,Z3959,(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 Z340 7),Z1562,(R u57 Z2928 57),(R u7 Z340 7)⟩,⟨Z628,(R u37 Z1907 37),Z3385,Z628⟩,⟨(R Z938 u3 3),(R u62 Z2345 62),Z3764,(R Z938 u3 3)⟩,⟨Z1197,(R u100 Z2679 100),(R (R Z4033 u26 26) u90 90),Z1197⟩⟩,⟨⟨Z440,Z1591,(R u57 Z3118 57),Z440⟩,⟨(R u7 Z725 7),(R u100 Z2048 100),Z3528,(R u7 Z725 7)⟩,⟨Z976,Z2414,Z3828,Z976⟩,⟨Z1225,(R u62 (R u50 Z2764 50) 62),Z1225,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2841,(R u65 Z70 65)⟩,⟨Z526,(R Z1654 u92 92),(R (R Z3259 u123 123) u125 125),Z526⟩,⟨Z778,Z2214,Z3645,Z778⟩,⟨Z1115,Z2482,Z3882,Z1115⟩⟩,⟨⟨(R Z270 u5 5),Z1529,Z2887,(R Z270 u5 5)⟩,⟨Z569,(R u100 Z1866 100),Z3323,Z569⟩,⟨(R (R Z859 u89 89) u113 113),(R u124 (R u100 Z2266 100) 124),Z3718,(R (R Z859 u89 89) u113 113)⟩,⟨(R u71 Z1165 71),Z2620,(R (R Z3981 u26 26) u90 90),(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z364 71),Z1569,(R u57 Z3012 57),(R u71 Z364 71)⟩,⟨Z652,(R u37 Z1912 37),Z3413,Z652⟩,⟨Z948,(R (R Z2380 u106 106) u126 126),Z3780,Z948⟩,⟨Z1205,(R u100 Z2683 100),Z4071,Z1205⟩⟩,⟨⟨(R Z461 u26 26),Z1597,(R u62 (R (R Z3183 u30 30) u58 58) 62),(R Z461 u26 26)⟩,⟨(R u71 Z742 71),(R u100 Z2055 100),Z3574,(R u71 Z742 71)⟩,⟨Z996,Z2427,Z3835,Z996⟩,⟨Z1233,(R u62 (R u50 Z2770 50) 62),Z1233,Z1233⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1341,(R (R Z2804 u114 114) u126 126),(R u65 Z31 65)⟩,⟨Z493,Z1611,Z3231,Z493⟩,⟨(R u71 Z751 71),(R u57 (R u42 Z2074 42) 57),Z3585,(R u71 Z751 71)⟩,⟨(R Z1021 u92 92),Z2442,Z3866,(R Z1021 u92 92)⟩⟩,⟨⟨(R (R Z164 u3 3) u36 36),Z1402,(R Z2856 u103 103),(R (R Z164 u3 3) u36 36)⟩,⟨Z538,(R u50 (R u42 Z1729 42) 50),(R u124 Z3297 124),Z538⟩,⟨Z795,(R (R Z2222 u105 105) u123 123),Z3666,Z795⟩,⟨Z1127,(R u57 (R u50 Z2493 50) 57),(R (R Z3942 u26 26) u90 90),Z1127⟩⟩,⟨⟨(R u7 Z305 7),Z1554,(R u57 Z2921 57),(R u7 Z305 7)⟩,⟨Z574,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3339,Z574⟩,⟨Z891,(R u101 Z2311 101),Z3756,Z891⟩,⟨(R u71 Z1174 71),(R (R Z2646 u113 113) u123 123),(R (R Z4017 u26 26) u90 90),(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z370 71),Z1583,(R u124 (R u122 Z3090 122) 124),(R u71 Z370 71)⟩,⟨Z700,(R u101 Z1939 101),Z3434,Z700⟩,⟨Z958,Z2389,Z3791,Z958⟩,⟨Z1215,Z2722,Z1215,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1364,Z2811,(R u1 Z38 1)⟩,⟨Z503,(R (R Z1628 u30 30) u64 64),(R Z3235 u64 64),Z503⟩,⟨Z770,(R (R u42 Z2143 42) u58 58),Z3615,Z770⟩,⟨Z1054,(R Z2456 u64 64),Z3875,Z1054⟩⟩,⟨⟨(R u100 Z182 100),(R Z1494 u89 89),Z2863,(R u100 Z182 100)⟩,⟨Z547,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),(R u124 Z3308 124),Z547⟩,⟨Z801,Z2230,Z3696,Z801⟩,⟨(R u7 Z1139 7),(R (R u50 Z2565 50) u58 58),Z3953,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z330 71),Z1558,(R u57 Z2925 57),(R u71 Z330 71)⟩,⟨(R Z597 u92 92),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3373,(R Z597 u92 92)⟩,⟨Z922,(R u62 (R u42 Z2335 42) 62),Z3760,Z922⟩,⟨Z1191,Z2654,(R (R Z4027 u26 26) u90 90),Z1191⟩⟩,⟨⟨(R u65 Z418 65),Z1588,(R u62 (R u57 Z3111 57) 62),(R u65 Z418 65)⟩,⟨(R u7 Z713 7),Z2031,Z3501,(R u7 Z713 7)⟩,⟨(R Z969 u67 67),(R Z2406 u39 39),Z3823,(R Z969 u67 67)⟩,⟨Z1222,Z2753,Z1222,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1384,Z2834,(R u65 Z64 65)⟩,⟨Z522,(R (R Z1632 u30 30) u64 64),Z3247,Z522⟩,⟨Z775,Z2193,Z3619,Z775⟩,⟨(R Z1098 u30 30),Z2468,Z3879,(R Z1098 u30 30)⟩⟩,⟨⟨(R u100 Z186 100),(R (R Z1498 u89 89) u125 125),(R Z2881 u64 64),(R u100 Z186 100)⟩,⟨Z558,(R u100 Z1853 100),Z3319,Z558⟩,⟨(R u1 Z814 1),(R u124 (R u100 Z2257 100) 124),Z3713,(R u1 Z814 1)⟩,⟨(R u7 Z1149 7),Z2615,Z3960,(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 Z343 7),Z1563,(R (R u57 Z2929 57) u58 58),(R u7 Z343 7)⟩,⟨Z631,(R u37 Z1908 37),Z3386,Z631⟩,⟨(R Z943 u3 3),(R u62 (R u42 Z2346 42) 62),Z3775,(R Z943 u3 3)⟩,⟨Z1199,Z2680,Z4035,Z1199⟩⟩,⟨⟨(R u42 Z444 42),Z1592,(R (R u62 (R Z3179 u58 58) 62) u64 64),(R u42 Z444 42)⟩,⟨(R u71 Z736 71),Z2052,Z3534,(R u71 Z736 71)⟩,⟨Z982,Z2415,Z3829,Z982⟩,⟨Z1226,(R u50 Z2766 50),Z1226,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2843,(R u65 Z71 65)⟩,⟨Z529,(R Z1655 u92 92),(R (R Z3260 u123 123) u125 125),Z529⟩,⟨Z787,(R (R Z2217 u105 105) u123 123),Z3647,Z787⟩,⟨Z1121,Z2483,Z3883,Z1121⟩⟩,⟨⟨Z287,Z1534,Z2908,Z287⟩,⟨Z570,(R u100 Z1867 100),Z3324,Z570⟩,⟨Z864,(R u100 Z2267 100),Z3719,Z864⟩,⟨(R u71 Z1167 71),Z2639,Z3991,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z365 71),Z1579,(R u57 Z3013 57),(R u71 Z365 71)⟩,⟨(R Z675 u30 30),(R u37 Z1915 37),Z3417,(R Z675 u30 30)⟩,⟨Z950,Z2382,Z3784,Z950⟩,⟨Z1209,(R u124 (R u100 Z2690 100) 124),Z4072,Z1209⟩⟩,⟨⟨Z467,Z1598,(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),Z467⟩,⟨(R u71 Z745 71),(R u100 Z2056 100),Z3575,(R u71 Z745 71)⟩,⟨Z999,(R Z2430 u103 103),Z3837,Z999⟩,⟨(R u57 Z1248 57),(R u62 (R u50 Z2771 50) 62),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
