import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s1809569 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 132503030833297) (lf 62129454227497) (lf 141839281831940)) (node (lf 99516339626131) (lf 864796144030826654) (lf 1693419988264484952) (lf 99516339626131)) (node (lf 12819112095) (lf 5839167571) (lf 3547567) (lf 12819112095)) (node (lf 127005875314855) (lf 1810525) (lf 117658213859356) (lf 127005875314855))) (node (node (lf 22541666164741) (lf 1387141674136010772) (lf 132506789388489) (lf 22541666164741)) (node (lf 10256777031044749778962) (lf 55531042021381) (lf 3195139) (lf 10256777031044749778962)) (node (lf 106113677893785) (lf 103367511432038939215151174) (lf 3391829) (lf 106113677893785)) (node (lf 1044931881915957384) (lf 15034212510) (lf 1474612) (lf 1044931881915957384))) (node (node (lf 1433745) (lf 12752183446) (lf 7584194605) (lf 1433745)) (node (lf 10330573015638421454856) (lf 15436677319) (lf 3293455) (lf 10330573015638421454856)) (node (lf 55528088969251) (lf 66526426882073) (lf 3457381) (lf 55528088969251)) (node (lf 8707709976289488437388) (lf 1876069) (lf 125357748158536) (lf 8707709976289488437388))) (node (node (lf 1220629) (lf 12685058221) (lf 1085498367650955440) (lf 1220629)) (node (lf 85837127663781805736280076) (lf 1810641) (lf 3522857) (lf 85837127663781805736280076)) (node (lf 125905692598437) (lf 136903762043081) (lf 3539321) (lf 125905692598437)) (node (lf 35737416605737) (lf 1892455) (lf 131956428636256) (lf 35737416605737)))) (node (node (node (lf 1089541) (lf 132504104607889) (lf 66528037642281) (lf 1089541)) (node (lf 99516071190661) (lf 4362592305) (lf 16712007896) (lf 99516071190661)) (node (lf 1318945) (lf 51132995510293) (lf 3227975) (lf 1318945)) (node (lf 1035923583082487970) (lf 6510321749) (lf 105564391079976) (lf 1035923583082487970))) (node (node (lf 92918464454789) (lf 12148048020) (lf 136905372803273) (lf 92918464454789)) (node (lf 118208171548823) (lf 15369576645) (lf 3326211) (lf 118208171548823)) (node (lf 123708011454621) (lf 999917878962077846) (lf 3539285) (lf 123708011454621)) (node (lf 11611234467) (lf 123710025212121) (lf 109964048269376) (lf 11611234467))) (node (node (lf 5435957261) (lf 104466222497946) (lf 16175177901) (lf 5435957261)) (node (lf 720660063086346376) (lf 57729259970569) (lf 3375385) (lf 720660063086346376)) (node (lf 29139809902597) (lf 48933972287513) (lf 3457383) (lf 29139809902597)) (node (lf 7449468967) (lf 13134568226422340206628) (lf 117661971955796) (lf 7449468967))) (node (node (lf 46731190509587) (lf 106115557138589) (lf 974899) (lf 46731190509587)) (node (lf 121506840682645) (lf 1613965) (lf 3391797) (lf 121506840682645)) (node (lf 99517413499013) (lf 136904298930389) (lf 3416479) (lf 99517413499013)) (node (lf 62126769446953) (lf 130857454854342) (lf 1867876) (lf 62126769446953)))) (node (node (node (lf 2483200005) (lf 3557187619) (lf 136904835916005) (lf 2483200005)) (node (lf 117110136283269) (lf 106115624304816) (lf 991345) (lf 117110136283269)) (node (lf 35736342732825) (lf 12544200349672429617172) (lf 3457353) (lf 35736342732825)) (node (lf 10920940888539839889416) (lf 15101305045) (lf 131952670539816) (lf 10920940888539839889416))) (node (node (lf 110512261243017) (lf 11437260579116744491030) (lf 9150666052579048063176) (lf 110512261243017)) (node (lf 963857191877664914) (lf 1026937276696404100) (lf 3482023) (lf 963857191877664914)) (node (lf 123708011454609) (lf 53332287348821) (lf 3490135) (lf 123708011454609)) (node (lf 59927477723173) (lf 1013431976714764448) (lf 125357211287616) (lf 59927477723173))) (node (node (lf 10805715085) (lf 4362575901) (lf 132507192058031) (lf 10805715085)) (node (lf 972865490711117960) (lf 128107668971721) (lf 3522845) (lf 972865490711117960)) (node (lf 88255274414894044026257412) (lf 66526426767385) (lf 3482023) (lf 88255274414894044026257412)) (node (lf 16040468655) (lf 128108474179749) (lf 131955623329876) (lf 16040468655))) (node (node (lf 46731190542357) (lf 35738356211743) (lf 1666396739890462770) (lf 46731190542357)) (node (lf 1302559) (lf 1712209) (lf 3522869) (lf 1302559)) (node (lf 30239321546787) (lf 136904298930377) (lf 85772107743256) (lf 30239321546787)) (node (lf 132503030849709) (lf 66527500755045) (lf 2031736) (lf 132503030849709)))) (node (node (node (lf 13221568645) (lf 1387141674136125476) (lf 132506789404841) (lf 13221568645)) (node (lf 30238247673875) (lf 106115489988768) (lf 925761) (lf 30238247673875)) (node (lf 106113677910173) (lf 118761551593620) (lf 3244363) (lf 106113677910173)) (node (lf 128104447402149) (lf 123160135106716) (lf 1409068) (lf 128104447402149))) (node (node (lf 900812294652502148) (lf 11437512784544503480342) (lf 59930565189677) (lf 900812294652502148)) (node (lf 48929945346057) (lf 179227241021511) (lf 3162383) (lf 48929945346057)) (node (lf 11476967587) (lf 53332287348809) (lf 3514795) (lf 11476967587)) (node (lf 6936768500368374268044) (lf 6913040483) (lf 1572928) (lf 6936768500368374268044))) (node (node (lf 7674638256168252833928) (lf 4094009373) (lf 1974385) (lf 7674638256168252833928)) (node (lf 18143888187405) (lf 8560262142083443769480) (lf 3375401) (lf 18143888187405)) (node (lf 99517413499043) (lf 119311441764505) (lf 3408249) (lf 99517413499043)) (node (lf 8781505959783715651750) (lf 1062977070777794724) (lf 131955757547606) (lf 8781505959783715651750))) (node (node (lf 46732801187861) (lf 12953575583) (lf 7986798679) (lf 46732801187861)) (node (lf 2080595991) (lf 16175079633) (lf 3522871) (lf 2080595991)) (node (lf 30239724199971) (lf 9150593986187843240136) (lf 131951596797976) (lf 30239724199971)) (node (lf 97318390276241) (lf 66527500755017) (lf 97318390276241) (lf 97318390276241))))) (node (node (node (node (lf 1335429) (lf 106114751733905) (lf 66527500738633) (lf 1335429)) (node (lf 117110136283283) (lf 1581121) (lf 16712007896) (lf 117110136283283)) (node (lf 14966579355) (lf 6107603027) (lf 3227973) (lf 14966579355)) (node (lf 127005875298467) (lf 6241869909) (lf 131951865233436) (lf 127005875298467))) (node (node (lf 22541666230281) (lf 103366241058964) (lf 132506789388457) (lf 22541666230281)) (node (lf 10256777044239291965458) (lf 1459212463588810756) (lf 3227907) (lf 10256777044239291965458)) (node (lf 123705863938201) (lf 103367511432038939215151126) (lf 3424597) (lf 123705863938201)) (node (lf 1044931881915941000) (lf 14967029918) (lf 105565330604086) (lf 1044931881915941000))) (node (node (lf 1433759) (lf 12282282134) (lf 7315693613) (lf 1433759)) (node (lf 10330573015638421438472) (lf 15436792007) (lf 3326223) (lf 10330573015638421438472)) (node (lf 29140078370853) (lf 53332287332425) (lf 3506533) (lf 29140078370853)) (node (lf 3288719399) (lf 59930162520101) (lf 126457259802696) (lf 3288719399))) (node (node (lf 15944596496403) (lf 12685058205) (lf 1085497268139327664) (lf 15944596496403)) (node (lf 85837127663780156267462668) (lf 1941713) (lf 3440941) (lf 85837127663780156267462668)) (node (lf 99517145063557) (lf 119311441666201) (lf 3187075) (lf 99517145063557)) (node (lf 26941055115281) (lf 108203214782563847118798886) (lf 1835104) (lf 26941055115281)))) (node (node (node (lf 1409359877) (lf 7084346957107568115856) (lf 62129453998121) (lf 1409359877)) (node (lf 117110136316053) (lf 4362592289) (lf 16712007896) (lf 117110136316053)) (node (lf 18144022470681) (lf 12544200349672429731908) (lf 3342663) (lf 18144022470681)) (node (lf 1384489) (lf 53332555767837) (lf 109962437656616) (lf 1384489))) (node (node (lf 92919001391241) (lf 103366241058964) (lf 136905372803241) (lf 92919001391241)) (node (lf 118209782161559) (lf 125908377215173) (lf 3350935) (lf 118209782161559)) (node (lf 106113677861009) (lf 122060287959190) (lf 3359063) (lf 106113677861009)) (node (lf 1417261) (lf 123710025212113) (lf 116561118134336) (lf 1417261))) (node (node (lf 3288473609) (lf 1548349) (lf 15906676909) (lf 3288473609)) (node (lf 972865490711134356) (lf 99135754527523827993837576) (lf 3408153) (lf 972865490711134356)) (node (lf 55528894308389) (lf 66526426865689) (lf 3539303) (lf 55528894308389)) (node (lf 7449600047) (lf 13134550210374361710628) (lf 123159530176596) (lf 7449600047))) (node (node (lf 46732801122323) (lf 106115557073053) (lf 811091) (lf 46732801122323)) (node (lf 6936696433977169445004) (lf 1941725) (lf 3424565) (lf 6936696433977169445004)) (node (lf 125906229502117) (lf 123709622493337) (lf 3441021) (lf 125906229502117)) (node (lf 91882494649641645491191824) (lf 127558852591782) (lf 131956831289446) (lf 91882494649641645491191824)))) (node (node (node (lf 4630683653) (lf 3557187603) (lf 128108608659657) (lf 4630683653)) (node (lf 7822230218758660702340) (lf 106115624304800) (lf 991329) (lf 7822230218758660702340)) (node (lf 53328528777241) (lf 120960776315076) (lf 3490121) (lf 53328528777241)) (node (lf 10920940892388331929608) (lf 123709890928797) (lf 1376296) (lf 10920940892388331929608))) (node (node (lf 756688309946753156) (lf 11437512784544503578662) (lf 7449960547) (lf 756688309946753156)) (node (lf 1253401) (lf 1630279) (lf 3514795) (lf 1253401)) (node (lf 8265006124671624741008) (lf 48934106603593) (lf 3539287) (lf 8265006124671624741008)) (node (lf 90673421238059478307602444) (lf 1013431976714698912) (lf 126456722931776) (lf 90673421238059478307602444))) (node (node (lf 10805715081) (lf 33538661785629) (lf 16108085478) (lf 10805715081)) (node (lf 10671595675) (lf 8560262142083443769540) (lf 3178785) (lf 10671595675)) (node (lf 95119098552483) (lf 123709622509781) (lf 3359091) (lf 95119098552483)) (node (lf 12819226791) (lf 130307497435301) (lf 1736788) (lf 12819226791))) (node (node (lf 46730922074117) (lf 1432179870104141854) (lf 8121147495) (lf 46730922074117)) (node (lf 2214846487) (lf 62128917192777) (lf 3359031) (lf 2214846487)) (node (lf 30239724216359) (lf 123709622395033) (lf 105563317338136) (lf 30239724216359)) (node (lf 106114751783081) (lf 57731273498697) (lf 106114751783081) (lf 106114751783081)))) (node (node (node (lf 11074117765) (lf 1387141674136125460) (lf 136904835915977) (lf 11074117765)) (node (lf 47830433718291) (lf 1613893) (lf 794689) (lf 47830433718291)) (node (lf 123705863954589) (lf 120960574849172) (lf 3342667) (lf 123705863954589)) (node (lf 792726454291169416) (lf 1826911) (lf 105565196386356) (lf 792726454291169416))) (node (node (lf 11611119757) (lf 105015642742935) (lf 7315742765) (lf 11611119757)) (node (lf 18143619751945) (lf 179227241136199) (lf 3211535) (lf 18143619751945)) (node (lf 1351717) (lf 53332287348761) (lf 3375461) (lf 1351717)) (node (lf 8707709976289488486564) (lf 7181475939) (lf 116561655005256) (lf 8707709976289488486564))) (node (node (lf 1543675923) (lf 12953559221) (lf 7584194609) (lf 1543675923)) (node (lf 33537319477269) (lf 8560262142083443753096) (lf 3408169) (lf 33537319477269)) (node (lf 125905692565667) (lf 123709622509769) (lf 3449251) (lf 125905692565667)) (node (lf 1450033) (lf 127558718357668) (lf 1753174) (lf 1450033))) (node (node (lf 83418980732527781374738436) (lf 106115691372719) (lf 7986798647) (lf 83418980732527781374738436)) (node (lf 4228112407) (lf 132506252353737) (lf 3211583) (lf 4228112407)) (node (lf 100616656707747) (lf 8265118743802991411352) (lf 1245208) (lf 100616656707747)) (node (lf 132503030833321) (lf 66527500754985) (lf 132503030833321) (lf 132503030833321))))) (node (node (node (node (lf 1335443) (lf 132504104607913) (lf 66527500738601) (lf 1335443)) (node (lf 99516339658901) (lf 4362592317) (lf 2040040) (lf 99516339658901)) (node (lf 12819095703) (lf 5704933395) (lf 3342661) (lf 12819095703)) (node (lf 127005875364007) (lf 51133398294557) (lf 1277980) (lf 127005875364007))) (node (node (lf 40134926082057) (lf 12617949348) (lf 136904835899593) (lf 40134926082057)) (node (lf 100615582834835) (lf 1459221260487139332) (lf 3252619) (lf 100615582834835)) (node (lf 106113677893777) (lf 103367511405016791359471638) (lf 3473749) (lf 106113677893777)) (node (lf 25841543503907) (lf 1843297) (lf 131953610063926) (lf 25841543503907))) (node (node (lf 11678236816) (lf 104465886920854) (lf 16175177957) (lf 11678236816)) (node (lf 88520954929289) (lf 1646665) (lf 3178773) (lf 88520954929289)) (node (lf 24741763391493) (lf 53332287332377) (lf 3539301) (lf 24741763391493)) (node (lf 4228259887) (lf 59930430971973) (lf 131954818023496) (lf 4228259887))) (node (node (lf 46730922074131) (lf 12684992669) (lf 974947) (lf 46730922074131)) (node (lf 88521223397525) (lf 1810629) (lf 3309873) (lf 88521223397525)) (node (lf 125906229469349) (lf 136903762043033) (lf 3219847) (lf 125906229469349)) (node (lf 62125695672361) (lf 108203214755541699262988326) (lf 126459138850916) (lf 62125695672361)))) (node (node (node (lf 2483101701) (lf 8855301943827497287824) (lf 66527500509225) (lf 2483101701)) (node (lf 99516339626117) (lf 106115691421873) (lf 892989) (lf 99516339626117)) (node (lf 35736342749209) (lf 12544200349672429731860) (lf 3375433) (lf 35736342749209)) (node (lf 22542605918217) (lf 6510321693) (lf 125355600674856) (lf 22542605918217))) (node (node (lf 110511187435657) (lf 1499191) (lf 132506789159081) (lf 110511187435657)) (node (lf 118209782210711) (lf 15369674949) (lf 3416479) (lf 118209782210711)) (node (lf 123705863905425) (lf 118761685827734) (lf 3408215) (lf 123705863905425)) (node (lf 33538393350181) (lf 123709890961617) (lf 117660629778496) (lf 33538393350181))) (node (node (lf 3288604689) (lf 4362575925) (lf 1957999) (lf 3288604689)) (node (lf 972861642219094152) (lf 99135754527527676485877768) (lf 3490073) (lf 972861642219094152)) (node (lf 55528088969221) (lf 53332287234073) (lf 3244399) (lf 55528088969221)) (node (lf 11879702695) (lf 13134568224772871192612) (lf 125358553464916) (lf 11879702695))) (node (node (lf 15944596496389) (lf 1564735) (lf 811059) (lf 15944596496389)) (node (lf 8117414157133615939724) (lf 1810573) (lf 3473717) (lf 8117414157133615939724)) (node (lf 125906229436549) (lf 136903762026697) (lf 3473789) (lf 125906229436549)) (node (lf 97318524526761) (lf 1908841) (lf 1884262) (lf 97318524526761)))) (node (node (node (lf 10000343173) (lf 3691405347) (lf 136905372803303) (lf 10000343173)) (node (lf 7822230220957683957892) (lf 869299194305052832) (lf 991297) (lf 7822230220957683957892)) (node (lf 35736342700049) (lf 990910679573102740) (lf 3539273) (lf 35736342700049)) (node (lf 10920940892388331913224) (lf 15101304989) (lf 105564659515436) (lf 10920940892388331913224))) (node (node (lf 900803498022609028) (lf 11437512784544503578646) (lf 1941613) (lf 900803498022609028)) (node (lf 18143619768341) (lf 56630687899719) (lf 3547567) (lf 18143619768341)) (node (lf 87650737709102135901454371) (lf 66526426882133) (lf 3318163) (lf 87650737709102135901454371)) (node (lf 103915728511141) (lf 1013431976446263456) (lf 131954281152576) (lf 103915728511141))) (node (node (lf 11879456905) (lf 4094074925) (lf 16108085422) (lf 11879456905)) (node (lf 1286173) (lf 7969930299079227113608) (lf 3457315) (lf 1286173)) (node (lf 99517145063587) (lf 119311441764553) (lf 3252619) (lf 99517145063587)) (node (lf 16040452263) (lf 129757943210180) (lf 123159664394326) (lf 16040452263))) (node (node (lf 46732801155093) (lf 12953575607) (lf 8121147479) (lf 46732801155093)) (node (lf 4228128799) (lf 1513271053890756624) (lf 3408183) (lf 4228128799)) (node (lf 56628003282983) (lf 136904298930329) (lf 109961363914776) (lf 56628003282983)) (node (lf 132504104607919) (lf 57731273498665) (lf 132504104607919) (lf 132504104607919)))) (node (node (node (lf 11074183301) (lf 1387137825643986964) (lf 136904835915945) (lf 11074183301)) (node (lf 30238650343447) (lf 55531042054213) (lf 7584096321) (lf 30238650343447)) (node (lf 106113677910169) (lf 1761367) (lf 3178833) (lf 106113677910169)) (node (lf 1044931881915957412) (lf 1576312652513886238) (lf 125356405981236) (lf 1044931881915957412))) (node (node (lf 148437157003280) (lf 104465886920854) (lf 7584194661) (lf 148437157003280)) (node (lf 10330573015638421454868) (lf 127008023060679) (lf 3244303) (lf 10330573015638421454868)) (node (lf 24741763391523) (lf 66526426882121) (lf 3391845) (lf 24741763391523)) (node (lf 8707709976289488486540) (lf 6778806307) (lf 117661166649416) (lf 8707709976289488486540))) (node (node (lf 1812127763) (lf 12953559213) (lf 1085498367919587536) (lf 1812127763)) (node (lf 51129505521685) (lf 22146793562) (lf 3457321) (lf 51129505521685)) (node (lf 125906229436579) (lf 136904298930391) (lf 3473785) (lf 125906229436579)) (node (lf 26941189365801) (lf 129757741613220) (lf 125359358771296) (lf 26941189365801))) (node (node (lf 99516071190675) (lf 106115691372703) (lf 7986667575) (lf 99516071190675)) (node (lf 6375858207) (lf 132505178546321) (lf 3277119) (lf 6375858207)) (node (lf 100617059377319) (lf 9150562459341049888920) (lf 105563585773596) (lf 100617059377319)) (node (lf 106114751766673) (lf 57731273269289) (lf 106114751766673) (lf 106114751766673))))) (node (node (node (node (lf 10872832132) (lf 132503030800529) (lf 57731139051561) (lf 10872832132)) (node (lf 117108525703317) (lf 35738356162593) (lf 2040024) (lf 117108525703317)) (node (lf 14966579351) (lf 1744981) (lf 3211591) (lf 14966579351)) (node (lf 819750800968704162) (lf 6241869853) (lf 98967321215016) (lf 819750800968704162))) (node (node (lf 9740205143287027277828) (lf 12617949332) (lf 136904835899561) (lf 9740205143287027277828)) (node (lf 100615985504407) (lf 14295834821) (lf 3260675) (lf 100615985504407)) (node (lf 123705863938193) (lf 122060287959238) (lf 3490133) (lf 123705863938193)) (node (lf 11745468587) (lf 53332690051105) (lf 1490998) (lf 11745468587))) (node (node (lf 1187857) (lf 1564827) (lf 132507057823917) (lf 1187857)) (node (lf 119307817394327) (lf 40136939708425) (lf 3277079) (lf 119307817394327)) (node (lf 55528357437477) (lf 66526426865737) (lf 3359079) (lf 55528357437477)) (node (lf 7449485359) (lf 13134568226422340206660) (lf 1638472) (lf 7449485359))) (node (node (lf 29139004465171) (lf 106115557138605) (lf 974931) (lf 29139004465171)) (node (lf 121506840682651) (lf 1941701) (lf 3375413) (lf 121506840682651)) (node (lf 125905424130181) (lf 123709622493385) (lf 3391869) (lf 125905424130181)) (node (lf 35737416572945) (lf 108203214782563847118569510) (lf 131956697071716) (lf 35737416572945)))) (node (node (node (lf 4630585349) (lf 3691421747) (lf 132506789404901) (lf 4630585349)) (node (lf 117110136348821) (lf 869299194305052832) (lf 208914457788476) (lf 117110136348821)) (node (lf 18143888220177) (lf 12544182333624451366932) (lf 3408201) (lf 18143888220177)) (node (lf 10920940892388331929636) (lf 6241820701) (lf 126455112319016) (lf 10920940892388331929636))) (node (node (lf 110512261177481) (lf 34638307581975) (lf 136904835670185) (lf 110512261177481)) (node (lf 819742003801809042) (lf 125908377182341) (lf 3449251) (lf 819742003801809042)) (node (lf 123708011454617) (lf 1777753) (lf 3473751) (lf 123708011454617)) (node (lf 59927477755949) (lf 123709622460577) (lf 123158187999296) (lf 59927477755949))) (node (node (lf 5436219409) (lf 4362575917) (lf 1648379043718709294) (lf 5436219409)) (node (lf 972865490711134344) (lf 99135754527527676485861384) (lf 3522841) (lf 972865490711134344)) (node (lf 55528894341157) (lf 66526963769369) (lf 3285391) (lf 55528894341157)) (node (lf 12819243183) (lf 13134568226422339960868) (lf 126458065109076) (lf 12819243183))) (node (node (lf 29139004497941) (lf 35738356211759) (lf 679987) (lf 29139004497941)) (node (lf 8117414157133615890572) (lf 1062970472298741900) (lf 3506485) (lf 8117414157133615890572)) (node (lf 1368103) (lf 136903762026649) (lf 3383707) (lf 1368103)) (node (lf 106114751783085) (lf 62129454243941) (lf 1966192) (lf 106114751783085)))) (node (node (node (lf 11074084997) (lf 3691405331) (lf 132506789404873) (lf 11074084997)) (node (lf 1237015) (lf 106115624206496) (lf 925793) (lf 1237015)) (node (lf 87046201075363972919820304) (lf 120960776315028) (lf 3195211) (lf 87046201075363972919820304)) (node (lf 97318121824421) (lf 14832803997) (lf 131952938975276) (lf 97318121824421))) (node (node (lf 900812294115631236) (lf 11437512780695877238806) (lf 7315742821) (lf 900812294115631236)) (node (lf 13745439023113) (lf 179226167279687) (lf 3227913) (lf 13745439023113)) (node (lf 11208532131) (lf 48934106603545) (lf 3342687) (lf 11208532131)) (node (lf 97318390243469) (lf 1013430876934635680) (lf 136352327729216) (lf 97318390243469))) (node (node (lf 11879587985) (lf 4094074909) (lf 16040902830) (lf 11879587985)) (node (lf 18143888236565) (lf 8560262138234951729288) (lf 3178789) (lf 18143888236565)) (node (lf 125905424130211) (lf 136903762043093) (lf 3375481) (lf 125905424130211)) (node (lf 16040583343) (lf 129757943210148) (lf 125358687682646) (lf 16040583343))) (node (node (lf 29139004465157) (lf 12953575599) (lf 8121147447) (lf 29139004465157)) (node (lf 6375612447) (lf 15101206729) (lf 3473719) (lf 6375612447)) (node (lf 56628540153895) (lf 136903761928345) (lf 125354526933016) (lf 56628540153895)) (node (lf 106114751766697) (lf 62129454243881) (lf 106114751766697) (lf 106114751766697)))) (node (node (node (lf 1122313) (lf 11363464594523139899412) (lf 136905372803301) (lf 1122313)) (node (lf 47832447000599) (lf 46734143692805) (lf 3162371) (lf 47832447000599)) (node (lf 123708011454623) (lf 48934106488855) (lf 3375445) (lf 123708011454623)) (node (lf 1044928033423917192) (lf 123710025162911) (lf 131953475846196) (lf 1044928033423917192))) (node (node (lf 1302673) (lf 12752183462) (lf 62129722662957) (lf 1302673)) (node (lf 10330573011789929414664) (lf 14362935495) (lf 3260687) (lf 10330573011789929414664)) (node (lf 29139809902627) (lf 48934106505241) (lf 3424613) (lf 29139809902627)) (node (lf 8707709974640019669132) (lf 6913024035) (lf 123158724870216) (lf 8707709974640019669132))) (node (node (lf 10134659219) (lf 12953559197) (lf 1085498367919390896) (lf 10134659219)) (node (lf 85837127663781805736280084) (lf 1712325) (lf 3506473) (lf 85837127663781805736280084)) (node (lf 99517413531813) (lf 123709622509721) (lf 3506553) (lf 99517413531813)) (node (lf 35737416622121) (lf 1062977070777794724) (lf 126458870415456) (lf 35737416622121))) (node (node (lf 117108257235091) (lf 12819292319) (lf 2039929) (lf 117108257235091)) (node (lf 10805829783) (lf 132506252353681) (lf 3350935) (lf 10805829783)) (node (lf 127005338443943) (lf 6376104027) (lf 109961632350236) (lf 127005338443943)) (node (lf 132504104607917) (lf 62129454227529) (lf 132504104607917) (lf 132504104607917))))))
set_option maxRecDepth 524288 in
private def p1809569 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x108431685e28de313740c744418d0e137410e43d982c20f62164c2c90e1e11042dc46cf86020c32347c02b0cbf1c2c120823f014e197a220c6f10702124c2f1857b0b8e1a3c2c9812f040a0a5c32a82ff05da1102347c3470926178c09782550286103434787070902083c2ac85a70ad209d4367829300f2097c2c2468f8926178c097847508ee0cac2ed85a700c21a3c05580ca8de309541c084930bc615ec097837305f60ed438186f10e211c0e12a83ed085a10842f487030e091bc609782050cde164c1cf81070286176c0658301066a018437882208e2709d414b471185d6118a04ac01d01291c3e24885ee8e1b041402242e185ca0b84169470b84fa09ec022470981561982383c40d068e1a02382c4430dae12bc10c4703829e050c2c64701841e188a324c2030c911b6e05580ce888300ac02c43ad86020c921d5c42107a90b2624985b90592178a195c46908ce1bca164c075069609541c0844109d213ac27785690ab614e42ac856b0a4e0c3423383010902123c24883ed086a17bc2ed82c907560e7c38042c986960e0403a84ef0a72149c18683010bb613a42b4855908ce12041f6831109961b6c2e3840d0592164c05f8205012e118c1d6832a8db70bec27485690ab20d2c03a84ef0a72149c186846709020fb41ad86da8e0319bc231444184aa0e0410d822108d211bc0a18669061a10d422085210ad2156424083ed0bde0be423182050b251b6e1da810900ea13a427785690a72132c29386db0622007c37fc29b05b51bf60a981a9037100be103802f0341127e2b1849f0001140e2aa85028df709b411946f9812e0c9237bc099017d12de2aa84b68deb107424246f384361bc62a9830c8a3709342dc42dd8a360b72377c4930bc51bb624a85b88dd703fc08082408dd3111c1ef46e78936178a372c3b907ea1a1c35a83c88dc712642f746e18186189c10d46df841e08da327c2430482074c32746dd84d2088a36dc07501851b6609485e28daf11b4247854107911b56214837109151b4e04e80990949195e0a586568da305bc12146b3853a1aca367c4e90a420874366c46f06191b2e22583dc8c9710742f644dd8c961372334c48f0cd20c3231dc35d090d18c612d863082f705ec31d46c9813e11f411a46c781a609222b6c1fd03de01122a0c56d0a811b1609d8147029616642d084cf84ce089225ac4b5099d12ee25d803c8d87189c06146818d021202360c3b705be0c4a35fc41b09051af601d81be8cb3196426e44b189621372307c60f09011aee0c0823e8d47103c1eb453d80e21a8a256c53d095a1564240846508ce0f2c329830e8d7311dc2d345198a320b7229ec5210a7a1aaa312c6250a411ade1e786b58c8e136a359c3b9078d0e9e1d380bc8d630a741ff83ce8d5f007c0ca46ad87161a9a355c3cb08d60c3a353c3430d4d1aa624e85ee8c8b0a7432246a7853a0c42352c365090d1a8e089869e8d430d2434fc02501851a7623985ec8d3702ac120469980ea0c3a34bc473068e1a561fc8480818b03140cd469382f608fa348c1450329133629c84cc895f13ac257856b091d1a3e1af83650bc61a3624985f087b70f5c17383da85e7102c17982cc8d1702ac121468988f605dc119468787ea05dc0c7468582ee0ff40c84683883e1212340c5f7043119fe03a82208a5715bc295467d84aa086233dc12b04060a5a33cc25b044913f625f854f09f9131602b804480f7000403d849f0ac6131233bc44508c511561f483eb03aa115233ac32705560c4c1d582d28ce7029c0224671888a0f52337c20903ea0112336c3b9079119ae03a8349043611bc18746698ad6148e2ad85228ccf069c06980448cab09dc32a41ed83da0112332c4290905198e1138225010217d217bc2f7076d068e0d081370345198613a82408cbf05f4022465d8aa60c3a32dc37709151966258855c8adb15442b64657841e087232ac2790089194e2a085510a4908f60be823c8ca3073c327c101008908f613d823c8c9b07cc0be81a08c9712c427644d1896a13422fcc5f90a7919260f980448c8f15a429e44e382aa08920d9c4430366138c1e742d785b20b7c16b464586020c3a316c44703fe0bec2314597844a089c03e862c8b2b0e3c247453f80fa089a0fdc53f03ee07ec2da453f8b2a08142cb4425884a1222271c4e30ab614fa321c5b1025e1772320c411090518fe30584d88c7b0d5c24344f389e615bc2644517807a0b7425d85650a2d18ee11f8243020a02c231cc41f090518de20884848c6b0dbc24446338106089a27cc4b509f118c61128227010617d22a3c54707c518be30685568c5b05740b680068c5705dc1f14629896a13c2313c4e90c4b15a42654553896613ba238c55308e1130e23d83e308da08da255c03d0956130a311c1430431188608f81310089187e21a848e8c3b13c424084b50ac1186e223816b07ad18660ed84628c2f111c1eb461582960862259c4b30a4d159e2b485668c270dbc243461182b2001a307c60b0aad18362b785468c1715bc279460988561212252c001007a12842b284ba8947000425284a28c0f0f24302c4ed0c0715442a04601841e086a2ffc5690a4117f600082dd0946155428c45fb895e13aa2fcc5690ab117de2ac81278ad213a208dc127023601122fac15502c6001a20cc419030206822f9c2ab0625) (q (ReplayFast.packedGroup 6 0x17e4240435987761392101c20303e61c2c0228245814e0912196c0ab06b20cb23ccc18f0cb3196424045f98bf20f220e3c1c703860f8a3cbc0670435186e207861a81d304940744795840a06723bec68902ee11b41f147758c5e0f9a3afc567091d14ce1ab84888a5f05cc0b884a4867f11ec04f833f056a14bc192846f08d608dc3ba83e48a5f11ec299852f09f2130411b846d07c900661b882fb05a60b6400c803300a60154388875e87430d5c3be832d020e0e8221bc437028217f23c9c47b013e0ad41d64791832618fc11c478f817e1e360328073094108be25a84e1045e03023c5c27104de13e42708191032605340a081e70da612ec3b682368f1310ac24542c788f605dc34282c707c91e1e26085248d871b0c110478586da1992293c527043119b621e814b0cd90c9e09281190e160c9a213c4270909197614e865c864f15b414840af865a0c9c083805f015d1cee04b832888bb01d439d41d1883e0f5416f846308ba074422b453d829614f21a2c20f00ea0d1438d4615841e185235fc36d0d7d1e0e0928203053114e603a85388ca7194c185478189ba1c8232ec0750cb91dfe1b4848689930c8c26480bc8143044c05e4001846e08cc00080fb098e02823bec357064d1dee2508507056d1a9e14e84070d4e194c1e747798906105421482c08eef057c39fc261044919ae09385ff0cd519760a5873f08da11ac32e821c8e7f052c39f4775898213da3b9c39105f20eda3b8c31905ca0c5a3b7c02100da030a3abc70b047e09040c28672887310e43ab476d842a085c250476b83fe1da613582948ecf078c369476583fe099c14c476388861cc20c3c3eb07d207540c3476186ba120a312c30f0c4a02fa3afc2fb06e20eda3aec07102221a823adc4bd0a491b3e19b86ce8eb3178c2e385db05f60d6c1db475787761cc20e4c1c9038e063a355c3bb078d139628c83bd094508be1178192854305ac26741eb8c8e17fc150814d0d5500f601e84e503d51d5602680c28ea70c0c185475186a216ea3a1c2990e860a4a3a7c74f09461a4601086908e9f04f40b8818e8e9b08cc36382348e97045425342ef80760bba3a4c1e303291d1e17c83b28e8b008c08780c2801b063c006819289a70efc1f2437f86060dfc186411789a6045a3a1c27d0cdd0eae1b8842485530aa41d547418552104c1ea420d808600fc106473f879615142a186290966087423786988e7b0a64149827d0ad91c8e1a487228e7719fc31386a08e730be4231473389ba065229ec3b907ea0f221c5c07107161ccc29e473785960f2c39ac6470a1d1cce26585ff0d4d1cbe27084b50e5d1cc60a383c88e5f06540c9813b02de08a412180610e5b025c05f4105847e090c08280b180be02c2264c52b09910f5e20883d68e57129c28082b8874f11ec0bb83f50e510d1604f8301068a139c277852b099a12cc1d3472987720f92393c16f03210e9e27f83a706191c961b084248e47101c14e86aa8e43009420581948e3f00840c8471d860a0c32040c08d0102001a38dc07504351ac621f86b08e33106c1b084828e2f05641124715800e1c1e04082268c43101c3104705882a1212179c025069a0bca363c17302e21b4a328c29f06211596369817303ba064a2b1c171027a06422aac41107b5154620a84828a9f051c0ca4549895614da290c27504ba0a3c290856c8a73083c284821b024e13d229ac57b06a2171a108c2110426128a298c53105da06f4174831a8a630bac173831a8a271a740c1800684ff034c13f8248805300a402c41ef84ba07bc0fe86550d8e0112284c20f046913fe23e8650895313fc254403d8a6a00f2000c54f000114062aa85088943159425044b98ac612e2270c50109c1144629c853089ab14e428941358aa204d2260c5510a9112f62a88510826b135409a403d898200f225cc4b90079129e25e803c8003129c00044a98952000229ec3430a7919d61ad86748ca30cdc32846c187221b02017c42d005d1c0e1f8866c8d9b0ee41f146518602027c19144bf897e00f2250c4a10001188614e82ca8adf05dc0c84569812e0cb22aec55d0c060f3a02bc0570ca1149e23683c888e3103424042c98ade11c2100c20103e20112073c2c901ce16621ccc20303e60a4c074c1190089039e07480e7073216e2056c0ad04810e661cc81ff0e1d1486053824087330c1c13a839889e315842ac85010ad213c429084eb8d9a086a1ccc39904ba0a5431081a705db0bac17681bc81cf0e5424885b901d2039c0ff84930bc113a60a585e681cf0c1c135827501ce0a3a1ecc29b0dd103a616480e90b310f16201848081d31bbc2758491072a169c2f785c707020d1c10784770b0a095c03c83c5043617a427484ef088e15a429c85590a4e120418883ed081a0a6c1ec859281cf049407480e689a700f425c856309a518b622383d889fb09cc27e803c897f153c25f40e7873209ac31680e7023201140d382488c5b0bac3164667841e1a22316c39905da03ac33381bc8ab701e42c2454784ba0a52275c5a70592166424985b90e1e178c31684770bd20bec0ff871107da0bec0ff820f0e2210b420b85930bda052c0bb83b9072a161412b84490432117c273844d0ade151a1e2c25700f2083c23b821b09d213ac27785690ab614e42ac856b0a4e120418883c5091d18b624884930bde) (ReplayFast.packedGroup 6 0xbb41ae849905cd0bb614185af0bc10bae17685bf06ba0baa0f4c48507da093420e84150c6e07a420d8415093217121d0c5cb03521772171c3570efe0b8a1ccc5e30bda0d741aa41e98b2617bc2f4802503d2052c0dc439781f603021b6c3550bd90bce2d3847d0bb611ec2f683a508ca0e841ab8533056619041f684150bd217bc0a5843d05e61cd41e4435588f2176a190c5cf08f21722176c36106e20b8a0d4c34903510bae2e184790b790b9e2f584790bb10b8e2ef84790ba90a3e2eb84790bc905860b0861684ff0ab41ea426584aa1662124c3490e36154c0d44247817e030c079804d0079088e1aa85f2841b052c232843d079215142708727006907e623284690296100421e8607043907be2a9871a839f107c3b041bf8d6a0f2a0dec41705f60b4a0dcc46909ba06520d4c29d0d31058e20e86348203058c080415b813e14e20a9c2b506410486090828e80ef01dc11041018112088a075c0850db90396052824281a7050c1104027804e12dc253409382ee08c2047c08f0f59021e1a3829d0aba120202dc14b0321016602d823680af085c04c82368073097c3c18655073100161b8835d057d000e1328717000615cc2d0400384ca06a401d800304fe03940018453089609d404340038072099400181a90076056c002805703de1bf40de81b905da10d422482e302760564229808704da1954092805901de0184049802d0b4e164c1f780d30b3a1794107821d0472139a069c5a10cae139c276860b0c06199c1e785cf053a170a043c1a904ca00ec0f781b9026e1eaa02bc265035200ec04380eb0202015c0e7815303f206fc069836c839f021c2c941018dfa164a075c08704ca06a401d824901a60b9a043c1a904ca0e5c07580870492034c10085ee81d70e5c13281a9007606f422486e30b69021e1cb818b04ca06a401d815b03b6015c08080eb037e10d4175844901de179c2f585a5010a021c37240eb80ae076c13281a90076056c09d8159048e03b4075839500c2178c24d859b0b6216cc2d1820f0881040602b81db04da0e5c01c8265000606a401d815b000a073c0df813b02b2024c08080eb01a608020e7c18b089208340e741018bd616942f381010b3d08e630586670b4d08c611c8469046115ce2c38573007200ec0d482650d0a0804069824900ae03b438285890b6e039c2d54589892a17c22c3c5ef072e15ce2b981a904ca00ec0f782ed01da091c147457384ca06a40f7803b0d0a04a4274c4e90bdd14c631380bc89d3125c2f1444b8bde0e5e24c85b886db0bac07642e988da119411941018d0e18fc3334039835200ec13281010d0a00e4140c70f0be1040608080390be209940d4803b05021a14387428184ca0924069828085cf164c0fcc6fd03f207b2140c2010e1d021e2c884e90b3d00e601c836d05d100e601c8369010d056e0ad844b037d00e601c836f010d039610086848073099401c81a90492034c07281338dce16e2072c56d0a62039414740398072040601d8057048e09941cb80ec807300ec0d4800304ca15cc01c81bd037204dc1cb82e702020b8c020803f00b203a4174831b05020d5c05882428203195412380ed020204ca2b9c26500761bf2174c71d010d073e0e782e887df0fbc2b985e507ee179a2b9c3f5080217aa1f7c58d0b220fbc2c742e983de0a02043c0870e1a06a413282e705ca0ba40de8057048e03b2043c1a904ca09243b883970076034c0308087011e0c4c14d82e7055a1af40de813b02a6076c100856d0ae617042c3858b0b1a164412683ff0b12181411045c18d6e1ccc200840b0b811cce2f384070b891ade35b84990af11ade24c859f0b8a093401287330441162621e83ce8ae716d42b985a90b621624203843d0d6e1c8238ec2a70e1b0e5c189421186ca0ddc15f407780ee08420f5c07303d51abe032871c8d0b11240de454f853a0d1c27244f7840a0a62263c299052609e613c866e897f0a6414981cf00aa1c32051c4bf098e028a27ac149027e128a279c4070a9d130606084f30471079e0bb847b004a1e2c0f340af815e1dc2163c14b0772083c23d8177046e13d427b86470962130416383ca8a7b0fd41dc814b0962180c29e83cb086a0a6c23182db03b61aba0f3c17708f6009427c84e10d1208e43428193042a05340f381df0da5074622281d0858f0ff4163454388f2150a193c26b064d1df623d877c8cdb0fdc336417b800a05ea3c3c3330f25006621480188d670fcc35942a9888a0aa2289c5130d71198e134866289bb137410c430f87720c0415a8333053a0f943c3830e8a870ccc15a830107720fcc14e83cb0a76150c29584d509660c94165830f012e007c03080cc8f4b1e242f7433b85560c62050c09f067602822a0c541091d0cfe0bb83fd067d00d613a823e802f19340be81f3006a005c0ce4035808200d432640ad8e1602b4022443f829e10fc3d2439987320a423dac16f07d51ca61f987288f670a741e547b188ae11822d7c497093216ba288c5110a851ebe12a814f043d1eb613482268f570a3c0ec80e88f530c5c04180068f4f09d414847a587720fbc1e441838306090a3d1c037019d00560658015019d1e861c786ce8cbb0d24203865c8f3f126c2dc419f833a01540cf479d82ce055c003479b82ba08922fcc20f08ee1a02272c30f08d60f1a1ddc46908da))) (q (ReplayFast.packedGroup 6 0xfb42f485ed053a079c0bb81bf0a2a15142a58599059e1acc18782f1086a113422f81db04021e441cf873a84e318bc240426f899617fc120c0710f41062615a83fd004a0d241d2810d048217fc0a981750326136426f852b09aa06220a9c479056a0c041a4821b0956143429b852b02a60c941ce80b506fd09061fe84db0a1e064c0ba821b85ea0b320c4c109060211e415a8153064a0b341cd80b505e21b3c1c083b28087010c0c440b1872a1d1a024c2830092176c058844a809301242d08283092a17c424d85e30a36006422540b18482169c19b830104da01242d08283092a17c424d85e300ea146c183821b0b260a2c13185e903de02c40a5837105f610a427786c30966007c37f869884c701d41d5841f0b8e1a8422e84cb0276050c33583d90b31086e37a84270daa08fc2f685e90b8e05bc10d424180921684077828300ea0c0419b82410936146c137820f0792027c37984e709de0e0c29584cd09fe02f41ce81150a9100661ae8075060e02cc0e785e90f12164c0f780b105f6006421482bd09da14f42f6424181fa03d407d84c8845701d41e48337013e14c20e8c4e70a5613fa0d9c6d502661c1434185c70bda121431d85e906920fb419085da80930a0c24a849b09320f2c2f1844b0be21b542e38349079a126424d8495079617c42f1828308961b542e380250692062c144828b050a09b418380d504c60e54120822d04de09c40e885e9080e0a741178515059e0bd402481b30b3208ac15882ee8367051c0d941d1839e0cc40e843cd8b0a01c41c7875d099617fc36783110bb60a741e6400380061c54115c08d045509062d38585047e098c38382250482089a1e6c1cf0bd10f2e2c985ef0c1217c2120c01d07dd07c63bb8598836f09041ac83cb086e0f1a076c1b703e203b2120c3830ea5074e23683cc8163052c1104043820a010c0e980b104810db603786c285eb12e428e82f4815f0d5c05742ef85f2112417741338e0a18ec1b640f986ea04ca02ec0f900ba028a16fc3f305bd021e2018086861f11ec18741e7880e079a195c0ef0d010c3e1fa832a82b711f40ad42c787fa0b1a10dc479061d054e23c815282c3103c0b0421381de1422002c0050ef101ae035821304350cce3b6823486430c0414e83b9087e0ccc030853b064208a221fc3010c8a147c199c2b50a561be419943c9841e1c6a0dfc3b903c2051c0df868683d30cc41ae86408237043408a852f0f22077c1e481e902350f2629784bb0792064208dc10d0e9503b608d80ec883b00940c94413803a001a208c02b01a10cce30686d10e51054e180833302a50c3e1f9830e88030c0419a830c87df04dc00343a180e60e820cac025081a06521e4c4d909b6182c0f5876d0e990e8601080c2860b084c182439984c20ce629f8227067208920b5c16b0e7d0d961d6850705710c1603583048203138c29f8101000d0ce6044861086630afc0c34305860a1bca195c1770d9908ae0b4822a864f01e430041878822061a190c13b0795061e0c383eb026e155217bc40d080a171c15485e885e709842cc42ed8a8617a2175c14f04410b9e045877080ef01dc109879685cb0ee41fa8762819b0aac21082d280a702ac06680cb00a6193a171c5ef087e166216fc3b9053a194c1e5428f824e17fc275407789ea01dc10c41e98282128a079c553044103be07781e901e615ec23a85db0e121ae2077c6ed03d100ee01d82e501dd07a60f485f0848f04ac08e804483d303cc12381e90af5092617882ce848f03cc2bd848706ea121420a84e8843b0d9424541f983f20cc41a185bc83f3172419c85ba83d31a941b640f385c60a3c07986b90d3a060401a41c386961d420dec69d0be106e635c85f0825318141e640f38b2603cc173828f050607a405984690be21a742f48475029610142ed81b902520e4c1c0858500de095c0fc821d0bde13bc27684af0492133425884430b8e14d401281c2837307a42f884750bb603cc2f4840502961a7417385d303de01d41a5835b057a07e425685ef053606f2094c1e90be211d42ed83530372018403783150b0a0b7c09483b6837307a42f884750bb60d4c0a5869d016611a40fc821d0bde13bc3b98249099a04242e385350d3d03ce17383a5051e0a0c0f484690be21ae417585d300ea0d2c07382470b0a04a413a82ed0b8e1034012870f0ed609942cc871b0dc2050c27781b9099a07740f180bf01e6045a176c1e90be211d42ed835b05ed0bae17682eb0b090bb60f485f10d3a11d42ed82ed0b8e0094059853506a611a403782570dc21c3c084877285db104c15e867485d707a42f884750bb604a4175424788ce11a412342eb86a61b02123c38f04ae1bca0e1c1b90322070c12342e78dde0b8e0f485f0851f07a437685f084930d6c15e82a7037907be12485c683d3121c0f4839903d2121420e86370836178c2e3877f049107a60f48487065e07bc31e828f0ba507be0f7836c851f01d41c4832a83d307bc0f4824b0b7217b4132825708f616142d383270e7908362e3842f0b2507be2428637083a07bc10682498b2617a432e85d2841b07bc31b8485082a10740f483ed0b72164c2f785e905e6009410641ef890a106c2e341e9890e119c234849b049a07a417182eb05ce07bc1ae832104920a3a0f7c46708d2172c0f783a085cf121c24d81e90d06) (q (ReplayFast.packedGroup 6 0xe44200410788fe06e424885ef092602b42bd82fb06e60ac424a85b9025e0edc1da83810e2207fc3378599073e176c15485e9080a120419a85d3020e16841328200847f1024206841d0bdd014e35c868b0156014c00a807d0a2502b6249841b0e1e10640de84950b7210dc22084750d72176c22482ff047e02b2224c4190e1e106c24a85b9086e110423a85db06a610fa220c4710b8e0d9c17d843f87220eda21bc1bd0262047c022823f037a120423883ed0b8e0bec161423f8d721c2c11f441b8e1e10640de85d3000616e420d85e9080a0e7423380ef08ea1ae424985a10bb6107c2e3829d086216141c78071061612b42948147096a166435081090ec910c613486d90e85107e17d82b106b60af416182e1076d106e249841a883b0aa42e3441b883206f4387826f0ba6000c2dc82a90b8e0094206847108ce03bc23a86b90b42176c20d82ff0e1602b411fc185047d106e00185b905861d0c12582690b0a0e3c038830d0cd214a421a86190e5d0b0e098811f0585088e1c8822288330d2c1a7832f0166174c29a83f587220fd220bc5350bb60e342f743f5854e0c4a1c6c2b107e906f623f83fb037a1202086c259082e17bc3c286090b8e164c341848706da17a41b483b9071a043220bc497082b0da424343fd80de0ff20b5c16b0b31104622285e8881f0dd4243440185f20eda1fec1e502861e0406942d3857a0d6c16943f585f60d9c15e82a705a5041e17d808b025e032c1db81070cde1c421f7c35d090d0fae17d84628587011433782c308c10fa61b9812f076d08060a1820085d7095c175420b87fa082a1d5c25707550ea623c83a8874b108c3164379874a0de21bdc3a506f50ed61da85e287670ecc2f143b18762178a1dbc3b70bc504b609685e2826304c42f1411f823e178a097c12f0bc50d4e1a985e286bf0d7c2f1435b86b6178a1b9c3730bc50ebe1d785e285ff0bfc2f142fb85f6178a1cfc39f0bc50be617c85e287230e442f14395872a178a1c9c3930bc5048e09185e286d70dac2f1437586ea178a1aec35d0bc50da61b485e286cf0d9c2f143e1840a0a521b8c3710bc50f761a88694877709741dd427784de09fa076c0ed09490466133822681d309740f4811901d215b413b829087071b5c1c140c5848e05f4062823c87b307dc133829082df05bc3ca43d78ace09642ca43cd8e9e064c01184a68303060401a43cb825610421b1c25b037d00be0c0802f0e160d8a1e2c1cb089d0bae03c838f0de50a1605381b482cb059433c4253828e1ac208ec11d0cdd090e12380ce839b06041428243003e1cb20c4c70b052d03fe12982ea813707940c4405b813602fa025c293039a03fc262402782ee083c07782370cce03ec343805b038a012c01343bb83d206fc08e856c835b06440d68192875701e41c7833506021bca1d4c33d0d29021e0a38086873b0d2c2404397856e134a069c25301a506c627084b50e8a00940d880be86ff0e3c03c825706fe0e0e257821e86ff11bc33441d787c2075a020c3e100810db638285ec80870f840214331866217b20c3c1870bd9060e0c185ec86c71aec2f6416182c217b20dec3e10379058e0b185ec86af186c2f6432b88aa17b2192c6a30bd90c8635f85ec85fb1bd42f642f58eae17b2178c7410bd90bbe38c85ec859b19042f64185830a17b20bfc17f0bd90af615e85ec858711442f64181830217b2160c41b0bd90ac620b85ec855f0fac2f642ad87c2114a147c3e105850a2e1f0843085130f841604285883217b2137c40f0bd9098e20a85ec84a318dc2f6424f82860fec2fc421b8f32012c0c8420b804a15ba100c443095e1b5c31141d783ae115a0fec257071e0a3a0f7c031015607bc11e824683eb091c063823c83df0d8c36d41e985320a4c0fe8654824b097c263812501d219540f4410388060eec081404185fa010421687b08243097c13a812083db0d8424341e983ea0a420f3c299052609f432441df871e10020d8c5630ac9044e089836c835f06bc0d88194836f17fc32381eb0d5e0a740db41cf855e05b41ee41bf85320a440958654836b00543d141b38852196a086c10d088615020c7c0830ee106260a1818e811b02340c4419f856a1cda0b9c09f0602155c295832509fe158425a860b046e1b240b8817702e603f439582b900461e3c283407380e619420cec3fd083904ce0a18132814309bc05041898e0e1e6c00341538286083c0bb86f10cf903ce07986ce82670094361404380860412050c0710141046e2e980030af504561a883c4821b101c3b1410388060d4419540f588ea0ad41fc83e481db03d41cb40b1833e07b40ce40af855a19c2002c78506ae154416080ae8007001414180030a361682001c005000609442c24003800a092c12780030b31012614e8624803303bc1a58403053a12043358558800b125437185f10dce01240d985a10032176c22c83070506182436a85930b8e07bc13181090222161408685ed000a00fc1d180b0800b02c420f800507d2114402286390752040c22283d70e72082c0da80ec821b04540868025066e0e941fe82b50312077c10d875b02a5012637385a700921b5409980050b8e18241a48593004a06fc2ed8301013e0cfc2f6841503d217a414e84070c4a0194039811b0f6a13020dfc6d50b8e00941a4800500920d743b081cf0aa2) (ReplayFast.packedGroup 6 0x1662068c2fb05620b4a018c0310bd102661b9812f01a1004e202847702ee0c3c1d38057056e141c04c84a10eda072c0a0823704360382008c353062d003e1518013001e030a005c00b0022064202cc21700b105560ed8192827311dc1fd8271026f11dc1fd862a823f0a4c08f82908097012c148411f823e19ba096c6d9072606e2095c353062504861c8831281cb05dc08640c983160c74162833f066103161428296814b075c230407f89de13b4259860309c900ae1cc8598805301442d0401d805604b4067401b8d1e00a434580c5003604ac052801d0826006c1e5865e803b006c0c0802903e619240d080c502720324216801d03e209ec15681d8803b00a40f98649018a055400e801b02560294183807e819303140ab8181003a006c09d85db05da171a04ac3a303cd01fe0908094803700a40f780e5003500c617185a0803707d401481f30c920684018801d060e060423f80c5000e06240b3801b05a20de417f828a805303140cb817d048e198411d82968037006c014401d8332174c09b864d018a01fc00e80c9014e192402281a1047619ea09bc0c5026e080c0d141f384fa091203fc07f000d07be13a86928333066406241e7825e05ec11f870a833704bc1b580d080ff029403f80c8825708f412140318be200c409585c68063060401881ef085e0ddc14782d6819308f412380c882571c242f88661014a03143ce8661025606041aa836f065e025c062813b0bb617a42e982b5075a14440bfc3b907e61eca095c68f02fe04ac32f417f818a034400e8661014e192405282c50302066c0f3800702fe068a0f3c0c5091206660cc803483371e242f8417f800e055c14540c58cc203140be817e818b03140f3819b0c920a34122417f814e08ec33d8044818b05fc06241f1848e0f2c33980ca8337066c062802b031106e61b3818f85f60eda08bc195004a07740f18117018105fe0f9824682f704bc14b416f86d60b9a098c20502620a420b1c5b9077211ac236805102c6192c2d085d301c605341c4816f065e0ddc10885c7055e0a7424b817f061617bc12385290a4613dc314856b091e110c1e18599043e09ac2ad416f8772192c0a684970f4905361ba848a8207053c221810281c7095c13280e90b09038604f809d094e1b4c280839681331db41998233013205c425040bb81c6038403680bb021614bc0c84123829a1c7a086c0ef0dbd0406267859881230bec0918373076d020e037825701de0e3c1a584f10739017e1b3843e80a3017c08685f1020215ec00185d300a217d40c7849b06d10146028805f020215ec00185d3045202440418007021a17c431e817a821b125402fc5b900a2096c33c82270cc2017c2fa4051821a014431885d282cb0e4c2c2410d8b72162402885d3090e18241b485ef021a12742dc410d8cc6161408681f080a304042bd8051065e0d2c24385f080a304042bd80030b7201440b285e880a304042bd80030b72062c130829d0b8e08342f881b900a2156416384930902161438783f10532107c2b585db0a460902028c1010af6062c130829d041a17c40dc85c7092217bc0b783f100a20e720b7c5ff020215ec00185b90cc6161412085db0926107a028c261053a171c0c581010af6000c10685f105fa05bc2dc8435088610f42cc81fb00a105be080857b000616e424885ef040a05bc226846109260bea17ec42d0e1d083610684848143161405085da84c30984346860905bb125c2f7426185ba1564163858504c2148c2b5852d020215ec2d382990be207041f782fd0b8e1e1c2ed4299871e000c2dc86b90902045438783ed07e2171c10282fb0586060c14c84350496123a16ec5ff04c304042bd8261058e1612130c07104c10b1e080857b0006198c2dc4069868e100c14e83c70a9e0f3c355846b077a0044034830b09520e1416e4261871e0c42080c10104c217c215fc5ef092e103a080c101057e096c2dc42bf890e1824354837484c31bb412d8100830f014c0c3408d84d202343d6420784b61d0c3d386eb0cdd07a608f839f076905be1f883b908e6155c2ac860d0c8e0f8c381813b02dd01061038040838310bc0afc371091504c6385813103cd0146130815f07b207a40e080510ca90a1608f8131008908fe17f83b4840305dc012820b033a158c0a281dd0ecd06f617f83af0311060e21683ea815709740f4829102621952029c37106ba0afa00ac0ab047e005424980ad00a615ea01fc03f050902ae24980ad0af617a4202801500a712542dc812f090203bc23a85a10bb60d7c0294015820e124c056857b065e00540c185d3066a176c376802d815604bc067802d0e161a6a0c1c015065e124c1fa4015865e041c24980ad0af6171c19e83470bb6174c055832d05121bb409781830196005403f8006820f124c056857b0b4e124408381bd092a0cbc10085e90802171c14486970752174c2ed82e70b4215a416344018af617bc17d8401065e0fd42e944018b7204bc19783b7076a0cd407385db0b420e7c154c66f06c5080624980ad0af6041c24a85b9025e06f419784910bde080417d8421076e0ed4388866f073e176c1478335019a174a100c493015a15ec08384950b7206f419784910bde171c34b85d3025e0802083c47f037212442f78493015a15ec08385c708e212542dc85c7025e0d1c2e9832f0403)))) (q (q (ReplayFast.packedGroup 6 0xa5c063848680fb0a4c08e81be809316e434186090b2600342f4814b009206cc3c286650af6174c1b08075071203cc2ed404986da171c0a580490af6184c35285d30bb607e41c4830105bd01260a5800d069a00940898043824a1612015c0a5052d001e0648089000e03240158065021a010c04080550ba601840248571020204ec03e85750d5a1494301817f06da125c2bc407d8092121421482dc800f010c0158065021a032408080cf011615dc03e80068087010c0b585e88087010c02880928087014401584870166019408680550ba60324024837b016612141608043010202842d3409383da00ac02a85d3009203a42c985850716171a044c08900fa001c04982f30449032608c802b8b720154015811a80ab0bcc112810d0c66022c003404980920dc42434049827a01442dc85930b8e105424383ef00ca174c19783750bb604342bd822700c20124071804300aa0412024c0250602169c064809f009217a209ec415090e0dd408d40058af6169c1318005067e176a005c00b0b3104e60cc8598806306ac01840ab8156166209bc3390b3103a60748598823f0eec2cc411982321662086c7170b3103f61ab8598816302c42cc40fb874a166201dc03b0b3103b60b0859881c71cf42cc40e18ed61662067c2a10b3102e62908598815307dc2cc409d83761662049c1590b31022e0b4859880f709ac2cc406584ce166202bc275006a198412d804a8047008c3a44055830a0a12010c47702ee0fec1ce85570c16015c2b084e1096a183429580090696015403d81910436072401080e1012608dc3b6806480f705dc02b8145027a1284283807b05d208c41f2809f056d01ee09e817700ae051425081cb00ca08dc04e86d303c60f32032c1cb09f6141c001846d07ca0adc27f80fd04e501560bb8025041608040ce8563028a024c0f181dd01d9013603286f6808f158425a85570a56027c0b983ad042a085c15c81a10a0e065c01084a0806f069c2cc400d81c6146a005c56d0ed10026376800d0016124c004870f025e0d7c0c5803706c6082433780a9036900de1af82fb03d20aa2006c5a1092a00342dc402785120ca2006c009092604bc248820f00160d7c0bb8477045a17bc00683b505f60a241948097004e08da006c4910bde002c249822d073e19bc00680278c16011a006c009092604bc107800b063a02cc0bb8477045a1a241368295049601ec000c20f000204fc10c400b89221bb400585a10926002c2ed80b9004e11dc1fd8037065e120409c855708da182c344826d001900de05c80090926002c2ed8027051e062c0268055066a174c0458229033605b401b831904120bfc1e883d308c501560048493025e05dc1fd818b08ee120409c855708da182c11b8689012e09b406781b500aa05ea026c42105c20622013c009092604bc23b83fb02ee009c2e2859f06e601342e88335090204e42ab855908da182c2ff8237012e032c030808503be160a05cc1e7045a183402340b7825e02463b28598801b096c08f400b845a011c147800b001a16642ec8493001202cc0bb84770c161834333813704da0efc0488001049a095c2d68581025e1daa000c20f043218040a48000812308b403dc1270ab2041a027c2fb0842118a006c20f02ee0fec12a81530c4607740f081e309ce182c086800d0ccd002e107817707f611dc005859904aa01ec127400b801617bc027847707f605dc01385c6809f124c004837305f60334027860b0c1a199c187826d092a124c00485b10c860662027c22d008f155c083400b8bde11dc1fd8177004e002405980910016011c02784d8812317bc0f781390772011a03dc62309ce013e305860d021a0c7c1f34047808e173419a804e808f11dc1fd8177004e124c023832f066a16ec17d842105b2007c0c881930286076c0db404788ee0fec0bb80270926002403d8599088e013c2dd837305f6108416c804708c5013e03d859908ee0fec24085570c16199c136813908d6083c0bb802709260024175849501ce013c09781890ed615fa03dc255049d013e073857d012216a2005c177061e052c2a5862909f213840058656804f0ad43ba83a88017002c013404d81160cea023c01f02a900ce0e2803c801b03ec27e40098af600342498008801b05dc1fd8477013e0d040a0860f098500262bd80ad0af6124403d83c102ee0fec0c584770aae15842af860b0c1a138426a8057098604dc1f3877d013a0efc159800d038a01341a880b9056e0644283850b027612842558009028a011c2cc8033009e14d415586ca809f0d2c19781c30ba20bec21082d8809b0fec0bb84e1001a071404e84b5009a0adc283850b094212ac010800b0ea901360e2809d09c212d40bb83fb0416080402680b7007a0a1c34f404d804a0134027869f059e002c254849f0a0a135c0a88075054907c61ce85d283df0fec23b8658828318342ab84770682120203dc57b03de04dc306807a8247048c02b82b70a0e1db42508237028202e40c841ef877217a20f3c30f0bd100360ce800d0ef502de27080b7016a002c11781c50da501ee2ab80ac80b3002c02c807a8003016400041d985f60ac416141b788c6068e22385988343027c3c68364833307fc2a34197813e0cdc05f4187830e0b320c4c2fb07d10606374859882fb101c1a481b682cf07fc2cc415784ba) (q (ReplayFast.packedGroup 6 0x168407780750046049c2ac83dd0041010e10281cc8047003430080370b4e005e2c98275002d008616280030b720c1c008800f021202cc002826f05f2010c1db83b30cde0e7c1be4019800602342dc4011801e0e0400c85b9002216841c885d30046008401ec0050be201442c9840d004a0d2c05685590bfe01cc35785570c1a158400784590216043c1208071003e0c34233846b009a03f40e3803c809b12d401280bf03ba06c40514023804600142f883910ba6003c00c85b9002216840288593015a15642e38047009e161421a83d70345008e1c885d3000a17c400780190b7200442d080510b2602b42ac85ff0cde008c2e382fb008e161412085db06b607a2023c0510b2600142f884310d72011c2d34023801e00642dc866f01e2076c00285f10722174c1a58381002216840288593015a15642ff86af0ac201cc012840d003e043c010c3950b09007e27080510b26064c297872f0b4d0066001811102ca174a008c0050be20a0c07383910ba5003e002868d003216840288593003e00142f880ad0046158424a85b9040e169c02685590ace138425a80210b0a096402a800f070e123c22185e9008a171c20680250182080413b400f800a17c400c85a100a2164c0108585015a158425a801f004612542dc82070b4e01343b784e1001e110c21d85e9008a171c20680250d3e158c03185fc801f015400c85a100a2164c00f80050be202b40118561092a16e410385a7009a15642b3864709c212d4010858504b2123c1c0800f0bd201142e380250d3e030403080450b8e00142f880510b2600442ed809f0b4e08a40e7813b02ba1ea40ca831b03b60f440404055800a17c400c85a100a2164c01180ad0ac215642b38647096a00842c28259003e10d42478381070e1044007c307080a051c21c8731079e146414d85030256176c1a0876f001e0d64031869e809b00142f884770ac213842ab860d0c1602cc22c834106a214d420b804507f605dc2f48123074d008e00c85a100aa007a010c0190b42007c00285f1011e1bb200fc0050be200642d080510b26174c001834b0b7202b42ab85610c1612d427083a1003e161421886d90d72169c0108047081a009434f80c1009a027c011805d042a158c0b886fb01c101760288593004a00142f8840d015a157c26a85590ace0d2c25085070576188416585e905360c24137861f07a9008e00285f10032168402885930ba6007c2c280030b7210c435c85a7008e1034010834b015a158425a83a109c203a40d7805d010e008c2f4813b04de0f6a023c0030b721b6401080050be202b41a58047072a1d6202ec40d004a030436381ac804300142f880030b720084074401f803216840288593000a17c405685590c8e17fc2b084d1096a155c306834b00e20e3c0ef86a10e8a030c05e830d0622176c2e3801f08ce11ac14d835b05f6034416d82d507f6108415985e907ca0e9c0ba818d00ba1c0c24680de8033003400c8041800a1a3201bc08b0441006602080050be200dc2e9800300ea16e400c8593015a15842ac862903fa19fc2c2808b828603a200cc0370ba6000c2dc80050be203bc04e85e90032171c05881270ab207c41f8841f005e022c2ed40b1800616e410280750141027601b85d3000616e404ac2050846010a045c22b0b4d010e17c8676806f02942dc803700de010a01bc09d006e02542f4808b0b8e01040998593084609fa04ec0950821005e1028423002e031201bc0050be21bb404a85e90346022c2e3804102ce03a42c2806f0162180411085a7027609d409c828502ae00dc04e40b1800a17c407784ef024e13342ac869f07ba03b42c940958116171c02080050be203bc1e081150ac218a405285b90206059c04a80a781d2161204ac06f0129029600285888143180404a85a70b0a097c098408b854e0d9c090404586ce0bec0668223051e11141784041800a17c4059834f06820d2c29a85db0ba6088c04580b3000a17c429a834f0696174c1a085db071a17a417d832f092a16e40f4812d0cde161404a84ed024e180c2ac80150b2610b40c1804108c210d402281d50e0604ec0a780b0812b17a407f80aa811702cc00285f10a6a0d3c1a585d3065e0184037858507260a9c18a408980ea0e3c12b83110aa60f22024c5a70b260cfc2e3402988860a7403a814f005206a4237846b02521eba014c14f088614a429286290c06074c3d74005811200a42bd86830bd2001420a85d306920a7424283ed0856098c2c983b9004a19742d0800707de051c0cf85da800b121403e85b9000a18f42e983890d0617a4014857b011210ac2c9865d0b42001c22181470d4e018403887ad0b09001603e85b90052022404585d3090a18242c980050092024e10385a08117176c04480290af60d3434185e9058a0c1c1c4829d06020dec1858789091614942c98263097a009415a86208113171c2148484810306f4231407d893604f2014c68300fa00a4040820f01de01f421584590bd218d42e980890f4a058c0a681b3043a0cbc1c485c70bb60a74180830b0592147a044c07d08560a0c044407d8366022c2078125023e184c2e9807d04b616842f485c70b261b14049858480fb01f413c81be81270d0c221837e81171e7c207403f825e00fc337809481030204207408981f21222040c79f0b4e09d433080a70cde) (ReplayFast.packedGroup 6 0xf400785930166002400385a1041e08b40778107001a155c2b0860b0c1a18a427086150e02086430085e9027604fc3878491092a124c0d185b902ce013c2e3840d00220c1c009801700ce0002008c0070b42003c2c9800d001208b408385610c5218542f484930e1e1c040d184950b72059c02785c7025e12443008061041e086409d85570c1a182c05985d3064e01ac2c2800100f609bc01d8180801f1c3c249800f025e1bb2007c0070b42124c004820f001e0dac1af85d30bb60eac2c28495007216e2007c6ed0926002400385a1040a0a5c136800f000e168400680090c0201841e58654801f139c3058213012e007432a400980221e7c00880090b4e164c00d857b001e0b72008c011003216e2008c0090b26169c00385a1003615ec0078281084e004420a81c10bd2174c01485c68013169c01185f1092a16e400f8015001200f2011c015000a112c01a827502ae012c330401f804a1a3200ac0150d1a009400ac0070b42008c2bd801f002a1614007802d0ba601d42dc800f0bde079400385a102860954140803709da12c43018721005e171a016c4150501008e00f85b9002a1614092840f0501005600f85b9006215ec01985ef000a17c402080150ba60bdc0164015825e00142f8818b06d6005413a87090ab20a5c01f86470412011401182f4808300cc02085ee806700c4019857a805b001c2d080ef00f200b430e80d2805b0cbc1a383350b8e00b42ed403388b20afc1404031800e1684007806f0bde034c1fe84ed0b8e180c14082dd005f0dc4212848b00620b0200fc2830033125401785f0800f001c3768007007a096c2cb80070dda001c02885930032171c2f480330ba6007c35c8047008610f42f7800f0af6124c05b40438032171c00385d30bd20a740288593002a156432385ff080a01a41e78585027603ac02140478886021a019c0070e1e001c007857b092605ba00cc00700a2164c2f480330b72006402385850092174c221801504b21564323875f0e1e124c172838106ce07640c74049808e16142f48033003201442c980070886005412c838f0ebe1562023c033000e16e4249803d0db209a40428373013212fc0654019803216e2021c007007b15ec007870e8033001c3878065003100ce24a8006805f01f42dc40078be2001c015857a800f17c4059802f000e17a40198415023500ce02885b907de121c12885db06e2015c0244007805e17c400380510b2600142f781e5028e121c20a83710ba6171c129854509c21c82017c0250be100ae2078025800a0b72011c2e50bd1007e103870e8033003c09b857a802f18040bb80588027068c1924009825e02e2000c47309ea00240bb86670a9a00041e2843301e9004605480aa801f010400285f1002217a400b8593080a02b42b085590c52191c24a85b9001e1684006814b0a4e0884221806f014d003e00285f10022005c2c984950b7202b42ac85ff0ac213842ab860d0c1617a4202800f070200642e9834b03d605f42e380470b0a081c12085a70bb6004c20f40198722003e00285f1001e004400b8593092a02b42af84d50ac2138425a86290aae182c2f48405021202cc22c80190b0a042c08780230ba606e42e38535004a00ac2ed802f013e007c06e80be805f16e40848091007a13ca00fc4b50086043c08584e109a2027c05f80db01b2035c03680bb0a5e007c0a380330461008e00285f1001e004400b8593015a15642ff85e902120e3c120817d0eb1006600285f1092a04942dc4017800a17c437680510b42003400885e9001e042400285f10506005c2d3802307c2006416282fb00be174c07383b30eb200861cd8020804701442d080170b4e083c102800d000a17c407780110bd2003c13680230b8e04542ab85610c1618a411a80b50141008e13680170b4e081402885a1001a003c08482fb085a11840eb805f0ba6107c0ad85da8033003405985c70a6a040c0ab4017840a003c0848712802302cc00c85d3008a00bc2d380a50b72005c05285b9005e169c0078109000a17c405685610c52008c2c280110b4201bc06982750271004605980050be200642e980450a6a171c01280ad0ac212d40078109002202942dc840d0abe135401585db00461614021810f02161384314802f012200f4348801e8087018c02d403d84b216e42d381dd094e01dc0494023800a17c40078109002200642e980450b8e02cc29a80a50b72009420680ad0abe135401585db08ea158427084b50c52155c29580d5011a168400680e90046188c0a180b508de045c07b8322805f00142f886ed000a17c405980190ba6011429a85c70022003c08480950b2602b4012840d0abe135401585db067e09bc057402b86a604ac1db829b0491006600285f1001e000c1a585b90032042c0878071071e00ac01e85a1001a07f4041830509960fb420683f90b26010c2d3820f0792022417584ed0bf60a6c14f846b060615ac07d848f086a10ec1ef85fd0a2e04ec0d28179026900ae00c80030b7200440078109000a17c42e3875905f6108412083b30a3e17fc1cd852b0ab213fc00a85a70056164a00cc0030b7200440078109000a17c42c280190b8e1d6402382fb084216841d9800d00ea0e6c01085a70056164c05685f7006d00ae102802b005d00860e883c88033161400185b9000a17c405982c50032))) (q (ReplayFast.packedGroup 3 0x171c21e8349053a01fa001c009000e168400683c909da180c25884ef0966139c0078585000616e436c80010be201d400285ef0b26002c2f4843d0cda052c39183830b8e0e0417783710bb600841d8400b8b26182c36c80010be200142f78009045a001c2d08187047205dc072826d0136025c04f800b0bb60e7c392835d004d003e00385a100ea00042f880050bde0024116800f0bd200442c9800d071e007c1e484ef09da17ec0c384b3096215ac0bb86cf0bb61c942e3819d08b6123a008c001084e17c2007c0070b4201d400785fb0ad600042f880050bde001c2d0800d087a1652007c0070b42002400686008003) (q (ReplayFast.packedGroup 2 0x17c400285ef0b26102c1fb85c70642000c00085f1000a17bc2c9840b0b8e0fdc1f6832b057a176c00385a1001a174c24180010be2002400385a100a60ddc1a2857a8007007c00185d3000210542f84003800615ec000802b0be1000e00f80010be2001c2d08075000a17bc004800d0792000c21381c10bd2) (ReplayFast.packedGroup 0 0xc1f680010be200142f780070bd20ffc2e3801f02bd001e00880030002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1809569 : (runProg 5 (evenMask 217) (s1809569,get4 s1809569 0) p1809569).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h58 h63 h64 h92 h93 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u125 (R u121 (R u93 Z3138 93) 121) 125)
  have u127 := (R u125 (R u121 (R u93 Z3144 93) 121) 125)
  have u117 := (R u125 (R u121 (R u93 Z3149 93) 121) 125)
  have u109 := (R u125 (R u121 (R u93 Z3150 93) 121) 125)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3937 u63 63) u127 127)
  have u67 := (R (R Z3938 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u39 := (R (R Z4130 u63 63) u127 127)
  have u103 := (R (R Z4131 u63 63) u127 127)
  have u62 := (R (R (R Z4167 u63 63) u126 126) u127 127)
  have u102 := (R (R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u109 109) u117 117)
  have u38 := (R u102 Z1905 102)
  have good : Claims4 f s1809569 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1224,Z2660,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z472,(R Z1604 u127 127),(R (R Z3076 u28 28) u58 58),Z472⟩,⟨(R u71 Z739 71),(R u57 Z2067 57),Z3620,(R u71 Z739 71)⟩,⟨Z952,Z2329,Z3972,Z952⟩⟩,⟨⟨Z155,(R (R Z1314 u28 28) u58 58),Z2685,Z155⟩,⟨(R Z515 u3 3),Z1732,Z3319,(R Z515 u3 3)⟩,⟨Z796,Z2191,Z3708,Z796⟩,⟨(R Z1021 u92 92),(R (R (R Z2432 u103 103) u109 109) u127 127),(R (R Z4033 u63 63) u127 127),(R Z1021 u92 92)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z1390 u89 89) u92 92) u123 123),(R u62 Z2768 62),(R u71 Z321 71)⟩,⟨(R Z571 u28 28),(R (R (R Z1814 u67 67) u97 97) u103 103),Z3388,(R Z571 u28 28)⟩,⟨Z868,Z2233,Z3780,Z868⟩,⟨Z1128,Z2541,Z4108,Z1128⟩⟩,⟨⟨Z440,(R u93 Z1531 93),(R Z2910 u128 128),Z440⟩,⟨Z676,(R u102 (R u101 Z1933 101) 102),Z3515,Z676⟩,⟨Z903,Z2257,Z3864,Z903⟩,⟨Z1193,Z2594,Z4149,Z1193⟩⟩⟩,⟨⟨⟨Z35,Z1228,Z2665,Z35⟩,⟨Z480,(R u64 Z1615 64),(R (R (R Z3102 u92 92) u122 122) u123 123),Z480⟩,⟨Z758,Z2135,Z3645,Z758⟩,⟨(R Z966 u67 67),(R u62 Z2341 62),Z3984,(R Z966 u67 67)⟩⟩,⟨⟨Z179,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2690,Z179⟩,⟨Z526,(R u102 Z1750 102),Z3327,Z526⟩,⟨Z800,(R Z2218 u105 105),Z3715,Z800⟩,⟨(R u93 Z1054 93),Z2462,Z4067,(R u93 Z1054 93)⟩⟩,⟨⟨(R u7 Z338 7),(R u93 (R Z1494 u89 89) 93),(R u102 Z2795 102),(R u7 Z338 7)⟩,⟨(R Z593 u92 92),Z1834,Z3432,(R Z593 u92 92)⟩,⟨Z878,Z2238,Z3789,Z878⟩,⟨(R u7 Z1148 7),(R Z2563 u58 58),Z4132,(R u7 Z1148 7)⟩⟩,⟨⟨Z447,Z1538,(R u57 Z2922 57),Z447⟩,⟨Z691,(R u102 (R u101 Z1938 101) 102),Z3564,Z691⟩,⟨Z907,Z2261,Z3875,Z907⟩,⟨Z1200,(R (R Z2641 u113 113) u123 123),(R (R Z4157 u63 63) u127 127),Z1200⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 Z1244 57),Z2675,(R u1 Z43 1)⟩,⟨Z486,(R (R Z1654 u92 92) u128 128),(R u64 (R u62 Z3275 62) 64),Z486⟩,⟨Z770,(R Z2143 u58 58),Z3656,Z770⟩,⟨(R Z994 u28 28),(R u102 Z2366 102),Z3995,(R Z994 u28 28)⟩⟩,⟨⟨Z187,(R Z1362 u28 28),Z2694,Z187⟩,⟨(R Z541 u67 67),(R Z1762 u97 97),Z3335,(R Z541 u67 67)⟩,⟨Z804,Z2224,Z3722,Z804⟩,⟨Z1094,(R Z2484 u128 128),Z4073,Z1094⟩⟩,⟨⟨(R u71 Z362 71),(R u62 Z1516 62),Z2839,(R u71 Z362 71)⟩,⟨(R Z598 u92 92),Z1861,Z3458,(R Z598 u92 92)⟩,⟨Z889,Z2243,Z3830,Z889⟩,⟨(R u71 Z1165 71),Z2583,Z4136,(R u71 Z1165 71)⟩⟩,⟨⟨Z453,Z1559,(R (R (R u57 Z2929 57) u58 58) u61 61),Z453⟩,⟨Z705,Z2011,Z3570,Z705⟩,⟨Z919,Z2266,Z3939,Z919⟩,⟨Z1212,Z2649,(R (R Z4166 u63 63) u127 127),Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1310 u28 28) u58 58),Z2680,(R u65 Z65 65)⟩,⟨Z496,(R (R Z1658 u92 92) u128 128),(R u64 (R u62 Z3279 62) 64),Z496⟩,⟨Z787,(R (R Z2167 u105 105) u122 122),Z3665,Z787⟩,⟨Z1000,(R (R Z2378 u109 109) u126 126),(R (R Z4016 u63 63) u127 127),Z1000⟩⟩,⟨⟨(R Z191 u67 67),(R Z1366 u28 28),Z2760,(R Z191 u67 67)⟩,⟨Z555,(R (R (R Z1788 u3 3) u33 33) u39 39),Z3382,Z555⟩,⟨(R u65 Z843 65),Z2228,Z3763,(R u65 Z843 65)⟩,⟨Z1123,(R u57 Z2490 57),(R (R Z4078 u63 63) u127 127),Z1123⟩⟩,⟨⟨Z386,(R u62 Z1520 62),Z2859,Z386⟩,⟨Z663,Z1869,Z3508,Z663⟩,⟨Z895,Z2253,Z3859,Z895⟩,⟨Z1177,(R Z2590 u113 113),Z4143,Z1177⟩⟩,⟨⟨Z459,(R u93 Z1582 93),(R u57 Z3013 57),Z459⟩,⟨(R u7 Z716 7),(R u102 Z2051 102),Z3579,(R u7 Z716 7)⟩,⟨Z928,Z2270,Z3956,Z928⟩,⟨Z1220,Z2655,Z1220,Z1220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1225,Z2661,(R u65 Z22 65)⟩,⟨Z476,Z1606,(R (R (R Z3099 u122 122) u123 123) u128 128),Z476⟩,⟨(R u71 Z746 71),(R u57 Z2070 57),Z3635,(R u71 Z746 71)⟩,⟨Z958,(R u62 Z2335 62),Z3976,Z958⟩⟩,⟨⟨Z158,(R (R Z1335 u89 89) u92 92),Z2686,Z158⟩,⟨(R Z519 u3 3),(R (R Z1734 u33 33) u38 38),Z3321,(R Z519 u3 3)⟩,⟨Z797,Z2193,Z3710,Z797⟩,⟨(R Z1022 u92 92),(R (R (R Z2434 u103 103) u109 109) u127 127),Z4035,(R Z1022 u92 92)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z1391 u89 89) u92 92) u123 123),(R u62 Z2771 62),(R u71 Z330 71)⟩,⟨(R Z572 u28 28),(R (R (R Z1817 u67 67) u97 97) u103 103),Z3390,(R Z572 u28 28)⟩,⟨Z875,Z2234,Z3782,Z875⟩,⟨(R u7 Z1135 7),Z2548,Z4109,(R u7 Z1135 7)⟩⟩,⟨⟨Z441,(R u93 Z1532 93),(R Z2911 u128 128),Z441⟩,⟨Z677,(R u102 (R u101 Z1934 101) 102),Z3530,Z677⟩,⟨Z904,Z2258,Z3866,Z904⟩,⟨Z1194,Z2616,(R (R Z4152 u63 63) u127 127),Z1194⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1229,Z2666,(R u1 Z37 1)⟩,⟨Z482,(R u64 Z1616 64),(R (R (R Z3103 u92 92) u123 123) u128 128),Z482⟩,⟨Z759,(R Z2138 u58 58),Z3651,Z759⟩,⟨Z970,Z2342,Z3987,Z970⟩⟩,⟨⟨Z184,(R (R Z1339 u89 89) u122 122),Z2691,Z184⟩,⟨Z529,Z1752,Z3328,Z529⟩,⟨Z801,(R (R Z2219 u105 105) u123 123),Z3716,Z801⟩,⟨Z1076,Z2463,Z4070,Z1076⟩⟩,⟨⟨(R u7 Z340 7),Z1500,(R u102 Z2798 102),(R u7 Z340 7)⟩,⟨(R Z595 u92 92),Z1842,Z3433,(R Z595 u92 92)⟩,⟨Z879,Z2239,Z3792,Z879⟩,⟨(R u7 Z1149 7),(R Z2565 u58 58),Z4133,(R u7 Z1149 7)⟩⟩,⟨⟨Z450,Z1540,(R u57 Z2926 57),Z450⟩,⟨Z699,(R u102 (R u101 Z1939 101) 102),Z3566,Z699⟩,⟨Z908,Z2262,Z3876,Z908⟩,⟨Z1206,(R (R Z2644 u113 113) u123 123),Z4158,Z1206⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u57 Z1245 57),Z2676,(R u1 Z44 1)⟩,⟨Z490,(R (R Z1655 u92 92) u128 128),(R u64 (R u62 Z3276 62) 64),Z490⟩,⟨Z771,(R (R Z2164 u105 105) u122 122),Z3658,Z771⟩,⟨(R Z995 u28 28),Z2368,(R (R Z3998 u63 63) u127 127),(R Z995 u28 28)⟩⟩,⟨⟨(R Z188 u67 67),(R Z1363 u28 28),(R u37 Z2712 37),(R Z188 u67 67)⟩,⟨Z546,Z1765,Z3337,Z546⟩,⟨Z809,Z2225,Z3724,Z809⟩,⟨Z1102,(R Z2485 u128 128),Z4074,Z1102⟩⟩,⟨⟨(R u71 Z365 71),Z1517,(R (R (R Z2853 u103 103) u117 117) u127 127),(R u71 Z365 71)⟩,⟨(R u93 Z628 93),Z1865,Z3469,(R u93 Z628 93)⟩,⟨Z891,Z2250,Z3833,Z891⟩,⟨(R u71 Z1172 71),Z2586,(R (R Z4139 u63 63) u127 127),(R u71 Z1172 71)⟩⟩,⟨⟨Z455,(R (R Z1577 u29 29) u63 63),(R u57 Z3001 57),Z455⟩,⟨(R u7 Z710 7),Z2028,Z3572,(R u7 Z710 7)⟩,⟨Z922,Z2267,Z3945,Z922⟩,⟨Z1213,Z2650,Z1213,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z1311 u28 28) u58 58),Z2681,(R u65 Z67 65)⟩,⟨Z497,Z1712,(R u64 (R u62 Z3280 62) 64),Z497⟩,⟨Z788,(R (R Z2168 u105 105) u122 122),Z3670,Z788⟩,⟨(R Z1017 u92 92),Z2382,Z4019,(R Z1017 u92 92)⟩⟩,⟨⟨(R u102 Z293 102),Z1384,(R u62 Z2762 62),(R u102 Z293 102)⟩,⟨Z557,(R (R (R Z1791 u3 3) u33 33) u39 39),Z3384,Z557⟩,⟨Z864,Z2230,Z3775,Z864⟩,⟨Z1124,(R u57 Z2493 57),Z4105,Z1124⟩⟩,⟨⟨(R u1 Z389 1),(R u93 Z1527 93),(R u64 Z2874 64),(R u1 Z389 1)⟩,⟨Z664,Z1870,Z3509,Z664⟩,⟨Z897,Z2254,Z3861,Z897⟩,⟨Z1182,(R (R Z2591 u113 113) u122 122),(R (R Z4146 u63 63) u127 127),Z1182⟩⟩,⟨⟨Z462,Z1584,(R u57 Z3014 57),Z462⟩,⟨(R u7 Z722 7),Z2054,Z3608,(R u7 Z722 7)⟩,⟨Z945,Z2271,(R (R Z3959 u63 63) u127 127),Z945⟩,⟨Z1221,Z2656,Z1221,Z1221⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1226,Z2662,(R u65 Z31 65)⟩,⟨Z478,(R u64 Z1610 64),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z478⟩,⟨(R u71 Z748 71),(R u57 Z2074 57),Z3641,(R u71 Z748 71)⟩,⟨Z961,Z2336,(R (R Z3979 u63 63) u127 127),Z961⟩⟩,⟨⟨Z161,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2687,Z161⟩,⟨Z522,(R (R Z1737 u33 33) u38 38),Z3322,Z522⟩,⟨Z798,Z2194,Z3712,Z798⟩,⟨Z1024,Z2435,Z4046,Z1024⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R Z1392 u92 92) u123 123),(R u102 Z2791 102),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z577,Z1818,Z3412,Z577⟩,⟨Z876,Z2236,Z3783,Z876⟩,⟨(R u7 Z1137 7),Z2553,Z4110,(R u7 Z1137 7)⟩⟩,⟨⟨Z444,(R u93 Z1534 93),(R u57 Z2920 57),Z444⟩,⟨Z679,(R u102 (R u101 Z1936 101) 102),Z3550,Z679⟩,⟨Z905,Z2259,Z3868,Z905⟩,⟨Z1195,Z2618,Z4153,Z1195⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1233,Z2667,(R u1 Z38 1)⟩,⟨Z483,Z1634,(R u64 (R u62 Z3173 62) 64),Z483⟩,⟨Z764,(R Z2140 u58 58),Z3652,Z764⟩,⟨Z973,(R u62 Z2345 62),Z3993,Z973⟩⟩,⟨⟨Z185,Z1341,Z2692,Z185⟩,⟨Z538,(R u102 Z1755 102),Z3331,Z538⟩,⟨Z802,(R (R Z2220 u105 105) u123 123),Z3718,Z802⟩,⟨Z1087,Z2472,Z4071,Z1087⟩⟩,⟨⟨(R u7 Z342 7),(R u62 Z1513 62),Z2806,(R u7 Z342 7)⟩,⟨(R Z596 u92 92),Z1843,Z3437,(R Z596 u92 92)⟩,⟨Z880,Z2241,Z3821,Z880⟩,⟨(R u71 Z1161 71),(R Z2566 u58 58),Z4134,(R u71 Z1161 71)⟩⟩,⟨⟨Z451,Z1553,(R u57 Z2927 57),Z451⟩,⟨Z702,(R u102 (R u101 Z1940 101) 102),Z3568,Z702⟩,⟨Z910,Z2263,Z3877,Z910⟩,⟨Z1209,Z2647,(R (R Z4161 u63 63) u127 127),Z1209⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 Z1250 57),Z2678,(R u65 Z63 65)⟩,⟨Z491,(R Z1656 u128 128),(R u64 (R u62 Z3277 62) 64),Z491⟩,⟨Z775,(R Z2165 u105 105),Z3660,Z775⟩,⟨(R Z996 u28 28),(R u102 Z2370 102),Z4002,(R Z996 u28 28)⟩⟩,⟨⟨(R Z189 u67 67),(R Z1364 u28 28),Z2753,(R Z189 u67 67)⟩,⟨Z547,Z1773,Z3339,Z547⟩,⟨Z833,Z2226,Z3756,Z833⟩,⟨Z1113,(R Z2486 u128 128),Z4075,Z1113⟩⟩,⟨⟨(R u71 Z366 71),(R u62 Z1518 62),(R (R (R Z2856 u103 103) u117 117) u127 127),(R u71 Z366 71)⟩,⟨Z652,Z1866,Z3483,Z652⟩,⟨Z892,Z2251,Z3854,Z892⟩,⟨(R u71 Z1174 71),(R (R Z2588 u113 113) u122 122),Z4140,(R u71 Z1174 71)⟩⟩,⟨⟨Z456,(R u93 Z1580 93),(R u57 Z3002 57),Z456⟩,⟨(R u7 Z713 7),(R (R Z2035 u38 38) u39 39),Z3574,(R u7 Z713 7)⟩,⟨Z924,Z2268,Z3948,Z924⟩,⟨Z1217,Z2651,Z1217,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z1312 u28 28) u58 58),Z2682,(R u65 Z69 65)⟩,⟨Z499,Z1726,(R u64 Z3284 64),Z499⟩,⟨Z790,Z2170,Z3689,Z790⟩,⟨(R Z1018 u92 92),(R (R Z2406 u39 39) u63 63),Z4028,(R Z1018 u92 92)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z1388 u89 89) u92 92),(R u62 Z2764 62),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R Z569 u28 28),Z1799,Z3385,(R Z569 u28 28)⟩,⟨Z865,Z2231,Z3776,Z865⟩,⟨Z1126,(R u57 Z2497 57),Z4106,Z1126⟩⟩,⟨⟨(R u1 Z398 1),(R u93 Z1528 93),(R Z2906 u128 128),(R u1 Z398 1)⟩,⟨Z665,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),Z3512,Z665⟩,⟨Z899,Z2255,Z3862,Z899⟩,⟨Z1183,(R (R Z2592 u113 113) u122 122),Z4147,Z1183⟩⟩,⟨⟨Z469,Z1585,(R u57 Z3015 57),Z469⟩,⟨(R u7 Z725 7),Z2056,Z3610,(R u7 Z725 7)⟩,⟨Z948,Z2273,Z3965,Z948⟩,⟨Z1222,Z2657,Z1222,Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1227,Z2663,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z479,Z1614,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z479⟩,⟨(R u71 Z749 71),Z2117,Z3644,(R u71 Z749 71)⟩,⟨(R Z964 u67 67),(R u62 Z2339 62),Z3981,(R Z964 u67 67)⟩⟩,⟨⟨(R Z163 u3 3),(R (R (R Z1337 u89 89) u92 92) u122 122),Z2688,(R Z163 u3 3)⟩,⟨Z525,(R u102 Z1749 102),Z3323,Z525⟩,⟨Z799,(R (R Z2217 u105 105) u123 123),Z3713,Z799⟩,⟨(R u93 Z1051 93),Z2439,(R (R Z4049 u63 63) u127 127),(R u93 Z1051 93)⟩⟩,⟨⟨Z334,(R u125 (R u93 Z1489 93) 125),Z2792,Z334⟩,⟨Z579,Z1822,Z3427,Z579⟩,⟨Z877,Z2237,Z3784,Z877⟩,⟨(R u7 Z1139 7),(R Z2562 u58 58),(R (R Z4113 u63 63) u127 127),(R u7 Z1139 7)⟩⟩,⟨⟨Z446,Z1537,(R u57 Z2921 57),Z446⟩,⟨Z682,(R u102 (R u101 Z1937 101) 102),Z3563,Z682⟩,⟨Z906,Z2260,Z3874,Z906⟩,⟨Z1199,Z2619,Z4154,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z1239 57),Z2674,(R u1 Z39 1)⟩,⟨Z485,(R Z1653 u92 92),(R u62 (R (R Z3183 u58 58) u61 61) 62),Z485⟩,⟨Z769,(R Z2141 u58 58),Z3653,Z769⟩,⟨(R Z992 u28 28),(R u62 Z2348 62),Z3994,(R Z992 u28 28)⟩⟩,⟨⟨Z186,Z1358,Z2693,Z186⟩,⟨(R Z540 u67 67),Z1758,Z3333,(R Z540 u67 67)⟩,⟨Z803,Z2223,Z3721,Z803⟩,⟨Z1091,Z2479,Z4072,Z1091⟩⟩,⟨⟨(R u7 Z344 7),(R u62 Z1515 62),(R (R Z2830 u39 39) u63 63),(R u7 Z344 7)⟩,⟨(R Z597 u92 92),Z1844,Z3439,(R Z597 u92 92)⟩,⟨Z882,Z2242,Z3823,Z882⟩,⟨(R u71 Z1163 71),(R Z2567 u58 58),Z4135,(R u71 Z1163 71)⟩⟩,⟨⟨Z452,Z1558,(R u57 Z2928 57),Z452⟩,⟨Z704,(R u102 Z1957 102),Z3569,Z704⟩,⟨Z917,Z2265,Z3881,Z917⟩,⟨Z1210,Z2648,(R (R Z4164 u63 63) u127 127),Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u57 Z1251 57),Z2679,(R u65 Z64 65)⟩,⟨Z493,(R (R Z1657 u92 92) u128 128),(R u64 (R u62 Z3278 62) 64),Z493⟩,⟨Z782,(R (R Z2166 u105 105) u122 122),Z3663,Z782⟩,⟨Z997,(R u102 Z2373 102),Z4013,Z997⟩⟩,⟨⟨(R Z190 u67 67),(R Z1365 u28 28),(R u62 Z2758 62),(R Z190 u67 67)⟩,⟨Z548,(R (R (R Z1787 u3 3) u33 33) u39 39),Z3353,Z548⟩,⟨(R u65 Z840 65),Z2227,Z3757,(R u65 Z840 65)⟩,⟨Z1114,(R Z2487 u128 128),Z4076,Z1114⟩⟩,⟨⟨(R u71 Z368 71),(R u62 Z1519 62),(R (R (R Z2858 u103 103) u117 117) u127 127),(R u71 Z368 71)⟩,⟨Z653,Z1868,Z3488,Z653⟩,⟨Z894,Z2252,Z3858,Z894⟩,⟨(R u71 Z1175 71),(R (R Z2589 u113 113) u122 122),Z4141,(R u71 Z1175 71)⟩⟩,⟨⟨Z457,(R u93 Z1581 93),(R u57 Z3003 57),Z457⟩,⟨(R u7 Z714 7),(R u102 Z2048 102),Z3577,(R u7 Z714 7)⟩,⟨Z926,Z2269,Z3954,Z926⟩,⟨Z1219,Z2654,Z1219,Z1219⟩⟩⟩,⟨⟨⟨Z141,(R Z1313 u58 58),Z2684,Z141⟩,⟨Z503,Z1727,Z3317,Z503⟩,⟨Z794,Z2179,Z3707,Z794⟩,⟨(R Z1020 u92 92),Z2415,Z4030,(R Z1020 u92 92)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2766,(R u71 Z320 71)⟩,⟨(R Z570 u28 28),(R (R (R Z1813 u67 67) u97 97) u103 103),Z3386,(R Z570 u28 28)⟩,⟨Z866,Z2232,Z3778,Z866⟩,⟨Z1127,(R u57 Z2503 57),Z4107,Z1127⟩⟩,⟨⟨(R u65 Z415 65),(R u93 Z1529 93),(R Z2909 u128 128),(R u65 Z415 65)⟩,⟨Z675,(R u102 (R u101 Z1932 101) 102),Z3514,Z675⟩,⟨Z901,Z2256,Z3863,Z901⟩,⟨Z1187,(R Z2593 u122 122),Z4148,Z1187⟩⟩,⟨⟨Z470,(R u93 Z1591 93),Z3052,Z470⟩,⟨(R u71 Z736 71),Z2057,Z3613,(R u71 Z736 71)⟩,⟨Z950,(R u37 Z2278 37),Z3968,Z950⟩,⟨Z1223,Z2659,Z1223,Z1223⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1809569 ok1809569)
