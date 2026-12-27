import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2305139 : Store4 := (node (node (node (node (node (lf 548899) (lf 16711606441) (lf 57731273498665) (lf 1105972)) (node (lf 14026940553) (lf 55530236715013) (lf 111225898279995991999184944) (lf 105564391079976)) (node (lf 103914386137229) (lf 62128917192777) (lf 3522821) (lf 15033172026)) (node (lf 56628540153895) (lf 9150562459341049888920) (lf 3227973) (lf 126458199326806))) (node (node (lf 78582687194285503361908741) (lf 35738222026781) (lf 136904835916005) (lf 15301640199)) (node (lf 46732801187861) (lf 98531217785703672605851654) (lf 1693423836756508760) (lf 13087637548)) (node (lf 18144022470681) (lf 120960776315076) (lf 3375385) (lf 131954281152576)) (node (lf 11342766245) (lf 53332690034775) (lf 3375445) (lf 136355548954736))) (node (node (lf 1122313) (lf 69823350956091) (lf 9150666052579047833768) (lf 13087473688)) (node (lf 47832446984211) (lf 8560262142083443769540) (lf 1720445434923434078) (lf 13422362676)) (node (lf 123708011454617) (lf 122060220711062) (lf 3375401) (lf 1032259)) (node (lf 7449468971) (lf 106390194929469984315408416) (lf 3359079) (lf 7449468971))) (node (node (lf 112710479093893) (lf 96718788228421268288176160) (lf 15906480301) (lf 105563585773596)) (node (lf 10805780629) (lf 15906480325) (lf 17248952545) (lf 116560447045686)) (node (lf 55528894308389) (lf 136903762043093) (lf 3424567) (lf 15302516836)) (node (lf 91882494582086001678942224) (lf 1062977070777794724) (lf 3473785) (lf 91882494582086001678942224)))) (node (node (node (lf 1335429) (lf 16711688345) (lf 66527500754985) (lf 1105978)) (node (lf 1812127763) (lf 125908377215173) (lf 9445818464107210014928) (lf 116559507521576)) (node (lf 8117414157133615890572) (lf 132506252353741) (lf 3326217) (lf 16643981370)) (node (lf 88859811120685952352403462) (lf 53332555767885) (lf 3408201) (lf 125359358771296))) (node (node (lf 13221601413) (lf 35738221977645) (lf 136904835915977) (lf 16107233392)) (node (lf 117108257235077) (lf 8486430125394151096454) (lf 140754200363224) (lf 117659287601196)) (node (lf 18143888220177) (lf 120960574849172) (lf 3490073) (lf 14227767363)) (node (lf 32438747504683) (lf 69825498701855) (lf 3490135) (lf 32438747504683))) (node (node (lf 22541666230281) (lf 34638576148527) (lf 62129722712165) (lf 117657945423896)) (node (lf 118207768879251) (lf 12175328519692063703106) (lf 1720444884026638398) (lf 14362001460)) (node (lf 2885984291) (lf 53332287348809) (lf 3522857) (lf 117661166649416)) (node (lf 1450033) (lf 9445746397716005126304) (lf 3285391) (lf 1450033))) (node (node (lf 1302673) (lf 12953559201) (lf 69826572574823) (lf 116558702215196)) (node (lf 7969714099905612644488) (lf 8707854109071898083468) (lf 141303956250817) (lf 126456051843126)) (node (lf 125905424130211) (lf 119311441666201) (lf 3359035) (lf 16643981391)) (node (lf 8855234388183685070992) (lf 1612349146718330950) (lf 3416479) (lf 8855234388183685070992)))) (node (node (node (lf 1335443) (lf 136351657033880) (lf 66527500738633) (lf 13422878792)) (node (lf 29138736029715) (lf 125907840311429) (lf 9445818463007429755056) (lf 126455112319016)) (node (lf 6375596059) (lf 8855378520966094717072) (lf 3244303) (lf 109964048269376)) (node (lf 6715398561535624495238) (lf 15101305045) (lf 3539273) (lf 15033417824))) (node (node (lf 73735) (lf 106115557073053) (lf 132506789388457) (lf 1106046)) (node (lf 954846693886673028) (lf 44535120437257) (lf 1941725) (lf 131952938975276)) (node (lf 53330676293661) (lf 1540282755513507862) (lf 3277083) (lf 15033172035)) (node (lf 11678343330) (lf 122609909481630) (lf 3375457) (lf 11678343330))) (node (node (lf 79791760605864921497911300) (lf 69823216705567) (lf 16175177957) (lf 131951596797976)) (node (lf 1253401) (lf 1679437) (lf 70927023743073) (lf 16107044916)) (node (lf 1351717) (lf 53332287332425) (lf 3375413) (lf 131954818023496)) (node (lf 62126769446959) (lf 59930162274341) (lf 3457393) (lf 62126769446959))) (node (node (lf 1433735) (lf 581699) (lf 69826438324271) (lf 126454307012636)) (node (lf 50031738724379) (lf 909391) (lf 3227907) (lf 12885426234)) (node (lf 125905692565637) (lf 123709622493337) (lf 3350935) (lf 123159530176596)) (node (lf 170428463505446) (lf 130857454854310) (lf 3441023) (lf 170428463505446)))) (node (node (node (lf 2483101701) (lf 1414164371814563866) (lf 66528037642281) (lf 14362001415)) (node (lf 46731190542357) (lf 8412670172895966150788) (lf 827477) (lf 11543150636)) (node (lf 14966579355) (lf 6241820693) (lf 3457297) (lf 117660629778496)) (node (lf 10920940892388331929636) (lf 121510330736797) (lf 3342667) (lf 15301853284))) (node (node (lf 1122439) (lf 105565801250972) (lf 136905372803273) (lf 10200973336)) (node (lf 47830433718291) (lf 99135754527527676485861384) (lf 17248788669) (lf 475188)) (node (lf 53330676293649) (lf 999917878962077846) (lf 3211559) (lf 15436636262)) (node (lf 103915728511141) (lf 106390194929471084095537232) (lf 3490145) (lf 103915728511141))) (node (node (lf 6198790635083801870468) (lf 70922862469153) (lf 16175177901) (lf 94568469331996)) (node (lf 10330573011789929414664) (lf 14027432133) (lf 70926084087873) (lf 105565330604086)) (node (lf 29140078370853) (lf 53332287234073) (lf 3506485) (lf 14362001487)) (node (lf 62126769446957) (lf 129757943210180) (lf 3252619) (lf 62126769446957))) (node (node (lf 5436219409) (lf 46734412161093) (lf 131407076245678) (lf 94569274638376)) (node (lf 18143888236565) (lf 1958095) (lf 3326211) (lf 647226)) (node (lf 1026915284316102788) (lf 136904298930377) (lf 3473729) (lf 136353669906516)) (node (lf 12282290327) (lf 130857387475110) (lf 10201653272) (lf 12282290327))))) (node (node (node (node (lf 9518817198302440767492) (lf 16711606425) (lf 62129454243913) (lf 12214255623)) (node (lf 11879587985) (lf 97926681079912863791333380) (lf 111225898279995991998988336) (lf 13087604776)) (node (lf 8117288054694580748428) (lf 53331750363153) (lf 3547567) (lf 15301640250)) (node (lf 56628540137507) (lf 6376087579) (lf 3227975) (lf 131955757547606))) (node (node (lf 11074084997) (lf 33539064504365) (lf 128108608659657) (lf 15301927012)) (node (lf 117108257235091) (lf 98531217821735768159698950) (lf 141303956185305) (lf 109962706092076)) (node (lf 35736342749213) (lf 990910679573102740) (lf 3408153) (lf 136352327729216)) (node (lf 11342749833) (lf 69825498701915) (lf 3391829) (lf 16107159664))) (node (node (lf 22541666164741) (lf 69823350956087) (lf 7449976939) (lf 109961363914776)) (node (lf 47832447049751) (lf 8560262138234951729288) (lf 1720445434923434046) (lf 647220)) (node (lf 7084274890716363292816) (lf 1777753) (lf 3408169) (lf 1597566)) (node (lf 7449468967) (lf 141302345441489) (lf 3424615) (lf 7449468967))) (node (node (lf 112711552966797) (lf 11806492703664705503264) (lf 1080994217999302828) (lf 13087506460)) (node (lf 14563877013) (lf 13758931085) (lf 17248952513) (lf 117659958689846)) (node (lf 29140078338053) (lf 119311441764505) (lf 3473719) (lf 15435874383)) (node (lf 132503030833321) (lf 1892455) (lf 3539321) (lf 132503030833321)))) (node (node (node (lf 1597573) (lf 16711491737) (lf 57731273269289) (lf 12885426183)) (node (lf 10134659219) (lf 117111478853765) (lf 9445818464107210014896) (lf 117659019165736)) (node (lf 2214846491) (lf 132506252353737) (lf 3195149) (lf 1032250)) (node (lf 127004935774371) (lf 53332555767837) (lf 3424585) (lf 126458870415456))) (node (node (lf 11074183301) (lf 35738221977629) (lf 136904835915945) (lf 16643981319)) (node (lf 117108525670533) (lf 8486466157489704943750) (lf 2105581) (lf 123156845821996)) (node (lf 35736342732825) (lf 990910679573102740) (lf 3522841) (lf 14228676692)) (node (lf 58827831877675) (lf 69825364451415) (lf 3539287) (lf 58827831877675))) (node (node (lf 40133852274697) (lf 34638576148511) (lf 62129722662989) (lf 123155503644696)) (node (lf 118209782161559) (lf 1695949) (lf 2105473) (lf 15033172020)) (node (lf 2886000675) (lf 66526963769431) (lf 3244331) (lf 123158724870216)) (node (lf 26941189365801) (lf 9445746397715736690848) (lf 3342703) (lf 26941189365801))) (node (node (lf 1433745) (lf 17248559265) (lf 62129856897071) (lf 117658213859356)) (node (lf 1269787) (lf 663631) (lf 141303956119745) (lf 131953610063926)) (node (lf 125905692565667) (lf 136903762043033) (lf 3391803) (lf 16644694136)) (node (lf 1387141674136010772) (lf 1612349146718330918) (lf 3359103) (lf 1387141674136010772)))) (node (node (node (lf 1597587) (lf 136352328122520) (lf 66527500738601) (lf 1695879)) (node (lf 46730922074131) (lf 125908377182341) (lf 991333) (lf 131952670539816)) (node (lf 6375596055) (lf 8855446076609906966672) (lf 3260687) (lf 12885549120)) (node (lf 1384489) (lf 15101305037) (lf 3195211) (lf 126459138850916))) (node (node (lf 188423) (lf 12953559213) (lf 136904835899593) (lf 85772107743256)) (node (lf 954848893111279748) (lf 99135754527527676485877828) (lf 1941693) (lf 136350985551916)) (node (lf 35736342700049) (lf 1540279456911376406) (lf 3326235) (lf 15033983072)) (node (lf 1417261) (lf 1843297) (lf 3408225) (lf 1417261))) (node (node (lf 110511187435657) (lf 69823216672815) (lf 132507057823949) (lf 136349643374616)) (node (lf 18143619768329) (lf 5436448837) (lf 70927023743041) (lf 16643981364)) (node (lf 24741763391523) (lf 53332287332377) (lf 3391797) (lf 136352864600136)) (node (lf 35737416605737) (lf 13134568226422339960868) (lf 3482023) (lf 35737416605737))) (node (node (lf 1433759) (lf 1614019) (lf 69826438291503) (lf 131951865233436)) (node (lf 10404368998033204142098) (lf 1712335) (lf 3252619) (lf 548922)) (node (lf 774711505958748292) (lf 136903762026697) (lf 3375425) (lf 125358553464916)) (node (lf 170428463505430) (lf 1071984270166769830) (lf 3473791) (lf 170428463505430)))) (node (node (node (lf 4630585349) (lf 1548349) (lf 62129453998121) (lf 14362402902)) (node (lf 29138736029701) (lf 1630279) (lf 827445) (lf 100067101294636)) (node (lf 14966579351) (lf 12544200349672429617172) (lf 3211543) (lf 123158187999296)) (node (lf 10920940888539839889416) (lf 14832803997) (lf 3178833) (lf 131956831289446))) (node (node (lf 1237127) (lf 1564735) (lf 136905372803241) (lf 100065759117336)) (node (lf 30238650343447) (lf 128106595147973) (lf 140753327849660) (lf 12885426228)) (node (lf 123705863954585) (lf 122060287959190) (lf 3260711) (lf 16107724912)) (node (lf 103915460010125) (lf 106390194929471084095537184) (lf 3514795) (lf 103915460010125))) (node (node (lf 24740957921293) (lf 11806208975238779502624) (lf 15906676941) (lf 10469408796)) (node (lf 10330573015638421454856) (lf 14832771277) (lf 17249018097) (lf 13087719478)) (node (lf 24741763391493) (lf 66526426767385) (lf 3522869) (lf 14362992726)) (node (lf 35737416572945) (lf 129757943210148) (lf 3375481) (lf 35737416572945))) (node (node (lf 82209907429036952849055752) (lf 55530505183301) (lf 1974385) (lf 11274715176)) (node (lf 85837127663781805736280084) (lf 1712209) (lf 3350935) (lf 1695802)) (node (lf 1368103) (lf 123709622395033) (lf 3506497) (lf 14228111444)) (node (lf 104465886920854) (lf 1908841) (lf 11275395112) (lf 104465886920854))))) (node (node (node (node (lf 1106053) (lf 12953395353) (lf 62129454243881) (lf 12214919222)) (node (lf 14027071633) (lf 117111747322053) (lf 111225898279995991730552880) (lf 109962437656616)) (node (lf 8117414157133615939732) (lf 62128917192721) (lf 3383707) (lf 15435874362)) (node (lf 56628540203047) (lf 1810525) (lf 3342663) (lf 136353804124246))) (node (node (lf 13221568645) (lf 33539064504349) (lf 128108608659625) (lf 15436144742)) (node (lf 117108525670547) (lf 127008023060679) (lf 17249018089) (lf 13892943916)) (node (lf 53328528793625) (lf 120960776315028) (lf 3424537) (lf 12885934144)) (node (lf 15637749925) (lf 69825498701911) (lf 3359063) (lf 16644030584))) (node (node (lf 40133852209157) (lf 69823350956079) (lf 7449960491) (lf 13892780056)) (node (lf 84023517438318590189256710) (lf 8560262142083443769480) (lf 1720445434923302974) (lf 1695796)) (node (lf 1335331) (lf 53332287348821) (lf 3424553) (lf 13893173320)) (node (lf 16040468655) (lf 9445746397716005191888) (lf 3457383) (lf 16040468655))) (node (node (lf 9961593105864873607174) (lf 11806492703664571285536) (lf 1957999) (lf 109961632350236)) (node (lf 10805780617) (lf 15906611405) (lf 17248821441) (lf 123157516910646)) (node (lf 55528894341157) (lf 136904298930391) (lf 3506487) (lf 15436734566)) (node (lf 132504104607917) (lf 61029942616103) (lf 3187075) (lf 132504104607917)))) (node (node (node (lf 1204359) (lf 105565331456152) (lf 62129454227529) (lf 12886007872)) (node (lf 84672462880915) (lf 125907571875973) (lf 9445818464107209818288) (lf 123156577386536)) (node (lf 2080595991) (lf 132505178546321) (lf 3162383) (lf 12885450816)) (node (lf 127005875314855) (lf 53332555702301) (lf 3457353) (lf 131956428636256))) (node (node (lf 13221666949) (lf 35738221912093) (lf 136905372803301) (lf 16644104312)) (node (lf 702645114753925252) (lf 1646665) (lf 2105565) (lf 125355869110316)) (node (lf 53328528777241) (lf 1761367) (lf 3195163) (lf 14362001475)) (node (lf 10994736874783114616866) (lf 105785658223678075989245982) (lf 3244383) (lf 10994736874783114616866))) (node (node (lf 40134926016521) (lf 69823216705591) (lf 62129722662957) (lf 125354526933016)) (node (lf 118209782210711) (lf 1679555) (lf 70927023808609) (lf 15301640244)) (node (lf 11208532131) (lf 53332287348761) (lf 3309867) (lf 125357748158536)) (node (lf 35737416622121) (lf 9445746396616225063072) (lf 3375473) (lf 35737416622121))) (node (node (lf 1695889) (lf 9445602264933595480224) (lf 69826572574767) (lf 123155772080156)) (node (lf 32437673631771) (lf 647239) (lf 1157561459784024256) (lf 136351656640566)) (node (lf 125905692598437) (lf 123709622493385) (lf 3506491) (lf 1695870)) (node (lf 1499191) (lf 1612345848116068390) (lf 3383707) (lf 1499191)))) (node (node (node (lf 1597603) (lf 1414164371881812010) (lf 57731139051561) (lf 14227767303)) (node (lf 15944596496389) (lf 7822338331541218279556) (lf 991317) (lf 136350717116456)) (node (lf 14966595743) (lf 1744981) (lf 3293455) (lf 13893107776)) (node (lf 57727649128487) (lf 15101304989) (lf 3244363) (lf 131956697071716))) (node (node (lf 319495) (lf 12953559197) (lf 136904835899561) (lf 92369177608216)) (node (lf 1237015) (lf 99135754527523827993837576) (lf 1810621) (lf 11543756844)) (node (lf 53328528744465) (lf 12617996333166656798742) (lf 3391773) (lf 15302418532)) (node (lf 33538393350181) (lf 53332690018337) (lf 3440993) (lf 33538393350181))) (node (node (lf 110512261177481) (lf 105565935485086) (lf 132507057823917) (lf 10201579544)) (node (lf 10330320810210796666888) (lf 6241787981) (lf 70927023611969) (lf 1032244)) (node (lf 29139809902627) (lf 48933972287513) (lf 3424565) (lf 13422805064)) (node (lf 26941055115281) (lf 130307766132901) (lf 3506545) (lf 26941055115281))) (node (node (lf 927837191354318982) (lf 1630403) (lf 110620845065368920025317422) (lf 136349911810076)) (node (lf 10604470418) (lf 1695943) (lf 3293443) (lf 1597498)) (node (lf 1026915284316102818) (lf 119311307448473) (lf 3408193) (lf 126458065109076)) (node (lf 170427993604118) (lf 127558852591782) (lf 3506559) (lf 170427993604118)))) (node (node (node (lf 4630618117) (lf 35738222026805) (lf 66527500509225) (lf 15033171975)) (node (lf 46730922074117) (lf 56630687899719) (lf 696373) (lf 11543199788)) (node (lf 14966841503) (lf 121510599237781) (lf 3227927) (lf 125357211287616)) (node (lf 10920940892388331929608) (lf 14832738461) (lf 3211601) (lf 136354877866086))) (node (node (lf 1368199) (lf 35738356244535) (lf 132506789159081) (lf 10201022488)) (node (lf 47830836387863) (lf 110514274869385) (lf 70927023726687) (lf 548916)) (node (lf 123708011454621) (lf 118761685827734) (lf 3309863) (lf 16643981379)) (node (lf 8707655931444491223180) (lf 106390194929471084095471648) (lf 3539297) (lf 8707655931444491223180))) (node (node (lf 24740957888517) (lf 11806492703664705601584) (lf 15906676909) (lf 100066027552796)) (node (lf 10330573015638421438472) (lf 15906513101) (lf 17249018081) (lf 109963377180726)) (node (lf 55528357437477) (lf 123709622509781) (lf 3359031) (lf 15033172047)) (node (lf 62126769446953) (lf 127558718357668) (lf 3424633) (lf 62126769446953))) (node (node (lf 10805715081) (lf 55531042054213) (lf 62129856716849) (lf 100066832859176)) (node (lf 85837127663781805736230924) (lf 53331750395977) (lf 3449251) (lf 14227767354)) (node (lf 30239321546787) (lf 136904298930329) (lf 3522881) (lf 123159664394326)) (node (lf 16711688375) (lf 62129454243941) (lf 11543830572) (lf 16711688375))))) (node (node (node (node (lf 1204357) (lf 16711688361) (lf 66527500755017) (lf 475143)) (node (lf 14027202705) (lf 125907840344261) (lf 111225898279994892218925104) (lf 13892911144)) (node (lf 8117414157133615939724) (lf 101553901283135817486237712) (lf 3178761) (lf 16107044922)) (node (lf 88859811084653856798556166) (lf 53332555817045) (lf 3375433) (lf 14362329174))) (node (node (lf 10000375941) (lf 33539064438813) (lf 136905372803303) (lf 16107044871)) (node (lf 117108525703317) (lf 7896134315035445444742) (lf 16712016089) (lf 116559775957036)) (node (lf 53330676293663) (lf 118761551593620) (lf 3473689) (lf 13423370312)) (node (lf 1400875) (lf 53332690001951) (lf 3424599) (lf 1400875))) (node (node (lf 40134925950981) (lf 69823350956063) (lf 1941613) (lf 116558433779736)) (node (lf 84023517546408279781031942) (lf 8560262142083443753096) (lf 14093889002892771967038) (lf 14227767348)) (node (lf 2617548835) (lf 48934106603545) (lf 3457321) (lf 116561655005256)) (node (lf 16040452263) (lf 9445746397716005191840) (lf 3539303) (lf 16040452263))) (node (node (lf 1187975) (lf 12953559217) (lf 69826572574827) (lf 13892812828)) (node (lf 14563942553) (lf 15906480269) (lf 141303956250849) (lf 125356540198966)) (node (lf 95119098552483) (lf 136903762043081) (lf 3522871) (lf 16107823216)) (node (lf 7084346957107568115856) (lf 61029808136231) (lf 3219847) (lf 7084346957107568115856)))) (node (node (node (lf 1335431) (lf 136352328237224) (lf 62129454227497) (lf 1597575)) (node (lf 1220629) (lf 125908377247941) (lf 9445818464106941382832) (lf 125355600674856)) (node (lf 4228112411) (lf 8265082710607389065360) (lf 3211535) (lf 13087801408)) (node (lf 127005875298467) (lf 123709890928845) (lf 3490121) (lf 136354475212896))) (node (node (lf 13221798021) (lf 33538661785629) (lf 132506789388489) (lf 1032199)) (node (lf 954848893111279762) (lf 57729796874309) (lf 2105533) (lf 126455380754476)) (node (lf 35736342732817) (lf 1540282755513507910) (lf 3244315) (lf 14362894422)) (node (lf 96218878664867) (lf 123160269275294) (lf 3318163) (lf 96218878664867))) (node (node (lf 40134926082057) (lf 69823216705583) (lf 62129722466349) (lf 126454038577176)) (node (lf 6715326495144419672198) (lf 13826097346) (lf 70927023808577) (lf 15435874356)) (node (lf 93469629776035) (lf 48934106505241) (lf 3309873) (lf 126457259802696)) (node (lf 62125695688745) (lf 1876069) (lf 3441009) (lf 62125695688745))) (node (node (lf 1302663) (lf 565315) (lf 69826438324327) (lf 125354795368476)) (node (lf 32437539397651) (lf 778319) (lf 3195139) (lf 12214845494)) (node (lf 125905424130181) (lf 136904298930389) (lf 3522875) (lf 117661971955796)) (node (lf 34638307581975) (lf 130857454854342) (lf 3408255) (lf 34638307581975)))) (node (node (node (lf 873787397950718084) (lf 1414164371881811994) (lf 66528037642313) (lf 14228185172)) (node (lf 29139004497941) (lf 8412634141899923931268) (lf 991285) (lf 11275321384)) (node (lf 12819095707) (lf 51132995510293) (lf 3326223) (lf 116561118134336)) (node (lf 10920688686960707141640) (lf 14832804045) (lf 3293515) (lf 136354743648356))) (node (node (lf 581639) (lf 12684992669) (lf 128108474212521) (lf 94568200896536)) (node (lf 30238247673875) (lf 99135754527527676485877768) (lf 17248919773) (lf 12214255668)) (node (lf 53330676293657) (lf 122060287959238) (lf 3522845) (lf 15435874371)) (node (lf 59926403915789) (lf 53332689952801) (lf 3473761) (lf 59926403915789))) (node (node (lf 110512261243017) (lf 1581121) (lf 16175177933) (lf 92369446043676)) (node (lf 10330573015638421454868) (lf 5167947789) (lf 70926620958785) (lf 12214288438)) (node (lf 55528357404707) (lf 66526963769417) (lf 3473717) (lf 14228774996)) (node (lf 62125695672361) (lf 128108474179749) (lf 3539313) (lf 62125695672361))) (node (node (lf 5435957257) (lf 1613893) (lf 131957436039342) (lf 10470015004)) (node (lf 1286173) (lf 1827023) (lf 3318163) (lf 13422362682)) (node (lf 1026913085091496068) (lf 136903762026649) (lf 3440961) (lf 131955623329876)) (node (lf 1396149973036613654) (lf 1071984270166769830) (lf 3539327) (lf 1396149973036613654)))) (node (node (node (lf 4630814725) (lf 35738222026797) (lf 132506789404901) (lf 15033491552)) (node (lf 46732801155093) (lf 98530627489893313900199942) (lf 2039929) (lf 105564659515436)) (node (lf 1318945) (lf 119311307415701) (lf 3293463) (lf 126456722931776)) (node (lf 10920940892388331913224) (lf 1826911) (lf 3342673) (lf 15436071014))) (node (node (lf 1630343) (lf 35738356244511) (lf 136904835670185) (lf 105563317338136)) (node (lf 47832447000599) (lf 128107668971721) (lf 69826438225983) (lf 1597492)) (node (lf 123705863905425) (lf 999917878962077846) (lf 3326247) (lf 16644595832)) (node (lf 7449485359) (lf 106390194929471083827036192) (lf 3391845) (lf 7449485359))) (node (node (lf 9887797121270329483268) (lf 11806492703664705601568) (lf 130307497500845) (lf 10469457948)) (node (lf 10268893333) (lf 14832738501) (lf 17249018049) (lf 13893025846)) (node (lf 29139809902597) (lf 119311441764553) (lf 3408183) (lf 15034081376)) (node (lf 62126769446929) (lf 129757741613220) (lf 3449251) (lf 62126769446929))) (node (node (lf 11879456905) (lf 46734143692805) (lf 111225898279995991999184976) (lf 11274764328)) (node (lf 103914654638229) (lf 62128917192781) (lf 3482023) (lf 14362001466)) (node (lf 30239724216359) (lf 136903761928345) (lf 3547567) (lf 125358687682646)) (node (lf 12282306713) (lf 57731273498697) (lf 425991) (lf 12282306713))))))
set_option maxRecDepth 524288 in
private def p2305139 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xca41a18373011e1d5402786d51182154a108c8c30ef61d0c3b682cf04da1d0c3b688c30ef61ecc3d287bd0642129c108455382c214160f5855301b908461ec821084b71ecc3d288c30ef612a41b087870686045c32a80690eda1d0c3de82cf0e16080410386ef0daa1c9411e80bf118207cc2ae85050a4215cc06b825f04b6023c26c81c906521e8c17082d90921045e36a81170e4a0824473483b853a0fa208bc6d504ae045c109c49b0f31045e3b6874311861dec3de82cf0c62116c147883b06520f7c05380a3114608e2034c11f0eda1d0c461877b0f7a0b3c03486970f661e9410582070caa1c9409b81170f2101a603486ef042607f444a48e7892e1e92109c7430eda0b3c461877b0f7a047c03486ef11ce19540c98725026e1e4407a836f0425239e10188958f4a1ece24b86d480d3064c3b6874311861dec3de82cf03da01a432a807304db0a3c108c79903d3126c36a411d86ee083a039c32101c60ca2034c11f0eda1d0c461877b0f7a0b3c0688069096601cc33b812d0f22084408bc36f01eb0f3416c832080e71ecc106406981a2047c3b6874311861dec3de82cf10760b7444a82e708c20b841908329023a19dc0528107041a03d40348073022e07a208ec11f0eda04ac09687250f220d741e483b100d201cc08e81e983d209b208cc11901e91ee628280bf0f71239621484a88bc317842a344ff89fe151a16ec2dd05b612ea3e1c7c3033d15162ef854491c7026446348e18ffa0f0246fc19f04c61f0e3e1854491bb0c0409b82b904c6236e3e1858a91b30c041e048d78442235a2cac5950591235e095825e91ab04dc0ee804f033e03742a385d30a4d234e1a8827d06351ece3d988d1846a12ea467c4df0e49231e09688c6919b0de4465c433095123261aa88c7809e0372462c23309be12ea461c49d0da923063b687430436089411186770d6a1ecc45fc461097522f622d83da91770a3c1ef48b9843e097245bc17f049207c2294c5bb0a511f463e185248ccf1094333413b82761f4245ac357094122ce20d8301056d22c61ad84a0915f0a9421183f4915b06040f848ab806600d40fa48a988420fc23e5c2290f95229e0c0840b0335229644a82df059d169612184d304b90cae1c8836f065505e62f685a482eb05d40048178914705c40b580169143108c41547dd8fba0c8244fc16f05260f72333c16907b517ae2f585ed0aa1198e3338663059d0f961f284c2913b02a4193489b8196214a44cc469074a131a44bc1df060a121a44ac4bb08ae0b3a3dac469080a1ed2449c6d302c21e5a448c22b10bd223e12681f2911b11a423f45938b260b2212dc21d04b5222e38e84510e4122262b985050ad2085a443c3a50989221624b865a910714142f584c4910310e4254487f893a1a2243ec21d0cfd21ee24b863890f3087431e437b86160dec1e64877892e214243ac229043a1a72439c21d0cbd21c6144839b064121be3cb849b0da521b633a886b814e21a61cd832490b32164369486790ae1b1c432c4990d99218e24b867a8a6b17a429a486188b212ea41bc1e3106d050e1e283cd022a050a42fc82d04c9217624e864690b713742544859893a1de242bc49b10ab12743b945e189fe178212dc23d04b5214e152833c90a31254363484f87e21b3a426c45107b5212e24b87529093126c3a6484789261b32422c49b0f2d210e26e871a908313fc2ab483f85e60bd416245378a0614da2dfc49b0d59147e2f485be89ef13dc28f44fd89fa16d241ec49b0d1d20ee3de84ba9073126c326483788b2124241ac16d1051146e28d852d8bce14b2419c4930da520c624d867a905f125c34a482d83d61edc2ba482b85120f72414c45d07b5209e0b683dc8e571cac00b482586160b12411c4970ca5081610582050e45208614483d880eb185c3ab80748deb1bd43048016903f10dc1ec481d89ca0f3240dc6850e9a10c43a848198d76137c369453b8b9214ea3f1c7e304b9205e21084a8902b1fb42d8481388b60f7c16f84ba902307d4407c7c70a8120360f980d7101715742f6852090130904403c4d5074a13142fb87bf0f99201603282c90a1e179c2c94803885a12a2400c36f0fff0e4419247cb84861f2c12e47fd8af616e62dd85b88ff7120426085cd8fda17323fcc2e5059d1f8e26187d58faa17aa2bec57d0fc613122e1c5df0b85159e28185668fef08ac3fac13104bd1fce22e816d0fe310d41ed47ef871604c41dd47ed8bda17aa3f5c5c30bbe17c23f2c7e50d8117762ef85dc8fd310941f847e789fa177425047e58e8a1c9c24b849b093a1d4c3a68747094a1f7a3f1c5030bed1f862f885618bbe15823efc4ab07b21f7614782ce8fb717c43ecc5df0b4d1f5e09b82628fab17b42b9455b8a06156a2a9c5530bd2148a3e9c0a306491f4609f80748f9f0194028850d0bca141a28bc58509f7019427d85168f9b04dc12f45c18bda17023e5c1f10f9315cc3e3c5ed0ab91f162ee87c38bbe15da076c0fd01f6017407780ed0f83000c03284ef0bce143a279c00309e313cc27847bf8a0615f23dec397059d168e2f485a28f77000c16484f10bb216522aac4fd0aa91ee62ae81f28f6f17a42a947b583020faa3d9c39d059d1ec606183a706611ebe17f838d07811eb614483208f571b8c1a586e48f531c2435987a1043e08f43d3c1d904b9) (ReplayFast.packedGroup 6 0xd4c027841b0602232415c83170781195620d8447090d19060e9821f11120972318c25703da0832313c7c7115918360e988b881e304b41c5835301e2238a2fdc4bb08c2187a27ec8ad101e066202ec24d00ba223a189c0150026177a157c4bb08c2092600a80130de9017602e81f0844f095c10641ef809e0d64459412989761184076c0150bf501760bf831280b71ae411386b90686196c02d837906ce1b24365838b09fa0e94461405b81320d0c02e83430d920d943658129025a0e2c04c80dd0a42148c29385030ad214d42d184ff0b6a03f418d83bb0782016c13782ef0d8217fc15781ef01da0924306461f802a004c2ec461b89be210a2d6c2eb0d81089e113865a8b43148429187c70ad214d40f8860d01fa05f402d80ec8667093402082c70f8e0ccc44742c78b4216c418d83c104ee0bec16343338092010c3e385690c350c4e0be855c85d7232c4334271889a1b320eac0d91016223a0e5c6b90042196a090c5650b1a0cca010c0990242008402ec0bf00ba148406c8129809e1b0202ec0bf00b9048604c84df09ba136c388871b0e420e2c096850f01e30c0428186548043026425486c1009e03c4096812102521b2c1e6802101b2148402ec7c70c81008617d83fb00ba008412688c28223121c2a285ce80bb013c2a0858703de0adc15c827105da09fc2ae817f03960672010c033009e02643e385690c1a22b428b82b70b2215240f7811100ba09fc0ad802082231af4361861e81e31b0402784a907f6026406e85210a46149c28187c70ad214d42d184ff0b6a0754365838b07820eec469831b01f60c0c180811104de09fc07780f103de0bac44783130b5a13cc310842d0c4d0bae04c838b063609bc1e082eb0c62092430f41ef82fa054c0cd41d58132013c06e85270a1a14842b487c707f60f3417d82b904fe1904286804f056e0bb413884ff006602ec32c824903de06740cd81d502a6157232cc60d115a143415b851703aa016c03d451785da145c1514641911e230a312c6250cb2087c32f463181320e2c1e0831b05d609bc2ae462988420f741ed82e100b11896110822d0d39187e306855c8c3718342ae817d03e1185e26d8613884e12a2308c0b508e9183e0ae819e8c1b06a410a42e585ca0b8419445fd8cae058433745fb8026179a2fcc273065117a61ac88d4802f18a400b45e58c3e17922efc5f90bbd176631685d88ba718142e945d18c1a17422e2c6010b89179e30b872a8b77186c2dd45af8c4a16ba2d4c6230b51165e31885968b2717ec2c9458f8bfa163a2b8c6110ae10b3e30982ce84eb00fc13a42ab85ea0aaa153c2f5054d0aa617a82a885470bb415142a185da0a8214fc2ed053d0a8e13882a2854309c4150429f84e20a7a167c60f059d005600a82ce8017002c167401380260b3a00bc73b002d179639980168bbf190400b45d98e7e005a2e9c6db002d174638780168b8b1afc00b45bb8e5e005a2d7c739002d16a639a80168b2f1d0c00b45938d06005a2c7c6a1002d15c6393801684eb09d400b42cd859a005a139c273002d13e62b884f88a7f15c429f45338ae214ca284c5710a110b262d782c880cb16bc03240038b5e000a28ec5d90a39160e2ec85828aff179c2c944ef8bce13ba285c5e70a1514062f28500804315fc01045498afe15222c5c5df0b1515ae2f4856a8b1b16ec2d445198b76163a03dc5d300f514562e985d08a23174c2e2450d8ba61632164c597059101ee28c807a80cb145403245018a1a019227ac51100c900862808020800713d400144f989f2000a076c22701d91fe645187f891ab106c46a455d80661572471c35111c5229613988a48f9f00c43e748fb868e23d207ac38f01e9225e26c88969133134444c447586ce214a0c4c0350311061e01a8186860f0bac183428384de0a0a1d6c2f108e90c4e17783ac80a300c402842a3806e0a8a150c03705410a7e01b829e818f00cc06340c58066031214ac2f3062501661398294807300e402c431185e60c42187c2f3061d033e01d80ce832300f40c843af85ee0eba14bc273052d11de17c847687630bdc1d842ab84ea0aaa153c275054d11e617c8478855309d415448f988d20faa47bc2a507dd23d605f83308a27144c03248f3817e1bfa277c4ef000523c60c0819a8bdb02d419e456f8afe15ba2b4c5ed0ad114be1cf888289e303cc00184f10a5d23be23283f88b930bdc17983ca867f0a9419f45138b92144a189c2db0625231e380870b074a1bfa3fcc8c70ff10a6613982988193032419d48ed81960cea3fcc7f9092123ae16f82db058123a60b281590d1d2306460841d080e1a42463c27304ea0b02460c68508121d3a451c2f905e6123a44ac0b50b4f0e7c19d416f82de0f6a2c0c5d90b0113f605f812d06620eec27e85a690830d9419d41b1836206f22ccc59905911f7e3e4825e8fbb0584207819e8f7b230c3bd47b386060ada32ac5b50781157605d80b70f81151e42085468a5702fc0f94525853a0fb2287c359118d140e2ef852484db1b5412dc21303d301a43b6874311861dec3de87df0fba128c44a40698eda1d0c461877b0f7a01a43c881e90f321f741b788948423140c29540698daa1ecc3d280690d2e096c21a8212822f143c03240698f661e9408b865500d21db43a188c30ef61ef4167870b0422116c17087990642)) (q (ReplayFast.packedGroup 6 0x1fb4459806891bb087446e4129843a1d5c09482370cd2025c095885f10ae054422e88af11fb01a4393877491c7137c26e84db0e2e1dc43bd8777043a077409b872704ca1dd42b985770fda1514459876f11c605440ac81610d4e23de387877291c71ddc38b81dd004e215c421874691bb13fc2bc825d048201a213ec49d04f901ee38a807a855f08dc15748d582b2009a066c0cd0679234e23283ee914715cc3f684c690531fb43184317862e1c0a1d5c8750d3a056442f4247848a091c27a43178df611741ec83db0492054414385e90ded09f6010831704fa1ae435b83ab0571112e36483650d950eae36883ab085a219a1d5c6d110ce16dc10d845100d20f64305824105b21224248846503921f8a13ec317004209f435b82b983fa1aea13ec6b91052077413e82b90436180436488a30ae615dc2bc87ed0a8a145446986cb11aa0de436082a7009e106c0cf819d028e0eac36a43f788b6182a1d5c17b0d861af412087270d9e130c26284650386119c1cf83ab07ee06241e484210a720bec366857f0896121a46ac3c7073e01a412084c491a7228c2b987ed04fa1b2436a88b38482221a451c21b03ba228a305c6c50c150ae60ee84bb088e01a412086c90e7e1a6430685730af21fb428a8887098a1b2c1cf83c707920de417d86c10836121a13ec1dd1166086c45185770b161b540ee82410e4e1b3c39986c1009e0d5420d88530d960d941e6881705f61b3413e82b89147228c12e48b9826e04ac33648b383ba12ec223806904821cfc34c821f0c1a1c9c2bc86cf0a2a1ccc360841b10a6121c36582fb06ca0f3239fc6c50e7e12ea444c6df002a002c00985d290a7077409b86a104c50c5e26d86d1062e1ae235fc3310baf05e429045d5860212142eb85cf0baa084435f431780420c5c40c40cd819a0ebc19b43179052077418b888910a522be21083da90a7137436586d50d9209041d2857d10a5222644481dd0daa1b3c234824109861f54429488983ba137436588af0d421b042148888915f214c451c2410da91a862bd85b90aee162c28186a091130d9c430c2a507ea07e419e485389ba098c09b86ca90870d9c45781f910a50c5e0ee84dd0dca1bbc09b824104c615cc2bb857b0fda140c2c585b90c620c5c37486dd1086217644386e2908710a426d82a508ef0fbc23b83f490830a9445783ef08ef071c23b4829893a18e23a1c4c10fb60cba2ccc3870712166239ac44708ca1202393c24104ba1c4e3ea86308e1f108441442fd86060bf40db470d89560f6232ac50d0a2a121c242844708ca0f641f7827705360aca318c46909850a8627a85830541187e1b388ca804300842fdc6fd093a1ae2124c00b0491008601088588b5b1dac25d84570b1d168611988608b1f002c30f45898ed61b6c2fd444f80ca144c2a68531035a03cc10c41b787460ea4402405b809204d406e4027809e106c0cf40218c621cd4010805b036e0174034849d06661a9c0ac80270abe16242f7852b115a223c0f884c509861dbc3ba80b502f60e7c23284750e8e013c23a874710820d0419d83f10ee20a6c1a1842711661dda013c3330d4e088c3ab87b70ad607ac01380970cd10cce3ab823302531b6c09442718016163a0e5c0130b5106de26f805d893a1c5a010c02100b70934467806880431d0c35d86d50d321b1c02e81cb0d9606dc36885b7043608d432d805b079a0c2c3608355004106de34c81d7036e14ac45686c90d9e0d9440b83cd078e12a413882fb073e0fec22741b78d32075c2b185610a2a17c4262839f078e0f2402d837905f608d40db86c083971a6436386c30d7a17fc02e83530b5a1b442db821b046a196c02d81cb013204b41c584390b420ccc06e45b78d8a12ec22b860a8b5b1b1c1a986990d861af42ff805d03ae1cec2d6852b115a223c0f886c90d9e02d405b80bb02fa11d4360804f01e2106c180865b046a12ec22384870b9e14542c585b7116604d428b45ad8d8e158c2b285610a1a14a42dc85f1098a130c1d483a3074a119c3648655062e1c3c2d646558d8a1b0c35e85ff026a045c2bf82d10c170054009800b0b89113e24385cd098906de32a84ba80f70054009800b0ba1017626f861b09b61c5c305870d0e261a7c39083530e4a075c39d805d089e14ac456888f03e21c6438f80b5016e05f423a8711009e106c18087270b6e13fc28a807b033e06dc24345b786020d4c2db85270be60f0446484c3070e0e2404e84670f75113e2b185650ac2143429485b90be20c5c26284c30e220e9423284690e321c7c069c2a508520fba02ec73b03ae1c4c386860b024a04d427d844f0a5622b4447805d0e32145c38f80b501a6056c23a8711083622cc0cf880b8a921642227c1d70e261c342b185610a2a17c426284c307460e941db846508d2119c38c871f0b32113c24383fb083623dc38847438d7620643628233118a1cfe36d8461002a004c2e24727809e223c05d835300ba145c04e80dd0e4e22ca39dc17f08da1ce60f887e109851cd642e8638804f08d425d821701d60414083802705ce004c05842af8df60aba399c4290e5f0d9c254472b809e077420d88dc8e4f143429342af8db60aba13fc41b0602011c13f82b88e1f0d9c36046db8976118400546bf8b1616e418b46a1826e0c5a2c7c013002a163a341c4750d81196623288f6862f) (ReplayFast.packedGroup 6 0x8cc2ac86f10a5204ac28780dd0e020d3c49a86fe868f1ae424d83db0e050abe149802b07c1010e4ae8043094a17ec157870700861ae424d8703062e12d418fc4330dee1084382826d049211a41eb832106860d841b786ff0e02231c14e84d10e850c5e08783d504910abe021842d12a9043e4a284ba8087252c37d80430c7a253438482af0bf6029c35c849b0e06043c38384db12b2114411c816b07b5043e021863d0bf6253438483770952010c31e894d0e120abc37885fb1296029c32f85550cfe1ae410186d703ba126c381808f09961374380870b0262043c1d5870502d61c3a157c0430c7a253410487088087010c4ae40b18bc608442874043863e1c1c1a380d11296010c05886f1055e132c26e8701026e155433f81dd1296023c35c849b062e0eaa198c13703ba013c180841b01ba149c28185150aee16d42428263097e0efa157c5550cfe07744a5808f095224d41b083670e021bf437b84d9026e126418085d50836232438187050caa149a058c0090022137c25483610161012626f86f080871bfc18f8707068e05142aa867f1296023c30386f30df20d6c36b870b055e132c26e84df0e02231c378813703ba0cc42eb84c10bee1efc108826301ba012412280430171175e232846911561c12198c3310bae035a157c0d1063e1c1c38580090022155433f894b011e12a40fe86b9015a02c4378839b06de077426982af0e0204dc1d5435b8dfe02fc18f8707068e034400480110aaa19fc4a586090e160d6c38288710aca07cc0fa824302f61bc41fa84df054e12a41b980b090e31bfc05f85550cfe252c04785290b1a036447a804f09ba1bdc1f5c37909510d6e202818108d207d449d83ea863f03440048011129602c41ad894b063e1ae424d88ff0e050d1e4a683470e110d6e26d84a8868f0d6c37b834301a20024008894b068e1bf435c80ad093621c4381434786a60d1c4b0435b86b60d641a7870912c31c0437f895f89ba24d22aac55512bb253438442498df6250c45d82488aab155421a89548aab15544aa49458df625122aac6b9093a1bf410386f104021b5c105863d1296023c37d889f12be05440b681690d3a21d437a81eb014a155432f82390aee04ac385824312ba097c38384cb12b1257e35c82070de2080436b83db109a1174383869d10ea1c2c4aec1d90486134c3e587e302f6119423483f10e09252e4a585fa92b71fb44434937853a24da4acc451114a0f624abc8ad0f92098a087c40503ba11a408745d5880a077426c81370baa11a4385494b92962556381849b0d711cae1ac872a92a70774013495186c20cdc19e894f82360eba1dec701060213640ee8131045609942bd85b907820ef41a4839f066e1bfa4a1c6fb12851f0e3e1826492971bec4a286fb1295253624b86b892970ca44a4c28f0491251e2288820928b0e5c124494388b6092247ac6ff118e23d2426c4311099250628a8578927f0d8419b492d8a5624b447d493d89ce12a4213843905511f3626a87cc8a17090c0f9410f8302090c13183eb0a2215e207dc39f023e0f1a02fc0fb01fa043c02f850b022d24ee2888562871f0c84192802d052d02f61c7830907990256021809501b902e605e80b90f8124e62b2858d066124de205818107da171c2b388ac856b102c14e82b504ee0f620e3c3a5098106461fa83ef038e064249ac365095124ce273830b06f20f32498c09902562322497c355053a02fc090c12103e924b62c685649257173424242318cb608c434c4929849a249e44387e10a55249636084290d9d092e126823f915a1f84318410b847e097c0858216817702ec125410581d60412491c1cd048a0972455c18f07e111c623884c28267076c0998264824b049405d80da8c0722ac301467983b219e2488c04b01b9051e0cf81470339243648683f08497092c0f9402180422444490c4970d8d247e12081dd043a0972076c75701d90c4e322800b0625247625d81cb8396246e228845b12171d9c00a800b1215072e3ca876108ae005400581ca92331b4422886cc9083116442049178d621144356491588c2182a489c1d703ba1a7a488c49500410126024813301b90c4e3228312921f11741ef490d82f605440cc47f584421fd2485c013002d2426120860c85ab0e1c1dd4031806600c406d42d385aa0b4c18d484188ba1e5229cc4ef0a71094621188408227044c128490785e20bbc260490587520942127c24f120311b426140218042240247ec68711f9240e24e867a91df11941f8453b898605ec477423d847a097c2b987c70ad21fb444781f1042a085c47184c5098602dc05d81c302960e0c07981870a7614c2480c87f0cf523fe22883d891fb002c00a80130b25238e12086308d43077409b86a104c90086010885891bb0efc23e84c68ff712141db84c68903119c224848084a3094426246418ed6116c2c7427d880a11a43fd410380820372010c02104fa1bf432386e10d8e238c08181fd0e2d04a611a866882071bf432381290eee040c43340ed801603b22f3c24111ad040e12b86fd0eae10b422884bb00d20f6c1ec8241005e179c353823902e61904008801501d602c417181028bcf00bc3ab81b902d612442f382d9002504a6363886703ba0874094881711f904a60ee81290d4e056410e88dd004e1d1c30f83790ede1dc409b82650ae6))) (q (q (ReplayFast.packedGroup 6 0xb2e45687e11131035606a875f0eb61db43b382cb0e8a0c7c4c442cb8eb603543af876d059625ec36f42cb874a1d9c295892d0ac21d5c2f8834711321d9206ac75b131e1c5417982f7059625fc322897b0dbe14ac05f85650a5217243a283790796047c09e8663012e126c06a8761008210cc41f45c9931e1c544bf8645069e013c06d80d9023e027c2e4836f0ead25ee4c781fd0e2924be4c78715125e07f436f492f931e1c543b6876709a21d7c4bf864509361d844be89930eca25ec1bc836503021d5c3a2892f0eb5264e3b6876705ee0bcc268875f078a0e444c8c49d0ead263e3b6898912c21d9c4c6c1dd13171c9c021494184521f8a242c941090925f6210897c93031db44c089898eca25f4210898789361d824c0c76712f3134c12580428ecf1d9c4bc876092ff0df44c0497b85ea0bdc49f897f0eb51d9e3b3876b05f20bcc4bd842d09b612223b5c76b092e1b12012c025007126160ac81ea868302d41a0498387220f124c0c1410b9125fe1bb83730c8a04843a2419b82c2066a02bc057107d25f617a82f907dd25ee0e5897989361b120b3c16902ce118a4bbc37906ca0a9a23fc30108fd25d63b9809f0c99197e06f865e912b1f1c3f6850b0ff7225426245cf8aee173c3fd826291771b440ee867a88bf05ac22f88ba92e71a340ee878c92e311ec4b6840d0d1d25be2308014927b1a34342868b127a1a4242ec6d10c621b3a200c85d0dc90ff61fe84010f2610143ca44018802103c3cd43fd8d1e1a4c1fe869092db25b4207841b0e9925b63ca84150ea1217e04b812b10bd25ae12187e292d30dac1bf82a68f6701343d9493d8d260c7c34b491f849a07c2444c3971111210e1b987ac8bc3106445885e1004d183e12182410dad12fe421877282bf1ddc4a588808237057c0aa84f2819f10543074007866e182408d84bf000e033a252c17b11dd114e22984a486630d64198447d89a211f248bc4d10c6108f6269823c91bb134446e428184de0a0217ec2ef05f91c0e178870287430bbc1d04455806a11522e6c4d10b990cc626c8330817300cc05c472b89b21caa0dbc2ef036d214e26c88528d431364350446b89a6247a1b4c3691135073e0e7846a8de70ff437945d589a617522a3c4d30a8d01f621c807c91c700fc49e43eb89ce0faa459c4d51165223626988e28a2f00dc28b484188a22232352c841122d168627185a084e31a94138458f8ed6163a155c03f05550aa601f82a892cf10140ee81989017202c15b496585120c9a3efc7df03e104860c0812092c71b0418f86c892c30874021495d8aee098a0c6c18d129d256e05585d892ab02ac05285c4929f10941fa47bb86c20332153c03f054d14961d283be891f08d41ce84ba863f100c23484d1063d062e0c583f086070c0c09c83c087ff0ffc292428184f60a043dd447988f2123a239c4651191091612284730985253612080429297136c3bb494989b61e324a3c71703b21a9a4a2c4df09b61c8249dc79b09d21c7a49ac4df0e2d24ae26a8886914b114445283de91f304dc46340458136011406e48f586ba1ffa14cc025053105de003801102ed028605080970c8d23260c6842b07e10c7e14e831e871f0d741c8838e8e4f134c39348c7809e0d6406e48ab8026002c05643b986020ee241bc4e1106d223620f83d890e30d8419247c18faa1f3222ac17f02fa1f020b8c1e508aa0f641ed849102e20b6402c47f984ee0c82090c0bf069e0a74090407d86f2139c18582c1058a009401c807d00fe1fe4499483b842217da3a1c4c5102a0eea39cc4e712691c3e05a833a89df024c04e84ee8e130fd41f7817b08ca1ce21d3c0a706450e861d383a110091c1e1b9888088d7101423584848e0711b423388048dff097c3e880da81670c0420180b28df70ff437cc46907d11bd61fe88f88de711a441d469d811e0c921f5c43907d5197e0c781fa877f0c041df4609867a0cdc08d808b019d173626385cd06b5181e0bd81d90f9517ee19e894f127d11f623e84c28bd317c444345d78ffa0efa2aac45d0aa91756122846d03a224ac26345b5848607c22aac16d115d151e12281d104c5130609c8262897f0c9c1928397052d129621683d905b2124424481c508f10f8621c872e87af025c28743bd92b615ca1d8c3f5029a06421d5c7fd04c50d6e180841b09090d1e1b988e4863f0fa42e185f1038d02ce268888c815f02bc00380b2863b0dbc25443178a8e009a157c3c5049304541d8410f89ba2332024c43307b1010e35c849b0e06127437e804302a20922021c6b909361c0c4a68709068e1084304843305521bdc24e86fd055e1c1c2aa867f1296012434e845d0086043c18f8233046e0e141c8831d0de20ef432f4043929a1c2435c849b0e060d1c21986f7055e1c1c021863d0aaa19fc4a5808f09ba137c1ad87008093253438486b909361c0c1a384330dee127437e85550cfe010c31e82af0e0e252c04781d7004e150c3db81eb043608a40248316868f1ae424d870312860d1c35c435b8bd21bc21a3c49d0dfa126c38186fb12920f62157c94d0e120abc37b84390d72127424d86fd128e1c0a157c043055e18f2021c04312961ae424e86fd0152028c37a42af8bf6155433f804f129a1c24021894b011e1ae424d870309b610b4228810f04360abc37a80a50cbe0d1c0a8817303d6) (ReplayFast.packedGroup 6 0x15cc3f688b3098a1e141cf88ec8a5f0c5403080f7014e14ba1b4c0cb10b108ee1148159105a2142065c36909aa032c24a8921014e125c02188851356090444d40e988ca131a065c36909aa03a403080cb10ee029c05480a3067a09d419d839f047622142be89908cbf13542f188850f7e264211dc23b0482197c382489b8faa1fd21b4c863135a03a41b484951242135445a849709261b3c4d586c10d9a17dc14484230f7e250c1ec4369935a03a403089a90196135445a849506d221a444d888506761bdc098898f073e09042be825e935b178c3df84d5135a03dc4a68990935b2214030886910ed26ae35c88b30d910da61b487469353125c36740e981d2091a091c92301ce097c0918264857b1c8438e888b0579263e110898e934f114415e45a7892e2162074c0e909e9045624b872281d3091403084d5022a1de4021824101d2037c0538675132215cc3f688b3098a169c3c240e987c6018402182410ef2135429780f7132215cc3f688b301d21e12297c77901aa0c9215ec42f1041045626a824500c20af406f84970cf61b1c35c8409014e090408a865b0d9226442b983af8a5e0cea15ec24507c6018424b867b0d8e1ae420481150d9203a606580e8822b13541a5809f116503a619e82a906760c9c15e83af022a03a216ac3a305a91be624e86ca8807100c37c49a580ba1aea4d1c49d0d91268621a886692c7258c368499f8442087432d499d8d9e12743ba4017863e005a123c2470f1d13d627a8722848b0c5424a8858836f1354261824508de06da4cdc23709b6116425d839d0f4d26663ea8056932f19d41bb8668932b1e141bb876e9327114421783da932304c43fa825f131f043435c48518452074c12e40e381f2085a030c1ff01c6018427ac4970d7501860718061048f125c365412383b6091a073c123025e13d2030c0e300c20dd4073885085db0e9419742a185da0a823e2c7ed12561cb226bc2410d71018603080e309ae0d0c24b86d50cf61b0435c865b083a090425087c50fe9073627a8247039a098a030c0e309ae0d0c0308237092e1b5433d86c10d721a6420e890913031f1425040619302263c030877a931f260407184d70686039c33d86c10d721b1c20e836309421b242ed89898fda22ca073c49701c50186073839b014e042403080730ed60b8c14b4987892e17124c0c49501c521d643a86b9043e1a62030c00b073a018408443bb824e0eea43ec87d0cf5250e48d83f708d6250a3b0c7610ee1038e0ff820301c50ee626883b8914b12743b847a5884211da071c9810f1e1c8c3d286950f0a135407189870f0a135402188b30bee1efc45240e38f1e1e944c087850e46135407189878cea010c12089838fea04163ea88b281c7038c36987230f4a1e3c26a89810f0a21641cd8043043a090445985f70f7e15bc02b8217023e04124c0c36b06c621624bfc76b108125f61cb831292f7116c00a48b5883a22d244ec293113924be0058013002a16a2252c1dd083613fc28a8199094a24ba4b7c42107e9256e232892e874f0e6c1d34959831e0fd2497c1dd06b524b6215843f055123661c888ab8ed60c82452c237008624243594873814a256a086c10d045621ca385c725043a1c2a41fc717043a1bf2086c6f1044a1982063c10d018d20ee30483268fcf0e5c3d347db88b6002c00980150b751e9e009800b002a1792209c41d08261d323b6c00b02e51dae149828f0ecf0b3c009801504e516be0098015001616ba0c4c53d03110a2e14583228ecb0aa419b476189321e223afc4d911b11d6e0ec813709b209923abc39700f51d1607a88fc8e731c6c0fe86e48e2b1d3c1a787808baf04dc2eb825e800f001c19e4041808225ba37ac04111491b7e02088aa8db701044ac400b8082002a009c0410025161602086da802b010400a413b808204ea151c585054519161128042805b0c8401683248b130e5c2c7451b86be1eb217ac2f50f2912fe2c482f98726163a063c08901e6146c06342f7885a1ce217ac4990eed0bce3c088710ee90a363ba876f0e8e12fc37040d58ef20e6c33a406d87360e5c33140578482087412f40418ed60bcc17b80410ebe137406a875706de260a020c06d05ea0be437a828d0ec21c543b6806d0ece0bd4179831f0e8a10fc02b8645026e1d6c1a6875706e60b1410080410dbe02fc12180db107622623adc7670eda1d8438a828d063e1d1402b86450eb61b7c100806c8eb70e9412188fb0fb6226202bc06d087e0dfc02b428d851a1d6a242c48504c51d86103806c8deb1d9421583ee8d8b08a43d3468780321f3a2c2c4f90b0901b603686868b9f0a7419745c983021bd204fc7e70be101b63b5809f0d8a01b436f84df13021c52036c06d051b0bd417b893f0eae035624e86c480db1d6c36289870406064c3b382f500da0bcc4be8765051a173c3af876d063e172406a87448b9f137404f428d813e0a3426e875e851b1b143b3876d063e0a322e4c76712fa10cc3b2831f0e890f2e2f885ce813f027c362434189a224a4021428d8e8a0dcc4c8409f931e1c540fe809e81ab0b0441f828d0071027e3b6809f0dbe0934021409f85ea0bdc06a833705ea0bdc06a893f0eae263c38a82090c8a027c497876d06860d9c3a2804f09321d844be876507960d0406c43cb8ece20a429040d581aa19144c782090e29)) (q (ReplayFast.packedGroup 6 0x45401bc061006e19f41218033023a0d140e6434b877a1fda1a2c24309aa21ac32b85190cf503260bf8572806f0324019811d00c200dc021860f10d61b240ca865a806f032401b84d5006604741a58243008621ac1dc85730fee11ac3358673074a185c1a281810ce10ee624d824309aa1f1c3f685b5115a221c261817b0f020ee43bf43b191420a9c3d2434b819200cc08e80610c1e0d2a1d0c2e108c50d2e1a584d505421fda1a5c86b0cb90a862b987ed08010326019811d10d6135403080c90d6e090c0a6829f8ae609fe3e387ed0a76010a0a6c9910cb50326019811d10d600dc26a80610192090c24d814d02fe15cc3fb86710c2e010c235867282ff090c44a414d848613541f1818104fe22b42b187c70ac214442b985f110a21314352839f127e0a6c15483ed07f61cbc26d88210f29032643584d50cba126c373889d0c1e17542b987ed09861314232839f127e0cec06485d302fe1ba4210881701be0fc4438814d096e0f6a0bfc3e30c620aa448d812f8866208201bc03700660474097824302fe0736345886b0cae065433f417f825e090c01b8033023a05fc3c2886b0cea010c0cac4d5130505fe0978243006e15f426a8033092607343bf8621074a0d2c44385f70bea17c43df85670b1a17740f888ad0f620cbc45a84a102fe0a840ca84c0839b124c12184d50d920d2c44385f10bba22d425086c107f61064144891907b104be01b803300c21bb433e86e30f56124c1d886e70dda13542fb85f10f7e177445a84a10dae1b741fd841912121a9441040378afa19ec019811d10d60cb42be80610da6124c35b8243006e1b3426a8610806f090c26a818108120e8445688b5110a158c3e38561026214442b985f107da04bc48384c5006e0a7c1d485830399184630888b50d9e0944360461190d6197a2eac4d50c1e268a2bec57d0066047426a80610a16090c2e6c49712c21e1444385f70f7e097c098886c8afb0184019811d10d6142c12184d50a9f125c33a851992c204c412f88950ae5142e24b86ec89f7127435d403380661aec019805c87731194454436b89aa1c4c3fa433f8e06130a01ac5f1122d00ce01980350cf507de308850a806b21fc019c245023a00cc1b584fb073e0e940fb876f0d8e135412180350af214542b987c70a1622b42da849b016a1dd40bd8773067e185c21087470eee256c1f841f789f60e941cf8131071612741dc85190486135436786c9027222ec13185730af607dc2dc86c106a30d443af4519848613540c080430f921fd21dcc49d09f6136c30b86cf074a1b242548439077113ee12184d50afa00d20dbc46903ba135413184850ae60c1417f87ed036d11d60ee84691146098a019c0330cd2127432d43b589b6200a1a2c969123d057e40b86ce80670dac12184d5048a04740198043068a17dc26288b3073e1dbc36383b50eee057c30b83b90ee90ed64c9846a868b090c3df8567115a1dd430b877708d61b1a019c24506d6135408e806100661274021834504860ed43e3857312120f2e09386d1076f136c3ec85b6876b22b409c4345874a1b24433804309aa092c0ee839f04860f2c23a85630f8e15cc13183b5076e1b3c3608421068911d638780428797094436743b9873e0f8c3b243458836195213fc1dd048613544568469080a15841e54033848a0dac12184d5023a010c26285f70ace22b4019849d02731b3c30b86d0824f08dc34c40338486135426285f70ace223c05a88ad116e00cc2fa858d0a321efc0ee846b04c6049c09c86bd0d860ee4364834505da1ebc13f82a087731b3c1dc847506a21b021dcc1dd0d7a1b0c36783b90d0511f615381908773090c26a841b07560c042e681270272175423384fb0b320ee444185b086d7018437080611365078626d836a80f3060448f406580f2019423e854f03c11fbe1d287ee93471fd436b49938ae61f1c387c70f111d25a62b085f109891fee0c0891f008514ee3fd888e83ef1fb43e382a5067e02d429d81f6876322cc36b4251854a108c12883b113250ffe0c083fe875707741d583be8f931f2448f436b885a1b6a097c1db025e098a01ac7f5008500ce019803503ed0c3e1ec82d9061d04761b58061023920ce41986cc91831dac194402980520a5a0c8c4210321091612288770ef11f661ce860a8df323043ce840b0ea50dae1b585e98df21dc2221c99b0d550dae1a1806108860dac1bf8969094e269426a89a30cfa090c2f487090cf917a6342868b09aa1a4414e82ed0fb217a24d1c9a30dc21dbc3a38243126e26d43ba49a3934626d6433819183220fd4004814d0c51268e4d182431365268e4d189b3133a24dc24e86c09367127435b47b3849a1bc23d7c1f103e6030422a43f382f60fca313c4950ee90e8612183a08887018410743a18c4e176a030c0610daa080c4d941cf853a0d2409881dd060209942bb85790af6162c28a85b90f660d6c24381cf077e1ebc22183a09367018447349b182d6243a030c1ff00c126be1448437058526b605485d892870f3c43349218f2e23b624b86cc848f091c357489b89361e22030c20300c11fbe1a287ee90b3126c38e46a989361e52297c6710ce60c7c33244f583ba1c9a123c6a90d460c7c358406180c2091a1b4c4970f1d032e3ab832480c313d406584d500c21b4c1b4852f0cea04c4021824100ae) (q (ReplayFast.packedGroup 6 0x11ec12f85750aee15ec29a85a30a0616e407e801d063506ae10d867b026e135407b8127008606ac36881d90eb608f439385730d6e1b3c3f68473098506ae021813706a6135436186bd0bfe136c12f82010ae615ec35b87c70ad21fb42dc80bb111e247c05b84c313560b5410b821503860f8407981ab0d8214c429985990606144a065c94d010e1b2c0f6805f0cf6091411486d106a613540fb865b01320e2c08185bd0b661efc2d180cb063609dc4338251886a209a081c38b013204dc1a984d505aa1fbc0df83c1039e1d7c36483050d820d9c21f80770a42040c16341f7810e07b402f82450452219c0dbc6cb01ee1b4433d813700861fcc43a823d0267080435b407789aa1af42ff87ed067d007600e8076825f135413181df025d017e0f680870d9604dc26a8193048a06dc10d805f11761b4413286a1024715cc3f680958d821b4426a80431356090431884c310ba249432c405f843604dc1a984d50d8617fc26d81f70cb602641c5805f1262025436083e10d921fbc2de85b309321efc29b85a3024603f418d858105ae0a0a02fc0990a46140c29a85a30aee03f418d826504be248c099801d05ae074c02f41f789b61354093804303a6090430685730aee1fb42a284c3135611941f086c1009e067c0cb83fb081605ec42741b7848a07b404386cb036e196c1c58229129a021c0fb86ca8453078443341b7848a07b404386cb076e25343688193117604dc1a984d50d7a17fc3eb88530ae61b040bc81b70d9e249423b829b054a0bb436441b789aa06da0fbc6d1032622ec09b835309aa1af42ff87d70ae615ec3f685b905aa0f0417f830501a507b603080870c71035626d8313073a115c25d407786a60c6c1e080dd00ee0b4c158830700a214242cf4087810e0172069c4c301aa1312043c5a700c212743238771026e1354069894b0eee010c12080570ae61fb444384c30ede119442b842d08a2187c244848b010e0c3a069c49d0ee2135403086470b4e07b433480970456010c12087f506d6065443385730aea1dd43b787ed0f6e130c0f5846502a2034c457862908b6002a0dbc1b708e907b64a681ed01ee12743b884d500c2191c09b85a7008620fc02b85730fda2234261877508ca07dc344823d11921b820fbc771026e135402b85730fda22343ba88870ede15dc2a287c704a2254c11481f70e8d09460a8816111ed08a63b8813709aa015c2b987ed111a15dc2a2828c836f10140db41ed929a018424e86470d4e08a43b8875b0aee15142b987ed128e03dc26a81370b4e010c393888709861dbc23281ed0dc209440c9823c83db1dc4114875b0ae61fb43ba85770a8a07b4464868902b20a364a9828c84a31b84323868902b208ec4a9895709361d1c3ba825112e90a363b8849b12560a32147c4430cd9084e206840f0f9d073e1c482ff078104be26a8263067e0ea446e40d587521c0a030c0d50daa018406a8791057a0a3c1058377025e1e8c26d8803042504be34b83770e161bbc39282f10d6a21ac33b849b0f3211740e7812f0ea9073e0ee84d9026209942bb85450ae61f1c2bc87410c5e0ab420d82cb02a222bc3cf82a90302073c0fa85ed0f0d0b2e26c82cb0f3e108425242f18d2e077426c83770dde056424d879905e219dc098889104ca023c2bb85790a8a0b2c3cf8421094a25943aa42f186ee1dac1d342cb8302259a026c04d08a90af606a88e6851f03543de426184861f1c3f683e50b69035606a86cb0066082c06a8368847f076439340d581aa1aec019820b022a0356019820b01a908b6297866a81ab0184019822d01aa08fc15e84d50d6e1b4c12182610cb604c412f85770bba0a3c36084930d9a0a241fb881e851f13541ab84a10822105c20386cd0da21b3c420828f0c150af6435898f0cb508fe06a822d00c20d8c35b86c9057a04c411f82bd01ee263a15ec22d062a0984442899684c308b405380d507362304419423f848613541de825e81ab00cc10580d5047e090c26a822d0b9a090c26a886b0a9d035611f822d062a0d8c24b899504c2265c06a80a7093609fe460879684c31354121834a847f0184285422d8066082c122406580ca130a0dfc3a90775019613183c1037e01920e6c1d90ebe1ff413040cb8d32032c32d411d911e1bc2086c2f105de131a07cc4970ef1032e098822d04bd00ce01986cb00661c6c08e81cd01f2134c24d80cb0f1103e60e6810d00661c6c34680610dca090c08e80f90f16185c4b9823f0d56126c3c4845d08421e9443588210cda0a9c115829f04b908fe12187cb1282126c0bd846511521e2207cc2430c3a1cc43ae8181047e22b43c6855f0f8e1edc2b5857310a21aac4cd866d04561c043ef8123042e03bc07c811b03d507360198368821b00cc2f440cb8f1a25244014037864e0a2415485fa806700dc35d827f039a00dc03086d9006604743d9886b0e321a0436c82bd0c2e1c8426880cb011e043444385f70ab6126c0f5871d02a20ec215ec719074a1c7c16588ad0aca16341a2871109360af21a2c3490b9d09fe0e6803700c21b6408e86bb068a1ecc13f4345899613442548721085a216213fc0370d02018408e8033039a1aec43586d90772023c086827f0aa2126c0f5871d02a2056434f845d06890ee601b8033039a1d5c4384345915e0f6c38f842d047e1c820e6c0370d76) (ReplayFast.packedGroup 6 0x90c129864b04a20ed4328425189aa0004323831f1132190c2fb82890f7e0944362863684a710d442d4219886a000432382010c76090c4af84a9076a2544265865104320aa40df863704530a7c362421992fa146a109c8390c71077e47a895f125a182206ac05f0c6a18e4000864706de0d841b9864b054e1354100863b0486126c326843501aa194426d83130e12114a06ac0010c8e080431d836f0c9613541b98361054e077c32781bf129e181c31b405f8c720354000864712fa20e443c80010c8e0ed432881dd0452192c26a82190c9e205c129805f0836084a129c46b0c79017e2bc85150aee151412984650956017a129c35b042508a64b084dd095220e40fb84210ca2193c10cc4f50c79084e421864283ef139c40140d58c720004323836f06c2192c32484d50c7a05bc45986330bee1efc23589090ca218dc11b80d483db11340ae85750aee15e428f85450a2a0f4c0cf82b1090d079e18f864883bf0d841b98649063e190a0edc3e9097a0cba0e1c7c70ad21fb448f82150986070c2228077075a14fc2e541cf893a12540e6c0010da5044e447824f00ee044c29e84f7042e0224062407780ee247a0e2c7ed120106fe2128834837313640e641b786be21820dac4d312d506ae129873a8347074c4a041958456217a028c4e100a105be1208194829b064c37c412387221f9a05dc2ad12e100a64bb88e2803b0b8c0144001800202ec091801d029a11ec426849d0d9e04e44bb81a1129d053600e81230002127426e80650d9d007624e801c813b134c362401d87c602ec0918435079e000418a809d08f6139c17b82ab12322134018816f08a601641bc81a30039027605d8123086a00044af82010d92053436886b7017e010c04e888c830f1274366415f8b56159c0adc88f00850536105863880a710b422884dd07b607841be88e301fa0c2c02940bb8176240a08bc6310fd61bca065c79309ea1e5205dc00109ba032c46680ba80a70b14244849100a606e40e281e6817700040658379062a045c03e88e30175045e00080cb093a010c26e814d0436088408b839502af12ec305846110e9053602184dd06f20ab4099c6d109ea249425440cb893a000426e831510ca03f403286d111761b3c065898a825f19cc27a867082470c544334117843618943318393117d043649887d10bcd03f626e81e1085a114417b82a707b60f6401780590612114c248847d037225640b940f3846e12ea032c065102d034e26e86b706fa057c4bc86d08197086c06586990d72267c1ca873e819706cc43a40bb86160de421c82c1058a039414c88eb126501f61bc88e300f902763f0888e812b04843734093915e1cd41f84077842a052c0c3406592ee1e9202fc421121a22ba02dc04f0339014617c85ac806310c447f401d887a209200dc40708161a5200cc29d080500060008257062a021c3654001862a091412b8061062a021c31c8353026e1af42ff805f02a2135426b80310cf6007411486d1000203f42b985770af61fb428185b905aa073c00d801901ba0144025809480a31354069401b888e11343f886cc8033095c0308315010e18e404e8093026e0d4c02f84d70062007411486d1000203f42b9857b0b7200642bc851503b2016c32d86c30d7a17fc26a801b060a120c23381b70b321b340ab84f88037095c0308315010e18e409b835300be135c018801d04521b4400080fd0ae615ec2dc84d5039e0b543f686bd0bfe034a00cc4d5039e0b5402880768003095c18a808700c218e4018867b00be135c00e82290da20d4c09b86c30d7a17fc26a86990002010c00d838707121fcc36680190ae615dc3f68503012a244406940198cf604dc36186bd0bfe1354131854703be034c2fb85f30422159c28a80dd0032019405d813280cb201438187cf0426112423f401b86a604dc00d400184ae0c54043805f00c218e426b8031003a08a4368805b0d861af42ff80430632024c1a9813709aa014403285730af615a43f685b9000101961a984d5026e1d0c1d183a900a2024c2a381170a5a13bc0798149043215b42b585b90bde019203bc1bf00ed016e1a981370d861af42ff80990716006e065801a8063095c0308315010e017c26b863906a604dc35e85ff09aa00c432d805b024e086c0ad815d02a603f402186cd0ae615dc2bd85690fda140c2dc89ab120a0b5408688c70d82025426d861e821b024c278821680b7095c18a808700c218e426b80310cb6064c26a83b70da222ec42981230fad00c61a984d504ae03dc04c838b029a016c0184103816e13c207ec13709aa1f340da8262803713541a9813700a200c42a385010a0e098c3a183a301fa16c42de85b30fda08442d184c301ba006c18d40fd826e13541a980510062151c1a881cf025e17dc108868701b9017e12b831500bd00c62bd85b9026e0d4c26a80cb0061016e09b805b03b6140c4ae405183be0c144708262803709bc00d81dd0e0609e4028400189861d0c1d483a305de11b40e7846701a60004227403186a60f0416a85730aea15dc3f685a30a0600c2065c4d507521d0a018c3530062043406e831b05a609bc15880d30195019626a81bf00c9032e183859d0b3615fc238850080bf07b404386cb00be0914065894d003b086c33d813709aa06ac32d801d0da2040c3fe825e803b0e2c04c813706a6))))) (q (q (q (ReplayFast.packedGroup 6 0x13408fc8490d810136000814d009a1a2c344887d023e05be34681538f8222ca08fc4db06de0e440da88fc809b0534026811f027f135409c411f88f6047c09b813991361b2a08fc11f00ae15cc3f6849b0efe22cc3c4411f8d921b2c0b7807782a6087c03b40bd810e1b1a026c04f029a136c23d8001027e06bc1b7839102ae0d3c026811f0256096405e83cd05f604e424d88010cde02ac14b832082731b3409c8153082a0a7440580ce809b00040d7836f009a055c1a7804f09b606f40e2879308160a74400808f01ba14840bc85c103b5071610e8391009e1a742a941bd8722182c0dac309055e03d20d7c2190d8d04fe027814d09b611ec433836f0722055c1a7813f023e04ac1e3839f098a17dc3df890902a6067424d86ad0d4a03ca0cec49b0cdd054e1e5865a827f0e4426d815300ae04fc12f414d829a00a40898163033a1a2c346887d035b0c041d285d6833b044c0ab804f0216077423585730aee1fb42a288b30fba1e220a6c14d031f20c4347414d809e219c0ab834f029a05962698162829b05340b1c6a90da105361c8836f09ba07740a6811f078e0e7c26285f70f7e11ac09f825c82af1dfc24d86c882a70e441b785770a061a7406e414d87220dbc26e82630ae615dc3f68503098a03741cf808f078e0f1419582d9010a0c420a3c0010ee105160008746827700043bb411b812e1412089c4d509a61e32085c6c90d960e9409b83aa81df1b2429286ca81cf156c0f540e584021b82071c2470d5502ee05d81dd009e22e413287c30aee05842fe85030f12025c47c40778cf61b3420a804f00ed037e0a98147032e0fec1f9814c80ef057403b40d98aee15e42a285150125035629080d881a71b041ac86ca805300a43a58029069a1d22049c1dd0842013c20d8953033a05440bd8092818b0e7c49f40c380021b1a060c12b012e20b412f40a98fda1f1c29d407783a61f0a02fc1dd03de236c3eb40538d921adc3658243100d01361b781cc808f0d84003402986b20d3c3be401984ae00a4369865300c2011c06180190f42017c3cb8893009a059434a830b0d6610f441b404d86e21ffc02680a909c20e440a8862d0da61e5c44981650d2a1acc190858f03c603d402981af0275014e00e829705c206f2026c0a31359006606181510052194c369825700c2011c1b8801907221f4c06985d900a61a54026884480a71b4c4498159051226c4359404d886e20aa00cc4d30052194c369825700c2011c1b887690c561d4c029896101aa1a5402180c104821bb402681bf0f3a21ac44687270cea17dc2f981d10f7e159c2b7851104be042c447821701ce03bc28e80190189013601480470da6014c4b080d50d2a194c12b806106e20e4402680c10dda010c120814509a611ec061862b0e7a1acc3d4816303b215cc39387c70ad21fb4089888f049e01da06ac0290ca6011c369825700c20dc40298391009a05144b084d3018618ac39e815910d6010c33a824108d615cc2b487ed042a085c12784c3088a06b4077811b0a95030601481ff0ca5013602687d30bb101de03b80c10a71030e01486d3108a035401486d301861bb41218653008e095c030839106e21f4c4b0804d0bb205a442687a109a6037c35981bf0f3a21ac021888d0cea17dc3df855b0ade097c07181ea81bf00a406a86d304ae194c030804707220dc43e9804d0bb205a442687a112c2030c37681d9036a11a43ce86410ccd035606182570052083a061c0290ca607fc0148653008e095c030839106e2030c3d6805281a702a414540c3808e00a412b865300c2014c02f87a109a6030a02fc39106e21f4c026805f0bb1030e029894d008600a432980470da6095c030839106e21f4c02685d912c21a540ee84f508d61f8c3ce857508ca063c3db83f903d60a9c04788f480bf1ffc02880a70472117c2c7404d85260132029c02910dd01360548322808f0914014c05f041600a4029825700be035403080e50406011c0698690808f095c03080d503ee095c026806101aa258426e810f102e1d8c39b86e90f360aa43a7824303ba169406f841b0ae615dc3c087c70a8a07c40f980c10186011c0cf815102b21abc22e876b07bd039602f80530052013412b806101aa0f8c4b084dd0406043c15480df03ee039433e86930486134c414857304be047c3a240e5931a1bac3a88783048624da069c4dd102d013612b80610cf6035410181f701a500a6014805f00a6095c03084dd07220354192892f01c203d2014c05f00a6126c0144047808e0132014c6cd0416095c03084dd072204fc10186b701aa19ec01486cf0272185c1a380e50d8104fe10d815681cb103c0ee84d30486095c03086c30d7a16942b9857903da1f1c2b487ed038a145424086b9123e085c10a84c502fa0e7c1c181ad078e0f142a6813f05920b44188402984ae018426e82030cf61adc1c880d5030225e4368802901be1b2435c891f0ac614441ff86c108720dec18580e50589037e47a80df06790736273861280a7095c02f80d5039a018400082030dc2094426e88170eea082c12b868900a625e43bb42518002086624d8772839b073436340d586fa018202fc63900be18d406a82010c76090c10982190c9209443278617037e205c3288637099613740ec86c50c961f2c2b983a502f61fb407487e884a3086432482010c76) (ReplayFast.packedGroup 6 0xe001801b07220d7445580288007007c3a987690e7a00643c2802900861b4c10e88090f1e000c02887a1039e134c0178779009a1acc1c8867508ba12fc2c7876b1156018c1e182e88007007c369804300521e143a987690e7a006400186b308ba08dc33a804d09a61e8400d83910b1e1dac18483df03760ba2026c09702560874120834f0182235c2b985770ad21fb428182150986011406e80d70382052402580b8800700a400f801901a2095c0d98239072a000c26584d30f4211442c7830900620e041e28249079900c63b582e902020ca2001c029003e000c00d802f0f421dac018402f8006010c00f86d3043a090401482a70f0a006404e81d90e4e15cc3ce87b9031a1bb200dc01f0489000e021801f0da6087412082a70f0a1d4c315873d00321a54027890903a6056411d81a30ae615dc048809b08ca1f1c2b4854501be14ac10a819f032e000c0d4801b031100a6437801f803203444a6801f005e00a41b0805304022544154892d0c2e02ec089804d037e227c021887500b2017c09b87cd0ae61fb40bf84c3098a1b74375869b08ca0e7c1ac81b903160cec1c28275011621c202fc9490dca08a435540598d961adc03287cc809b0064068801f005e00a4029836104022544154861702260a6c4a68043009a087444d87cd0ae605fc063404d82261b3436185ff0d821b4406986cb0d6e103418080a9009a161c32d82b307361fe2029c3610402077a014c02f003e253400c8059010600a4021805f03c225fc100821b00a603143a4877d09aa024a062c1e10436054c08240938eb21cb430c877d0dc61e0409b87cd0fbe15cc2bb8183030a1f1c3f682610a06162c44784c3098a011423783e705fa157402582b680bf00a415381130126017c10e80d9018a038c0d686e50a561f1c2b085730be2027444686ab0aaa1e2a071c21d0efa1b8c07281370fbe05ec4a740d9843a044c01482a7031a039406c87f301c503963be87810f9a1f5444640d9813a15cc2bd87ed0b72036409b83a511320efc3a740d990521e2a041c01f00b210d401784dd0639016600f8193129a006404180430402036409f847b00520314072821d00b203dc44d81370f9a15cc2bb87c70ad21fb43e285030c06085c2008905098a01141c187df0386223c0c1810281cb1b2436589290d6d036601481930226024c02f821d00b203dc44d81370f9a08f4150405f80521b04365813713562054077405980be13543be86e500b219b202fc0cd02ae02fc493805f0cd9033635b80c789361b9a062c6dd0e92249c3a54083805e007c4a6801909ba0dbc10080bb0086020c21d84a8817710ac254408387220dbc0b28082816f023c400408380ae020c36e405789ba015c295815680af1f1c2b085730be2217426280fb00ad020e37586e30dce045c3744059817e017a017c01f04ae00bc00080bd1342257a017c01f129a006412b82a7000202f43b786c709ba219c21a80e5106a14ac35387c70ae6027409d8031109a00bc0d08059129e114a02fc12b012e2032026c40d06020d6446b82210ae615dc2eb87c70ad21fb42c583a3123e223c10a84c3056602dc0a584670501007e4a6801901a2095c00f804d00be1a14000868906c2020c1da868d02261a4c09b8359060219ec10680cd008621f415480570bae10842b9839f0fda0cec26181f911dd0196054857280bf013400f894d0032034412b806506c2020c10680cd00860a6c15488170fca0ed4089804f00be1e34368813706b2087402b86ff0ae602d41d7405f80be1b2c06c846a81070d8446c4065809a007c12b804300ca0bdc03b406584ae019403bc0010179019612b84dd00ca0004363814d0eed01360c7801f0032034412b804d010601dc1b08617041a0aa43dd40778106013423d801904ae05143b0813709aa010c05e810d093a01da041c04d09b6007c00c80d104ae020a026c019003e2534063811302c6013408f8361017621a40478331027102ee45c81dd04c615ec2dc80bb06b2017c1df829b018902ee365866d045602ea026c11312da013417a804f039e07743b986150e521dc43eb813706b20c04395857911be0eac242827b07a214541d483a3112e1c0a063c01f0032034412b84dd01070d9443388f5071e0e44016832101ea0b8400e82d9097603fc0568143047200440bb806b010606c2026c1cf0e8d007e4a68019009a010c00f868b00021a2406381e1043605540b740c7803e000434481af0d26134c3458685069e1a3409b80e8803f0a9c12b800101fa00a405e801f03c2086c4bf810509aa1f34063857313121d22082c4db08a61e9a063c1e10436031c0a9804f08a210b408285730aee1fb42c582b50986234c3c541058bce183414740c7809e1cb430c86c90efa04dc3e686ff0ae615dc2b487ed0a06085c262890511f201141c18089012e13c4063817d0fbd007e01481130126007c36087490e96041423540938da21e0c3c6821d02a5007e085821d08d6007c27a85730aee15e43f685450a2a24ac049878a81fb03f40bc81af86de23620bcc001054e095c363813b0f4a053641f814c81fb03f40aac36f03ed053627a877481d31a2c34683a50d0a0a9c349893d077e10841f785b10fda03a200fc1dd0836013c39686190efa04dc180805f0e560cc446f8485003e02440aa8469054501364a680190086)) (q (ReplayFast.packedGroup 6 0x2f63c9809b0e3e02f433880c788a2138c24785ae81870e6c22884e311a102f63c980c30f3a189c05e89a70e9d030e05e874f013611ec367893b093a01dc3ba40bd81361c7c06180bd0d22081c062c0c10d9d030e04d84e30e3d02f636780bd0183125c3ce405f8466017a05ec09b0e3e10b4104864f025a026c38f86cf0176056435782330db5026e4d4809a81770d64027811a81730e5c2d740a981361c7a04ec8ab0f25026e001879e812704b408d40918b1216b2045c497108d022616780150016004c1398320810f12ec19482e500160a5a02dc8d900b501fe12680a880fb05640cc405b8e36014c392805b102e232c38f82a90e220c7c03e405b895a22aa029c9450d76016c340872109361c74216807f0686127438b870706ee0d84388863f00a61c6202dc72108761aec03f805b010e1c42025c04b026a036a02dc6bb10b2022438c849f040a18fc35d87250e4210ec03f82010db2127438b836f0e360e9405f834312fe016c38f40898e4210ec03f80890d75016e14e83350b56159c08e40558816016a029c04f128a014c02a408986ca0d84040408786e60de4040407f928a12a2035c07f00d60c3423c4083808e0d8430982a88103021c392407d92a21c62032c1210edd018624b800280bf138c37a405980f61d5c22d832900660f7a02ac591079e1c84445842d056a25fc38f405380ee1c4402980610e41014e2a4821100a6117424e871700aa198404b806480ab0e6c07940538d3e244c46a4019800600643bd40338d760454392805900fa017c38e80550d02013410d86bb011e0544019863f00ee07ac38885590aae14a427f80530cc2019628781af0e3500ce02a80650065016602a805909ba00cc467405980fa017c38e80550d02013410d86bb011e054431f81eb0ab2155c29484ff00b21c4402986610a1e186a02cc04d00be016438e407d8e42251402f871d00c325fc030407786e6232a030c45300f5017e02a802b079e01340ba817700be0184032c36f0766186c07080f500f5017e11b80ac80af1fe41e9405580aa05a4022405580aa05b40224055809a00ac2e880a50471014e0158151014e029431f85d1004e05ac4894041808212ea026c0450d761dac03d839708b622ac1ec84bb09460452022c8590d7500e61b08320806f0d7419040358b821ed2014c0030d66137c34f401b83ba10644c0825c8033073c4614003800200a400d80030da6258400c80350f1e010c40487850b12146a01ac39106da1eb2014c00110dd006e00081cf0ef10006001801901a200a40008367009a014c4a882a50036146c01b839707361b7a00dc00300020064068802906ce0134100805312a20a9414d8057087e1cbc265803500be01944b0801a806b1b3c36686b70d961b4412180348037090c06487cc8003000c014843f003600041a3803905120f6425b88428073000c00d8001008a0d1c265801900be090c03b81388037000c014843f00360aac0008373008a00e414481e1135e0b0402a8295108500e602f82430072135400c8077924e055a02fc05f019900e60018001008a017c00c877d0f161b9405f824303e615842f88003008a1b941218373005210fc25484cb0c622522000c05f00020064370876f048600e40a384d5124d017e1008028806b1bec2e18034805300640688227009a017c00180510072006401480770d1a1a4434981370cf6044c4a68043133218c203bc04d00be000c03b861f095a146a03bc0190072000c02f80510226253409c804302c607743eb85730fda2234017885c80bf00e402f868d0d160064021887d1011017e026800300be0d1c214807705121c3203bc003009a015c0b1894d0072000c02680570226019400c81dd0fae15cc3f6892b02ad019601c813880bf00e4001804d00ae006406882ab0046253402f868d0d161a4434988990bee1efc43e87cc80bf044c09c8163003207743eb85730fda24ac318878080470dcc219802280a3136c1f0404d809a00e60018039008b0de41c8802d805a0c8414287668073000c1bc84dd05d5008e14482c30582020401c80231055006e0018045003610fc257872e8037000c022801b0032034412b8001017a017c1068003008a095c00d8367000202f402b805109aa006410d80430482058c3e685730fda223403284c5073e0cdc152802e80cb0ab43678925036d014600180450002006c028877100bf016430f405789b61c1a022c003008a0dcc02b84330952016625c884280af014400c821b008620240ab4051803604e2026c25700ed011600d81470032086c021880900021dba014c429036d006e001810f00060de426e80450036000c014801901a201f4354401b80061374466800306f2137400d8045887e12a200dc00306f2137447280190052086c021801b046e20f4269847b03ba032c0b08195025d006e00d802f89361e4a014c00300520fac36840298186000c26e8347021e0e441bc801901a211ec269802900a6080435b824300ae010a014c47b0436000c156867b0266010a00dc4f50cf21c9a001c019003e1cf431587690ea61b4c00d804304820874001878f026e13541ac87cd0ae615d42bb857b0ad21fb43db85030b72085c10a8905098613140228029088a07041d182fd07820e14017814903d6126c047827e805f13c4279838d0b2900a6048808901ad) (ReplayFast.packedGroup 6 0x18c00780fd022900a63b580b3023e003c06480c3046a1dac0368329014e02cc08f8063001e00dc04781e902a20f5425d849700861a543298873136200a411181d7062e07aa061c76b018502ce3b580b30187198c22d83d9001e125c33a40b38ed600dc23d806d0652030c1ec83dd08b6059c10380b281871dac0368329001e030c064c0c507bd030e0b480b3892e21ca01bc76b00da0ca41e781cb07be0f640158037086205a4339890b014a00ba01bc3cf03961dac1ec800f006e034407380c3016500de3b583cf03960f640368329062a00dc0648651014e19ca08ac8230ed6125c2c4807281fb03dc068811501fa20ba08ac76b024601f419486df0012116c1ef84bb005608cc0b940fd8ed604b406283df02a2191405d40e7892e1e82059c76b062a11441ef811506521684015800902e5003e03182ad0ed60c540f4842d086a037c07c8037001e1a4c47e831f072e00e4345406383d2018c2168043086a10cc06f80f90ea21a14268824b03fa1b72031c76b00c6046c19440638ed6018c07b80b307be0c5401580fd015a039c0688169006e036442540fd811e004c1cb88ab10961dac03180f701660f7c0a881e901b210bc033835f092e010c3d08785044a134423481c70bd607aa073c76b00c603dc05983df00560c54056857101a2036421b803681671dac22d84b10026005400588ab065215c41ba80ac80c702cc06280b310961dac1ef815100da0ca404788ab03d2036421780670a360afc08b82e9092e010c3d086750f0a11a4268848f00c6071c01485f70446039a062c4970c8102ce3b5806d0652137c21986650156029411a857112f612ea007c0f909be010c3b581e9079e013c06280b300da00e407e800f046a0c7c3ed84ba81670d64027822507ae024c293815102b214541ef86b1088e02ca07cc123013622aa062c0430ed6117446283df00da048c0a8822506b2024a038c07101a203b437e868908b603e421684df08661ddc24787470cd2013c050822501221a9c46282df02060f7c1ac8151012502460eb8159062e008a038c0370c8e082407c405f82a2056402f86a6806f07a43b5811f006e10b421982090ca225f432188ab0072079c04d4037806e01c4062812b092e0242095c76b096a01ca01bc037018b21ec32940378ed6047c062803706ea12d43d6411f87b20f7422d845d023b00543b64037806e046e24b8588806f046c22d845101da0c4c4558209006d046e25d84df09c6031412288ab06ea208a04fc1e907f6095c30586c7072e22ac25d83430946132c03e84e310321b4406284690a361b2404f81c6822b045408bc4970b1d04561cb80f8810b043c042810c80630e6401840b7881602da025c359009501c6271807082270ecc276403d879200f2087c3c7007904361e2803c82170c2c01e4105861200f2081c393007904061ca803c8183139c01e40b986e200f2054c4eb007902761b2803c81370dbc01e4081827a00f203ec4e50079019e01e836d00cd01c6270807080ef0de401e407180e2125c001825a80eb000c03440718102216402cc76b00b100260088009015900f601e86ca80df10744584067824600b2024c1230b4101060eb807c807b0da401e88a4807f0a1c024403d893e1e44001871b0c36048c01f86ab1136082432580770e961e9c3b5845b091e0f64336803d01bd00fe11980410b0a23142f28461002500f624f8003012e1c6c103868d02b2008c027855709fe229c39c403786ea0312002c0050bf100be00282cc804708bc4c2400f846a0e6c48e400d800a0b3400689870b1d003624f809a800b030405c8005001e00342e28005001e003405480370006174401e8209000a003c0068067007a00bc2b8803f004600ee24d85a8805f003c00680050b2e003c0068005007a02a400185d1005e08242ef402f801e00340028067007616ec2c9809d0242040c017403b807a00fc01d83610679019e007800d000a019c038806f020201d2081c49b0b89040624e85c4807b02a4316402f8c4600f4017406b87c601aa07fc613005d03f61f1822c81f7064401740f587c60ff2079c477005d03be1a3802e81d322bc01740e58e6600ba071c617005d038640b802e81bf108401740dd884a00ba06cc423005d035e1fa802e81a70f8c15540cd87c60aa2064c41f005d031e213802e818b0f8c220403d815218b401f803d12dd0306007800d000a1744054809a817302a4103862c816f013c47840a9892e180204ec09d0c0218140fe84970c590276302807100de00f401d825503f5026e0018596806f003c002800d0b2d00be4ce802f013a1e2c054809b0e3e05041c8881d006e02743c58391064202a6017809d0f160df4062402f8d9e00bc060403785b216ba017c49f01521e7c04e878b018e1dd41b782070d22193c017874f009e07f41c884dd095200dc19687150dd202fc38280b703a900be063809d0f161dd40fe839109ba0dbc2548037065a0aac10386cf004600ba01bc09d0f161dd41b7878105e6032401b409d813a031c05c87748197145c0f740c7893a1b3a05ec16d121d02764ce80bd0f360274268879e813b26a43ce86cf018e1e041b0849b0139032630482bb0551031e4d480a913521e7438280c70c9e07f437489290f3d031e4d482090f3902f6367849b0f2602f404d871f0d9e031c33882250e09))) (q (q (ReplayFast.packedGroup 6 0x171c2b387fa805b095c492849f103212a2013c233007d004e001826c80170014000808a800b004c01b8013001600141cd8001109200561b9802c8027002c00286d300261aec1cd823509be0edc000805480270dcc04d8711046a0052002c0050002219a005c6c7093600c2002c005046a002a002c2ad000a002c0098027002b00741cd84df000212ec034801512aa118c1708039054e258c01d40278026000441940218222009a00ec39b09c616da009c00b07360ab4009801500020ca400e826b021100561cd8001010d004e005800507360ab400984df000212ec019801505c2115c01c82a70076126c010877e80770e6c26f84bb002a0b841908457094e03ca019c0a5015600ea009c49b092e00ca002c005001700040224005873601f4040803d002a004c044800b01361764002849712a900f61cd84bb05ba0b94173803d014a0464083405589760e84190404d86c207f441d403f8d3200042df4037893600ce00087968053000c36a40218f320c7c3ca401f8002067200dc0010d99005e103868903fa1b8400d81810412191c3bd801700520d0c00f83670ede0e9405f893903e9007e01484a7040e1a2436384e90e8e007c0ac81610d4e05c43b9401f803607f437082070d120824323877b0042007a00bc01b040e1a240fe86e10412191c00b8028804b042c16082c500d6009200bc077013a005a014c6c709d2200c10c401b81c61b1c10386890036082432381fd0dc2031c03b8011013a03ec0148772806300043b9401b818e13a400d86a703ca11642d0849105b603b200dc0e3068607f4370877b0dfa0934104864709d2006c3a380e50ede0e9405f89390a55006e3638223040e1a241048647009e006c10c40298e8e1054027876f054e02fc06b817b1022066a010c24d0df9007e0c080b7101e07c200dc6c7040e1a24104864700be07840498128802f01943a3401180ee0274153400f812e0242004c09b095100060f48009003e127c000800f040e017400b400f803e127c0f480010012003c36386890e2e004403880de80230024008801f093e07a400089350e2e03b4247866900521d1c1ec82df05b2082419984bb0c8e02843538267012212443bb400f803e127c0f4800109f6127400f800f0466078400888c509be07a4305867b0da200a424781030d82196c268820901e218e2007c01f0086127c0f480010022003c0a88009023a00a424e86c110321aec34c867b091e196c00d83d9095207f416f82d904120d0c35b84bb0c7209a4133804f0132008424881d50da202fc268844a80370fec21680df0da2075c00d402f841218e200dc49f00021aec00d802b83fa1ada014c01f002200fa00dc24d030213f2008c3f708b6002424e80ec801f003c24e801b003e07a40088003001203b449a88128037007c00d800f03d20044001800909660f6c074802900e21c5a014c49d001d007e00482448037002400d82070489006e0f480110006006a007c1e90022000c00b800e80371c8c03d84351179005e35d82070da5003e008804303d2000c004801710320fdc30586bb0da619ec24783df07b603a414382df052210b436088c509761b4434c821b03ae082435b867b030218e40578055001e150200bc1e90022000c35d81fd0da500460048876801f15a43e3888f049a247c05a8217042a05ec07581a7029e0234017400d923e07d4479863c80131dac00b800907be116c00980150016003403d800f07ed002600b801f0066218c01483d500620e5c00484bb09961dac0158329011e004400b801b001e01f401b802f12aa028c32d8639016201ba01bc76b00620e5c00b801b001e00a41ea80090976138c36884cb02a200444d8869903ae17840398638803700c41cb88ab068600a41fd83d5001212ec265804d0942178c3df849700520f540188397001212ec265876b065200ac0f486b912121a644d8802f12aa028c32d85e70c71002600f876b00620e5c194808f11560d0c01483d502a20fec0f4821b095e00cc0048059099e12842ed85e30fda1efc2ad81eb0d720904484801b04be130c12e81270da211940e4865b091a04c408240098ed600c41cb83290056005c11a823302e601cc0044033802e07a43698003001e1c8a00fc031072e00a400882ad002e1dac0f4849f003e10b406f80f900720164007896280631dac0158017002600540194029802e1dac08f4011802e1dac08f8029002207a4360806300c21c42008c76b07be00ac00b831501b210bc2198067006e004400a839711560ca41ba82bf015a00c404f402b8056002c1cb8328806f019c219842f01b21dac1ef8017062a00dc1cb88ab057e0ba40b981bb013f12ec089800f013d00de00b8013006700342e8800f0c1500a600b81e9079e111c22d81cb08ba12c40098015001623f413888ab0ae2075c06c843300ce0d7c32084cd0b760e9413e4017802e00a421b86c10ed602f400b8029086e1a8c0c983cf10361bdc06e81e90446018c11f87108053005c3b583d907ba227c22d84510962059c00988ab0ae20fdc1b980c4802f1dac01b83d907ba227c22d84510962059c009832904ea0fdc00680f30066005c01440378ed6037421881a507be116c2588013002a002c1948017001a17441fb8029815a03dc01440178ed607a4455832901720d8c05180170b75003e014876b023e) (ReplayFast.packedGroup 5 0xce0048001000e20f400c8001000e2124196800703fa00c424d8032803311ec00c800b8016005a00cc0c1013603fa004c0c1093e11ec21d820700a6002400c4025818200c4012401b8062006a012c077004900de0ac80368073126c0034037825a08bc05d403189b6082423d803100a500d624c801680671dfc04a864c8063127c03a402f817e0752016c1b300a900160d980048057012401f40298b4200fa00ec461007d006e0008212802f005c3bb40118f32000c38e400b893a001e00086cd093200b424f86d500061aec00386d1006e0044103867b041218e402781fd0d6e03fc1a186c701360d8436483a5017e006c0d986bf01b604b4005865a8037001c3688037093e1b5400186bb002207f435b82090c7203fc1b086c9017e00b4103867b009e0d0c00d80db0a421f1c0ad401b800e1b4401b801101fe026c24f86d500061aec1048639025a196c118801c80231b5424f80030d7600bc06880070da200dc24f86d500061aec0fe80010d9a00b415680110d92020c01e4011893e1b5400186bb03fa1adc0168121040e19ea003c02d055a127c36a80030d76001c054801b040e00a407081fd0022026c07d4029805a001c014401b800e00b400d802980521b3200dc0330c7200b415680cd093e1b5400186bb00361b1c0fe86b7040e19ec09086c90ed6013200dc02d006618e4003801b013a1b2401c867b0242015c35b401b893e1b5400186bb040e127c36a80030d7607f435b84690cf6006c1cf86b9049a01e43f084c88037001c24f86d5000600b401986390d7602a40fe86b70cf60484364804f06aa0ab4066847b00760ce408080b50cb600d404c80d4800f127c36a80030d7600bc00d803d0daa127c00186bb0056001c36483410da9001e01886d5008a1ae41b0832d005a0d64268849f00061aec0fe82070d6e19ec027824b000e01fc0d5804b024a161c065404586c21b5401684d1093e000c35d80b5067a0a6c0fe82070d6e19ec0f7858700fe010a003c36101a20ab42908527006a143407081ef0536001a016c6d50d8200b4022837306ce01dc31c86c70d920e9402b86b7017e057c47d40578daa127c00182b8808b1b041bf802c8053127c01480450136250a022c0330c7200f402b80450cf600e601c86d480af048c48a88c4808b013c091840d007e11340eb815d019e150c28f8056807b1264363403b821e0434042826905ba0c4201cc49f0006081c35d4037893e13a40144033893e1b5400182090d7500c624f8013103100b624f802d005300a435d402d8d8200b42748880805b1b0401686cd1196095c24f8818805b081c33d86d1005a07f435b86d50b92)) (q (ReplayFast.packedGroup 4 0x5a008c8ed0031003e0c0804080170044004c6cd125e00240c38773072e12ec01388ed0f2e001400580150f2a19343a6800f040e1a3a00dc74d0602008200bc0050246026c00b401980161e5a001c26d0116000a004c009003212ea004c235001100661ce8008802f0004016400d88260032009c097004500364b680050ea610543cb4007800e1b4a005c00d0932002a008c01d125d003624f820900020042005c0070936002c1bb820904da127c001805b0021002e136849f0006082438b4009800219bc00484930ce9002600f8006800b127c23d800500a6000c26d8068800b00240058005073600a2002c00b00120c5412b849f00090026000800b09d2005c383800b006207f400680070012004c31d86dd006e22240144013801600c40fe84e9002600340038009007219343cc877f0e9a025c1a6804f005e010a00bc0390cdd004e1f08082801711ec005400d8002081c01d4009800e003423d8009093a005a004c00d001200aa006c49f08f60032004c49f08f60024006c01300a500260048019001a10e4012805101a500360038001109200cc0fe8001018200c423d800d0dce1b8c0418034801b00f401980190012000400388e9003600c40c080b70a821f1c01f800d0f0d00fe06681fd0062011c433403d8012000401dc83d000d) (q (ReplayFast.packedGroup 2 0x1600284df124100164768005040e1e5a002c6cd092e1e5c00281fd0dcd001600b800b0f2e00240088447001e001434786cd01ea00340778854801f1a3c002879503ae1b3432688e9030e1dcc007806d04da134400a801a801f00143ca86cd002600dc2ab874d09fe003c077401780161e5c00488670966) (ReplayFast.packedGroup 0 0x808b000e126c00280030e39))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305139 : (runProg 6 (evenMask 217) (s2305139,get4 s2305139 0) p2305139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h58 h90 h92 h125 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2305139 := ⟨⟨⟨⟨⟨(R u1 Z17 1),(R u92 Z1429 92),Z2651,(R Z3904 u90 90)⟩,⟨(R u71 Z367 71),Z1728,Z2881,Z3984⟩,⟨Z695,Z2028,Z3338,(R Z4058 u93 93)⟩,⟨Z926,Z2273,Z3635,Z4142⟩⟩,⟨⟨Z61,Z1503,Z2675,Z3927⟩,⟨Z459,Z1788,(R (R Z3077 u28 28) u59 59),Z4004⟩,⟨Z759,(R (R Z2164 u105 105) u122 122),Z3432,Z4075⟩,⟨(R u92 Z998 92),Z2383,Z3707,Z4162⟩⟩,⟨⟨Z141,Z1557,Z2698,Z3947⟩,⟨Z509,Z1865,(R (R Z3232 u59 59) u61 61),(R Z4022 u90 90)⟩,⟨Z803,(R (R Z2222 u105 105) u123 123),Z3508,(R Z4101 u127 127)⟩,⟨(R u7 Z1145 7),Z2461,Z3784,(R u7 Z1145 7)⟩⟩,⟨⟨Z291,Z1630,(R u126 Z2799 126),Z3965⟩,⟨(R u92 Z584 92),(R u101 Z1937 101),(R u126 Z3304 126),Z4041⟩,⟨Z879,Z2252,Z3575,Z4121⟩,⟨Z1205,(R Z2593 u122 122),Z3862,Z1205⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u92 Z1439 92),Z2656,(R Z3908 u93 93)⟩,⟨(R u1 Z398 1),Z1752,Z2906,Z3990⟩,⟨Z704,Z2051,Z3359,(R Z4062 u93 93)⟩,⟨Z943,Z2340,Z3653,Z4147⟩⟩,⟨⟨(R u65 Z68 65),Z1511,Z2681,Z3932⟩,⟨Z481,Z1814,(R (R Z3099 u122 122) u123 123),Z4009⟩,⟨Z769,(R (R Z2168 u105 105) u122 122),Z3437,Z4085⟩,⟨Z1025,Z2392,Z3722,Z1025⟩⟩,⟨⟨Z158,Z1564,Z2754,Z3952⟩,⟨Z523,(R u37 (R Z1888 u5 5) 37),(R (R Z3237 u59 59) u61 61),(R Z4026 u90 90)⟩,⟨(R u1 Z817 1),Z2228,Z3515,Z4106⟩,⟨Z1182,Z2485,Z3823,Z1182⟩⟩,⟨⟨(R u71 Z320 71),(R u92 Z1644 92),Z2811,Z3971⟩,⟨Z594,Z1957,Z3308,Z4045⟩,⟨Z894,Z2258,Z3589,Z4126⟩,⟨Z1231,(R (R Z2615 u49 49) u59 59),Z3875,Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u92 (R Z1444 u90 90) 92),Z2661,Z3916⟩,⟨Z443,Z1757,Z2911,Z3994⟩,⟨(R u7 Z720 7),Z2060,Z3385,Z4067⟩,⟨Z964,(R u126 Z2367 126),Z3660,(R Z4152 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1540,Z2686,(R Z3938 u127 127)⟩,⟨(R Z490 u90 90),Z1831,(R u126 (R u125 Z3192 125) 126),Z4013⟩,⟨Z774,(R (R Z2193 u41 41) u59 59),Z3446,Z4089⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R Z2434 u109 109) u127 127),Z3758,(R (R (R Z1075 u69 69) u93 93) u117 117)⟩⟩,⟨⟨Z164,Z1569,(R u126 Z2790 126),Z3956⟩,⟨Z546,Z1905,Z3272,(R Z4030 u90 90)⟩,⟨Z864,Z2234,Z3563,Z4110⟩,⟨Z1191,Z2560,Z3829,Z1191⟩⟩,⟨⟨(R u71 Z328 71),(R u37 (R u1 Z1672 1) 37),Z2821,Z3975⟩,⟨Z609,(R u37 (R u7 Z1974 7) 37),Z3321,(R Z4050 u93 93)⟩,⟨Z909,Z2262,Z3613,Z4133⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R Z2642 u113 113) u123 123),Z3883,(R (R (R Z1363 u25 25) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1473 u25 25) u61 61),Z2665,Z3923⟩,⟨Z453,Z1763,(R u58 (R u57 Z2954 57) 58),(R Z3999 u90 90)⟩,⟨(R u71 Z746 71),(R u58 Z2136 58),Z3395,Z4071⟩,⟨(R Z992 u28 28),Z2373,Z3670,(R Z4157 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1547 u90 90) u93 93),Z2690,(R Z3942 u90 90)⟩,⟨Z497,Z1844,(R u126 Z3200 126),(R (R Z4018 u90 90) u93 93)⟩,⟨Z778,(R Z2218 u105 105),Z3500,Z4094⟩,⟨Z1113,Z2456,Z3762,Z1113⟩⟩,⟨⟨Z188,Z1626,(R u126 Z2794 126),Z3961⟩,⟨(R Z570 u28 28),(R u101 Z1932 101),Z3284,Z4035⟩,⟨Z875,Z2241,Z3569,Z4116⟩,⟨Z1197,(R (R Z2588 u113 113) u122 122),Z3854,Z1197⟩⟩,⟨⟨(R u7 Z344 7),Z1723,(R (R Z2858 u117 117) u127 127),Z3980⟩,⟨Z653,(R u101 (R u71 Z2000 71) 101),Z3327,(R Z4054 u93 93)⟩,⟨(R Z916 u90 90),Z2266,Z3617,Z4137⟩,⟨(R u92 Z1375 92),(R (R Z2646 u113 113) u123 123),Z3896,(R u92 Z1375 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u92 Z1430 92),Z2653,Z3905⟩,⟨(R u71 Z368 71),Z1735,Z2883,Z3986⟩,⟨Z700,Z2029,Z3339,(R Z4059 u93 93)⟩,⟨Z932,(R u37 Z2291 37),Z3645,Z4143⟩⟩,⟨⟨(R u65 Z64 65),Z1505,Z2676,Z3928⟩,⟨Z470,Z1791,Z3095,Z4005⟩,⟨Z761,(R Z2165 u105 105),Z3433,Z4076⟩,⟨(R u92 Z1010 92),Z2385,Z3708,(R Z4164 u127 127)⟩⟩,⟨⟨Z155,Z1560,(R u37 Z2703 37),Z3948⟩,⟨Z512,Z1868,(R (R Z3233 u59 59) u61 61),(R Z4023 u90 90)⟩,⟨Z805,Z2223,Z3509,(R Z4102 u127 127)⟩,⟨(R u7 Z1148 7),Z2478,Z3787,(R u7 Z1148 7)⟩⟩,⟨⟨Z293,(R Z1631 u28 28),(R Z2802 u117 117),Z3967⟩,⟨(R u92 Z588 92),(R u101 Z1938 101),(R u126 Z3305 126),Z4042⟩,⟨Z881,Z2253,Z3577,Z4122⟩,⟨Z1221,Z2594,Z3864,Z1221⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u92 Z1440 92),Z2657,Z3909⟩,⟨(R u65 Z415 65),Z1753,Z2907,Z3991⟩,⟨(R u7 Z707 7),Z2054,Z3373,(R (R Z4064 u93 93) u127 127)⟩,⟨Z947,Z2342,Z3654,Z4148⟩⟩,⟨⟨(R u65 Z69 65),Z1512,Z2682,Z3933⟩,⟨Z484,Z1817,(R u126 (R u125 Z3186 125) 126),Z4010⟩,⟨Z770,(R Z2169 u122 122),Z3439,Z4086⟩,⟨Z1032,Z2394,Z3724,Z1032⟩⟩,⟨⟨Z159,Z1565,Z2765,Z3953⟩,⟨Z529,(R u101 Z1889 101),Z3264,(R Z4027 u90 90)⟩,⟨(R u1 Z823 1),Z2229,Z3521,Z4107⟩,⟨Z1183,Z2486,Z3825,Z1183⟩⟩,⟨⟨(R u71 Z321 71),(R u92 Z1651 92),Z2813,Z3972⟩,⟨Z599,(R u37 (R u7 Z1962 7) 37),Z3309,Z4046⟩,⟨Z897,Z2259,Z3591,Z4127⟩,⟨(R (R Z1309 u25 25) u28 28),(R (R Z2616 u49 49) u59 59),Z3880,(R (R Z1309 u25 25) u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u92 (R Z1446 u90 90) 92),Z2662,Z3920⟩,⟨Z444,Z1758,(R u58 (R u57 Z2948 57) 58),Z3995⟩,⟨(R u7 Z723 7),Z2061,Z3386,Z4068⟩,⟨Z970,(R u126 Z2369 126),Z3663,Z4153⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u126 Z1541 126),Z2687,Z3939⟩,⟨(R Z492 u90 90),Z1839,(R u126 (R u125 Z3193 125) 126),Z4014⟩,⟨Z775,(R (R Z2194 u41 41) u59 59),Z3449,Z4090⟩,⟨Z1076,Z2435,Z3759,Z1076⟩⟩,⟨⟨Z185,Z1571,Z2791,Z3957⟩,⟨Z551,(R u37 Z1906 37),Z3273,(R Z4031 u90 90)⟩,⟨Z865,Z2236,Z3564,Z4111⟩,⟨Z1193,(R Z2564 u49 49),Z3830,Z1193⟩⟩,⟨⟨(R u71 Z330 71),(R u101 (R u65 Z1692 65) 101),Z2824,Z3976⟩,⟨(R Z621 u5 5),(R u101 (R u71 Z1988 71) 101),Z3322,(R Z4051 u93 93)⟩,⟨(R Z911 u90 90),Z2263,Z3614,Z4134⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z2643 u113 113),Z3884,(R (R (R Z1364 u25 25) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1500,Z2666,Z3924⟩,⟨Z454,Z1765,(R u58 (R u57 Z2955 57) 58),Z4000⟩,⟨(R u71 Z749 71),(R Z2139 u41 41),Z3424,Z4072⟩,⟨(R Z994 u28 28),(R u126 Z2374 126),Z3689,Z4158⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1553,Z2691,Z3943⟩,⟨Z499,Z1847,(R u126 (R Z3210 u122 122) 126),(R Z4019 u90 90)⟩,⟨Z791,(R (R Z2219 u105 105) u123 123),Z3503,Z4096⟩,⟨Z1119,Z2458,Z3763,Z1119⟩⟩,⟨⟨Z261,(R Z1627 u28 28),(R u126 Z2796 126),(R Z3962 u90 90)⟩,⟨(R Z571 u28 28),(R u101 Z1933 101),(R u126 Z3301 126),Z4037⟩,⟨Z876,Z2243,Z3570,Z4117⟩,⟨Z1199,(R (R Z2589 u113 113) u122 122),Z3858,Z1199⟩⟩,⟨⟨Z360,Z1724,Z2859,(R Z3981 u90 90)⟩,⟨Z675,Z2011,Z3328,(R Z4055 u93 93)⟩,⟨Z917,Z2267,Z3618,(R Z4139 u127 127)⟩,⟨(R (R Z1393 u89 89) u123 123),Z2647,Z3900,(R (R Z1393 u89 89) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u92 Z1437 92),Z2654,Z3906⟩,⟨(R u71 Z369 71),Z1749,Z2884,Z3987⟩,⟨Z701,Z2031,Z3341,(R Z4060 u93 93)⟩,⟨Z935,Z2329,Z3651,Z4144⟩⟩,⟨⟨(R u65 Z65 65),Z1506,Z2677,Z3930⟩,⟨Z473,Z1799,(R u92 Z3096 92),Z4007⟩,⟨Z765,(R (R Z2166 u105 105) u122 122),Z3434,(R Z4078 u127 127)⟩,⟨(R u92 Z1011 92),Z2388,Z3716,(R Z4166 u127 127)⟩⟩,⟨⟨Z156,Z1562,(R u37 Z2716 37),Z3950⟩,⟨Z515,Z1869,(R (R Z3234 u59 59) u61 61),(R Z4024 u90 90)⟩,⟨Z811,Z2224,Z3510,Z4104⟩,⟨(R u71 Z1165 71),Z2482,Z3789,(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1632 u28 28),Z2806,Z3968⟩,⟨(R u92 Z589 92),(R u101 Z1939 101),(R u126 Z3306 126),Z4043⟩,⟨Z882,Z2255,Z3578,Z4123⟩,⟨Z1223,Z2601,Z3866,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u92 (R Z1441 u90 90) 92),Z2659,Z3910⟩,⟨(R (R Z436 u89 89) u105 105),Z1754,Z2909,Z3992⟩,⟨(R u7 Z716 7),Z2056,Z3382,Z4065⟩,⟨Z952,Z2344,Z3656,Z4149⟩⟩,⟨⟨(R u65 Z70 65),Z1514,Z2684,Z3934⟩,⟨(R Z487 u90 90),Z1818,(R u126 (R u125 Z3187 125) 126),Z4011⟩,⟨Z771,Z2170,Z3443,Z4087⟩,⟨(R Z1046 u5 5),Z2408,Z3753,(R Z1046 u5 5)⟩⟩,⟨⟨Z160,Z1566,Z2766,Z3954⟩,⟨Z538,(R u101 Z1890 101),Z3270,(R Z4028 u90 90)⟩,⟨(R u65 Z840 65),Z2230,Z3524,Z4108⟩,⟨Z1187,Z2487,Z3826,Z1187⟩⟩,⟨⟨(R u71 Z322 71),Z1656,Z2815,Z3973⟩,⟨Z602,(R u37 (R u7 Z1971 7) 37),(R Z3315 u127 127),Z4047⟩,⟨Z903,Z2260,Z3595,(R Z4131 u127 127)⟩,⟨Z1341,(R (R Z2618 u49 49) u59 59),Z3881,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1469 u25 25) u61 61),Z2663,Z3921⟩,⟨Z451,Z1760,(R u58 (R u57 Z2949 57) 58),Z3996⟩,⟨(R u71 Z740 71),Z2117,Z3388,Z4069⟩,⟨Z977,(R u126 Z2371 126),Z3665,Z4154⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u126 Z1542 126),Z2688,Z3940⟩,⟨Z493,Z1842,(R u126 (R u125 Z3194 125) 126),(R Z4016 u127 127)⟩,⟨Z776,(R Z2195 u59 59),Z3452,Z4092⟩,⟨Z1087,Z2442,Z3760,Z1087⟩⟩,⟨⟨Z186,(R (R Z1603 u93 93) u127 127),Z2792,(R Z3959 u127 127)⟩,⟨(R Z567 u28 28),(R u37 Z1907 37),Z3274,(R (R Z4033 u90 90) u127 127)⟩,⟨Z866,Z2238,Z3566,(R Z4113 u127 127)⟩,⟨Z1194,Z2580,Z3831,Z1194⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u101 (R u65 Z1698 65) 101),Z2829,Z3977⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R u101 (R u71 Z1997 71) 101),Z3325,(R Z4052 u93 93)⟩,⟨(R Z912 u90 90),Z2264,Z3615,Z4135⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R Z2644 u113 113) u123 123),Z3885,(R (R (R Z1365 u25 25) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1501,Z2667,Z3925⟩,⟨Z455,Z1773,(R u58 (R u57 Z2956 57) 58),(R Z4001 u93 93)⟩,⟨(R u71 Z751 71),Z2156,Z3425,Z4073⟩,⟨(R Z995 u28 28),(R u126 Z2375 126),Z3690,Z4159⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1554,Z2692,(R Z3944 u93 93)⟩,⟨Z500,Z1848,Z3219,(R Z4020 u90 90)⟩,⟨Z800,(R (R Z2220 u105 105) u123 123),Z3505,Z4097⟩,⟨Z1125,Z2459,Z3764,Z1125⟩⟩,⟨⟨Z264,(R Z1628 u28 28),(R u126 Z2797 126),Z3963⟩,⟨(R Z572 u28 28),(R u101 Z1934 101),(R u126 Z3302 126),Z4038⟩,⟨Z877,Z2250,Z3572,Z4118⟩,⟨Z1200,(R (R Z2591 u113 113) u122 122),Z3860,Z1200⟩⟩,⟨⟨(R u71 Z365 71),Z1726,Z2869,Z3982⟩,⟨Z678,Z2022,Z3333,(R Z4056 u93 93)⟩,⟨Z919,Z2268,Z3619,Z4140⟩,⟨(R u92 Z1427 92),Z2648,Z3902,(R u92 Z1427 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u92 Z1438 92),Z2655,(R Z3907 u93 93)⟩,⟨(R u71 Z370 71),Z1750,Z2885,Z3989⟩,⟨Z702,Z2034,Z3351,(R Z4061 u93 93)⟩,⟨Z940,Z2330,Z3652,(R Z4146 u127 127)⟩⟩,⟨⟨(R u65 Z66 65),Z1508,Z2678,Z3931⟩,⟨Z479,Z1813,(R u92 Z3098 92),Z4008⟩,⟨Z768,(R (R Z2167 u105 105) u122 122),Z3436,Z4080⟩,⟨Z1023,Z2389,Z3719,Z1023⟩⟩,⟨⟨Z157,Z1563,Z2753,Z3951⟩,⟨Z519,Z1870,(R Z3235 u61 61),(R Z4025 u90 90)⟩,⟨(R u1 Z814 1),Z2227,Z3512,Z4105⟩,⟨(R u71 Z1174 71),Z2484,Z3792,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z319 71),(R u92 Z1643 92),Z2808,Z3970⟩,⟨(R u92 Z591 92),(R u101 Z1941 101),Z3307,Z4044⟩,⟨Z891,Z2257,Z3579,Z4125⟩,⟨Z1229,Z2613,Z3868,Z1229⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u92 (R Z1442 u90 90) 92),Z2660,Z3914⟩,⟨Z440,Z1755,Z2910,Z3993⟩,⟨(R u7 Z719 7),Z2059,Z3384,Z4066⟩,⟨Z958,Z2366,Z3658,Z4150⟩⟩,⟨⟨(R u65 Z71 65),Z1517,Z2685,(R Z3937 u127 127)⟩,⟨(R Z489 u90 90),Z1830,(R u126 (R u125 Z3188 125) 126),Z4012⟩,⟨Z772,(R (R Z2191 u41 41) u59 59),Z3445,Z4088⟩,⟨Z1050,(R (R Z2432 u109 109) u127 127),Z3756,Z1050⟩⟩,⟨⟨Z161,Z1568,Z2769,Z3955⟩,⟨Z540,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),Z3271,(R Z4029 u90 90)⟩,⟨(R (R Z859 u89 89) u113 113),Z2232,Z3550,Z4109⟩,⟨Z1189,Z2541,Z3828,Z1189⟩⟩,⟨⟨(R u71 Z327 71),(R u37 (R u1 Z1666 1) 37),Z2817,Z3974⟩,⟨Z605,(R u37 (R u7 Z1973 7) 37),Z3319,(R Z4049 u127 127)⟩,⟨Z906,Z2261,Z3596,Z4132⟩,⟨Z1358,(R (R Z2641 u113 113) u123 123),Z3882,Z1358⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1470 u25 25) u61 61),Z2664,Z3922⟩,⟨Z452,Z1761,(R u58 (R u57 Z2950 57) 58),(R Z3998 u127 127)⟩,⟨(R u71 Z745 71),Z2135,Z3390,Z4070⟩,⟨(R Z991 u28 28),(R u126 Z2372 126),Z3668,Z4155⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u126 Z1546 126),Z2689,Z3941⟩,⟨Z496,Z1843,(R u126 Z3198 126),(R Z4017 u90 90)⟩,⟨Z777,(R (R Z2217 u105 105) u123 123),Z3458,Z4093⟩,⟨Z1095,Z2444,Z3761,Z1095⟩⟩,⟨⟨Z187,Z1606,(R u126 Z2793 126),Z3960⟩,⟨(R Z569 u28 28),(R u37 Z1912 37),Z3283,(R Z4034 u93 93)⟩,⟨Z871,Z2240,Z3568,Z4115⟩,⟨Z1195,Z2583,Z3832,Z1195⟩⟩,⟨⟨(R u7 Z341 7),Z1712,(R (R Z2856 u117 117) u127 127),(R Z3979 u127 127)⟩,⟨Z652,(R u101 (R u71 Z1999 71) 101),Z3326,(R Z4053 u93 93)⟩,⟨(R Z914 u90 90),Z2265,Z3616,Z4136⟩,⟨(R (R Z1366 u28 28) u59 59),(R Z2645 u123 123),Z3886,(R (R Z1366 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1502,Z2674,Z3926⟩,⟨Z456,Z1787,Z3052,Z4002⟩,⟨Z758,Z2158,Z3428,Z4074⟩,⟨(R Z996 u28 28),Z2382,Z3696,(R Z4161 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1556,Z2693,Z3945⟩,⟨Z503,Z1861,Z3231,(R Z4021 u90 90)⟩,⟨Z802,(R Z2221 u123 123),Z3506,Z4098⟩,⟨(R u7 Z1139 7),Z2460,Z3776,(R u7 Z1139 7)⟩⟩,⟨⟨(R Z270 u5 5),(R Z1629 u28 28),Z2798,(R Z3964 u93 93)⟩,⟨(R u92 Z575 92),(R u101 Z1936 101),(R u126 Z3303 126),Z4040⟩,⟨Z878,Z2251,Z3574,Z4119⟩,⟨Z1202,(R (R Z2592 u113 113) u122 122),Z3861,Z1202⟩⟩,⟨⟨(R u71 Z366 71),Z1727,Z2880,(R Z3983 u93 93)⟩,⟨Z690,Z2025,Z3335,(R Z4057 u93 93)⟩,⟨Z922,Z2269,Z3620,Z4141⟩,⟨(R u92 Z1428 92),Z2650,(R Z3903 u90 90),(R u92 Z1428 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305139 ok2305139)
