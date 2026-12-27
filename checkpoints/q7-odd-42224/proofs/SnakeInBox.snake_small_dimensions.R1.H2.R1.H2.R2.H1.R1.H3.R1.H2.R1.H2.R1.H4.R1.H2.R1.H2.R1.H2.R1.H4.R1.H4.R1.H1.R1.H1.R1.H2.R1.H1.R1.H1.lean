import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2305139 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 1613965) (lf 100066832859176) (lf 141839281831940)) (node (lf 972865490711134344) (lf 7181492323) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 100617059377319) (lf 7986798647) (lf 100617059377319) (lf 100617059377319)) (node (lf 1499191) (lf 3227975) (lf 1499191) (lf 1499191))) (node (node (lf 1433745) (lf 120960776315028) (lf 1474612) (lf 1433745)) (node (lf 12819095703) (lf 127558852591782) (lf 12819095703) (lf 12819095703)) (node (lf 11678343330) (lf 17248919741) (lf 11678343330) (lf 11678343330)) (node (lf 4362412057) (lf 3391845) (lf 4362412057) (lf 4362412057))) (node (node (lf 99516071190675) (lf 14564384981) (lf 117660629778496) (lf 99516071190675)) (node (lf 123708011454617) (lf 62129722712109) (lf 123708011454617) (lf 123708011454617)) (node (lf 62125695688745) (lf 17248952513) (lf 62125695688745) (lf 62125695688745)) (node (lf 12685058221) (lf 3449251) (lf 12685058221) (lf 12685058221))) (node (node (lf 1237015) (lf 14832803997) (lf 131955757547606) (lf 1237015)) (node (lf 99517413499043) (lf 111225898279995991730552880) (lf 99517413499043) (lf 99517413499043)) (node (lf 106114751733905) (lf 3375389) (lf 106114751733905) (lf 106114751733905)) (node (lf 1153027620231151776) (lf 117657945423896) (lf 1153027620231151776) (lf 1153027620231151776)))) (node (node (node (lf 10872832132) (lf 16175079633) (lf 117659019165736) (lf 10872832132)) (node (lf 1946378259) (lf 107598382910851810972958756) (lf 1946378259) (lf 1946378259)) (node (lf 1035923583082487970) (lf 2097384) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 12752183446) (lf 3342667) (lf 12752183446) (lf 12752183446))) (node (node (lf 10805715085) (lf 103367511432038939215151174) (lf 125356405981236) (lf 10805715085)) (node (lf 53328528777241) (lf 57731273498665) (lf 53328528777241) (lf 53328528777241)) (node (lf 4228259887) (lf 1720445434319454270) (lf 4228259887) (lf 4228259887)) (node (lf 4362575917) (lf 3359079) (lf 4362575917) (lf 4362575917))) (node (node (lf 117110136283283) (lf 14564384921) (lf 1736788) (lf 117110136283283)) (node (lf 11208532131) (lf 1941733) (lf 11208532131) (lf 11208532131)) (node (lf 62126769446957) (lf 3227907) (lf 62126769446957) (lf 62126769446957)) (node (lf 4362592311) (lf 3359103) (lf 4362592311) (lf 4362592311))) (node (node (lf 118209782161559) (lf 6510338139) (lf 131956831289446) (lf 118209782161559)) (node (lf 125905692598437) (lf 958547) (lf 125905692598437) (lf 125905692598437)) (node (lf 434227) (lf 3473717) (lf 434227) (lf 434227)) (node (lf 55531042021381) (lf 94568469331996) (lf 55531042021381) (lf 55531042021381)))) (node (node (node (lf 92918464454789) (lf 5704933395) (lf 131952670539816) (lf 92918464454789)) (node (lf 1286173) (lf 129757943210180) (lf 1286173) (lf 1286173)) (node (lf 97318121824393) (lf 17181769944) (lf 97318121824393) (lf 97318121824393)) (node (lf 3691421737) (lf 3490133) (lf 3691421737) (lf 3691421737))) (node (node (lf 10134659219) (lf 999917878962077846) (lf 1490998) (lf 10134659219)) (node (lf 106113677910169) (lf 132506789404841) (lf 106113677910169) (lf 106113677910169)) (node (lf 11879702695) (lf 8657969249) (lf 11879702695) (lf 11879702695)) (node (lf 4094009373) (lf 3375473) (lf 4094009373) (lf 4094009373))) (node (node (lf 99516071190661) (lf 1008925627905638552) (lf 1884262) (lf 99516071190661)) (node (lf 55528894275619) (lf 62129856929895) (lf 55528894275619) (lf 55528894275619)) (node (lf 97318524526761) (lf 3449251) (lf 97318524526761) (lf 97318524526761)) (node (lf 106115691372703) (lf 3473791) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 963870386419851410) (lf 14967029918) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 125906229502117) (lf 13651122103079349665842) (lf 125906229502117) (lf 125906229502117)) (node (lf 417811) (lf 3440955) (lf 417811) (lf 417811)) (node (lf 21878325319) (lf 116558702215196) (lf 21878325319) (lf 21878325319)))) (node (node (node (lf 1155085) (lf 102762974726248130400632852) (lf 117659287601196) (lf 1155085)) (node (lf 10805829783) (lf 108203214782563847118798918) (lf 10805829783) (lf 10805829783)) (node (lf 1044931881915941000) (lf 1941725) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 3691323417) (lf 3408225) (lf 3691323417) (lf 3691323417))) (node (node (lf 46731190542357) (lf 1777753) (lf 125356540198966) (lf 46731190542357)) (node (lf 106113677893777) (lf 16175145129) (lf 106113677893777) (lf 106113677893777)) (node (lf 16040583343) (lf 2105569) (lf 16040583343) (lf 16040583343)) (node (lf 106115557138589) (lf 3359091) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 117108525670533) (lf 53332555767837) (lf 126458065109076) (lf 117108525670533)) (node (lf 55528894341157) (lf 16108085422) (lf 55528894341157) (lf 55528894341157)) (node (lf 132504104607919) (lf 3162383) (lf 132504104607919) (lf 132504104607919)) (node (lf 96718788228421268288176160) (lf 100065759117336) (lf 96718788228421268288176160) (lf 96718788228421268288176160))) (node (node (lf 88520954929289) (lf 9445746397715736690848) (lf 88520954929289) (lf 88520954929289)) (node (lf 8412526040113757855876) (lf 974951) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 103366241058964) (lf 3408193) (lf 103366241058964) (lf 103366241058964)) (node (lf 1810641) (lf 126454307012636) (lf 1810641) (lf 1810641))))) (node (node (node (node (lf 1204357) (lf 1941725) (lf 105564391079976) (lf 1204357)) (node (lf 972865490711117960) (lf 1876069) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 127005875314855) (lf 7986667575) (lf 127005875314855) (lf 127005875314855)) (node (lf 105015642742935) (lf 3342663) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 1433759) (lf 118761551593620) (lf 116560312827956) (lf 1433759)) (node (lf 14966579351) (lf 130857387475110) (lf 14966579351) (lf 14966579351)) (node (lf 1417261) (lf 17248788669) (lf 1417261) (lf 1417261)) (node (lf 1414164371881738282) (lf 3424613) (lf 1414164371881738282) (lf 1414164371881738282))) (node (node (lf 117108257235091) (lf 119311441764505) (lf 123158187999296) (lf 117108257235091)) (node (lf 123708011454609) (lf 62129722662957) (lf 123708011454609) (lf 123708011454609)) (node (lf 35737416605737) (lf 17248821441) (lf 35737416605737) (lf 35737416605737)) (node (lf 12685058205) (lf 3187075) (lf 12685058205) (lf 12685058205))) (node (node (lf 47832446984211) (lf 1810589) (lf 126458870415456) (lf 47832446984211)) (node (lf 125906229436579) (lf 132506789224625) (lf 125906229436579) (lf 125906229436579)) (node (lf 132503030800529) (lf 3391773) (lf 132503030800529) (lf 132503030800529)) (node (lf 1153027620231053472) (lf 125354526933016) (lf 1153027620231053472) (lf 1153027620231053472)))) (node (node (node (lf 10000343173) (lf 132506252353681) (lf 123156577386536) (lf 10000343173)) (node (lf 6107144219) (lf 107598678076773038304034852) (lf 6107144219) (lf 6107144219)) (node (lf 1384489) (lf 2097368) (lf 1384489) (lf 1384489)) (node (lf 12282282134) (lf 3375445) (lf 12282282134) (lf 12282282134))) (node (node (lf 10805715081) (lf 103367511432038939215151126) (lf 126455917625396) (lf 10805715081)) (node (lf 53330676293661) (lf 62129454227497) (lf 53330676293661) (lf 53330676293661)) (node (lf 4228243495) (lf 1720445434319323198) (lf 4228243495) (lf 4228243495)) (node (lf 4362575901) (lf 3424615) (lf 4362575901) (lf 4362575901))) (node (node (lf 86321931657349) (lf 15101272277) (lf 1753174) (lf 86321931657349)) (node (lf 11476967587) (lf 15906676909) (lf 11476967587) (lf 11476967587)) (node (lf 62126769446953) (lf 3326211) (lf 62126769446953) (lf 62126769446953)) (node (lf 516151) (lf 3383707) (lf 516151) (lf 516151))) (node (node (lf 118209782145171) (lf 6510338135) (lf 118209782145171) (lf 118209782145171)) (node (lf 99517145063557) (lf 958515) (lf 99517145063557) (lf 99517145063557)) (node (lf 3557187603) (lf 3506485) (lf 3557187603) (lf 3557187603)) (node (lf 15369674949) (lf 100066027552796) (lf 15369674949) (lf 15369674949)))) (node (node (node (lf 92919001325701) (lf 5839151123) (lf 105564659515436) (lf 92919001325701)) (node (lf 85837127663781805736230924) (lf 129757943210148) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 128104447402121) (lf 2105581) (lf 128104447402121) (lf 128104447402121)) (node (lf 3691421721) (lf 3424599) (lf 3691421721) (lf 3691421721))) (node (node (lf 10403094675) (lf 122060287959190) (lf 116560447045686) (lf 10403094675)) (node (lf 123708011454623) (lf 15638257833) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819243183) (lf 8657969217) (lf 12819243183) (lf 12819243183)) (node (lf 35738221977629) (lf 3408241) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 117108257235077) (lf 1810525) (lf 1966192) (lf 117108257235077)) (node (lf 29140078370853) (lf 7584211051) (lf 29140078370853) (lf 29140078370853)) (node (lf 106114751783085) (lf 3514795) (lf 106114751783085) (lf 106114751783085)) (node (lf 105565935485086) (lf 3506559) (lf 105565935485086) (lf 105565935485086))) (node (node (lf 1253401) (lf 1843297) (lf 1253401) (lf 1253401)) (node (lf 125906229436549) (lf 7852564565) (lf 125906229436549) (lf 125906229436549)) (node (lf 1482805) (lf 3522875) (lf 1482805) (lf 1482805)) (node (lf 1753287) (lf 117658213859356) (lf 1753287) (lf 1753287)))) (node (node (node (lf 24740957921293) (lf 102762974708232082422267924) (lf 123156845821996) (lf 24740957921293)) (node (lf 12819112095) (lf 108203214782563847118798886) (lf 12819112095) (lf 12819112095)) (node (lf 3020251171) (lf 1941693) (lf 3020251171) (lf 3020251171)) (node (lf 4362510377) (lf 3490145) (lf 4362510377) (lf 4362510377))) (node (node (lf 46732801155093) (lf 53332287348821) (lf 126456051843126) (lf 46732801155093)) (node (lf 123708011454621) (lf 1080992019110461608) (lf 123708011454621) (lf 123708011454621)) (node (lf 1450033) (lf 2105537) (lf 1450033) (lf 1450033)) (node (lf 12953559221) (lf 3391859) (lf 12953559221) (lf 12953559221))) (node (node (lf 117110136348821) (lf 1843421) (lf 131955623329876) (lf 117110136348821)) (node (lf 55528894275589) (lf 1974385) (lf 55528894275589) (lf 55528894275589)) (node (lf 106114751766697) (lf 3211535) (lf 106114751766697) (lf 106114751766697)) (node (lf 106115691421873) (lf 105563317338136) (lf 106115691421873) (lf 106115691421873))) (node (node (lf 720660063086346376) (lf 6913040483) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1368103) (lf 974935) (lf 1368103) (lf 1368103)) (node (lf 12617949348) (lf 3522881) (lf 12617949348) (lf 12617949348)) (node (lf 1941713) (lf 131951865233436) (lf 1941713) (lf 1941713))))) (node (node (node (node (lf 1335429) (lf 1941645) (lf 1376296) (lf 1335429)) (node (lf 1269787) (lf 107598678076773038304280644) (lf 1269787) (lf 1269787)) (node (lf 127005875298467) (lf 17248887001) (lf 127005875298467) (lf 127005875298467)) (node (lf 104465886920854) (lf 3195211) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 11678236816) (lf 120960574849172) (lf 117659824472116) (lf 11678236816)) (node (lf 14966841503) (lf 1908841) (lf 14966841503) (lf 14966841503)) (node (lf 8707709976289488486540) (lf 140753327849660) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1414164371881738266) (lf 3457381) (lf 1414164371881738266) (lf 1414164371881738266))) (node (node (lf 99516339626131) (lf 15101272279) (lf 126456722931776) (lf 99516339626131)) (node (lf 8264866511433774596240) (lf 16175177957) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 62125695672361) (lf 141303419248833) (lf 62125695672361) (lf 62125695672361)) (node (lf 1564735) (lf 3219847) (lf 1564735) (lf 1564735))) (node (node (lf 100615582834835) (lf 1826911) (lf 131956428636256) (lf 100615582834835)) (node (lf 99517413531813) (lf 974965) (lf 99517413531813) (lf 99517413531813)) (node (lf 132504104607889) (lf 3178801) (lf 132504104607889) (lf 132504104607889)) (node (lf 1153027620096835744) (lf 126454038577176) (lf 1153027620096835744) (lf 1153027620096835744)))) (node (node (node (lf 13221568645) (lf 5839167571) (lf 125355600674856) (lf 13221568645)) (node (lf 87421711769747) (lf 130307766132901) (lf 87421711769747) (lf 87421711769747)) (node (lf 92919941079177) (lf 1900760) (lf 92919941079177) (lf 92919941079177)) (node (lf 104465886920854) (lf 3391829) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 11879456905) (lf 119311441649815) (lf 131953475846196) (lf 11879456905)) (node (lf 53330676293657) (lf 15638257893) (lf 53330676293657) (lf 53330676293657)) (node (lf 7449600047) (lf 1720445433782452286) (lf 7449600047) (lf 7449600047)) (node (lf 4094074925) (lf 3457383) (lf 4094074925) (lf 4094074925))) (node (node (lf 99516339658901) (lf 14564368537) (lf 1835104) (lf 99516339658901)) (node (lf 93469629776035) (lf 1941677) (lf 93469629776035) (lf 93469629776035)) (node (lf 62125695639569) (lf 3350935) (lf 62125695639569) (lf 62125695639569)) (node (lf 516143) (lf 3408255) (lf 516143) (lf 516143))) (node (node (lf 118209782210711) (lf 6510338079) (lf 118209782210711) (lf 118209782210711)) (node (lf 125906229469349) (lf 974931) (lf 125906229469349) (lf 125906229469349)) (node (lf 450611) (lf 3522869) (lf 450611) (lf 450611)) (node (lf 15369543813) (lf 105563585773596) (lf 15369543813) (lf 15369543813)))) (node (node (node (lf 92919001391241) (lf 1744981) (lf 1409068) (lf 92919001391241)) (node (lf 8117414157133615939724) (lf 129757741613220) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 792726454291169416) (lf 2105565) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 4362526761) (lf 3490135) (lf 4362526761) (lf 4362526761))) (node (node (lf 84672462880915) (lf 118761685827734) (lf 117659958689846) (lf 84672462880915)) (node (lf 88521223381137) (lf 16175145189) (lf 88521223381137) (lf 88521223381137)) (node (lf 12819226795) (lf 8657838145) (lf 12819226795) (lf 12819226795)) (node (lf 35738221912093) (lf 3441009) (lf 35738221912093) (lf 35738221912093))) (node (node (lf 117110136316053) (lf 53332555817045) (lf 117661971955796) (lf 117110136316053)) (node (lf 55528357437477) (lf 7584211047) (lf 55528357437477) (lf 55528357437477)) (node (lf 106114751783081) (lf 3547567) (lf 106114751783081) (lf 106114751783081)) (node (lf 105015575691422) (lf 3539327) (lf 105015575691422) (lf 105015575691422))) (node (node (lf 84122774184073) (lf 106390194929471084095537184) (lf 84122774184073) (lf 84122774184073)) (node (lf 8412526040113757855906) (lf 7852564533) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7852171285) (lf 3350935) (lf 7852171285) (lf 7852171285)) (node (lf 1884359) (lf 123155772080156) (lf 1884359) (lf 1884359)))) (node (node (node (lf 148437157003280) (lf 102762974726248130400518164) (lf 100067638165556) (lf 148437157003280)) (node (lf 14966595743) (lf 128108608413863) (lf 14966595743) (lf 14966595743)) (node (lf 7181017131) (lf 1810621) (lf 7181017131) (lf 7181017131)) (node (lf 4362510361) (lf 3514795) (lf 4362510361) (lf 4362510361))) (node (node (lf 46732801187861) (lf 48934106603545) (lf 1572928) (lf 46732801187861)) (node (lf 106113677861009) (lf 13355938164705535475754) (lf 106113677861009) (lf 106113677861009)) (node (lf 35737416622125) (lf 17248821441) (lf 35737416622125) (lf 35737416622125)) (node (lf 12953559213) (lf 3424627) (lf 12953559213) (lf 12953559213))) (node (node (lf 117110136283269) (lf 15101304989) (lf 125358687682646) (lf 117110136283269)) (node (lf 95119098552483) (lf 111225898279995991999184976) (lf 95119098552483) (lf 95119098552483)) (node (lf 97318390276241) (lf 3244303) (lf 97318390276241) (lf 97318390276241)) (node (lf 869299194305052832) (lf 1245208) (lf 869299194305052832) (lf 869299194305052832))) (node (node (lf 972865490711134356) (lf 7181475939) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 56628540137507) (lf 974903) (lf 56628540137507) (lf 56628540137507)) (node (lf 12617949332) (lf 3547567) (lf 12617949332) (lf 12617949332)) (node (lf 1810629) (lf 94569274638376) (lf 1810629) (lf 1810629))))) (node (node (node (node (lf 1335443) (lf 62128917192721) (lf 116559507521576) (lf 1335443)) (node (lf 2080612379) (lf 107598678076773038304280612) (lf 2080612379) (lf 2080612379)) (node (lf 127005875364007) (lf 17181769944) (lf 127005875364007) (lf 127005875364007)) (node (lf 12752183462) (lf 3244363) (lf 12752183462) (lf 12752183462))) (node (node (lf 5436219409) (lf 1761367) (lf 123157382692916) (lf 5436219409)) (node (lf 35736342732825) (lf 62129454243941) (lf 35736342732825) (lf 35736342732825)) (node (lf 8707709976289488437388) (lf 1720445434319454302) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1548349) (lf 3506533) (lf 1548349) (lf 1548349))) (node (node (lf 117108525670547) (lf 123709622509721) (lf 131954281152576) (lf 117108525670547)) (node (lf 8265006124671624773776) (lf 1974509) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35737416605713) (lf 3195139) (lf 35737416605713) (lf 35737416605713)) (node (lf 532543) (lf 3416479) (lf 532543) (lf 532543))) (node (node (lf 100615985504407) (lf 53332690034775) (lf 131956697071716) (lf 100615985504407)) (node (lf 95119098552453) (lf 958563) (lf 95119098552453) (lf 95119098552453)) (node (lf 8855234388183685070992) (lf 3375413) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1613893) (lf 92369446043676) (lf 1613893) (lf 1613893)))) (node (node (node (lf 11074183301) (lf 6107603027) (lf 126455112319016) (lf 11074183301)) (node (lf 10604470418) (lf 128108474179749) (lf 10604470418) (lf 10604470418)) (node (lf 128104447402149) (lf 17181769944) (lf 128104447402149) (lf 128104447402149)) (node (lf 4362526773) (lf 3424597) (lf 4362526773) (lf 4362526773))) (node (node (lf 11879587985) (lf 122060287959238) (lf 105565330604086) (lf 11879587985)) (node (lf 106113677910173) (lf 16175145191) (lf 106113677910173) (lf 106113677910173)) (node (lf 11879702699) (lf 2105473) (lf 11879702699) (lf 11879702699)) (node (lf 4094074909) (lf 3441003) (lf 4094074909) (lf 4094074909))) (node (node (lf 117108525703317) (lf 15101272217) (lf 1867876) (lf 117108525703317)) (node (lf 1351717) (lf 1957999) (lf 1351717) (lf 1351717)) (node (lf 91880723694654925561987088) (lf 3416479) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 106115691372719) (lf 3441023) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 963857191877664914) (lf 15034212510) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 99517413499013) (lf 811091) (lf 99517413499013) (lf 99517413499013)) (node (lf 417827) (lf 3391803) (lf 417827) (lf 417827)) (node (lf 21878194247) (lf 1277980) (lf 21878194247) (lf 21878194247)))) (node (node (node (lf 92368641532036) (lf 102762089264516544363790356) (lf 116559775957036) (lf 92368641532036)) (node (lf 8117414157133615890572) (lf 1892455) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1044931881915957384) (lf 2105533) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 4362526745) (lf 3375457) (lf 4362526745) (lf 4362526745))) (node (node (lf 1220629) (lf 122060220711062) (lf 123157516910646) (lf 1220629)) (node (lf 106113677893785) (lf 15638241449) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819226791) (lf 2105585) (lf 12819226791) (lf 12819226791)) (node (lf 106115557138605) (lf 3482023) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 99516339626117) (lf 53332555816989) (lf 125358553464916) (lf 99516339626117)) (node (lf 55528894308389) (lf 7584210991) (lf 55528894308389) (lf 55528894308389)) (node (lf 132503030849705) (lf 3383707) (lf 132503030849705) (lf 132503030849705)) (node (lf 1581121) (lf 92369177608216) (lf 1581121) (lf 1581121))) (node (node (lf 119307280507029) (lf 9445746397716005126304) (lf 119307280507029) (lf 119307280507029)) (node (lf 8412490009117514285188) (lf 7852433461) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 93091568025196665124454420) (lf 3375425) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 22146793562) (lf 125354795368476) (lf 22146793562) (lf 22146793562)))) (node (node (node (lf 1302673) (lf 120960776315076) (lf 105565196386356) (lf 1302673)) (node (lf 14966579355) (lf 130857454854310) (lf 14966579355) (lf 14966579355)) (node (lf 11678351531) (lf 17248919773) (lf 11678351531) (lf 11678351531)) (node (lf 3557105689) (lf 3375461) (lf 3557105689) (lf 3557105689))) (node (node (lf 86321931657363) (lf 53332287332377) (lf 116561118134336) (lf 86321931657363)) (node (lf 123705863905425) (lf 62129722712165) (lf 123705863905425) (lf 123705863905425)) (node (lf 62125695688749) (lf 17248952545) (lf 62125695688749) (lf 62125695688749)) (node (lf 12953559197) (lf 3252619) (lf 12953559197) (lf 12953559197))) (node (node (lf 7822122132367603810436) (lf 1810645) (lf 126458199326806) (lf 7822122132367603810436)) (node (lf 99517145063587) (lf 111225898279995991999184944) (lf 99517145063587) (lf 99517145063587)) (node (lf 106114751766673) (lf 3326223) (lf 106114751766673) (lf 106114751766673)) (node (lf 1153027620231151792) (lf 116558433779736) (lf 1153027620231151792) (lf 1153027620231151792))) (node (node (lf 972861642219094152) (lf 6778806307) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 100616656707747) (lf 7986798679) (lf 100616656707747) (lf 100616656707747)) (node (lf 12148048020) (lf 3211591) (lf 12148048020) (lf 12148048020)) (node (lf 1941701) (lf 98967321215016) (lf 1941701) (lf 1941701))))))
set_option maxRecDepth 524288 in
private def p2305139 : Prog := (q (q (ReplayFast.packedGroup 6 0xbe416a8328859b0b3424b40e181c205ea1d6c3a900110e7619b82af855e0c221bac2cd0649046e08d81a2860f0cdc1578306844b007c0b34203840607fc112400186ea00021c0c3bf07010e161e28384868f0f141a342f187820bc21a5c3c706950e561ce839486bb0edc1d642f1877a0bc21a5c3bb05e10af61d782bc803b0d7400e400186960002147c2f3051d0f2e198848a86fb0b5413d829a868f0d1c0004011802204521b9c37d06e50eae01783aa86bf0f2c1af44b184ca08ba257c0e7022908c60348230895b008400f81d48957083410c446f8312061c033846e895307440e78024894f05841cd44a582b6077a172c2b905c90e260dd817883ef0e240fb43a38316062409b83a286870d0c122830a85630d041bd415f82be054c012414f829e0ac400e44a384960c2a250c27b05310da61b48176813f027c047412f86720c2a08fc12f023d0e96081818683f7001c01883a5031604dc0c441f983f607e4192449f866e0dea1dcc06b03150e1e1c381f6851f09ec10682ff04360a3c1c583cb077112760348234893707140c3449984920c2a24bc1bd06760c9224ac069031101e603c811485270b24149449381fe061a248c0690315123e0fe848881f30ad407ac3410611001607a800501f1123605e816103c50596033802482af055c012415982ca0564012448b85aa09ac1964489858e0c92243c20d04550e3e1e0838e890b0b5416e4385870a07da241c04d038605f2240c26b06550ea6022817c85cf0b9c1d4446f82020092027c04f04c2088222bc46f02ed10a622b842305e610a2188c0e106210d8e1e3836288af0bd417b845681cb0394188447d86760c2223cc449079309341d9c33b061506160808184875704cc1d1c09b00490e8607f818a830b073c0c2439b82aa00921c9c3b306df0f1c1d040df81be05ea1b6c1bb02f50d6e020817c862307040bd42e5866e0c42147c20d05e60bc20d9c3c10745048619d841e80330064185812108920a3c0dd843d03860fbc1ad81c1082a069c179844f00320b94190830908a20adc15a840508a6050c0e382d5066606ca1b0c12703b10d6e05380ab07ba0d5e127844c851f0a3c090844905e6113c00c8321061207d422882b508a605f422482f3089e08e400c82e502f611e414682d500620114020832507de0f74129825b089a094419880a9046e099413a8327062711ec1cb428f80320c2a090c0190402112c090834e84030904185412180e604841478227040210c4189831d83321012100c06f02f605f4064820085cf0f2c1d84121863a01541ee80190616092c120844d089606ec21e8019061608e418482a5038e0cd413582e70242114a1a8c01d03ee0d6c1e28384863b0c74147801902fe11b4133823307b901be0c3818b014201ba1a7c46d07b90a3e09281c1082a0a3c18ec1bb08790a3e147831d02490a3e0248125024605fc00380030032088411c824b049a090422683dd08960a3c07b830906f60a9422981c7066a09ac173428f86120a3c18e822486430ab4184431f873a0e6a174c24d06190b2e23d83b0803300640bac33b08790496024817c8033049400c83dd02ea0adc119417580320f740ba8421024a0b2c0768232859704940ba8321084106ce0ec8127065105d600c83dd0676067421e412786da0f22074c3c10755006600c833b038e10f200cc33b087a0ce400c844c810b06ec0be401980320494124830d055a0adc0fa8405032a08d403484308033049419782e5089609ac19583c906ae0d841bb808508420bdc2248337049a114c165822104a60c8c18f826107de06cc05581d9027605240a58175082a101404980e90032049a165c04f07de06cc05581d90292052c20a8405059603a415b8292810b112c172832f04d60cac1e7835107260f341a7836f07920d5c1cb812505d211f4224823b04560184042804d07de11fe12c80ab04e911f6126805504420bae191817c810b0bac0be817f034e11e401a8085034911ee1e583c885cf065c21882e905ca0cac1e78351072608ac030818b05ce08ca092c44f05e6112417a842108ea04941ee4475849a0c5602a828984be0882092c33b087a11dc144844f067610f419c844d015a0cdc22982f308920bd4210832f05ca071c18981a7038210540a481d906ee0de41ab834f07920e84194832b05aa09ac228844b04820492189c17b02fa012413342e785ce0b9407d810308a20b5414d832907560f041e74289867610f4119c1a1080908060078008824b0bd4210830d08ea0ce4226833708a60cec179844905ce0994135844b046608bc036829d030e0c5c189831502f6074c10f80cf040204cc09a81e7024a0a24161841488f3038c079800886430a4c190817a88eb0a941798449066e0cec229843d05560a9c2028451061a093412083dd03e611d423bc197086111d608182a088e708ac1e7847187820e4a1b6c3cb06ed0d561aa836c88df0d4c1b5435f87720bc21a6c01d069a0d7a1c8c24908950d4e1a98390824306841bd84048197049c09280cb024111b6126830a88d70e7c1e1c3cb07510e9600481090062062a1c6c003000e03da1bdc2b906110da61b483b707490d961aa837a86b30f1c1c64349800207dc1a483bf070d0ac61ac83c306c9099e06f80eb001108761588103022d085e10b82e90439095e12b826704e9) (q (ReplayFast.packedGroup 6 0xfc420b80ab02860cb2250c3350472120c0e3839104d60fbc05584da892705f40bd804100a201dc1c280088913093422a448584b200f4255422984d608a2238c471079e08421a3c103068e132a173c33508960fbc13582e68337108421e819b0809120601f846b80960022173c20d05cd10ee05a83a286b30bec22a4343800e0d0a121c2a106b100360348243001a0022173c03d05cd05860818160860f02f4058802485430a84183843b061609241ee443b85f6112a150c33b054110d601080c6878f112411d844a85430a8420783d9060e0f1c1248137099d103e17c82fd08750f9617e842e87b30bf417d8434878f0bf41ec42a1881e0c1c15083c704920f86034823505670c3415981f4878f0c1c14f83c685430f94159810307c204dc1a382a088d307ac10f43eb87d612821f0c2fb07c1111e17d8440881f111c17c840f03361112223c3d7053a0bec204819b08810a761248069061a0a7411a43eb898e0a7614e849087cb0be417d845e878f0be41f2436f83e60a8a1a1c10500dd0c1e18382fd05f210ec0cf8401056611f41a1430785f20dbc18382fb08be0914231819f081e05cc1f5806d078d0fae17c836f08fa139a1b7c307033e0bec1f5824506de133420443eb87d60acc184844707d60acc23e8173033a01b422143eb833e10121a1c19d085d0c1e09782f9033e0c1c207834305ca11a21a1c2f9060e120423143078686067c183434380e60be417d819f07d611ac09b834307ad12060b9806c88d705cc0cf813700da102a183c137060e10421f6c2b308090fae204813708bd0f1e15c8468878b0acc174400180020e0a0bcc0eb00a205e21cbc1d309250e3e0dd817b078a05f2026c04d071d0e4e16a833308420e4c1c384148727052420a43878586094415383c686df09140f942ff85fe13821acc2fb08490d1e12481f285ff0b541e3426384c61222168c01500f50a2e11d828a859b0cc424242a985ea0aa2145c33105fd086e179821a83f7000c0fd401182ba0042108c3350901083e19984ba83ef083c1088001070607dc0f784b6850f0ae4187401181ce00420b2c26b04d2059213ac2b708f9094e161825107260e6a113c1bf04c60c92036c06d02e31014054c19f084101b6168833104e613ac210847d06760adc159830b089e114411c825507de02a40b8844900da112c1358227072e0e7c13a825304a209f6166841484a30bd406c82c309c1089e23e82b308a20b5417c82b7089e0f0c23d84d9070e0f2a0b8c25507de11f415b844f0566114413d82d505f20bd419d830b04720a941398073042a00ec128822704b205c410b8187082a03ec06c82c309b211ac1434255867606fc1454217837a12920b8c27b05f20bd419881c5075e0f341e8835906de05c41ae821704aa0df40f481ef06fe0d1c068827c80db128412082b303ea01b20cbc3eb032e0fb2035c06b046d0cb619a832c85a310c40c98420857b0b4408e82bc886f10dc0cb844286d30b0c06c836909c111de23b843c89d710f4274c19d0841139e0ce844485cf02ac12c82e689cb072c1db4127824e0762196c1a70902071c1b042ff841a0bfc135848505aa03ec19644e3887e052420b448585f61212223c19d06760cdc22344e184f60a9c14342e785ce09d2117c2f9045d137e223819d085913761cc838a89b70964239448585aa121426cc27b054e0a6a26bc335076d1356082818a89a7005c040400b80fa002c04043d789a2100c0ce83d689a3066c0cf83da899f133c201818f0801133e0cd8191085d0a7e1598103053e040c17083370272061a266c10309970acc150413785660c3209ac135026e0332264c1b1034905860b08155095200940c6c0670319131e0348243046902e603d803702ed02be05c80af00491286120830c84430904110447386560c4c13a42cb85960ca2142c3cd06de0a121ccc47b07590b5e15b830c82d705ac1a342d385ae0b4c1a842e785ce0e621bec2a705f20b54250422f854e0df20b1c235045e058a196c18703160714030847306591316081818a84530834114422381d20f3c1d7400d80a6088c006807e8987081c1a842a981ae0aa2170c2b306110a6614c82e089470b0c16f42e786b2086214cc2e70531121607483cf07590e6e19884848517128c14584a9015e0e6c0ef44a3817205840f2449b8672128a247c2b706110fa619b83be858b0b142478290845f028c1374163848208ba0abc16302ad0f16007805e870f03ec24d416583de0e041c341078952061c0c4810702c90eb617d826b064d0e3e0dc817c85df0eb41f4405787f2015c1e2428b8952078210dc38f03660a2c14280cf05de05e401b821a878b0f141fc427f82de09fc1a5417182e208441a544b785a20a62233c1e5096e0782209c2c9058e119a1bac375082513060648186897f011425ec05700110ff60e081c307d10e16064818a839b073416b832884fb09f41c2431182f605f41fe83e7001e011418880088977071c1d744b9837a12ca25bc1d102b112d616a82f9064d09f615f827d050d0956107825504310b2e16582de827304e416c44b383ca07840e8815e891707141d7406d80da08d2154c27b05520a1a240c1c7076d0f1e1c982de80db01b4137822e878b011400443c184b2085a1dfc2b50611049e09383ae877b0c2c1ddc27304a10ede17d8480875f) (ReplayFast.packedGroup 6 0x12c1ec40b5800e0f7400681d708660bf402e400d87ba02f400381d708ea101c05a801b08b20be400640bd87ba042c00381d7017a006c021847508b20a741ac40bd83ae0be402ec01b0025012602e80490011001e05e800705fa10c205ec0bd000e0be4228829f080902f60d0800705420be417e83dd017a1074215829d048502f600382fd0862001c1ee82fb089601a4124823502ba07d205ac347026d029e10680a681570b0415e40878476021a03ac23b00e9029e17681f681270a9c17f4035848200d2046c2a704a5021e17b848480eb0bec114406b817a0b4202bc1bb01bd01561d7827b050901160cc8438800f01140ce842100ae127c2298333000e0ce402b848f05c2039418482a508a2105422782d500aa0ec423d820e80af08cc02240558292128a022c3dd000e006e127812e800f075c10a80550156001c00d80a7038e10dc0d0840b093e039414f84650836118c1998149036a049a00dc007015601541fa81c3010e068420540078156015419a823f015a001c0e081c7008a00e412c847304d2068420a801b080a127c2294045838e070c0d380ad066a0ff40d0819707ce127c14f83fb016a0fe2003c055047e02ac00981a108ee05f40bd8037001e0114048805f000e00c40c481c509120994134826b00ae048c00d8075093e0a7c035846080eb03dc0088410803706ac0568259066a05240ec837706f211ec1b18093003601d202bc40501ca0a7c0358418808b06840be817b001e031c02b804507ce023420840578352071c23b817d015a0cd40a481d906ee11ec107823301be0a7c02b40c7818e0c42022c0df093e011400440c782fa037c0bd80e5001e0bba022c04507f501ae0fa806a815701f4213805501560ffc24f806d085902ae0d0805481370ee402f408d866e098a043c17d0386037c25f407f82560a6a03ec01300fa110c1ed817300da0f5c24f84de80eb0ca403a832a80fb067402a407584da0b4a02ac3dd0027113421e801300aa018612683150841013e126804e806b0acc0b14013808600d4009843f066a0724030823905ca116c09b845900fa01d40e181c1034e023203ec013006a01f421f4061806a004c21f81c9066a010c03f81a7010e0b9422d813708b2018421181c3038202361f884e30156049a043c1a703920cd41248455031e108c0e181c107e2105c055816d04220cb41ea83d3028e04f41b9831f0346069408e8087021901fe01a8013087e010c03a807d831e108a009c43d008600d419a81c900fa004c11c82e5026e063c21081c1061a0b5c2298451082a0a9422782d502920b0c165401380fa069c01a81c9066a010c03f80ab031e023417281370136004c24481c104d61064230845f016b05240934013866a109421680130855026e0e481f509621222046c1c904921224135844a80ff00d403e818f0842070c1f7407d808601d403e401387960c4c009407d80aa108203ac0df06b605e40044061831e10fa02ac18f0069014e16a83868097015418582eb0441010e21e8405032a00d6006843080230cdc008401384d6074a008c2b50589000600081f0801b004c0a5800d062a0b5c09b830d03ea1274227844d0572112c228809b0891003621e8013029604dc22684210296004c006801105d2044c0c5807505110046009814b03ea127402583c700690036025814b00260b5c006806105d20ae4227804300ca019c2288453072601f416a80530106031c00880fb09b203a41e7820e80c30f841e3400d8096052c00982d700c20ba400682b9089e010c0328067089601fc2288453059a0e4c00480fb011901fe16b82e90572113c02180670896014c04180c708a2114c166839301f6004203ec00901fe0232021c07f0742010c029800880c3052c009804b07c200d601a830c8097052c00981570096005402783c70026052c0ab807d00c20b9c225407d874212041d1807c8097004c0a581570096013c1e3404b8026013c009814b02ae095c033806103360b5c08b8025016a020c02583970011045e080811702a20b9e135821107a60e54173415188be11740468151095e002208bc2b9022d0b9e243844884af01fc1d08480801b01a401583a1008600320abc02b007e095a08bc157022d095e034802b074211aa0cdc065007e01fa0a5c44d0026066c18a814b0879074e11d847e8297004c0cd81c706160cdc241832f029605741e3844b04d6135c1e9831f03a6120c1f7414b838e0cbc0fa849d080a0f1c0a5826b09ae0f4c18f83ef03a711fc224414b838e117c23083f3041e052c05581ab06c10576034802b09aa050e02080510011043612b8350805701a403f807d00560e8a046c0dd022a05440ae8024802711340a1808d0025026e1458452811b0234020805100ee0e84004408d82fe099c03281890316043403d843b0135004e0a1801300ee0e8421e824d049208e4240808c8027004c21e408d811a108201ac2b708520b9c2244013802609341c8844904d6018411c8470802710f40a18013006a108412682490472023622482f705cd00d60c581010926009404680348027050c1d080090026128403d81890137026c21a81d28943050c1d0843b0026002222ec45d0726118221dc43b00f5124e00a80b500f511c6238848689130964055833508e5050e21e844d080a066c124824d0942122424984830382))) (q (q (ReplayFast.packedGroup 6 0x1421e81bf00b50016224802f008e042c00284d0808f0f7421e840503260954218402f809e1122002c33b037e11f4130832502e60b1c0df833b005e011c02c8011022e0014004405b867600bc02d8420805f0984056400584c20cec19282c7040a004408e8005010e047c01180cd026200ba043c1e503be04d4057407b864a07fc10f4067832e078403381de80d3052c0ef406781660562013c2df05ba04a4013814e80cb0264260404b83160c2a020c087007a115a012c2f500810056032804b00ce01940348237014a06bc033806500d2069424881010206005401280a501fe08c200ac015017e0202033c49500cb00fc0038440808305a4064403f81a611e401f8069049206140b0403f807e09d4227403f88960834020842100ce030c13d82f3013e00fc00480dd082a0ac40a88452807f0bcc061827b041a01042108065030a01ec183803f0102031c1f783570716021a04fc0c308960104210806701ce1054158845304a20e9c12a83b306a60fbc04383568083019c020826680f301e4063836680f70614183807a80f305a40a6406780f2019c05e8081072201e403380bd0102027c1ab40bd817a01e419d80150222055a04fc09f067601e406f80e30952076c00a81190572114a071c18900cf02f4080833b00cd02f619d807901be02f425381db0319019e0338183091a009204fc33b018611b424784490516113a03cc09f00f1034e00a8162819306b41b440c3820612440838021027a03ec16c812a817b045403c801502ad02d60d080e90351018e10980630455027e0aa83068117065c06081e280d704bc06f808b0166129c0ef404180820194035409d83760572045c4a90186037a044c08901160d2204dc1df03c202cc253408f817a023c1588406811f0f7c0cf8423037603d415c840708460d040a482db011e077c0f280b507be042404cc1cf095205ec0be830b015e030c00780c901360eea047c0f50572101c1a082db02b2023c2338433016a06641ef408f875602c404c83df0312042203ec1b90751004603e8007002203b415b808f02350046003843d00fa004407180f101e60b240b8833b010a06ec04f80f906160c9407f81bb0012034c1ad8031077608dc0d780a5004602740b74109833210ca008c00702e200440bf84228023001c00884030212107a008c40502420b2424b801103fa0a42008c421024206f400882c9092e044c0cf833b08a60f7416a8499044e067422583ef0662137404341218842101420a807d05ee01540b482c9019e06b4084822707de00f40bb836b06a6067c18583dd09320d5c043844a8213001c150819f00ba0f6a064c0c90211034e09781c680fb0b2403e805501a60a540fe832480ab0cec02a40d3824201f4003817101a605fe0e8843e81a70c6c14a81e7062e048403e8007087a10140df83ef03a605a4185803d05ee069c0b9804302fe06f4069841482ff08e41e0835680fb01f4090c2b70525046e090848e80fb046c210836d000e100c009807c823710840bd811b062e027a08dc2f902e205ec0bf831b0376070c08d829500ba07b402f4023804608920b8c1eb02e20b2414a417184be11a40e4828d000e0c1421e832502e206ec21041d3833e0f720e4c1eb039105c60f581c902e60cec15b846d02e20f720e8c1d1033e101a0e8c44906760d3a0e4c2c9052105760ae8466838f067419241b5825e0c2a062c273018906be139826e835709e422641a984ee113205fc0bf0899030e061844c816702cc22640c1818211320d2c2470899068e105844c83430824226419d84b611320cdc25d0899065e1a2844c832b0cfc226418f848a11320c5c24b089902ee05d844c82f30ce4226412f867a1132047c47d00aa0c2200dc01b089900be0478025005e025203cc307020201e40c240fb825e03ea035c06b09520622037c1bb02f60214007833b071a03dc1c780c9040201ba0aec15d016205620b7c1dd0646078a0b1c4a908dd0586183808082bb119c0ef81cf060d04be09780150951055e25481e282a3031c1cf8250829b06bc0bb414b83c204c404c802f004905261578450828f0e74228414189aa114209ec16108a104de1a18450825f0e94228412b86de1142093c3ed08a104761708450820f041c228411b852e07ea082c10508a1040e0818450822f0a5c15d4113855a1142084c29702110436151845081ff0a5c0fa40fb843a114204fc32108a100ce019809e81d3029413840d381a6115a06fc1e503c2074425340c7854205a41af40b5816a02f605e84488017002c26940bd868211b205ac3c908b502b6101832480fb0f6c0cc842e805705340a08350802701f400d8013088e0f94124802a80fb010402880090036004c17c844707ca1114082849080ab0ce403e4035854e0152006c16f0235001e00384e90019001e00380bd093600d405e849f08a602f4003849b016a071c006844b089a084405683d506ca039420a81a902920762003c007089102f6119800c816b0cd4199846480fb0a8403e404b80d213140fa400d801a0f7402580b50542075c05e40b583ae02d405ec013067211b205ac2f905fa090c21583eb0839012e1ee804b0542075c02e404b801a001c21140438492093c1218012801b0f7400681d7016a010c00d801305fa103c1e2840080870f7405a824d001a075c085801b0086) (ReplayFast.packedGroup 6 0xdb4042800b001e00b405981050282043411681f280130014000819907b90016003843d001204bc0258017089200bc2278405000e10f4004812f023a09ec00083dd00b2000c2258013037600ac1068027007201ac0e2843102da0014147837101320032004c007087a005c202804900060cc400b8405000e10f40ba801f0376015c184843102f600fc18580eb021e00241dd401f880a001c0ba8449003e047200bc007087a005c011818b0369008e0008003003701b41ee40178842006c003843d0006113c009833b080a112408e803d0049005600083dc8027001c21e812f002e005400980228037001c0ba840500360472009c1f9002500be22782f30891007e22782f30396007a016c00305b604e2006c1e90019007e2278003054e09ec0b682fd05860ebc0418035079a0f4407e834b06ba038a009c2050025006e227842101b210a400183310586023416a84e100a6081c1cf813f078611ec1be801b00fe07ba00dc33107060d3413684b480130ee40044013833a004c00f801a805708f42244023833a008a014c0b3001e0212013c02103760cec013800101360072013c25f031601ea00ec17b010a0334007801c80470054192401d8122017a00dc09507dd00560df83ee8017002c0c34013812e0fba002c30302da0bc2001c00308a500060018453000e000402a833b00261082000c033006e005400d83310506001c039800508420474010809f03760c2c24c847d058608e4152801d08620004225401d837605f41b6805100ee0e14059400184d60bec10682f309ca0f341e983cf04fe0e5410d81e9000100160198037002a006c00e84990896009c198800500760b3c06b81f3023a0bcc00181ad02d201041f780b7037e07840f281c50266008c08683b7016207541ea802d03060d5405c4005800a06442184027824e11f200ec17300860c2a00ac01b006e00cc19882f3000e01cc00a84210042027c0dd82c3067600c4014401584f60be41798015079e0074106816905e1007602a84990895005619882d505f20ca40e28327008e01fc0038055003a0afc16181cb039a0054136833105aa0a9c13d82f902ca00ac2618298802b005424c80cb0811007619882d505f20c9c136832900fe00741548026803b0a9c13d82f9073e06cc1e183b506fa00bc1cd81ef040e0072013c2d5054e0bcc12884e101b6034402283b1004d0116153827b05f20bcc1e1837d009e07bc1af816b06fd00ee1558331014a0e641d840378022113a019c44900c20a841e4805c803f00cc0d4401781760fba002c05b01120c1c0e780bf03bd000e00284310006001c21e82b1063a0f72002c01f000a051c13d828305b6001c21e834106160dec025818f080a01d422582f3041a00dc01d83ef002e108406b8078807702ec0df819b016a019a01bc2db000e10f40028341009601d41bd840500060f7401c803b006d00c606780d906da108200fc007087a0d041df82db000e10f41a0801f07ee018c00183e3021601140184005800a0fa40268063893e1032026c00507d2001c21e800307c6042c16d8341003e0fdc0cc8439008b005c054401f8826089a002c005093e1012002c00307ba001c21e8341000a080400f819f006f001c21e834107de06fc0a3810b000610840cc843106da0214233806500f9007e003843d02160a0c0018091033e108400f8020800b02a40858283000e10f40018021000a024400fc19900de10c200bc0910042000c0374005800e10f41a08003077a00840038215000a0fba005c0690311000e1f4849f066e11b4227806300060114005842103221012005c2db00ea0bcc0a3827b09320f1c180844b041a013404283ef006e05b412c835f0145000e0318357008a06041878087011612b41ab830f010e022c060801f008a06040058003093201c2001c003002e0202022c045032a0d5c0318287061e021c045808f008a0d5c0ca806301820a1c18780870116007c0d181ab093209c2047c4a90861007e00f80a10015021e060815905c6021c0d54045808a018c218803f0809011619b804508420274031846d011d027617b8169089e10c400380d7093210f4225815d034e06fc02083ee808b001c21e809d086100c602283e28043029c03180ab01a6050c01083dc80531384049839f027611ec24581de8043039403180ab0042031c0f28431017a0c72010c0630156034c0108009015a0382010c0a7006203242028021003e0e8c0cc84308043018c05380dd0156034c03e807304fa030c062802100520c64057407d80fa12f2072c00702e9038e0f4804e814f029c0be40e1815605ea06ec0dd01bf067413e40dd82f2001c053819d06e9001609180048047048c011406f824601ba069c0e108290336091838c8197085c20a40c981ca1052063c4b30829030e0af8414817f054c20a40bd82b61052059c12301ed02c60918166815f032c20a40ad81de1052055c1b70829012602b81bb024a012413383888107088c1174015885e00542014081810200c404140a783821052052c1450945028e1c5821880eb023c22d4063800e10f2000c2fd00ea018c000409f80260f6a04cc2810155022625c8414810f007c05880a3001500761c0801c80ff0cc41d6405b837a105202cc18f0765013e13d80a6808f09a4193402f825a01fa006c1b10992003404440058892)) (q (ReplayFast.packedGroup 2 0x14010801a800b0024003843d025e0014085800b08420004185818b002606ec00e400b800a067c00a4009800e10f40058001004600240018331000a051422780d502160b0c00c81750862024c100836d026e00a2005c023000e10f40048003066200140a2844f01aa042c161802f012605d421881bb0766) (ReplayFast.packedGroup 0 0x220004003843d000a037a000c0030002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305139 : (runProg 5 (evenMask 217) (s2305139,get4 s2305139 0) p2305139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  intro h28 h36 h60 h100 h125 h126
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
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
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3915 u36 36) u100 100)
  have u67 := (R (R Z3916 u36 36) u100 100)
  have u29 := (R (R (R Z4053 u36 36) u93 93) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u39 := (R (R Z4103 u36 36) u100 100)
  have u103 := (R (R Z4104 u36 36) u100 100)
  have u124 := (R (R (R Z4111 u36 36) u60 60) u100 100)
  have u63 := (R (R (R Z4113 u36 36) u100 100) u127 127)
  have u102 := (R (R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u109 109) u117 117)
  have u38 := (R u102 Z1905 102)
  have good : Claims4 f s2305139 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u102 (R u101 Z1938 101) 102),Z3982,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R Z597 u92 92),(R u57 Z2499 57),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z948,(R u57 Z3014 57),Z948,Z948⟩,⟨Z1341,Z3645,Z1341,Z1341⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z2166 u105 105) u122 122),(R (R Z4022 u36 36) u100 100),(R u71 Z321 71)⟩,⟨(R u71 Z748 71),(R (R Z2644 u113 113) u123 123),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R u126 Z3199 126),(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨(R u28 Z1411 28),Z3776,(R u28 Z1411 28),(R u28 Z1411 28)⟩⟩,⟨⟨Z469,(R u124 Z2252 124),Z4071,Z469⟩,⟨Z803,Z2757,Z803,Z803⟩,⟨Z1189,(R u124 Z3308 124),Z1189,Z1189⟩,⟨(R u126 Z1544 126),Z3861,(R u126 Z1544 126),(R u126 Z1544 126)⟩⟩,⟨⟨Z493,(R u126 Z2374 126),Z4143,Z493⟩,⟨Z895,Z2884,Z895,Z895⟩,⟨Z1225,Z3451,Z1225,Z1225⟩,⟨(R Z1655 u92 92),Z3952,(R Z1655 u92 92),(R Z1655 u92 92)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u102 Z2051 102),Z3991,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u29 Z605 29),Z2564,(R u29 Z605 29),(R u29 Z605 29)⟩,⟨(R Z966 u67 67),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z3670,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z362 71),Z2191,Z4028,(R u71 Z362 71)⟩,⟨Z771,Z2651,Z771,Z771⟩,⟨(R u7 Z1137 7),(R u63 (R Z3233 u61 61) 63),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u29 Z1502 29),Z3784,(R u29 Z1502 29),(R u29 Z1502 29)⟩⟩,⟨⟨Z476,(R u124 Z2259 124),(R (R Z4105 u36 36) u100 100),Z476⟩,⟨(R u65 Z840 65),(R u126 (R u102 Z2796 102) 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1197,Z3321,Z1197,Z1197⟩,⟨(R u63 Z1560 63),Z3880,(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨Z529,(R u63 Z2385 63),Z4158,Z529⟩,⟨Z903,(R u57 Z2917 57),Z903,Z903⟩,⟨(R u57 (R u29 Z1242 29) 57),Z3568,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z1732,Z3961,Z1732,Z1732⟩⟩⟩,⟨⟨⟨Z179,(R u57 Z2074 57),Z3995,Z179⟩,⟨Z652,(R (R Z2588 u113 113) u122 122),Z652,Z652⟩,⟨Z1002,(R u124 (R (R Z3104 u92 92) u122 122) 124),Z1002,Z1002⟩,⟨(R u28 Z1396 28),Z3713,(R u28 Z1396 28),(R u28 Z1396 28)⟩⟩,⟨⟨(R u65 Z415 65),(R Z2218 u105 105),(R (R Z4038 u36 36) u100 100),(R u65 Z415 65)⟩,⟨Z790,Z2680,Z790,Z790⟩,⟨(R u71 Z1161 71),(R u63 Z3272 63),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u29 Z1508 29),Z3826,(R u29 Z1508 29),(R u29 Z1508 29)⟩⟩,⟨⟨Z480,(R Z2271 u100 100),(R (R Z4109 u36 36) u100 100),Z480⟩,⟨Z873,Z2807,Z873,Z873⟩,⟨Z1209,Z3333,Z1209,Z1209⟩,⟨Z1585,Z3884,Z1585,Z1585⟩⟩,⟨⟨(R Z545 u67 67),(R (R (R Z2434 u103 103) u109 109) u127 127),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z908,(R (R u57 Z2929 57) u61 61),Z908,Z908⟩,⟨(R u57 (R u29 Z1254 29) 57),Z3593,(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),Z3971,(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39)⟩⟩⟩,⟨⟨⟨Z247,Z2140,Z4009,Z247⟩,⟨(R u71 Z736 71),Z2615,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1022 u92 92),(R u126 (R u125 Z3192 125) 126),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u28 Z1402 28),Z3759,(R u28 Z1402 28),(R u28 Z1402 28)⟩⟩,⟨⟨Z453,Z2223,Z4044,Z453⟩,⟨Z798,(R u124 Z2691 124),Z798,Z798⟩,⟨(R u71 Z1175 71),(R u126 (R u124 Z3302 124) 126),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1538,Z3833,Z1538,Z1538⟩⟩,⟨⟨Z484,Z2342,Z4135,Z484⟩,⟨Z882,(R (R (R Z2856 u103 103) u117 117) u127 127),Z882,Z882⟩,⟨Z1217,Z3382,Z1217,Z1217⟩,⟨Z1630,Z3943,Z1630,Z1630⟩⟩,⟨⟨Z577,Z2486,Z577,Z577⟩,⟨Z916,(R u63 (R u57 Z3010 57) 63),Z916,Z916⟩,⟨(R (R Z1335 u89 89) u92 92),Z3615,(R (R Z1335 u89 89) u92 92),(R (R Z1335 u89 89) u92 92)⟩,⟨(R u102 (R u101 Z1933 101) 102),Z3975,(R u102 (R u101 Z1933 101) 102),(R u102 (R u101 Z1933 101) 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u102 (R u101 Z1939 101) 102),Z3984,(R u65 Z21 65)⟩,⟨(R Z598 u92 92),Z2541,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z952,(R u57 Z3015 57),Z952,Z952⟩,⟨Z1384,Z3651,Z1384,Z1384⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z2167 u105 105) u122 122),Z4025,(R u71 Z330 71)⟩,⟨(R u71 Z749 71),(R (R Z2646 u113 113) u123 123),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1076,(R u126 Z3200 126),Z1076,Z1076⟩,⟨(R (R u29 Z1469 29) u61 61),Z3778,(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩⟩,⟨⟨Z470,Z2253,Z4072,Z470⟩,⟨Z804,Z2766,Z804,Z804⟩,⟨Z1193,(R u124 Z3309 124),Z1193,Z1193⟩,⟨(R u126 Z1545 126),Z3866,(R u126 Z1545 126),(R u126 Z1545 126)⟩⟩,⟨⟨Z509,(R u126 (R u102 Z2375 102) 126),Z4148,Z509⟩,⟨Z899,Z2904,Z899,Z899⟩,⟨Z1227,Z3452,Z1227,Z1227⟩,⟨(R Z1657 u92 92),Z3954,(R Z1657 u92 92),(R Z1657 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2057,Z3992,(R u65 Z63 65)⟩,⟨(R u29 Z609 29),Z2567,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨Z970,(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z970,Z970⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),Z3707,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z365 71),Z2193,Z4029,(R u71 Z365 71)⟩,⟨Z774,Z2660,Z774,Z774⟩,⟨(R u7 Z1146 7),(R u63 (R Z3234 u61 61) 63),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u29 Z1503 29),Z3787,(R u29 Z1503 29),(R u29 Z1503 29)⟩⟩,⟨⟨Z477,(R u124 Z2261 124),(R (R Z4106 u36 36) u100 100),Z477⟩,⟨(R u65 Z843 65),(R u126 Z2797 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1200,Z3327,Z1200,Z1200⟩,⟨(R u63 (R u29 Z1566 29) 63),Z3881,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩⟩,⟨⟨Z535,(R u63 Z2388 63),Z535,Z535⟩,⟨Z904,(R u57 Z2918 57),Z904,Z904⟩,⟨(R u57 Z1245 57),Z3569,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u102 Z1755 102),Z3963,(R u102 Z1755 102),(R u102 Z1755 102)⟩⟩⟩,⟨⟨⟨Z181,(R u57 Z2080 57),Z4002,Z181⟩,⟨Z678,(R (R Z2589 u113 113) u122 122),Z678,Z678⟩,⟨Z1006,(R u126 (R u125 Z3186 125) 126),Z1006,Z1006⟩,⟨(R u28 Z1397 28),Z3719,(R u28 Z1397 28),(R u28 Z1397 28)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z2219 u105 105) u123 123),Z4041,(R u65 Z418 65)⟩,⟨Z794,(R u124 Z2682 124),Z794,Z794⟩,⟨(R u71 Z1163 71),(R u63 Z3273 63),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1512,Z3827,Z1512,Z1512⟩⟩,⟨⟨Z481,Z2329,(R (R Z4110 u36 36) u100 100),Z481⟩,⟨Z875,(R u63 Z2808 63),Z875,Z875⟩,⟨Z1210,Z3337,Z1210,Z1210⟩,⟨(R (R Z1603 u93 93) u127 127),Z3885,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩⟩,⟨⟨Z546,Z2435,Z546,Z546⟩,⟨Z910,(R u57 Z2954 57),Z910,Z910⟩,⟨Z1288,Z3596,Z1288,Z1288⟩,⟨(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z3972,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103)⟩⟩⟩,⟨⟨⟨Z261,Z2141,Z4010,Z261⟩,⟨(R u71 Z739 71),Z2616,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u29 Z1028 29),(R u126 (R u125 Z3193 125) 126),(R u29 Z1028 29),(R u29 Z1028 29)⟩,⟨(R u28 Z1405 28),Z3762,(R u28 Z1405 28),(R u28 Z1405 28)⟩⟩,⟨⟨Z456,Z2224,Z4045,Z456⟩,⟨Z800,(R Z2696 u100 100),Z800,Z800⟩,⟨Z1182,(R u126 (R u124 Z3303 124) 126),Z1182,Z1182⟩,⟨(R u126 Z1539 126),Z3835,(R u126 Z1539 126),(R u126 Z1539 126)⟩⟩,⟨⟨Z485,(R u126 (R u102 Z2369 102) 126),Z4136,Z485⟩,⟨Z884,Z2859,Z884,Z884⟩,⟨Z1219,Z3384,Z1219,Z1219⟩,⟨Z1634,Z3945,Z1634,Z1634⟩⟩,⟨⟨(R Z593 u92 92),(R u57 Z2490 57),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z917,(R u63 (R u57 Z3011 57) 63),Z917,Z917⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),Z3619,(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R (R Z1336 u89 89) u92 92) u122 122)⟩,⟨(R u102 (R u101 Z1934 101) 102),Z3976,(R u102 (R u101 Z1934 101) 102),(R u102 (R u101 Z1934 101) 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u102 (R u101 Z1941 101) 102),(R (R Z3987 u36 36) u100 100),(R u65 Z22 65)⟩,⟨Z599,Z2562,Z599,Z599⟩,⟨Z958,(R u124 Z3095 124),Z958,Z958⟩,⟨(R (R Z1388 u89 89) u92 92),Z3663,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R Z2168 u105 105) u122 122),Z4026,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u71 Z751 71),Z2647,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1126,(R u126 (R Z3210 u122 122) 126),Z1126,Z1126⟩,⟨(R (R u29 Z1470 29) u61 61),Z3780,(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩⟩,⟨⟨Z472,(R u124 Z2255 124),Z4074,Z472⟩,⟨Z806,(R u126 Z2790 126),Z806,Z806⟩,⟨Z1195,Z3310,Z1195,Z1195⟩,⟨Z1553,Z3868,Z1553,Z1553⟩⟩,⟨⟨Z522,Z2382,Z4149,Z522⟩,⟨Z901,(R u57 Z2914 57),Z901,Z901⟩,⟨Z1228,Z3545,Z1228,Z1228⟩,⟨(R Z1658 u92 92),Z3955,(R Z1658 u92 92),(R Z1658 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u57 Z2067 57),Z3993,(R u65 Z65 65)⟩,⟨Z626,Z2580,Z626,Z626⟩,⟨Z999,(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z999,Z999⟩,⟨(R (R Z1392 u92 92) u123 123),Z3708,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z366 71),Z2205,Z4030,(R u71 Z366 71)⟩,⟨Z777,(R u124 Z2675 124),Z777,Z777⟩,⟨(R u7 Z1149 7),(R u63 (R Z3235 u61 61) 63),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u29 Z1505 29),Z3789,(R u29 Z1505 29),(R u29 Z1505 29)⟩⟩,⟨⟨Z478,(R u124 Z2265 124),(R (R Z4107 u36 36) u100 100),Z478⟩,⟨(R (R Z859 u89 89) u113 113),(R u126 (R u102 Z2799 102) 126),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1201,Z3328,Z1201,Z1201⟩,⟨(R u63 (R u29 Z1568 29) 63),Z3882,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩⟩,⟨⟨Z538,(R u63 Z2392 63),Z538,Z538⟩,⟨Z905,(R u57 Z2921 57),Z905,Z905⟩,⟨(R u57 (R u29 Z1248 29) 57),Z3570,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R u102 Z1757 102),Z3965,(R u102 Z1757 102),(R u102 Z1757 102)⟩⟩⟩,⟨⟨⟨Z184,Z2117,(R (R Z4005 u36 36) u100 100),Z184⟩,⟨Z702,(R (R Z2592 u113 113) u122 122),Z702,Z702⟩,⟨(R Z1017 u92 92),(R u126 (R u125 Z3187 125) 126),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u28 Z1399 28),Z3722,(R u28 Z1399 28),(R u28 Z1399 28)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R Z2220 u105 105) u123 123),Z4042,(R (R Z436 u89 89) u105 105)⟩,⟨Z795,(R u124 Z2684 124),Z795,Z795⟩,⟨(R u71 Z1169 71),(R u63 Z3274 63),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1514,Z3828,Z1514,Z1514⟩⟩,⟨⟨Z482,Z2330,Z4132,Z482⟩,⟨Z877,(R u63 Z2811 63),Z877,Z877⟩,⟨Z1213,Z3339,Z1213,Z1213⟩,⟨(R (R Z1605 u93 93) u127 127),Z3886,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩⟩,⟨⟨Z574,Z2458,Z574,Z574⟩,⟨Z912,(R u57 Z2955 57),Z912,Z912⟩,⟨(R u28 Z1304 28),Z3613,(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z3973,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z2143,Z4017,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u71 Z740 71),Z2630,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u29 Z1032 29),(R u126 (R u125 Z3194 125) 126),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u28 Z1406 28),Z3763,(R u28 Z1406 28),(R u28 Z1406 28)⟩⟩,⟨⟨Z459,Z2227,(R (R Z4067 u36 36) u100 100),Z459⟩,⟨Z801,(R Z2722 u61 61),Z801,Z801⟩,⟨Z1184,(R u126 Z3306 126),Z1184,Z1184⟩,⟨(R u126 Z1541 126),Z3837,(R u126 Z1541 126),(R u126 Z1541 126)⟩⟩,⟨⟨Z486,(R u126 Z2371 126),Z4141,Z486⟩,⟨Z891,Z2880,Z891,Z891⟩,⟨Z1220,Z3385,Z1220,Z1220⟩,⟨(R Z1653 u92 92),(R (R Z3948 u36 36) u100 100),(R Z1653 u92 92),(R Z1653 u92 92)⟩⟩,⟨⟨(R Z595 u92 92),(R u57 Z2493 57),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z932,(R u63 (R u57 Z3012 57) 63),Z932,Z932⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),Z3620,(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩,⟨(R u102 (R u101 Z1936 101) 102),Z3980,(R u102 (R u101 Z1936 101) 102),(R u102 (R u101 Z1936 101) 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2031,Z3990,(R u65 Z31 65)⟩,⟨(R u29 Z602 29),Z2563,(R u29 Z602 29),(R u29 Z602 29)⟩,⟨Z961,(R u124 (R (R Z3099 u122 122) u123 123) 124),Z961,Z961⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),Z3665,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u7 Z344 7),Z2170,Z4027,(R u7 Z344 7)⟩,⟨Z770,Z2648,Z770,Z770⟩,⟨Z1128,(R u63 (R Z3232 u61 61) 63),Z1128,Z1128⟩,⟨Z1500,Z3782,Z1500,Z1500⟩⟩,⟨⟨Z473,Z2256,Z4075,Z473⟩,⟨Z808,(R u126 (R u102 Z2793 102) 126),Z808,Z808⟩,⟨Z1196,Z3319,Z1196,Z1196⟩,⟨(R u63 (R u29 Z1557 29) 63),Z3875,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩⟩,⟨⟨Z525,Z2383,Z4154,Z525⟩,⟨Z902,(R u57 Z2916 57),Z902,Z902⟩,⟨Z1231,Z3563,Z1231,Z1231⟩,⟨Z1712,Z3960,Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u57 Z2070 57),Z3994,(R u65 Z69 65)⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z2583,(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨Z1000,(R u124 (R (R Z3103 u92 92) u123 123) 124),Z1000,Z1000⟩,⟨(R u28 Z1395 28),Z3710,(R u28 Z1395 28),(R u28 Z1395 28)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z2217 u105 105) u123 123),Z4035,(R u71 Z368 71)⟩,⟨Z787,(R u124 Z2678 124),Z787,Z787⟩,⟨(R u71 Z1158 71),Z3264,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u29 Z1506 29),Z3805,(R u29 Z1506 29),(R u29 Z1506 29)⟩⟩,⟨⟨Z479,(R u124 Z2268 124),(R (R Z4108 u36 36) u100 100),Z479⟩,⟨Z864,Z2806,Z864,Z864⟩,⟨Z1203,Z3331,Z1203,Z1203⟩,⟨Z1584,Z3883,Z1584,Z1584⟩⟩,⟨⟨(R Z541 u67 67),(R (R (R Z2432 u103 103) u109 109) u127 127),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨Z907,(R u57 Z2926 57),Z907,Z907⟩,⟨(R u57 (R u29 Z1253 29) 57),Z3591,(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),(R (R Z3968 u36 36) u100 100),(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39)⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z2139,Z4008,(R (R Z190 u67 67) u100 100)⟩,⟨Z704,Z2594,Z704,Z704⟩,⟨(R Z1021 u92 92),(R u126 (R u125 Z3188 125) 126),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u28 Z1400 28),Z3758,(R u28 Z1400 28),(R u28 Z1400 28)⟩⟩,⟨⟨Z440,(R (R Z2222 u105 105) u123 123),Z4043,Z440⟩,⟨Z796,(R u124 Z2688 124),Z796,Z796⟩,⟨(R u71 Z1172 71),(R u126 (R u124 Z3301 124) 126),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1537,Z3830,Z1537,Z1537⟩⟩,⟨⟨Z483,Z2333,Z4134,Z483⟩,⟨Z879,(R u63 Z2815 63),Z879,Z879⟩,⟨Z1215,Z3341,Z1215,Z1215⟩,⟨Z1606,Z3940,Z1606,Z1606⟩⟩,⟨⟨Z576,Z2485,Z576,Z576⟩,⟨Z913,(R u57 Z2956 57),Z913,Z913⟩,⟨Z1313,Z3614,Z1313,Z1313⟩,⟨(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),Z3974,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39)⟩⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z2164 u105 105) u122 122),Z4019,(R u71 Z320 71)⟩,⟨(R u71 Z746 71),(R (R Z2642 u113 113) u123 123),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R u126 Z3198 126),(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨(R u28 Z1408 28),Z3775,(R u28 Z1408 28),(R u28 Z1408 28)⟩⟩,⟨⟨Z467,Z2236,Z4070,Z467⟩,⟨Z802,Z2754,Z802,Z802⟩,⟨Z1186,(R u124 Z3307 124),Z1186,Z1186⟩,⟨(R u126 Z1542 126),Z3854,(R u126 Z1542 126),(R u126 Z1542 126)⟩⟩,⟨⟨Z488,(R u126 (R u102 Z2372 102) 126),Z4142,Z488⟩,⟨Z892,Z2881,Z892,Z892⟩,⟨Z1222,Z3390,Z1222,Z1222⟩,⟨(R Z1654 u92 92),Z3951,(R Z1654 u92 92),(R Z1654 u92 92)⟩⟩,⟨⟨(R Z596 u92 92),(R u57 Z2497 57),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z945,(R u57 Z3013 57),Z945,Z945⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),Z3644,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩,⟨(R u102 (R u101 Z1937 101) 102),Z3981,(R u102 (R u101 Z1937 101) 102),(R u102 (R u101 Z1937 101) 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2305139 ok2305139)
