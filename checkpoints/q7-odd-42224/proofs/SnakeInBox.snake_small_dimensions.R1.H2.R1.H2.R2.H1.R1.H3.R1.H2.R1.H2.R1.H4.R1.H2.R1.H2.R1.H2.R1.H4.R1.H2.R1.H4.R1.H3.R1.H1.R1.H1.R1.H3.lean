import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s2462740 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3359091) (lf 286725) (lf 286725)) (lf 129205167022243) (lf 121510330671253) (lf 140203907735727)) (node (node (lf 647185) (lf 647192) (lf 647185) (lf 647185)) (lf 12617810068) (lf 105181121531399715324264476) (lf 8389615675)) (node (node (lf 1269787) (lf 13087752250) (lf 1269787) (lf 1269787)) (lf 11806208975238779502624) (lf 8634112179769926238370) (lf 3285391)) (node (node (lf 53330676293661) (lf 15435874383) (lf 53330676293661) (lf 53330676293661)) (lf 1925315) (lf 16040960235) (lf 3277119))) (node (node (node (lf 1409392645) (lf 3506557) (lf 1409392645) (lf 1409392645)) (lf 6936768500368374268044) (lf 5839167561) (lf 132507192107241)) (node (node (lf 5435957257) (lf 13087506460) (lf 5435957257) (lf 5435957257)) (lf 138001260044443) (lf 139103053652125) (lf 1711436586065690684)) (node (node (lf 981871590655615122) (lf 647232) (lf 981871590655615122) (lf 981871590655615122)) (lf 55531042086981) (lf 108203214782563847118798918) (lf 3260687)) (node (node (lf 11476983971) (lf 139652204838996) (lf 11476983971) (lf 11476983971)) (lf 14832738501) (lf 68727060930661) (lf 3227975))) (node (node (node (lf 319495) (lf 12483354682) (lf 319495) (lf 319495)) (lf 11879702699) (lf 8120967193) (lf 974899)) (node (node (lf 82814444134824463330082835) (lf 548904) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 68723570745373) (lf 140202699579551) (lf 2089087)) (node (node (lf 121506572181645) (lf 14362001475) (lf 121506572181645) (lf 121506572181645)) (lf 8412670170696942895236) (lf 9076870067985174806694) (lf 3522845)) (node (node (lf 125905692565637) (lf 15301804132) (lf 125905692565637) (lf 125905692565637)) (lf 62128917192781) (lf 139104127639725) (lf 3227993))) (node (node (node (lf 24740957921293) (lf 15436144742) (lf 24740957921293) (lf 24740957921293)) (lf 35737416605713) (lf 9224371956933029675162) (lf 8121147495)) (node (node (lf 10537312389) (lf 11543273516) (lf 10537312389) (lf 10537312389)) (lf 69823350956091) (lf 1013431976714698912) (lf 9445881521099197104318)) (node (node (lf 10805829783) (lf 116561655005256) (lf 10805829783) (lf 10805829783)) (lf 1044949476249747652) (lf 66528037642313) (lf 3309867)) (node (lf 10920940888539839889416) (lf 6107619411) (lf 9298240007367613317292) (lf 3408231)))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (lf 1053944579064422562) (lf 990909030104334484) (lf 8855513644349823500462)) (node (node (lf 1187975) (lf 15033171992) (lf 1187975) (lf 1187975)) (lf 1368215) (lf 139103053766869) (lf 17114833147)) (node (node (lf 10404368998033204142098) (lf 116560715481146) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1441187619047604256) (lf 13134550210374361710628) (lf 3514795)) (node (node (lf 87046200935750735069642768) (lf 1695864) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 5436448837) (lf 16040943843) (lf 3408193))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (lf 8707709974640019669132) (lf 6510272537) (lf 141303419347177)) (node (node (lf 10805715085) (lf 116558702215196) (lf 10805715085) (lf 10805715085)) (lf 1126003273486385306) (lf 1826911) (lf 141304224768237)) (node (node (lf 51129237020685) (lf 15033172032) (lf 51129237020685) (lf 51129237020685)) (lf 117111747322053) (lf 108203214782563847118569510) (lf 3391763)) (node (node (lf 55528088969251) (lf 131955757547606) (lf 55528088969251) (lf 55528088969251)) (lf 14832738445) (lf 68727060930605) (lf 3195211))) (node (node (node (lf 1368199) (lf 13422878792) (lf 1368199) (lf 1368199)) (lf 11745452199) (lf 6376104027) (lf 811091)) (node (node (lf 10403111059) (lf 1695784) (lf 10403111059) (lf 10403111059)) (lf 16980091067) (lf 1843297) (lf 14093884496544902398014)) (node (node (lf 8117414157133615939724) (lf 15301640259) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 98530627489893313900199942) (lf 57731273498665) (lf 3195173)) (node (node (lf 56627600613411) (lf 15436021862) (lf 56627600613411) (lf 56627600613411)) (lf 123709085556937) (lf 139104396091597) (lf 3211615))) (node (node (node (lf 9887797121270329483268) (lf 1106040) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 62126769446929) (lf 68725718605909) (lf 7986798679)) (node (node (lf 954848892909928580) (lf 13892943916) (lf 954848892909928580) (lf 954848892909928580)) (lf 69823216705567) (lf 1153045214430625952) (lf 141304359002337)) (node (node (lf 12819095707) (lf 126457259802696) (lf 12819095707) (lf 12819095707)) (lf 1044949476249747592) (lf 132506789404901) (lf 3457325)) (node (lf 32438747504683) (lf 14295916691) (lf 62129856929839) (lf 3195245)))) (node (node (node (node (lf 1335431) (lf 3539321) (lf 1335431) (lf 1335431)) (lf 90673421238059478307651620) (lf 118211661586583) (lf 62129856946257)) (node (node (lf 1433735) (lf 983064) (lf 1433735) (lf 1433735)) (lf 1531963) (lf 139103322218709) (lf 17114816747)) (node (node (lf 120407194837147) (lf 126456320278586) (lf 120407194837147) (lf 120407194837147)) (lf 680003) (lf 130307497681061) (lf 3227913)) (node (node (lf 123156108132496) (lf 17047347326) (lf 123156108132496) (lf 123156108132496)) (lf 6241755205) (lf 9224444023324234498218) (lf 3522881))) (node (node (node (lf 11074117765) (lf 1105944) (lf 11074117765) (lf 11074117765)) (lf 7449485359) (lf 6510256201) (lf 9445818464107210014928)) (node (node (lf 11879456905) (lf 126454307012636) (lf 11879456905) (lf 11879456905)) (lf 35738222026781) (lf 105784551419033653416149022) (lf 141304224653501)) (node (node (lf 85837127663781805736280076) (lf 983104) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 117111478853765) (lf 131407143526599) (lf 3424537)) (node (node (lf 55528088969221) (lf 125359358771296) (lf 55528088969221) (lf 55528088969221)) (lf 647239) (lf 68726792233005) (lf 3342667))) (node (node (node (lf 22541666230281) (lf 14228185172) (lf 22541666230281) (lf 22541666230281)) (lf 16040452263) (lf 14832853203) (lf 2023651)) (node (node (lf 15944596496403) (lf 15301640232) (lf 15944596496403) (lf 15944596496403)) (lf 12684992669) (lf 6510321697) (lf 141304358985967)) (node (node (lf 2214846491) (lf 16107044931) (lf 2214846491) (lf 2214846491)) (lf 8486466157489704943750) (lf 66527500754985) (lf 3326247)) (node (node (lf 10847144907794593103878) (lf 138554572243056) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 132505178579089) (lf 139104127590573) (lf 3490145))) (node (node (node (lf 112710479126669) (lf 10469212184) (lf 112710479126669) (lf 112710479126669)) (lf 97318457409680) (lf 53332555767837) (lf 16577781975)) (node (node (lf 47830836387863) (lf 125355869110316) (lf 47830836387863) (lf 47830836387863)) (lf 17114325179) (lf 6778806307) (lf 141304291885280)) (node (node (lf 14966841503) (lf 139651399532616) (lf 14966841503) (lf 14966841503)) (lf 876621) (lf 131957033582820) (lf 3359035)) (node (lf 10994736874783114616866) (lf 8043744303020015894674) (lf 69826438291503) (lf 3309935)))) (node (node (node (node (lf 873787397950718084) (lf 3391869) (lf 873787397950718084) (lf 873787397950718084)) (lf 130303739125925) (lf 1108007568553951382) (lf 13577312605488510992432)) (node (node (lf 3288473613) (lf 94568469331996) (lf 3288473613) (lf 3288473613)) (lf 94905178124558541550600218) (lf 139103322218653) (lf 16846119099)) (node (node (lf 102815008776339) (lf 139650460008506) (lf 102815008776339) (lf 102815008776339)) (lf 1728707) (lf 1044961022799544484) (lf 3326221)) (node (node (lf 87650737709102135901454371) (lf 126458065109076) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 14027432133) (lf 62129722712109) (lf 3227973))) (node (node (node (lf 13221798021) (lf 1105960) (lf 13221798021) (lf 13221798021)) (lf 4228243495) (lf 5704851481) (lf 9445818464106941382832)) (node (node (lf 14027202705) (lf 139648446742556) (lf 14027202705) (lf 14027202705)) (lf 68723570860061) (lf 123710025162911) (lf 1153060609606910140)) (node (node (lf 121506572230805) (lf 13423370312) (lf 121506572230805) (lf 121506572230805)) (lf 125907840311429) (lf 9076870068535266394278) (lf 3375389)) (node (node (lf 125905692565667) (lf 138553498501216) (lf 125905692565667) (lf 125905692565667)) (lf 1695943) (lf 139104396091627) (lf 3342673))) (node (node (node (lf 110510650499205) (lf 15033491552) (lf 110510650499205) (lf 110510650499205)) (lf 62126769446959) (lf 16846151899) (lf 1859795)) (node (node (lf 46730922074117) (lf 16912449576) (lf 46730922074117) (lf 46730922074117)) (lf 1135011022429847708) (lf 141302345490653) (lf 140203773386943)) (node (node (lf 4228112411) (lf 16913031292) (lf 4228112411) (lf 4228112411)) (lf 99135754491495030974873608) (lf 62129454227497) (lf 3457321)) (node (node (lf 26940786663461) (lf 139654889193596) (lf 26940786663461) (lf 26940786663461)) (lf 132506252353681) (lf 9298240007368016167084) (lf 3424613))) (node (node (node (lf 918820095555379332) (lf 524312) (lf 918820095555379332) (lf 918820095555379332)) (lf 1548453) (lf 68725718556701) (lf 2056315)) (node (node (lf 14429708439) (lf 138550008840236) (lf 14429708439) (lf 14429708439)) (lf 17114325151) (lf 15369789603) (lf 3187075)) (node (node (lf 35736342749209) (lf 14362992726) (lf 35736342749209) (lf 35736342749209)) (lf 1679555) (lf 7449976939) (lf 3522875)) (node (lf 102815948431523) (lf 12544200348022960848916) (lf 132507192090855) (lf 3441009))))) (node (node (node (node (node (lf 548869) (lf 3391859) (lf 548869) (lf 548869)) (lf 837765199746654370) (lf 120960574963908) (lf 140203773485287)) (node (node (lf 647199) (lf 1695768) (lf 647199) (lf 647199)) (lf 1564839) (lf 123709890978005) (lf 8523833451)) (node (node (lf 32437673631771) (lf 109963645616186) (lf 32437673631771) (lf 32437673631771)) (lf 1441187619047702576) (lf 1876069) (lf 3326211)) (node (node (lf 35736342700049) (lf 16107044943) (lf 35736342700049) (lf 35736342700049)) (lf 1925339) (lf 15906726115) (lf 3326271))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (lf 8707709976289488486564) (lf 8120885333) (lf 141303419363565)) (node (node (lf 3288604689) (lf 109961632350236) (lf 3288604689) (lf 3288604689)) (lf 855787295844155546) (lf 8265136760400524181660) (lf 1711436586065559612)) (node (node (lf 981886983952629915) (lf 1695808) (lf 981886983952629915) (lf 981886983952629915)) (lf 55531042021381) (lf 108203214782563847118798886) (lf 3293455)) (node (node (lf 15235113123) (lf 123159664394326) (lf 15235113123) (lf 15235113123)) (lf 15906480325) (lf 62129722662989) (lf 3342663))) (node (node (node (lf 581639) (lf 524295) (lf 581639) (lf 581639)) (lf 11879702695) (lf 8120770585) (lf 1007715)) (node (node (lf 10134659219) (lf 1597480) (lf 10134659219) (lf 10134659219)) (lf 11658900734477227884572) (lf 8265145767599913156766) (lf 69827243663455)) (node (node (lf 6936696433977169445004) (lf 14362894422) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 8412670172895966150788) (lf 1908841) (lf 3178785)) (node (node (lf 15369281669) (lf 138553766936676) (lf 15369281669) (lf 15369281669)) (lf 62128917192777) (lf 139104396091621) (lf 3178845))) (node (node (node (lf 24740957888517) (lf 16107044871) (lf 24740957888517) (lf 24740957888517)) (lf 62126769446957) (lf 1810525) (lf 8121147479)) (node (node (lf 117108525670533) (lf 13087637548) (lf 117108525670533) (lf 117108525670533)) (lf 69823350956079) (lf 1153045214564941984) (lf 9445881518900173848766)) (node (node (lf 12819112095) (lf 117661166649416) (lf 12819112095) (lf 12819112095)) (lf 936859236700815496) (lf 66528037642281) (lf 3326251)) (node (lf 10920940892388331929608) (lf 5839151123) (lf 1957999) (lf 3424615)))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (lf 1417261) (lf 120960574849172) (lf 9372026984762365821102)) (node (node (lf 1302673) (lf 15301640216) (lf 1302673) (lf 1302673)) (lf 2023575) (lf 121510733455517) (lf 16980599019)) (node (node (lf 10404369013426501148690) (lf 117660227125306) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1441187618913386528) (lf 13134568224772871192612) (lf 3547567)) (node (node (lf 123705863954589) (lf 16912449615) (lf 123705863954589) (lf 123705863954589)) (lf 6241787981) (lf 16846282987) (lf 3440961))) (node (node (node (lf 11074084997) (lf 3441023) (lf 11074084997) (lf 11074084997)) (lf 8707709976289488437388) (lf 8120885321) (lf 141303419347153)) (node (node (lf 11879456909) (lf 117658213859356) (lf 11879456909) (lf 11879456909)) (lf 1126004372998013082) (lf 69825498701911) (lf 139105067180221)) (node (node (lf 85835946946058649289785356) (lf 15301640256) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 125907840344261) (lf 131407277777123) (lf 3490067)) (node (node (lf 55528357404707) (lf 14362280022) (lf 55528357404707) (lf 55528357404707)) (lf 15906480269) (lf 68726792429645) (lf 3244363))) (node (node (node (lf 1630343) (lf 1105999) (lf 1630343) (lf 1630343)) (lf 12819226795) (lf 8255152219) (lf 811059)) (node (node (lf 14161240211) (lf 14227767336) (lf 14161240211) (lf 14161240211)) (lf 103916399599773) (lf 6510338141) (lf 14093884496544365527102)) (node (node (lf 8117414155484147122316) (lf 15302418532) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 127008023060679) (lf 66528037642343) (lf 3211559)) (node (node (lf 56628003282983) (lf 138553901154406) (lf 56628003282983) (lf 56628003282983)) (lf 132505178579145) (lf 139104396091565) (lf 3277151))) (node (node (node (lf 86321394720901) (lf 16912539772) (lf 86321394720901) (lf 86321394720901)) (lf 91882494582086001678942224) (lf 51133398294557) (lf 17114783975)) (node (node (lf 1237015) (lf 116559775957036) (lf 1237015) (lf 1237015)) (lf 11732696719070832476190) (lf 1859683) (lf 141304358904033)) (node (node (lf 14966579355) (lf 131954818023496) (lf 14966579355) (lf 14966579355)) (lf 1044949476249731208) (lf 128108608659657) (lf 3522861)) (node (lf 32438613270563) (lf 14698602707) (lf 69826572574823) (lf 3309933)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (lf 90673421238059478307651596) (lf 122609976533143) (lf 62129856946225)) (node (node (lf 1433759) (lf 16912449560) (lf 1433759) (lf 1433759)) (lf 67624193450027) (lf 123709890928797) (lf 17114816731)) (node (node (lf 102814874558611) (lf 131953878499386) (lf 102814874558611) (lf 102814874558611)) (lf 811075) (lf 130307497435301) (lf 3178765)) (node (node (lf 1335331) (lf 117661971955796) (lf 1335331) (lf 1335331)) (lf 7315497029) (lf 1941613) (lf 3547567))) (node (node (node (lf 13221601413) (lf 10469212167) (lf 13221601413) (lf 13221601413)) (lf 3154468903) (lf 8120967253) (lf 9445818464107210014896)) (node (node (lf 14026940553) (lf 131951865233436) (lf 14026940553) (lf 14026940553)) (lf 68723839311931) (lf 123710025195735) (lf 141304224522429)) (node (node (lf 85837127663781805736230924) (lf 16912449600) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 125907571875973) (lf 131407143526567) (lf 3522841)) (node (node (lf 55528357404677) (lf 126458870415456) (lf 55528357404677) (lf 55528357404677)) (lf 778319) (lf 110016382146554406048989228) (lf 3178833))) (node (node (node (lf 40134926082057) (lf 14362001415) (lf 40134926082057) (lf 40134926082057)) (lf 16040583343) (lf 16846135515) (lf 2023635)) (node (node (lf 46730922074131) (lf 15435874344) (lf 46730922074131) (lf 46730922074131)) (lf 16980091053) (lf 53332555735073) (lf 141304358985919)) (node (node (lf 4228128799) (lf 16107724912) (lf 4228128799) (lf 4228128799)) (lf 1646665) (lf 57731273269289) (lf 3375401)) (node (node (lf 15503515811) (lf 139654083887216) (lf 15503515811) (lf 15503515811)) (lf 132506252353737) (lf 130307497500845) (lf 3514795))) (node (node (node (lf 95118293049477) (lf 327704) (lf 95118293049477) (lf 95118293049477)) (lf 131953275027600) (lf 68725987057741) (lf 2023655)) (node (node (lf 10256777031044682629126) (lf 126455380754476) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 140200551866543) (lf 7181492323) (lf 141304291786976)) (node (node (lf 1318945) (lf 14227767375) (lf 1318945) (lf 1318945)) (lf 745551) (lf 131957033582792) (lf 3391803)) (node (lf 10994736881380318601250) (lf 1744981) (lf 110620845065368920025317422) (lf 3342703)))) (node (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (lf 130303739125901) (lf 1108003719927611542) (lf 13577312605488510795824)) (node (node (lf 5435957261) (lf 102265050841116) (lf 5435957261) (lf 5435957261)) (lf 94905178115550791936065562) (lf 139103053717709) (lf 9372081034554964132026)) (node (node (lf 120409073901723) (lf 548928) (lf 120409073901723) (lf 120409073901723)) (lf 1859779) (lf 1062975421309026468) (lf 3162383)) (node (node (lf 11208532131) (lf 131955623329876) (lf 11208532131) (lf 11208532131)) (lf 14832771277) (lf 68726792478821) (lf 3293509))) (node (node (node (lf 7231862348606289805445) (lf 11543085063) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449468967) (lf 8120868889) (lf 9445818463007429755056)) (node (node (lf 7674638256168252833928) (lf 11543085096) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35738221912093) (lf 140202833862815) (lf 1153060609606779068)) (node (node (lf 121506572230797) (lf 1597519) (lf 121506572230797) (lf 121506572230797)) (lf 125908377182341) (lf 8781695141208057757862) (lf 3391773)) (node (node (lf 15369281699) (lf 139653010145376) (lf 15369281699) (lf 15369281699)) (lf 1827023) (lf 132507057873069) (lf 3391829))) (node (node (node (lf 79174032212100) (lf 15301640199) (lf 79174032212100) (lf 79174032212100)) (lf 35737416605737) (lf 14967070875) (lf 137455464104146)) (node (node (lf 10537312403) (lf 17046683688) (lf 10537312403) (lf 10537312403)) (lf 1564735) (lf 141302345490593) (lf 9445881521099734106334)) (node (node (lf 4228112407) (lf 17046683715) (lf 4228112407) (lf 4228112407)) (lf 114912455614661) (lf 66527500738633) (lf 3522857)) (node (lf 26940786663433) (lf 8855378520966094717072) (lf 8855504637150434525356) (lf 3457381))) (node (node (node (lf 918828891648401540) (lf 548888) (lf 918828891648401540) (lf 918828891648401540)) (lf 1548437) (lf 68725718491165) (lf 8523849851)) (node (node (lf 963857191810515078) (lf 139649520484396) (lf 963857191810515078) (lf 963857191810515078)) (lf 35738356260913) (lf 15772475619) (lf 3195139)) (node (node (lf 53330676293663) (lf 15033172047) (lf 53330676293663) (lf 53330676293663)) (lf 1794253) (lf 7315742763) (lf 3195197)) (node (lf 129204227498147) (lf 121510330785989) (lf 140203907735787) (lf 3457393))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3252619) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1053937981860438178) (lf 120960574963860) (lf 140203773485231)) (node (node (lf 647215) (lf 14227767320) (lf 647215) (lf 647215)) (lf 1564823) (lf 139103322218715) (lf 8523833435)) (node (node (lf 32437539397651) (lf 12482895930) (lf 32437539397651) (lf 32437539397651)) (lf 1441187619047702560) (lf 13134568226422340206660) (lf 3350935)) (node (node (lf 53330676293657) (lf 16107823216) (lf 53330676293657) (lf 53330676293657)) (lf 1053962173398220994) (lf 16846266603) (lf 3350935))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (lf 8707655931444491223180) (lf 5839167513) (lf 132507192107217)) (node (node (lf 5436088337) (lf 10469629980) (lf 5436088337) (lf 5436088337)) (lf 1126004373065261226) (lf 9298167940976811278492) (lf 14020088513050138345532)) (node (node (lf 981886983952621714) (lf 14227767360) (lf 981886983952621714) (lf 981886983952621714)) (lf 97926090784102505085681668) (lf 108202919607636519910162470) (lf 3326223)) (node (node (lf 1017906985415508131) (lf 125358687682646) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 13758931085) (lf 62129722662957) (lf 3424585))) (node (node (node (lf 1122439) (lf 1105984) (lf 1122439) (lf 1122439)) (lf 12819243183) (lf 12691900407449786155080) (lf 1007699)) (node (node (lf 10403094675) (lf 13422362664) (lf 10403094675) (lf 10403094675)) (lf 12685107373) (lf 9371954918371161129118) (lf 14093884496544902529118)) (node (node (lf 8117288054694580748428) (lf 15033172035) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1630279) (lf 62129454243941) (lf 3277089)) (node (node (lf 1026915284114751620) (lf 139653278580836) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 101553310987325458780586000) (lf 132507057823949) (lf 3244381))) (node (node (node (lf 42334217805837) (lf 16107233392) (lf 42334217805837) (lf 42334217805837)) (lf 35737416572945) (lf 68725987057755) (lf 8523800679)) (node (node (lf 14295474325) (lf 109962706092076) (lf 14295474325) (lf 14295474325)) (lf 69823350956063) (lf 9445746397716005126304) (lf 9408965512754617893054)) (node (node (lf 14966595743) (lf 123158724870216) (lf 14966595743) (lf 14966595743)) (lf 8560226109437932765320) (lf 62129453998121) (lf 3391789)) (node (lf 10920940892388331913224) (lf 14430150867) (lf 62129856929895) (lf 3539303)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (lf 33538393350181) (lf 1761367) (lf 9372022478413690945710)) (node (node (lf 1433745) (lf 15435874328) (lf 1433745) (lf 1433745)) (lf 12819161239) (lf 139103053766813) (lf 16980599003)) (node (node (lf 87421711769747) (lf 123157785346106) (lf 87421711769747) (lf 87421711769747)) (lf 565315) (lf 13134568226422339960868) (lf 3383707)) (node (node (lf 123705863938193) (lf 16913129596) (lf 123705863938193) (lf 123705863938193)) (lf 7315529805) (lf 16040943787) (lf 3473729))) (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (lf 1433647) (lf 5839069209) (lf 141303419314353)) (node (node (lf 14026940557) (lf 123155772080156) (lf 14026940557) (lf 14026940557)) (lf 1548349) (lf 69825364451415) (lf 139105067049149)) (node (node (lf 85837127537679366701088780) (lf 15435874368) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 112713432342661) (lf 128108608643239) (lf 3277079)) (node (node (lf 24741763391493) (lf 138552827412566) (lf 24741763391493) (lf 24741763391493)) (lf 8707854109071898083468) (lf 68726792429613) (lf 3260747))) (node (node (node (lf 1122313) (lf 1695879) (lf 1122313) (lf 1122313)) (lf 16040452267) (lf 6376087579) (lf 13651140118577370775602)) (node (node (lf 945840594210685075) (lf 14362001448) (lf 945840594210685075) (lf 945840594210685075)) (lf 139100906021037) (lf 6510338081) (lf 14093884494345342271550)) (node (node (lf 8117414157133615890572) (lf 15435874371) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 7896134315035445444742) (lf 62129454243881) (lf 3227943)) (node (node (lf 56628003266595) (lf 139653412798566) (lf 56628003266595) (lf 56628003266595)) (lf 114912724066449) (lf 132507057627309) (lf 3318163))) (node (node (node (lf 95117487743109) (lf 17046683655) (lf 95117487743109) (lf 95117487743109)) (lf 132503030849709) (lf 68725718605853) (lf 17114783959)) (node (node (lf 17044108140563) (lf 117659287601196) (lf 17044108140563) (lf 17044108140563)) (lf 12819325103) (lf 6913040483) (lf 141304224686305)) (node (node (lf 12819095703) (lf 13422755912) (lf 12819095703) (lf 12819095703)) (lf 647245) (lf 132506789404873) (lf 3457327)) (node (lf 58827831877675) (lf 14430134419) (lf 69826572574767) (lf 3211631)))) (node (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (lf 90673421238059478307602444) (lf 1108007568553951430) (lf 62129856913457)) (node (node (lf 927837191354318982) (lf 17046683672) (lf 927837191354318982) (lf 927837191354318982)) (lf 94905178124558541550665770) (lf 139103322218701) (lf 17114816699)) (node (node (lf 120407060603027) (lf 12483231802) (lf 120407060603027) (lf 120407060603027)) (lf 1614019) (lf 1062977070778040516) (lf 3195149)) (node (node (lf 2617548835) (lf 123159530176596) (lf 2617548835) (lf 2617548835)) (lf 5167947789) (lf 62129722712165) (lf 3178821))) (node (node (node (lf 11074183301) (lf 10470088732) (lf 11074183301) (lf 11074183301)) (lf 4228243499) (lf 6510256153) (lf 8892402629997261095088)) (node (node (lf 11879587985) (lf 10469965852) (lf 11879587985) (lf 11879587985)) (lf 33539064438813) (lf 140202833862875) (lf 139104127525053)) (node (node (lf 103914654638235) (lf 17046683712) (lf 103914654638235) (lf 103914654638235)) (lf 125908377247941) (lf 131407143297191) (lf 3162395)) (node (node (lf 10773348923200854310916) (lf 131956428636256) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 909391) (lf 110016824881924623630434348) (lf 3211601))) (node (node (node (lf 79791760533807327459983364) (lf 14362402902) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1450033) (lf 14832853147) (lf 2056419)) (node (node (lf 15944596496389) (lf 16107044904) (lf 15944596496389) (lf 15944596496389)) (lf 16980091037) (lf 12986944728738600452128) (lf 141304358756543)) (node (node (lf 6375612447) (lf 983107) (lf 6375612447) (lf 6375612447)) (lf 44535120437257) (lf 66528037642341) (lf 3408169)) (node (node (lf 15503581351) (lf 16912449656) (lf 15503581351) (lf 15503581351)) (lf 123709085524113) (lf 139104127393965) (lf 3375461))) (node (node (node (lf 112711552966797) (lf 11543085080) (lf 112711552966797) (lf 112711552966797)) (lf 3959840803) (lf 68725987057693) (lf 2023639)) (node (node (lf 10671546515) (lf 131952938975276) (lf 10671546515) (lf 10671546515)) (lf 140200551866527) (lf 15504023779) (lf 141304157569248)) (node (node (lf 18144022470681) (lf 14228774996) (lf 18144022470681) (lf 18144022470681)) (lf 876623) (lf 131957033566408) (lf 3440955)) (node (lf 96218878664867) (lf 6241820741) (lf 110621361578709332567638062) (lf 3375473)))) (node (node (node (node (lf 2483101701) (lf 3441021) (lf 2483101701) (lf 2483101701)) (lf 103915728511117) (lf 1108007568553853078) (lf 13577312605488242360368)) (node (node (lf 2214731785) (lf 10469507100) (lf 2214731785) (lf 2214731785)) (lf 105016045559979) (lf 121510330736797) (lf 2072701)) (node (node (lf 120409073868947) (lf 1597504) (lf 120409073868947) (lf 120409073868947)) (lf 1613893) (lf 1062977070777794724) (lf 3211535)) (node (node (lf 11476967587) (lf 14228062292) (lf 11476967587) (lf 11476967587)) (lf 15906513101) (lf 59930565189677) (lf 3162439))) (node (node (node (lf 73735) (lf 11543830572) (lf 73735) (lf 73735)) (lf 7449600047) (lf 8120967241) (lf 1007735)) (node (node (lf 1204243) (lf 12482723880) (lf 1204243) (lf 1204243)) (lf 68723839311917) (lf 140202699612375) (lf 1139548160517701820)) (node (node (lf 121508719730843) (lf 14227767363) (lf 121508719730843) (lf 121508719730843)) (lf 7822338331541218279556) (lf 9076843046387410583718) (lf 3440925)) (node (node (lf 11611185285) (lf 126459138850916) (lf 11611185285) (lf 11611185285)) (lf 1958095) (lf 139104127639781) (lf 3424597))) (node (node (node (lf 109960827576454) (lf 15301927012) (lf 109960827576454) (lf 109960827576454)) (lf 26941055115281) (lf 14698569883) (lf 2023543)) (node (node (lf 117108525670547) (lf 102266124582956) (lf 117108525670547) (lf 117108525670547)) (lf 35738356244527) (lf 141302345375905) (lf 9445881521099734106302)) (node (node (lf 6375596055) (lf 17047249022) (lf 6375596055) (lf 6375596055)) (lf 128106595147973) (lf 66527500738601) (lf 3162411)) (node (lf 26940786647049) (lf 1728595) (lf 9298240007368015970476) (lf 3539301))) (node (node (node (lf 253969) (lf 1597464) (lf 253969) (lf 253969)) (lf 1351829) (lf 105180088500219139439820828) (lf 8389615723)) (node (node (lf 2214797321) (lf 12482773050) (lf 2214797321) (lf 2214797321)) (lf 35738356260897) (lf 15504007331) (lf 3227907)) (node (node (lf 35736342732825) (lf 15301640271) (lf 35736342732825) (lf 35736342732825)) (lf 1925325) (lf 7449960491) (lf 3309885)) (node (lf 129205167038635) (lf 121510330785941) (lf 140203907735783) (lf 3482023))))) (node (node (node (node (node (lf 1106053) (lf 3375481) (lf 1106053) (lf 1106053)) (lf 1053944579064430763) (lf 117112082825364) (lf 140203773452463)) (node (node (lf 9961593105864873607174) (lf 14362001432) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 2023615) (lf 123709890977949) (lf 8523833403)) (node (node (lf 50031738724379) (lf 13893058618) (lf 50031738724379) (lf 50031738724379)) (lf 11806208975238779502624) (lf 13134568226422340206628) (lf 3482023)) (node (node (lf 53330676293649) (lf 983119) (lf 53330676293649) (lf 53330676293649)) (lf 1679437) (lf 15906726059) (lf 3375425))) (node (node (node (lf 4630814725) (lf 3383707) (lf 4630814725) (lf 4630814725)) (lf 8707709976289488486540) (lf 8120967255) (lf 132507192107185)) (node (node (lf 9731940489) (lf 13892812828) (lf 9731940489) (lf 9731940489)) (lf 1126004373065261210) (lf 9298154428528259072156) (lf 1711436585126035516)) (node (node (lf 1286173) (lf 14362001472) (lf 1286173) (lf 1286173)) (lf 97926681079912863791333380) (lf 108203214755541699262988326) (lf 3358995)) (node (node (lf 1351717) (lf 126458199326806) (lf 1351717) (lf 1351717)) (lf 15906611405) (lf 68727060930637) (lf 3162443))) (node (node (node (lf 1237127) (lf 1597575) (lf 1237127) (lf 1237127)) (lf 16040468655) (lf 1794139) (lf 1007667)) (node (node (lf 14161191059) (lf 647208) (lf 14161191059) (lf 14161191059)) (lf 12685107357) (lf 9371950412022486253726) (lf 14093884496544902529086)) (node (node (lf 8117414157133615939732) (lf 15033983072) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 56630687899719) (lf 66527500755045) (lf 3359011)) (node (node (lf 1368103) (lf 131956831289446) (lf 1368103) (lf 1368103)) (lf 101553901283135817486237712) (lf 132507057823917) (lf 3277149))) (node (node (node (lf 9887797112474236461060) (lf 983047) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 62126769446953) (lf 53332555816989) (lf 8523800663)) (node (node (lf 14295408773) (lf 11543371820) (lf 14295408773) (lf 14295408773)) (lf 69823216705583) (lf 1153045214564843680) (lf 141304359002353)) (node (node (lf 10671579287) (lf 125357748158536) (lf 10671579287) (lf 10671579287)) (lf 1044945627757707400) (lf 66527500509225) (lf 3440941)) (node (lf 1400875) (lf 14698586323) (lf 69826572574827) (lf 3359083)))) (node (node (node (node (lf 1204359) (lf 3473785) (lf 1204359) (lf 1204359)) (lf 59927477755949) (lf 122609976631495) (lf 1974385)) (node (node (lf 1302663) (lf 16107044888) (lf 1302663) (lf 1302663)) (lf 135252682260630) (lf 123709890928845) (lf 16980598971)) (node (node (lf 102815008792731) (lf 125356808634426) (lf 102815008792731) (lf 102815008792731)) (lf 581699) (lf 130307497681093) (lf 3211529)) (node (node (lf 88521290514576) (lf 17046683727) (lf 88521290514576) (lf 88521290514576)) (lf 5436448781) (lf 15772442795) (lf 3506497))) (node (node (node (lf 10000375941) (lf 196615) (lf 10000375941) (lf 10000375941)) (lf 4228259887) (lf 8120885273) (lf 141303419117745)) (node (node (lf 10805715081) (lf 125354795368476) (lf 10805715081) (lf 10805715081)) (lf 35738222026797) (lf 69825364418591) (lf 141304224653533)) (node (node (lf 85837127663781805736280084) (lf 16107044928) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 125908377215173) (lf 131407277777063) (lf 3408153)) (node (node (lf 55528357437477) (lf 139652339056726) (lf 55528357437477) (lf 55528357437477)) (lf 663631) (lf 59930162339885) (lf 3293515))) (node (node (node (lf 22541666164741) (lf 14227767303) (lf 22541666164741) (lf 22541666164741)) (lf 12819226791) (lf 14967087323) (lf 2056439)) (node (node (lf 1220629) (lf 15033172008) (lf 1220629) (lf 1220629)) (lf 139100906021021) (lf 53332689952801) (lf 115457101795695841518534718)) (node (node (lf 1302559) (lf 15436636262) (lf 1302559) (lf 1302559)) (lf 8486430125394151096454) (lf 66527500755017) (lf 3309863)) (node (node (lf 10846892702916925472774) (lf 16107110512) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 132506252353741) (lf 139104127590605) (lf 3342687))) (node (node (node (lf 95118293082253) (lf 17046757502) (lf 95118293082253) (lf 95118293082253)) (lf 132503030833297) (lf 68725987057749) (lf 2089207)) (node (node (lf 47830433718291) (lf 123156845821996) (lf 47830433718291) (lf 47830433718291)) (lf 12819325087) (lf 7181475939) (lf 141304291885296)) (node (node (lf 14966579351) (lf 138551887888456) (lf 14966579351) (lf 14966579351)) (lf 745549) (lf 132506789388489) (lf 3178801)) (node (lf 10994520702001000833058) (lf 14698569875) (lf 69826438324327) (lf 3285391)))) (node (node (node (node (lf 1597603) (lf 3375485) (lf 1597603) (lf 1597603)) (lf 103915728511147) (lf 999917328870719638) (lf 13577312605488510992464)) (node (node (lf 1187857) (lf 10469310492) (lf 1187857) (lf 1187857)) (lf 94905178124558541550665754) (lf 123709890863261) (lf 16846250171)) (node (node (lf 120409073885339) (lf 138550948364346) (lf 120409073885339) (lf 120409073885339)) (lf 1630403) (lf 1062977070778040484) (lf 3244301)) (node (node (lf 2886000675) (lf 125358553464916) (lf 2886000675) (lf 2886000675)) (lf 7315628109) (lf 68727060930667) (lf 3195205))) (node (node (node (lf 13221666949) (lf 327687) (lf 13221666949) (lf 13221666949)) (lf 7449468971) (lf 8120868937) (lf 9445818464107209818288)) (node (node (lf 14027071633) (lf 138548935098396) (lf 14027071633) (lf 14027071633)) (lf 68723570860077) (lf 140202833862871) (lf 1153060609606910172)) (node (node (lf 121506840682651) (lf 13422362691) (lf 121506840682651) (lf 121506840682651)) (lf 117111747289221) (lf 9076870068535266394310) (lf 3277083)) (node (node (lf 11611185315) (lf 15033368672) (lf 11611185315) (lf 11611185315)) (lf 1712335) (lf 132507057873125) (lf 3244369))) (node (node (node (lf 79791760605864921497911300) (lf 15033171975) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 35737416622121) (lf 14967070931) (lf 2056403)) (node (node (lf 46731190542357) (lf 983080) (lf 46731190542357) (lf 46731190542357)) (lf 139100905906333) (lf 123710025212113) (lf 140204578693311)) (node (node (lf 2080595991) (lf 1597560) (lf 2080595991) (lf 2080595991)) (lf 4899512329) (lf 62129454227529) (lf 3424553)) (node (node (lf 1035923583015338118) (lf 17046683768) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 132505178546321) (lf 9298240007368016167116) (lf 3391845))) (node (node (node (lf 774704907479523460) (lf 12482723864) (lf 774704907479523460) (lf 774704907479523460)) (lf 3959840787) (lf 68725718556749) (lf 206716307161192)) (node (node (lf 14429642899) (lf 11543707692) (lf 14429642899) (lf 14429642899)) (lf 17114325167) (lf 15772459235) (lf 3162371)) (node (node (lf 35736342749213) (lf 14362001487) (lf 35736342749213) (lf 35736342749213)) (lf 12175328519692063703106) (lf 1925227) (lf 3506491)) (node (lf 102816082665643) (lf 6241820693) (lf 110621361574202983892762670) (lf 3408241)))) (node (node (node (node (lf 4630585349) (lf 3473789) (lf 4630585349) (lf 4630585349)) (lf 130303739076749) (lf 9076798001593970114710) (lf 13577312604388730732592)) (node (node (lf 3288473609) (lf 10469531676) (lf 3288473609) (lf 3288473609)) (lf 105015911211163) (lf 139103053717661) (lf 1711436586065690716)) (node (node (lf 837756402579759250) (lf 13422362688) (lf 837756402579759250) (lf 837756402579759250)) (lf 55531042054213) (lf 1892455) (lf 3244303)) (node (node (lf 15235063971) (lf 138552693194836) (lf 15235063971) (lf 15235063971)) (lf 14027432077) (lf 68726792478765) (lf 3211591))) (node (node (node (lf 188423) (lf 12482723847) (lf 188423) (lf 188423)) (lf 91277957943850287122169894) (lf 6510157849) (lf 974947)) (node (node (lf 1812127763) (lf 524328) (lf 1812127763) (lf 1812127763)) (lf 68723839311901) (lf 140202699612319) (lf 1153060608667254972)) (node (node (lf 88521223348365) (lf 14228676692) (lf 88521223348365) (lf 88521223348365)) (lf 8412634141899923931268) (lf 9076870068535266164902) (lf 3490077)) (node (node (lf 15369347237) (lf 131956697071716) (lf 15369347237) (lf 15369347237)) (lf 1712209) (lf 130307900350637) (lf 3490133))) (node (node (node (lf 1155085) (lf 15435874311) (lf 1155085) (lf 1155085)) (lf 62125695672361) (lf 16846119067) (lf 8523817079)) (node (node (lf 14295408787) (lf 11543248940) (lf 14295408787) (lf 14295408787)) (lf 35738356244511) (lf 1153045214564942032) (lf 9445881521099733975230)) (node (node (lf 10805829787) (lf 13422420040) (lf 10805829787) (lf 10805829787)) (lf 128106595147913) (lf 57731139051561) (lf 3195179)) (node (lf 10920940892388331929636) (lf 5704933395) (lf 9298226494919463764140) (lf 3359079))) (node (node (node (lf 385041) (lf 13422362648) (lf 385041) (lf 385041)) (lf 12684927125) (lf 105181121517887267174711324) (lf 8389615707)) (node (node (lf 10330320810210796666888) (lf 12482797626) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 35738356162593) (lf 15772442787) (lf 3252619)) (node (node (lf 35736342732817) (lf 15302516836) (lf 35736342732817) (lf 35736342732817)) (lf 1794243) (lf 109412288176133265261609002) (lf 3326269)) (node (lf 102816082649251) (lf 117112149942421) (lf 132507192058031) (lf 3539313))))))
set_option maxRecDepth 524288 in
private def p2462740 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18e25b1c5ad0b5226fa5b0c3c30c3d2d7e2b1867696bb15bc28a4b5b89ea2d2a5acc4f509ee18325abc6750cb52d562c6820496a7044c0a34b518cf61b2237bc8130dee00123ccc8050f312d3e30e8b4d901620343fc4711900a1c425a5c66b0bfa14da5a4c66b168f13f432d4afb8cae0c6435d86b908a22bea5a2c0af0052016a3a9ca0b0ea52d0e3408b4188ea1a8a3d8c7b106ed2cfe1628280967b08141554b3b8b261af259cc48908c12cde249840a966b0acc4f646478c8e192c35287db0a0d2cce0e4852696631a8453dca390c3d1dbe3b780868fb729ec3ed4b2f8b421a82398c80d0e611cce1d184028e171c2c39949f58d1222543ac89a113ae110c4fa89708e3b1c740434b2d89da1482595c07504512ca644a8aa38876275a3acc6891546275a383c7070eb12a8e3448aa2964f021c3d988130e35280650081e48eaf20343ab4b25837e0a02591c3a50a352c862b48516940328043ab4b1f85622c723d5c7ab06ed2c760be8304963729c43aa4b1989da141218fc31f0aae1432587c0c9161d2c5e33089cc954710ec44a49f58d1225744c88aa30d16195c4fa4b15866a146a0d6c1ad03c91f1e15783028f5b1f1c380c3770e021eb2589c07504552c4632b8ada961f059c09249f38caa13dc4f986b6961b0ccc28c4b0b8d4a190c2834b0989ea19c41a5856b0a792c1e5078302960b19cc33a89990846269a581c5070c861a82580c2a505461a6457fc16702412bf60c28a3d0d412b7e2448ade95f70e9c2c3838495f3031422a812095ef021c17587210fde1e0257ac9e70d412bce19a840295e3110c4384adf87ce102256ec4f5065e15ac28c4ad995b22b7456f88a295bb2b6456a8adc95db17243184ae58bf62b862dc863095bb22b42a188a711422b9456e88ab069619c457088b307a60d845758aed070a2bbe2fc84fb0a6d2bb619488a9087621c2575c4b315d30fac20a4ae787ce100a572c8b10aa2225a571c5b709ee1452570c563112d2b7e2b3889693eb27d456d4ad995b22b544564a898d122a2256ccad90ced2b76217887095b70ca42014ad995ae22e432e86610cc622c445584b710e2110c21d88a311520d2c5104ad78cbe19da3d3c0b5048e0252193c3270f4e204c3ca46f98df21e9c1bb4ad5888221c2569c4ed0a0d2b46153845b0dc92b3e33d86a0959b16043058253049a0a92366c16b08b61312365c6cd0c7a1b2a565c68705292b264cd86ed13291ef640687bc94df1bb45374ac78c8e1a8a562c73f012a2b0e08782ef054d1cfe0fb873e95830cbc28a4abf8caa1af255ec34b083d2aee0898a58957313e428b4ab78f520dda55ac2c5054d1cfe17682a48e131c2439f4ab3855e245a558c9b9057a23ba557c2f305ea0252556c6e9155712dc33686de9553195c20c4aa783f20aa254ec49f104b0f9420244ab89561b220b1c2a70552058c54e470d8e1a20943644aa58cb21012551c68b0d1a0e12522c8ad116e22e444c86e914892a865438a76949f28d440b47df949e1f7a54fc1f904452a761258094953713d428a4a9985a62a5e0db8280952b06fc2e885169527198433188d30696233239dc81b0e752a4626f84e902ca063a547c3a307421ada546c6610cc622341a5888695171a2435b4a898bfa1b72543c7db0cee1c1c4074a85869619c420d4a8394060c2a540c67b0b5a1a8253fc791061529f634086a2948b1a245224769842a1da43504a7b8ffa207a53cc32f0a3129de27685470a1129d600c8315062e0d9a4f2c24502c602523a0c70b0e811da640f87fd0ed11f5e4f287d694e71fdc538c81b0fad24062d6821512021432537c5cb0d7129b61f3840494d719b420c4a1b8aaa19dc50183088f231e4450d86768ecb206c3b24a6981be2962509ca130fad299e2e886b88ebf20543af4a658656146a531ca130e7524fe49f801894c3152c33b4a5f8cb2100a52ec85112ea025252dc3d309d129661f480cc92031d9c3ecc80d0fb1210648088410031295e374892894ab28941834a5389fe196a528c16b0241293e41387f4949b021c1bb871d149720543d44a4987ca0c742034a4789261012522c6b90d7617044fa4a43893e1aea520c6890d7128fe2488404947b283c18547d18fa61f4251dc3e5083528e640c87f6946f28d43fa4a25944a20923f1c80d0fc528d64138824946720344154a318d1e196a517c80d101528b62f58618945705f41854a2987ca1062513c49f0d7928964138786815b171c137822b015a18ea511c42f12c528861f28414943f11e435148019002193250ec0e505011c963d18705810e1c143924a1b8e16204250cc5c7037e145a3dfc7090f7d285e1158227033a0822508c1851421285650783049427206c3c44a11860a1a8c507c7891033206c40c4a0d87b21392505c8270fbd282600480130389281e0cf8500940b0c14501c80b140320343c549ff826604bc0318105020627f600280870df6205438e46ff826604bc03481050e2e1bf600286ff0df927ee3fe87da93f30fac20f49f78e161e424fac48909360e123ddc81b0f7527ce2428495070927c600283770dfa20143d549ef89221ada4f6c6810d4127ae35089e98cee279e40c89e5903620223b7c71b10261dba4f1c2cb053e089a4f0c18d031602521c0c3810031277e2138441110d2776213843d12c6264c4edc32f0805) (ReplayFast.packedGroup 6 0x2f025efc5d50b82262454c814d028e01cc5dd81150ff92f7602781e084bb09740308214977b2f4c5de4bd1801a2f425edc0150f992f6600b8015001a1fea5e0c0e101b61ff2483c90717812f5e2d2831e97ab021c3f885f297832f4c5e04bc5978a2f4e35d86bf0d161a342ea800c97a3005400b87a4979f0d2c29b8bcd8cb210525e5c26706112f2612d82af0e520c0c080878902921d9402f82148e53096c1578303052e1ca43c447c784b61f1a5e3c6bb0d7e1a2c34685d517752f1635d86bf0d161a342ea8bc3802e00544014bc18d761afc345868d0baa005c00a8840977f005c00a87d2977b1aec35f868b0d1a175441ec01710792eee00b80150ff92ee612f861e976f187c3ab87f8976b098c30f4ba397462264157889a97470ac415d88dc973706bc0f24b698cd6180c29b4b6588ea06040974b59936215744674b398cae1012572c3d90dd613a2569c2590b2e2932562c67b100e20444048a3513ee20645a8830506061a8c0aa844907b6028c38287ce956f180c27d85908dab13a436a84e0948b07e45d1801694472e3400a49ff900610bc3f44971901a1104401495d93be268c217888892b31a642304957912a254e2218970929f253c511887e929f10ac22188869297250c4448947888625924a1c441127f10f443f493b882e10643388348927313dc32d491d89c613841e986ee91c70ca41e4848f0759230e4508b9b044e0e9420448a1874e0e8c204487d8d32212c1534865821e0bbc151485d85e21a54152485991a2168446a48518d4e1a84236847b0cfa1eaa426c4550d320aa229fc657080d14ee29d86510a7d212e08e837e908f25d40fc81fd001a20f600a8812906b0c542044827806601e240dc2cb158920564538a448033219400c480d90b22032402c86b1009200e41888028ffb21a43fe47fb908a1fea409c851127d1fa642a87e88fcf21843f347d3906a1f4a3e6c85d0f991f0643787c08f5f20e43d747a5907a1e923d0c8490f411e163468ad2870b21341c2435190961e1218bc04b062d0d3e1dc8350869b0ee41a6434987720d3a187c3b1061e0d221c2c8470709005e00b8384801b00341c24015802a0e1200cc953003120364a38018900b256400c480390fa00623fec95700311fee48e80188fd3250c00c47e7929e00623e9c8a100311f364a580188f83257400c47af918600623d2c8e300311e8649c80188f0b24ec00c437f86fe006218bc31700310c6618c801886f30de400c4315862a006218dc31b003100163c280048f071e143c1477f8f0a1dfa3b1c7850ec51d463c287508e331e1438c43778f9a0dda043c7cd010d1e6e3e6879a8f3b20143e0474d900a1d323cbc8050f411e4e40a8ab68df7205437d477b902a1fa23b9c8150f2d1db640a877a8e2b205438a471b90261c6a3aec8130eb91cd640987348ed7204c3ce475b8f261d6a3a3c7930ed51cae40687a48c9b206c326471f90361c7a394c81b0ee51c8e3e98722847f1ff411f47278ffa1fea2bfc8270afd066641381988183209c060464d900619322bfc7e70afd0dde3d78376847f1db411f41998e8e0662060c72701811c8e39580c08e3f1ca406040878e46021a38dc71b010d1c0e38f8086800b1c0c00242b5856a27fa566cb6516d129164508a448f530ed43d443bd877a2b32568c69915a1277621989dc93e70c6c4f94ad387ce2ce23d3c6e715c917de2a38ad283a301040e841cf8082073a2fac3b50be90f1e1d783c68be70ed42f944b1876a17da1edc3b309610c96186832480af00f402b4055807a01521a4c04306910f161d783c481e700fc07943b7877a2d6219ec3bd0f4d016e18a833c808b011402d405d808a01720ebc3b707b503ee02380fa809301240eb4609877a1822262c3bb09890fc618c83f0867f0c5419f4341862a0d02305c3bd0c15281e18d8a068a030c6c28044c78776131a261c3bb09850d4618b8350869b0c5c1a6460d877a18321a7c317069d2d561268b54968b01145a24af982722be2366c3bb0d992ece2f584ed0a45292e25b84e2946719c41a585368e431c8404347c989620ddc52587c88df71bec002480b901628cc3634bb18aba158c4df4baf83f6088a3bcc7930ef11dc6413877093cb02d44f24bad89f20692386c4a90e192eae25b8ba987a6137a400c82710012e9e137826d01292e960fc82a497471a5c15247ed83f606923d4c3770be61ea440a87ec974328d44034b9f884610ec4434b9d88a6113c36f4b9b874e0ea41134b99808e0124437866f051d2e5e25b86e4972b006c37e4b938ac62b5a5c8c6590cae16425c7c2cb171b1a5c0fe82a4971717ec36e4b898cf62b5c4f3869e87370e6c1d38636970f171c28e4b858d2e161c1524b8382420a9a256c4af095a29323a1c0870e36204c3a1441d8c061b7220bc4170ca610725c0c67b0d451d2640a87488fdf19c41a5841c864f0c9c1bb47218fde1c825bfc6e50c0e02525bec5930d3d2dee219843b11112de6037814296e3173431b4b6996d22dc21a1c31506852dde2b685fd0c712dd62fd85bb0c6d2aa633684b715521b7a5b9c34b08292dc631c863b074e16041c24b6f8bc61b1a5b6c451089e105258bc65f162d2dae1d0839b06c12d9e5b385670a9e234a5b4c315062e0d825b3c8c50aa225a2371c2f705f20252370c6e30c9e1b825b2c3bd076e)) (q (ReplayFast.packedGroup 6 0x10ec43b4c2d800a30a461688789787220c345868d178530b6616888f0dda2dea618c2b103020c12617c1b71626005a616cc2d05c21a1c32f86c10c1e158c13386f30cee201c408880f146a27dc393846b0d920c0c44684a9055a10dc5cf84e110fe0d2c33883bf082a187c32b8b3a985b22543748b7a803b077c00e81e29857036c0708802985310ec0024c2791de06fc4d84c2185c21f1a60fc05303c13076156828094af295c49a4c1b9836274c37689ba98371ba437389b4982f0ebc1da861c982b0b4c16a8898980f0c6418d865a97b313243794bc982f20b7c1824b5d92f61bb44c14abf84ae0b7418148c98ba21af20aec26503060c2204dc68702ba026a3c7c15302aa1b22394c3b507661b12173c68705ce17b436346ab957e146a002c00511ad165646485948c970b843644595801a005c00a87ae88d70b845fa4005800a2752174c74d03a1086e2f385950c31026e17486c8800b22444ce80050136086c4e742b586562d7210dc43912da10d452d89b681db262435f86bb0b7217243468bba8137001448a89891122267407686550d161a344fa8bbb04360ab416982d50d5624c447b88b504ce0b845f78b1f13921e243c6876514e21c9c21c896d018e27042ac85a5035e187c10a809b0a19086e4ce8891122a0014076868b13121a345dd89f50cf21afc5e385930b9e23dc4e08931035e156412f886712aa0b841578c150f8e1e243c5876514e21d5c10a82110a1a141c0ef81eb03d2009432581d117921ca43a58bd9116903b64c3886712aa1aec35b82ad05a60b542c9893111ee22d4133817d01ae0c2c3c4878b0f1a1cec3b28a710eae1c9c07689c10ab206bc30c825d042a084428381df047601940f581ed09da074415a874b08d61e4a076c93104ce1aec156817d06161e343938c210d6e164c4c485cf0b7a2eec07689c90a9a2fbc30c89d70bc61b6c25e8c1881db24c41338c2109ea306c32d4005800a24c2063c32b0ad61452002c891133a00144e786ed0a21026e02f831d077e0eb2002c891122a261c433899d12aa099c06389c10ab2001447b82af182e16940d787890f161e343c7876514e21d5c39382150422141c28681df0c3e0e3c04d81eb03d2192c32484ed064607443a5874f0e2a1bec043806701a203b2002c0c713821564133860f112224544c4899d05a6086c45a82b102fa308418587870f1628d43ab843912da001432a86570cf21a24345868d0eb21aa43798bbb05c20f2460f8c1d180e15042f186c70d96199c25484151355301e1a584e1135612a46034c1d838e07540e981df0412069c1118229015609ca3b1c6671355001613382b102fa0c2c3c687270f1229c43c38771041615644c4898710ce255435e85930b82175430c8bbb088e10d44db86e913ae0b8434385e70bda306c32d84eb0a0e14140d481b106421ec43b1800503e209dc14a4be18a0e077c27581c70a71086e16980c713821564133860f122a2f8435e8593043619bc33989d7182a272210dc60f17c2031c48a821b18392f8616989890d161a343548bbb00ea05340a4827d01b604945f08c238126022c1394c1d938227241698559133a099c44886bd0b26307460ac2e10bd62fd45efca370c31086e169898904361a2c3468bbb00ea05340a48bc101b62c3c09281d302d20a3a10dc2d313121af42e085d517be2eec13e8bc109fa074c0d2865b043611740a440c784ce183c4488915133a305447b82af018e10e44b6856b1845309621c896c88e31a2c2de86bc818f26744488471034e099c15780c70d62145c27a8c22818f26744488471034e099c1578c21182e1e243b280c7184727245f78c1d93ae1ba4288c435136d031e1408869131213d428c8517074600dc2c986a90b7a196c5dd80c708ba0c54074814903a6017c0d281e7042511c613382af1842305c3c5875717ca25b460e856b13922fbc2388759116a0b5428886bc984319bc33989d7183f2fbc4e44c1d983a1ac416a88b508e2272427a8c1e88e3035c0be8267182e1e2c3ab87890e760abc4c3886712aa15345f781e503be275c02881cb03921ba42384c1f84f2145a60ec267182e1e2c3ab8be512da262428886bd0caa1a2c346851506562eea288c267182e1e2c3ab87890eca1cec1578989130e219c4aa85930d52173c2de8211177607ac0f48c1b0cb613d427c851113920a042a68bef019e2f040f289d7116a0144374817d08e326dc23882b498370fac60cc4251355305e15787c706160b840c289d70dd226da60ac98905a606fc2e882810d7a1954345868d0a362eec01b83a5045208ac120820904e6004c0458125029203a241ec00d1079304e1708b1e9823178c36e4c0f85aa1aea5ecc1050df51c8e0e380eb051d03b608280ed0e451c5e3cc87169247248c5ec4bbf801a2efa5fdcbfb083530363c38a350d95302e17182e50e05302600287b8980f199c3644c058d0e0b842554c03835e141a600c5810c112ffe06180fa97fb06140be88ac94e729cc30c4bfb81f2131420a4bf98d0e12aa5fbc9a5035e23b25fac68717d12fce18e850897e3178c30c4bef8d0e0b845f6c303144a2fa25f5c3bf09c912ae33384aa97d319942f586c697cf067c32d4bd38b961afa5ddc00d17752f1e4c48bd3178d2f96029856503c92f8e33885430aca14dc1a5896c97c326241408b13002e) (ReplayFast.packedGroup 6 0x28e430c4c9b992e16b44fd881f0d4132663508a390c2d24762d0891c992f16b46014b87837e2e1a64ac4f91431322645880e1191131ee07b83ed150930de16880db050105d61338a2a8207040c0ba812e942311bc508491d8d020acc1338afc84e309c463d47eb87de196a386c065149909c600286810fd6158c2a885670aba150c34e870d110a265c4b08999133613d450c8441132a23ac49282711342197c61082e10f0e28d4621891c84e31bac1388c370b8a16dc25a883c99270d6c318470d8fd6158c2a885670aba150c002843b111621fc446888f09ea286443a870d14b62dea648c2db0dc11c3643c86810d3a324444a86f10cbe308417083d30f0e1c342704c918dd62dea138c66b09ea17f429c86310c660f64121827098e725ec6394c8f92ca0d2c4d14c8d84b62bf2644c8b101b61f9a626c4f5143130fe2778c02951b01bc0a647eb98f600143f58c4d110a1a0443c82b3151a201c4048a3510321a8c2378889187e138c44a84a90cbe192a626c43b0fd600144928c891899322e07080db10253226159868104ce322c4cb8c890b2616a447581bf088611042178961132a264c63284e3096e26645f789a099171684644cafd166226541df84e88c9b09dc1ef864c990f08ec11881de990b1a0415c8a1e990708c43d44c8189de141263fc5fb0d221b6a63ec833113e29323f5c7eb18f721dc21d890898f3096c63bc185061531ae12b82e30605311e3af871c988315b45bfc67309fa074c29c47eb800a1fac4428c41151b220c4188677086e2dec5cf865d0cbe198443f8895111a2a3425b841509c2105c32b83d501f21b8c5bf4c4190f20acc440882f10f61a044038811101228d44fb8819157e1a84351846f072e11a44448c41111e1bac44a865f05c231ac18283030af21e3c1328a4c988321e4159868110122064351847910e211a43508397102227dc55f875b11062204417887b10621a74307859704ce16a42d086ef0f260c2c181887511160b6c16f82d1037e1c74140866f012e027461581e309f2071c14781a5084607d444380f901291fae0028c4708761fac4cd4c2998820a523f5c7eb1012206440889f7100e28d44b9893d109e1a0449282b3157e2f2463886a10d461c141cb8c290f62119422489950dd6268432f82e116a130a649282b30d021fac40488190d42201c51a857918d626843758c288fd719dc220865f132a1bac4d045b38b660ddc3f54c7590da256c5264c7390ae25145264c7184ca060c1854c6f915a0b444774c6d937e26c437589c498d7197c17086c6988f0014623843b124931a622189608f5b1eb423e4c6789921bd262ac4770b4e1a7a61ac4f11869311e30786810d3a099c15986f50dde10ec427893d12e6110c2178961132619b425b84e1077e2cc42c985a90b42169c2cb88eb132e06fc63289990cc22d7c408880f13ee1c9c185830318aa2afc30e818302fa0b6c52685e311521b94223869105a2311a632c4f50ad6145a62ec97d1292216c5264005800a2ef462e4a0394060c0a631c263117531861f5865a98bf19bc36f4c5d919610ec4394abd8ce22af20d6c04f0359316e0c1870298b313e428d4c57809e06c40f24bbd800a2ef4449843b133d06560f2819503c5315616f81790611314e0288c5183a2078a627c07507591c8e39181e2988309dc37e4c2d8c32187c11d8bc5964e0f124c6c98d002e003400a8804977b00145e28909110a30b45de855d0ace15442b1899712c226644cd8c3b0b8613d4345868d018e20f25dec88518822ef2626c99b088611044b08a5b1329310662086870cbe0b4c49288eb05c230842208787132a28d42718c4389521b22620c9a10882265421784e3096e264a5decc41124a25d45de88eb18421e2c5178ad6988327d435d4c2d921230b42a1855d0ace15442b1899712c226644cd8ac90b8613d406386e7124a268417081850cbe1a1c62082ad060a1e1c51a8c050d8e264c2f18a32988311c435e868d107930b64848c431896183c1568c2d13421a1c32f82d3124a30cc47582e117de308462089990f0e169451a8997088610bc36384f512c2264c2f1856b146531260c28304988724246168c431892312e2208ac898931af4345868d107a19544d08909189623ac492825f0c1e26841578c4117de16946244c4b8d7a1a2c3468655124a183c41e865f12120b841338c4711520ac40be8bef143631264cc8443132e031c4b04c47907a25d403a814d0292036c07081251026024c0458273185d310612f86870cbe0b8461086f30f0e1e3451a87271881310e61689a10cbe19dc40889f7188623ac622cc211249310e61689a10b26172c4cd8c43124920f64ba883c9887197c33b8807146a203c393868705c2099c3798c418d92187c25483bf09c130b63748c29888226525e2c005185a30a45e2855d0ace15442b18c41111621fc446888f0caa2f0c2e480c6978b21dc6218bc50cbe19dc40889f705a631125e2c8771886197c4418677102227dc5e28c4590ea308443c4bc38d1a1a2c441800d1785310e61f8894988315742b1888b1876223a61fcb7b14962e7a61ec31d0a3530ee2e186b692ff2f6c4bf4c39879e13925edc5c30b9e26164c28017001a005400c497f937e25fc2e48017001a2f6a61bc3d309c930ce12f826711bd30b60028c2d186530d60d485069867))) (q (q (ReplayFast.packedGroup 6 0x7e442e8a450c161a746cc8aa71b3e15140db8221045209542c983a7073a1bbc6808cf71336271c4e989cf0cca19dc2198811136a27dc2748db782e60c2267bccf7138a26844eb8b17143605cc2748b7a99ef19ec67b89bd1332272458b8a1b086605cc27489b29a0324ac49689351a0224ba522caa7002e0b2c52281f909fe06dc14181a49b6b08840d2824304e536ce0fc84fd03a606dc0d24db1802603ec6714dab8d2e160432d854106960fc26d4c8cb132e15744ce460b9b562a9c6d48d9b13a9091e123860a9b5f0d742a04dab954e36ac6d48d9b1ae627426d4c2cb03f2206c6d44dab859607e442e82cb03f2206c6d58dad836e0882174c2e9181536ae12a81b705962a9c0fc881b1b3e08a42c98d9b1386276432f85550cee203c39386190bd6272c27e81d3034936a60db82289b4f007c1aa83e09a2b345456b4da5844e08842c981a70a0d368e4e089cf0b4227526d0c68f1485367e0dc8d9704512c560dc85d31629367633d84aa9b2f16fc6cb481b80222a9c03a806f002e1a5c40d4d9b8baa170400b4d99836e34626cbc5d3002d15162a28d97137a15344df4d978a9215644e3454591a223542a288d29b2b16842864d938662038c2034d918d720e9c35d4d8f8c7a1a826c6c9d7136e1bac4e74d8b828e052c054807a954f0b2c08b8699154d36262b187d9145e141c31f8b5e94e717ac5394d8789321d6435d4d598ade35626c2c1bf1a3135f61008d7c9b0716b40d787689b0306ec1404d7f810e1fc25c5c691171535f634b82a89af716dc28b4d798d32045c153472d8b721ae2079c7210e5a03ca6bbc5ab08e61a9a6bac5c50b6e26323a1c74303111b5624986d4998b1d5c662431f96360c7a5cdc55f173535ce2e685bb131935c608b814a9adf07f42dd85f90b21357e34b85870555256608b89589ab3196428a4d55994a1452616c041185921f6007887c8e1f0f9451f45e189fe1c3a2ecc5d906fa178212cc26904b130b660b8c2c99cf0ed467340f1807e03c2256c3b3095930be1688c2e8def19646ac43e1861a1bda188c31107c131d64c78c7498fb229463e4bfb8cea2fea5f1c56317c52d0e15c8b4296cb0afc5b2487d8d3221f2683c66d1a0d2c8627a8b20818f13d406342b58b8a0ad2686c6751aa9342e2b68d0a9917170c6864bdb81ca322a5e8c5bd17b52ade3488ab696d313ec5b448e991d22f425ddc9891775347e34b8d1e904f0e94413434f80960d3a1a4c04b069126464c8800d1abd35b60d080489ad707f41544d69865e101a6b3c5c10d7135963ed86a49ac707141404d618906123c00b4d5f9322005c00a87c083af0e640eb4d33933a0f944d5441388260d8a43ec11d002600241c1887d1a660aa26aec0a50146186a6adc6510a2d0d36025834c9ab3100c202803701860c6a6abc8190d4d35561f680f7083d354e1658113029534be69788929a7b22bc0708d3c9aa31a5417886dc9a9f1b7436d8171098535362038405063a118c28287db0d4d352e203840507420cfa6a4c2b91139351e2c4865a9a8b0fa406184089a8701bc0a44d418b522b3a693c0c91a4d34fe33282e30be21b1a680c67b0b42340269ec7cd01b622ba69dc68f05920a9a69cc2bd150134de492826311d534d6202840301be0c52699c24b040934c627685450a0d2ece3328bb29a5f20645404d2d89da15142914d2b8852264a694c2c9122a0b844984d2782ce03ea1a1c4b50d261b7a016c02d06852efe33d8b40914f229c5df4d2587ca12446574d23931216f42e78bba9a4326242e485b91775347e347869913193476349866d18c12c8e1d58b229a370fbc0628460975f16ec5d74d1985a2287268bc67d0b361a82677c46d19dd1bde37b8795064934564f38ace9a271d343814d11896e343e336841495131b9c3358a889a1b15a454d4c4d8ad23132685c5f909f628ca684c5f909f614e23b5c76b0f65027e04f80a10c3d2d6e2b48b5a9a0f12dc37586da9a0b19842a88676822304442304d038cfa167c3504d018a8a33da67fc8dd0b5a243a67eca25189132c60728a4697bf2f7c36340d98b4232c2069c0d301b21bea67dc469149933e606780fe99ef2fa42f58bde99eb20643aa4cf38ca6101a678c46519df19fc3514ced84ca061c1854ceb8c86141253dca7b0d4d33a617182e514992b4e2cb8ce884b309645698a4d19d319f43504ce78bda179c5264bb38a8a2eca672c2bd0605338e33981d3051d33861d0834299bf2fa4321852099bb0b8c12c830883df30d40f74cdb87ca100a66cc4fb0cb5335e244840499ab18ec31882470c19334e1a385208fbf1f7c30e4cd18b4a1862667c68d09121aea483c90711b933360c283088fbf1f7c2904ccb8d161ae2664c2530c11331e1f2865a998b1e2c1804cc384ce2f92500ca01061533064fa8c3a997f102428986bc997b00840344cbb82f60c1265cc7270f1932de1e583ac996709246594cb582260a9a659c1a1040932c653985048e4b148c29081cb0e4a0c3a657c403195b101461fc037067d27f624783cf09d1167629f83a116710f8e2ce8c3e87c30f841f189f08e1f08040d240f181e203bc4fe435786ae007c220843300aa0c943b9870e96e309bc1e88b7099570cbc6528518995312dc5104ca78d2e1bac178866f1715329632c8406994728f43534ca18c0a1b7264fcacf193b) (ReplayFast.packedGroup 6 0x3326a5c3ed1d5d1d4e6a58039080d14a63a985289de3099c5f74eef8bc61b2a764c2c511f13b1e6358ec7060a3b241854eed94ee2342775c4ed0a92325a774c32f0ade0d82773c2bb1d9537466e888a89dcb13b44e04835863220d2361c6430d86148a771c6870c953b860e181bb10193b7e2e38edd974e08aa743c68f1d0d35b61248d6c9db70c0c18282650e853b6635e86bb0b861bca04ec09d0e853b4e76980489daf0d1c4514b79801e044c5bc80949dab170c2b785169da70a3c0d082a49da3096c1814049851e0a9412480489d9f06f44064ecd857e33bc6818ecb0f6205dc0bf87049d97096c185429b8ee2200414b829b09de0b74623cc4703e13b261328c0a9d8f05dc0bf870291930b344644ec585ca32ea761c0070fd13b061d08ebc9d7f1aec35e85cb0de53af664585c300b600e45904a25944a301275dc9f706053ae675b8ac301293ade33981d505da0a3a366c3ed01ee1b340664eb58d16336273cc4fd1cf13ace015803906c92a760728a9c9d63037c0738c068ec71d8c4eb4eaf82260332756c49b1d1d01c6038814c9d1f003400b8e8e9d571a4434980169d53181c17b86e49d4f00dc28d4ea58ac6077a751c4fd0a81344e0208d129d4316fc28d441d8d22107274fc693097a1b9274ec33b0382146a74dc209044d3a6647b85cd0b762eea74bc5c50b6e2eea74ac693097a1b6a749c2db06093a466918c649d1f00544014b41830228f45a04e8d801a005400b87cc9d1707f455b4e89891638e2743c2cd0d713a1647785c11c7d3a0e19884069d03294c5dd4e7f8c6202e43194e7d891e2eea73dc6931c7139e60e9853c9cef24e471c4c9d993a1a8273ac57919051c5e38b83249ce70d0c5dd4e718d121ba436d4e6f887631a2723c4831c8d39b63018bba9cd7180c27d85409cd317045dd4e67962e275a732c00f000e1f9a731c48d09422eea730c5bd0a35397e72f86610cc6269a72fc9ab0cd2272272ec6911271396e37386ba9cb3126c71f4e559caa26fc2ad896a9caf0bc41474e558ac215544b34dd387e637446e94e539c721462728c1470296058405481909c9f0b3c1534e4d8936392e24489909c930fb432d4e47891e35840068015062e2882722c0150031390e71c8cda9c5f12547174e41801a005400b87e89c7f00540068017101938f65b584a49c77159c2ae89669c730cec19a8e37870a38d600a8017062938ce00a8017001a1f9a718c49b1c5f173c5454e2d865e13d42b58c8b158226a45e883e50912276a715c4f90cb538a615a8bba9bfb12746fe4e278d7636442448bba9c4b17f46834e2387a6387a710c3610c7618c4025833c9c3f17f42b686309c3b15b45a54e1b8662102a70cc6950cb5385e00b87a09c2b0b5c4644e138ace158c4b54e118dce30ea707c6e30dbe1b742608e0d8c020252705c63d165d38264ca8499115127e625e89f89c0f098c63b4e058bfa14e2701c285082d2d0631e8b40954f0f944ed43b987722a9a432c3b910c9182e1dc860a9b370ee46cd4d978772365a6b0c3b91ac130be1dc8c2e801b0ee4006401587720052511c3b91445005e1dc801693cb0ee44f246e387721b8a557c3b9155d2e9e1dc8ba695f70ee457d49f3877227ca0b1c3b902c502561dc809493c30ee44f04e0189ea171c56046cd8d9a10626ffc059065a0f341b54dfd81c60cdc2054dfb893e37440fe88989bf313d419a865b0d2e1a645dd4df79bca23da6d0c2cf1b4137d62018037080937ce244849b177530fe2018405151e30fa6f8c5a1193137be685856d069628845b5844f177535be27d86971add37b6345868d177525661f589589bcf18fc6f34deb80662c8c02d4de98ab2141a6f3c5a50ab2300a6f2cbc7092a12145dd8de38d16359a6f0c18d0299377e2b683d306c1373e58482890fdd2fee4e489ab1a6626744b6834b1b9e28845fd8ddd88b2196a6edc69707061b342628171054d37664e489ab12da2c244e04dd7865e102a6eac99d116a127c4ea4dd3933e22dc24e848b1319374624f84890936229a6e7c4fd0cb20d2c5428a2117f6011c22786f6931326241844dcd859a1af26e5c18704d20c2a64fc2630b52327a6e4c5a70d4d371e0708073029537160d38dc3863a14326e0c267060536ee2d3847b0d4d36e62d486a09b6b0afc0ba4d139a2607425a2cb4506c5295652a8bf49b6706ec0e183e9063128b62a18a2c9b5b069c500498999721872441c2bd19350ee644183b913112f360df8b3e92eb2f342a043bb805e08aa1dcc3b9077610bc21d897492f30a342a0497592f225d433a8a209b3f151c54385f69a03283c56743f58a0a0fd434f4cf78cc227aa594ca2f0ced2bd657a8d04954f12842468016948b0af46728a0f150121966d9860a903723545d889ce8c170b2c0088aa703f2206c6cf8d990c1629141c3885d10ca34042a28cf705b62e9432a86791b5a09540db82291b6a06942c98097038e37045948d31933634b64e7843b111d2ca65948dbb1a621fd45058db91a0a275c4e086651a592ca64088809101e1d6c40c872703c61a7c30c803d165217ac4968999129a0b942348ce696532ca44d04dc191b6234c46a88d71b7f17ac56b8dbd969a18626ddc6191a6334c46dcc9cd15ae2722698cd050bd6275a539ca731a6136b616581f9103636b2680cba70b9a089a67bc2cb1036)) (q (ReplayFast.packedGroup 6 0x31546a08a1f04ce0c2c5c08ad308d202740f181e5032a07443a587490f26000c0da409d807a027210dc2bf1f0107be021889117620fd415982ad0cf62d7c404881918aa350450f880f0e4e29c4408875b13ee201c51a8267176214a436086ef0d0a07bc3648309095205cc10d85a10df6243a10dcb890c3e118c5f541ef84ce222c10d82e304ce19ec2d08b89062630d430f84690f621d440e881e3007a02840f743f58cf627ac2d0888a80870fd40218f7f1efa3dec2f5867b0a9a2fb464f8ef108763e0267dcc7119f62e027c0c8f7122a03cc5e64ef185663bc2021c89307ea223c43985eb0cf61a14264854d04ce010c64f8529112219dc40388111012203c51a89f710321c9c2358be91a7e287c30e82e5014a0c2c77fc2ad10ea21dc4388f5316490fd677f83f51eff10ec4ea43f587ea3df621d89ce9ebb11dc2d5869e809301246938ab487eb147c2a28f5d07ea3dee21d88d687eb168427685eb0cf6099c30c87f714e220641fa4f5d8876270277fc893111e147c2a285eb10e6099c448888b0cee16846de4ef58b963a1a76fc5830a013b0e0bc8f5c9ac70aa478d8009002603146b14e17802a003470b4c0991ca366c77a44f189e23022732c68f05921ae435d8d910b7234f62428e8e94df0b4c2e58a6f0d7e339e24a8bc286830d040c5800700722e9c5894c5b83621bf2629c8ab11da06fc76f8c95186e3b0a628c1bd167d182e458860b11e52f7e0bc8c5a978b065462847f58c260c0a3afc8230eb603f40f143df97be0c242f6817903060f7c77f84690d3d1bee45788f110ca34f459f81bd178a1f322f3c2670ab21e34393861f0f1229c461a878b0eae19ec5ef85ed07be1a7c2348c550bce1a1426484390f621e4c3a887b518a60f121efc55904ce208c40e89f70eb61f641848c3502f2060c07e8d1303c50c4e18683130a090c7e18f8cc285471d7c15140d38ab2208c40e83df0e161f640e38c35051e0744075874b0e9e034c043805101fd0f7e2ac8823103a207c3ad87bd0fb21c9c62b81e3186a187c0288a370e3a11dc19080d30df60f7c1fc475f83ee27840a442e98b42099c33d86a1104627dc1858c71103a1f643ad82e30ab230d407e81e300820ba22bfc1131ef6051a0f7c2e305ca1c743af82e104ce33a4673821b09de1fd43fb857f14e207ba391c18318e201443c587310eae1c8c07f4c89878a186a5e2c00f1ef928de0288053178914a63948a37182d010e021803d008214a40f1460b8c1639946448b3f037a1f9c7bec1131ef6354c0a3807500de058c34c8f169ef7121c24b8f179e2e1a5c00a4f7998d60c140aa8eda9e0f05f47834f7789da220a539c54d14e5327e15e8c9e97db0afc0ba8a55941e287a086c26717d903d617082b114a9033607a810d01993dd66908bbb1ee7125435b4f7181da12542428bbb1a42332a5e7c671179d3dbe1318cd0833f067c18d4f6d8d1e28c478d845d05513dae0de81b70ff93da637686790d0e245416480ed0d7212146904f678ca216426a0c2bd1a81287e15f8a1e9ecb11a43514b8387061a5c5c14a73835e16945394f63917a0b1c44b4f6189da15246014ec99d92245c16988dc9d930b247644f5f90ee0b1443a47af917606f40db87ae9ebb060c38e4139827235f2728c17304e12ae60dd8ab887df044c7288d53019a01d432b83ef1e2d0ee60a0848d0772366c0fd82289eb7045c2ca4f55978222d2079c8f71eaa22d201fc03f01e53d660df85c7143218d411181f7076d3b7e4328bcd1432038406d831a8383070476f4f5787da03dc20c4f5590ca2f027a9c8651855293e527869e9ea310cc46b4f4f80a6159c0f24f4d83ce08427a1c24d142d12862508f428d0b1a145bdcb7b136d3d2633a828e94c70aec1858a63025d398e34782a4920f1aec34789069bc7099c46b477f978e378c7314685886a3d22341c6870d061a14161877f0f613d2e12d8b9a92b312344ac4f4991123d1e21988908d9b19d43664f4585b60b8443b868f059234ec35c86bb1b2211545c28e8e9e87173c35e4f0788f23c1a760c79906491dbe61d8ec1191509ae3b7826a9e831a3c79d81171d1d3cfe250848d1d1d3cf627b85169e77128479cc5d50d792de65bc814d00e6200a77cc3911df13cde2208b7b11093c0632b86990d2e3c026d9c32f1b662b7279ac32f050236ce6d984069e6720a440c8f319702118c2024cdf8bd6282c51a8cde9e571bcc2e48f2a9cc313dc7304f2f859a3afa66bc3e719ad32b66568cda976b155c2d283c317692cb62a38b2c9e5b060415d83049e5716e471f4ecf9d9e0a02794ca7712593c6e1528f1b05513c9e27e8a309e4b060415f83049e47060423a8f069e4323e415988dc9e3f157433b4f1d8666147278dc1690241303613385eb181a0c2278cc5b910793c5e0898d6b00293c561f58120953f06dc54f4f13811601ea788c2b3057a245447b8b3f10ca06f43fe432383620c8a787c1bb03861ff2786c1bd05013c2e0dd81c30fcd39662448e58952b15ac27a8a949e13096c15d83029e0f0afc50a8b809e0b043c0a34f039db211c432b868d1e0338e4204403380660cfa77fc67b18aa339a77ecb671392154c4b64efb84b6339277cc3970a19029605287429def28c414084eb034e142277ac5c1002a00343d04ef38ba23a1a191c3230a113abe0898cb50cae) (q (ReplayFast.packedGroup 6 0x1094000411d85c204745958914823b0b6c342800101a60b2469d81011ada0472711c00d002e301a08ec0d305b604740008267087636de164868f0cea3b4c07b80f91a7627244e08a7311ee2e945c68f6b0a021ff41408a3101c23c5208ec2db01a60b2469d81010d0a000408e8d6d8876298a595c43b0001298e069868f0002099c4e485eb0a9a15c445a817d160a035c35e8463092a12145318bbb171a23da582c2670b26174430c88f70ffe0aec4fb81748ae31a3c24c8d79094211c45dd411d96560b6c06982c90d1e0a946b68d3b1a4e0a3c1a7860f07e615c408e8b051391047606982db0d0a0004133843b05921a3c1528d3b138225b453988f7174a2e346db8b3f1ed6086408e86bd092a2eea6dbc0c50ffa00dc0148366965710e400040d38c1e000c32f88d70c1e000c32f86651392275431e864100020fcc1338bed116a034c48a82e105660c4c18188f70f0e1e24168877110320a5c5658d8f0d4604040f385931b46118c27a81bf17d6319428d8b2b00b5034e30780030cbe000431e89d517da22d436087630522034c18988f701e606546a5cf6b167d065607b8d4a81a7000430780030c7a197c4ea8bed04ce19940698f81032a16a415e8afc81a7000430780030cbe275433289c11b4610d406940018002197c44840a58ce213d4050ce491e1d0006342860f0002000c1f988910142029443884991b6e386637d86769b6f1a7440889f710e600141338db6814b1bec050887705622244307800115ae21cc40882671d75028637d860f0006028400080a49c1f0b2477b4dab89f636aa174c86505d128de1d78a369c030b247b64def84be29ca6e3c675198d36262d08d889b570e0c6d542e985960ba251bc03d146d367e3388dee9aeb1bb47324a6f8dda29ba66fc66519bd2d0615f8b409ae719bc707457f859615fa69ec6ed1ee10ee616b83b88eff0b5c3bf41c1800e0702361c63d0d8534b63308d9e98c30b5c79d4a9f858a2a7a62ac2cb1e2d30f63448e5a985b19bc7544c0b8dd6388a601c66f1c312fae1688dc697c715a47004b1589f22c5237bc0470ded2f5e33a8f569707132479b4b7989223962562c6e91c5d202e3368e9e8feb19b474a475f8cde395a20ec66b08391d2e3358e6a8e9319cc73c42cf8b9635ca0f7c5c31ae900ce1d28032814b1a3c34284c9112221c44398499059e099c33b8807102220244078a3513ee29c43938303061221c4440887b105e1a7435e85930c32187c2f585ed014a22343c7867303de108c4458887094211c427a8c611d1d028605086fb9122158c43940a1800600040504683987a0fe2305c6731391028643988910cee203c393881113ee049c34782910d0a099c78483091ebe21d40b98423110e19d405084850c1617040fe8e871e3613647ab40a18d7a164c2ea85c10c3e3a3c1df84b309c1000617088770002224416d80030d0a1bec33b88111012203c3ad8a710e4e1a0c17d82db055a0b9434782a7099221c443984991af21af42c98b850c3e3d047478875070e173c44581af03be07945eb80a118591a0e448868500060b6c00086fb0cee20443ad80410d051bee34785630aaa225c46884991c9e0b3c25084711eb51a0e000889105ca0b8c00186850d1e1324440887110e60b2424c82670ac61af433b85931022203c4fb87270616029430f4041807a010441b82670ac6078a210c6190c3a0e341e2400185c221dc44880030d1e049c16d868507e621cc1648d3b054a000415d8875171a1cfc21080970c161af42ea82191d1e0a0408e811b01d2001c04a460b892a34f22f3c04701f20252210c2db05921a3c5d285630cee203c39388110eb63d141338881105e049c1718c0b08421c443a6888d178a10dc5cf887f00aa31ec00d8802800321cc2b18677101e1c9c408875b13ee0b247a28267110220bc09382e31d8e0c2c388874d02fe10845e2843700011086440882f05ca0b8c38d87b304ce1a3c16d86850992147c2f586190c3a164c1c686bd078a125424284d906a610847478349110e343420b80f9170509a6134801d82fe0c2a000c0550002074400e43f58cf6201c51a86c7102227dc34284c908460c0c1188ac487bf205c4118a3513ee1b1c30a830285fb19ec33b82fd10150c4e15e8263160e350217ec677102227dc3fa89ea85d33c145bc40038006275421d8003112507be0f785a30b4a1a0a0f7c6431806187c28283890d05000e0018d2c8087201c4088a3513ee3de4364400380063dec001804303de10ec33d8bed04ce1a1426489c9032a0ba43c488191a8223dc7c081bf05662b3c2c98c6518490ba677d830305663e020cac9c909ea19ec5f688b5130e219c13382db05c20b8c17289151f020b1c15e8d410b5235e4411881f13ee1c9c638830b18161c143a687b9032a150c174838717761a5c5c28cb51e1e145a174c565078a186c2f18be318310656411875b0ebe03f40ca81d083df10ec133867b0d0a13244aa8867130e27046d1855901a6179c1ef40d38cf62fb445a89c9130e219c4aa826705b60b8417182e505d2245415682bd05fa03cc3398d7911ee034c5c7869f1776118c03a8d531e21000e439867b00861a1413381ef11222d7c2b18811101214a44fb875b1032287c6a0800306060acc77f41b58c162442001cd410cf6287c28184c905c23bfc17282e30cf6) (ReplayFast.packedGroup 6 0x118c2028db7019e06ec07f8b2101d60d2451d4ea99b0a22d2753cacf1702340c1cb87ac84370af410d4ea38b62167c3d84b459afa25b44488e5b19ea39f433a83e5168a318c6fcc69712712d161f28cdb168a37e2531cbcd058a039c06f8b8d0ffa2c545318ba49cd7124c07282c7143a35e47878eaf1a8a32d434b8e389afb25b44488439133934066808d7c99eb25b44488cf51cb710fc4db4dfd9ed63462680c865093a01d46fe8d0099eb235c67a891505c227044ea88910d5e23dc4b68053056621a43608dab133a39ac18287890f1620643988b8108c6396c33a83e519b637d42028db7067e033c1bd837d01fe1a6c075865b147613f41a44e6b82e605f445a82d11a32124c0728f6b029a0fa47354dab984a22426bec2cb171e35e45dd4d018ffa03746a94cf591ae27044ea889119ea1abc47b8e7d081a25b44348ea7133a34cc7328e9f058a0c143c48819159e2e042c9846319b636dc0198d7c99eb0b6c73e840d12da224446b80531382157c4ea88691d223a8c4e48ea7133a34cc6808cf5139e373447b82c51ade318c66d8db71bea00cc6d5833e9b9b06bc6e64ea78872224272cc8b51cb22e3c47b4ea393aa19d4206867b12da21a4448851f09ba0d2447b82c5171a39640938439133a34cc631841b1b6e03dc0fc8b009d3f23dc1628869057e3a4445a80f305da28740abc9e102ad33d6448805305fe399469c8cf51735396647b88b501e63962680c89119f2340445a81a71d2b0b1c50e4e91855a0af415f88f7116a03cc5c68e589cfb396c4b64e79885a26aa735c0330811399647b817302fa22d407981571a31396e4d5842d112139661658d7917762cfc24b80751aa63daa6fccb051bf1395e2e285149c9f039c06f880c9c871a6432d4e2f8d3238e2279c57909e614826fcc3e515d624e47214de590ca2f6c5e64dcd84b628026dbcdf51a6936ae1d18d7d836e07e41144d018b42330c67a8ace99f3168468081748ae319ec2b88b81063a208c203870b19f135ee2d58ce8989f0f3c2e68c4e991b0af42d68c8c9adb21945ed4cdf89ee35ea631c4831cf93186019833f07460892623c68f1b99232634788c8981b1bb461d4bbd84ca00725a2cdf906912cae01c8314960b195c34b8699159738e42014a638d32005a522c25b04ca311a509c4f70b6e2b024bcc2cb171e35e474740e381ba038c401497599ae12443768d21167227ba4acc2d31ed60a023f9c559035e16947848a130a191f6e6cd86bc8e671aec35f86570e662f0a1f7c3ef093a122c62a476b85660af443b8bcd10e91d462d281af0f121e2c3c68a710eae1c9c28681e506aa187a357c25b148915fe07380df100515c62a484ed0a121f6c35144dd8a923dda209c67b0ce6197c3428a1f103a10dc5cf8a2f10fe19dc2b683d318f60d2c685855d0e920d844018aeb1d1e0ce444543bd8a9e151c4b3431f8ea21fca0abc57f1ed502fe2a1856f1dca148201fc157017e00fa069c17d02ea318c1854001800210ec069411d8b1e068c28040d391ae00041de865f0a2204741de865f10d219944e486c10ec6199c000826701a61a741f9831f082612645de817313c20c240ea878914e2137447b8de70872376226ec86913c2075416a8de509b62f5c7b58281178213f40fa81a488270ef432f86c10002034c3b186651392047418f89150c82197434e83f3116a2c7c15884390f0e1e244b6877114e20d2c63d8acb15d6079c20989c11bce23dc1698de51ed60a040748037005e137411486af0009137626e8b4488273c3c748431f90d2183c1f9868f05920c7a1dec00108760474342800104ce034c34e83f310d21dac33983bd122a1a1c5958413116a12645de817313c20c240ea8787146a1b2436384a90bc630941a58974882704743b583bd16562454343867300022c7c21c878712da28d41a586c90d8e12a42f187ef082a19641448540877b1dac434868501a6000430786c107e61a3c1648b2b063f15c417782ed012a25e445a849913c21af46308593077a0a0c209896d063e25644e0431f835e0c7a209c67310d20f541a58c7b09c22bac2a08dab0cb213f418d8bbb150a0cb402c841292f30bb43478673024e10e44b6834b18f62bac78d8a630d721af424a84d917761fbc27d858d12f1298e34783bd0b0e2eec2ea8cb31d4608123b5c11d0d0a099c069869d07e627243b5891508d62fbc41682b113ee22d4184849902e62ef23b5c9c910d2047434280d300021a3c1648b2b081a298c17782ed012a1dac58288b509321af44accd2309662562582c2c90d1e15342f58869024e05f45828c0d0d7a12a424a848517ae2eec0908f0f1afa0e04539ce61006e0a023b5c09701a60b2443484c904ce270453988f70ed622d4079849913c22a323b5c54d0bd60004133817d08720c243c3878d19be1c9c187876b0841298e06982c904ce36dc69d810114c5318645a88f701e62a3208ec00105c2047421d8914823b047416d86850002034c3608d6d087615c6164868f0ce60fcc63084f50ae20294518828107da0fac0748d231d4d318643482c90d1e0a9469d86730c1e270471788b5196a12646bc86bd0b262e141de8bbb18c20e741d188f7196606bc18f896d069615041b184fd06362f0401582809c5f19cc093843912da0d2c63d8aeb024203e40b587ee9adb000421d8b2b9356))))) (q (q (q (ReplayFast.packedGroup 6 0x245416d89d50136086c12381c91122291473588f7116a05f446b825b06161e243c688190e4e03544e7815787a615bc77481571426318a0abcaa713b60d3c1f48f0f15b903562d486a708c6276c32c83e91e1e2b7453c8a2d1391026e4e088d70c9a23dc0e4809b01aa22d46588a1d07d23daa06ac9d50392193447b8a4502ae245415981f1048e13241f9867b130e219c4aa83531122304c3c387890ee228d440c8b07170233bc68b846308f61eac3ce80d50cca34fc5998b5104ca12b422240d592aa261c3d585e3139e21a443389c90f52310411b8db705320a541f48319020a09d45ca409b93aa072432688f7148a055c48a82b303e2091c1f9867b130e219c4aa835311220b4445a817d18261e1c3c4878b0ee228d453888190e622e046778d1708f61eac1bb87b10f321d8458382170462320c132866509da152438281a90136013c06a80fe842f091c4ea867b03920fcc32688f7148a055c48a889105a222d46098787146a2c1c2f182b30f12206456785931702118c0f889cf07a621a43168635042e08744718b33139234946208db70cae0f9c2c88bba96672754159889118261e2440c8b8108f625544c38d1719de0ddc3b087ab0f321e2c3ab8a710f0e28d43b881c907e619ec433824706a613b42a48d3f18ae06a2583c6c10d8e1b2c32e86650cce1d8c25489c9150334cc5b9462d93aa0acc4488c130f1220645c0847b12aa261c68b8cef06ee1d843d587990f161d5c5388787146a1dc40f889cf03920fcc33d8867048e0d4c2a1856d18ae27242768d3f035107c61338b0703e1055e0e4864d11ee29144ea824711223a7c16281571cca049c18288d70f1233e440c89cf17022b3c1e984630b261f3c54f800b036e07e41378229008a2a44413862d06d5291612382db05c224541628b8d18c61f3c5d286570d32100c1948bba8f9f21a46db86530cae0fa47588d4a8f470b145d28a9f0d3217345dd464d93aa193435788d68c9b275415e8a81104627dc0e4867b11220b8448a88d7057a096c6c1830b00be05cc0be88b501ca124c163814c8393267434289d50392267432688911e0e22d41238001139e15bc3d188f7192a06fc1688bc105011e8e46b864d0436091c00089cf0ade3bec3c38789146a206456785930ae21c9463d8bd7139212a43328b508e4b2ae47878f1d0ff9193600089cf0cf6091c44886c105b60b8448a83d311ae086c2b7844d116a05f450f882313ee0c2c12a825b11ee0b147ac444d858e35e42268bc105023c3c65a86550d2e38a2226c56f09f206ec15a8cdf177507264ce8685133a27542b88cfb048e10344ce8001139e0f4c4e0802d1392235c44886651e0e13b4264867b130e219c4aa824706a61abc2a48157122a0acc0e487870f12282c53888190c9a0c8c7ae8b811a2e11a43d587970dfa0c3c59941c985661524276889118e231ac1818bc90392205c68b8caa8393091c1a98867130e1c143d1830f0f9e0acc332867b0ee2282c51a87250a4e2d442f781c907b62914226829899f7091c206899d0002273c1e989c105b60b841718915005a272446b84ed0cca3a4433d898710ce091c1a988910a92137472c817d143e035c23c88171046282c4fb870b0e8231c41858ec7025e1e5c01f830f01fe076c293402d869631ec2b6874906c20da43fe832d005932ae33d898710ce25544488f5d19f5055e45a88f705a221a472c80f305da055c14045719356109444843679bea100c1948e36816719942a484ed0a4e071c0ec81db051e03ac2b8402b865e0d9c1b080b3008a00ac0148caa9afb195c1f48ed3158603ea692c65909fa36da614c5eb1edd2fd6602891493fb16ac63941f18cf62cba0d4c3250a1206a40f88c288ea3225c16888ba8aaf0b1c162889886270fcc34e88b51baa3aa2123c89112da396c1898e7d081a21a44fe8d3d139e00044ce8d33092236dc6be889113fa0c4c69e89cf0002267473e840d1a6632c445a8491080621a46db86c11a4a00cc1be83a30d7a1954327868f122a0b8458f8787146a2fd44e4855711ee06dc114822b0342091c2ba85388aaf39f4206831313fa34f44e780011a66267465888b50922100c69283a30d7a1a3c48a82e111222c7c4b689c10aae098c3a888d6998b014c66249fd862639f4206886913fa36ac4ce8d33092236dc6becacb09f2371a4fec31305aa22d416489151a5239f444889c1163e1e1c51a8d7d09220f94692840307320c741d18eaf139e1bb44fe8a9109be02d42548eef0c6d3abe18982d5116a34a416988f70fe6235a602c2e118093aa60728f029ceb096c46b4cfd935633d6216896c998b0abc6624acb8cae1a2c3468aca980b33f46024bd385a62f4a662c25b198a2e6a5a2c5c50a391cae5678b81072e112473a461181ce037c3fe421b8566086a1acc4651d450c4e67a88d7168a24546be8e7d0cea0c4c47b8ea913aa0acc170896d1122014c58f87870f121e2c51a88190e621cac448817d07ca33d44ea896d10d22b3c5c0859308c6336c6db8405063a2ae4067854301fe03ac51d893b068a0d242548359189a1b2c30889ce862735f473e89d5168a245446b8313184222d4072878910320f941598f30862722444ea8b45122a235c610878b0e621e2440c8d7d1cfa19d415982e112da014c0be83e519ea2754434889106262b3c5c089cf0b26) (ReplayFast.packedGroup 6 0x50c5be89e2848f003c0038802839321c443a886518560b1c148897900ea125c6278d53048e0722021c21d112619ec440882f005a197c439855d008619da030c8850002018406ac2e1042e21dc6ba888e80c3085c06a8885111600b416d82e110ee224c21b887f173e197c001821d10e2121c24b8e8f12f2342c43a888d057a018210bc6851109035644580d505c20b6c016865f110a21dc4498003042e0af415f827510e9085e10b88848547044c1514217805a197c00182e110ee0b6c10b8875043a09d6438897910ca01d46278c2b1aa6091e1968802843b224c33d802d0cbe287c40e8a2f0cee151c04d4217912619ec016865f0b5a27ac0f8c55d10e5072643b887510e221944bc8c2b00ea313c2e6834102990356442802d016710dc43f409b805a197c0018893111a104c4394061805a197c2a386771a5e2022016c02d0136091c030832f016623dc2e882d3037e39846f986aa81672244123809b005a018405989b707e61b0406a83130576072424d8df3085237b44d58d330cea24e20e4c891048e026c0168061016626dc3608aa71db226ac3478bf481ab091c04d802d00c202cc19782ad05aa22d406a85c30ade1474560827f09ee37cc20540b3865e12440f889db07d20f9c6918f0f0a35018604d802d07e61a7412386c1016622d46ea8061039223dc16b877f1d7e1bcc3548ded065201d465b41c9816622d403089b701361a7401683f31baa224436081c9122a0abc6028a9d135507260728da102ae1bcc66b8d2080c3091c04d802d043a1a741f980b31baa22d44e082d500c203946588a1d0d7a273c59b8aa50ca60fa446b81a70b260c74194833112b21ff42ac850d0bb623dc0cd87d90b021fe461489c91b5e2dfa059c9c1016626dc4488127013600b41f98869048e1b040e488f705a6085c24d84891be637b413a8915056230144d58d330cea196c27f8eb10d9a256213ac8f7136e1b046ed81fd1e362f5c11bc4291355085e10b8ebe839307244db889102fa049c04d802d07e621a412386c1057608dc46b825b035e0c2c3c48a7104ea126c6f98ded085226ac69986750cb613fc75886cd080e0cc43fe42e78cea28c213ac8d701da09d410b86bc84eb21a42c98d210c460f9c6db840318820c744e485490a1908de4db809b005a0fcc434824706a622443608d2905920c1448a87870d0e301451a89ab1a6619d45fd86650d9212a45eb841901f2047c3c282371be61ab432d84ff0ffa3ac4741423790d2336c6db83291bda3a020e4c09b005a1b0437981c911ee0b4c5e3849b1be637b46b341c9936e273c360802d07e6091c1a988910576381c46b878d0ab21c9c614860b08522fea06ac9b7139e1b0404d8de3112205f401683f3048e0d4c16480d5122a26ac07a867517f5035604d8d2905920c1c51289148167026c01680b3139e25d413d8d3c8167378c4e080b3048e026c016821d092222440be886906121e3439380d511ee0b4c35e88d70b2617042ea8559177618641f385eb1b6e27243058b4681ab22440be89c101660c243c487650f0e28d4123809b005a087424883f310d2072448a846b01aa272430586671a4a34cc32d41c99382169415d820b024e0b2446b81af0fe6084418e81e708060f9c6b140d5857622440be80b306121e1c51a8247013600b410e849109920fcc434868705ce11ac58386c91392182c2f184a91a4a196c0e483e9095e03545bf8eb11c3620d210ec491042f195c56d8dec83932a044d541578d1e0b2435e40d58b4a05f4182878d0e4e150c30f88d7035e1fcc5008389146d02ce016809b11220b6c1708a451a52245447b88d70d1e0aec13185a5035e05d4152878903ce1d94108402d933a1a1404d802d048e267400089cf0b861bb44f98ed504f234f2030c2d51a7900b64ce8001139e026c01688b505aa02ca016c99d0d0a267444880d702fa049c04d80d50002273c4c3886712aa091c36083d31ed234f415682c905a6245447b81c902ae10944d5802d1392085c2318495090a2eec73a857706021e1c3c48a350e761b3c0978133020617c408380610e19085e37684df09d22a44259808d016a348431b86b70d1618320abc2ad07a61bb40be81570f1239d418041c98d8219943b1802d1391055e39d84c901ae261c4aa84a909be118c24a8485084a040c09781331776041c03285770f9103564ce8001139e026c69480b39a7a1a1204dc1c9048e02cc19789d50436026c4db83f31122035462487870f1228d440c8d9d135634cc553840708c6039c06f86a71e1e1ff42c98c5881ab224412381c90166235c19789d50436026c4db82db05c2245453188f704b631dc3c4878d10321c9c06a89cf0ade113445a84750d4e164c39280df1aa902ce4e081c913aa055c47b80b305660afc48a88b51a023a54079828515763daa059c15711ee275404d89b70392224436080b31e46312445a878701ca346451a8f6b1b3a1b344d540b382ae23dc0e489d51122026c4db818507e6261c433824706a60b6c17089151a020b1445a8b8d08ea2efc21488d7102e208c4d58d3319f2282c4fb8675139e3b1c63b879704aa0c3c3d180b30f9e06a66cf89c882af026c4db89d50cf6224464688d68137275404d821b048e072433d88690352235c0ab89cf021a272456e8db301be3c3a0f8c65909ee318c4ed41a985c2)) (q (ReplayFast.packedGroup 6 0x2a3c2e78a9a88d3172445342ff887610d417f444d855a22d44db82bb0dd237da222c43b0a21104e3fc8f6e87f306fc53243f78b1a09343044313870a0c4a1ddc2d51b0d015e2128056867323642ae89c280af015c16d807b087610d44ea875905ff0bfc4d543278dd2361a189c0151c450c1e2ac81af03bd0bfe55689b6814b1a4434989cf135622d40528bba80fb25dc03e42fd92aa219c4c38bbb070e293202bc07b154610ec02b42eb8d221a4c0068eab1c89029637584b7014a011c55440a5879e125c05240578a22015c60c40a58dc2139430089e080af015c48a82df05ba0acc05286910d260b6c25b8bbb11ae0bac33c8bed116a125c1338387130e219c4aa864f0cae10e420a896d07920d2c27089c902e61534185878910320b5c3518ad307ee1c8c52642ed896e195c53542eb896e132403d8b9905661a443498867130e2eec4e788d71b1a0e1c3708601155203ac2f380970e361c4c11a88b502fa035c6428479104627dc3858741061603fc0998e75009e01a211ac9e1092e2832052c43b0149077637586df0dba12ec70640a580f6275c02b891505be0b7416d8915056601ec05288b5190a208c4fb84250a2213240ee817511ad029628889150d020acc0528c1905a21324093866f130e219c4aa869d00f6103455588d703ba1bac13382350b26368c2d38597164a033c7aa84f91572196c2a183dd0e46293423482d710421efc0df8682846b1a8451c81fe814b1a04159807b183223dc264898710ce1a742068aab060e077437585e30b52098c3508823103e27dc393861b0c32235c6388b270a9a15642b289c9138225b41e28603014a31941c385dc83ff049c20683070bc6186446b854d0ab215944e489c11bb2074c0528f550501015e02b843b130d06660d789008307116c528407183fe080400b89e1012a125c0384057886a015a0adc0e11e19015e16d815b00ad05e621d89b682b70af415f843b0625015e21d8056818303840e1828080fb25044298a4c80af015c0c2817d05b60c4c02b82ff030a060c0bc817d00f6235c21281990522219c57b8235047a0b6c4aa89b713ae07742d480c105ae340c17487930f621ed438c80230eca1fdc30c856500f9030640f872710461d1c10980c10c32186c2b2838f078a008c38c87b8818307744db402384260844011806680fb01fc11e8c8880af109421a807d08f2035c02b82db00f6056c18582eb19461e242d485ad0b3e1cec3dd881902660b5c50f80630cf2191406083f908720c9a03ec0570876056c185878910320b5c68182eb05da16a4350867900f60c2c3c4876505b60bf415281e704260844011829112aa1ec438c878300fa019a183c9b7135619b45cb42fd858e22d2176c42505d90bae23b85b1194501f603f807d05d50bb621a843b05b601ec0cc89b713ae07766c681db955626aa0ccc69513ad056e02b825b1ef503064a2895b12820bb44a8405785b60ce421d80c10f12015c117830a8183035c1fa405785220ce421d847901ae0b6c03d886707ea1e24185805710461d04097813302b2026457b405780f60b6c19c80d7052210ec21a842507ea1e2418582550e5e219c21c8479143e2b1c35386790c86191433e805704ca099c57b895505fa05640ad82c5025e03fc15287390e7a07740ed804f03ce03043de819907260fe202bc4790d4e164c16b80d7024e0a4416d83f311ee0eec1628ab5060e0404097873d0f7a0fe418687010f561e0438882eb00fa056c07f801f00ad0fd623c873b103204bc50f81010cf22ad447b43bb858a2ad406280e90f5e0eea1a0c2d71a2e293423b85ab0d4d0ce616d843b086a0c4a0ccc2d7158e06644f843139cb226da183c2e90b560bf459289a5138a31b44d8869515550bf647d88ef11ea23b434a82ed8dd62aaa174c4771b910b5e33f8f6485471ca433d898a84eb1a5c6b542179aa601d462a40d5800e01cc0de8edc81373c8415e8ab280f710ec01640438002000c10b888f00860ab403085c30dda1afc67386b880c3224c3b582bf057a0acc43888751ea621da021c001111e00b432f8003042e010c030887300f6026c40889f70606096c537887480f71a342428c0c80c3010c00080d4808700044478881105e00b40018217112601840218b9f086e21fc4398d05111a19c41a58d0b15d6377c1958e8e80c301844388001111e000c10b82db05c221dc13a887500f621ca13ac831059621944bc8497189e01d419c82a306f108761958b4480f7096c10582e110ee0b8c17282db00c221c44498001111e2204417802d0cbe000c10b84c9058e35e404d8811101227dc3ad88191d962b3c5c08173013a1d0c2c98463012e08742a185670aa22ae443f888d18562c84063814d038601ea10ec1e5034e0a046158ab90ade02ca04dc6771a0a159c5cf888d10fe13d468582b51d1d0186439889300c22074517802d1a0a026a001c00311090726016865f0aaa098c5018676828700b432f855505f9018633d8a1e8007000c10b888b0002223c016865f1aea29bc43b887503e219dc40889f7184221ca001c88b11262204417802d0cbe018400188770566010c0f88676808700b432f83f48007222c10e8871112619ec016865f0006018410b84c9058e010c15e887510ca21cc615855d0cee072440482ed05de20641238ba713c20254174806f08c6) (ReplayFast.packedGroup 6 0xc7439287290e5e1aac4948739888221e2355c2b30d560c0a397c9b90882224a394c90d088221da355c7890f1629c451785090d5634144de4725926227044ea8da301e63532389c66f093a287439183e50e1a124c38989710ff91c8e24984448e27287401c80e507ca101a386ceab17cd1c261f48406883f0fa420f46ff8d02137236bcadd0376070c18b46d582c203ea367c93111ae22444db89c1122a23dc4ea86811919107e0728406826f0be417b82f104f2039436a813700660cfc1bd837d093a0e8c0a58125001e004c4f28e9b038904de17b86cf1b3204dc4f082471092110c43441378d9e366436a828505f20394337819108161114044813707ca296418b8c070dae107a367c6d505ee0bc416d8173038a1b3c00889e112951b5617b82f105b605cc00381bd13c2252c367c93111ae25b444889c1122a331447b46ad811e033418a46ab9dda234a354cf29125511164ae89ab088a2242088c313022206440448225022a0c52341c69119b1199e3378a59002a0a14348865b0b121b92327c279029919361f483e7024919161ea86d48c5b0f9465845f5876a35fc2fa439b896e0f945358a4b09be05841cd460b8cc229821f7c2cb07dd167e2458d708a4b0f9c1894511880e3a2420244c78b7e3cf225fc5a1132d11362ea8e68888b10a44db43f99ace389a1face391cad0e6e05b818e86bf1cb4713433d8b52035c70343278c861f7a17fc49d091638fa17ec38b0f5901ee3448e1080c710ec03d806313ad0a5e50b806f0129044625f811080c710ec031423f857e0acc44d404985e22e9433786eb15561b742fe80488467365c28d4225829602a40a34063844a018c1198435089908ce03d822500c60ab41938444844b275403180f38566245434a82bd057e0ab445a80f31e220bc465a4063887601ec03189d683b7115c26341cd95ca07fa06bca0f0d4d02fe2d08ca2814b23942ea8c0880c710ec03180a5088a035c2cf817d060a1e2405f89cf10321ba44ea8479190a1a9c48a85a905e20fd205fc6eb0a21018e222843b00f602940ed87590cde21a40318439084a0bfc4b689ab0dc60d2c1ea84b715d6137c36d84951cd9018e4aa898710d2219c03d80a5017e076c3ac860f0cde035c0be859f139210e421282ff12da26ac17b82f10dc60f5425b8915012e1b6c26f85e30c12160423185770d72378c18087890f1a1cec081860b0266041408382d311ee01940318a4d13e207a40e6823e83b710ec0be859f13aa0cf433c8681122a109417881da817f10ec05f41ff8cde1b8c0ee40bf939e02fc052812700f61d6460c83bb044a19bc25b8aad18fe0be47ba848503fd02fe4e780bf183108963378ca705e239ca05fc66f014a049c25b8c7f017e190431e863f0466195c34a8693177610e41e784e709be29ac20a896d07520e9c1d080f9069638840c7835f012e023405a839b0bc60892119c0bf0c7e18f4320866f096e31fc43480a51556341c7128d7305ee0bc42f1809707b210e427384df12da279405780a90c5a08965eb89151392275423c80d702fa167c1bd8387074e0e8456683630a8615bc1a288d71382089418087870f121dc4505873b10320a5414b852502061a942bd810704660bf2112c91513aa11e44aa886701ae05f4093859f07f239d416c8f6b044a079c104829503261dd43bb87d90e120c8c37f40bf8cde12dc63f89d5014a049c32286570d2a1a4c48a8bbb079e10e427384df14d610544b683a7074203e41a58e21031e27241af8097016a0e6c2f180be8c8b19bc25b8c7f13aa21a40528aab1a0e38946b982f10bc6272404b83d9122a10e427384df12da279405780bf0c5b2eec1f5828514d502fe340847901ae05f42cf837b07422b341b1856f068a235c4e080bf0fca1f844fb874110320c04081860b0d4a095c083859b05f907fe1f58e25096e07fc23083491a1a047a1fcc255142e39d447b43bb8b923dca19eca5506090bb65e8897f0b7226fa052c44500f6029437483bb087622d2126c18d0dc507fe3758baa814b02947bf843b116a0b1c48a82d111ee235c21281fe821309dc08442358b8a15bc31841ff8b3e1a0450889b700f626ac25b8efb0f12206435086a30b52118c4e78d8d1752309205cca150d4102967bf843b0a2210944d588b511ae21a42cf807b099212dc0528d8d0dd6099c18187890f1a206439380b9122a1a0435086a30b52368c23188f7164a033c5e080db09f234740ff82f905ee1b8c09289e11a8507fe2cf826706061e2440c86810d42164c2d488f709f22ae42a18ad305d225544c382d70df21ecc3c687270cde1c8c21c896d08420fe42f18eab0dc902e645a82910d2a0bc432281fe814b26ac25b88b511ae21a4337824d014a245417b86e30d02278411a89cf04ce0c0c3c488190d421a8c2c985a91b46118c47b81bf09ca01bc05c822a846b21a44f08a0d046a121c5dd86910c59029645a89ab096e093448a868110d219bc55580a50dc20d0c46b86910c1e099c5dd8303092e1e2440c86a105da164c2d48da301f203dc58788f71e1e01d4589833d02910936178824c8c8b16a47c08da2849b1a5415382a51af2043c43486df0dc219ac2c6824d1776182411a80948c5b1b6c2fd8313092e30e230dc17511b5183616a86bc8c1705f406b812e8b3f015c03d8aa2895f12542ea8a8a88ef))) (q (q (ReplayFast.packedGroup 6 0x1dd6692865a8ed7252c01647678d1e3cba3b1c8730a86157437d85671116223c43f84f5158216dc2e289db07ce3a3a3b0c043110913ce35086a3072e13cc2d947298e5233241a1475f886e2b2c442474389123ab239eccef06060c140bb82588e5f060415d830a8e5312d47384725805a222c18e8a77111a19cc00186c1106209f4439855d0a1a14242c984eb0e4a06dc401819187d206442488db68e4b00b4445865f10e6157433b881113ee000c43a81c51842004c0ce88771c02127c0ab47238aaa365206ac547154101ce16880d500e62fac0af814c8e3f09dc38f471385a606dc6cd822a8e1b00b437fc9a100c62252367c5a509421d9c10846cd956e10740ce829d853a092c10146ad8aaa19da355c66b1c09191635f86bb0d1a366a306c0c504e9161e1bd83830bb5144634786ba894315643ec8a2f1bce19da1f7c6971e350cde6c78676860f1244201429784be0c1a149c55f192d037606e83ee83ff037c59f41cd8aba197c33b8809103220444fb867b057e2ef46778d7b13d50646366895c826f16b458140cd9256237c0d788be80e31a24306401983860732004c0090cde0394038801911ae24c44ea8891019a195432b86950d261a44204851117760c744e088a106520cdc1d2896d00a607fc47b8d991a320b4409b86ad032107fe2af825b035e16b45cd819996361432066c0710032224443480090cde03941f980cd052e13e42888d330d560cbc67a40f385ee0a0c0d28587040d03360728009081601c400c89c112622754079886911ae0024072831d019a128432281ff1b46273c0cc88f71b3234640888b2a8333156413381af0332365402f87dd0fb205344fb8747103a0b1c77d8211165e0a4c48a4645819a01c400c89d5138224c407988d70012039404586cf11ee096c0d785ad0c8a0b1c48a86810dfe051432684048dff017c3b4464581ca002436784a10c5a19bc50e8147029a00e40e28d270066066c322828e8d9f0b4454644a1863a01c400c89c112622754079889111ae26dc25083e909b637f447b44db835e16b46468c790c861e24538850a894300240728404849b039441240cd80120394412800901ca0334088c3e9080903360388019138222444ea88691262235c33786d5019a3a5468c891511ee1a0464689b7031a2784371828f04a21b9426d86dc819b21a43378f6b1656066c3af828f049a1b3a038c0090cde039434482d5143a1af40388111019a17042c185870cb621741f283e909421b543558039038a00440cd828f05f21b8c32682248d570394004840a8943051c0a6864d00623c4a066c6890cde0334189411180121a2416a86bd01ca0e8c20540cd8cde00243448071181e1ba416a86bd143a30f4072837b07ce2b7c2ed870d0072087c088814c80e30b5450e80e5094211c42928cbe8033002433780e500e2006427c81bb0a22195c1f283e70d56253c1978b3701991aae072866f001214441f38e39081514462048e5d1cf6196a0cfc9cb11e624b477d88d2803301c46c2819f01361b0414b800f000e012c4358839173221143d2884105b63bec34087890f16206451786a11a0a16a43f38b5b00310a5e00480e5080a002433780e50cae0fa4603833b0815067e36082c705e21a5474a8cb5033e03045cc81cd83760c62038c0090cde039436082970c5a073416382f10d2a3a5415282a7196a2b0c6bc819f173235f40388d27106a3ae40188de0839b0a5c31681cd1b3234640de8cb107d227fa09bccb1001219bc07286c10cae0fa41f38c07011e2e640928137028d073614b862d039a23b42178874839b026c14b862d0a220734327c8930a8b10bc4d641cd8c5a073443b842f121507363168681129e18b400480e5166e0cc46588b3907d227fc00881cd0a7f21cc0eec42f1199073633781dd1a0a14fc350882313ee3b2c0b981cd176219dc31f86631936269229fc59316c616b460589bc83bb096c408880913ee20646728ecb0d420b6c0b98b6315ca0772288c879083f10bc49342eb8886247a14bc00901ca209422241918012039436082790c9e071409b81911732023405a8296833f002407284090d820b1c17886951d2a300c65a8b990072067a04dc09b1266237c15b88fc827b345c68188f08013124c00483e508890336337851b0b6e160437a8d4e8013002416882c7093a122c24f80cd027a24543378bbb0d0624c446b88f713aa272437f89c0827b033424e848b0cde39745dd40cd8cde03940668e5d0a210336337848b093a04f41758545019a0bac20f853f14a60c4a2a2cd9316cd14fe3f385470f99107e3488eab001a3a342a387e685d7150c34180150626003400b8e8d0caa0c5c2aa8b4b05d504f6072866f0916127409e8683002a0c4c0068385002e0c5429f413d893e124c072866f08c6122c24e8009055a0b1c168841f080e151409e881d145e19dc33086679366163e220888c827b1a8c353868119fd0336004813d093a122c24980e5019a296433380f70985151618e89b91386272c47c854514ee1f744fb88d918f2224a2a2c1af11b1107e49988df12461a4434189390cb624b449584eb0a8e16b46a64009893a122c249849f0cde039450e81a70e460f9438687130012003c0ca80cd002a03dc34886831272296432d81c5027613ac2c185890b1e089c12a8ba70dea151436e82db083e) (ReplayFast.packedGroup 6 0x2d9a119c3e707fe08ca269c4f902fa304c773891111e60b1458a81f909a6069414182a4809305f44e68b17137a01242ae89cb0cee20444fb8c131dce244447982c90d1e2e943de82db1796271a387cb170f0a3c2c47989bd1dce15743c8462d911a27242c789b30c5a272c387842f134d1f962c98dc28c5b24b44e4858f1366110c2178969134e0f94316840711620cbc3efc04911a5163e2c789c88f9f01244e547c981ca1efe4cc806311191e160de81b70fcd199e34986911c65134e34c86971c650bf633b880f0e4e202440c85a915a627ac353861f0cfe134c17e439b8b6e171400643599b2e3162119c65907d208cc18c41118d460d64350409d8eb627dc18181df03ca054c11c809c80af206453881af026d01264de855d057e012408888f30b5a06bc6c78a871605012615f89bd0aba208c40e89f7145e19dc32f8e670cce099c1cd8305111a11044d9805700922662333c39b06150446088839b82fa2232088c2bf137a33bc68b820b0aba26044a6885f0222266423c8a1f0d4e18f432185ab0cee1ec440888090e3227dc3a08a71177a0c2c1828323045e01a45268159026104464de82bf0222012433341118aba099c7058a7e8093271c4de855d111a05f40da88f30222118c024881d145e19dc32e865f1cce397c25b87851c8d0126446817d036a23cc15f86a3170219e434089cd12220b1402441b5857e15740d78ee70f1229c440c8136822326f42ae89c7036a049c088865f1cce397c375839a822326f42ae81b5057e26044a6885f0cee204440489f710322ef468b8cef0f7e2444162811101be039c44687e702fa07e418281cd10ba2732088c2c510c22cfc54b81bd022220d23dfc9bd0aba19dc40488191a2e20444fb8981129a217c3408abf13d616ac5268bc9111906d6105894d11620b4431681b51cbe19dc1fd800913991ef624886ed17a51eee538881916151ed64f386a68f37108c49345af8cd61a0a1afc5af1dd503b6076835f0d1637ca2d7c5ad1ac9076e0ed888c84b31a446a386dc803b2b4c6778dbb149a096400e44af86620ca471a43bb8d223282079c9f507761e6c3da86e909221014329840b065216bc4f785810dba335c25786bb06620fa455282c90ffa09e407947b58922101432986e908160ca42d789ef0b021b7435d8cd7095e0b243da47b791e2035447947b5954a09e407987808f532ec4468855510351e6e1dd870f135e275c2178894895f1ba424884af0b820e121ddc49113ea0eec374879a8f47249c3cec931085e21e23bac7d70a09186e32c84ff06cd0eee06f80e70c3612444fa87c1077623ec16987da8777225424880df01ce1f041dd89d30c36236c3ba83e5135e10bc4eb477593ea100c4ed831d065227141c285a50ab206bc27f850d0cb629c432e88090cee275a30dc3bb092227d426483e713b61e7452b8c1b0dd2275c43789c50aaa32c46db8895117205f43d1891905621dd433b881113ee186a3bac65d0eea2c5a3d1c9c50aaa0f9c1c1837b09220b240ab85db174a1e8c33b865d1e4e2c5a3d1c2db102227dc184826711b51e7624883e713b60e0c1bd83bb13ea27bc35d82d30bb50eee24889f50dda27bc1dd85b9070a1e7466b4385870a005c0068015062a0c64201479d93ea1bb4248879b84f61aea2d7ccd7080a194c18943958b5e08541ca850c8e9f0744192879b0e9d1e5e2fe8d508f0b12dc3758c7e8eff09f4203476b858e22723b1c6971c5d1cce0d38b3f01991cae2d482c10d4d1c9633e859b0d3d1b3e3cc87b687f70b84159861287bf1a5c32d41db805a1d843b5865f0d8220c433983df09220fec33b8811101227dc53888730e4a21c469281db0afe1b3c1f28cdb1b8e28c43468bc310ee0e941708c21056221d418182550e251b3e2bf81d3092220c46928673129e1dfc13e827b1116069439981e70dda223c133872b0806195c1f387db10ea0aec0d786ce8e570ffc1948bc30cb5076e248870f081610144a7831d065e076c3c0888b111e2a6443a81af0b4a1432392c02d0ec21dac32f83fb0cee202453883df09221cac387840b129e0cc419782d50502069c392472b81ca1d822f0c86510e90fee3b0876b07be12443b1802c87bf224c01687610ed6197c1ef887101ca124c3168763129e19dc3bf87811012222c6cc88191a7221d21efc7610cf619cc016876b0cbe220443d882f057e0f7c170887710e617842318483091e1a8c747881d0aee13ec34b8a2f039a196c33b8b9311160fec2a1888f0b6e2a6a2f0c02d0ec2197c3b5867b07be0b6c17182e110ee178443982bf110221ec4178763080a19dc1f28809129e20643bf888b1a2e07322f0c873057e049c440887b105e15fc06f8ce303a609ec13e8b010bc207e46b088750ec619dc4f58811101216c44fb88191d990f7e15f867b005a1d8428f865f10f6184c33b83df0d8e20a440c8b8108c61d8a1efc02d0ec21dac32f887b0a3e0afc30986770cf62204417876308c6120c24786a31d1e208c1ef857713ee0c0c1828231014605dc5ea46138cf600b432f88071022202451a89f710322d443638303159e184c395477f90621dfa3c1c671198d1e06202840b07ca0fa419889fe8eff36cc56e81bb0afd076e24883d30dda296c26f816503b51dae3b587610d8220c43bbc4450ce20f941a58a85144205bc2628459089e)) (q (ReplayFast.packedGroup 6 0x2b5c342c8cf0ac6294a222c8cf1372289c4d88a8113761a1444489950de62434610878b145e2a145bc844312ca2a9c2224a5394a626d2542c65f0d0a26542de84f7145a09644a546f395021a144ca8889144e26c44dc868f05923b645bc85bd09ee1ae43798259128d2a0653289b90d12289c4d8866f1296257455383e512722de2537c5c31091289e4448063132a289c537866f13721a244678a63085e1e2c4d18a2f14eb0f9468285af0cb62de44f74a6f8012299644480631329289e467855d041626e44dd865f0cee1a144448811132a27dc610890d0d1e0b245318e9501ca127c6d08a2709a63caa531c8ad17fa3b9a52ec5690db5296e250878a94ab2de41b34a53919e15445ac832f1081294634584f50bf21642525c4fd148f17f432d4a458cde354251fc84b054d28ee16f8177060928ce42e811d180528b65af89b4944b1b7473f86e2942716f4545477b974229822dac77b0b69284600981f910ca3c6a2ecc20b0bb100662fe828e800f001c00c4777800e1dda257c007095d06460038190941f001c59549ef800e27ba506c0071b6d272e00389ca940f001c79a49bd800e26f24f2c0071ae525c60038eb09277001c69a484b800e212a18ac00706290c6e003831a86ff001c1bf4381800e0e0218cc00706310de600383788ffb001c49d47c1800e2792371c0070dc51e5e0038aae897f001c5d34163800e058a04ac007012908be25f899a82671fec04cc803007f001c1bc837f070200fc4028307177500fe3fe800700c6204c18c8351062a110c21789710f2e34d420387a119621f0423180cf0fa6147c33d817d057e1a8c411881d13ee1c2c3a08a2f06160c1409781330cee08bc04c8543007e29d402680fe8f2f001c18c83170f2e25c2080c10105b634ea4ffc2c90a211e5e68889fe860f001c4018315063210ec4b883071025147e32f802c823b147c08e43f78a3e0fda024c79700911dde3bb80488f071e0c02445af8b5e012236bc6d700911b3636680488d53147c35446838d0601223dbc51f0f6d1aae355804893e7147c600447788ee01224f7cd250091279e577804893c32f3c02449cd8a3e3b7a4e5cdb30091272679380488edf1dbc02449c78a3e3bf24deceb9009126ce28f8ed2934f2a5402449999d7a01224c0ceb7009125e675a804892eb147c72f49699c5a01224a6ce8b0091250628f8e66925b30b4024441d883a0122488ce1f00911d2e3a580489203387402447498e920122479cdb10091238e6e780488fdf1fbc02448d397c60122458cd6f0091223655e804890df3134024486b8a3e3352434ca330091218654d804890bf338c02448559a160122429cd09009121265908048908b2a2402448419916012241ccb5b009120d663d80489063323c02440c7818e0122414cc650091206e62080488fe72dfc02447e797c201223efcab700911f3e5b480488f93147c5b347bf96ee01223c2cb4900911ca656e80488ce72c240244671950a01220eac1d5009114d629a804883a7074c024434b869601222ffc5ff009114be29780488c0f181c02446038c0601222fcc5f9009114c6298804889fb13f4024466b8cd60122304c671009117f633980488ad715ac024456d8ada01222b9c51f0c1115062a080488a7714ec02445398a72012229ec53d009114de29b80488ad317f4024452b8a560122299c533009114b629680488a03147c50344fb8a3e140227ac4fb00910d3e27a80488693147c1a742478a3e0d22048c5690091023e28f857281131dc414a404b8b6e18c2023c1bf09ee3a82021c5550c39004669680270a09001e3c280070e51003e0318042800f011c008800f000e1fec048808f0112012c1238063147629723dec1a717e51e1633a872990aa21a421788308e1f005c10446678a9633da18fc31f096118b62d089ea8b3f283c395419f8d02067a237c46f14f9163e1338c7689a70dec2cf81170062362a1ffc2fd1d950d0e3738a8a84b315bc56042338b522ee20d6c25f0359067e15b8db881e716b44f54049925a1efc024892d13920024458819f01e61f7c4e540f39392012433786c10b1e26cc079834912d232a421589a6833f0124337858f1366067c24886e90d122b1403d86b70b7a1ca4719419f939624b4024800911620afc337858f1366218446983ff102227dc119819f0cb2195c1f383e9003222340be81751dce0c144e388f305b61bac2e386dd0a3617ec71c419f8cde067a119c3ff102227dc49688d30092002445882bf0cde163c4d9886101ce037c3f3888d1e1605f40ba8ee7060a271c47982db0dd62c541198259068638ca1ffc9c9009219bc2c789b310c20ffc72e819f01ce037c3f384f91ac2196c20183350ccd0ffe32c83e907ca006472f83fe833f39742028407090638e2024c92d1392273458b8049111a018c4cc80df07d2134c316819f0cee35a45b3419f9396234c49680631332037c4a6881110120fec4fb881912222f34479819f057a0b6c7658b8102fa118c4588f01058e32d2316c92d111a018c4cc804901be0fa42c78a3f1365134e024892d111a018c4cc83e901be27242c789b311a6018c2698998867f1024450833e89a7101452384910f9e22c2024c92d0f7e24b44e4862d111a1f24458817d01ce1f9c4e68b170b1e26cc469870f009213e4269878b145e0ffe33b854314f2) (q (ReplayFast.packedGroup 6 0x31ca127c947050107860a189b512520d4c24e856d0ad21ddc4db8b59128e11144d88163119e05e412786350b2616ec0f08831080a198c23182ff0cee22b440482bf1aad07862b68569120214ec27581c70502069c28387dd0eb607840268368849f05e44a38143136a037454b849d0ada15a40b1862b07ae0f2c4ae89010f9e14ec32a8e3f093a19ac0a189b50ad2251c0b18179080a101c17f844f104e1b941138797049e082206ec965101220644db84450eee26c424e8163119e05e44bd894510ae24a438489bb07f6243411288ef01ba345c30981cd11591c264a38965125211144048819093a050c4da81630ad219ac384840508c60124004890d047e29f24b2ca890eee26dc5ac8947093a050c4da816315ae26ec2b4866b0e1219dc33189a3080e21543fa84ae92bb0d6c203494b82f2082c63782ad088a1ddc4d888091032345c40889f7119e05e46778bbd058a24343408abf147627f43504947928e243424e816302f2393c27e81b703f22a024a3c49d028626d40b18e4f136e251c4dd85691036252a4a3c4450eee26dc5ac849d128a2b5c1fd892891130f2c4884777893a050c4da886f02f112760a189b502c605e424e89b7129615bc1978b86893b26c44db8777125219844678549088a19dc4048819102227dc0b1817912f6251442b80e51c9e22b444482bf02fa0c2c68b830504ae0b6c0e6849d1376243434a82c517491dde4d88777136d23be494816302f2111415682bf056622b4486815b01b91dde22289291112058c0bc8777137623bc15682bf05660a04456890d037a0372477c661119e1524222867702c6202440c8b8108c610141f2895c8eef19844678549088a19dc40889f702c605e43378009115a2ff415f830b060a095c16d849d121a0894162869513662e9455a80c9101912762228661119e152433b880910320afc68b8cef102227dc5de8681147627f457a4143828624a2112c0e718a1050e112890d0286127237ac2b305c23bc401686131725050e22282b302c605e40048d85137626c41708142893b1114112890d05661a040b188cf02f2082c45689b7111236d43c4878b103228bc4a58b2f1a0a26c46138728844b183c0b188cf02f2111434e89b70dea08943c58a2f172628b468289bb0cba198c00482c50d2a0bc436f89a3054e060c41a894a844b11140b188cf02f222246da88ad01ba06f474a416396f626520a3c22502c6051a06ec17910ca03744064179919e127448688891252018c4ca88ef02f2298c6108a8c82f3111424e890d0d0229d4444892900c626544db88ef057a05e43c488190d42110c2c985ad12ca26c41a78258893b29d43bb89b7088a24a444488ef093a22b45fe88cf036a10bc4d889a30ce6251a24ec2c7111224a403189951d2a039453a8777136e23bc22282bd02f200242fe89bb0cbe29940488ee110a621f424e4a75911224a40318995136e111447782bd119e15446828811101227dc40c805714c63bec4d880e505b600244dd8c21170224342318e95058e3c0465a8ee08eef22244948063132a26dc0bc895d12960f943bb89b1065e15bc2038e4f037629d23bbc9b70eee111447785ad1a5a06bc4674777936e2a1c4d887771376252c0bc856d0ad222244948063132a26dc4ae89e110d20d2c42a84bd13de2dac71f4777888a23bc2d688891252018c4ca89b7057a1b0432f8a770ab61ddc4b24a87911224a4031899503a6393c4e58a88950b15bc53c4a778cf627aa384c65707ca0f9c6a74179888a1a744678a85136a11144db888902f223bc221896514ee2dec4ca8e4f066e26c4770832f0e111b3e1c483250d9e0f120bcc88902f226d44778445150e0b0453b89b70b522224727892904c605f4651894b08c61e02543c9b5115a111447785a916f6265450e8e95150e0ab44868823125227dc131830305c22a3600489ba94ef29dc544c965136e110c4444a87888a287474a82ad13da243253bc013088a26dc4da88ef0d3a29dc77089b1119e0cdc542cab1125129de4da8889136e29dc45688cf150a197c4dd800902f12a1647789b7111211144bd894512520ffe5af881113ee097c2b182bd00c60ffa53bc44511de26d44db82c114ee26c419b88ce90a3155433b89eb1012190c53888190a0a141c3538dbb10a2009c23c8ec0866f15542d480570942202440e83369503074c0d24a7791de111416089b7136a222453a856b119e341440889f701a624a253ac4f9111229e40bcc17913292996222867b136e23bc4d88b5901e5294e68e8e38944f13e418d49b981220d3c355449d9c7e38e424e840a8ecf19ac2b486dc8de70d3c32d46858dae037c4e54445936e11144944645877203a2222c94b0ece24344dc8a650d0a1bcc4048a71102227dc22288ef05a6233c44486450502294c0d38c2707d2289c204831d14ee14242fe84eb12f2196c34684ae944f26e447782d3093e126c5bc8489115a3a143458a270d7119164dc88ef05a6039472788ad144e191424d8b7909123a146654a278562304c0ba8c1a8ecf29944dc844511de0b4c3478a2714a6393c5d28a1105e212243b34a539372111447782d3152e3b3a513c9b914ca1a14379880914e2111447780df03fe0fa461382d319ae101c52a831d171a0a1c70746f39372233c4448063132a1bcc4dd868912ba19b453a46f39372) (ReplayFast.packedGroup 6 0x5b40f0898f0dd2260c1d989870cee05b40f0898f0dd2260c490898706ea0dcc1b68085010602044078727054631741d888268547010c4c583b5075e16842aa861683c307844c3837506e60db404280830102231c2ae87e318b9078602189870cbe0a8a0b6c98703c225f40b6855d118d05e61e984b306962154257836082db05b43f08179096e233c4c7417992ee05e4215895e82f30bfc4c1816d0fc207844be83d30cee233c40388111012263c505875b14e212ec0bc856d0f7e2444335856904aa12fc2c988c711ce06bc3f3417989da05e217fc16d0fc2010c4c581e112fa0ed41d785a10a51078617f8983130e20c44af86851242078446342ff82da2144197856f15c623bc17f848f14be0ad2477c44f08ae100a467c04305470a8c5d08ad68fc30dd41b9836d010a020c040865f0cc623bc4c7416d9202257c0b687e1130e2294467898f120a0bfc63f866d085625da482c69307ce120c2718405016e1184072815f031d24063f0816d114a0f4c197856f09be2b8c24182fe919f010c32f82a3105628bc56b88c70fc715442b3868512bd1f864c3897d119e13b4021837506e60db40428083010219842a381790fc620ac151898f0fc2257c215824700fa0f9468747e18086233c330897d0a8e13b40bc87e310560a8c4c787e114e205b4452898b07a6137c06e848305fe17ec37087c116ea239c77588c6919f010c4c5816d114a21442b683d3130e137c06e846309060bfc56688550bf21f044bb86310dc2198c2c9898f0cf6293c151485190a2257a456c3e5195922961e7848f09bd21464c38831888622020b6c98302da261c4bb86630766233c49048279062305a342c56b0d0914a6456861687670ec44be8555130d0ec61d8854b130d0ec62a1868512be159446343518ad60d3c560416d930605b449042fb8806123c24185af05fd05b6021898b130e0f941d983b502da263c33d851f0d8a20ac5178ad714c20bec3048414864f0d2c20a416d930e19b451082fb02da220217dc54b0ac20d2c4af416d864e261c1f28a6b0cda010c4c5837506e60db4042808301020d4417d83b10dbe1b6c0b68253012a02dc247848309260bfc63e8603057e19845028a60816f138c05b84de87631a4434982ff0886123c588895e85f7098c473866d0086262c1f2837506e60db4042808301020ed41d782db05f61b7c33c86910d26326417f85a1091e317458a8a0c86a3010c4c583b5075e18744c487ff05b627dc36f830b0d2a0acc482432782e605f427184931149010e4c3892112022144193898316ba010c24883b106a2263c20bc66d096e31fa021c9011242214402184b7131e0d444808851008612cc1938b5d13060f9444084170886257a20bca55051216e435b404392020c9c5ae898310a2010c27184df016e0f4c123841702c208e454e818e847308e449043b19202125441343278086248448088510c1e0c9c4c786890cda18ac25b86df0db6094c4f98a8b092208e2193c0430a9624843308831076a0ec41d783270a5124064c38441110123be25b807c80872204021895f0886261a467c831182e22b659487f89063099c46340439242261c1ba837306da02140418081076a0ebc2fe88310a8615b42b58983118e25f402187f9145e19dc56b8663131e01f411c834b1442220422084b6906320c4428c977130e10bc4404831924220c442889730d820d2c1f2841b144205bc440885701ce037c3a4803e90af335c20284c509212146428892090632484418823890a3018c4404831930e263c3448881106212444f78783085e25da342c685005520c62208986904f121417f480d896e1b6a3c0c4910d751cf615f873c8eef168442847098cf603ca269c48b09a5136e15e84da87eb0dec1fa433d857a0cf2378c2b114751bb615e8c78846b0f2c11a46eb89223822273c6651281132626486f0894b132425244a38992128a262c4c90989130e26484c281bb139c06e44e189c20372272c4e501b9138e27180dc89bf137c06e44e989d203720c5c18b01b912ce25980dc890f121c06e4485890a0372241c48301b90f661ec80dc87ab0f5406e43d387a6037226bc4d701b912e625c80dc897712ec06e44b5896a037225bc4b701b9136626c80dc879f0f3c06e448f891e037224bc49701b9125624a80dc87930f2406e46e98dd60372249c49301b906360c680dc8933126406e449189220372317c6ed01b918ae37480dc893b17e4570404384ce010a222c5bd15810f5e2e780c686a3003c4b942ff802e005400683508513195c345868d14a9093e304834b0a7908e6440806312e507862a883b5075e099c5a78d0482f30ec41da852082c734dc4cd414f8b8225320a1cd910d76170472540dd888a1a7406e86f11512050c4da8929093a19ac2b48777136e2d644a3844502c605e434e83530ada053c4a582d10cee198c4d188310fe60f9420a8781097a38f20a7c94702c605e454b814f07d23b3a0a7c179128e050c4da80dd152e12742b6866b0ad2058c0f0826f097e18bc0a789010a76195414086e305123acc372880d02d629a20a7c143136a05e40f084bf029e09544a3892906a612742b6866b0ad21ddc4db8b59088a26c40b188cf1062101433184630cee204440489f70eb629c440c8725049e069c0ef87e70b5e16ac17f88ad057e33bc5de83030472)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x154421781da925300043178c3b093a2486242883c827315446d4834f0ace25842b1899b056a150c492865f1242267c2e18ed510c2269c4758ab9141e04e448482e118421a1c3c38a3517f21b1c251c9930bc621a209cc2c902ae21f409c84a2924336a42a88925109e24f4360890d0ec201f4088890a921b0af4485c86f11d5044633d88111012184c4fb881905c60b9467683b50221241634b8699107924060ce8a0e91df0af415f82b318a6242a440c07d11291f9e0dd83168f432a8c4d0407d888210ec21787e70f422684737899317262b5c682899b0a8618241a583d310aa01f4195883d07d612cc20a47a18fce110c68288810cf62e4c56b85430d0a25ac4a783e50f4228343b8840515722c14072859312062b6415c86a11046239e4fb88e68f43110c43788e5129e18241f28ad70a860d3c22084630926123c2418ad905822e0441189f7119e06ec0e187a1002a37e448188e79826247a467ccdf1ca5231e1f3848313b52206342895690a30cbc5538ae31063123c24189908fcf10ec41387e70aa2139c33b4827934236a456b47e78b162d7c21784410fc62b5c2ae8bb11c7605e44d247e392ae26bc4e9817987ca18241a581790829162e217843b0882197431e865f12ae26844d789c507ca0d2c20a84b302f2274c3f18a0d0ee227bc66d81d3095e162c2a047e38b42118c249869f1172208c4fb8db5126905e62b681788fc313ac523412f820a0344097404b8bf2012a3d8c66b14b91eb6197844515be005221ac435112210f45c18a0710fd10d6220843f086a25b4503899c8f5718241f283268f270c943cc837482ab2d4418183050892055413285ae8eef1ba412a84bf060612ec648477193de1e0a3afc2bd0616054c2d48809101e20643938d8f0c320bf411e801c8e7b197406a866a87ff099c185433787fe0cdc4cf43ff8e72121c24b83ff107a110c4b0856b0e4224f41a588550f9e266c37a89a08e7311044424337933a2e0c24c4139907a0b1c0608139050206ec4098925133a221441e88cb027206544c98337133e10a424c4337907a04e416381fb11d60af419b899701820a040dd803f032a1c86217899282730b1c09c8bda866f06bc2d683371a5a39bc217899b10aa264a0fdc2c7107a118c4328c55108e09d45ed803f02762f340de82291b5207ec2c98b8913410ffe249888483f70b44423885c806b0004718849114260c4a000c001006a07ec4924133887621e2000c68b0d1a27d41518133034e00d43478655005a0ffc0008551037e003c48488eb04b60abc6108bef0f16266c3ab82b503ca2584029876087ff003c465400180021a2c34689f50546031c28f802d026600d434781bf001e24244b088eb0ace1e44610404380860ffa38ec0430eed04460218110813b010c04e42fd80860bf238dc0431a2513ce02184f2803b010c00e471180861cf20e6c04303991c3e0218ea28e0b010c4f8434180860d02381c0431d4d1c060218ce88df3010c76146ab80862f7a135c04304d516ce0218ecc8537010c14d431180860c42078c04301e116be0218a4c8a53010c2d9446f80861eb21bbc04306ed117e02186f888af010c380443980861e4a1dcc0430f610ed602187048767010c39043b180861c72043c043010d0ebe021871a86eb010c3d5437380861c0a1b6c3cf09d1000601a89f50d1a1a2c28185cf12fe20f400a8017001a00043fd413393ea04cc191c02d12610bee7378884826727d401a81330b9e195428d832b05f6003c48f843910f10bee09986550b9e146c1d0832b006a2584737875e82671a3434582a2806b1a3434586551c7200d417d851a806b1a2c3468e390cae00d4099849b08120bfe0dd80df06f104ce345868d1c7200d400a8017026500d6346868b0cae00d4006849b08110bee2e782a3924609ce00a8017001a026211cc3d506c5015602a81fa824b21941688017185e01d46118125029107ee43c81f5887624c20f0c69313c905b622b8ddc827f117422f865a80e304fc11580710451050639c8930810b1fb40fd8243045201bc1394071984602d40b640558106036c07083f300c61d844018895036e015444986890772303c3158b831121015602180710b26018c07080db1006219443b81b707e61d8444a882f024e0acc34088730cde224457a86a109fa074c411881d0fda06944fb875b0fb228bc0f381f5157e021416d82df051e050431f8663110e34742f38d970e1e025c44585cd0e06157444787110e9a10dc191826700aa2f120a0cb5f0cee223c2a186aa810b010c15986810d42208c4fb8abf102e1dc403180b9053205442198eda80e3018c07080db10060fcc3b0889500e202144494071836e0ee4038408580c60fcc3b08895112221cc042825501c2036c401886510ee06dc16882b303c20c2c0b98271028208a40fd81a30846221c68e8e8f1706125a0f0c06310ca21dc34082b307e61e243c58819145e1a8c2378d0508c613f40e98271034a02d40c5816d83ea0252042c06301c2036c4018865036e0fcc168822b027e050443982711121020e43a806311bd020625b84de80fb0d2c1b040438472261c44084410086262c0b6898706ea0dcc1b68085010602041da83af124207844c786e913060ecc151863d0cc2198c03e83e500120bec63e82ff057e37c44be42ff87ca16bc1a78a528547) (ReplayFast.packedGroup 6 0x175635c86bf0d161a3441e8b8309290426084899f0baa170441e868d05a61aec2428737970626722ebc5070bee1f82084c073121204242e385d30b7e266c41e899d124a232c2b181fb8d020acc350882313ee24f437a826715ea37044d08c9d0bfa0b6c3498c1082132494084899b132e01cc4848681056607ec4d0802d0a3e15544f541fb83f60e9c1ce899d128a264c2bdcb83010107ee039890905661a04084899b0d3a07ec4cb883d0b021a444ce85550cde1b6c22889930cc627aa228cb83096d07ee1bd83830bad04264ce8865088e265c03989090d0204244d089250566232c2ae8af513d615a433187f5132504264cb80731212042415c88cb0cbe157453b410980e62424105892505660b8408441838c120d2c5b64073924a1f5c4d082c5005a01cc4cf857b0d1a1aec5c1848480e701cc3eb89a1005a213c49e8183132e000c2288ad7102220244fb881903f61156454812b119507ee0168147170607ea228c0730fae26846d48183909e24f46f2886f1152266c4b982bf1022202430989f710320b8c172801c80e71f5c4d0802d0a3e213c49e897700e6266c2a5818308a2379445482bf12822b5c17182e5102220244fb881900391146016822f1712345423182bf032b051c4544183858a267c2bd868d14ce1aec22a84510552047432d407380e63bd44cf412b805a242c085c2bf163901ce3eb89a1030619ec1628291109e232c48288071022202451a89f70e82206469f897b05ca01cc59f80cf1ada221445482bf02fa33bc483830b177a09541d9822b153e1cdc02f802f0256204c05e810a80e70b1416d8b8d120a202440c802d109e24f40de81bf036e204c4cb8003121601cc4548d6d032a34aa4bdc02d0cf6232c4828807146a34fc40889f70272147c427893d12ca1b1c2f7897b034e06f40df81b71026265c0018d2d02ba16ac2568bd7132525ee59f8d6d115222140be878e92ef25dc33a899292ef1f5c4d089450059241e2c985cb133e0afc56747d783061a541788c5e8f1f0afc39aca050ced060e39a84a90306241c3eb878f124a26844b2882b145e25ce4658905924a147c01681390ced1e3e49282c505b60a9c32a8695120a268401688cb0f1e04e40df8de50ba62c8c56b88a90456204444282bf04aa27dc51549658a3e2d423ebc7350fad241e16282910416267c2bd844f120d257e25f86368faf268449287c3970600b20c1c73502d6116c262857b030612a449289a10f1f26744cb865f0006213c49e88cb1b5219dc4038809146a20645a8890b115207ec0a3457b858a267c347857a8ef316846c4881d0d3e18f432186ad0fae37a239ac99d110a110421784b7132515ee4cf86b91b22170441e41839bca2f34062818289a31a4c2b487b10fea12d42138992853300b44cf84cb00060a6414a842f1cde11044c983d30966137a14cc2990d6e267a14cc99f0d1a0a5435f829905aa22a214cc99f0d1a19e414c44cb800230ea14cc02d0a3e267c14a86bf0592242435b82e100021a2c001883d18262e0c3c383cf146a310c26f42958b923c62118c463005a04e428f867714ee1c2440885930b52265c4fb899b1d9605cc4428151858e0304737856f15722f6c5a98812821319ec32f8925127a185456786a3072e04243c38a3516a21b1c2bc84cb08dd04261cb867b0cbe213c49e83050606028c08486c70f1e15e411885ae82130e5c416877909a211f423787c30af61cd414c829502a2042230ac67b0cbe249442788171046207451a89f7145e1b1c18283030cee1e3c051823102721854135492193362b2435c86bb1b2216e4490470f8c561c3a4aec5ad1a59253663f883c92971b6c25a883c90cb17342dd883c859727a45a142178dc219bc37186db18fe2dc4349883c82b719b425b86de828f21941658bdb028e085c0ad88128a530e5c2bc8528928319ec3bdc77b17d11c3e37586ba8d5f04e4492865f0ec21c3c4cb8677102220243ad8a7110321abc17082e305ca24242fe894111d634e40d7825b133e3d3c0ef81e50d1e25840e380510ada214c38d8929186a251e1648b3a9283249435782e1121204e43878997116201cc4cf862f0b960b3449486be80e72494170890905b6197c09c867710122064427893d121622a41658d79107a125c039490b857e345c0e64073858a21946bc8bdb00e51abe492865f02721c3c4cb8677127a242c4cf86af0c260fec47582ad057e242445888a910ca2f6c0fd814700e720f41e785cd00ea01cc1d68d530629051e34c8117028d07ee24b848703f5242e492865f02721c3c4cb867710221d6c4fb862f121625840298f4b11d6172c7438bd31212304c375490b8c5e249432f81390cee20444fb8807146a0f4c2b6849d1252242c33c868d0d8e0a8c2f18aec9253121424a82a292171adc35d85cb055a3b44475470f81221c3c63483d3121624f432f8677121a184a387c70f1cdd242e4cf80010c5e11dc494470f87a61c3c1a782b5107a2154390470f85ca0b8c048884f127a197c1bd84471252267c33d8677121a20444f589f718e21c3a09cc925109e24f436085430aa2158c2b38da9133625841a782b502720f4c494899f121a250441e84470ec201f440888090c2627dc40c82e305ca31c4567870f876a1c3c48549418ac6266c2a8856712c221544a08992928b10bc4424941924a)) (q (ReplayFast.packedGroup 6 0x34fc46582bd0cf61a8c427893d0b6608c4454435580020b2435c4347924a0bec0164245924a00b408880ad00b623ac2c985c3133e0af433d8af5119504460888884839312d43d84111815a232c088899f0b860004492876f039226843868b830d5d04464ce88cb022224920e4c569107202446498860822302b402d88eb109e24f448681c9134201f408886ae839331a433580ad069e0d1c15a85b709a220f2056c05b11d6265c056899d039224941aa89a1110a232c12d8b83085e39bc122899286ab267419bc2bd132e197c6d48708852b197c38441c9910a232c4928997133a267c0e480ad0c1e016c4758b830d5e26844fa866b108a1ec449082db096a0b541648295115224241a3817d198a25820e4c99d1706016c47588cb124a096c442899d132e08244b080ad039226841228720856f12544a6424587a612dc33680dd09be31fc0b98463048a267c14cc485092a20f2122c5ad057a328a0e4c885133a265c2a38661015a183c02d88eb0cee204440489f7103234e44cf8299039224a43458920848309141208f67077508ae15b89ec84130ecc4ce41c985aa0b244548c131211049624a86b6815b267405689091336265c2aa805b11d616944928163119612843fc86190bc629144d0800308820212056c99b132e155402d88eb0b4a232c0d7825f124a34b404084a10bfa26843c5881d0ff21f1c0cf861905b6267c2f189f50db9027e08281070e09007e2aa801f0ced02162aa8ad7003f128440888090ff21d6c53885a5035e097c0f2850d0c3e027c00f83550d9d0206157807585c20722039ca5b1dcd016e4ce805b133e0b4c03a85930ba9016e4ce80750b2601cc48489250102082416880ad037e21bc1a787770182085c5928c370a3608ac5ed88cb00b60214038833706f60492056c0750b26249404085fd045e01cc484899d015a0d1c17d43b3888622121a3c5690ada222451286930d2220f2104c08100ea164c03989091152082410b822f0ada26746d480ad122215a41e98633059609545a04217837e20a2104c08100e624244ce869d00ea164c49e89610412266c11781bf069e146c46586f5134210f410b842b132612dc68e80b70742129a10bc34f0bfa1b8c20e81d7042e0e8426f84b709760d3404a81d50c0e150210bc83d173a05b426f4209810201cc484899d00ea164c43780ad0ad2085c21e84b50976257c1ec83cf107a1b8c20e40ad927a26841fd88268103267417d8081133a1984039890905661a0403a8593109e24f446585510cee204440489f710322afc351839707b60ecc1a388a905961bc45de87d70b5e15dc68b8997037e15bc28b8209015a356c4358655107a1b8c25a86de868f01cc484899d0cc20204465855100ea0acc340867710122064351839707b60ecc40889f70b260d1c4cb859b08c624241598abf109e24f44428271179231c40b985af060a0c2c23282e104aa06340c589a10c6e180404a43db92120acc34085510cc219dc40488190d46118c40889f7133639441ff43b385661a0433b880910321a8c40889f7157e213c49e83d3059633b423288a903c216bc68b8997068f2c942b78c9517b5078616f8cba810326743f0899b0102078439c83d283c302043f0899b05a222a44ce866100e62424159868100ea164c427893d1196154433b82cb102220244fb88190de22afc5de87d70d460ed41cb83b90aee345c4cb81bf0ade18ec4358d5b0a2e12fc32a82f909761b7a040c7e105a222a44ce866100ea01cc484820b12c2153c33b82cb100e20444048a0b146a27dc40c81e111960acc34086a3072e118c3eb86f1109e24f455f8bbd076616bc3e58d170af213cc1a3899307b61b1404089a083c301d4039890905662674340866112c2153c33b880910321a8c1cb82d111521f5c40889f70de2201c51a8a0b05961f844cd820b109e24f41e783d911962afc5de83b30b5e1f2c2bb8d170af220f4279834713260f6c36281e113411f8616888a9133a01cc4848075109e24f42d3866105662984408880913ee2064378801d05ba1c423ebc2b919dd1dde1a788291bd6146a03ac075133909b625b841483f70b4c520407580e6242410587d7133e1a0403a892505661a8441189f704da266c08486670c2a26844658dc103f60b6c20e883c84db09b44654615924a0acc170861484db01cc48487d7133e1a0449282b30d4220745178af5120a21bc4d08da90ad227ac10b866308a2264a03ac26d077e01d408487d7133e01cc4848681124a0acc598839f84ce232a136c26d115201d408487d7133e01cc4848681124a0acc68a89eb1342198c4c98b83092e0202136c92500e624243eb899f0d0201d415c86a1104627dc4658175110904262b188ca80eb04244cd8075120e09b42a187e084db01cc48487d7133e1a04156899b021209b431d87770c6d01d64cd87d7133e04240398909073e150c13680750c6e241e1e583cf044f10f44b040758a860df403989090fae267c3408109044e01d445482b90eef33dc2a187d7133e15a468a89a0873f266c1be87d7133e042403989090fc209b4319863b073e089e7a1822684db266c34088cb124a0acc57a86a113d6208c32f89f7134215a45c1877684130df40df8b87192a0e94115822904da08223f0c7e1132e06fc4248b870a9e0cac4b047e18a0636a23ebc2d30212) (ReplayFast.packedGroup 6 0x72c1718d3f0d861b2a145c5fd07bd04ae46f88f711f2020c475887511760a2c44c844102fa04ac46e85ef0cde13cc21788ec89e71a0446f82bf11ee238441d83e5096e10541a2834b0cc234142a88af5100e202439a8a7f1416206416f82dd1866099467786a309e60ec423d859b087104ae47b8441057e04ac45d428b8b1622ec47b808311d621d400480e5143a17bc14582db0882124c3ef45ef91ee23e403e8809103220444fb8807146a23ec33d865f11be238441d88dd01360b841fd8abf179231c45678b810d8e1b241d88449072e17bc21c458b9176237c47b88f9010623ac43a88e110760ab42c588990aae002446e88fb00fa1a1c170865f07f6201c408880915ea28d44fb88190d8e34fc5c085ef072e05522c5c2ad117623e447b88df010623ac43a812708820b64095c7b711da0f9433a812b118e2a9c6fc848f11d104ae1f288f708820d4c47088f1025605e41a588f5082a1c7425b858a825723dc2ae817d0882238441d86611a0a1c743c78811101223d416d89f7103204ac47d87cf8d2a1ba40ad47b7885e23da3d7c3d30d0a0d2477447a59702242c63581548f0b1ba43b3473d94962832269c34b0ce21e1451043df89ea0f7a145c73d024e155c07284d30376070c3d283e90226101c52c8763051639da39ec73d024e155c07281a70ea6195c1f483e511da23dc3f287e1081600cc213814d031a1b544de473d824e155c07281a711ee1ebc32e8a0719e623c418e87b70e7a182447d87cf11d91ebe3d781270aae03940d38a070fcb23c447b86610fca102c18e80d48fcb23dc33087e111da29243db47af824e155c07284d3001223ec3e788ed07ca0d2c3388a210f5e05bc26284928f9f1f843d7c8f70cbe049c2ab80e509a6069c4e588f1080a102c1f4831d141e12bc3d7819d0f9e19dc47b865f100e202451a8a710a1a14242c9864316de2e423f0c8f7084e124a3efc4051672102c1f4890105491e160b784c483b3076430c440f89121a341f38c3e87e31224573429d8d6a1a2c1c1866b083a180c3ef86db02e20a74009878503421d2c207870909220fc23e7c55d0aa2272c47847cb972622044ec416782ce11822c8c4f50b211f1e09f84608eef173c2de80148edf305445b476b869a15023acca0f08151ce62d585ae8e6f003c4c9470d87020dfc1bc84a507091c2622784c284db0f94336826c8deb0fec03e431987d20c62366c06307e61d6400080028d5f1b8c36f45e18fca1ada2eac3e906620c622a7c3d309d114561e9863081c721dc43885e101c513de3b588fc89a3170c35e44a795062b62251c89d15e200b223bc0df01ce0de20a1c9f502861ae222fc1b117b9114677988c917b212421edc5ad0d4d0eee24988b885fb15442ae82fd13890d5624886b685fb27d4660809108ee1244242899913220f4c24e4299857e0af415988a911d63794484424588ca16ba084c72713f61434367861e80b719dc40889f70ebe3392021c07b00b6058c49280430b2602b44cd88eb0b52267c00086b9055a0424164890917de268413c86b7133a22145c182991cde10bc27b8e611326145c0ad84b706ba380a021c99d00f6266c492805b02c60424330854b11d624f402182ad048a267c53f888502fa0bf2122c043055a02b400082d5059222a4442807b00b6058c492899b021224245f789a1133a152c5c1817d085e0c2c4c9878d096e19b43938bf10db5010e03d805b02c624944ce81090cc2266c2a580ad11d624f446588850086267c00086bb0d7216f4220829880870af4021817d14fd04264ce807b133604241224347831a0252122c0ad041225842b5899d0e6e09141a3899f00f6266c02d88eb0b52049c1a7893d110a24940b182bd1196010c31e8663094632721a3c12700021bac60742b78b520b0453b4245933a0bec465899d00f6266c2b1805b11d6097c0568737048a164c2d480c71052267c0d380010d6e121441e834713420d543c588850eae10bc0ef8993038e19ca122c99d00f6266c2b1805b11d6097c4548737015a09144cf800107ae0adc408880f13ee1c9c30c85e307762684335834712950eee056800100b623ac1aa85bd107a121435d8925059230844844355815a016c4758355188a242215bc0ad133a22a4122899f07ae01ec4cd856b069e0ada1a3c0010b7a1ae43668828856f158c33b8ad70cc626844c9834b1a3a1f3c41e4245933a01ec4cd8737015a016c47582c1048a1fdc3fc8819145e363c5af42458582158c12f8353127a08cc30c85e3048a202440c8cef15a636ec567845f06ee1ecc3f883c500fe12c2122c34f0ad621a44c9866316bd01ee4ce807b128a264a118c2dd0b5d044628a83990c6101ee4ce823113421144088899d015a08c44d0866f124a0eec000807b048a0adc1a386df121222a416d8c310f1628bc68288ca8777267449282311342044402d88eb133e232c15e86610cde096c2a88d0514fe2044404817313ee206477d82db0dbe19e434a83b38d46118c13843478b86000416a86b8856f19b424284b7056d09162e183548463232c492823112120b8434380ad068e15bc01682450222199402d88eb18421e1c51a86c70bc618c45c183d2846324940168111046215444654231815a09141aa899f0cf6249402d88eb057a00b4088866514ee2b5c2d888071022202451a89f71032))) (q (q (ReplayFast.packedGroup 6 0x196430384511006132c14785e709a212f46ff8e8e89a319841a5865d0829132e36c82851119114607b8d0d0db200620f8c1f10df6223a0f8c663110e19840f8834b10fe159c43941f18cbe2254330883903e2222a1c9cc3d0dce1cb479f43578b72172415142e3900e28d433d8d3f05c6184a0e5c34f148d06461f38a46830f18bc61d40e3830e038c44781db005a1d8428f86c110e6072c0c883570c5e2f4c2658083111606bc06a435793be10f466d887f065e0ca44458bc301aa06bc04185cb05a61af20c8c49b09221d0c5e189df087a0f9443f833106ae15fc0c8830686af0f9427f8b568397061c3b0831d06ae072c4384357893e039420541cb90e623d440889f7030e038c4478761039621dc1708c3118421244317827f97a6020a0e5c87311ea20444fb8761030e0c741f880e3111e1a3c16481cb11160bb426888ed11ee1d0c7968047808e020a0e5c18705921a3c439802d11ea20245388761063a0fc40ed827f0b26072c47682bb13be020c1f28a110afe101a13fcd2d1ec2069c0418b3f142215fa0e5c02d102227dc4398bbd030e0b2434781db0aa2201c5058a3503961a740718761105e164c1c9815711da0d5c3a18ec5030215dc1d88dcd0b69061e016889303b621cc2a8851f0cee202440c867b0ec2061c44584dd0106114418e827f0d420afc3bd427f83b6224c0c38451063a00b4439867b1116137404185510a3e19dc4048819102227dc4038a350ec220bc43d827f0ef721c40728d9905a2101c14081bd0631114601688730cf6222c26e808309da154428f867710122064538881113ee201c51a8761105e21ec06a8505034e09fc68c887084ff166c2d5802d0a3e0afc3d24187805a224c0ed88730aa2147c33b88091032201c51a867b01c6223c3b0806115ea2e042c98463030e0cbc19a887f129e091c21e83e50cea288425484b30d923a3c1708df910ed061e66d84031ab2253a071c1db005a17ac2a581871126038c44585a1005a1b0443982671b7a1f2a071c1db0bd600b40c388930a96327c04187610a3e1b04417887b00c221cc77887cb128221dc408880905c60b945e689f7103200740714187830e076c13f887705c200b428f877a84ff183c01687610d821a3c164827f17b20b9c35d88f90d7109fe0ed802d0ec209fc133887284ff1a3c47685930a9636fa0c3c02d03b6152c2f5860f0ec21b0433c867b0d0e224c43b8ad7101e1c9c480888b030e114404182630c32164c13f88ec920300b40ed854b15ae203c393880914e219ec449868710ee190c33c85eb0c1e1d843608f6f01060b341228bd905ce3a1c35d88f98b061d0a122c49111da3ce42c985c10546141418e83f0830f00b44478761030e00044ef843d07ca21fc4ed867512721d0a0c3c87304ce00b437d851f105e21ec449806116be345453f88111012169c2cb818702f627dc40c8c6b048a2e0213fc761005a23e44ef843d07ca21fc6b4832f13b61d0c13f8e6091f300042c9876106aa18bc44788f911f70b4c04148f983b60ab41318bef059221da47bc0010ec20b6c17088770592055c15288ed086a1d0c100857e91eb00b468281da8b8f171c04148f1850e2e92065c0cb018a1022476c4910d7923ae3308b2c91d3126c1a147bf9d1a12bc3df48e58f0a36a23f3c48f00291bde1a786090ce614f44b7800114de210401c8e490fcd06a627e86590ce206a437b4217842e020a0dcc1b90105238643f8565111d0c5e00b800d002a0c5a1a0c8190681237e18c8a0c91bb018c44548bb9432020a44cc4fd063522264438063132521360008a668e1b16a41198a390d4d0ea6162822503fe1c340fc884d094a0e9c1d4822886f30de41bf84a490eb16a430c486b87a61ba426f48618922336c33684b70c56288441dc35b09bd1c6668b85ae80d301a438c83b88fbf3a1c041424988ea0604651420396aa080c124853885cf2e0c4ef83e505cd1ace16487808bef16b4115420f82f6061c1d841cf8e9a073a106c20f041a17da358c66b0ad228922c6c001093238521a3c18b068d0e063ef892b0d621acc13d88610c1e1014047c6590ca60f941f483e7000e145c28d8e39065e0cec1c0834d011e074c2c68bac8fbf1acc13d8861010620ec3ef8a5690c324bc317883b904a20a62138926903713f40e985fd10361daa413c6570d161a3425784088a4b00042fe85250de51d3e1e0874e8fcb2edc5f247e18cea38aa3efc085117d1f061e988c7154e15bc56647bf891e100a198c33101ce101a261c45b02d6130a356c6ad0b42155440489eb14e233aa20bc6e9082d1ede3e080dc8f0b018c00147398aba19dc408880913ee20645de86a71a2e33bc39c458d8b1a1502365c62b1c6119fe1a785190a3602442ee467d8a0a320427684b086eb19f433f83748d87159c60f44d387ca134a2f8cd270031175634a87848a4f1ba43df41cf8a42149c11d81ce8a1f03ec69380931679020e04188e511ee110c43a433f8cde196c248862b0f020d5419f8971139a143c204433f801613e413d833e8b171244095ca0d0baa102a041c08311d604ac43a858b11ee1104217849111da17be1f28a0c8b17020c475812b10ea23dc220842f09220a244768aa719b60f9433a8329080a196c13d84ff0d761af431785da849f074c27e856d049d13ce17889b287bf0f4c26f41cb8be2) (ReplayFast.packedGroup 6 0x20a1e6c2530ae502260be82b1163e1cd43c3864101110e7627f87ec872712dc2714379909a020a0fbc1f7010508861108082832b06540414369926a22741608b8086cb18ac56485eb13410d6619887cc865b0f4c2b7863a864f170c1aa42e7890a12d443542d386b2020a14ec5930ba230cc30c4239878a0ed43dc41fb9122057e039887882b7097c66841358b4a2ee2039c035014e21cc09a888f0df6099c0ad818100e60ac453f407382b621cc07188950d1221dc16482f100e6020c5c68ba5006a2e0c112874311bd01ce16480350302029c09a888f00e610cc445888505ce10d427c857e82b7038c44a803510e200245c1413581c62254373815b10e204d404185cb03f504d601a818104b60aec09a415b8d120b541c9413581c6225401a8a7f0ace15444ef832710fd00d60af8891048227d444a8365111e0b4c041866f026a056c44386630dbe12d411c83f3006a21cc00f888a847322445cf8884826b0b6c1b2888f05a6020c196887904c62244156824113ea0c0c3c58a2f026a2214248860b0ee2221c3318e18826b0d9444782d30106057c196887904c6224415683030f1628bc12089f5112a108c44384b70db604d435b82390c160a7209ac241112a12dc0af832d13ea1ad42c08134865b057c12089f5112a224435c86bb0f0208e444285810cde1b6c25b8423110d0b4e0af824113ea22540fd82d30b8208e435d415f8c560cb209ac87901c6225427184df016e0e7474786af0ca611840af8135031d0d960e0832d912a09060718878838318bc34481c1065a08e42dc85fb0f4e18cc73f84d70482025417c86e0865b0cb42e485b91d1e12d41b2862f09bd0d962e485b91d1e12d4344862f0c4a19bc36d432d8c5e2a2a0e0c62f03820cb42dc8a8a865b19bc317868903820cb436d862115150cb631781c1096a3a3c2e48a8a8383224424886c1110a2254315843710fe0f4c5cf857b082e08e208dc4b70f6e056a036c695054e2b4408d884b0ae6025403681c08473121411c428d82e61cd2088c5c5022108e624a8e8e814f197432f86610cc6225444380a7111e15a411c88930dce1fd4193887f051a22141f286831d1e172447443278ad21b9c3fa86890ada215435885c91d1d0a3632f88950d121984331888708620cb211cc239110a19843318887014e223c32f88950ad20c9c14680b2866b2dc404143278cc2197c44a8663110e029c4478655065a2e0c11cc0a7111e198c443865f112a198411c8655064e0cb637484b70f610c9e3308663110e029c447869d0cbe2254004823909fa15fc49f83e50ce205e441280f706620de211cc6610cbe2254053888f0ad2198c443823910fe0a362b688688473197c44a8663110e0f9432e86610d06347474780a7111e08e421e86e9114908e632f88950cc608e444340a78cc6221c32f8895008a21fc0538239887a12da0dfc1bf0105029e053804510fe198c443865f112a198411c88930d120a3211cc65f112a08e443c86e3014e198c44386610cba0c9c196888500120f944388d1d0d063a3c43982671682123c05b432d808a02ca193c65f112a029c022887f0cc6221c33086d3051b1e0c06c4239808a21fc3078663110e197c44a86610cba08e437286e11016195c34486911d1e0a3421b8885091e37d449d8cdb0fe60cd42ba428d8c1e319a11cc04510fe10f432f88950cc2180c30380a7008a21fc33188870cba08e429a828f0822179c14686d10cb50a3636f80b70d263a3c24780d88473197c44a804510fe198c443826d01b310dc44240a78cc6221c32f88950cc2197432a8659014e036437285310829036632e8663110e029c32c82850831029e33188870cbe225425b8045127d016607b841a808b198c443865f112a198432e834b008a002c22881d501b2195432c84f50a6614b411c84c1097a02540068059065a029a11cc88d051a1b9206cc6610cc6221c11c87ab0cba197c44a80450016114406c8b8303aa0d2c3f7828d0bce1b9402c83d50a5e0da211cc0d90cc2197c44a8663110e12dc3c18b8283e3070c2b58b0c81b31984022800b08a2075432f88950cc6221c1a586570d221a4c006832d01b2130404a8059079a0d8a06cc65d0cc2198c1938886814f0f341b240458cba198432f88950cc6221c439834b03e220d440188990e92074c2a088790ad6178c133888b0826020c0538619008a1fda053c803036e22642c985a111261a2454c82d30d7a1e0c322404583e21974330865f112a198c4438873106a200c43c834b03a622642a085e30e9215ac4458413010606dc0d281f910ee099c31f8a711032036411c8045014e02c426588931a3a1c4a265c2b31c150366445831d01b2141444985930d120b4c35e878319c108e632f88950cc2197433188870696074c2a086070e960d8c11c885f0bce0f3468e8e8e84730d2c37186d904721eac5c144138942104a228c4cb08a2200a265c6610cc620d444344518cbe225433188870cc219741a584510a82195432c84cb0dca12dc1988b82899719743308663110e0d2c32f88950e961b8c2658e8f050a27e2228c4510cba198432f88950cc6221c1a5874b0a56181c26886e30db2132c5748e8e899701643308663110e0d2c26544d18cba0a3c2f380591a3a3a3c265c3cd065a0d8a228c65d0cc2197c44a8663110e0d2c3a5853d0a76)) (q (ReplayFast.packedGroup 6 0x15ec03a88ae829f225c44e88b511662b644078727101229c4408875b074222a4419856304ce0ffc1628225058614f439f81a70fa6079405e814f0c8a0ddc457414f874222a445983ff113a0b0c29e82c504ce22d456c881113ee22dc0a7830305b6398c6fd82190e950dde2b185a10c3e30d46ca87791df2369a161c22504fa037c16b889903f22a020a7c8b307fe0a4444e8267116a158c1d088b705861df43b683770dd63744297814f17b21f7a1bbc8b70d1e0e844548225058a22d456c880f0e4e20444fb874b0f9a164c29788a70c3e1864223837708420c2416d8d3b0bbe212a1bbc3a11152227c2f485ed06ee0f0440a442190661be443843ff913622741b8869b116e099c45a856315b2203c393881113ee201c51a83a107fe0c240b984a30c3e0efc210865f0d0e1b2425484cf0dd61382251c593113a22d456c889b06e21a6c45b82ad100e28d421086870956128c45144ab916a197c36484a9074222a43d588ab09560a244764421913a099c45a8ad9102227dc44d83710d360ab41d088a9102a333443843ff916a0ab41d088a905c22b5440a437184ce22d42b18ad9101e1c9c4048a7110221d6c4fb83a1115220cc1ff8303157e0b8416f887118ee31c437c86ab010e0ebc3b9874d0fe21ecc5e28053009e228c2108685096222bc1b88579064a19f220ec89f116a2b641fd88b91012206459a8593102227dc55f877b0ad222bc68b85d706060994379841d0dd20be437183d90fe91bce45a8ad91012206434086a3166a0e5c40889f703c233c463e45d7913e22d456c83fb1172202440c86810d462cd41cb881113ee2afc41982db05be107422bccf119da16ba174c25b116a280c56c42d781be039c01f857e831320444fb8efb04b6158c3af415387ca19c203fc5a9057a098c16b82e915a63394185843308ae0ddc0a987450fe2062403f84b11ab9107637485690ece10743708693114e12ec22884e7879e1fd21f6c3ed0de50e8644e806310e10de615e805685fb07e43e9420b841609fe56c88b48417202440c846306fa374c24782fd09360e843518379041609fa1bcc8650efd0bf640889f70dda227213fc69b113502b621a88fb0d720de413f80ad0d9a21e421a88fb0d720de413f80ad0d9a07d213fc43511f61ae4345868d04fe126c15142d385fa0b4c0c2893485a7275c17e82d312690eee0d785ad05821eea169c06302fa0eec4d0888d117106e60dc82d28777018c0be83bb13410bf64eb844105f90c9e06f864085fb236c4eb82fd13b201f4273881113ee221c49a42fd89ce22c445c87a113ae236c4ad886d0c5e27d435982fd064e0d543c08919138a164c2e485b9055a24d40d78991088e0f9c41887dd0bad20c612d806593ee1d1c180825d042a084416f82dd076201940f6843889cf1e8427389d90c5e1f8e4fa873991f61e02273c93511b6275c03e881113ee22c445c82bf0616095c6388809103233bc08582db0f42183c21789570fc626bc42884e707ca271468b87391792246416285771062336c50684af0d32177a39cc2bf12b621b439c847b18e922c63d089d7092622360728825085e26ba443c2bd1d9521461e9856f065e3ba4463885115c626441a485c5018d1e964498063133d154e2a98cd2899721fc0318960827709d43d2813b021e12fc265487d858a23f2437c1bf0862146a406c80d132d21ae42384088e870f9c1fe874290d3039c0de828090cb06f40db831890bf195c16282250f4e0c62423c73f108e0a0205fc267017d21362978dd08ea709f40de81b706321d4a423c1bd0631203646e892a9017123c4914055990a015444e469b856635221d2c1b7141d0e8e32b8403141a0e1434d83a3074a0b140fc822881070e8c1d3840280db01b40414245848a020a1d4c8f10105082e1d480828407082c101450f8416143a2c3c20b0b0d0e0610583808cff082c33f458d8b1a020a3fbcde50105051e0a380828feb257c04147ed90ca020a3edcd6d01051f3679c80828f6f3a7404141438286020a0a7c14f01050896112808280e301c404147a79422020a0b1c20b02c51e965c780828f0f22c4041477b90de020a3b0c8d301051d2e62380828c1b183404147498416282209ec20b02791d0e3ed8082873b0e74041409b8416026a0ffc1ff01051cfe54b8082819b082c06643f987f2020a226c44d0105131e263808284eb09d4041472d9b0a020a069c20b01a51c4e63080828df7232404146d392b2020a341cf6b010519165e680828c832c9404142cf859e020a319cd990105184e6d280828bbf2e9404145dd841621f22edcbaf0105174e55a80828ba3082c65945cd970e020a2e5c20b17ed17061058c328b7f211c04145bb9446020a2dac8c3010515ee1058ba2897f12fc0414577971a020a29ecb3f010514ee39f80828a6b2a64041406f80de020a137c26f010507f60fe80828a63082c2ee421f843e020a297c5c1010514ae2df80828a3f082c2ef42198432020a26ec20b0bb507e60fc8082838b082c0e24077841601da102c20b0409081e105820689af285c04142298452020a268c5d30105088e11180828997278c04142d984160b62260c5bb010511462e68082886b172c04144318ba2020a166c2cd01050b161628082836f06dc04141bd837a020a168c2d10105106e336880c882f1ed433b4411953e) (q (ReplayFast.packedGroup 6 0x46c45785930b5a0d0c45b40f3916a22ac215842708960dbc223846300ea22d408d88af003613b42a3889d0742227c41980f31166169456c8d2d05de20240d9848114e21f14760850481e701d400d88b5023622bc2a38661113a1ba40aa88b7057a03ca0aaca8b0b7211a203ac8b5023622bc00d8661113a0e84454889f15b2201c4088809141628d44fb8819030e01d445b8155055a0b1468b889b166a1a042c985a10b561a8c459846308de1124223864b11721ba4337815d02e60c1425382db04aa2e2c45383cf0c6e178c4758345067e21c20aec6e9116a0e4c2a781c51155055603a88b7030e21c411f86c10cf6225c16181551136057416d8577074222a410586990906177c506420b874222a4453820b080a283413e83a30f4d05761d088a902aa226c11282c3112e22d444e8075116e2b644038a3510e208fc00d867b1a7e046c45782190b56166c40889f70cc2227c419815d0d9212a425688ab0cea10645eb828505fa2c020aac897116a227403a88b715b2201c51a8871047e006c33d8d3f023622bc10c85ab0b36202440c881113ee198444f88330d360b840aa8b8085870e8445488b510e20f94161423f917201d445b811b115e08642cd85a1116a22740c38ad9102227dc4038a0b074222a400d8833112e0bfc44d823f18e22f2455f85f511d60d1419fc26d05850bfe51982cd87ce217a13cc41105ad08661d088a9116a227403a88b715b2202440c811b115e006c6968b35034e226c29e82d703f208641d088a9116a01d445b811b115e006c56c8809103221c4276854714e2141418e867b0d3e118c66d82c280eb061c45a889d15b2201c51a801b074222a434e8c15102a09e421a88b300ea11ac44d42798d3a061c1d088a9182a205437588b5113a2b644038a3500361d2c35f889b0c5e11ac45942458cae1d0a10cc85d1171061e56a88b480eb0e8416680750d1e1c3c1d088a9101229c445a811b115e006c276854717b2091208dc8b50236086421888b7074222a4268852b114e0f9c2c98187113a0b5c56c880910322cd444d8699058a0ea4715421982360e8445488b504f206fc28d821910e10a86567867b0d8e2594224852884f3061c44e83a1115213e416b4187823622741d088a9116a2b644048819037e191444d828110e21dbc59a8593030e146c10cc32f0886228a0c3c8b502360e8445481bf0c8a226c140876f15b2202440c82ad0d021a8c2318aa480db15dc34a866f0a76177c15384f300da032457f411b916a2b5444e8187116e0af445a801b0742227c4198ad905de22cc10c880910320e8445488b905421ba413c826d048e0f4c08d87c085df19842a582e984c6016a150c3a11152195432b86790d261a4435086a31c72229c2c984630a36102414fc1c305fd08664048819100e28d444e8187116e0af445a83a11152006c330889f1a822e0438188b308c611245a882e1113609e4582821884f322d41d088a911561ebc0e2c42b1145061e44e801b074222d400086eb030e22cc2a58263038a22e42f58ad9100e203c51a872708d618644a3889a84330f9433a88251c560b5a0e2c01b00020e8445481350d9616f445383e7118e000419f41358c560d5203ac2cd07421f7c42685108037225c10c81c509fa004c00d88b515b2202440c83a11152227403a813504f222dc34787830bfa291c40d8e0115f617e43118dd302ad09e630788b515b2202440c881113ee0e8444f8833057a3bec68182db10e21bb463885d511721c0c1b78086826b226c2bd813505d222dc1708b35117216b40e989b9115d08660e284fd003622d456c8807146a0e84454889d036e225c43881d3073a06940fc889b04f222dc3b78dd3086a02b461e86bd0c5e22e433c843f05c212ac45141c5803608640e283a111520a7c056862f116a2b644038a35086a305444e889b0dce22e41708687095610f4451429f886a1a743c38dd30e95086644b88b7038a006c44e821904f3226c11f841c843321c41d088a905ae1e1c11287d3043209e445386991096174a13cc3a1115222d456c88110eb609e42ce85d284f30e8445482c5108e228429e81a70bfa22d40648119051e260425f81c7012a16d436183d10542228c523856d0a6618d210cc3a1115208943e982c5108e0bbc14284bf14d20a7c42585b5114d021e4048819100e28d433d865f05c62e041728701010e11243f885f30d8907161d088a9113a0b5c45a8ad91012206453888110eb6225c12d8075038a22dc15e828110e2069c7a788a30d0a22bc2ae8136838b0e8445482d70502069c44b88b504b60e8445482d715b220443ad88711e9e228c0a7c4410b1504d644d857b05d20b6c1708845117101d600d889d055a0ba416d80750592211444d82e1117101d644e801b055a0ba443882db04f222d456c8809103220444fb88b705b21bb42ea88b9159e34e42c98849115d006e1d088a9113a22cc0a7821911360dc445b82c90d1e01d416b8281074222a444b801b038a0c640e5401b84c622d42b18ad910221d6c0d381df101e1c9c4048a710742006c0e188af1ede16946f38135003e2ed46438c350e9e143203ac89d1166053c03a8371916a2b641d0889f1066062444b4075916e2274459814f10e222d403a82c3885e22aa10cc2af06e2225a03ac4fd074222a430483e50f0628c400089f51136) (ReplayFast.packedGroup 6 0x82e21d803484070a241aa41f392561e144cb41d19c7623142ad88d08393151c2a888d0826b072409a84950685073e45f8063119504d60e781350545073e0e484850685072609a86890c5e17240e781c9124612d40e841cf8b92170c09a81f304e618bc20781cf008507ce09a82e704e5074605b866f0d5d073e03180348393121424a89228383132c48f41358d1216e409a85fb0c5e010c0e48425038107261f9862f0d12106c0e2c889124d06ce12d85c1125d06864358281063a069c391419781ca00420aec87300ef110446b400991ae002445f4049901220646778d0314e216b40ae81370d4211ec0d986430f261412004c0ad00ee22f416488d9058a002402488cb055a20dc4608873088205f40d081c5102220244fb88190216034c1858d0319de235413081dd05b605e433081970f9e01120e2cad70cee10bc0d5c045152609b446641a1919620dc4608543005e2344342832f118e00ac177834911aa2a9c571848f0b29065e38085b114ed01ee1f28d6880ef01ec29f8049119601dc46c8491032e23ec00482ad07ca21cc221817d118a21844ed804511a20b840178734832f197c330866313ea1dc446640778092232c03d80770cbe198c02288cd04da2a4c056c8c5088621ca03dc44110e501de1488009024e1a7416c807b119a09ec03b40ab865e231c0dc40778012012446582ad104a118c247848301e6165440e8a2f0cee150c03b88c50f9215842ad84f511aa22ec468407787ca23041a98d6911a21c742a3817911a9002602488cb055a00443a88f6305aa039446c88bf0d0200244668663084e10ac24988c51bae23442d6802f13d5002600888bf1ec60b5446c86810092232c07282ad07ca0024022865f05c23ccc364840508c6124c35184cd1429002602488cb00120042024c8bf00c621ca017c5030aaa156c2a388d5118a0f4c2fe802f11b202ac02286e90092244403b88bd04aa17dc41189f70dd2236415e830b19ca05cc16d8b8b0a3e0e9c27440ab8a8e155446a855b118a140c47281790a7d01ee2178872805f155446a855b0a8e150c281862f005d01de1e9852680e70724022402f917e231446b802f05aa01cc031807b01ca127c4138a42805f22fc46280ad032e195c34586cd0d1a01ec2ca84af0b92126c1e58cb7081218ec01780ab00ed065e45f85fd032e01ec0d085b90b920c4c24483e70e79068605686b90d6e0b2424d84890b2a13d452888530342080a0cbc5fd118a0fcc3c28f51008a0f4c35887b1093a172425a83128313124c008415596be29fc04e88108287097c2d48154808b236c4eb814313b2220440889f7008a24d444a82d31b6a274a022c01113ae236c0a189d9110201144ad886d112a0b4c4e9893500c626840c4872c8287050c4eb889505a6011449a8bd900c626842488957085e2a9c4d7414393ae22540228001126a018c4d0844106aa173c2de8957118e09ca022c89513ae254c49a89c50dfe236c4eb889505a6274c02289d7112a0b4c4e988db04ce0fcc2ae886d028627643e585a11022202440789f70eb629c440c87271b6a2cd400889190c663a541128099034e02f41bb81e48287275c44a82d311b6157447d814317b2124414486bd0f9a164c297899107ce0fc4506831d149634140c3c4ed0ee9056e65c8b608207097c397878d0e4e1e2c3ab878914e21d9439d82bb00c606bc2ac85a5176a315c1ca850d052e056c108825d064a08ec0cb857d0f2a0f843c9875d075e0344233810303e505562b28b60808b06bc2ae85a504be01142508d2d13421fe42fe8619023619dc3e5866313ea26bc3b883e512f23932022c25f0b4a06bc2ae84a11a5a1fe430c811b0cee10ec0228956823716940d7881110121d6c5388297190e0f8c61a831f03a103ce15c8a7c80eb0ae44f6401b87d2001a008c89d023622bc00888b900ea22d413f8809103234e445b81870036151c4078727185222cc31780f3100e28d433083a11152055436486790d0e1e04164889a82ab006c00888b9030e05540b9889d023622bc03a88b504fe202440c8d39116e151c4078727185222cc31783a10dd612a427140f3913a046c4578011117201d413f8809103234e445b82e111360e840c386eb14e203cc00d4155913a22d40aa84a7002222e444e83a1023622bc03a827f1012206469c88b7030e1bac538801b0af603ce0ab859301e505561d0889d023622bc00888b900ea22d413f8809103234e445b81870dd629c400d85470cc20834131873511660b8431789ff1135004645a8ad5002201d408d88af003622741d0827f101229c440c815d116e1bac0aa415d857a0f6a0aac15501e73d8444b401188c603cc0aa81c508c601d445a811b115e006c27685470cc222741d088a9113e09fc4038809141629c440c8f610a0e141400881ab063a0e440ae8cdb08fa0d4c45587c51dae073a0e2c075116a046c457801b09da151c44e83a1113e10f413f880914e220642838505036605761c883250f261e643e2847f057a340a0aac075023622bc2d2815d116503ce0aa88b3038a22dc34483a11152006c45a844708c603cc1f2866d0cb6082c21e88a30433186c506420b84da218412341c5913a006c45a80750742227c41982ee82ab112c223846300ea006c45a811b115e151c44e815d02aa22dc15e8cf682ab1b9c0aa415d80ea))))) (q (q (q (ReplayFast.packedGroup 6 0x38c465899f12120b8432f86c1008600dc0028791043900164cf890905c2197c360804305620abc008826b0c1e099c5ec825f0b1a00144cb8173143509ae4cf8c4b008508761818c4904ce2b22051c90905c21a1c32f82b30c2a1a8c23180a3132e232c2ae828d04e1028e34e80e30086242434382b30c2a1a8c36086ef0c1e1324170865f127a213c28182a1105a20ac4fb8a2f17920c0c1828677120a09540518e6f0a8609ac1e9822d0c6a0edc45d41958b26185459a413b9a62010c37480450cbe04d44cf867b0276164c31186290b8e1fb44cb8003032a207451786771cde08342a384b313c10656350869f057e118c0ca413b9a62010c374804501c634c402186e9008a25cc7378d31026a267c02186e9008a19ec4048819043a265c001813b00220afc17386a282770b140a38487092e04ec13942e7808a202440c881113ee24f44278463028e115210ec2c50cbe19ec4048819100e28d449e8d310a060a642b78ab9037e145c26386a30b9a087432a82a1066620f416d8a3e85a71ba402242c3918e0cbc1e9856f1dd22b8c18b83f50cb20a1214bc8cd02f2073a136c4b70089015e49882bd00a63d2c02b8754849f211c202414d829a0042126c88b0ab2223a0edc4f9037629e20d4c1a90f0504f64b6855f138102d64b68565139d00de05a8037126102d601b85430ace15442b180b503b604f2101c2ed03de27420edc34f125e247c1978729056a2b8c13e892300f620a4463413d816a158c2a88567006e150c09e891e82bf12cc270413d924a24bc09e88550f3504f6497892508660d3c15a8923117624940228135126604f4243887900fa201c51a81db058e057a0edc271068e17fc0ea85fd0a71057e33d834f0cbe1a6408b82a91af2174416d85fd16de14e209ec13512660d3c45d801108f20da440e8a2f00fa21e205ac55d006e24aa043c24f07ca20d41ac4039891a004201bc045005a159c2a8855d0ac600dc01c89671292011401680b5138609340ed8203137e01140f9802d04da057c15e867b1292216c0168811101227dc40c8efb027a1a845c0888b072e31c4043426d859a1e1c3df424d808a00b44e18427008a07cc1f389490bfa00b424189ef1c86080e48786f51115076e213802c816b26fc0168427026902261f3868d148d00e6022802d0ac615442b38543069e02d4044803912d627441eb84450a4900e602280b5011200b42a8834f00720d44197872903e207bc0dd831905ae291c0b0c453081100e62a8856712de210401c8a6e816b01140448045005a15441a785fd006e10342b385430d0a384c49b834d13ce0fd470b83e71c8602d20afc07d01c504e623184931702023615f8010806f011401685630aba15442b38543006e258c4d489a5069e02344d688ef0e6e0cbc56087610b26096c09c8ae30b8a3904463824913ba122c0084139865e0ad41f38ae31c810236022802d0aa2157401b89a50ac6159c09c8962806f011401685510bfa158c2ae85670a86023434e80370002057c70986f7108229bc0cd83ed141d057e01685510ac604e64b4813900c6057a01bc5fd008a07cc4b389bf07ca04d433887ab049e134c41a80f910ae0fc401b837e811b011401685510ac615742b3808d03e6259c4df817901cb1104445408d808a00b42a8854301120234061c34b00550236022808907ca00b42a8834f0bfa159c2a18e13126e25bc523808d016b240c1fd807d03b502366fc83f50d32385a044c02d001e04e201cc03900020d3c0dd8319148d020648f84411cde023404084831c2e253c1f28089008a19b41368691048e13d432d4089888239bc044896f011a118c2498011057e2e0440e8a2f05850236040894f1cde110404680b5008a09b475582470ee102d6737894f049a00441f28403010222b433a808d1c561d8c48180b511ce204205ac6c101120a5c4b7408d929e17bc73740898102253c73783e50882124445688251bea100c00086750fc239dc18384b31a3502064a78e6f07ca11041bd848f050a259c48f80890ffa02344b7820312d639544128df50806030c1cc830709be18ac022867515ae2884408824713ee27244818c13010218cc008408d9cde253c220848f049a253c73783e5123e02242208285091e02341368247141a1dc4201839909be1ba436885750fe5023648f8011057e253c73783e501121ff4220828512ce123c022865f0cf609844b583cf09c205840c780e508a202a405a808d091e0df41f28a0d0822209413d84d681cb39bc4a783e508820a144b3891f02fa0b4a044c441129e12dc022865f095239bc1f28285091e0dec044896f040639540418677100e28d4771815712050226220894f096e011432f8e6f07ca0a144b3848f06f619ec041882501ca004415f826112d60f941428967091e2094072801102fa0224169c1b511890226247882501ca00441f284031bea283425b80450cf61a7425c828512ce0df425f81b708220e8c38989030ee2079c170854701110b0e360829780fa2312142c48f15e509fe26f83c9070a20f2130c5550c59097e24c849304bb1e94499423f8c1e0c8c6c6420d88761c8209ac1350c5e01141918035041a10ec021420d8c5e080c242868d0d7609ec53642038c5e04d40228357041a0c8c24886bf040609ec412894e847710ec120420d826a011431780430646) (ReplayFast.packedGroup 6 0x12920a4c127031d01e609380788243049c0904123824e048a08fc127023d00460a48010828b0514008414b82960042168c2d10021062e0c58010831b063400842f98932004217bc49700210bd6243801080df01bc008406b80d60042070c0e100210bce24f801081b7036c0084117822e0042087c10f0021045608a80108227044c00842f18d821312022c6e500890bb636d804485cf1b7c02242e38dba011216ec6e100890b5625d8044858f180c02242b58c0a0112150c2f300890a7617a804485330bdc022428d85f20112143c4bd008909ae303804484d31804022425f8bf6011212cc5690089092e36c804484931b9c02242398cd60112118c693008908be3488044844f19b4022421d8cde0112107c6950089007615f801c839b0734016420d857e0922069c2bb01a508261f98380840719a42a9402f8aba00ba06ac66101a907c61a781f084031a3c359404b8122012a0f1c503040504f671d813c8103110c04041e18f0a000a007c00f000506660018924811b118c249808d0d4d065623b88a082f70d3c342876a82c70c8411c4157891e09ca0a8c4b5008903e633a80f9097210620a3c4590f5504ee6a08263147904b62418272820313442958272818f31c438382670b1e15646618c57021102d624d87cc814718ac02240a18332077a01bc0370a86028c06380b5138e19ac41c834d07ca02843498a46814301c45dd88cf0d22028205ac259016a3a5a063c6510caa19641a784f912e235a44e340b58d262a14787866f0fd5028e01b8543139e02d42a6872903b60d3c33581f106a23c3c0df83190c2222843d68e5d0a6101c61be83f48047098c18182dd0e5e372c0f085af0b32008a036c79700890016330855104b629fa001c99d170601c44ce80a3000a000c022893d109e010c374862b1a62267c17787f7058a0bc403640718006011402186e90c56267c4848681000a0a644ce80a31a62152c330893d109e33dc33b85970b4e204440489f7103201c400887d70e2209a4378823080e3001414c899d12121a0405186611a62152c33b880910321a8c2318cf70b26213c49e82ef037e0b4432088cb17b601c413840a3814600141a78003008a19ac06381f1110a04b43398e49020104b6390899c82370b1c008405b84b6158c02d410183a6204a063c20912c1030616a8010814700141a7899d0006011400086910d26010c41e80a318ce0ad411340a38006011434a80430da226740028001133e1a44349883d12120d3c33586e91a6208244b0856b018e0cac29c859309a214640e38b3502c6069c411875b1d4a232a011c30b02f633b455f820f0b5e1c540f68022800b26740018045000a34c40218b830dd100164658005132e16942aa8003008a104c0d78d2d02362d7c31e863f1106010c4cf8b830c550016002888480d333bc68b8d7700d1009e59a82b30b56166c55f81e108ad00164ce8005133e000c0228043088218aa002c9970006011434e8043000a34c41178c670aaa028c484868105662cd41308667103a207c32e863f088639bc10687d90e4e141c282834b096e1fbc01384150cae24b42f380970d9e0e7c30f40a38d3a010c6338003008a1a5416280a3054a04046bc80c10b7d0406698855500220afc0be88cb04ce03a60ba8a7f0f12206470540c1892e051a051c00300fb0bc402240058086000c02284410dd1000e360802d00061a7402184c90dde183c03e813b000a0654484407d800600b419b802d00060a64071867b0d3a197c360893d109e010c37788cb00fa00dc408880905c627ac4fb88190b261a8c2318397000a3b2c2d98c2102e600440a88908800b000c34e802d0d82010c377860f099204ec05140039196267c00289090d1e00b432f86c1006e03044cb8677101e1c9c02182c902ae080449080850006187c30e85930bc60d9435e892903fa1642001c99f000a242401686c1006e03044cb80030cbe19dc4088741101229c4407872702ae1a3c164820112420214074875b18ae24f44278101034e06f40db8f4f03ca026402880bd0d9e0f1427885088203267c0028909005a1b0401b80c1132e000c32f867710221d044048a71101e1c9c0ab868f05920804490808501d21d6c38589f70502033c3ed801102fa286c66e82db05ca28dc0f180ff041a071c0758f4881d30b24016865f0b46187c1c5838f01d2069c14080cf0fb600440be8a1b020204b2100c02d018211040014157933e010c01680c10006099c62540e987120e3428640c1933e00b400289090d82010c164821d17b2097c100815708e2173c41e80e9018235e404c84f9006a083414383eb1c8503a64cf800512120b2402186c1043a2f6412f820108e2055c2e7883d04d634c401b868f002203a473182a905b61174784878d0e4e0a741b281ca81d3267c00289090592097c12580e91b020262074c25f01d2092e4cf80051212010c01686c1043a2f6412f826b00220aec164820108e2055c2e7883d1a6200dc0058205006a0bec12581751a7608343c6845b11c61c9c1b2829c84030b24494848509320fbc1008813038629ca135c2c90df61fdc494848503fa0fba12fc0430d8208745ec899f000a2424164825f0df61914306892884bf267c0028909008600b4360821d17b20b2434785dd0eee1af426c803517ae083210ec99f0f8604d2002c02d0522)) (q (ReplayFast.packedGroup 6 0x86644581f7134a053c15f88d1138220340798823103a02044fb8a2f02ea341404389be83ef10bc4e0407385a6083c12c82390f0e01cc1718e8d053a07da087c20f053a043a071c20f0542038a0a7c80d029e270c00b88fb05ae091444589f5016a270410e865b09fe3a3466784410145053e4e189c10a6a222c4068443029e259a0a5c1971019045608a814a821f155c08782a683ef0cd404a41f387ca0862006c00d0bb1077e4ea833d139d056e131815b1c0d072612c82e2830714dc1b7834c81c707dc15240d58556022c09040a18102090200bc017005a0204071408585e6065c4124017802e00b432f808501aa04d40508f1f0cee155446a40a183c20a2405088ed0b26124409a802d010a038c408880913ee29c40c181df049e0b5c1228403063a292c0e48b1883bf05f40698ee711a9060e0cb81d10502102c0178dc482bf13bc28540d98ee2060c0a940d581aa038a042c0e301aa0364407872711a2028407181e1005a04d4248828911da2ec44df859304ce18642f58084821b10bc4d240d981c600b422088d1005a197c09a8bb10ced0286071802d0cbe078415682c911f60304004817d1dce1e2c5178f1f121e0b8434380d5026a124414489bf021a021621787711349005e050896f005a197c00b8677101229c440889f711b2270c0f0889301aa02144e881df07a626b41f2817909da078c0be8c131dce245c76480d916ae14ec07c811d012a12fc30982a9015202c416b8af902be1e9a058c281080e069c05841e3832e0624412408587e600b4042826703a205f46098309122e0b6c0e041df805a10bc44941d1832e0b440c4824e8383036416282250ba6177c2bb880511be212c3f340d98cae347c2478ada81af177c16b40d5888200b2058c31d01a902860168353008702044494017867200b2006c1350c1e164c021800d014200540f182cf138624cc0f0818911b20aec32f855d035e096c33b8d2d14fe2044404817f02ee27dc3ad8a7118d6077c61a871a802b02840068043074e164c231867b0d3e20745178ad7002a005c2db81d0802f385c2b38594802b005400680430b26118c33d869f103a28bc56b80a1074e0b0c0e485930cf61a7c40e8a2f15ae05e416180b1002e22fa058c55d134a10bc120401784e6234401784c0802b0034021859308c619ec34f881d145e2b5c05083a7033210dc2118015123e385c2db81e0802b150c1e9801503c207cc49189270a8e215200ac5b707360c5c00b8015062a0d82050c00d0086120c04dc23b0331000e0318002801b0da416983a7001a0dbc118822f0545003606c8043074e164c2318135038200344d68e41134a130449382bd0d4e20743ec88cd005e3d841c0400d83820dac1c484c10086198c09a838b001a193c02185510cc6164c23183850f45003600683d305a618e412a858309821614021859308c604d411c853905da0b8c0e3824305aa0b6c04a80b1068e0c7404d855d138624ac15e80d71df5026e2608593026a026c4e181af0141026e2608585008604d4169859308c6105c1af809a8717010c331859308c604d446c88d1117e0af4017841687130dac26080430cc604d42c984630a861e8c32783858cee0af43da404991b2234445f88c10582012433b4377843a0a64171436b874e0a8a0e0c3a70b6e0a8a006c3a7001a16dc1b582a281b3113c2298356801b00340e08043001a020406c400d808604d416983a7090600344b7898d0b0a16041b7842b13590dbe136822705d90036021836f1c76062400682c106ee0e0412383710b9625744d24381826a0e9c28f85810b0a0b4c2c9846304720bb4171826d05b6172c4d287bb0f123bec4934377826a0e9c006851f0b0216140c4804306de38ec1698463070208e417182db070a0eec3c48efb06ed0e161c2804287030e041c2c42b12cd0e060d7895c86ef10ac48f400d89060e9c2608e1700860e9c241800d002e0c5c1b8801508561fa21b7c483074e0dbc260859486df22fc09a83a70a3e0dbc46c437184da089c510436f8b0216140218593011a2074517836f06e219841de867686e30b4c11c88cd04da0bb21b7c04308562312021c3a7047e0dbc5dd85850b020c8c0218307843a0c1a1afc239060d010e09a89d506de3a6449882bd06463a5c4e083a7177616042c2823f0b26118c48a86810d4a208c4fb88d706be096c11c82e305b60c04448836502fa0624021436f86460dae229844f06d20d5a059ce6f01650da62c08623074e04d4151844f08a6120c17a804306ca08ec12e81330c4a189c2c086230c420e9c2c98463057e1a9c41189f7173e0da411381731d260b9a1b4c43701ba113c5668e1686cb2244031893082df0b4c1788073047205ba1abc2d306ad0d66118822f1d190d5e10e82ec868f0f4c2b6836a868b2e7c2b842f184721954118822f02df0c5c29b416782de059a0a9c15305e21eaa1a1c4890bc22b7a19fc92f026a24ca19bc22704da28a2008c06f00210cae31d84e5031612fa0fec56d0a29030e43c8931010210ec217856b0332030c493416983fa0e0c13a82a502d20482190c48314d90c7e0a882fa860f01f4171430580fa0c0c1fb82a4822f155c0fc87a7022e0aa2181c20f00fa011217fc3e5010622b2178c16f05e10bf607080db0ff50bee17683cd05cd0b6626087f4824f049c16c418f824e) (q (ReplayFast.packedGroup 6 0xafc020800d00ea22440be8d8d022e06bc12d89cf016e087400a854909da3bac1a480570faa1f744b68a0b13ee1d6c1e9830103ca0b6c0268363065201bc17185e304be058a037c231045e09ca00ac0410022031c00680751b1a273c05b811711221a7412c81f71036049c16b806f050207f43a480150eb1045e00880c7025a0102054c3d30152045a096cd8d139e053c1468299012a0f64087825f0496045e452812d09bd043e14c828d012a0f6408b8151021d053e6c689cf016e26ac10e8891029e097c216896d01522294173823104e502a60a881570151058e4ba89ab043a273c6c682030a4625b40e383d3051e058c06f8bff0daa0b5406e4163864209cc257848f0815053e17182dd046208bc16a8e9909ce09ca02dc21d041e01f40fb82c5059a09642ef805a80eb0afc2ac85a1112236d43c48a7110320de45978b0300ea19e40d389150a7a01f416280d6829b04d44e7413391fe20fc2d740fd88f616ac20b4041818e06640318891173e031c0cc8063001a0044020888f112200a42ae843709960f4c169822704da03740b980a70cee1e3c40482db10320b9c33c8a1e8083018c014804106c902964b789f511f61ae435d84850149010615f84790aba10dc13385a1017e105c3538a7b02fe05dc31e863f1046207464e89f70eb61f646e080410a0a08f40b140c7818e24cc4fa80a301fa06641aa8491006a04cc136837119b620ec17f40fd841624c2063c00d1262157443c81f5033203f4169892f0b42031c231879d124e09b466d831d0886247c0c387aa81fb004443c81f5033203f405b87a28153153c1e9816502920544054811704be0a8c2578451075902de136833707ca22940a682a30462120c0b384e3016e05220a6c22f04be0dba099c41f1261045e16c83350545043e1ab82dd046208bc14687f508a20a8a07ec87903ea066449780c708c61e74493826d06e2336c26f80b706b6075a066c07d0bbd031e498801110f207d40cc80c70cc2198c11d8926818f24c40068779019a16842ae80c7082e037c07382ad05721fec47e81f9041e01f415240c7801a24c42ae87790b421ccc20b809d857223f202fc2b506ed00460088873039e06240cb882503ba235a018c8d913ea031a008c00d002200c402f809d0052018c0cc818901fa04d40cb88250a8903f602f800d002200c404e802900c606640c4819703c62ce407e89d1135a198c00f40fd8182031e0518780813b096c2ae81af013a0de43c48755110e03f40f2405f90f20034018801100be0b4c05d8189018e0f4c26f826d083d031e0408878817710ec0cc405f925e10ec0cc801f03c6198c4934031859e27540088031047e0d9444881990312065c02f806f801a04f402b896c80bf153c0c5818d167202541348376806324c4008806f033222440cb8189057a00342d6825b035e017c48a811b041e00c40b9818b031a0c2c04a878905421d947a682a480bf0af42d681af0456208c40f89f7018e273a018c2bd001a16b412d81af029a0a0402f8749006208543b4803f0eca19e4340819d0f12245415282db1df501be0068063049a0272014c0351125004600682a902660a742ae83f300c600d443d882f04ba0c1c447830905a200440b9818b031a025411680e310ee0acc05386770e6a29fc40482df04ca0d02008c2d104e2083c08b810f029e12fc03783d9002202ec0a680c500520262184c063060e223c16982f505ee09cc117825f06de0d12183c3f300c600d412e85a105a20c1c4048819166a21dc0a7806f031a0c2410781170022053406280e181c20262184c06307e600d412e85a1060e202440c8b3510ee0b4417a82f7029609ca183c55d05f3029c33b413385520b4409981990312065c12742cf93ea028c155c2f9026d0aa61b2829d83a206620aac26702a904de06086ba813b0af40d7825b013a1f74411813683ef083c183414f85a2053a0c3c1870c1505d61078116829f038c0878094813b27dc04e830a829701f42bb413b89860c12086c34b06e10036006892a81cb2d3443a408788ee102a039c3c30fc900364e0800d1019016e32d82e304be13ea006c087111605f402d800d00e60aec4688ecb0f1628bc221896701ca26941f2840306520d64682877081cb10bc445405b802e197c1f98073010e0aec4a4885b11a2016c4df888b02fa11042178005134a05e4040400d81ca120c2478e8d0922270c039888b021a00341ac83f31292216c040842f134a0f9413687ab0cb60bbc2c48c6d06dd0036043888b02fa0394241848f1d1a12444e18073001a118c15d865f170204ec040842f104620744df83d3134a27dc51783e518260c2c33b890f04aa150c34b86350b122d5a086c88b085e19d44d24087911620344e0808708820622043c9c1111620340a58825021901ce4e0888b088220340e8888b1382203422080730cc6090c4d2407391162704086880d03ee243c16682c5111627040a7844102fa0afc4688675010e204440489f7103205d4085830b137e0b6c12a8577043219e433d865b0a76177c27d807284330b3435186a108c6164c2088a0c83ef222c4e08441101a07dc4d282190487197c330823b86e20d2c0404219911627040a78441101a07dc4d282bf11a208642318087102227dc0ba8c13088626fc1368c6d07be259a043cb5f088634144df808712cd) (ReplayFast.packedGroup 6 0x37cc4bc83fd108d01d64fa8df30e12097c176406580ca1f7201cc0c113ea008409b86b900720bcc6908d3080db08e40e4406785ae0a02028c8fb016a0bcc0cb886b0d7a0a04297821f074a0454139404f83f60062012c0db01c1008612489ce803300440ae8019004a0082013c58f14021e24028804f0eca29c410a850d072a1c5c0334025802211044ea4019804200440068027004a006412d85ad0419006603181990022110423a8185001a0afc05f886712aa273c00c89151686208c4fb8c710de22afc21f896d00ea01b42a1854904b21fcc04b844112da11d40318093007e10a4699833080eb0ec438a8b4310461d0415f84750b3616ac2d78107026232f45b2406d830a11d415f8b4310461d0409789f7157e11044338c710de20dcc40e87d912aa30d462d8b43103a1f6461a882313ee1bc415f8c71102e1a04220847510ce2554283806d0c8e18fc32481050535006610e820f058a038c11282cd00fa052c32d85df054e0c6c27d884b0192046412c8e990b76006425f809507a214b431a40258042009c008844100220614031800d00ea323412d81af0b5a0af437684db0c86328c4aa878908e61d945388375042a0a4c3cc8025064901d60318199032e003400882d1108e0a040d386830106245448e8075027a15242af80990b56024c231824e81331a04159886712aa061457e8b350172095c132881d05be1f641da809908c611cc232840907720c740af4099923a273c0498097870e01bc043c1a9046d01d6159800d0022247434180bd034e211c433895500da166c2d5808712da024c2318465081210e418e832900de01d428487dd13ee2f2455f8c710761024e34082b310ce06143518823104227dc3e88bc9157e31c41da87b9078e135421484a917ae26aa043c3530ea501b634082b3030a2bf459a80b904ae0994411881d05be0dcc3ad87d9186a141c37e84ed0e36117a013c14100210086439889310f201b4008800d10f620bc448855d014e19dc408880913ee1d0440c837900420b440cb873f050206f404c8083004e21da041c20f00fa044c2e94069881219340a2402188ea060415f8f2519de1c941858ced1aee095c2d7815916ca04c4010806880eb13ac27682390cb501b60cc8f470021016e107811b0549015e0418cae80ab06240cb8404809309b4113820f077e0f5430b85e300da0112018c2a704da349a00ac2fd00aa05d447e4011802a004446c89f50146015c0048780802300c400a88bf0022003402b804905a6235c02d88d48093015c1f9800d00621a7400a88bf0022235c017805b11aa02dc46686630856012202dc02f07e60aec41b88c105d2382c41189f701a621ca02bc0150083073c4394031802a21cc0e780090062005445f8873039e00440be88d7001a0afc02b82d311aa2164020855500121ab413084170e6a0c7433c868108c60b6c43580d71179015e00a88d7117e004415f8873039e003402b88d5016e077202bc60f00ea22f434082610083198c0d58080802b004400680c700820fcc00a802902fa016c04982bb00ae021c00683f3005205f415d8057012e27d409a849106aa161c04f83e505fe07cc5ab409f885e26a204bc02913a202dc2a24093801a016c2ae80150052031c0208011012e028c16989d1012601f40e0844312dd025e006805b0aba005401480c7008200443f1809713a202dc4d6809f04be10ac05480a4813f00540208011018e00343f1802900b6157404b89d1043a043a04bc7e30c1e01d4049c26702fa245c1588a7f085e0204330810d1359021e05182d313a1016e00880c7002a00a40be8041001a0fcc06582bb00b6032c01489d5029a080448a89f506aa124410e83f3001a183c04380970b0227cc17d84dd01260944129826d151e0a3c6a280fa812f219c4aa836f012e26aa043c60f13ea0d542c38201122a1244433895507e600343b889ab012e160426e8a8f085a25b413f808705aa092c47940978b4a156415d825b035e08740be837705c60b6c1468301198a02543c4878b012e1d94538875704220e5428681ad03d607a40f683e1013e0c4407880d10e3d032e4ea89f501461ce202dcd8d00af16942ac825b035e3734185805100a6013c084878c802b031c0208011001a005402b805b05a6223c065821d02fa06d443189510aba0afc33b8a7f0e6a202412b826505b629c408b8913041e0b1411282cd0aee174c2ef803f1096196c4c282d703fe13ac24787bd0811016e00880c7001a00542ae805b036a0de40be880905f1016e00880c70082005402b821d00b603a40a4866104b2043e087812c8293031c020800d00220afc00a855d00ae016c0be80e9043a1cd416d812d04be02a4040412d8082031c00882e305ba01bc16a848f06da0cd40a440e982fa00342ae895110c601d448980e904ae099406581178d020afc33b80fd0e6a27ac40482df0b36206467785ae81d305f4006855d057e29fc065c42f048626a203ac21d041e01f40fb82c5044a0b342e9857701c6177c01f865b019215cc299801880b700342ae82bf10f620bc44780a700b619dc07e8877102220244fb8819177a1bc455f8cef0e31015e006855d057e0fcc2d08075014e015c3568417041e01f418e8463003e0b1411285d30bbe032c401407584ce157415f817d01d1015e05388770d02098200ac011018e)))) (q (q (ReplayFast.packedGroup 6 0x32610b800a818f2b8c00540c5950a002a05fca6f001502f614f800a81730d3c00540b58ad6002a058c729001502b66eb800a8123024400540a99e02002a003c0070015029611a800a813f3164005409d898e002a015c02b0015026610d800a80c3018400540979572002a049ce390015021e553800a810b1914005408383de002a03ccb23001501de691800a80eb24e400540738a36002a036c9db001501962de800a80bf1464005405b8386002a02cc1bb0015015e2b7800a80ab0ccc005405189a2002a027c5cf001500fe289800a807b0cec00540338a3a002a017c4f9001500b62e3800a80470cbc00540138786050c38687ff08ea11cc23289f70e8e008c48a811b002500761338b5f14fe2044404817713ee206455f801c804f002c32282cd0cb615fc3b18699037100860058239069e024412c807105e214dc3c1865b069a0fa436b401f8462054424183e70f8d006e00586850101005e00581bf032e0b4414040138016083c140801b0cb50036005834f041e1e0a005c00b0646002c1208441001600340f089310016090405d800d80160c8c017802d0016005c32f800d003e004c78f8809103200842318483091e04e40798923125e23f443e87870d2e09d416680b1018a05a2010c01f002e002c120865f001a3c7c40889f7101220640098021055a0b1468b80271826042c47f883f0399009e0058241006600e40168027007900e646f80e70255009e00684ed003e005c005865f1e3e202440c8a710026008443e884312360ab4677855d01fa345c403867b0326009c2058405063a0f743548801036209dc382402784f6008600f80170016090432f800d1e3e20444fb8809103215740098021004e0afc609817d0216345468b80fd19de31c46358a7f05ca164c12a84110265009e009801f002e002c120865f001a3c7c404881914e2093c019827d00420d4c4038a0b005a157448d892f07a600e40138d151a2e03f4677859308721e7c01e84ed085e249c18783e501f2336c33a8521097e0ca42f185db0446248c31a81a302da0d74510403d925e05e420f40398026093c13e802110d20034166803d03f2100c18e803909da14142c98411045209bc03c40398f0e00e452540338142002a017c01303a100b600b800d0b42002c00f855d005a118c5c4402d801a007c00b85a1001619ec32f801317260984403880f055a00bc5058727044a00b4166803311be100c525828b0d3212ba00bc00b002e24cc00988fb09220cfc00f824f01ce037c3fd8241048a2e4c403880f14161c9c0278289007e1af2027c00b002e0baa01fca4b0b2600ca01ec37b06fa00e43d3402d8026093c07388df036e0b340fc802c806700342ae800b0bd634b40ec8bb2805b004c2018057006608a200fc0130016003400f88bf002e00b42d0855515ae34545c48809055a0afc2318a71032e068201cc6570d320d9a017c1d1004f0afc04e402190d2237a00fc01f007a235c00688d5002621cc45f81d102fa0afc0108547085e0a5a010c00b0cbe19ec0098ad714fe1cd4404825505c2206410c88bc803f02b446b401985ae1fea009c013003200bc006800b0cbe00841f9801f004200340098019001600bc6f7843d0882277c43f8153028e0362010c00b0032183c00987a90042009c0cc81f5048100be01080190c1e004c3d48027117d0086010800b0026110c12040218032002c009865f001a008401c80290876007a010c039005e003400c800b1bde005c499891f124e00840cc81530d1a036201cc00b002e22fa017c427002500862198012803300fc00c80130f5200e200cc01900160c8c040803f00160c8c0068021009e0b040178294809f01442b68021009e06640058323007e00340c4819700aa04ac190840b0ca612bc0178853052a066c60e4051807e002c191800d0a8e0144160829480a3002c191800d0a8e00840278199007e078c01387a2809f006403181f4805f157401788be807f008401ec00b002e0cfa01cc92f004f002c00682bd0529009622082408043004c22080198482002a009c323001500460ba80250a79002e005801100ee013a005c011009e1104027801913ea0044006893100c606140cc800b12aa219c0108039139e03b4164821d007a01441f28b57004e1adc69089cd050e004c1738461051a047a013c9f507ca2d5c10e8021139e03b41648915004e37cc35a825f00be13fc17182ed05ae0b6c0b88cc5012a25b473f840706620d7402c803e80a300342a480ed059224544fa8027057606bc12d801100a21adc2c98d21088e09ec032834280a308744fa8df300ea097c14682e2807b27d4498818500c606640108027139e03b4164891500da0b6c662808712d9009e47d83f88017013c4988011030a0064006855904ce002c0d785a5004e0aec3978dcd0f1200f45388103061a1432013c9310c1e018c0cc89f501820bcc35e821d010a009c157891500fa014409d8d3a804f16942ac8267035e01cc0c28063004d0146060807d170a016c69d85d10be1002e498860f009e018c0cc801913ea23ec02880b5012634cc4d58b570106047404b86bd0a5e11344e68501050e004c00580cd08c2047c0458c2300f2088204bc21d11f612246f9814b09fe0b5c36980f714b228a40b58122810724c40318199043a020c4f74093809e10a4008408391f6) (ReplayFast.packedGroup 6 0xc5c03780748037001c00a802500560aec0be801d07e6001404080fd106e2304177801a8057007400480270025009600e8009003e004a00ec0070882005400e8025057606040028872804b001c2208015003a0604330800b1126018423a88730aa20b2c20b8a7f10ee164c12a827901090076220801d007e224a00ec007088220bc43d8017002a0fcc177888f1286001c0cb807b00ae0d24015401980120b4c01683d30032015c31882f505ee097c7474015926221e405d8007006200540a08931004a152c33088790012007449982c10b52105c2318037010e107a01bc007048e247c1b8842d124d00c649888790176050449888790102009e0718023019602ac023803b194a017a00ec00914ae008400080250c1e24c400e8065043a010c1514015800e050449880250a96183c3308009117e009c4998b5f1012203c40c8727002a06cc0cf887511fa13dc2f1820f043a01f41818031006d0056004801705a2038c0cc80150501009e52b8026804b24c443c80bb125e24c443c8141009d0066169802d00ae0f4c070832b05aa12fa004c0070cca0c8c1208051004a002400c817d0576006c2a5826314fd006e003800511a90066004802500a20904191892f003224cc22080bb0646007400d80cb05d500760008355041223b200cc0070646152c33282b68013001c01280510646090401c800302fa002c00c800911b20074133802301ea1104023891701960b34080898c8013001c1918051004a00e4120800302fa00642a580e30cca19ec4a082bf14fe0b84333825504ce22f42c9841100110066003800b064619944e888d50cf60afc2a88a7f15ea1cd412a859305c2244c11280850822006201cc323048202ec02280530046032c0558047101600e2029c0810645009602882410646014c02a8003004a007c0404055864624bc45f81b300aa24cc05d803f818200040cb82f305021af4050803f0811015600383230a9617ac0728ad680a70c8c1208017017501461208323017609041918025009f03f4040404588820c8a012c0250645002e47d800a8087001c1c1831e8027001c123894f06e2012a005c01301e221a4005403d80020f94043822700ea37ca01bc007043a083c4d9403380460f94043807b0662037c0058b5708a6063c23b83a7017a027a00fc189032e02b2007c0e3005a015c04b8033007a0c52003c007001e0d944ce400f801e001c0cc843b03f5003e003825d0086003c0038199008a007c69880b3000e01042b1819908f200dc02782c10876029c20b404f816a001c0cc80e3013a032402882a3084608c40e283eb0205003e003800f0185010e0218007009702cc0cc4043800e010c020804504ba007c6988563033200dc061806300c2029c43d815513d62d7c0d3868110222024407887713ee2064393807f002101160038b828087001c04d403d80aa06f401940378b2616a4064402780020aaa010c001009e049200fc0b904b20244169801f07a60294025816e803f007c05c825905a60334178401f847202e412c82d30305006e027800d80ca0a8a003c00712aa006c43d4007801a17f400080b9000e013c03280890625001e000810307d2023c00380be802703a406d80ed01d2000447d80f10d7a0c542008534801b00344ea801300e2007602189d4802717f40418042801b016c009802100e217f405c800d00b2074c0d281e7003a009c49888d7112200dc4e7896d0132099c2d4805302b6007c0be8db50f121e2c3c6876510321cc439382130d4e186409485e301fe03e40758336804f02e4009805903a60074010807107e600f40538873105e223c47082e910f1007e0cb818901e6209408d80f904d60b1c103401d873a017a009c0b904620642006c05b004201c42fe80b900760074433893111ae224401b89cf12da02641338053003e004c022800d02fa36b200fc0210bfa02e4071843f003e03ec033805e803b016c01080710bfa02e41f9803d014e21cc417888f11c221e41748061004e005c00e8876807b0084039403b81ce0062006c045017217f400f802100e20a04093820f001a01f452383e9011e0c6401e803b058e357c18182d5024100ee151850f0756260401d820501aa0172022c0b90bfa007c0cb81890152024c1f48319000e00f405c85fd003e065c0c480930cae00840388825069a01a403c806b01ae0b1c2a081d50506025416a804480d300f401d805d015e022c034409382061024117809280e701c40404067845e023c03a405f81260a8c0288072801322fc004806680b7016c038805e815302e40cb81890152046c52380a185020fa4003401981be0062038c0d1016202d407b80d901c60c6408181950b0a14c202dc05b00bf0284191405b8172024402d80710bfa008c07b80c706320a8c081813f06fe114c6a28a6880b700f402d805e8107024405c802301a203dc06c8083100a0c6406f81610fd5002e513800a8207072c00540c38186002a038c07100150406142800a81fb0b0c00540fb8202002a01bc037001503e60bd800a81ef076c00540f39b02002a078c327001501ee03d800a815702ac00540ed90de002a074c4310015038e0df800a81c30cb400540db8f6e002a023c047001503660f8800a81af19fc00540d186a2002a047c08f00150006000800a819b044400540cb918e002a025c04b0015)) (q (ReplayFast.packedGroup 4 0x144aa886705ae064c06783f3004601b407b808711ae34cc2a18349035a08cc30c83bf0bca0d8c382804d01de03fa009c00f000a00244e78d8d01fa02dc67e4011801e00541908025001600144d5842d12da03f400f80ad139e034c231859e801f001400a800f0007000c448400f800a2244214843f0016001400a800912da26ac01e807b010e1844231802f00b203140ef400b800e001400a80091122000c0058027001b091c4b683711cf1002e00a80051122000c00b800b087e10a44b68033135500160038015001200340cc800317062e7c025803504da01840078011111e0b4c1e980dd02e600140204011800e003c00a800d00062e0c01a8061005200240cc8b9f04da012c330854b04c616a43058a7f082e27ac407817308c61a0439384e1009221da007c007002a00340018b83006a0184014800903322e7c136822700961984008847910e6154433b880910321a8c642867910ee3d7c1828bd7001d004600380e3002a00340018b83006a0184014804b0cc20024008801910ee21cc44785510cee099c4048a7f103205cc00a80030d3a0184148868107650036003801500120fcc00e800d10f620bc014801301fa009c177888e801b0074004801b010210bc0658025135a00040518021001a0d52012c0150012089c1f283710202) (q (ReplayFast.packedGroup 1 0x10a003c0051122001c0078005001200340038011032e004c0058015057a098c0be830b0f122064395846d001e16a40468dbb0f1a1c9c3c587570e62) (ReplayFast.packedGroup 0 0x15000a000c0078007000a00244ea8001014604d41aa8077043a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462740 : (runProg 6 (evenMask 217) (s2462740,get4 s2462740 0) p2462740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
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
  intro h44 h58 h64 h90 h91 h92 h122
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u92 (R u91 (R u90 Z1421 90) 91) 92)
  have u84 := (R u92 (R u91 (R u90 Z1422 90) 91) 92)
  have u76 := (R u92 (R u91 (R u90 Z1423 90) 91) 92)
  have u124 := (R u92 (R u91 (R u90 Z1424 90) 91) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2462740 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1067,Z2161,Z2841⟩,⟨⟨(R u7 Z306 7),(R Z3949 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2355,(R u57 Z3112 57)⟩,⟨⟨Z599,Z4052,Z599,Z599⟩,(R Z1627 u28 28),Z2537,Z3324⟩,⟨⟨Z774,Z4122,Z774,Z774⟩,(R u101 Z1899 101),(R u101 Z2729 101),Z3610⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1123,(R u44 Z2225 44),Z2886⟩,⟨⟨(R u7 Z341 7),Z3967,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1493,Z2375,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z647 u69 69),(R Z4068 u96 96),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1729,Z2615,Z3386⟩,⟨⟨(R u65 Z849 65),Z4139,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u101 Z1936 101),Z2764,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3908,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1158 71),(R u44 Z2242 44),(R u57 Z2922 57)⟩,⟨⟨Z410,(R Z3985 u84 84),Z410,Z410⟩,Z1520,Z2427,Z3211⟩,⟨⟨Z696,Z4087,Z696,Z696⟩,Z1762,Z2646,Z3458⟩,⟨⟨Z909,(R Z4155 u124 124),Z909,Z909⟩,Z2025,Z2788,Z3727⟩⟩,⟨⟨⟨Z261,Z3930,Z261,Z261⟩,Z1196,Z2325,(R u57 Z3001 57)⟩,⟨⟨(R u90 Z483 90),Z4003,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1557,(R Z2483 u108 108),Z3261⟩,⟨⟨(R u71 Z736 71),Z4105,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1865 u108 108),Z2664,Z3524⟩,⟨(R Z994 u28 28),(R u57 Z2076 57),Z2805,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1075 u69 69),(R Z2168 u122 122),Z2855⟩,⟨⟨(R u71 Z319 71),(R Z3953 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u92 (R u91 Z1375 91) 92),Z2361,(R u121 Z3132 121)⟩,⟨⟨(R Z621 u5 5),Z4056,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1631 u28 28) u64 64),(R Z2565 u58 58),Z3337⟩,⟨⟨Z780,(R Z4127 u124 124),Z780,Z780⟩,(R u37 Z1906 37),(R u101 Z2738 101),Z3615⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1127,(R u44 Z2230 44),Z2896⟩,⟨⟨(R u71 Z362 71),Z3971,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1498 u89 89),Z2382,Z3186⟩,⟨⟨Z670,(R Z4072 u96 96),Z670,Z670⟩,Z1749,Z2619,Z3403⟩,⟨⟨Z868,Z4143,Z868,Z868⟩,(R u101 Z1940 101),Z2768,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3916,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1167 71),(R u37 Z2278 37),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z424 65),(R Z3989 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u90 Z1533 90),Z2435,(R Z3234 u64 64)⟩,⟨⟨Z702,Z4091,Z702,Z702⟩,Z1787,Z2651,Z3489⟩,⟨⟨Z921,(R Z4159 u124 124),Z921,Z921⟩,Z2048,Z2793,Z3752⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z3934 u124 124),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1202,Z2335,(R u57 Z3013 57)⟩,⟨⟨(R Z488 u76 76),Z4007,(R Z488 u76 76),(R Z488 u76 76)⟩,Z1569,(R Z2487 u108 108),Z3293⟩,⟨⟨(R u71 Z745 71),Z4109,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1869 u108 108),Z2674,Z3531⟩,⟨Z1025,(R u121 Z2100 121),Z2810,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3864,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1098,Z2211,Z2862⟩,⟨⟨(R u71 Z328 71),(R (R Z3957 u76 76) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1447,Z2367,(R u121 Z3142 121)⟩,⟨⟨Z629,Z4060,Z629,Z629⟩,(R u37 (R u1 Z1677 1) 37),Z2574,Z3353⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z4131,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,(R u37 Z1910 37),Z2748,Z3619⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3896 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1139 7),(R u44 Z2234 44),Z2906⟩,⟨⟨(R u71 Z366 71),Z3975,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1503,Z2404,Z3199⟩,⟨⟨Z676,(R (R Z4076 u96 96) u124 124),Z676,Z676⟩,Z1753,Z2632,Z3434⟩,⟨⟨Z880,Z4147,Z880,Z880⟩,(R u37 (R u7 Z1971 7) 37),Z2773,Z3670⟩⟩,⟨⟨⟨Z158,Z3922,Z158,Z158⟩,(R u71 Z1174 71),(R u101 Z2307 101),(R u121 Z2936 121)⟩,⟨⟨Z441,(R Z3993 u84 84),Z441,Z441⟩,(R u90 Z1543 90),(R u44 Z2448 44),Z3239⟩,⟨⟨(R u7 Z707 7),Z4095,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1817,Z2656,Z3506⟩,⟨⟨(R Z943 u27 27),Z4163,(R Z943 u27 27),(R Z943 u27 27)⟩,Z2053,Z2797,Z3762⟩⟩,⟨⟨⟨Z288,(R Z3939 u76 76),Z288,Z288⟩,(R (R Z1229 u84 84) u96 96),Z2342,(R u121 Z3039 121)⟩,⟨⟨Z500,Z4011,Z500,Z500⟩,(R u91 Z1592 91),(R u57 Z2497 57),(R (R Z3313 u96 96) u124 124)⟩,⟨⟨(R u71 Z751 71),Z4113,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u37 Z1876 37),(R (R Z2695 u84 84) u124 124),Z3589⟩,⟨(R Z1046 u5 5),Z2112,Z2824,Z3824⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3874,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1109,(R Z2219 u108 108),(R Z2881 u64 64)⟩,⟨⟨(R u7 Z337 7),Z3961,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1471,Z2371,(R u121 Z3150 121)⟩,⟨⟨Z637,Z4064,Z637,Z637⟩,(R u101 (R u65 Z1703 65) 101),(R Z2591 u122 122),Z3380⟩,⟨⟨Z833,Z4135,Z833,Z833⟩,(R u101 Z1932 101),Z2757,Z3635⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3900 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1146 7),(R u44 Z2238 44),Z2910⟩,⟨⟨(R u71 Z370 71),Z3979,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1510,Z2415,(R Z3206 u122 122)⟩,⟨⟨Z685,Z4080,Z685,Z685⟩,Z1757,Z2642,Z3451⟩,⟨⟨Z897,Z4151,Z897,Z897⟩,(R u101 (R u71 Z1997 71) 101),Z2781,Z3696⟩⟩,⟨⟨⟨Z180,Z3926,Z180,Z180⟩,Z1191,(R u101 Z2316 101),(R u121 Z2942 121)⟩,⟨⟨Z455,(R Z3997 u84 84),Z455,Z455⟩,(R Z1550 u96 96),Z2464,Z3257⟩,⟨⟨(R u7 Z719 7),Z4100,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1841,Z2660,Z3512⟩,⟨⟨Z971,Z4167,Z971,Z971⟩,Z2057,Z2801,Z3778⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z3945 u76 76) u96 96),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u92 (R u90 Z1325 90) 92),Z2348,Z3105⟩,⟨⟨(R u91 Z538 91),Z4015,(R u91 Z538 91),(R u91 Z538 91)⟩,(R u91 Z1598 91),(R u121 Z2523 121),Z3318⟩,⟨⟨Z764,Z4117,Z764,Z764⟩,(R u101 Z1890 101),(R u37 Z2703 37),Z3596⟩,⟨Z1054,(R Z2142 u58 58),Z2833,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3835,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1070 u69 69),(R (R Z2164 u108 108) u122 122),Z2843⟩,⟨⟨(R u7 Z315 7),(R Z3950 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u92 (R u91 Z1372 91) 92),Z2356,(R u57 Z3116 57)⟩,⟨⟨Z602,Z4053,Z602,Z602⟩,(R (R Z1628 u28 28) u64 64),Z2541,Z3327⟩,⟨⟨Z775,Z4124,Z775,Z775⟩,(R u101 Z1901 101),(R u101 Z2732 101),Z3612⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1124,(R u44 Z2226 44),Z2887⟩,⟨⟨(R u7 Z342 7),Z3968,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1494 u89 89),Z2377,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R Z649 u69 69),(R Z4069 u96 96),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1732,Z2616,Z3388⟩,⟨⟨(R u65 Z856 65),Z4140,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u101 Z1937 101),Z2765,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3909 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1161 71),(R u44 Z2243 44),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z415 65),(R Z3986 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1525 u26 26),Z2430,Z3225⟩,⟨⟨Z699,Z4088,Z699,Z699⟩,Z1763,Z2647,Z3469⟩,⟨⟨(R u90 Z910 90),Z4156,(R u90 Z910 90),(R u90 Z910 90)⟩,Z2028,Z2790,Z3742⟩⟩,⟨⟨⟨Z264,Z3931,Z264,Z264⟩,Z1197,Z2329,(R u57 Z3002 57)⟩,⟨⟨Z484,Z4004,Z484,Z484⟩,Z1562,(R Z2484 u108 108),Z3262⟩,⟨⟨(R u71 Z739 71),Z4106,(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1866 u108 108),Z2665,Z3525⟩,⟨(R Z995 u28 28),(R u57 Z2080 57),Z2806,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1076,(R (R Z2169 u108 108) u122 122),Z2856⟩,⟨⟨(R u71 Z320 71),(R Z3954 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u92 (R u91 Z1377 91) 92),Z2362,(R u121 Z3136 121)⟩,⟨⟨(R Z625 u5 5),Z4057,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1632 u28 28) u64 64),(R Z2566 u58 58),Z3339⟩,⟨⟨Z788,Z4128,Z788,Z788⟩,(R u37 Z1907 37),(R u101 Z2740 101),Z3616⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1128,(R u44 Z2231 44),Z2899⟩,⟨⟨(R u71 Z363 71),Z3972,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1499 u89 89),Z2388,Z3193⟩,⟨⟨Z673,(R Z4073 u96 96),Z673,Z673⟩,Z1750,Z2621,Z3408⟩,⟨⟨Z871,(R Z4144 u124 124),Z871,Z871⟩,(R u101 Z1941 101),Z2770,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3919,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1169 71),(R u37 Z2284 37),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z431 65),(R Z3990 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1534,(R u44 Z2436 44),(R Z3235 u64 64)⟩,⟨⟨Z703,Z4092,Z703,Z703⟩,Z1799,Z2652,Z3500⟩,⟨⟨Z924,Z4160,Z924,Z924⟩,Z2049,Z2794,Z3754⟩⟩,⟨⟨⟨Z284,Z3936,Z284,Z284⟩,Z1205,Z2336,(R u121 Z3036 121)⟩,⟨⟨Z493,Z4008,Z493,Z493⟩,(R Z1579 u27 27),Z2488,Z3298⟩,⟨⟨(R u71 Z746 71),Z4110,(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1870 u108 108),Z2676,Z3534⟩,⟨Z1028,(R u121 Z2102 121),Z2811,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1100,Z2214,Z2863⟩,⟨⟨(R u71 Z330 71),(R Z3958 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1462,Z2368,(R u121 Z3143 121)⟩,⟨⟨Z631,Z4061,Z631,Z631⟩,(R u37 (R u1 Z1678 1) 37),Z2586,Z3372⟩,⟨⟨Z811,Z4132,Z811,Z811⟩,(R u37 Z1911 37),Z2753,Z3620⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3897,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1141 7),(R u44 Z2235 44),Z2907⟩,⟨⟨(R u71 Z367 71),Z3976,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1504,Z2409,Z3200⟩,⟨⟨Z678,(R Z4077 u96 96),Z678,Z678⟩,Z1754,Z2633,Z3439⟩,⟨⟨Z883,Z4148,Z883,Z883⟩,(R u37 (R u7 Z1973 7) 37),Z2776,Z3689⟩⟩,⟨⟨⟨Z161,Z3923,Z161,Z161⟩,(R u71 Z1175 71),(R u101 Z2310 101),(R u121 Z2937 121)⟩,⟨⟨Z444,(R Z3994 u84 84),Z444,Z444⟩,(R u90 Z1544 90),Z2450,Z3241⟩,⟨⟨(R u7 Z713 7),Z4096,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1818,Z2657,Z3508⟩,⟨⟨(R u91 Z958 91),Z4164,(R u91 Z958 91),(R u91 Z958 91)⟩,Z2054,Z2798,Z3763⟩⟩,⟨⟨⟨Z290,(R (R Z3940 u76 76) u84 84),Z290,Z290⟩,(R (R Z1233 u84 84) u96 96),Z2343,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z519 u27 27),Z4012,(R Z519 u27 27),(R Z519 u27 27)⟩,Z1594,(R u57 Z2499 57),(R (R Z3315 u96 96) u124 124)⟩,⟨⟨Z758,Z4114,Z758,Z758⟩,(R u37 Z1879 37),(R (R Z2698 u84 84) u124 124),Z3591⟩,⟨(R Z1049 u5 5),Z2117,Z2829,Z3825⟩⟩⟩,⟨⟨⟨⟨Z35,Z3875,Z35,Z35⟩,Z1112,(R Z2220 u108 108),(R Z2883 u64 64)⟩,⟨⟨(R u7 Z338 7),Z3964,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1472,Z2372,Z3155⟩,⟨⟨Z641,(R Z4065 u96 96),Z641,Z641⟩,(R u101 (R u65 Z1704 65) 101),(R Z2592 u122 122),Z3382⟩,⟨⟨(R u65 Z840 65),Z4136,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u101 Z1933 101),Z2758,Z3639⟩⟩,⟨⟨⟨Z87,Z3901,Z87,Z87⟩,(R u7 Z1148 7),(R u44 Z2239 44),Z2911⟩,⟨⟨Z386,(R Z3980 u84 84),Z386,Z386⟩,Z1514,Z2418,(R Z3207 u122 122)⟩,⟨⟨Z687,Z4083,Z687,Z687⟩,Z1758,Z2643,Z3452⟩,⟨⟨(R u90 Z899 90),Z4152,(R u90 Z899 90),(R u90 Z899 90)⟩,(R u101 (R u71 Z1999 71) 101),Z2783,Z3708⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3927,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,Z1193,(R u101 Z2317 101),(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨⟨(R u90 Z472 90),(R Z3998 u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,Z1553,Z2471,Z3258⟩,⟨⟨(R u7 Z722 7),Z4101,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1845,Z2661,Z3515⟩,⟨Z976,Z2060,Z2802,Z3780⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z3946 u76 76),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u92 (R u90 Z1326 90) 92),Z2349,(R u57 Z3106 57)⟩,⟨⟨(R Z541 u76 76),Z4016,(R Z541 u76 76),(R Z541 u76 76)⟩,Z1608,(R u121 Z2525 121),Z3319⟩,⟨⟨Z768,Z4118,Z768,Z768⟩,(R u101 Z1891 101),(R u37 Z2710 37),Z3599⟩,⟨Z1056,Z2148,Z2834,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3854,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1072 u69 69),(R (R Z2166 u108 108) u122 122),Z2847⟩,⟨⟨(R u7 Z316 7),(R Z3951 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u92 (R u91 Z1373 91) 92),Z2358,(R u57 Z3117 57)⟩,⟨⟨Z605,Z4054,Z605,Z605⟩,(R (R Z1629 u28 28) u64 64),(R Z2562 u58 58),Z3328⟩,⟨⟨Z777,Z4125,Z777,Z777⟩,(R u101 (R Z1904 u69 69) 101),(R u101 Z2734 101),Z3613⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1125,(R u44 Z2227 44),Z2888⟩,⟨⟨(R u7 Z343 7),Z3969,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1495 u89 89),Z2379,(R Z3183 u58 58)⟩,⟨⟨(R Z651 u69 69),(R Z4070 u96 96),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1734,Z2617,Z3390⟩,⟨⟨(R Z859 u89 89),Z4141,(R Z859 u89 89),(R Z859 u89 89)⟩,(R u101 Z1938 101),Z2766,Z3654⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3910 u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1163 71),(R u44 Z2244 44),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z418 65),(R Z3987 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u90 Z1531 90),Z2432,(R Z3232 u64 64)⟩,⟨⟨Z700,Z4089,Z700,Z700⟩,Z1765,Z2648,Z3472⟩,⟨⟨(R Z913 u84 84),Z4157,(R Z913 u84 84),(R Z913 u84 84)⟩,Z2033,Z2791,Z3745⟩⟩,⟨⟨⟨Z267,Z3932,Z267,Z267⟩,Z1199,Z2332,(R u57 Z3010 57)⟩,⟨⟨(R u90 Z485 90),Z4005,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1563,Z2485,Z3263⟩,⟨⟨(R u71 Z740 71),Z4107,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1867,Z2666,Z3528⟩,⟨(R Z996 u28 28),(R u121 Z2093 121),Z2807,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1087,Z2170,Z2858⟩,⟨⟨(R u71 Z321 71),(R Z3955 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u91 Z1384 91),Z2365,(R u121 Z3137 121)⟩,⟨⟨Z626,Z4058,Z626,Z626⟩,(R u37 (R u1 Z1666 1) 37),(R Z2567 u58 58),Z3341⟩,⟨⟨Z799,Z4129,Z799,Z799⟩,(R u37 Z1908 37),(R u101 Z2742 101),Z3617⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1129,(R u44 Z2232 44),Z2903⟩,⟨⟨(R u71 Z364 71),Z3973,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1500,Z2394,Z3194⟩,⟨⟨Z674,(R Z4074 u96 96),Z674,Z674⟩,Z1751,Z2624,Z3427⟩,⟨⟨Z876,Z4145,Z876,Z876⟩,Z1957,Z2771,Z3666⟩⟩,⟨⟨⟨Z141,Z3920,Z141,Z141⟩,(R u71 Z1171 71),(R u37 Z2291 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z436 u89 89),(R Z3991 u84 84),(R Z436 u89 89),(R Z436 u89 89)⟩,Z1535,(R u44 Z2442 44),(R Z3236 u64 64)⟩,⟨⟨Z704,Z4093,Z704,Z704⟩,Z1813,Z2654,Z3501⟩,⟨⟨Z930,Z4161,Z930,Z930⟩,Z2050,Z2795,Z3756⟩⟩,⟨⟨⟨Z285,Z3937,Z285,Z285⟩,Z1212,Z2339,(R u121 Z3037 121)⟩,⟨⟨Z494,Z4009,Z494,Z494⟩,(R u91 Z1590 91),(R u57 Z2490 57),Z3304⟩,⟨⟨(R u71 Z748 71),(R Z4111 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u37 Z1873 37),Z2679,Z3540⟩,⟨Z1032,(R u121 Z2106 121),Z2815,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1102,(R Z2217 u108 108),Z2866⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3959 u76 76),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1469,Z2369,(R u121 Z3144 121)⟩,⟨⟨Z632,(R Z4062 u124 124),Z632,Z632⟩,(R u101 (R u65 Z1692 65) 101),(R Z2588 u122 122),Z3373⟩,⟨⟨(R u1 Z814 1),Z4133,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u37 Z1912 37),Z2754,Z3632⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3898,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1143 7),(R u44 Z2236 44),Z2908⟩,⟨⟨(R u71 Z368 71),(R Z3977 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1508,Z2411,Z3204⟩,⟨⟨Z681,(R Z4078 u96 96),Z681,Z681⟩,Z1755,Z2639,Z3441⟩,⟨⟨(R Z889 u26 26),Z4149,(R Z889 u26 26),(R Z889 u26 26)⟩,(R u37 (R u7 Z1974 7) 37),Z2777,Z3690⟩⟩,⟨⟨⟨Z163,Z3924,Z163,Z163⟩,Z1182,(R u101 Z2311 101),(R u121 Z2939 121)⟩,⟨⟨Z451,(R Z3995 u84 84),Z451,Z451⟩,(R u90 Z1545 90),(R Z2459 u64 64),Z3247⟩,⟨⟨(R u7 Z714 7),(R Z4097 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1831,Z2658,Z3509⟩,⟨⟨(R u91 Z961 91),(R Z4165 u124 124),(R u91 Z961 91),(R u91 Z961 91)⟩,Z2055,Z2799,Z3775⟩⟩,⟨⟨⟨Z293,(R Z3941 u76 76),Z293,Z293⟩,(R u57 Z1253 57),Z2345,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u91 Z531 91),Z4013,(R u91 Z531 91),(R u91 Z531 91)⟩,Z1595,(R u121 Z2516 121),(R (R Z3316 u96 96) u124 124)⟩,⟨⟨Z759,Z4115,Z759,Z759⟩,(R u37 Z1880 37),(R (R Z2699 u84 84) u124 124),Z3593⟩,⟨Z1050,(R u44 Z2128 44),Z2830,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3876,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1116,(R Z2221 u108 108),(R Z2884 u64 64)⟩,⟨⟨(R u7 Z339 7),(R Z3965 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1475,Z2373,Z3158⟩,⟨⟨Z644,(R Z4066 u96 96),Z644,Z644⟩,Z1712,(R Z2593 u122 122),Z3384⟩,⟨⟨(R u65 Z843 65),(R Z4137 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u101 Z1934 101),Z2760,Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3902,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1149 7),(R u44 Z2240 44),(R u57 Z2919 57)⟩,⟨⟨Z387,(R Z3983 u84 84),Z387,Z387⟩,Z1515,Z2420,(R Z3209 u122 122)⟩,⟨⟨Z688,Z4085,Z688,Z688⟩,Z1760,Z2644,Z3454⟩,⟨⟨(R u90 Z907 90),Z4153,(R u90 Z907 90),(R u90 Z907 90)⟩,(R u101 (R u71 Z2000 71) 101),Z2784,Z3710⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3928,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,Z1194,(R u101 Z2320 101),Z2999⟩,⟨⟨Z473,Z4001,Z473,Z473⟩,Z1555,Z2481,Z3259⟩,⟨⟨(R u7 Z723 7),Z4102,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1847,Z2662,Z3517⟩,⟨Z982,Z2064,Z2803,Z3783⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z3947 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u92 (R u90 Z1328 90) 92),Z2351,(R u57 Z3110 57)⟩,⟨⟨(R u44 Z564 44),(R Z4050 u96 96),(R u44 Z564 44),(R u44 Z564 44)⟩,Z1609,(R u121 Z2529 121),Z3321⟩,⟨⟨Z770,Z4120,Z770,Z770⟩,(R u101 Z1892 101),(R u37 Z2716 37),Z3603⟩,⟨Z1058,Z2150,Z2837,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1073 u69 69),(R (R Z2167 u108 108) u122 122),Z2850⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3952 u76 76),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u92 (R u91 Z1374 91) 92),Z2359,(R u57 Z3118 57)⟩,⟨⟨Z609,Z4055,Z609,Z609⟩,(R Z1630 u64 64),(R Z2563 u58 58),Z3335⟩,⟨⟨Z778,(R Z4126 u124 124),Z778,Z778⟩,Z1905,(R u101 Z2736 101),Z3614⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1126,(R u44 Z2229 44),Z2889⟩,⟨⟨(R u71 Z361 71),Z3970,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1496 u89 89),Z2380,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z652,(R Z4071 u96 96),Z652,Z652⟩,Z1735,Z2618,Z3401⟩,⟨⟨Z864,Z4142,Z864,Z864⟩,(R u101 Z1939 101),Z2767,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3914,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1165 71),Z2276,(R u57 Z2925 57)⟩,⟨⟨(R u65 Z422 65),(R Z3988 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u90 Z1532 90),Z2434,(R Z3233 u64 64)⟩,⟨⟨Z701,Z4090,Z701,Z701⟩,Z1773,Z2649,Z3477⟩,⟨⟨Z917,Z4158,Z917,Z917⟩,Z2034,Z2792,Z3746⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z3933 u124 124),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1200,Z2333,(R u57 Z3011 57)⟩,⟨⟨(R u90 Z486 90),Z4006,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1568,(R Z2486 u108 108),Z3292⟩,⟨⟨(R u71 Z742 71),Z4108,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1868 u108 108),Z2667,Z3530⟩,⟨Z1023,(R u121 Z2096 121),Z2808,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3862,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1091,Z2207,Z2859⟩,⟨⟨(R u71 Z327 71),(R Z3956 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u91 (R Z1393 u89 89) 91),Z2366,(R u121 Z3138 121)⟩,⟨⟨Z628,Z4059,Z628,Z628⟩,(R u37 (R u1 Z1672 1) 37),Z2573,Z3352⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z4130,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,(R u37 Z1909 37),(R u101 Z2745 101),Z3618⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3895 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u7 Z1137 7),(R u44 Z2233 44),Z2905⟩,⟨⟨(R u71 Z365 71),Z3974,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1502,Z2401,Z3198⟩,⟨⟨Z675,(R Z4075 u96 96),Z675,Z675⟩,Z1752,Z2627,Z3433⟩,⟨⟨Z877,Z4146,Z877,Z877⟩,(R u37 (R u7 Z1962 7) 37),Z2772,Z3668⟩⟩,⟨⟨⟨Z155,Z3921,Z155,Z155⟩,(R u71 Z1172 71),(R u101 Z2304 101),(R u121 Z2935 121)⟩,⟨⟨Z440,(R Z3992 u84 84),Z440,Z440⟩,Z1536,Z2444,Z3237⟩,⟨⟨Z705,Z4094,Z705,Z705⟩,Z1814,Z2655,Z3505⟩,⟨⟨(R Z938 u27 27),(R Z4162 u124 124),(R Z938 u27 27),(R Z938 u27 27)⟩,Z2051,Z2796,Z3757⟩⟩,⟨⟨⟨Z287,Z3938,Z287,Z287⟩,Z1224,Z2341,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z497,Z4010,Z497,Z497⟩,(R u91 Z1591 91),(R u57 Z2493 57),(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R u71 Z749 71),Z4112,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u37 Z1875 37),Z2685,Z3545⟩,⟨(R Z1044 u5 5),(R u121 Z2109 121),Z2817,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3873,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1104,(R Z2218 u108 108),(R Z2880 u64 64)⟩,⟨⟨Z334,(R Z3960 u84 84),Z334,Z334⟩,Z1470,Z2370,(R u121 Z3149 121)⟩,⟨⟨Z635,Z4063,Z635,Z635⟩,(R u101 (R u65 Z1698 65) 101),(R Z2589 u122 122),Z3375⟩,⟨⟨(R u1 Z823 1),Z4134,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u37 Z1913 37),Z2755,Z3633⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3899 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1145 7),(R u44 Z2237 44),Z2909⟩,⟨⟨(R u71 Z369 71),Z3978,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1509,Z2414,(R Z3205 u122 122)⟩,⟨⟨Z682,Z4079,Z682,Z682⟩,Z1756,Z2641,Z3446⟩,⟨⟨(R u90 Z895 90),(R Z4150 u124 124),(R u90 Z895 90),(R u90 Z895 90)⟩,(R u101 (R u71 Z1988 71) 101),Z2780,Z3691⟩⟩,⟨⟨⟨Z164,Z3925,Z164,Z164⟩,Z1187,(R u101 Z2313 101),(R u121 Z2940 121)⟩,⟨⟨Z453,(R (R Z3996 u84 84) u124 124),Z453,Z453⟩,Z1546,Z2463,Z3253⟩,⟨⟨(R u7 Z716 7),(R Z4098 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u44 Z1833 44),Z2659,Z3510⟩,⟨⟨(R Z966 u84 84),(R Z4166 u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,Z2056,Z2800,Z3776⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z3944 u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u57 Z1254 57),Z2346,(R (R (R Z3074 u28 28) u58 58) u64 64)⟩,⟨⟨(R u91 Z535 91),(R Z4014 u124 124),(R u91 Z535 91),(R u91 Z535 91)⟩,(R u91 Z1597 91),(R u121 Z2519 121),Z3317⟩,⟨⟨Z761,Z4116,Z761,Z761⟩,(R u37 (R Z1888 u5 5) 37),Z2700,Z3595⟩,⟨Z1051,(R u44 Z2130 44),Z2832,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3877,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1121,Z2222,(R Z2885 u64 64)⟩,⟨⟨(R u7 Z340 7),Z3966,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1487,Z2374,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z646 u69 69),(R Z4067 u96 96),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1726,Z2594,Z3385⟩,⟨⟨(R u65 Z847 65),Z4138,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u101 Z1935 101),Z2762,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3907,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1151,(R u44 Z2241 44),(R u57 Z2920 57)⟩,⟨⟨(R u1 Z398 1),(R (R Z3984 u84 84) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1516,Z2424,(R Z3210 u122 122)⟩,⟨⟨Z689,Z4086,Z689,Z689⟩,Z1761,Z2645,Z3456⟩,⟨⟨(R u90 Z908 90),Z4154,(R u90 Z908 90),(R u90 Z908 90)⟩,Z2011,Z2786,Z3713⟩⟩,⟨⟨⟨Z247,Z3929,Z247,Z247⟩,Z1195,(R u101 Z2322 101),(R u57 Z3000 57)⟩,⟨⟨(R u90 Z476 90),(R Z4002 u96 96),(R u90 Z476 90),(R u90 Z476 90)⟩,Z1556,(R Z2482 u108 108),Z3260⟩,⟨⟨(R u71 Z733 71),Z4103,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1854,Z2663,Z3519⟩,⟨(R Z992 u28 28),(R u57 Z2074 57),Z2804,Z3784⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z3948 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u90 Z1331 90),Z2354,(R u57 Z3111 57)⟩,⟨⟨(R Z567 u28 28),Z4051,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1614,(R u121 Z2532 121),Z3322⟩,⟨⟨Z772,Z4121,Z772,Z772⟩,(R u101 Z1898 101),Z2722,Z3604⟩,⟨Z1060,Z2152,Z2839,Z3832⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462740 ok2462740)
