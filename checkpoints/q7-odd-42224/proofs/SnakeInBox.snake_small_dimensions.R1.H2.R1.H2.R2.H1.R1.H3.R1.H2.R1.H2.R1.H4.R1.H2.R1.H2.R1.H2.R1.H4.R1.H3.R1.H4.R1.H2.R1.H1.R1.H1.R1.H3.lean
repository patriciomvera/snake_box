import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s1723844 : Store4 := (node (node (node (node (node (lf 155653) (lf 125905424130211) (lf 1044953874296242312) (lf 1024123)) (node (lf 5436088337) (lf 130303739076749) (lf 5973385241) (lf 3408153)) (node (lf 31338296188951) (lf 101716973658265) (lf 1826911) (lf 3424597)) (node (lf 14966579355) (lf 4362592315) (lf 7315742763) (lf 125354526933016))) (node (node (lf 10000375941) (lf 8412526037914533249156) (lf 14027432077) (lf 16980476124)) (node (lf 10403111059) (lf 1450033) (lf 1008925627771322520) (lf 3309863)) (node (lf 1269787) (lf 104466155389082) (lf 123710025179345) (lf 3473761)) (node (lf 35736342700049) (lf 70922862469153) (lf 16980484331) (lf 109962437656616))) (node (node (lf 9740205152083120300036) (lf 97318121824421) (lf 14027399313) (lf 3162371)) (node (lf 83418980732527781374738436) (lf 12953460909) (lf 51133398294557) (lf 3424565)) (node (lf 85835946946058649289785356) (lf 68723839311917) (lf 59930162520101) (lf 3309933)) (node (lf 123708011454621) (lf 46734412161093) (lf 909359) (lf 123157382692916))) (node (node (lf 86321394720901) (lf 102816082665643) (lf 121510599237829) (lf 3326217)) (node (lf 117110136283269) (lf 93091568025196665124454420) (lf 139103053766813) (lf 3375433)) (node (lf 8117414157133615939724) (lf 106115557138605) (lf 1908841) (lf 3506557)) (node (lf 1351717) (lf 1026937276964839556) (lf 1007667) (lf 125358553464916)))) (node (node (node (lf 1335429) (lf 99517413531813) (lf 1925325) (lf 1007723)) (node (lf 10805715085) (lf 8707709976289488437388) (lf 53332287332425) (lf 3522841)) (node (lf 84628054252196339615170568) (lf 12953526425) (lf 6510338079) (lf 3359063)) (node (lf 8191210140627843104918) (lf 106115691405487) (lf 130857723322538) (lf 98966515908636))) (node (node (lf 13221666949) (lf 3154452519) (lf 15906611405) (lf 139104060407996)) (node (lf 46730922074131) (lf 26941055115281) (lf 6241869851) (lf 3457321)) (node (lf 10404224882845128286226) (lf 35738222026781) (lf 123709622460577) (lf 3375461)) (node (lf 87045020344130017658339344) (lf 96718788228421268288176160) (lf 16980484325) (lf 138549740404776))) (node (node (lf 756688309946753156) (lf 101716168319113) (lf 6107603027) (lf 3285391)) (node (lf 99516339626131) (lf 11879653521) (lf 68725987057741) (lf 3359035)) (node (lf 88521223397525) (lf 68723570810909) (lf 107598382910851810972958756) (lf 3359091)) (node (lf 123708011454609) (lf 55530236715013) (lf 15638077617) (lf 1638472))) (node (node (lf 918820095555379332) (lf 102816082649251) (lf 120960776315076) (lf 3211535)) (node (lf 7822230220957885309060) (lf 103366442524836) (lf 139103322218701) (lf 3490121)) (node (lf 2214846487) (lf 139101174472877) (lf 57731139051561) (lf 3408255)) (node (lf 29140078370853) (lf 44535120437257) (lf 13651140117477859147826) (lf 29140078370853)))) (node (node (node (lf 4630585349) (lf 125905424130181) (lf 6241787981) (lf 2072701)) (node (lf 14026940553) (lf 12819243183) (lf 123709622493385) (lf 3326235)) (node (lf 101715631349909) (lf 94905178124558541550665770) (lf 14967062686) (lf 3490135)) (node (lf 35736342749209) (lf 105565935485086) (lf 68726792478765) (lf 116558702215196))) (node (node (lf 22541666164741) (lf 26940786663461) (lf 53331750395977) (lf 1720445434587889758)) (node (lf 29139004497941) (lf 106114751783085) (lf 14832853147) (lf 3244331)) (node (lf 120407194837147) (lf 68723570860085) (lf 1013431976446263456) (lf 3506533)) (node (lf 123705863954589) (lf 106115691389089) (lf 16980484269) (lf 109962706092076))) (node (node (lf 900812294652559497) (lf 8560118005452542083208) (lf 1744981) (lf 3449251)) (node (lf 99516339658901) (lf 3557187619) (lf 68725718556701) (lf 3375425)) (node (lf 103914386186389) (lf 106115557187741) (lf 129757943210180) (lf 3449251)) (node (lf 1335331) (lf 117111747322053) (lf 130857454665904) (lf 2064508))) (node (node (lf 1433745) (lf 1053944579064422562) (lf 990910679573102740) (lf 3326223)) (node (lf 2080579607) (lf 846777897163456660) (lf 121510330736797) (lf 3260747)) (node (lf 6375596059) (lf 139100905971869) (lf 15638241481) (lf 3539327)) (node (lf 55528894308389) (lf 99135754491495030974873608) (lf 7852564565) (lf 55528894308389)))) (node (node (node (lf 78582687194285503361908741) (lf 125906229436549) (lf 7315628109) (lf 114852675792889672658288700)) (node (lf 1543675923) (lf 12819226791) (lf 14564368537) (lf 3522845)) (node (lf 7969822190145161576596) (lf 104466222637226) (lf 106389051217826615441096736) (lf 3318163)) (node (lf 53328528777241) (lf 35738356260897) (lf 68726792233005) (lf 94569274638376))) (node (node (lf 40133852274697) (lf 89464347826477860678582308) (lf 1513262256791060496) (lf 8658067553)) (node (lf 46732801155093) (lf 12953460911) (lf 53332555817045) (lf 3522861)) (node (lf 120409073868947) (lf 35738221977645) (lf 6778806307) (lf 3424615)) (node (lf 106113677893785) (lf 869299194305052832) (lf 9298226494919463764140) (lf 1474612))) (node (node (lf 24740957888517) (lf 32438747504683) (lf 102762974726248130400632852) (lf 3547567)) (node (lf 117110136316053) (lf 93089501971846011145191444) (lf 139103322218715) (lf 3506497)) (node (lf 121506840682637) (lf 139100906021045) (lf 1062977070777794724) (lf 3391869)) (node (lf 11208532131) (lf 125908377247941) (lf 958547) (lf 123158724870216))) (node (node (lf 2214731785) (lf 90671650296583557193433100) (lf 1540282755513368598) (lf 3211543)) (node (lf 10604437650) (lf 31339638497305) (lf 8265136760400524181660) (lf 3211601)) (node (lf 12819112095) (lf 9298010295745849426076) (lf 15638012073) (lf 98966247473176)) (node (lf 55528357404677) (lf 119311039013061) (lf 1908921) (lf 55528357404677))))) (node (node (node (node (lf 286725) (lf 99517413499043) (lf 1044953874766045320) (lf 8389615723)) (node (lf 5436219409) (lf 6936768500368374268044) (lf 6510288969) (lf 3424537)) (node (lf 31337759301641) (lf 12416622761) (lf 6510338139) (lf 3473749)) (node (lf 12819095703) (lf 4362592303) (lf 16040960235) (lf 138548666662936))) (node (node (lf 11074117765) (lf 8412526040113757855876) (lf 14832738501) (lf 16980476092)) (node (lf 84672462880915) (lf 35737416622125) (lf 1794139) (lf 3375401)) (node (lf 32437673631771) (lf 1548349) (lf 123709890961617) (lf 3490145)) (node (lf 53328528744465) (lf 96716463925156082222497824) (lf 15906726061) (lf 116559507521576))) (node (node (lf 110512261111941) (lf 101716168335497) (lf 15101206673) (lf 3195139)) (node (lf 86321931657363) (lf 11879686289) (lf 68725718605853) (lf 3473717)) (node (lf 85837127663781805736280084) (lf 68723839311901) (lf 59930162274341) (lf 3342701)) (node (lf 106113677861009) (lf 55530505183301) (lf 16040943791) (lf 125356405981236))) (node (node (lf 95118293082253) (lf 129204361732267) (lf 121510599237781) (lf 3178765)) (node (lf 7822122132367603810436) (lf 93091568025198314593222676) (lf 123709890928845) (lf 3408201)) (node (lf 8117414155484147122316) (lf 106115557138589) (lf 7047258185) (lf 3539325)) (node (lf 29139809902627) (lf 598087) (lf 811091) (lf 125359358771296)))) (node (node (node (lf 1335443) (lf 125905692598437) (lf 1925339) (lf 1007707)) (node (lf 14026940557) (lf 3288719403) (lf 53332287332377) (lf 3195163)) (node (lf 84628054252200188107210760) (lf 12416524441) (lf 778331) (lf 3408215)) (node (lf 1318945) (lf 106115691405471) (lf 1941613) (lf 1277980))) (node (node (lf 13221798021) (lf 1324083581899038754) (lf 14832738445) (lf 8657952863)) (node (lf 29139004465171) (lf 35737416605713) (lf 6376087579) (lf 3506473)) (node (lf 10404368998033204142098) (lf 68723839311931) (lf 1013431976714764496) (lf 3391845)) (node (lf 87046200935750735069642768) (lf 96718788228421268019740704) (lf 15906676941) (lf 98967589650476))) (node (node (lf 900803498022609028) (lf 101716705222793) (lf 5704933395) (lf 3326211)) (node (lf 117108525670547) (lf 12953460881) (lf 53332555702301) (lf 3391803)) (node (lf 88521223397517) (lf 68723570745373) (lf 107598678058756990325784612) (lf 3391859)) (node (lf 7084274890716363292816) (lf 55531042086981) (lf 130857723298000) (lf 1736788))) (node (node (lf 918828891648401540) (lf 129205167055019) (lf 120960776315028) (lf 3244303)) (node (lf 1237015) (lf 103366442524820) (lf 123709890863261) (lf 3539273)) (node (lf 4228128799) (lf 139101174472861) (lf 1908965) (lf 3441023)) (node (lf 24741763391493) (lf 57729796874249) (lf 8389566565) (lf 24741763391493)))) (node (node (node (lf 1409392645) (lf 99517413499013) (lf 7315529805) (lf 68726792364093)) (node (lf 11879587985) (lf 16040468655) (lf 15101272277) (lf 3391773)) (node (lf 101715094446217) (lf 94905178124558541550665754) (lf 1843297) (lf 3539287)) (node (lf 53330676293663) (lf 105015844126878) (lf 68726792429645) (lf 123155772080156))) (node (node (lf 40133852209157) (lf 31338833174565) (lf 44535388905489) (lf 1720445434587889726)) (node (lf 46731190542357) (lf 11879702701) (lf 14967070875) (lf 3391789)) (node (lf 102814874558611) (lf 33539064438813) (lf 1013430876934635680) (lf 3539301)) (node (lf 106113677910169) (lf 106115557171377) (lf 15906480301) (lf 123156845821996))) (node (node (lf 1155085) (lf 8560118009301034123400) (lf 46734814781461) (lf 3482023)) (node (lf 117108525703317) (lf 3557187603) (lf 68725718491165) (lf 3408193)) (node (lf 121506572230805) (lf 139101174472891) (lf 129757943210148) (lf 3187075)) (node (lf 2617548835) (lf 125907840344261) (lf 129757943038128) (lf 116560715481146))) (node (node (lf 1433759) (lf 1417261) (lf 1540282755513466950) (lf 3457297)) (node (lf 1252017190694215698) (lf 1515577) (lf 139103053717661) (lf 3293515)) (node (lf 4228112407) (lf 139100905906333) (lf 15638241449) (lf 85772107743256)) (node (lf 55528088969221) (lf 99135754527523827993837576) (lf 7852564533) (lf 55528088969221)))) (node (node (node (lf 10000343173) (lf 6641602578041397330052) (lf 14027432133) (lf 114852675792889672121417788)) (node (lf 3422724115) (lf 16040452263) (lf 15101272265) (lf 3178785)) (node (lf 7969822186296669536392) (lf 104466222637210) (lf 106390194929471084095537184) (lf 3375457)) (node (lf 35736342732817) (lf 35738356228129) (lf 13429720636300764741676) (lf 98967321215016))) (node (node (lf 40134926016521) (lf 89464347826474012186542088) (lf 15101206733) (lf 8658067521)) (node (lf 29139004465157) (lf 106114751766697) (lf 68725987057755) (lf 3309873)) (node (lf 981886983952621714) (lf 35738221977629) (lf 876643) (lf 3457383)) (node (lf 123705863938201) (lf 869299194036617376) (lf 1957999) (lf 102266661453876))) (node (node (lf 42334217805837) (lf 32438613270563) (lf 102762974708232082422267924) (lf 3383707)) (node (lf 99516339626117) (lf 93091568025198314593337380) (lf 123709890977949) (lf 3522881)) (node (lf 121506572181645) (lf 103916399599773) (lf 1612349146718289990) (lf 3416479)) (node (lf 11476967587) (lf 125908377182341) (lf 958515) (lf 125357748158536))) (node (node (lf 3288473609) (lf 90673421238059478307651620) (lf 1777753) (lf 3227927)) (node (lf 1253401) (lf 35737953443865) (lf 9298167940976811344028) (lf 3342673)) (node (lf 14966595743) (lf 9298023808193998979228) (lf 15638012073) (lf 1245208)) (node (lf 55528894275589) (lf 119311039013001) (lf 1777849) (lf 55528894275589))))) (node (node (node (node (lf 141839281831940) (lf 125905692565667) (lf 181426532859980) (lf 8389615707)) (node (lf 82209907429036952849055752) (lf 8707709976289488486564) (lf 6510288921) (lf 3473689)) (node (lf 31338296188949) (lf 12416622745) (lf 6510338139) (lf 3490133)) (node (lf 14966579351) (lf 4362592287) (lf 15906726059) (lf 92369446043676))) (node (node (lf 13221601413) (lf 1368103) (lf 15906480325) (lf 16980345020)) (node (lf 1220629) (lf 35737416622121) (lf 6376104027) (lf 3408169)) (node (lf 32437539397651) (lf 35738222026805) (lf 123709890961569) (lf 3514795)) (node (lf 53330676293657) (lf 96718788228421268288241712) (lf 139104127639781) (lf 123156577386536))) (node (node (lf 110511187435657) (lf 128105521160359) (lf 1008921229187940496) (lf 3227907)) (node (lf 99516071190675) (lf 106114751733905) (lf 68725987057749) (lf 3506485)) (node (lf 85837127663781805736280076) (lf 33538661785629) (lf 107598678076773038304280644) (lf 3285391)) (node (lf 123705863905425) (lf 55531042054213) (lf 16040935598) (lf 1523770))) (node (node (lf 112710479126669) (lf 102815948431523) (lf 119311307415701) (lf 3244301)) (node (lf 7822230220957885309074) (lf 103916265447589) (lf 139103322218709) (lf 3424585)) (node (lf 8117414157133615890572) (lf 139101174472885) (lf 7047258153) (lf 3359103)) (node (lf 55528088969251) (lf 1646665) (lf 811059) (lf 138553766936676)))) (node (node (node (lf 10872832132) (lf 99517145063557) (lf 15705260236) (lf 1007675)) (node (lf 10805715081) (lf 7449468967) (lf 48933972287513) (lf 3244315)) (node (lf 84628054252200188107194376) (lf 864792845361676440) (lf 778271) (lf 3424599)) (node (lf 18144022470681) (lf 105565935583406) (lf 68726792478821) (lf 102265050841116))) (node (node (lf 7231862348606289805445) (lf 11678310562) (lf 15906480269) (lf 8657821759)) (node (lf 46732801122323) (lf 35737416572945) (lf 104576584825608357357961242) (lf 3522857)) (node (lf 10404369013426501148690) (lf 33539064504365) (lf 1013431976714764448) (lf 3424613)) (node (lf 87046201075363972919820304) (lf 96718788228420168508112928) (lf 15906676909) (lf 1409068))) (node (node (lf 900812294115631236) (lf 8560118009301034123428) (lf 745555) (lf 3350935)) (node (lf 117110136283283) (lf 7084346957107568115856) (lf 68725987057693) (lf 3440955)) (node (lf 121506840682651) (lf 106115557187765) (lf 107598678076771388835266596) (lf 3506547)) (node (lf 8264866511433774596240) (lf 55531042021381) (lf 130857723297968) (lf 1835104))) (node (node (lf 148437157003280) (lf 129205167022243) (lf 118761551593620) (lf 3260687)) (node (lf 17044108140563) (lf 101167217803412) (lf 139103322218653) (lf 3195211)) (node (lf 6375612447) (lf 103915996946589) (lf 15638241481) (lf 3473791)) (node (lf 55528357437477) (lf 99135754527527676485877828) (lf 8389566549) (lf 55528357437477)))) (node (node (node (lf 2483134469) (lf 125906229502117) (lf 5436448781) (lf 114852675792889672658419804)) (node (lf 14027071633) (lf 12819226795) (lf 123709622493337) (lf 3440925)) (node (lf 101715631349897) (lf 94905178115550791936065562) (lf 53332690051153) (lf 3359067)) (node (lf 18143888220177) (lf 1581121) (lf 68726792429613) (lf 125354795368476))) (node (node (lf 40134925950981) (lf 22542605918217) (lf 53331750363153) (lf 1720445434587758654)) (node (lf 29138736029701) (lf 106114751783081) (lf 122060556427418) (lf 3440941)) (node (lf 120409073885339) (lf 68723570860077) (lf 827491) (lf 3359079)) (node (lf 123705863954585) (lf 869299194305118384) (lf 139104127590573) (lf 125355869110316))) (node (node (lf 24740957921293) (lf 8560118009301034107016) (lf 102762974726248130400632900) (lf 3514795)) (node (lf 99516071190661) (lf 3959840803) (lf 105180088500219139439820828) (lf 3440961)) (node (lf 103914654638229) (lf 103916399665325) (lf 127558718357668) (lf 3219847)) (node (lf 2886000675) (lf 125908377215173) (lf 1007733) (lf 116561118134336))) (node (node (lf 11678236816) (lf 59926672416811) (lf 1540282755513466902) (lf 3490067)) (node (lf 10201784466) (lf 35737953542185) (lf 139103053652125) (lf 3342667)) (node (lf 10805829787) (lf 7084401006900703232156) (lf 1908937) (lf 92369177608216)) (node (lf 29140078338053) (lf 99135754527527676485877768) (lf 7852433461) (lf 29140078338053)))) (node (node (node (lf 11074084997) (lf 8412526040113757855906) (lf 14832771277) (lf 114852565098911132447113276)) (node (lf 82814444134824463330082835) (lf 16040583343) (lf 15101272217) (lf 3178789)) (node (lf 7969822190145161576584) (lf 855787295844155546) (lf 106390194929471083827036192) (lf 3408225)) (node (lf 53328528777233) (lf 70922862583841) (lf 13429788191944845393964) (lf 1376296))) (node (node (lf 40134926082057) (lf 89464347826477860678582280) (lf 14027432081) (lf 8657838145)) (node (lf 46732801187861) (lf 11879686313) (lf 53332555816989) (lf 3375413)) (node (lf 1286173) (lf 68723839311925) (lf 811043) (lf 3506535)) (node (lf 106113677893777) (lf 869298094524989600) (lf 909419) (lf 109963242962996))) (node (node (lf 9887797112474236461060) (lf 58827831877675) (lf 102762974726246480931749908) (lf 3178761)) (node (lf 117108525670533) (lf 93091568025198314593337364) (lf 139103053766869) (lf 3547567)) (node (lf 6936696433977169445004) (lf 139100906021037) (lf 1612345847780524070) (lf 3441021)) (node (lf 11476983971) (lf 954875284611965060) (lf 1007715) (lf 138551887888456))) (node (node (lf 5435957257) (lf 90673421238059478307602444) (lf 6510288981) (lf 3277079)) (node (lf 18143619768341) (lf 106115288703145) (lf 9298154428528259072156) (lf 3375445)) (node (lf 10671579287) (lf 1564735) (lf 1925227) (lf 116558433779736)) (node (lf 88255274378863047984037892) (lf 1044953874766045380) (lf 15638143161) (lf 88255274378863047984037892))))) (node (node (node (node (lf 1204357) (lf 125906229436579) (lf 1794253) (lf 8389615675)) (node (lf 9731940489) (lf 8707709976289488486540) (lf 5973286937) (lf 3490073)) (node (lf 84628054252200188107210772) (lf 12953526441) (lf 794719) (lf 3539285)) (node (lf 14966841503) (lf 4228341807) (lf 16040943787) (lf 94568469331996))) (node (node (lf 11074183301) (lf 2751782947) (lf 13758931085) (lf 139104060407996)) (node (lf 29138736029715) (lf 35737416605737) (lf 6241869907) (lf 3424553)) (node (lf 50031738724379) (lf 35738222026797) (lf 123709890896033) (lf 3539297)) (node (lf 53330676293649) (lf 96718788228421268288241696) (lf 139104127639725) (lf 125355600674856))) (node (node (lf 110512261177481) (lf 101716705222821) (lf 696403) (lf 3252619)) (node (lf 117108257235091) (lf 12953460905) (lf 53332555767837) (lf 3522869)) (node (lf 85837127663781805736230924) (lf 68723570810925) (lf 107598678076773038304280612) (lf 3482023)) (node (lf 123708011454617) (lf 46734143692805) (lf 16040960209) (lf 1572928))) (node (node (lf 112711552966797) (lf 129205167038635) (lf 121510330671253) (lf 3162383)) (node (lf 7822230218758660702340) (lf 101716973625493) (lf 123709890928797) (lf 3457353)) (node (lf 1302559) (lf 106115557073053) (lf 7047028777) (lf 3383707)) (node (lf 55528894275619) (lf 44535120453701) (lf 679987) (lf 55528894275619)))) (node (node (node (lf 1409359877) (lf 125906229469349) (lf 5436448837) (lf 8255135803)) (node (lf 11879456905) (lf 7449600047) (lf 53332287234073) (lf 3277083)) (node (lf 88520954912905) (lf 1531963) (lf 123710025195679) (lf 3473751)) (node (lf 35736342749213) (lf 105565935583390) (lf 59930565189677) (lf 109961632350236))) (node (node (lf 1122313) (lf 1384489) (lf 1712209) (lf 7449862207)) (node (lf 15944596496389) (lf 11215841098488869093392) (lf 14967087323) (lf 3195179)) (node (lf 102815008792731) (lf 33539064504349) (lf 1013431976714698912) (lf 3457381)) (node (lf 106113677910173) (lf 106115691389105) (lf 16980484301) (lf 102266124582956))) (node (node (lf 900812294652502148) (lf 8560081976655523119240) (lf 679955) (lf 3416479)) (node (lf 86321931657349) (lf 3959857203) (lf 68725718556749) (lf 3350935)) (node (lf 86322065875085) (lf 106115557187757) (lf 107598678076773038304034852) (lf 3252619)) (node (lf 8265006124671624741008) (lf 11953940565911115702276) (lf 130857723101360) (lf 1867876))) (node (node (lf 1302673) (lf 1053937981860438178) (lf 120960574849172) (lf 3293455)) (node (lf 1677910035) (lf 103366241058964) (lf 139103053717709) (lf 3244363)) (node (lf 2080595991) (lf 139100905971885) (lf 15638241449) (lf 3506559)) (node (lf 29139809902597) (lf 99135164195684672269221896) (lf 8389566517) (lf 29139809902597)))) (node (node (node (lf 2483200005) (lf 125905692565637) (lf 7315497029) (lf 114852675792889672658419772)) (node (lf 7674638256168252833928) (lf 16040452267) (lf 14564368585) (lf 3490077)) (node (lf 7969714099905612644488) (lf 105015911211163) (lf 106390194929471084095537232) (lf 3277149)) (node (lf 35736342732825) (lf 35738356260921) (lf 59930162339885) (lf 138548935098396))) (node (node (lf 22541666230281) (lf 26940786647049) (lf 1513254010118275088) (lf 1720442135247568958)) (node (lf 46730922074117) (lf 11879702697) (lf 1810525) (lf 3457325)) (node (lf 120409073901723) (lf 68723570860061) (lf 7181475939) (lf 3408231)) (node (lf 123708011454623) (lf 869299194305118368) (lf 139104127393965) (lf 138550008840236))) (node (node (lf 42333143965709) (lf 1400875) (lf 102762089264516544363790356) (lf 3522821)) (node (lf 117108257235077) (lf 1482805) (lf 123709890978005) (lf 3473729)) (node (lf 121506840682645) (lf 103916399665309) (lf 129757741613220) (lf 3375485)) (node (lf 3422871587) (lf 117111478853765) (lf 958563) (lf 116561655005256))) (node (node (lf 2214731789) (lf 33538393350181) (lf 1540279456575832086) (lf 3178773)) (node (lf 10604445847) (lf 35737953542169) (lf 9298167940976811344076) (lf 3178833)) (node (lf 10805829783) (lf 9298023808194401697948) (lf 1908905) (lf 94568200896536)) (node (lf 55528894341157) (lf 99135754527527676485861384) (lf 1908953) (lf 55528894341157)))) (node (node (node (lf 13221568645) (lf 8412490009117514285188) (lf 15906513101) (lf 114852675792886373586534460)) (node (lf 10403094675) (lf 8781505959783715651750) (lf 14564270233) (lf 3211559)) (node (lf 7969822190145161560200) (lf 103366643761306) (lf 106390194929469984315408416) (lf 3440993)) (node (lf 53330676293661) (lf 35738222010401) (lf 15906726117) (lf 102265856147496))) (node (node (lf 9740061028098951421956) (lf 89464347826477860678565896) (lf 15101206729) (lf 70926889394241)) (node (lf 46732801122309) (lf 106114751766673) (lf 68725718605909) (lf 3391797)) (node (lf 51129237069845) (lf 35738221912093) (lf 1876069) (lf 3539303)) (node (lf 123705863938193) (lf 1613893) (lf 7449960495) (lf 116560312827956))) (node (node (lf 9887797121271134789636) (lf 10994736881380318601250) (lf 102762974726248130400518164) (lf 3293449)) (node (lf 117110136348821) (lf 93091568007182266614972436) (lf 121510733455517) (lf 3227973)) (node (lf 8117414157133615939732) (lf 139100906021021) (lf 1612349146718060582) (lf 3473789)) (node (lf 93469629776035) (lf 1026932878649892996) (lf 1007699) (lf 123159530176596))) (node (node (lf 3288604689) (lf 103915728511141) (lf 5973385289) (lf 3375385)) (node (lf 31337759301653) (lf 12953526453) (lf 9298167940976408625308) (lf 3391829)) (node (lf 12819095707) (lf 35738356244511) (lf 7449976939) (lf 123155503644696)) (node (lf 99517145063587) (lf 972891882211803272) (lf 15571026104) (lf 99517145063587))))))
set_option maxRecDepth 524288 in
private def p1723844 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x250e16584430b9d2506286850b109d1a6e34d806c87cf145c1f38472835301b40d4869b8cce1d4c34d493f8b76173249ec07100de0e4a460c5ef069202f446047458c021862336c7450cd9207e16081bd103d24ee0f887b4903f110440f493980de072446a834f077924de300863488a7178c229854a926b111c22c46c18c021b02499c5d10ba610a42c1840c926306e40e384fa925f108c20e83fc925b0d443c5492b83ee07a43d349298c32177c22a44ff888e11da27dc4ff080e13ea460c2dd0d831b044608618924f0b240238252924b0b3c19882e08a071134281847292471d7430a49218c0218e431a46418ea6190400246df8e9e1b7a48fc47304461b82438c51b0e1b21c4386491d8b5e1882087c08d0036043c024491b8e6a1a8a48cc2dd122f20a422c49158aee17fa489c4cd0c311bd637a8404913f176c44f482b86aa0bba35fc5ef091602e4262810d10561afa43dc57510f5244625b8624921f043441682dc921b0b3c19282dc8e2f17d438b490b860e17fa484c43507e9241e48188af0c312236198888c920b1cbc2a3453d888e11fc1e2845b10fe151229dc53b0a7a1fd2481c5ed098a1162480c57511ff126c2ff48fd8bbe1162408c331102123ee17b82e290c30f1443046ff86da0ba235fc6bf0dfe23e616f887d8bce1162354c87d0d5123de2f6861d11eb22bc22c48f387c61572158c2bf056201d2445c6150e5f222c397468986c20ba2341c7510d05196632c86888cd319a403648f1905a0432477c0df05d5194e32986a891db10dc03686f70ea6199a475c2ff05d10f4e1e985710aa1200e401823e8d4f1d44353480390061a9a474c8030dc9239e19488e68ddf1bbc20248e7832e0e9a430c5350a891d2629a844708b6218437e87670e912396263848891bf152c2f1845a8913122446f48e3887614ca470c3c510dd237e1e2845691bb0dac31448db891a00f408647178172116a2dbc5b70c5107ae0f5823e8de30c9c1d246498e2e101432486f091b3019c14446878e4a1a1a46bc8030d05194636086c30ca2194c3ae872f0c3a17742a341c5865a0b3c41041b5836a071246ac071057e0e4c1dd48d38a8e177430b488f8bd6223a404c63f034a202430b48d189ba11ba384c5f501720b8a111c7670e11087610e80090445233e2f7834705b519de1a682e88183001406086410ea619da466c3650c490f6e10883db0aa91d963b287670d79232e15b807491930b2c15c8074918f0b3c19282da918b180430b48c3859e0cc417088130c2d23063a8875c917f111c23a48bd87e601f41f648bb8172123416e85e708b522e63068310916f178431a48b58bba17842a588b38ff60b6a458c29b0526094a457c75d0e031d443804279868609e244fc5e10c311bb61ea85508d2f1bb420246558caa1a5a433c89f075a176c433464f8c9e1bfc22d48ad8f8a0cb43d6465b8cb61b2418948ab84ca0c7a440c389110122a6283863482eb05d4453c31b063e22860bc88a091270d7c31243218632054419042799126050212fc27904fa160412f48a589e60dac31241d984a6076412a48a39052116a448c8910f7e17c43e148a1852a01d2349c75b0d25227e1d6886505c522762d485529137162c25b8620839714ac299817b0395226621284230c41225e1b782e8912b12742ff4893901a0eb2448c5f30bea1f82447c6010b2a185a446c6070c3121e613e88790c2d222e3a3875e91130f542aa4887838e127408e48858ff6152a441c283050a10b40344881871601d243fc72f0e8e1c0a148c29102f201d243ec6530d8521ee24f85fe8d33196434c48798ebe1ade3a386b68e571d6c395487783fe0ba243ac36505d121ce2d8862290e3194438f486f888e116a436c34909a21872345c7550d151ace3ad86b290d7031417548698b6a188a431c33b10c6219e16c88658fd21b4a431c33b07451abe3aa86ae8a1f143c25a480d901a1a4a430c4470be217a242fc43f0805217621f85328e5b1d44396485b8ad617fa42cc3030ae617fa42bc82f075121562d4862290a720ec38d485188c61892427c06d080a19a43aa86ec909b15ac2a9484b89262126273846a908b124c422484789e61892422c4e508d5202640483ac8e471c9439148438a361d663ac875b0e39210606682ea905f20bc3b247398ea21ce241fc5730aa520f6263819f0a3520ee3b3876490730bec1d548378e721d443b548358a0e146a419c76b10631d44386482f8ece1b42363c6590d8d20b635f882b8eb61a02414c7050d89209e2688618838b071403a48258e9217a232ec06d0082199c3a9865c8ce3037c177464d80da19343384823899a146a410c1e905b5207e0318096903b0d1c0fb82da903715ac40b48198b5a08542a948178b5a154a40ac2cf0c3a0b74409c7ef0eb91c1632a870490230b3c16e480b834a202a407c809074d20363ad86d290170e9c30c88098da6201e3ad8758900b110c29747358ece1cd2401c7510da920060a3814300b2049409187ff800a01b432187550cd1191e00286458c8e19123fec5470ff71b0c3fcc7470e5d1b6e32c86da8fef1d6c37f47f5800a1014322874f0ddd1fce27286208fe3094c12a81d904591fbe32886c08fdb181c30b47eb88860b242e847e98eb61afa22fc35b062e0a1a22bc4570bb2117a25ec4bd0a06146a3f3c3d508d1) (ReplayFast.packedGroup 6 0x4920bdc17b0a21276616186bc93af081c17449d5861212642ff49d38b5215424e8c305093a216a4e7c303041e0bb24e6c6d50745272e27286248e4319ac39049c9860624524e3c56b0aa1200e40183ac938b15bc44e49c38f8a181c3e849c183260e9a3d7c32b0f5d232e16488ca932318f44c848bb84120d5417442df8fd21fdc45d41258be20be40f881250bca178c45182de824b17c40f88124937f139c069846a937b00a41ef48e389c6238a057c031015e04323ffc44d089e1fd23ddc0f101de1ffa3d7c323067a0d041a187bb0f5e1e34174820313060baa4ddc56707c60fcc1df855093730b041b383b8936f0bfc4d749b592c616543afc7f90ebe185a4d9c5070c61267e198899f102622324ccc5510aa600ac1ee8409087626624d8c4a10bfd26be16083610779258e2ca8962935b15142f18454935710fc24d85328d230c44189858102561a4437a49a985f602cc0cb88da934f17b422484bf132e18624d2c57111fd03f624085ed098a18543ab875d0ec2088c380872301f91d4e3a98786930326043c5486f890221ba4d1c36d01920bba4cdc5ed091613144cd86149343120449a418d824606340a140fd898a111c283890308ea03f428d499f85f2262a405c5ed098a202a4cec8070c31049e093897c93371d7438084569333174c2e582b90b89265e3ae870108a9265615388088ccf140449b453985aa14e433348df8dde14e43234741854a0e0c1d24689842a1a221e6c72b0fee0f340f988de8b37166c202c4050e8116fe2df86328c930ab40d083ac89ab192426a41eb806207aa4c9c1a10c9508f601881f3047d074e11f81d304790f2e1e5859c932306941d34195806e0654086498f8b521ed24c6c5a90f29262e167875a93130b4416981ef0c8e25ba4c3c329130b067c1d349838192260606d800c8de30e0437844b98972146a4bfc411081e115a260c7230a3912b62248127098225fc256437f83220dfc1d3497f8892129422c497d889212e428284ac835b1a6c0d6445385aa079429c8453058525e604e879c92e7051c22b8053077e00b23b6c76d0cde156a461c5f501720cce19289728553040c23b409d813a1f4212dc6f501e2193204ec7cb0ef60ccc461809c824b152c39987310d8e1c1416f85e70e2d03b601e87c8813b25e405c85f505f21eb445681e90e121af436286c305221c1435b87f912ee1f1c3e287cf0c4a25541b587c90f1603b4310858b055215942a3854f0bba14dc29c83cb0dde0f341678647013a049418a40ed889213044ae84590f9a11ec42e409d81720b3c12d825904ba1bbc37a86470c9a112c09280ed013925e631283690f8d25562468954905b1c2441688da92e724341c08972918725e415388c30f5925e64bc87c492f7194c11f4979817217d417c890d064a1fa43698381074924ee0f4893a92ef16a431046a98d5208fa4bac0ef0c8d25ce43283a692e307a4433496f87060e14325433386661ee2118c23107591d1e29a85650a8d0cce199874692db0fcc2a5896b8e561b8a4b4c7030ff2152a199c3330ef51cee399854a86670bec3e2862506460dbc1b887ad0f160a9c199873a8e8f1d1c3dc49678c1a0e0445449658b16258e0f6854692c306940cb879292bf088c33f495d891602cc263845892b718344544959817e1fd24abc631106720cc239468d834e078c0f7868c92ab15a41e288de92a716b42b585cc834700dc0d1810c85530aa402a827c92a316bc206494f864618924a6c44b08b1252e35686ea92930da431248c38b6218823b3c6d30fd220823adc5f501720b723aac20305d11d3e1b9874e8ea700343a8c0c905d51d3e2d886288e9b0dc431246f1854e1bc23a5c36f0c490cce19980b308f60bec1538197075a1b5436c86830e46043401e87c909361f3426388348e8f23343e3473b832e0eb4368883b0702183431a85010a0e14b43e64725884a0f7238cc1ed047d1c561b2817d85fe0baa050c17d014203e2388c1330635190616882d30c8d143e320831a826f04dc26b850e8de7220403a812f06391ba6258831e8d3b1e140f887948c8304e400641fd8c82191c34e86ef0b2607f2373c5a308191b762ba85fe8d9f181c46140058d9e0012348c6cf0d2119863678660880b1c64202406d8e3201b232fc7190cbd19ee3a7867a8d2f1d5434b46438eaa190a32bc7530cad006636e80188d5b1b7435646b98dba1ae2372c7510dc9199e3ad86668d971d6c365409d8e4a027233ac7250e2119ce39286e8810b1d1c042466f8e8e1cea335c7470dcd12b63b384ac8bd31d342f446678e9617a2256c715095910163798404813b19d404e40858ce60212036c66f00d9195e333806c8c9719ac03640198cae0062002c64b00092006199880087cf120c1f347498be21d2246ac06f11a9237e2f888de917717d445d4939857e24e229ec5f10a7919462f58650916b175445a48c38bde230a229c5d908a520762f5881c924b17bc49249278af2249a446c5ef111920462f78810910f0c24443494791fa1862336c66d00d9230626888c0928b0b4c16881ef0c8d190e32180048d930c4c36482da904b0c4c364c6bd05231d9c364409381260a42161c76710490ace16182b300e91a3605687fe8c8b099418c438f800a1914346438d871e01cc1c6487d90fa0b72215c42908560a1a47ac8f50c31)) (q (ReplayFast.packedGroup 6 0x93424985c7085e10ec4b589f5146f29ec3bd49f5841e273c2aa802907b9171e2e985c70ba125ae2bb82f30bfe0934249847b00b61f243e587cf078a17c41f185630a6a25ac4fa893f8b1624fa126c57705e6016c12645298aee016c17982c70bfe14a4126c24d0b9a174420f8445053701c451b424d8b8e174c536807105360932536c5c50812111451bc0910fe1171e2c185c70b8a29dc038824d916228dc1264a6b8b9a174420f8095088914a61638529049a094c00e804b00e21fac22185c50b06174a294c2c714ee14a422183bb053208b4004804b03b126b62e98a750ba117a633a85e892bb111c26880b311ed24a62048a6a9217040c23c461f8cea1cc230dc61d0eba1c0439689ac88471e2c1b3c3670f590b161a381f705c10ad62f88860828f1fdc4038928824f11b4235842307bd04162b18535078a1c0439684890a9602940f082ec8203187c2ea861a80b7016c30687c50c021dec082857b05e629ec3e8835314fa0b1415a8a9080b71dec082857b121629e453d8a9914da15ec1798507151e1f2c2238101017217d43e885ff058e29f454187c514fe1e2c167832306d20664263895d0f5a1bf43838223024e0b0c3638699117e0b840a380ef03ea016c29d4a8f8af60bcc5474a99820a1ee2080c4850c7204024a3c48b059e02e4262894692171dec082857b0f9a242c53d4a9785e62402548c881152201d2549c3830b8218ca548c175076d2a3e24b85fe94e70f8421285d288b3067c26384589217126c4854a6b881613e2493c35705d5240e05984d111e9215e19183590f8a259c1c08856913b0df4429474d86b20c6a17ec78b06e209563c5875105d20bac0ff8980820b15ec17985ff092e126c08282550ef61f343e585070c762a5a12ac57b020a0bcc2ff849b092e11ec3bd87cd0f961f44283863d034a095454885f10f9e083c44e4255896e131c3a6878a820b0bcc3e3857b0bfe126c163810503fe0bf4129892707f617442e985830b8a01cc14e825485fb29dc116844100e60a6412ac3bb076a0d8c0e64105858e15ec2ff849b092e0bf45358255008629ca080c507088e2a4c0828101151e240a1cdc39b10852a5e0d28a92952b0d044474a93890a17b42628a9091eb17b447a4a918a361c6c38e82230fee22fc07f89a0928f17d44a382e0951f277445f4a8d8bde17ac3e14a8b88d62a26066800c950f0a541374a858b2a23da541c57b0bfe0dac53e8a7e95030d8c3a84a7f876a0ef449e817900ea0a6414e825307f6174222cc4590a3529f61a983b511020e2402387f0920f17b44834a7b8f8e29e617b87b894ef174c2e8829b14eb160c2e24a7385d20bb41b180e3001608b40398299039a0eea538c807111d29be3e687d10f96180407e4a6d88f6242c3e34a6b8af6011c12a4a698c7a22a2533c0b50066043208ec04d0239299608c801b0239298e3ce8a6185ea1f1a52fc01f07c1251e36287ef0e0a1d744a34a5d89a22682092c48d0ad204923bec0bd01621df252dc4cd1085244e300891294b30bdc1d340e987c6120c28380e90bba178c4ab4825859e181c41288ce94af00f4247810c94ab0a5414c81de94a71eb448cc1e90f3921762fa89188923124442e4a5191fa1852527c36d0ce1180e301858d0c2d237e22d85e30a8914de29b88de949b24144474a178986285a525c11f02ee046a524c46b08d202941df888505c502ae05582dc948f0b6c2f2854a948b07c42a74a4389ea16bc3134a41837a290217ec2c705fa0932520c1af00e928fe2ef861c947b0bb400d804a9477180c2c886169473069431f83ac946f00740254a3583820ef2519c5771215199e41d8666946316f44274a2f905e2642516c4e710920704234853301ba106c1ef4a2b858216b42a885530ba6085c20d83dc94530efc2344a27834a122c262851a944b126c21f83fd0806007c024808d011e26ac29884af1265288e0d288a9021619643b848538c6a214c28d4a2181be212250fc109143b02a405b86428727060c1c9496b8a8a25ac1f64a118c0a140c508861894370c2c48a4a19893a245250bc6050c31285630c8617083212ec3774a13855a069c1d64a11900e1c2a507c70d0a2d2836337870294170bdc058819711e223ea504c4b708d5281e47d82db122f02d432048b58cd2192c3218641014e0b7244fc0b9113e1d8c3ae86c70e0221f244fc0b9113e18643ad85df122d04961e281248ebf0bd40f8854f116a1d7a451c8a305c528161c18385109d280e171894505b9241e22384c5120d210e421861891af20ec4904837874e235c08547598eb2186222cc4590e39157e41b855e813302640794a018e460f9c22a470d8e1a11ca4ffc67b01e527f606c821505d927ee2b5855493c70d041d249df93be264244bc209112d198e4f1855080bb195c331805c93f30dc417549f38c1227ca4fbc44708e527d61f6855b0e6a1b824f9c60b109d27c606882ea93df11cc2f1855a93db137423549eb8bc61532416c0b9105927a62b585510836279e2e985cb052617123a3c1f10e8d27962b585a90aa2154c44c89e380560f7211ac5630a6a08d24f0c3e30ab5277e43282dc88b31fdc22c4839834a20e211ac70b0e1e1cac335866f0a960fcc11a855c81d3156c39e87390cea1dac23985df13650396072800701d127763fb870a93b721fc22a41258172) (ReplayFast.packedGroup 6 0xedc3e788c9071616543e289c3066a08843e6863914dd09c6163879c84430bfc48089d70f921f3c2238487150903f606187b901fa0b1c15c82cb0de61f1445680cf02a727d43e840cf8f72294c3d680a5096e17bc30e8925019e1f3c362858b0e0a08842b585510f96029425b83bf088e117207ec7b901861eb40a980a5096e03f413887cb09e6119c26f87d1063e1f1430e87cf0b3e155a30ec3470b2a07dc067427181861eb40ab80a5096e17d44fa87d1068e0ef417983070612294c3bd82d902b71b1438289a081fb02940a980c301fa055c138815b0779137e27884df081909c60058027077a0c1c184821d01ce08862b584670aa1056e0138307043503f60f087b90f5a12dc2c580fd0fa20d1c067831f0f8903f621489e8819f181c2f7861c8187056c05284b70582033c06187c501fa162c2d885ad0fa2270c3e785eb04420a0c0f082710f720cc430ec92510261872138c0c904060032110c5b10fa216b43e785eb0b16055c12b8221136e1ee2110c4b7059e0cc430e875713720a441be831081fb030c06782c102ae056c143828903b6003406489b9077a0a5418382710442161c47240c3819e0b040ab815b01860a1c1448265001a0324130826704ca0b041de83070442171447240c38b1616c421485a30fa2103430086e909be136c13287cb0f9a003431c80c301fa1dea067c2c102ae056c00480db019e0374013801b0f721dec3e58289050616b42d187cf13720ef414a830704e21e744408125103e1f22512c5850631286650687d106460024003813d0f8a0cd419887ad0f72084c4c082ff05e128361918a0b8c4616bc2d0840d09c21892503c8cd13eb188c52189e989c2277e2d0840c830704640c188c88c1f14d43ce87ad0aca183a46bc99111ae1b424e7c33d0bde281a48bc6010c06231430c85930976213a071c33d0bd61fa440388fb05b6245c07149cd94b21b4441d8632936b018c14349b1899a067c283848310a51a6e0f781e30c8d06ae34d81aa934f1a9c4e6498f840625f6109800c8e3315a438c46e78b661b9a4b5c4c7017a111c23e885c917f04d425a475f867a1d7a3a3c5ab13d10f9e2f9874682e713142f686390c0218643ab883b136611f411184470a0e1d7438084550ec21c8c1f388a9051e22fc0b9851b0a2e020420788ec820b17c408244538be2114a30dc5ed0c351d7e2f7875e92cf0bdc4ef48f98bea23e246fc5f111bd258e2f68a50913f17b444f480b8c7e202a307c5eb136912b630784ac828f17b40a3490788fa241a416c2f91059254e19d8a0a91870bdc46146f386a21bca162c5ef0589252e31f8a26923f15d4512490b8bd6258a302c605134d192617d86488c0717ac30142b58ac60ad2479c0fb0199239616089528c17182c4be43d38b560f4a465c63d12cd05d60378174892b12544df486f8b62263a430c295053a162242cc36f10e5215e4a583f48e7b0c2c50c4739878a188c312858b096e276c43047258a6a17c422383e308fe0f142ae8a0d08b51ad623f83e3088e17c429a8563078a152c3948731044619cc382847707e6116c075802f014a046a34fc0d5041a0bb22edca4b01f1171e2b888888b1f099c18f400f801e030207bc1330e22028c0c180f68a8f11142e545298b4e188a291c72f0c39143e26b84e3081911be4448249080111961f18487020e19fc34082230fd211dc2ec82dc882b122c2fa863f098a0cf444f43ab8daa0eaa1c4c5350ac6151a171c389063e076c13742d985b2176c17141398272002c003840b0a1e2a1c18f438d8d8e1c9a164c36b09ea18a215bc7b905530be43ce42558ae6216410789cf04aa15542a984650e490956014855484a302cc472424d94e21da2120c22308e508961df8554836310d428e418986b604cc0b140f58ac614d447940e38bd6180c50a40cd8a5215dc02d82f3049a0a8416482bd146e232c0b380e3044a03d40f081ff041a083c3bd857705e617fc23d87c90f9e1f1c3d6800d048206241df83c50f96124c06688410f9a11bc28381a50c7a171c25b885706ae1f444e185eb1085062617985770f8e09043e785350ac60f8c2ff847b0362156c2de81890b2e152439987310d7219cc13e841507d906c639b873d0e5619cc33a854b07e61764154418985e615dc3e382410f9e158c1f185ff08f608bc2dd85c1031208ac0d881d50d6a09ec2c585950b961f4417e86230c4204f429185c70f990906191833f04a906c63728831117a0fcc4a0890a83131a7c350869700da142c226891f117903fe1e183c90fe9038e2bb8529146e0bcc12682bd059217fc02d816701c603d40f0820f01fe1dea0a8c3c50be2152a081c50714d2177c23940ff88f61f241f187cf0ac614d407f855d0f961cdc39e873909261cac33986750ed61f34281850708e611e42ec85df0206152c2a383f50f8e1eb41e1858f086a18f4549884e81ff0f8c1e285f10ac614d407f40f5947a0942071c5770a5228dc179824d056e0a842ff847b00b608b4120800b001221dc17680f5014a1dec3e483e312d626c407187cb06e20d5c0d88151088e1f441c685ed03121404239870b0fee21bc1df83c50aaa1f3a4b5c47b0926119406f87cd0aaa1f1c2e3c5070646069431e87cf0f16215c3e886010bd6296a07fc55d0e6e1cf43fb867510de03fc27f424d8aee0bcc2ff852900b6))) (q (q (ReplayFast.packedGroup 6 0x30c0328061029e021c045806b0f9e04bc029858b0b3e2314206876302721b1c00682e3063e0b640ee8a530ade093a097c2cb077224f403786390f9a201429983090926039c09c851080d70d1c17981f705b21fbc3ae888f0c721f342998221061226ac249879d0ef61f2409287ca80a715ac2e9402381861892004c0c3001218943e8400982a605f409787c50f5a0cd4004860d02a60ebc1be802305e6029406182cf10221af4148831302420584010806b081210b421085cf02761712004c7ad0046054c179812f0f8a029406183b905420b1c464879d00a6002c00481310fa20cd417f87b914a60b64361865302b2059c06984910ef61f2401e8567047d05663d6802302a604bc3e283b900a6030c464800902621f444e182c705fe1ee40ac87cf14a605740b0806b084e10b44e341678612039a0aec7cd014a0bcc19a82d90fde1d7436286870d7a0a442f782cf1192059c163879d02420c5412e82590c721d1436784c509761324184856b0b161f2c427877b0dda068c24787c882b30ee4163879d014a16540ac86c30ff20f9a098c62901b616bc206806b02620582029c2c70f3a232415087ad0046054c179812f0f8a029406182ff06121ee43bd8a5302ba22b416c87cf0d8a1b0c38286b70ff2014c00680dd00421f2c0b0895502621f244d587cd03061f4431480db12a1060e262861c80a7008c3d680c3000e027c0b0805300d609f4216859505921f420aec56b02ba003410d809f02c201ac213842d0ab105760138029004215640b0859f0b5604c4206412f82a6008c3d680c31102282c3e8815d0f9e0ee446482b9025e1bcc0b0802100d61024213842d04de076c2ab415d85e602940ae817d85fe1ee20aec59511020d1c0fb82d90d861adc1dc82a1057209ec12b86f282a7054c3e28881076d054e0a983bc82b30b3c16241538c1a008c3d680c305420b1c464879d076e05fc0c3816100a600840358427085a1084164852f0fa21f3419a863902b217ac2ca81ed10f1008e061815f0046054c0bf83b682a723241de40238186057c0118881025e23241dc40238046030c0b2842d05921f443d687c5066a1f1417980c302ca008c210842d084e014c0af87ad02a605fc1dc82a1058e1e7417f87b90bde071452986c30d6e09f42ca8159938e1f3a0a9c8c900ea0ee409dc29d0b9d008e061815f024205943d6806b000e009401188c907720ef41be888105e61f1409d8a190c1a054c3e882ff04421ee4529882482a721544688a070f9e22443dc81f7059e1b22011c0c302ca0094011815f00a604bc098817f143210343e287ad07720edc15082c705e61e7406d87d105fe1ee452982cf0bde208436186b704fa162c2ca85570f9d036e2d08628819f18d414786308187033c3dc80c302f9033e0ac80cf02a6030c25b87cb0442036c0c182630ef60aa447c87cd091605743d683470c72227a0aec0db11f21f340a980cf0f9612dc061818304c61dec110879d058226e40ae87c50c72267a0aec88100c6057422f84b108521032141c1210cb5098e1848263077a0edc3e688c905820e2c4568172830708843ce86110ac215d42b587c90f9e0f14092877b06120ef41db88c90582060c1c587ad08f6270c45685950c350886183822084c70c2444a40db8812054c308840b09ee033c06d87cb096e0a0c51a8309060e17e43bd891f0f3a098c14fc7c9024a1f3a141c6010f960b1c160879d0f5a10743e4829f08fe159c2b58282883b2404184891e853f0b043d682c70f3a1f2c3e4847f0ace098c141c7cf04d716541e2861a84c7167c4cc4159819e054c2f784b709ce13c426f87cd01b6098c31c86010e8a05643ab82c7058220ec4d9860f0b761f3c2b5859f0dda151a131c15309ce1f34165863902b3033c1dc837d02a6137c06d84e70f9a12dc0ac87571076091630088a882b317bc3a240db86620d1c3e287ad058226e42d18267136a2202067c153148206bc46481c10f9a18e40a68159037a17bc30884b701b6102420584f704d61f14167888d06621d5c3b1883b0d8e033c1be895a819f170c20483b505e60b6c12282630b0a033c529424583c2170c14f82830f5a294c0fb82450f9e2224535426b910209ac18e426d8aea15dc3e4879d0552295a06dc153148206bc46481c10f9a18e40dc877b029a062c25b84df0f96122c05c80db0b1603f4340871d0a3e10bc13685d1053a0a5c1da831d05e61f14198889e84db02e42ba85770f921e7415488da81fb1fdc403896281b7054c26f87cb03721dec0e087cd091629040d788c90c7205340ac81bd096e036c07e815b8b9e17342ba844481fb0a7414b83b5050e0c7417988ad113d036e52081af1192054c20e85cf052e10ac40f40cf8b9e17342bc84448187036c3dc80c313ea1f4440f840b08121f4406d87b901fa030c3d680a5096e033c27b80dd0196119c00681db04da27ec3e2861d0f9d033e07e85870b0a036c3dc80c30f5a0d1c05284b709ce250c3e580cf05e60c1c184877b02b6294c384415b8bde056a067c0db0f72030c3d6834702ae0ef41db82c71102033c3e2481f89be1f2c40f87cd11f3136c275840c903f1eb41a381728dd31fdc47c4221858e0ef206dc0c30f5a055c05284b701b503f606187ad02ae029425b80fd01b7036c06f80d101921dec0068a070fa21f2c17f89d7077a) (ReplayFast.packedGroup 6 0x13d6346890c89e3064c28d439187221e6a270c601136112ce397854e892317d40f883c5114510962fa842488e305cc3d144678ee21da4363872b148d117e43288c6887b111c3b4876f0fee19d4500442d930e20bc46544278c0213342f78842884b111c20843af8bde0eba210c2a712e1107e05e86011182179c47a40bf83d2107a04dc601067a18f426286190ec61b1c3ab883b05b60b6404d82d1017e190c323866912de1424490441f85ea231c43286f0883b20a416c403f87e622f401f4411817a11620e7c32310d2188c31285a50f5a073c1a2878a8817241430b43d9823e11b400f812687af0d7431143cd89ae24ca1dcc7d5064a1f4a0e7c4e109ea10320bbc7fb0a99058e0af816302ee02240e743b187b210321d7c11305b50e46192879e871b16844a8438b856a21fc0fa432d8fbe13b43c8431f8fba0c5e43987b0862b0dcc43941f5891a07d2171c38d0a310b26272826e856715942b187a0851f24ac49d879885031ff416d404f809e1f4213ec625012e188c0a484d9081a169c3c3427b86be211a014c469005211aa137c46908d622644de426d8c4616c43d642638c4616c43cc425d8692095e3e380090f15093e36082da8437162c3ae812e8403146c208851c83bb0e040ee41f5878a1c5a0eec325074d07161a9862282ff08340bf41af898a227a0c1c3e308e5018603082d882ff0354178417d86e227c20b3c01f009105964a2870882c307a416c415d867626120adc35905d5056610a882a82a7222c15a412f867a04ba0a7c1f107ce1fec463414b83e222cc1f3414989da189209dc201107d04c61818876825f18ec46241138d861fbc3fc875d11a5039e19e817281b729843dc4063815a190a027c33d0f8d00861ad86450042013c0bf82b2809f09941ad831e8043018c132804f06b60082031c265009e0d6c0338063081a220418f817f0722295414e82810b11030e1018a4e817722a43e640b787ae037423640a98162065c43340978c4610a4312408b80762422032c4dd09de1032030c0bb0c81013e1ad8135115500b605b83cc803702a44a640098012062c0dc81c1037a1dec3e6801b06fa22043e2860d005a281c3e88639009e1f2c24584c500a7141c429404f805a002400d83b111dd00b63dc8009037a006c44087c50c1a290414e829506fa07043e681af1192030c016858b0c4a1f4431c83310bde185c3ab883b115100b630687cd0c52173c2e687d10ad615d42bb863906621f3c222860f00ce0a1a00dc00903821f3406180530f5a25243e88639018600240c581b9038206bc464801b009e00b402987ad00c2078417987c51292270c17f87b9059e1f442f782db0fde1d7436286870d7a20ec3e6877b037a251c30b87cb0b1601942dd89b280cb1f342e785cd0bfa15d41368445014a106c238406192921f443e2833102f9014e0618009038206bc464801b009e00b413981e105e61f143e682ff060e1ee410e82cf065a15ac03088550b9a1f444e185bb119e1af431c883b136500b6004804f05e6006c3e281c1018600b43dc82cf00a61eb445683070f3a294c03086290fa2233c36187f900ca21343e740658b2a0f9a030c7c5059e0bcc3e6858b0c4a1f444e185ef119e1fbc3ae86390c2d014e00d87c5005a1ee4167804f018625243e88331018625243e885ef00120bcc0e081af119206f452083070f3a014c3e781f105b61b0c3fc80610b160f9a030c28511b20a5c0ad405391ca16b414b828480a313144cf402d85fe013a00dc01b0635008e2e8841f0b99006e0048a41035e232401187ad03821f340618135005a013c31487d10c0218e417f83070f720d1c02885cd0ad6006a028c6010b86103430787470f9d013e00481af11920ed2016c009029604cc09a8149148206bc464802303821f340dc81bd0316030c512840d0b5616bc21287d1076a0bcc17f83070f72294c10e804f005a00341348318809f1dec01780510d7e1f2c24b84708047098418e8135029600863738286801300244dc802100120b04061888100c6058422f81350dcd0086061800912921f4416087c51386008c3dc85ef059e0cc4010816502be018c09083b9077a0df40bf82f3062601d4366829d0fde0b6c11088e50f3a07c43e740218012030c4a487d10f8a270c01187b9059e0cc4052804f05e62044029806305820ee435e837d00ce008441d822106121e743bd80610f9a26ac3e480650f960f7409287cf0b5a271a032c9ab092614b40c38075053a239451640538d7a0a440b0812106260df44dc404f80120b041de4023936e002200dc60f0f9d002600480c300360594032815f0596008c3e880db0772103409a893c80470024061801b02be01bc011880509661442011c6010012030c00d816500ca057c16587ad0f9a18e411083b9077a1e741be893d05e60bfc18481350f721dec20683470bde15f403587710ed2013c3638807016a20843208a148037002416583bd05fe008c3e882f30f7218043d680a500120b2c06183b906fa24f40298161013e04d418b801b087a110c20687cd0afa18e4027806b8c02018631c88a8809f17bc1a387710ed21b1c40382d905ba28540fa864080371ee405282cb012e01ac089801b0f9e039c0068061009e021e24b87e680c3080412181de80a70bcc3dc800905960ee449e80230fa217bc3d68347014a)) (q (ReplayFast.packedGroup 6 0x2ac1c086c905d60d543d682a7075a1b4c4038101152a162c3e784b900ae1f22055c343033e180431e8459074d0286001801300c618f43e887b90c020c1404d87af0d9202ec3b887690db6201c37383a50a5e1d043d682ad13fa1f3c2f589168007004c001800f8fa2097c3c540038026018c31e8451020603ec09e80ab06fa0e041c283830d92013c3e886010bde02843d680030da61b543f488070d4e003c30b8a950b161f3c25c85670f910286069835b004211ac23684df0e22099c006831d003e02840a68116800717bc31e87ad000608343f781a70eba245c51d84ca8157018c0698013020618f402787d10c0217bc1228769100e282430c40038bde1eb452988210006030416c40138f3a18f4031801305e6036c05587c50d9205f4465878b0ee2067c19486db07520a9c42c87ac8027018c00985890f8a1b243dc842d060a05f43c545898f7202ae06c85fa8027018c2c486c90d9a1e2c19d83810a0e03ec02b87c9002617cc3e785a90971004e31e86c9033e0cec2da86d30fd20e0405580130de516d610686f28b13141c31e85b50f5a19143e2842d0b121e2a2dac5b50b86175422cc6d1107602ea216c63d085908660cf863d099a0862202c4130809018e3e380630f390416263819f0c7a214c2ea85df08b1018e03187cb020604143e8834302e504163a881050f71076e0ed800c820b0c14263863d0bfe15ac2ba87cf0f9204143094751833e18f453185f5067602f419984210f8a1bce32287ac8d7f19143c346bb81a20c143cf458f872e0e7e43987aa873721cc3da439786e20dcc3d5411981a20c1408c42078266163c20640638f961e2c283806305e6036c0be87d1098a17b423e81598c0218f40ac839707350566300863d126e214c3b4839f1339018e23e81590f9e081c36480630d9a1b22103c5f10c7a081c3e884c5126e1da440387450646013c3dc82af81a20c141754207840e1ee4068830513f1081e2f882ae82b30564364820700c7018c3dc809b81a20c1449340638fa217b4262860107060e1431e804f1086069c4b786690136078c0f7869b0c82018c22fc44b10b9081e364835f10a9056631e82070fa213142f689370ee21da436d88070dce1d143d6804f06561ee43e280d102b1081e22f80d1060a0dc41788751040d0abe31e85b5062a1eb2036c06d0d760aba309c5070d7d167603e851e880b10142ce41038932040c3e6413f827e1152081c1030f8d17ee182815a88b3183422c87c5014a056a081c1030bf508661a182188bf7127c23d878b033e18f43e587c9098e141c28d871b04460f8c28c4219901e1d12081c4990205081e10382188207040c3e6443d8c261152081c7c70de6127c2fd847b0f3a18f406d80d10f961f2428389f90fa213142f6843d02051bce3ce85fb0de61f1a3cfc36d05d51e3619182ea8de71f2c37987d101ce05cc3dc832313e11bce3e58447093e1f2423d878d0d920d7c42a87cf0de627c43dc46f3878a15a4379478d82fa141c3e5845f8c7a1ee42fa85b50f5a117c439476786721d9c2e146f38bea188c312858b096e276c52246ed862a1eca373c2a713c51b3e0f0854a8d9b0d7c505445f86be0dcc3e2845f0f5516d619c860e810716d41eb407f80fe020a10cc21900191b261c087c48d83049c015846c81830b4416980c08d5f07dc16c465b8be223822f0c5790d5d1776167865a83370bd40cd42818be617842ee8280820b041438f46bf88fa20f235cc7e504be1e522c4c5b10b111ade1ae87aa8d6717cc46346b1874e1b44369883b0fd222dc16d46af8882100a12fc33b05ea18f42f789130ec6066e36d86c70335004e35887e90d660cec17a82a703d2183c410838312de0b4402a825e800707a415385ef05ea18f410681a70cd21abc00187631476223c265400380061b1c35c801305b119f617a833903d2170c2c3c86505b1066e19d818f0157161c16980aa831f1d040c783a703360eb2313c5350aca242a2b6c3d50ada0ff22fcc35905d1162627984f586e6189a009c01304bd132e31e852f0e8217bc30087450c2e132425d859b109e069c10640578906015a25cc56d0dd9020e041851c801f0a9c0f48821047e0b6416882d3001d117e31e832511961dc436d86c703ba1d0429784f5118d113e28284b8841b0ce42c441ff88be07720cec329064a1e220a2c1ff041a0032081c921072e05ca02bc19f0a0e0f8c31e80570ee21dbc36d86750e460e9c297847908e606742fc4057833e141c1f1863d0d6e11e428184730206177c2278385070626cc07985bd0cf219f434586970cda04b426580570402051434c87268d6f067c283863d0e26088c36d871b074e14bc25e819d04020e0c42789f30b7a26ca314c5f10c511a3629a83c513b6152a20fc4d1083d196e4ec88c68c8b0d744394629878a08d20c9c6010a0e18f43a2884314221d840c981a70e46213c2188516882317d4208461d8bea1fa43fb887c8c3721cc3c3460f854e0e9436886d310761fa445b88208bfb0e941d382ad035517e622789ff12dd173e2d4856d0aa5170e19c82a7074916be1a581728b57067c1a18a5a8b130a9c1d641b1898e02f449a419d833a06c20cdc2ad12dd063e0c7819b0c95161e34d80608aaf07a44108a3b05b2151e16882d312b114be1c289c08a33141c4fb406180c20b6a27bc8cb0f19) (ReplayFast.packedGroup 6 0x200432186950e02006a008c0c900a603f41798303029a00443d4809b02060dc43e2830b0f09026e07e82f3029a0324181801100a61ea424f809b04c500460a680fd05e6032402980110206067c3e2410386b20d541ab87b701361e5a008c14d0c7a03f4179848b019200440f082ef014a0eac08281290206131c22f41298c7a264441c827704d9041602987d081fb00440f082e900a6032407e87c5025204c41ca8003020a067e3e8830b097104163c18775020a10b43b94131825210440948395000604c2094c0fd0f8a014c094814d0616067c25c87d0833f00440f082e882530e5400182fb0ef503f60648053002207841ca80030bf20ba43c1835506ae1edc3cb842501350326029801107021f1406483030fa21e741ac885504da07b43e740c983c20ba41ac87d0804b16b42b5855911b20a2401283dc80a70e54228807d0f720044029814d0916069417984c50c0217b40f0863d0606032410c880b0996214c191832b0a0a1f1417780a508aa04a4086867f0d021a0c41d87f701fa1c7c31984570a3e15fc2a1840f0b3503260f086c902e60c8c1a0834305de1eb43c580c9004226020a6c395033d04a6245863d075608dc081883880a705341ca8003025100461ca84510022014c3e844258f060bec06687a88347082437f4053872a114403e87b90006014c1798129082a014a08bc32306820d0c3c687af05d21154013842480a70e54001877b072a1144029807d0f72045c0a6c437098a17b431e871d0fee201c3a2878d014a268208bc48b07021f141be84c50bda18f4181879d086e1c9c38e8659100e1d14191834106861eb43c58021022e068c05282ef0e2225f208bc63d098a17b43a283410f5a0d0c0d28381070a0e0c31e8117029a1f3a21bc5071295014e1ca8053033d04a60948172884b22ec43b875280a7122c262863d0c020694029414d8ad62062094c3430ee60d043d7878d084a1dda08bc5ed098a180424586690d16045c38d871d0fee201c00d86150252164c2c6860b109d045e32686fb0bda1314300844f0a3e045c42784370b1a0f140a68614822f17b42c981171245132e30083411015004600887cc821313fc4af8108802301040cf801106b21f1426584150617131c0598381034a122c31e830b11cd132e1b8878a89730dc41ac87c507020c8c0d2863d074e1b4441d84f68137131c05981a5091618f404d4011833e004420ac2fb082323cc3ce4011833e0694245863d008209b4208837d07021f143a6812108be02cc263833f082a050c15386950d261a0c380871d021a004422b4411834a122c31e845f0166131c04dc09b06171044081c6d90e460694245863d02060c2a24fca0b0f09117e505878a875706940d182ad0d060eaa22ac7850f321096010898288231b5436c86830e46167408641038c7a142408188530e3a1fdc208430b8916147c22786d10da61b5441d87f70d06122c086845712fe0c2a20ac33f075a20340a1430b87d20c2a208c5d511f9045e2078413022d0c2e21b86f90dee1a5c32b86090b7d0c061538718808301f43dc401180220102098c0cd0ee904161b8810506e204c44c1410586060baa042c577102d01f604287c68083122c22b851f021a01f44bf83e9086e010433086fa818315cc082408581821f2a02fc601034a18f44e782d90cca25bc05a8649055a00dc36886d30dae202441d88070e8a28542648a3b0afe017c31885150109039e0f881e90b3503063e680c101ce0bdc20a87d081cf000c3bf80e70f05030606087ca84cf0bdc15381e90746219447d412b8892112c09540c181821f32127c33b067209163768792818318f40cf81a511861f14122835f01821e2a122c19f0c7a069424580b905ee0914488861d0e3a20d2122c33b0672069e505861a833f000c3bd417f8fd21ba20bec6d1107622da080c2d3020105661ea846c81d7126448a400380061f32055c81d1026223a001c0ab0006126450d40ab8f9603ac19180ab02e61f42075c0eb0f8d053608b875c81d702ac00187d101d6039c3dc40eb861603aa08bc72d0e0227ac22a41058b4a154a081c50909e10406056845e81d721dc435817f001902ee4638765119502ae00187c70f960c2c05d87b901560bf4364891508f6141c08240bb80060c2c3e380bb0f5a24543e585f508f6127c3e480c10f1604043e781f701d504063e487cb07c6146442a883106be1dac46587c481d70f1429a83e30ac6152c30f85188177000c18580bb1229030631e850708fa109205dc7cb0f8e18f423d8507088e104418a878a81570c041ac887702b61a7c062800c8137067c19f83a68007000c3e640638bde093a02bc6c105d9000e00187c6802715242eb854e80071e7400980630c7a040c00182f301b61f4406c80570f16067c283809b015617642f587cf08da0f543e4848307c61c3441140ab81b61b2417982eb06aa1eb428387d10686133431e81591226120c3ae87c90e5a11b41ea80a18c4e1f3a04dc343099a180431e80bb09c21da43e488070c3204042f5858b09721f3a02bc7d10c0218f404d86c901761dc43b4876f0db6201c33a80570d761eb202bc50701361ebc364860101b218f41538a9507521f3c0c5811901d611ac23684b707aa18643e485d9090611d2001c01300c6000c050863d01f61f443dc878b01b20c140cf84cd0686)))) (q (q (q (ReplayFast.packedGroup 6 0xf2a0a6c1150022002c0a3861102321e3c0cb8037063e0d743d84037822a00440b1800b028e04fc3ed81f1026a1c2436186530d7a088c05c85f5054e099c210862d070607c40b182b3047a08fc11c8037044e111c24087bb08e90456008800b027e04d40a380b90bea058c228848d024a00f44f2814d0f8a0b3c48781970f2a13b43a7814702c60044005813f026a02e401e85f5091a049422889e5029a1f14167890f031603ec30881970f2a13b44bc828f0ace04520a6c119029a1e541ae828f12a504fe005845113ca051c3e48011001611440b688910f8606043e2813f141a067209fc01103021f141c0860d0c22061c2c787ab0f1204fc4394187870218341e28569007a12340b180110a260a9c0f687190d461a9435586a70fee1cac33986d512aa153c1fb83a308a628742cb81a10df210e209fc3c50ad200f42468395027a02cc4d483750cfe1a04342827305221fdc395866b08b612b409f83f70bce10142c0831083030f142b4848d02321e2405989a90d021fdc39584571136237a0b6c7cf030205b422f418186e21e2c0b6c48d016626a434087f70cb5059627485b682bf0df4364874d0632189431180970962161420641478022002c0b18451028e27943e48567026a17d43e781f1078a14d42a587330d8e0b6446380bd0f8a04643c54147801611443bd89e50016051c008414d8c46189404b85a10251051e24e87b90f921f3c18285670be2111c23f86b50e7207b41b787ac826b0c8c19d833904f904a626c840c823313b44494115807a1c2441686c3074225ea082c6c50ce626ea005c00b0fa103ce204874680bb0cf431d85ed0e0e1c04363875d0eb61c244628a950c060b4416981fb03f9002e005879c805b1b6c08f400b80160cf42f6801102c6114402e802d01e502b607d891e805b10fc24d8575120218ec1ca891f08060f4c08a8045015a26ac2988763095e13f428886db126600b4039818703020b34364835b063503ce008890105ae11441ca8077061902b621f8575118a1d142c584b70ba6172c4d58293036901de21f849b0aea24041fe8403022a297c49789aa80bb002c03b805c813318ec3ab876310761b6c49b86490e82143432540778f920cf431d85ed02c61234092803d0f9e15ac08286db0d8e09d452c874102ca0c2a02ec05d0015019e30080630c3217943ae872d0a9501763e48163002202643e7805d067a058c31d847f083e18042f680110a260bbc4628745099e12fc033859b0afe18cc3b8876f0db619d40b6810280bb15ac19e863b08fe107c289837d0d921e2c2b383e300ba1eb41ad802110361c4410b800c80bb0e141c1833d0c76107c02e80770da61b8c10688bd0355026619e863b0bda058c0f882b3078a1d7c23385930b1a026449b850d0c760cf40b183c50ebe16342c9847f088e124405686050dde19ec1f180f3023102661e2847f088e0e0c1f1862908ee026423940778c0a17b43f48807028e133c2ab4067867a17b433e87671476151a02ec1e9054e0e141c1833d0c0218ec2f683bf078e0f042a8858b025e21e43b1805d0db601dc106400b80161e72012c7ad06da0084119806705ce04d426d815f037e229a005c00b01f6004448f8024823f0e9c016818b09b626aa016c43f0aea0e941d382a1031624cc4d54025801600b43dc856b004a0d04064c8190f5900962b581630192120431d8601088e240c2f6816308a21e2c3e4856b0c7600f408286db0dce0e943d682a1042a0db401240c9890218ec2f68383070a1f242b3803d103204143d686ad054e07ac06441058dd61d8c4dd858b1189032636d86590d5a19240e986690f76287a016c00b005a1ee2033c78b06ae1eb4010823304260b9c00682630312019c103402d8f9e0acc01687c9091a00f4064402d8f9218ec2f683c5029a00f424084470c020f8c3d6862907e6041427f86e10dd61b8c3e2883b0db600b429c8a93023d04163e483c50a6a17b4068810507c600841f9823302521b8a064c3c50bda111c1f183f30dc61fdc39580c8823f19243dd41198c5211da005c00b081e0042005c7b90022002c4808305123d002e00580f9860a1dea005c6010c7600443bd800b01a30eac3e7400b893a06ec068811f02320abc176836d003a087c026800b00de03e206ac0d500190eae3e483ab0f15103e3bd89d10f710eae1e28104861706444c94225844a0fca13ac6db04e90bbe3ab876310761b6c0b6893684ef1e6422a882a82cb05943ad42758d8e19243ad89890e11098e26d84eb040d08ce3c589a3130220aa0b6c741074e05b42fe41f98ba2174c2d085c4803301640fc803300321cea0b1c41502c50866315855a823f06ec068811e827f151446f85e50bc604fc1894105888e11fc08241638466058c10c4237952a16543ae872d056908ce0668219872a1dec10c80db94c6036c3cd42198022086454b87c88433004424e82f310b61f3c35a81e105da029405182330f39067e2b789d28133143428584470d2e250433c88bd0132193c37141638e7a00420a6ca950b2a07b425941058bda13444cb8104826315e442f41298e561b3a082c5ed0686209a081c44708fe060a07ec075053a1742064c43d0569028e2b18724813705144c7879880a718043658807117209d430b40418266058c05140118f9a00441ca84510081006e15182ab0cd2) (ReplayFast.packedGroup 6 0x65c0588587074d03de27381d28137026c3e840af854e200a04dc7cf000602bc19587c503e603ec3dc834306820c8c08b83030f0a115413b80f7013507ce057832b0f8a06fc0f98002842300840a5420d80522a2a0f9c7b903e61f240c487cc83e70d0c1a0802586461e2c01288ee831300f42428507034a0bec300863b0aca0f8c07485bd0b82076c218843503ca281442780f10311079628184bb10e1076e28e872107e9052e2738849019700a4065800c815f02bc0df80030296076c3d087bd0fb206ee24281ba83b7000c243879d0f7206ee00181bb0606076c47981930f99076e364878b06ae23ba0ddc5eb01f21f320a5c4930f3a245418187b881f31804283814a815f06fc3e480030bd602bc3dc878b01f2037c0d5c84b0f9902be05786010c760f8c24381e503e60bec2f581970356185c3018a170a86164c37787ff046a191c077847683571d5c3b187350db608c407a40f985f603e40c9c50711ad02be1f18487007a159429a82fb0c76065c40182a5055a064c26184d3035619fc35180af021608ec11387ba835718ec39a883b0ab616f44a08a05126d064e0cb8487007a0bec2f586010c7606ac3a283c90eae1d8c39a86db0cb203d40c7810b044e25d2088c593032503fe0b2864113b1019e17b863b03e215a4088803d12a6064c0dd858d07c6019c26a84a508e61c4c41886db0d8e1dac324816512de24da033c56903e2019c031874505a20b4c3ab80ff0446142c23941bb822a1cbc1f341938bce0ebc031858d094e1352088c5690786164c3af40db85f617ac1a085951329015e2f58595149900ae015800c807718bc2ad4003872a1dec0dd877b037e036c1ca800303ae1f443ce80570ef606fc06d87b9072a000c0ed8193072a000c24a885b0bde180419e863b010e11ac2348111077e14b42998501085e1e2c3e4819b0ace0f8c37587630ee20fc408a8745142e24dc318803b0afe1064502420b8abe18ca06dc0db0f9d04d62d887f281b71dec09a80da824713940914135872a06ea06dc20b00ae1dec0df87b90f3a0e5406d800303b6083419d8135137e1e5a106c56503e214d43e884e50339082e3bd839500061cf43e780570f720e5406d879d0a6a15940f8877b037e0e54001833d03b606740c9c5ef0c020cf431d84b709ce18640c9878a8247048c1374207900e154c2c5811483d7002c3df41db893a000a0ebc4e512ed074e29a819c81f3120c07c419383361d8a07cc3830c7a159c1f180e901f216f4264819281f318f41f180e9030e16f4502808b11d2284a02bc0f90ef606fc1ca80570005009e01387d080af126406c89d11202015a0dfc00b0f9506ee39e8002836b038454441b188321a420d5c5eb0aca14d42a5872f0c31027e17d82f70f35009e1be86c90e9a0d642fc815b0632009c04f81da813b062c04e41a386be0d743c341938906064a071c63f01c506362b1818c831318f40c44025804a1e2a0c0c639030105b62b1816c829b0bd40a640a985ee02a2097c47d025d067e23e851881c70bdc071419d8be62922033c5ef00cd02161058084831b17c439c4189890a288a0c3c4bb142106061a4842682db17c4346416585ee273a0b1c349083d053e17a8766829b0ce4210414b8c7e16aa089c5eb022505262f9814a81530cec0544147870210b209fc63d0a5d04be2fa81b082570bd410641298c72244a023c0470bc104562f7812e80c318ec54a404f86c6002200cc3590d6d0056363869900c20b740a080150c81004612385d280170064005801108a2013c4e2819f042204a2027c00b022a004439e80190ef615cc1ca87d1009e111c240813f0f92126c4808131049204aa09fc11500160064240844707ca02e42fa857308a203cc09581e1042223ec1ee87ef04361542095c5f50aa615542c583bf025e22bc38b412981e60f7424d8901049204c208ac00b0022006402ec7b900370c0c091825480331f3c008805d00161cf400c813508a2006c3e480a38aee028a00dc163078a1dec24680b905be1cdc38586e3078a158c29a83e30a7a040c2ad88bd07da16f42e0841312810066008805d0016114408a85770032006c3de80a3893610fc09883fd1132297a00dc9c909361f2200cc7b9078a158c246800b0a6a17c40b18303112e111c39c832306b21f14364860d05fa1eb40cb80b3003214f4051865b0e92162c38381d70c421b6c34c84b70746063400d41238af623fa068c2cf0f8901763e787d101a204540058577002208bc228805d0936048c480405d89021f240b1863b067a227c25f80b900ba196a068c7b90016004418189010c0218ec3e480d1046e068c3d64123887e0ff4098824b008629ca08ac01100161cf43bd407788fe196a022c3710291002e005879c806f0d741eb81650b4e04a4312400b8016004401b849b072a01dc2b8843f123e21542d485cf0806172c2e9804504fe0a4c1664077802200dc2288077123d00de005845113ca0454005813f028e05343e280370f1e048c3d88373062d048e008813502c61f6c0f887090d7a0a443068381059e0c4418980b90bea099c12c8191034219b4347812b0a6a177201bc011001604fc09a8163028e04543ed81f10e121af4148814d0f8a18341c082cf06220c4c36187f9017218440cb8123006e218c15282ad0c9a1d0c0f885f5056614d40a7854b0b02)) (q (ReplayFast.packedGroup 6 0xc8c04f80a7003100ce0df8359139610543e7879d0f921f342b4803d034a18f422f826d067e00e2013c01500060e043e284150066015c013800b0f721f2c3e4848703ae1f340d2863d0a0e1b344bb81cf0f1612dc03280b10a36030439381e10d8e0b6202bc003002a0e043e2803301f60e5402b89e5061a15ac036c5a912ee17fc2308550806f02c40a640338f92002c019863d0f96039c3e64033806e009c3dc8033064602bc19d81a680671b3401b8027037e1ee420a80e7010a258437987cf0f9a07dc3c585070be602c406582d900661b1436186870e461fe40838201097a1474077853707d60fa42a540278c220c0c01340378f9202d4036805700160e7431e84150f7204dc01b86cd007a032407b84870162032c0f88121127503263f081f1019104de05a806d0c7a015c3dc800b073a105449580c904f6046401e8487019602c43c5411981ce1e92065c8f105b103261ca87a3112201f401e84870232254c3c840b58646057c05780b50d9a0cec191861a816b02bc191839e815f0ce43dc406d80ae02bc03686450f6101b605a806d0d9a032406585f30f6a04861ae839a8197032c32287988197123c06586be8193121c01b80f7019617cc3f180c90f6900de3d280370f31032e01e80ca81ef1e4c073c493059103261ae89ca80db121c03640b58f56006443940af80ae10543e7879d0f921ee40fb85690be600f4243803912a606943c581190f99029e3cd87c30ad200f401c406d80160e543d187bf112200f4065807d02321e4202bc35902bd00162f7833d05f618ec373814f0c1e19f436982d105a6142c05a8807000a04542cc85910de9014e0fb805680770e0c1c2833d05ee18ec03081f70ec601b436d86c7075a0594185403983da02ba012c3570ce100563e8803b000606fc00a8053010a1f3401282550f710096479822f08a214fc078838507061f2419e863b0bde18040d28507108612ec26483e3004a16f401c89b280a7005401d80530005019e31d85ef0222029a029c08500ce1e7402980670f9a105428388d706821ee42b580c880cf019c042c487090a1f62033c63b070a0e0c3ce87c90f9a00f40d2850707c6159c0f281db01d210c421a8a3080bb03c43d2405381e2180431d87d907c6159c029805d0b8208a4105405d8342064401e830b0cae1bdc02a86c50fde19cc3ae83f307ea045420b843880ab17bc19e82f701ed014e2b3803d01ce07ca01cc7710ed21dbc36d88070e4628e451d8066804b1bbc42786df007210d428e87270e3e19643728a67079e0fba00ac03b037e124c012805d0bde000c31d80150f8a1b24088878b09ce18ec2f78111059e0cf417b80a714b20e940c580850a5a1eb428080530ed224da00ac573002a01543c584e7092618ec079814b0276162c2cf8115081a1d5c33388be80ab0cf431d8197022e29640f082070da50056249857306fa021400a84e702962124234813b0642167c13483b10b8a04dc3f58074802b0bdc3c5819701621e2c1be82d70c760e543d6837b0636048400a82ab00aa09e200ac383070a17bc19e863b12de00543b181151476285c2cc884e82230bdc0cb80b10665029e1678381067a0bdc300863b0da21b4c148883b0fd2201c18989371022045444681710956029c0d8405d80760174012c1bf092600ec00180fb072a00943e2818f0f3a0cac249856b103228840884025837e124c01d800301f60e540c38341068600940c74187892603ec1ca8187031f0c3442d4187892615ac40c8a210f3a04463d684150c760a9c3e4878b007a159c24383e3032e0eb440186d503c21b9411240ff867a0bdc31d86db0d8e19244b780f782ca1a6c0538a0281970bdc0cb80b112a6243c08681ef031d00ee01d87d08137032c235406d80c20aac3b1864b0d8e059201dc03b0f9d019e03f806c8077019c04d81bf000600ec3e48193090e17bc300833d0c760bdc1c283830f9a06942838843099212ec0c381fb03ce078a01dc7c901ee07dc0fd81e7007607dc3ce87ad022603fc273878a81ff124c2bb82bd08d200a41ef841b0b66174a01dc4930d921eb4108878b032e02c424385ef067a0bdc29a83e30ac6044401c803a81ef0cf431d82f701ee045c249878b09ce14d42b1819c81ef0bdc24985130bde0cf422884870ac603fc4a980f70f15078e0f186030b1a1d8c3b088090d8e1c8c03f88b483c71bbc2f7833d05ee281432086470072029c48741878ac60f8c2f78601067a18ec0d280e30a0e03a40c3871d040214742de84351409044e0f381fb03ee17bc19e863b05ee065c05883a70da61fa440382dd022a180c50b82d303f900ee086890f0cfe179c1118735007611ca088c38305ee1eec4b7864108c903fe31d8563067a14d402b8383070a17bc30082f7006600e4036896f0152059407f81110225019e04d81bf00061f3c22880670f91064e3e680f1867a0bdc0c940e785ee0cf4300863b07c6159c0f181ef090e00f42f783a7106e1b4436986d501e220ec3f488070dca18cc31a8a93116a04541fa85bd0a1610cc07341f38bde180419e863b05ee0e9c35889cd10061b4c28685c1055a1fa40b2864a831f1a0c32086d5031d06260f885ef067a18ec17b81f31409019e0c4806683e7017c2c6811280cf121c2f7833d00cd066e2f7833d0c7602a40cd82ad0ec6285c502411785ee) (ReplayFast.packedGroup 6 0x1b1432e86690caa1c8c00080590d1612f40968140806f125c2bd802c8033006400280550f7200e43ce80030646011431e81a506ba0d7c3d680370f15015600c800500220c8c00183590f8a00543e64033872a01f40f540058fa2002c00281bf0c76000c07d805b00220c8c1f2805500661ee404387cd0ec61d840d286db0e4629641d6813f07061214283851d040201fc47640558006004402a87b90f9a06943e784850a0e03c40c0803b0f161eb41ad86c880ab00140df800300220c8c01c81bb0f9d00e600887cc800b1f440df863b0032001400883230016000c01c85ef010e1d8c36d8055132203fc3ce40558ec61b1c2f787a501fe015201cc00b037e00143dc84970ae217fc17285c68033105400140058fa200640018011082a17bc1918003000a00e43d3805d002a121401d87c501f21e641ad87848073000c00281a50bde18ec19180390d72097c00a80f10f8a0d6c14787b500be21940954039800606942f786010c760c8c242850701f2210c26484bb01e20c8c0f886010c76159407181890da6284a002c6010c760c8c00187a50fc607c401c8005022e1ecc3c9835b0f8a0b3c07b806700c61af43f786490e820dfc148875d0626045430184a90b26213a01cc1f10bde18ec1918003070200ec07f87c50f661d8c1ad81150c06020c3c940198fa2000c00884150c0200e43e1879b0f822a3406d80188073000c0088415007100661918003002a12143e280f9003100e619180030f3a1f343e78039008b00543e2403986aa180406d87ac805b0f5423785fe8023002c00180fb005a00e42b889a5087e247c2d48011138900e6005849b005a026405184e5108a00e40aa89aa8073002c00180fb072a10fc02381ca805b002c24d81bf00721f4402282d706460e5401687c506ee1b2431d800305ee0214005402d813e011431d800b013208bc00182f705ae0c8c1ca87cf013a09cc030837b005a1d8a04fc00b037e02642bd80450936000c07d83950f9e00ec21f87ad008e0af41ad83cd0395027631d83230f5a0d6c3c5811702261f3a04cc003015a002a02ac0550131021e2f78745096e021a042c067023d020e2c9819a808b009c3dc4039887e15b2019c20f0b8d009e00180fb00162404181891e803300643c4835b0f5500661ab83550f0d00561c0809c8017002c0138015000600640198a79007201143e2403990aa25dc3668323096e1ee401c8961010a296436c8723106a1f32019c019037e075c00a40198016009c00a8003003200cc3e280390c1a29e43dc83250f9a11644c840338d9a006e01c8a790f721f343e780b50f1500660df80e70029002e0018015001606fc00c830301f62724066801b00661f1201cc63d0f9900ce18187cd028e0bf200dc35910a2056a00cc3030036124c091400b804e0054001801900661f1430680390f42121c00587a303ae1e940d2863d0a0e214c25b897680730bec01c804590aa0c8c04e87cc8073075c4f240338f3a00cc4f281d7008a1ef43ec863d10aa1b3404183230f1e00e43d8404583ae021417d803d10aa25dc3668083064612dc4b0809f0c7a1f043c980450f65027e4b083a70daa1b643418723021a027c05888350f25027e41a87c0808b02c40f480ca807307a408b403386b2215200cc027002a000c00c87c5008a027c00580330f421ef43ed87d7064a07c42f980bb0fb2124c27282b303a500ce022800b013e006401987a3072200e43d2809d945e232a01cc513023100ce022809f007a00cc04280390c7a1f043f181f10be6042c4a982a7048900e601c81a512c21f043f183150be602fc3d94039813e00e40ee86d10da620ec3f480f711961f8a01cc09f0f82051c0608327014d00ce01e80450016027c30680190072027424984e5090e00cc0c581970742238c299842f0192042c422879501ba0f7c234410b83e215a435480f681931f0c060856907c6215c38c40338c1a002c04e8487007a00cc19282cf0ace0f8c42280a5121e04342eb85d90cfe088c39a821908e500ce27283950f86253c3128033072e04d41ba409d807a0e543df87e107720b3c0f8856901ee121c35e86c50d860a443438653062208fc11d828b055a0e840ea8a670f76042a01cc513007a0114005809f0c1a006404e849309ca121c01c818b032e14b428086350ee21b6c36386f10182032407b87b510de13d207bc1f10d6503263ca869d0d6503062c78788807313943068039129e0e9a04ec61101f622443df87e1022207c4196809d03fd01163e481bf0c1a011404280c10f4e1e940d2863d0a0e232c42987710ede12dc36d86750e461d2c28e82010f3210d419383a905460acc1f180e90a0611e42de825a818303041b8884681830bec3c581470f9901160df851309ca1054022874b023200f43c5819706521f3c01987ac8073139424986d10daa20ec3418635021a1404052852b13da10ec4ef87f280670a9c4d38718803306fc01980e70d9a00643d087bd0fb61f643c781f10c7a00e200cc1bf0066039c3668961010a027c00c863d0f4a1f043f18793049e00f40f880af8162032a00cc1bf0066039c3668961013e006405787a702321e1405ac5f30a0e0cec058815d02fa259a057c6cd00ae00f4191835d074e24ec36a81170d4e1e5418081a28033006402bc0970c4618942d084dd081900e619d81168033))) (q (q (ReplayFast.packedGroup 6 0x1d614d812680ab15dc31c856300aa03a43d685bb012901a6076879c80270bfc1b084b7136e02043e5893102ae048c03a81190236050407f81110f8a0ac41da829511d61a24175842b03c2082410980a5021e0f8403483ff050e162c3bd82d703061f440a387cf0f920cdc00941838f421e9c223848102d9055e1b087551502055c4be82f081030bfc1b08755036a0bfc1b082ea80f3020403c418187c618a40cf417d816601da02dc05b056d05d650785170bb21d620b8c2c10f5905ae277891c80df0d3c3d6403780de06cc0c28036807f19ac337803e82cf0f8c0c18479089a096a0aec44b08921fd201fc15d007e197c35041658f9622943e3416181ba0ef20afc3b7076a0464464415d8ab61574146822a816f0d9412887030ff202dc15a415b81c609ba029c56300a500ce2428032813f17442e98583013d05661dd83b501ba0de205dc48d0175045608a840c82ab05cc3cb40a9859e02a20a8c5350ac605420a7c77906621e0a0a6c51b0102145a0a5c10d0775051e3dc804f0f1501762ca805c80eb0d3c091811902360ac4440807504c210ac18e84b109f901760fb805c828b038c310408985120a1404488a08283046408d8074827f0fe44f340f981f201161fe8403008a059a089c34d01220ed40ba88c88197181c40a409b869e026c1da811b1101025615d83070ba2008c093809501962352078c0f10226103209dc5510aa60efc0f0841d08ad04de06d86dc81b3036424c8305000d047e07b80f1023d04d625b88cc815f0be4057408385f2020a016c16b005902f61a480bc80a70d1c02940998bde0262098c513039904ae28984f88253144c25041278a261112091c51309f5048629887cc823f14ac3e6411d8a661f3208dc1c90f9904660db87cc822f136c3e6411589b21f32089c4d70f99044629287cc821b071c3e6410b8a421f3207fc5270f9903f622187cc81f310fc3e640f788761f32078c4e30f9903ae27487cc81cf139c3e640e389ca1f32070c49d0f99037e24987cc81bb07043e640db89361f32069c0010f8d029e1a780a6815f07c41a480ae81970d3c11040c986c623ba061c34d00cd02f605e84d110b902fe2f780be818317bc43640bf86621fb2009c5ed078a15a400987310e5a1c143ae8a3f08b902ee268826a816f162c31140b583662322056c881063502ae1a286ae81530cbc17040618c1a0e1c2e08060814f026c03381b3056100ce283803281470d140b0409f853a171203cc07907e902761b4852881370ef41db82bf11010266167833105b501fe1a88091037a2904440807e81230edc04883bc80b30d1c02c409185962202047c30910f500862bc82c7076a0ef404781d90042094a047c179011a0fec07e408789e616a446e408586d22152041c48f007a02ba03fc2b90769010e380804280fb0664057406b859e1834161404d8bd601343134067877a0ed40e1888080c301f431b85e31065006e033801b0f9500de532811c803f18e4126806a80370c2424c85ff0ac215ac2ba807f000e029406b80c701b21e743c587c90f7200343e785f303a214d400d87d10c02020c1a487cd038e238c1ef8469096e143c01b801f0f5900de01b804d8b2a148a00dc7cf0a6a1f241f182c900f609bc26e87cd0f5a019400d84830a0e15f41a980d100c1007e49c82c10b4601341de83bb110e0d3c4308392800f049c2368007003d020e03583490ed2201c094407f81a606e41ec406780ce1f2a03ec76d0c6d01ee1b4887280cf0c2407540618be607dc1a2803b05c20f0c1e486bd0ffe090202fc0d105b501762f583af0502179420540598c7202aa02ac347015501262b380f5123608ea023c497093624a2022c08f00e211044d640438e3e000a020c96900ed00ee2f9888505c100ce0cc8180803f007c0194039891606ba01bc569121500ce2ed811a805b0e640d440278e261cfc4f74025911a204c4084021853208b200ec0b30bda2972005c6070015006e04b89df0c45006603b89dd020500461e383f2801f198c2a9400b859e276440840058bca1532001c4851069000600081bf00ae002c0df8497000600142bd800f00321f340d2863d0fa21ee400884850a0e0cf41ea808707fa1d8421784c080231f343e887b90f9e069424285070c022a3419e80f1007603e442186c90f5a00443c54019800a00041818841028a0ba2007c00b037e125c002857b005a06fc0058497000a15ec000843f120204c402383fd0086090c125824907a2174c2e885830b8a16e414b81df0296220a002c1bf000a000402b40058fa2000c07d800b000a0264019800f002b125c2b883d508020ff40488049003a2222007c6010016001404c8033092e000c00087b90f3a1f343e780db01e20df4364831b0632003c3d6813304ca02dc0064011804212dc04d4005801606fc24b80270006000407d87d1002a00140084015800618ec300832b06820d0c3e280fb072a1f343d6878b034a121428380df004a030c109800d008212dc44e871080231f443ce87cf0bd6180431d80030f9a0694242850701b603e442187ad0f1612dc061820c800b15c41ea840107fa02440ac80e10091000600280110646002c1f2800301f60064117805b00aa00cc3dc80370f9a069431e8015090a1f143e7835d06be17cc3d6801b0f1607dc1c283830162254c05482d900f6) (ReplayFast.packedGroup 6 0x3c2c5895c808715ac3e785770ac20094246803f003200043e383c50086049405c804702e200b404d878501821f12023c0b90a6a0f140fb85950076179c1c54043804a158400c860100021f1c3dc8097006f00dc0a34041809e1e1201fc01900021f1c191801302be1f14440811b012100de1a580ba804b006400087c70f921b7424b87cb0bda04dc262847b0c22001c31c8037007e02e401287c500820d240b180cd05f211c2020c07f02aa010c191818b0121009605c8639098a001c009899f004a0334238403f85ae00043e386dd092e1f2c09b80190c22001c0b9814f06921f1403f8772806f00043e387c90dba125c3e581370032001c3dc8097007e00dc2d78772806f00dc0a3403f80021f1c09b80190c72180436e84970f9601fc1b187c505d6004c0528906806f18e42f684c5033202cc021402d80021f1c0b8836702c1008600087c7012e05c404d80d10f7100660108019022900863e880010f8e00dc010853f003204dc003877b02b601ec3e58041091a0544398870502fa00b201bc0210032001c23d80df0f9600dc01f87d10ef602cc3ce83c500021f1c00380cd00f601040a887330e621b1c38280ab08ae04d43dc404183c207dc43a87b8807f00842b480370032037c3e580070ef6049405985350f72025c0f68040806f1f4400c80010f8e037c3e5847b004200b622380370319008600c81370f9e15ac2ff80df13ca1f4200cc01900421f443e780010f8e15ac4f2897710aa16a42ff836b0aa2011c09f40218fa2006401085ff0ad61f3a010c019005a008400087c7114a001c24b803f028a18842d4898d0f021f6c4668056807f006426e8461071a00fa02bc7b9002f07a400b403f8bee15443e740218f4e055c0364019803200843e887cb0f3a00b600087c7000e15dc51982c7092e22940b58075013e01cc0fc40218fa2114400d801900021f1c003802d0f720d9401f8a33004204a201fc0190f3900b600087c700f600043e3802d08a2001c0948a330f3900b616b80010f8e001c36e805b005a00dc010849e806f0dac3c5402d817202ac3628705025d006600380190ef5006e003877a8033006c3dc82f90be607c400087c70a6a006436e84970f96048c38484470d7a1b1403587050f8a04bc03f878a803300643e4401b803200043e3801b005a15d43e4402d8bfe125c3ee871508c6233200dc01b0f9602cc26385f100021f1c2b28535012e1f441b289a10e06188c3fc896480370b5c01340198032006c013c001028e1f1a00dc0010f8e00643dc87d106ca02dc02b87ca803300040f8801900361e2c0cc8083065e1f1437987d0803700043e3800986ce002200cc12503e21f440b2878b002f06641a28082800f034c003856b011e27544f287d1000e15ac04783090bfe038407989d5001e162c0c1847b0f9603ec31c8601098a17b430a87570ec220ec39184c50c0218e428381731152146c0a680cf069600b2009c331066a025c3dc4007800e03840c280d3061228cc2ff8561002e052c1be801b00321f3c3e4879d0f720464009401986121f3c3e481270f39005e08688c90b9200dc090400781f6001c01387c501a6023c18487cf0f921e7430685350ac628cc23d84990f9617c41e284470a0e0f8c06a81030032043c00b870f05aa00fa013c0d3000e023c18480a7004e0d341a987b90f9e1f243e885350169009e1388066800f009c3dc80010f8e001c3e28309014e023c3e787c90a6a060400d837d01260d4c3e880b58c72014a049c3b7016a019a013c0010f8e0c2400387c5069a030c08980930121001e11781850c1a00043e387cf0f920c2429a82b307c6120c28381810f96126406c80070f72029406b80c7059e048c2f981f100760b84006810f07860f2436381d10ffe16f40134181890606020c2c08f01a5025604a8184805715ac07f81850056154201ac5f3079225b401a879c82db088c0b3415d8ace278207ac5350aca0f8c07a855b044e15fc3ff41578ad615dc3d3412783e20352091c3950646031412b87d1068a01ea08cc1ed01ab054439886730e52088c1e283e30d6a11fc223810301c20fb428a816c818b0c8c12e409f813e0eea04bc123012e031406982ff0232061c06a40978ef6025c3e581570be2004c06982ff0232048c052826d02ba1f440c584c50c72010e02189a08247034c17f811905d5025e04b8123024e034c17f81191082003204bc0010f8e046447540138312034c08c8187012e184400981910f96055c16b815d021a1dec0a380b3031e045609b87c8812f034c08c87d10c4a025c04e81148323037c106415780021f1c3e7818902ad063e3e580770e061fe408c82b502a2162c0f0817102ba02240af40418be20f14020418980020bfc3e34085810a1eb2009c0130f59056613981588137026c3d6408981121eb2053c0a70f59061e3aa87ac813b02743d6407b80f61eb20c2c81b0f5904e61398138830728ac3d6415d935e1eb20abc6890f5905164a487ac828309cc10e412784061eb2091c2130f5904661b087ac818317d430384d108ae1c1c38086c70eba02a408c854101810466380875d0dfa079c0fd85f50c0e0b3c06082c30b1a164c0ae41118b520512087c5e908e501ce0388073026103fe2d687ac81db180431c81990a0e121452d4095840a1eb2040c2cf065e25aa011c5d10046)) (q (ReplayFast.packedGroup 6 0xe2004c0070ef6000c17f87b90f960004179800901021f12004c009000206643e5848b000e000c17f813d01ca1ee43be84c7000a0c1c179830f0de60d4c31281c5028224ac1a280a3085205fc03e81010d8a04ac340802f0062195438284a30272041c4b98143001a05bc09681d1071d002600087cb0916000c17f87b9000e1df426382f30ad602142d483450275001600183070f39000600880050002002c0b880970f7200642b5800f01fe02543e885d301fa006c004832300260d2401587c50f1604cc05640098032000407f856b0aa6078400e80970f7200243e4401d80221e7200dc00b003215ac0008182803300443ce801b0002025c3dc8019053e1f2a00cc01100320acc3e7401980221e743e4800300160044000807b0fa2025c3dc801b05e600f43e7853503e2007c00e84b701ce1e2c05882d901e21af436286510092121c1f1857d04461a1c2c98229044e00d43ff8018803f0e54062401d8002025c3dc81f10a6a037c00182f30339006623b81950f75002e00080970022000c003830c8003034c0088001000b15d4002400180221e74001801100161f4400082ff0f7224ac3e4800305fe1ee400d8567007a1f3c24383e30be614d4092896d0f960efc06f80e308d1002e0088003001606243dc401180060c1c069400b80020d1c00d800305e6002c2b085750f3a1f2405080110f9e1ca438785350b2a01740a4873502ba179c24383e30c5611ca008c7f90141002e00182f300360004002800b0f96037c1a380270c0212dc008804d0f9d00461a380290f4d002e49583470e121b0c3fc80a10f4205443d34001800600043e3800f05fe1f443dc83470015003e2b580010f8e000c18380050b5225dc08880eb001d002e00180010f8e0c1c3ce856b045e001400587c8800b001c002400b80060e540f4801b05e6159c01e848707c600243e58709017220b408486c50d8605a433987050ca601e400e823b045206b2004c01b000615ac243803d05e6037c00482d9014a02c40d5878a80130f8c2b386c5020a19cc2cf83f301e228a2002c0db01f1000e003877b0032002c00187b900660064012800b002200043e380030f72001400483230a6a18e4029806f0f8a007c16783e5000e1e140668054803f0b3c2b1848f05f207c40a480990b1a164c35e86c50a0e0f8c111867300c200b2004c00500021f1c0128019002214d4005863900061ee40298171091e0ef40c58009007a02bc3c540098f3a00043e380250032004429a800b0c72000c3dc805302e20ef40038005076a05e4098808d00e215dc3f8400580021f1c0128019002214d4005863900061ee40298008800700043e380050f96032400c800b000613343c540038032004404b859500021f1c01285eb001618e430086150eba1d8439687230712189c0f086770f8a004c001818b0332007c1638040803f0eec1be801e8007006400586390005001600c80110bd6002c31c8601004a00043e384c5000a1ee404b859502a500161e284c50bd618e430080b9000a12244cd81710e061c042c587f90eba05443a281e106460ef404483b4802300640058639004a123c30083e500021f1c003801102ae17fc0948021012e03243c5834b0f3a0b1c01185bb0a0e0f8c07685d912ad008600881570032002c3dc87cf004200cc3c540218bfe002c01283e5000e04a43ce80010f8e03cc01283e5000e0b1c1ed802300ea027c52081bd009622c2008c0250ace00640058639091e0f9400087c7000e1f3c2b585ff0252004401084c9099a1e2c03f80c90f8a1ee402b82cf03d2233c35e86c50a0e0f8c07482230ce601842de802d8116059a010c011001600941f2800700021f1c2b585ff0252159c00c80210f7203243c58199069618e424786010a0e0f8c0748175000617042de8431086a05b438d4021845e18e400b82a9068e07a43c5806300fe0342008c0010f8e15ac01285670032002c31c817101fe17342dd80e8801700443e580df0bfe15ac3e780010f8e00443e5802507ca037c2ff856b004e039c25b8561146600fc00c85eb0a6a00a404b817100421ee402b809b0f8a00b42c9879d0f1607c405880a90076002c35e83c90e6a03d2016c5eb0292032c058878480531804026879c804f11a401483df080e03dc08f817b0239004600c8601004a00043e38011004e00142b18036800b16541e285ed017207dc00281f50bce178c0bb82c4800b07dc2ca87070e061b1c3fc80050589009e0128011078a14fc00087c7091a006401f8007012e05c401687b9013602e43e280770e0e1b1c492898b0182033434e40118086114401283e500021f1c00881830022025c3dc802d0042009424680190f2a111c02b80bc80231f3c0218025091a114401f80190c020f94079800f0b1600444ae8026802300940088567008e1e7400087c705ae015c05c80f30086114401283e5001e167c2ff803f00321804308805a802300043e380430bfe114401f80190c0200941f28611009e0b5c05c80470f9e03cc007858b0b3e015c008805b858e1e2c206807f01ba045c3e280d102b2027c408837d02161af414184b4802302e424685ed07ca1e2c48c8069081a111c1f1807f00be042425188f70f8a1b1407784cf001619cc008853a80af001c06682b6809f009c023c043004a1234228803f003218041f287cf01e6) (q (ReplayFast.packedGroup 3 0x1c09e800b001200141ca800105e615ac04382570fa20ecc1a884230c0218e43e281e9119e1af43f7883b0eba26cc49f80be800f1e2c004800d00060c1c0038015000a0bfc3dc80010ef61f240198017010a1f42006c78b00060c1c0038009001a125c2ba8045085e001417f87b900020bcc3bd87cf0246066405881f10a6a15942428507033a0b6425b82e2801b00240038003000a0bfc3dc80010ef61f2401980170fa2051404e80648013001400182ff0f72000400387cb00120e543bd82570f160d441b587c50fa218e4028400b872a034449682568013000c179800105fe1ee43e58009000e1dec3e886390692) (ReplayFast.packedGroup 1 0x1a6000c179800105fe1ee40038005027a002c1ca82570f9e108c1b580590fa1001600182ff0f72))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1723844 : (runProg 6 (evenMask 217) (s1723844,get4 s1723844 0) p1723844).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  intro h27 h120 h122 h123 h124 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3905 u27 27) u91 91)
  have u67 := (R (R Z3906 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u39 := (R (R Z4039 u27 27) u91 91)
  have u103 := (R (R Z4040 u27 27) u91 91)
  have u43 := (R (R (R Z4042 u27 27) u91 91) u107 107)
  have u51 := (R (R (R Z4045 u27 27) u91 91) u115 115)
  have u63 := (R (R (R Z4049 u27 27) u91 91) u127 127)
  have u99 := (R (R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107) u115 115)
  have good : Claims4 f s1723844 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z894,(R Z1868 u99 99),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u7 Z343 7),Z1121,(R u43 Z2227 43),Z3433⟩,⟨Z552,Z1434,Z2382,Z3710⟩,⟨(R u71 Z746 71),(R u63 Z1557 63),(R u37 Z2710 37),Z3954⟩⟩,⟨⟨(R u65 Z66 65),Z914,(R u101 Z1935 101),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R u65 Z424 65),Z1182,(R Z2271 u107 107),Z3505⟩,⟨Z599,(R (R Z1499 u89 89) u125 125),Z2466,Z3761⟩,⟨Z775,Z1626,(R u120 Z2781 120),Z3987⟩⟩,⟨⟨(R Z164 u3 3),Z997,(R u120 Z2056 120),Z3317⟩,⟨Z462,(R u120 Z1223 120),Z2336,Z3566⟩,⟨Z673,Z1515,Z2548,Z3816⟩,⟨Z800,Z1723,(R u63 (R u51 Z2824 51) 63),Z4027⟩⟩,⟨⟨Z284,Z1051,Z2154,Z3359⟩,⟨Z486,Z1313,Z2365,Z3652⟩,⟨Z702,Z1537,Z2647,Z3878⟩,⟨Z864,(R Z1763 u97 97),(R u57 Z2925 57),Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z901,(R u101 Z1892 101),(R u63 (R u57 Z3116 57) 63)⟩,⟨(R u71 Z362 71),Z1128,Z2234,Z3439⟩,⟨Z570,(R u124 Z1439 124),(R u63 Z2392 63),Z3716⟩,⟨Z754,Z1581,(R (R Z2748 u113 113) u125 125),Z3962⟩⟩,⟨⟨(R u65 Z70 65),(R u51 Z924 51),(R u101 Z1939 101),(R (R Z3210 u122 122) u128 128)⟩,⟨Z444,Z1194,(R u37 Z2285 37),Z3512⟩,⟨(R Z620 u5 5),Z1503,Z2479,Z3775⟩,⟨Z779,Z1630,(R u120 Z2790 120),Z3997⟩⟩,⟨⟨(R Z188 u67 67),Z1010,(R u57 Z2070 57),Z3324⟩,⟨Z472,(R u120 Z1227 120),Z2343,Z3589⟩,⟨Z679,Z1519,Z2564,Z3833⟩,⟨Z804,Z1728,(R u120 Z2904 120),(R (R Z4038 u27 27) u91 91)⟩⟩,⟨⟨(R Z295 u69 69),Z1060,(R (R Z2164 u105 105) u122 122),Z3384⟩,⟨Z492,(R (R Z1336 u89 89) u122 122),Z2369,Z3658⟩,⟨(R u7 Z710 7),Z1541,Z2663,Z3882⟩,⟨Z875,Z1831,(R (R u57 Z2929 57) u59 59),Z875⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z906,(R u37 Z1907 37),Z3158⟩,⟨(R u71 Z367 71),(R u71 Z1163 71),Z2260,Z3449⟩,⟨Z584,Z1469,(R (R (R Z2434 u103 103) u107 107) u127 127),Z3722⟩,⟨Z764,(R (R Z1604 u91 91) u127 127),Z2762,Z3971⟩⟩,⟨⟨Z155,Z971,Z2022,(R u63 (R Z3232 u59 59) 63)⟩,⟨Z452,Z1210,(R u101 Z2311 101),Z3521⟩,⟨Z629,Z1507,(R Z2486 u128 128),Z3782⟩,⟨Z788,Z1638,(R u120 Z2794 120),Z4005⟩⟩,⟨⟨(R Z192 u67 67),Z1020,Z2117,Z3333⟩,⟨Z478,(R u57 Z1244 57),Z2348,Z3614⟩,⟨Z684,Z1529,(R (R Z2588 u113 113) u122 122),Z3861⟩,⟨Z811,Z1749,(R (R u120 Z2910 120) u128 128),(R (R Z4048 u27 27) u91 91)⟩⟩,⟨⟨(R u71 Z321 71),(R Z1075 u69 69),(R Z2169 u122 122),Z3390⟩,⟨(R u43 Z500 43),(R Z1340 u122 122),Z2373,Z3666⟩,⟨(R u7 Z720 7),Z1545,(R u124 Z2687 124),Z3886⟩,⟨Z879,Z1841,(R u57 Z2954 57),Z879⟩⟩⟩,⟨⟨⟨Z61,Z910,(R u37 Z1913 37),Z3181⟩,⟨(R u1 Z389 1),(R u71 Z1172 71),(R u124 Z2265 124),Z3458⟩,⟨Z595,(R (R Z1495 u89 89) u125 125),Z2457,Z3756⟩,⟨Z771,Z1609,Z2773,Z3980⟩⟩,⟨⟨Z159,Z992,(R (R Z2035 u39 39) u56 56),(R u63 Z3267 63)⟩,⟨Z456,(R u120 Z1217 120),Z2330,Z3534⟩,⟨Z644,Z1511,(R u57 Z2497 57),Z3787⟩,⟨Z796,(R Z1656 u128 128),Z2804,(R (R Z4017 u27 27) u91 91)⟩⟩,⟨⟨Z264,Z1025,Z2140,Z3339⟩,⟨Z482,Z1309,Z2358,Z3618⟩,⟨Z693,Z1533,(R Z2593 u122 122),Z3874⟩,⟨(R u65 Z840 65),Z1755,(R u57 Z2917 57),Z4107⟩⟩,⟨⟨(R u7 Z339 7),Z1097,(R (R u43 Z2195 43) u59 59),Z3424⟩,⟨(R (R (R Z545 u67 67) u91 91) u107 107),Z1408,Z2377,Z3690⟩,⟨(R u71 Z739 71),Z1551,(R u120 Z2692 120),Z3942⟩,⟨Z883,Z1855,(R u124 (R u123 Z3087 123) 124),Z883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z895,(R Z1869 u99 99),(R u57 Z3110 57)⟩,⟨(R u7 Z344 7),Z1123,(R u43 Z2228 43),Z3434⟩,⟨Z554,(R u124 Z1435 124),(R u43 Z2383 43),Z3712⟩,⟨(R u71 Z748 71),(R u63 Z1562 63),(R u101 Z2729 101),Z3958⟩⟩,⟨⟨(R u65 Z67 65),Z916,(R u101 Z1936 101),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R (R Z436 u89 89) u105 105),Z1184,Z2276,Z3508⟩,⟨Z602,Z1500,Z2472,Z3762⟩,⟨Z776,Z1627,(R u120 Z2783 120),Z3990⟩⟩,⟨⟨Z183,Z1004,(R u120 Z2057 120),Z3319⟩,⟨Z467,(R u120 Z1224 120),Z2339,Z3568⟩,⟨Z675,Z1516,Z2560,Z3817⟩,⟨Z801,Z1724,(R u120 Z2836 120),Z4028⟩⟩,⟨⟨Z287,Z1053,Z2156,Z3372⟩,⟨Z488,Z1314,Z2366,Z3653⟩,⟨Z703,Z1538,(R u51 Z2650 51),Z3879⟩,⟨Z866,(R u51 (R u43 Z1773 43) 51),(R u57 Z2926 57),Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z903,(R u101 Z1901 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u71 Z364 71),(R u7 Z1132 7),Z2236,Z3443⟩,⟨Z571,(R u124 Z1440 124),(R u63 (R u43 Z2394 43) 63),Z3718⟩,⟨Z758,Z1582,Z2753,(R (R Z3963 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z938 u3 3) u27 27),(R u101 Z1940 101),(R u63 Z3219 63)⟩,⟨Z446,Z1196,(R u37 Z2291 37),Z3514⟩,⟨(R Z621 u5 5),Z1504,(R Z2482 u128 128),Z3776⟩,⟨Z780,Z1631,(R u120 Z2791 120),Z3999⟩⟩,⟨⟨(R Z189 u67 67),Z1013,(R u57 Z2074 57),Z3327⟩,⟨Z473,(R u120 Z1228 120),Z2344,Z3591⟩,⟨Z680,Z1520,Z2565,Z3835⟩,⟨Z805,Z1729,(R (R u120 Z2906 120) u128 128),(R (R Z4041 u27 27) u91 91)⟩⟩,⟨⟨(R Z296 u69 69),Z1064,(R (R Z2166 u105 105) u122 122),Z3385⟩,⟨Z493,(R (R Z1337 u89 89) u122 122),Z2370,Z3660⟩,⟨(R u7 Z713 7),Z1542,(R u124 (R u120 Z2684 120) 124),Z3883⟩,⟨Z876,Z1837,(R u57 Z2951 57),Z876⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z907,(R u37 Z1908 37),Z3178⟩,⟨(R u71 Z368 71),(R u71 Z1165 71),(R u124 Z2261 124),Z3452⟩,⟨Z586,Z1470,Z2435,Z3724⟩,⟨Z768,(R (R Z1605 u91 91) u127 127),Z2770,Z3973⟩⟩,⟨⟨Z156,Z972,Z2024,(R u63 (R Z3233 u59 59) 63)⟩,⟨Z453,(R u120 Z1212 120),(R u101 Z2317 101),Z3528⟩,⟨Z631,Z1508,(R Z2487 u128 128),Z3783⟩,⟨Z790,Z1643,(R u120 Z2795 120),Z4010⟩⟩,⟨⟨Z247,Z1021,Z2126,Z3335⟩,⟨Z479,(R u57 Z1245 57),Z2349,Z3615⟩,⟨Z685,Z1530,(R (R Z2589 u113 113) u122 122),Z3866⟩,⟨(R u1 Z814 1),Z1750,(R (R u120 Z2911 120) u128 128),Z4056⟩⟩,⟨⟨(R u71 Z330 71),Z1076,(R (R u43 Z2191 43) u59 59),Z3395⟩,⟨(R (R Z514 u3 3) u27 27),Z1394,Z2374,Z3668⟩,⟨(R u7 Z722 7),Z1546,(R u124 Z2688 124),Z3939⟩,⟨Z880,Z1842,(R u57 Z2955 57),Z880⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z911,(R u101 Z1932 101),Z3182⟩,⟨(R u1 Z395 1),(R u71 Z1174 71),(R u124 Z2266 124),Z3469⟩,⟨Z596,(R (R Z1496 u89 89) u125 125),Z2458,Z3758⟩,⟨Z772,Z1612,(R Z2776 u56 56),Z3981⟩⟩,⟨⟨Z160,Z994,(R u120 Z2051 120),(R u63 Z3268 63)⟩,⟨Z457,Z1219,Z2332,Z3550⟩,⟨(R Z651 u69 69),Z1512,(R u57 (R u51 Z2499 51) 57),Z3789⟩,⟨Z797,(R Z1657 u128 128),Z2806,Z4018⟩⟩,⟨⟨Z267,Z1028,Z2141,Z3341⟩,⟨Z483,Z1310,Z2359,Z3619⟩,⟨Z696,Z1534,(R (R u51 Z2615 51) u59 59),Z3875⟩,⟨(R u65 Z843 65),Z1758,(R u57 Z2918 57),Z4108⟩⟩,⟨⟨(R u7 Z340 7),Z1098,Z2223,Z3425⟩,⟨Z546,Z1411,Z2378,Z3696⟩,⟨(R u71 Z740 71),Z1552,(R u124 Z2693 124),(R (R Z3943 u27 27) u91 91)⟩,⟨Z884,Z1862,(R u124 (R u123 Z3088 123) 124),Z884⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z897,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z3111 57)⟩,⟨Z360,Z1124,(R u43 Z2230 43),Z3436⟩,⟨Z558,(R u124 Z1436 124),(R u63 Z2385 63),Z3713⟩,⟨(R u71 Z749 71),(R u63 Z1563 63),(R u101 Z2736 101),Z3960⟩⟩,⟨⟨(R u65 Z68 65),Z917,(R u101 Z1937 101),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨Z440,Z1187,(R u37 Z2278 37),Z3509⟩,⟨Z605,Z1501,Z2474,Z3763⟩,⟨Z777,Z1628,Z2784,Z3992⟩⟩,⟨⟨Z185,Z1005,(R Z2059 u103 103),Z3321⟩,⟨Z469,Z1225,Z2341,Z3569⟩,⟨Z676,Z1517,Z2562,Z3823⟩,⟨Z802,Z1726,(R (R (R Z2858 u103 103) u115 115) u127 127),(R (R Z4034 u27 27) u91 91)⟩⟩,⟨⟨Z288,Z1054,Z2158,Z3375⟩,⟨Z489,Z1325,Z2367,Z3654⟩,⟨Z704,Z1539,(R u51 Z2651 51),Z3880⟩,⟨Z868,Z1818,(R u57 Z2927 57),Z4156⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z904,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u71 Z365 71),(R u7 Z1148 7),Z2238,Z3445⟩,⟨Z572,(R Z1441 u91 91),(R u63 (R u43 Z2401 43) 63),Z3719⟩,⟨Z759,(R (R Z1601 u91 91) u127 127),Z2758,Z3964⟩⟩,⟨⟨Z87,(R (R (R Z969 u67 67) u91 91) u115 115),(R u101 Z1941 101),(R u63 Z3221 63)⟩,⟨Z450,Z1199,Z2299,Z3515⟩,⟨(R Z625 u5 5),Z1505,(R Z2484 u128 128),Z3778⟩,⟨Z782,Z1632,(R u120 Z2792 120),(R (R Z4000 u27 27) u91 91)⟩⟩,⟨⟨(R Z190 u67 67),Z1018,(R u57 (R u43 Z2076 43) 57),Z3328⟩,⟨Z476,Z1229,Z2345,Z3593⟩,⟨Z682,Z1527,Z2566,Z3840⟩,⟨Z806,Z1732,(R (R u120 Z2907 120) u128 128),(R (R Z4043 u27 27) u91 91)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1067,(R (R Z2167 u105 105) u122 122),Z3386⟩,⟨Z494,(R (R Z1338 u89 89) u122 122),Z2371,Z3663⟩,⟨(R u7 Z714 7),Z1543,(R u120 Z2685 120),Z3884⟩,⟨Z877,Z1839,(R u57 Z2952 57),Z877⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z908,(R u37 Z1909 37),Z3179⟩,⟨(R u71 Z369 71),(R u71 Z1169 71),Z2262,Z3454⟩,⟨Z589,Z1472,Z2437,Z3733⟩,⟨Z769,Z1606,Z2771,Z3974⟩⟩,⟨⟨Z157,Z973,Z2029,(R u63 (R Z3234 u59 59) 63)⟩,⟨Z454,Z1213,(R (R Z2325 u105 105) u125 125),Z3530⟩,⟨Z635,Z1509,(R u57 (R u51 Z2490 51) 57),Z3784⟩,⟨Z791,(R Z1654 u128 128),Z2797,Z4011⟩⟩,⟨⟨Z261,Z1022,Z2138,Z3337⟩,⟨Z480,(R u57 Z1253 57),Z2351,Z3616⟩,⟨Z690,Z1531,(R (R Z2591 u113 113) u122 122),Z3868⟩,⟨(R u1 Z823 1),Z1752,(R u57 Z2915 57),Z4070⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1080,(R (R u43 Z2193 43) u59 59),Z3408⟩,⟨(R (R (R Z543 u67 67) u91 91) u107 107),Z1405,Z2375,Z3670⟩,⟨(R u71 Z733 71),Z1547,(R u124 (R u120 Z2690 120) 124),Z3940⟩,⟨Z881,Z1843,(R u57 Z2956 57),Z881⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z912,(R u101 Z1933 101),Z3183⟩,⟨Z410,(R u71 Z1175 71),(R u124 Z2268 124),Z3488⟩,⟨Z597,(R Z1497 u125 125),Z2460,Z3759⟩,⟨Z773,Z1616,(R Z2777 u56 56),(R (R Z3982 u27 27) u91 91)⟩⟩,⟨⟨Z161,Z995,(R u120 Z2053 120),(R u63 Z3274 63)⟩,⟨Z459,(R u120 Z1221 120),Z2333,Z3563⟩,⟨Z652,Z1513,(R u57 (R u51 Z2503 51) 57),Z3791⟩,⟨Z798,(R Z1658 u128 128),(R u63 (R u51 Z2817 51) 63),Z4022⟩⟩,⟨⟨(R Z269 u5 5),Z1032,Z2142,Z3351⟩,⟨Z484,Z1311,Z2361,Z3620⟩,⟨Z699,Z1535,(R (R u51 Z2618 51) u59 59),Z3876⟩,⟨(R u65 Z849 65),(R Z1760 u97 97),(R u57 Z2923 57),Z4112⟩⟩,⟨⟨(R u7 Z341 7),Z1102,(R u43 Z2224 43),Z3427⟩,⟨Z547,Z1431,Z2380,Z3707⟩,⟨(R u71 Z742 71),Z1553,Z2700,Z3951⟩,⟨Z887,(R Z1865 u99 99),(R u124 Z3098 124),Z887⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z899,(R u101 Z1891 101),(R u57 Z3112 57)⟩,⟨(R u71 Z361 71),Z1126,(R u43 Z2232 43),Z3437⟩,⟨Z569,(R u124 Z1438 124),(R u63 (R u43 Z2388 43) 63),Z3715⟩,⟨(R u71 Z751 71),(R u63 Z1568 63),(R u101 Z2742 101),Z3961⟩⟩,⟨⟨(R u65 Z69 65),(R u51 Z921 51),(R u101 Z1938 101),(R (R Z3209 u122 122) u125 125)⟩,⟨Z443,Z1193,(R u37 Z2281 37),Z3510⟩,⟨Z609,Z1502,Z2476,Z3764⟩,⟨Z778,Z1629,Z2788,Z3993⟩⟩,⟨⟨Z186,Z1007,(R u57 (R u43 Z2067 43) 57),Z3322⟩,⟨Z470,(R u120 Z1226 120),Z2342,Z3570⟩,⟨Z678,Z1518,Z2563,Z3830⟩,⟨Z803,Z1727,(R u120 Z2888 120),(R (R Z4035 u27 27) u91 91)⟩⟩,⟨⟨Z293,Z1058,Z2161,Z3382⟩,⟨Z490,Z1328,Z2368,Z3656⟩,⟨Z705,Z1540,(R u51 Z2657 51),Z3881⟩,⟨Z873,Z1819,(R u57 Z2928 57),Z873⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z905,(R u37 Z1906 37),(R u57 Z3124 57)⟩,⟨(R u71 Z366 71),(R u7 Z1149 7),Z2241,Z3446⟩,⟨Z583,Z1447,Z2412,Z3721⟩,⟨Z761,(R (R Z1602 u91 91) u127 127),Z2760,Z3968⟩⟩,⟨⟨Z141,Z970,Z2011,(R u63 Z3231 63)⟩,⟨Z451,(R Z1205 u56 56),(R u101 Z2304 101),Z3519⟩,⟨Z628,Z1506,(R Z2485 u128 128),Z3780⟩,⟨Z787,Z1637,(R u120 Z2793 120),Z4001⟩⟩,⟨⟨(R Z191 u67 67),Z1019,(R u57 (R u43 Z2080 43) 57),Z3331⟩,⟨Z477,(R u57 Z1242 57),Z2346,Z3613⟩,⟨Z683,Z1528,Z2567,Z3854⟩,⟨Z809,(R Z1737 u33 33),(R (R u120 Z2909 120) u128 128),(R (R Z4044 u27 27) u91 91)⟩⟩,⟨⟨(R u71 Z320 71),(R Z1072 u69 69),(R (R Z2168 u105 105) u122 122),Z3388⟩,⟨(R u43 Z497 43),(R (R Z1339 u89 89) u122 122),Z2372,Z3665⟩,⟨(R u7 Z716 7),Z1544,(R u120 Z2686 120),Z3885⟩,⟨Z878,Z1840,(R u57 Z2953 57),Z878⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z909,(R u37 Z1911 37),Z3180⟩,⟨Z386,(R u71 Z1171 71),(R u124 Z2263 124),Z3456⟩,⟨Z594,Z1487,Z2456,Z3746⟩,⟨Z770,Z1607,Z2772,Z3978⟩⟩,⟨⟨Z158,Z982,(R (R Z2034 u39 39) u56 56),(R u63 (R Z3237 u59 59) 63)⟩,⟨Z455,(R u120 Z1215 120),Z2329,Z3531⟩,⟨Z641,Z1510,(R u57 Z2493 57),Z3786⟩,⟨Z794,(R Z1655 u128 128),Z2799,Z4015⟩⟩,⟨⟨Z262,Z1023,Z2139,Z3338⟩,⟨Z481,Z1288,Z2356,Z3617⟩,⟨Z691,Z1532,(R (R Z2592 u113 113) u122 122),Z3873⟩,⟨(R u1 Z825 1),Z1753,(R u57 Z2916 57),Z4105⟩⟩,⟨⟨(R u7 Z336 7),Z1087,(R (R u43 Z2194 43) u59 59),Z3412⟩,⟨(R (R (R Z544 u67 67) u91 91) u107 107),Z1406,Z2376,Z3689⟩,⟨(R u71 Z736 71),Z1549,(R u124 (R u120 Z2691 120) 124),Z3941⟩,⟨Z882,Z1844,(R u124 (R u123 Z3086 123) 124),Z882⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z913,(R u101 Z1934 101),Z3184⟩,⟨(R u65 Z418 65),Z1177,(R u124 Z2269 124),Z3500⟩,⟨Z598,(R (R Z1498 u89 89) u125 125),Z2461,Z3760⟩,⟨Z774,Z1618,(R u120 Z2780 120),Z3983⟩⟩,⟨⟨(R Z162 u3 3),Z996,(R u120 Z2054 120),Z3280⟩,⟨Z460,Z1222,Z2335,Z3564⟩,⟨Z659,Z1514,Z2541,Z3792⟩,⟨Z799,Z1712,(R u63 Z2821 63),Z4025⟩⟩,⟨⟨(R Z272 u5 5),(R Z1049 u5 5),Z2143,Z3357⟩,⟨Z485,Z1312,Z2362,Z3635⟩,⟨Z701,Z1536,(R (R u51 Z2619 51) u59 59),Z3877⟩,⟨(R (R Z859 u89 89) u113 113),(R Z1761 u97 97),(R u57 Z2924 57),Z4133⟩⟩,⟨⟨(R u7 Z342 7),Z1113,(R u43 Z2225 43),Z3432⟩,⟨Z549,(R u124 Z1433 124),Z2381,Z3708⟩,⟨(R u71 Z745 71),Z1556,(R u37 Z2703 37),Z3953⟩,⟨Z892,(R Z1866 u99 99),(R (R u124 (R Z3104 u122 122) 124) u128 128),Z892⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1723844 ok1723844)
