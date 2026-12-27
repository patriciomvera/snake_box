import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2264135 : Store4 := (node (node (node (node (node (lf 155653) (lf 100617059377319) (lf 14362935495) (lf 140754603065534)) (node (lf 1140957193) (lf 8707709974640019669132) (lf 119311441649815) (lf 3244331)) (node (lf 10330320810210796666888) (lf 105015777091751) (lf 123710025212065) (lf 3506533)) (node (lf 35736342749209) (lf 69823350956087) (lf 132507057627309) (lf 35736342749209))) (node (node (lf 11074117765) (lf 57727649128457) (lf 8560226109437932765320) (lf 3326211)) (node (lf 1204243) (lf 12819226791) (lf 14967087323) (lf 3350935)) (node (lf 32437539397651) (lf 12416639129) (lf 195720049623076) (lf 3449251)) (node (lf 106113677910169) (lf 140200686117023) (lf 140203907735727) (lf 106113677910169))) (node (node (lf 92919001325701) (lf 1400875) (lf 14832771277) (lf 3424531)) (node (lf 86321931657363) (lf 62125695639569) (lf 6241755165) (lf 3162443)) (node (lf 981886983952621714) (lf 104466222637226) (lf 7584161833) (lf 131951865233436)) (node (lf 1335331) (lf 11806208975238779568176) (lf 141303419347177) (lf 1335331))) (node (node (lf 95117487743109) (lf 1053944579064422562) (lf 132505178579089) (lf 3244321)) (node (lf 100615582834835) (lf 132503030800529) (lf 140202833862875) (lf 3408215)) (node (lf 2080595991) (lf 106115557187757) (lf 1941613) (lf 1966192)) (node (lf 95119098552483) (lf 9445602264933595545760) (lf 843863) (lf 95119098552483)))) (node (node (node (lf 1335443) (lf 127005338427555) (lf 57729796874311) (lf 141304358904033)) (node (lf 5436219409) (lf 7449485359) (lf 122060287959190) (lf 3440941)) (node (lf 10330428900450345582600) (lf 104465954168998) (lf 123709890961569) (lf 3162479)) (node (lf 53328528777241) (lf 34638576148511) (lf 62129856929895) (lf 53328528777241))) (node (node (lf 13221798021) (lf 89464347826474012186542088) (lf 876621) (lf 3178761)) (node (lf 10134659219) (lf 35737416622125) (lf 1810525) (lf 3473729)) (node (lf 10404224882845128286226) (lf 12953526441) (lf 130857454854310) (lf 3391869)) (node (lf 106113677893785) (lf 140200551866543) (lf 1080995317913796782) (lf 106113677893785))) (node (node (lf 110512261177481) (lf 58827026554915) (lf 15906611405) (lf 3227927)) (node (lf 10537345173) (lf 132503030849709) (lf 123160135155868) (lf 3342667)) (node (lf 88521223397525) (lf 104466155389082) (lf 132506789404841) (lf 102266124582956)) (node (lf 11208532131) (lf 11806208974138999439392) (lf 141303419347121) (lf 11208532131))) (node (node (lf 95118293049477) (lf 90673421184014633310388236) (lf 132506252353681) (lf 3522851)) (node (lf 118209782161559) (lf 8855301943827497287824) (lf 140202699579551) (lf 3162463)) (node (lf 10805829787) (lf 103916399599773) (lf 7315742765) (lf 10805829787)) (node (lf 95119098552453) (lf 1613893) (lf 25502253116) (lf 95119098552453)))) (node (node (node (lf 2483101701) (lf 1035923583082487970) (lf 12101532530700077006856) (lf 141304291786976)) (node (lf 14026940557) (lf 7449468967) (lf 123709622509721) (lf 3408183)) (node (lf 6789122479188201341064) (lf 104465886920854) (lf 9445746397716005191840) (lf 3342703)) (node (lf 53328528744465) (lf 106115691405495) (lf 62129856897071) (lf 53328528744465))) (node (node (lf 22541666230281) (lf 97318121824393) (lf 1925339) (lf 3326221)) (node (lf 1220629) (lf 35737416605737) (lf 761947) (lf 3211591)) (node (lf 102814874558611) (lf 864792845495894168) (lf 130857387475110) (lf 3506557)) (node (lf 123708011454621) (lf 7084410014100092207262) (lf 13577312605488510795824) (lf 123708011454621))) (node (node (lf 900812294115631236) (lf 102816082665643) (lf 62128917192781) (lf 3490073)) (node (lf 1237015) (lf 106114751766697) (lf 53332690034775) (lf 3293521)) (node (lf 8117288054694580748428) (lf 33539064438813) (lf 131957033337000) (lf 105565599039546)) (node (lf 1351717) (lf 141300197744825) (lf 9445818464107210014896) (lf 1351717))) (node (node (lf 253969) (lf 130303739125925) (lf 22817767492) (lf 3309863)) (node (lf 118209782210711) (lf 1515669) (lf 1843297) (lf 3408225)) (node (lf 12819095707) (lf 12684992669) (lf 7584194605) (lf 12819095707)) (node (lf 1368103) (lf 5167947781) (lf 2089087) (lf 1368103)))) (node (node (node (lf 10000343173) (lf 57727649128487) (lf 128107668906183) (lf 3195139)) (node (lf 11879587985) (lf 12819243183) (lf 119311374549144) (lf 3391803)) (node (lf 7969822190145161576584) (lf 31339772715033) (lf 7315726405) (lf 3457393)) (node (lf 87046201075363972919787536) (lf 106115691372719) (lf 132507192090855) (lf 87046201075363972919787536))) (node (node (lf 9740205152083120300036) (lf 8560081976655523119240) (lf 5436448781) (lf 3260687)) (node (lf 1946361877) (lf 62126769446957) (lf 6510321693) (lf 3408201)) (node (lf 120409073901723) (lf 11584834534455803985946) (lf 7047274537) (lf 1245208)) (node (lf 123708011454609) (lf 1581121) (lf 141303419363565) (lf 123708011454609))) (node (node (lf 42334217805837) (lf 102816082649251) (lf 12396644407632368042000) (lf 3326235)) (node (lf 47830836387863) (lf 132504104607917) (lf 53332690001951) (lf 3473749)) (node (lf 8117414157133615890572) (lf 4362575917) (lf 16040960235) (lf 1638472)) (node (lf 24741763391493) (lf 141300197695665) (lf 9445818463007429755056) (lf 24741763391493))) (node (node (lf 1433745) (lf 6936768500368374268044) (lf 186923151294484) (lf 3457321)) (node (lf 18143619768341) (lf 1499191) (lf 1585320401323032608) (lf 3375461)) (node (lf 14966841503) (lf 35738356244511) (lf 892973) (lf 14966841503)) (node (lf 10847144912193109418018) (lf 1630279) (lf 141304358887615) (lf 10847144912193109418018))))) (node (node (node (node (lf 141839281831940) (lf 127005338443943) (lf 15436677319) (lf 140754602934462)) (node (lf 5435957261) (lf 8707709976289488437388) (lf 122609976533143) (lf 3309867)) (node (lf 10330428900450345598996) (lf 105015777091735) (lf 141302345490649) (lf 3539301)) (node (lf 53328528793625) (lf 69823350956079) (lf 131957302051020) (lf 53328528793625))) (node (node (lf 13221601413) (lf 89462576903014139050622984) (lf 8560262138234951729288) (lf 3350935)) (node (lf 1543675923) (lf 16040452263) (lf 14832853147) (lf 3375425)) (node (lf 50031738724379) (lf 106115288719529) (lf 1603340847951675428) (lf 3187075)) (node (lf 123705863954585) (lf 105015911309487) (lf 140203773485287) (lf 123705863954585))) (node (node (lf 110511187370117) (lf 32438747504683) (lf 14832738501) (lf 3490067)) (node (lf 10268876947) (lf 62126769446929) (lf 123709890977949) (lf 3195211)) (node (lf 1286173) (lf 104466222637210) (lf 7047028777) (lf 1277980)) (node (lf 2617548835) (lf 11806208975238779568160) (lf 132507057856721) (lf 2617548835))) (node (node (lf 95118293082253) (lf 1417261) (lf 132506252353737) (lf 3277089)) (node (lf 118207768879251) (lf 132504104607889) (lf 140202833862871) (lf 3424599)) (node (lf 4228112411) (lf 106115557187741) (lf 7584194667) (lf 2080894)) (node (lf 11342749859) (lf 9445602264933595480224) (lf 843831) (lf 11342749859)))) (node (node (node (lf 10872832132) (lf 127005875298467) (lf 57729796874309) (lf 141304358904001)) (node (lf 9731940489) (lf 4228243499) (lf 118761685827734) (lf 3457325)) (node (lf 119307817394327) (lf 104465954168982) (lf 123709890896033) (lf 3211631)) (node (lf 35736342732817) (lf 69823216705591) (lf 69826572574827) (lf 35736342732817))) (node (node (lf 7231862348606289805445) (lf 89464347826477860678582280) (lf 181426532859980) (lf 3227913)) (node (lf 10403094675) (lf 35737416622121) (lf 6510321755) (lf 3506497)) (node (lf 10404368998033204142098) (lf 12953526425) (lf 1071984270166769830) (lf 3416479)) (node (lf 123705863938201) (lf 140200551866527) (lf 1144046262788374702) (lf 123705863938201))) (node (node (lf 110512261243017) (lf 10994520702001000833058) (lf 14832738445) (lf 3408153)) (node (lf 10268876933) (lf 106114751783081) (lf 121510666272924) (lf 3178833)) (node (lf 86322065875085) (lf 1548349) (lf 128108608430249) (lf 105564659515436)) (node (lf 11476967587) (lf 141300197744829) (lf 132507057660081) (lf 11476967587))) (node (node (lf 112711552835717) (lf 90673421238059478307651596) (lf 1008921229187940496) (lf 3309861)) (node (lf 100615985488019) (lf 1548473) (lf 1008928926708973726) (lf 3277151)) (node (lf 10805829783) (lf 12953559213) (lf 7315742765) (lf 10805829783)) (node (lf 11342749829) (lf 598085) (lf 25502122044) (lf 11342749829)))) (node (node (node (lf 1409392645) (lf 1035927981531660455) (lf 128106595147973) (lf 141303352131776)) (node (lf 10805715081) (lf 7449600047) (lf 119311441666201) (lf 3506487)) (node (lf 7969714099905612644488) (lf 1515577) (lf 9445746397716005126304) (lf 3375473)) (node (lf 53330676293657) (lf 106115691405487) (lf 69826572574767) (lf 53330676293657))) (node (node (lf 40134926016521) (lf 97318121808009) (lf 15705260236) (lf 3162383)) (node (lf 15944596496403) (lf 26941055115281) (lf 6241869853) (lf 3227975)) (node (lf 120407060603027) (lf 1531963) (lf 1908841) (lf 3539325)) (node (lf 106113677861009) (lf 9371810785588751483038) (lf 13577312605488242360368) (lf 106113677861009))) (node (node (lf 1155085) (lf 102815948431523) (lf 62128917192777) (lf 3522841)) (node (lf 30238247673875) (lf 97318390276241) (lf 69825498701915) (lf 3342673)) (node (lf 8117414157133615939732) (lf 4094124077) (lf 1925227) (lf 117660227125306)) (node (lf 24741763391523) (lf 141300197744817) (lf 8892402629997261095088) (lf 24741763391523))) (node (node (lf 385041) (lf 130304812884139) (lf 22817767444) (lf 3375401)) (node (lf 963857191877664914) (lf 1548453) (lf 12986944728738600452128) (lf 3440993)) (node (lf 14966579355) (lf 1564735) (lf 7584194637) (lf 14966579355)) (node (lf 30239321546787) (lf 565253) (lf 8523604031) (lf 30239321546787)))) (node (node (node (lf 11074084997) (lf 31339370061861) (lf 128106595147913) (lf 3227907)) (node (lf 14027071633) (lf 11745452199) (lf 123159866572952) (lf 3440955)) (node (lf 7969822190145161560200) (lf 35737953443865) (lf 7046996005) (lf 3482023)) (node (lf 88521357631641) (lf 106115691372703) (lf 140203907735787) (lf 88521357631641))) (node (node (lf 84122371432581) (lf 8560118005452542083208) (lf 6241755205) (lf 3293455)) (node (lf 1677893637) (lf 62125695672337) (lf 6510321693) (lf 3424585)) (node (lf 120409073868947) (lf 1414163272302936090) (lf 62129454243881) (lf 94568469331996)) (node (lf 8264866511433774596240) (lf 35738356260897) (lf 132507192107185) (lf 8264866511433774596240))) (node (node (lf 9887797112474236461060) (lf 129205167022243) (lf 12396716465226405969936) (lf 3391773)) (node (lf 47832447000599) (lf 132503030833297) (lf 12913288357932669026334) (lf 3490133)) (node (lf 1302559) (lf 4362575901) (lf 15906726059) (lf 1753174)) (node (lf 3020234789) (lf 141300197695649) (lf 1040487) (lf 3020234789))) (node (node (lf 1433759) (lf 8707709976289488486564) (lf 1761367) (lf 3506473)) (node (lf 18143619768329) (lf 34638307581975) (lf 123710025212121) (lf 3391845)) (node (lf 1318945) (lf 69823350956091) (lf 7315497005) (lf 1318945)) (node (lf 96218610196643) (lf 179227241021511) (lf 141304358756543) (lf 96218610196643))))) (node (node (node (node (lf 1204357) (lf 127005875314855) (lf 15436792007) (lf 1153061708313116862)) (node (lf 2214731785) (lf 1433647) (lf 122060287959238) (lf 3375405)) (node (lf 10330428896601853558792) (lf 105015642742935) (lf 123709890961617) (lf 3359083)) (node (lf 53330676293663) (lf 69823350956063) (lf 130307833036972) (lf 53330676293663))) (node (node (lf 11074183301) (lf 89464347826477860678582308) (lf 8560262142083443769480) (lf 3514795)) (node (lf 1812127763) (lf 16040583343) (lf 14967070875) (lf 3408193)) (node (lf 50029859659795) (lf 106115288719513) (lf 1892455) (lf 3219847)) (node (lf 123708011454623) (lf 105015911309471) (lf 140203773485231) (lf 123708011454623))) (node (node (lf 92919001391241) (lf 32438613270563) (lf 15906480325) (lf 3178773)) (node (lf 10537312403) (lf 97318524526761) (lf 123709890863261) (lf 3244363)) (node (lf 85837127663781805736280084) (lf 855787295844155546) (lf 62129453998121) (lf 139648446742556)) (node (lf 2885984291) (lf 11806208975238779502624) (lf 132507057856689) (lf 2885984291))) (node (node (lf 112710479126669) (lf 59926672416781) (lf 123709085524113) (lf 3326241)) (node (lf 100615985504407) (lf 7084346957107568115856) (lf 140202833862815) (lf 3359067)) (node (lf 4228112407) (lf 12685107373) (lf 7584194667) (lf 4228112407)) (node (lf 11611185315) (lf 9445602264933327044768) (lf 712759) (lf 11611185315)))) (node (node (node (lf 1089541) (lf 127005875364007) (lf 12101532526851584983048) (lf 141304358772929)) (node (lf 10805715085) (lf 7449468971) (lf 122060220711062) (lf 3522861)) (node (lf 88520954912905) (lf 101167352037526) (lf 141302345474209) (lf 3244399)) (node (lf 53330676293661) (lf 96114251527134608856825886) (lf 62129856929839) (lf 53330676293661))) (node (node (lf 1122313) (lf 89464347826477860678565896) (lf 1794253) (lf 3178765)) (node (lf 10403111059) (lf 62125695688745) (lf 6510321755) (lf 3522881)) (node (lf 87421711769747) (lf 12416524441) (lf 127558852591782) (lf 3441021)) (node (lf 106113677893777) (lf 140200551833775) (lf 1974385) (lf 106113677893777))) (node (node (lf 756688309946753156) (lf 10994736881380318609451) (lf 15906480269) (lf 3424537)) (node (lf 10537312389) (lf 132503030849705) (lf 123160135041180) (lf 3211601)) (node (lf 121506840682637) (lf 35738222026781) (lf 132506789159081) (lf 1409068)) (node (lf 11476983971) (lf 106115691389105) (lf 141303419117745) (lf 11476983971))) (node (node (lf 112711552966797) (lf 90673421238057828838834188) (lf 1080987069898653840) (lf 3211559)) (node (lf 118208171532435) (lf 12416491669) (lf 1144037465621479582) (lf 3318163)) (node (lf 12819112095) (lf 12953559197) (lf 925805) (lf 12819112095)) (node (lf 11611185285) (lf 630853) (lf 208914457788476) (lf 11611185285)))) (node (node (node (lf 2483134469) (lf 1035927981531652258) (lf 119311039013063) (lf 3162371)) (node (lf 11879456905) (lf 11879702699) (lf 123709622395033) (lf 3522871)) (node (lf 7969822190145161576596) (lf 35737953558569) (lf 9445746397715736690848) (lf 3408241)) (node (lf 53330676293649) (lf 106115691405471) (lf 13503584177088541540398) (lf 53330676293649))) (node (node (lf 40134926082057) (lf 6789194545579406164104) (lf 5436448837) (lf 3211535)) (node (lf 1677893651) (lf 62125695672361) (lf 6510321741) (lf 3342663)) (node (lf 120409073885339) (lf 1414164371881812010) (lf 7584161895) (lf 3383707)) (node (lf 123705863905425) (lf 9371810785588483047582) (lf 13577312604388730732592) (lf 123705863905425))) (node (node (lf 24740957921293) (lf 129204227498147) (lf 62127843385361) (lf 3195163)) (node (lf 47830433718291) (lf 132503030833321) (lf 53332690034719) (lf 3391829)) (node (lf 8117414157133615939724) (lf 4094124061) (lf 7315742763) (lf 1523770)) (node (lf 2751766563) (lf 141300197744801) (lf 9445818464107209818288) (lf 2751766563))) (node (node (lf 148437157003280) (lf 130303739125901) (lf 22817570836) (lf 3408169)) (node (lf 963870386419851410) (lf 1351829) (lf 1585320401457348640) (lf 3490145)) (node (lf 12819095703) (lf 35738356244535) (lf 7584194605) (lf 12819095703)) (node (lf 30239724216359) (lf 112713432342661) (lf 69826438225983) (lf 30239724216359)))) (node (node (node (lf 13221568645) (lf 26940786647049) (lf 8560262142083443769540) (lf 3252619)) (node (lf 14027202705) (lf 12819226795) (lf 1794139) (lf 3277119)) (node (lf 1269787) (lf 12953526455) (lf 195720318353476) (lf 3539313)) (node (lf 106113677910173) (lf 140200686117047) (lf 140203907735783) (lf 106113677910173))) (node (node (lf 92918464454789) (lf 8560118009301034123400) (lf 5167947789) (lf 3326223)) (node (lf 1946329093) (lf 35737416572945) (lf 761933) (lf 3457353)) (node (lf 981871590655615122) (lf 1414164371814563866) (lf 57731273269289) (lf 117658213859356)) (node (lf 8265006124671624773776) (lf 35738356162593) (lf 141303419363561) (lf 8265006124671624773776))) (node (node (lf 9887797121270329483268) (lf 1053937981860438178) (lf 132506252353741) (lf 3522845)) (node (lf 10256777044239291965458) (lf 106114751733905) (lf 12913288357932668993566) (lf 3539285)) (node (lf 2214846487) (lf 4094009373) (lf 16040943787) (lf 1835104)) (node (lf 2751766533) (lf 7121298999747529801888) (lf 1040471) (lf 2751766533))) (node (node (lf 11678236816) (lf 8707655931444491223180) (lf 1540282755446259734) (lf 3522857)) (node (lf 18143619751945) (lf 4228309015) (lf 123710025212113) (lf 3424613)) (node (lf 18144022470681) (lf 35738356211759) (lf 7315497005) (lf 18144022470681)) (node (lf 100616656707747) (lf 179227241136199) (lf 140203773386943) (lf 100616656707747))))) (node (node (node (node (lf 1335429) (lf 100617059360931) (lf 1646665) (lf 140203706269886)) (node (lf 3288604689) (lf 4228259887) (lf 999917878962077846) (lf 3391789)) (node (lf 10330428900450345598984) (lf 855785096552431766) (lf 141302345474265) (lf 3457387)) (node (lf 35736342732825) (lf 34638576148527) (lf 1957999) (lf 35736342732825))) (node (node (lf 13221666949) (lf 89464347790445215167578120) (lf 8560262142083443753096) (lf 3547567)) (node (lf 1234000593027235859) (lf 1450033) (lf 122060556427418) (lf 3440961)) (node (lf 50031738707987) (lf 101717107875993) (lf 130857454854342) (lf 3375485)) (node (lf 88521223381137) (lf 140200551866551) (lf 140203773452463) (lf 88521223381137))) (node (node (lf 110511187435657) (lf 58827831877675) (lf 13758931085) (lf 3211543)) (node (lf 86321931657349) (lf 106114751783085) (lf 123160135155916) (lf 3293515)) (node (lf 85837127663781805736230924) (lf 103366643761306) (lf 132506789404873) (lf 1376296)) (node (lf 1306066984232058915) (lf 11806208975238511067168) (lf 141303419347153) (lf 1306066984232058915))) (node (node (lf 112711552868493) (lf 90673421238059478307651620) (lf 132505178546321) (lf 3359011)) (node (lf 118208171548823) (lf 8855234388183685070992) (lf 140202699612375) (lf 3490139)) (node (lf 6375858207) (lf 12685107357) (lf 893035) (lf 6375858207)) (node (lf 11611218085) (lf 9445602263833815416992) (lf 25502253148) (lf 11611218085)))) (node (node (node (lf 872488965) (lf 819750800968704162) (lf 12101532530700077023240) (lf 141303419248833)) (node (lf 11879456909) (lf 4228243495) (lf 123709622509769) (lf 3359031)) (node (lf 119309428072601) (lf 855785096552431766) (lf 8302034753247350751392) (lf 3285391)) (node (lf 35736342700049) (lf 96114251522628260181950494) (lf 69826572574823) (lf 35736342700049))) (node (node (lf 22541666164741) (lf 97318121824421) (lf 1925325) (lf 3195149)) (node (lf 84672462880915) (lf 62126769446959) (lf 53332555816989) (lf 3547567)) (node (lf 102815008792731) (lf 106115288604825) (lf 1071984270166769830) (lf 3473789)) (node (lf 123705863938193) (lf 140200551833759) (lf 13577312605488510992432) (lf 123705863938193))) (node (node (lf 900803498022609028) (lf 10994736881380318601250) (lf 1712209) (lf 3473689)) (node (lf 702645114753925252) (lf 132504104607919) (lf 1826911) (lf 3244369)) (node (lf 6936696433977169445004) (lf 4362575931) (lf 128108541313192) (lf 1490998)) (node (lf 93469629776035) (lf 106115691389089) (lf 9445818464107210014928) (lf 93469629776035))) (node (node (lf 918820095555379332) (lf 90673421238059478307602444) (lf 6241689621) (lf 3227943)) (node (lf 118209782145171) (lf 1515685) (lf 1144036915530088606) (lf 3342687)) (node (lf 10671579287) (lf 106115557073053) (lf 7584194637) (lf 10671579287)) (node (lf 774711505958748292) (lf 5167947781) (lf 208914457788476) (lf 774711505958748292)))) (node (node (node (lf 4630618117) (lf 1384489) (lf 114912455614601) (lf 3187075)) (node (lf 14026940553) (lf 11879702695) (lf 123159866687688) (lf 3359035)) (node (lf 7969822186296669536392) (lf 35737953558553) (lf 9445746396616225063072) (lf 3441009)) (node (lf 87046200935750735069642768) (lf 140200686117051) (lf 13503584176538450182190) (lf 87046200935750735069642768))) (node (node (lf 9740205143287027277828) (lf 8560118009301034123428) (lf 6241787981) (lf 3244303)) (node (lf 1946329107) (lf 35737416605713) (lf 794717) (lf 3375433)) (node (lf 102815008776339) (lf 1414164371881811994) (lf 7047274569) (lf 105563317338136)) (node (lf 123708011454617) (lf 9371806279240076607646) (lf 132507192107241) (lf 123708011454617))) (node (node (lf 24740957888517) (lf 129205167038635) (lf 62128917192721) (lf 3277083)) (node (lf 30238650343447) (lf 106114751766673) (lf 69825498701911) (lf 3424597)) (node (lf 8117414155484147122316) (lf 35738221912093) (lf 1630363545496281130) (lf 1572928)) (node (lf 3020202019) (lf 106115557171377) (lf 9445818464106941382832) (lf 3020202019))) (node (node (lf 1302673) (lf 130303739076749) (lf 186923151294484) (lf 3424553)) (node (lf 1253401) (lf 103366442385556) (lf 12986944728738600452128) (lf 3514795)) (node (lf 14966579351) (lf 35738356244527) (lf 893005) (lf 14966579351)) (node (lf 56628540153895) (lf 13691822212) (lf 141304358887647) (lf 56628540153895)))) (node (node (node (lf 10000375941) (lf 57728185999397) (lf 7969930299079227113608) (lf 3293443)) (node (lf 7674638256168252833928) (lf 16040452267) (lf 1558297154291458074) (lf 3326271)) (node (lf 32437673631771) (lf 12416639145) (lf 195720318353444) (lf 3252619)) (node (lf 123705863954589) (lf 140200686117039) (lf 132507192058031) (lf 123705863954589))) (node (node (lf 110510650499205) (lf 8560118009301034107016) (lf 14027432133) (lf 3358995)) (node (lf 10182728842672787832836) (lf 62126769446953) (lf 761885) (lf 3490121)) (node (lf 981886983952629915) (lf 105015911211163) (lf 7584161865) (lf 123155772080156)) (node (lf 8265006124671624741008) (lf 96716463925156082222497824) (lf 141303419363505) (lf 8265006124671624741008))) (node (node (lf 86321394720901) (lf 1053944579064430763) (lf 123709085556881) (lf 3178785)) (node (lf 87421443301523) (lf 132504104607913) (lf 12913288357382577635358) (lf 3359063)) (node (lf 4228128799) (lf 12953559227) (lf 130857723322538) (lf 1884262)) (node (lf 10773096719422698307588) (lf 9445602264933595545776) (lf 1040439) (lf 10773096719422698307588))) (node (node (lf 1187857) (lf 8707709976289488486540) (lf 122610110881943) (lf 3195179)) (node (lf 84626873552489231146975240) (lf 11437260579666835849238) (lf 141302345490653) (lf 3457381)) (node (lf 35736342749213) (lf 35738356211743) (lf 132507057873069) (lf 35736342749213)) (node (lf 127004935774371) (lf 127008023060679) (lf 140754603065566) (lf 127004935774371))))))
set_option maxRecDepth 524288 in
private def p2264135 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe5403e812f06891b4609d800a8d430da440146218d42188234fc6a10d3d199635086648cb31a8432c46318d4218c2215c6ed085501d6376807480071bb400146c78dda1b42337c71f0cdd192638f86488d671c7c35946c38e4a1b0a30cc7250c3118be392862e8c671c8c31946bf8e461c22357c7230dd1071e35781c68cfb1abc33e468d8d5e1a3231dc7210c751aee39086ba8d331cac34c46418dee190231bc6f70c6d1af637b86be8c871c6c32146698e361c62333c71b0d79155e39a8556893f1cd424f463f8e6a18fa053c735014d155e38285568c871c1c2ab449f8dca127a320c6e7093d10ae363842a838f19a40e3463f8cce071a053c63f014d18ee32080a68c6f190c05340758c7601d2319c63300e9187e31b80748007187c00146218c42000a3b7c3510edd0b0615f82c08fb70c9c3ed4809869e2022437c54d10dd22961d386068f130a6c3c44877853e21da42fc3ff10bd18e631c80748c33186400148a3807a08d2450c3eb0819227e0fb82288d2f1cd434b47bf81321efa44ec0ef06150b2616d82c900f9226e12983408f17011c3c5489984aa073a44bc0f10615112e224844b04fd225627186069127215c2f5489181d2121a447c04b023522361b4870f84ae0d0234ec4410892175232fc0750c661c8c32f438d80f201dc1db42c1855a0b041c6869d00e918e6387863891171124263478b88ce1e2a444c063029d221e2c085d4910b151c2ce85d68997050c2654883865e0f9a440c3ff090921fe07184888fb70c2c18480e50fb521f6070811090f705d403e487987360e6403e47bb85ba1eea1d7c3ad075e01f2266c0e902311326266842d099121de2ae825c90eb0784129827890e7094c0e748718262054a437c2e110db012411e486b8b3a151c29446158e461854001462b8e3e18aa183c59d0a4d013e19183068033024c00c810d009d21a625d85ea90cf0ca417b46c98d9210aa432c107105e0f22413c539104e211428f47bd861a0c2c15087bc90c7217440285ea90c30db417b485f8096108a42ec4b708e5035e06b80d30c3920ae1a7882a90b70fac28e48598bda215e402847290ab17a43ce85b490a707f43d2485185ae0b1c03e47c78dfe14723e0c18909f11bfe3e386fe8ca31f0432846538ada17a2326c7210c99189e31386528c6b18d403a484f82e60502426c45b109701d436587230c65212610283088cef1c8433b4839817220e23b8c3c70ee219da423c45309f11e46077830c8cf30d3433c46c58d8a10aa33cc1870785193e33c871b0c9d1b563c886d4908b1bec33a484387d614fc29148418ae2147a279c4cf09e520fe1f58474907b0fac23c483b81d20c2a41cc189106f00d4084483581d20c9c185483383fa0c22418c1d90459098614d81cd04c120be3b8864c905b03a4186482b86ea17a4414c77b0781209e29c81f7044920960c987a30bd11b7e39a86de904706cc16e832f07c9208603a838f0d3b18e4387869c903f026403e481d81ca01f23c7c78f0d2d206e166807c9033167440bc3ff0a4d205617182cf00f91b06233807c8c2f185c360842a902703a43e648118586203e22b85b4901b10142a5840090170d0c252860690130dd42f588078ef60f12402c72d0daf1c8436b48038fee01f4400c12f074a0d0a3fbc2510fed1ffe150823c8ffb0ffc24646c38d8610aa3fdc375066d1fe61b283428fef0e8c1a047f587520eac03e47f383e2073a3f8c4e30c051fbe0f081ce8fdb078411a47eb84a60d1a1cac39307291fa60b487e786860d1c3eac16d0fa90b16162807c83f707ec12c81ce8fcb0e9c18547e3873e0e8403e47e1847a072411f47df896e13e23eec39106151f6e100807c8fb3094c13d47d7859a08f23eac29d00f91e063c081468cb71cac32d47d383ce0b5411f47d1875e0c2a3e7c20504751f361ff848a8f9715e42f447c986e60d22345c26f0d1617a23e3c71b0e5d1f160fe830c80df09e413d844d00dd0e561ca807c8f871bfc38d86d8860f080418347c18dee1cc23dfc2990f7b05b403e430787320c1a32ec6270cb91a2e397871b0d151eee165807c8f731c5437dc72b0df51ede1cb83428f6315e413787b10a4510fe2128423087e0fda3dac3ff0a59191e32386558e4a1952343c72b0d0d1ece16881e7065208d233fc7250cfd1e063c0865a8f631a2437ec7210df91ebe19687468f5b124c3ad47ab82e604f23d4c5910b121e9e03a842b0c6a1c9436147a586120c340ba80f28f471dec1e447a189ea1aac37ac6f70de91e7e27a87298e521cac378479d8ef21c5234ac6270d291e6e25c818d09e91e6608e83368f2f0c6c1e344d789ae13d23cac18707911e4e102852c8dc71c8437147918e56192a3c7c7350e4d1e3625f85ea807301d401c86330e4618a235ac063050518f635a862380ea188c31e478b80c6027a3c4c1cd04291b6e17080450479189631286da8f0f0a0c13f81cb04c11e160c9877e8f071dec1e147818e561a923bfc3c30efb17ac3bdc6a50ef31cac394477788d2144a3bac32907bd1a3e39a868e8ee7001400481ee8ee31c84353476f828e051402b8121023e187600180750c321c9431a461b8006187430d476d8e361bfa356c6270d591dae39586d48ed3000c215861b0e3e1b123b3c46905c2175a0cfc1af033e01f23b2c3eb08e112be25784d109e9) (ReplayFast.packedGroup 6 0xd5443448f1863623c246bc31b11ad228e16988a293bf14dc42d499d8c162672207c36f081d1fa603b87e892eb151c4ba49dd839a084236ac4bf0da9276e12883409347095c1a3479586361e52373c48308fe107a09dc13b0012001421886e713460d1a4ecc049007a100c4e3800a93af0e4418448a383d2228a20cc48d083212224eac9b5046e078400547b5840a152c3da49d390f2225c03e49d184020e8c18446678cce11c24e7c98f0615273601e823e90871cb437e8842939707fc29449c98ef217b24e3c0ef091927161b4813102ad26e618681750611114e22989b893871f1c2f649c1896e26fe4dd885a8e5312ec0c68728937b1de42f549bb8dfe17ba4dcc18909761ca627c87290bdd1ba64c786e8936f08041d68308936b08dc00d823c936707a411f49b1840a0c324d7c5750bd1263e056898e935b15b425b85af0f3a179a4d5c0b9135312fc42c49a786b21f2a4d2c56d1256266a1b1c36312e20f724d1c29d04b926861c883de933f0e7418483e5040225c24cec39f12d5266e2b689998a6a147a4cac8791329265e1b882f6932b01f4075830a9327012c11f4991809208fa41bc193063620da4c7c16f01e5263629484190a61262e270860293131664298498784160c324c2c4b70bd5007600e83f6930712fc2394981846e025411d497f89761e7a4bec169103d14be2a583ff0a5d25ee14e82a1039d25e61a88336894f02ac253430f8ace17a2165c32f05ba0b2c43c807d01cb039418744b3896617aa3e7c3270f9d25de08d816b022d25c60d6897092eb166440b49738b3214a24b8c19d00f91b06442896d0d8125be27186090bfd25b62ce85ff02f218023e8c0e50fa125ae2d0860092d31dac23849678ad617a24b2c76b10b918760fa81f30c39258e06883f9091525860c9895f896e13d24aec10512b702d405d861892b30af40ca83c892af05dc07a495589b213443d3495382d60c2a4a8c383070a1e9a2b2c5650bd11c1e38385e88b17164c2c587a690c712dc431479f8f3e17aa4a7c3c3105e041a4a6c01d005208ea333c6670821252e1ac83c09293110c1fb49478c6618b402d424b91b2092a49ec93d076125162b885ae8f2f064c3cb494385ba0f9a443c2b1110d1f0e28e87c308e11b560c384730daa040a429c31f10a525061bf8185078524fe15c8575078a1dec2f4493d85420a8c3004939853624e249dc131068524e60e6825c90370b8440d4163828a051c0b1805d0c5e18d249bc32510f224d6184830b041a2072499c56911690366190830c81ab036406a861c910f076c413446185b6118444347a38f4617ba498c5a50c0124be2f4879d0b5d24b6491857912571db439785e8925312dc2f5872d124f1b5c3b2492585b20dac1f349238af222d2490c2a3041d247e23a86d5020919661f585430a39155619b80a5066a0cdc2aa812b0cb21b2248ec31b0172061c41b491b8962246648485ea922f15d415a8854920b0dac4824915819a002a3e6c0ef0f991f7e25b890b0bcd199e33386d88f2b0afc3ca419188ae06443ef417d823e05f40a247a98b6a16bc22b84510f51244e2b68541006a0fac25b84530bce104435d872c92231bf428e4785896e1e12487c389070e187a486c0b9097e215c481490b8e5a1b5c23c49098e5a22f636b8470904b0ac441246b58c1222f2207c2d70d690ff61fe840e920f0cc417b490587c20f9c16b87e285130a44144822492070d543c649018b3617fa47fc1f1061123f61588193079123ee1558383078123e62a388f7841614a247ac6fb11e70fcc0ee85208cab195409548f1857a063c1e448ef87ba225c42848ed86da0dac39d48eb82c20cda474c4bd0ae6179a467c31d07ce233c1f041d383a6186c418c02f1061074e0e981f30449239e0c7861e91a715bc08348bd89c61ddc1d78604838708b40e1822a8adf22f411541d984ce09ac0ec805a8ac7158c469856f0d85239618e839d0611238e1ce830a91c316bc2da829111bf212c22c48dd83260f0a46dc4630a2523660ea851e91af00c40c7810891ab0894008822a8b1b186430d86350b1a1b12269c437086a11e221dc473087611d2255c18106f20f0a24fc4ab09a6127a469c5630a460fb436148d1828e11e402983e90055233e1cd8814919b19bc0fc45638ac6147a465c4ab08e523262c585630b5d231e2ee875a918b01ec03b82e88cf30dec33c48c386e6161c30048c182420cea45fc26f04ce016c12386170c5922f60f880d1062122ee1c183850c3d22e622d86170d9522de31086d2907302e425c88390c961dac41e48b583b6147a459c5590b5122c6184830d02ea22be05480f28d670c6c15f81930d660f1a456c76b08f11ee63dc85ae915702e425c84728e6b0a8410846b38d561bd435386bb0c9a0c6c39a43fb8c3e1acc1fd48a9848a18fa053c0d3014d0ace159805504dd229e06680c5001522862b888429083150c450480382b2055406281408e6b064c01a854508a620dc208846f09f11cae121861c8e4b0ad42da463d8c7a0ff2391c1db10811c8603b82e68e3f076c116471b82de02b407a471986d2018c13c470988d2182428b4707855e15943d3470588d218242ec46f786d21ad2376c70f08651ba61d3834884eb011c233809e84e309d4138802a8dcf1b441a146e5874e0d021a2c03d013d0b1e1b082c705ae)) (q (ReplayFast.packedGroup 6 0xc6c325864d0cb61dac353814708f20f241e188fb11e2005c21e82b102c5163e4b3858e8eff12fc3bf4a458d420b6c37b402f805e0422521c3ed08f1265e064899694830fd40154a3f81620bda51ec1e705ed121e1a08487068d28ee0c6835b078528e60c684bb0efd1d261a78748890f05c409e40e781ce121a51bc131134610ca3ecc1e50fb11dfe1ad877e946b1d5c519c3150e9d28c6474858a924314b429381c9124128be06180e1022d261e19080e91456261c5124a2d8a72248a515c0e9140b045c08a80930f791cd602281a70221066e0cd8a0481b31cd406c4a1f86b6287c3a149dd85920a0a4bfc341061207d614d89dc810b02140fa48898262222403e410f831a0d6c4bf410b8216043a45dc61f11760aac1e34a2987d625a2513c07702da0444028c01b00a1289606180cb0015287e064832106960d641a782f70e9a1d540f68a1e944712fc33d4a218dfe148a50fc0370d42002c0d380630262053a087c10f034e1ef2475c1e303d6002a2aac8eb0aa928760c984b70f0a17cc3cf41f7863e08140f181f69437006c01484208f4b00243d24a19918e1d8a50bc131015d28561a0834304a204bc03e42cb840a0b2a509c4b1117d2846005820b0611283e0d981a100f928363a685810afe10ca505c0e3022d282608a811b01ce011403e4a0786fa0abc1e04a05834e01f2501c1a70222280606380c1001527fe2d3880c8fdb228c16987ed00151e2e16d81a70f1527f6105852c93f301f41d7889693eb0ebc3ed47c78f8e194a49ac3af126927ce023807c8f8f0fac3e349ed913a002a406c531101a14a246ac5490b3a14aa462c5a30a6105860b3882081bb058406e48818eb621d62f0875e90b70e9c18848198ac214720dfc15302ae05ac04681be900f123c28a4805816204123f7c59d12dd1fae24788808f4b082c3d247978b3a151c2e747718a8e0c1a38ec54710311ac625b86b08df3168403e44858806121235fc59d0a5119ae25b867a8c8f228c3f7800a813b025c04e823c8853150428f412b8ae2150445a40dd814a04ac32380dc83bf1afc36541c78852186412681c68007000c33581de8dcb201c2f745738ae617ba34ac2bf078113062b984c10bdd10de21b87a68d2715d41ac85e88cf70fac2b6867388e2199640285e68cc30734107464f86b224b231dc0e1061918de0f388668c57098c2c2462981a20bfa2c7c2b70f4d16361aa8862858f26e44e8807c832f0d6425b87a281a70d644a5877b0f9500de1b4825313da034c2c6834107560b1c3b0836904a6065c4f089f306821d1c1b980370ead16360cb89f913e62784069836904a627b40f282790502073c2c08297118a27f2181c58f13310b1e164858104fd034e1b4825313da27d44f6825306d2079413c82c70eae1fac219857f0ec20da44f68253068e04bc43a874701a6065e1b489ed04a60d1c09788751136094c1b481e5039e25ec10986e50ec605762ed875e81a70da444d8373006f15b415f85410b5a27e44f989e106d21fac12989ed03ca09e414081cf1402026404a89ff03e2280c1a08347062a047401b80d302ba0bdc0ac8331089210cc2ac819702260c0c06884e3090a0bfc1ff86910eb21bec42d419789f6141c2ff415d862a032439c86bb0d4a1a4433a83c705fe03ec11540d38eba222c0ac80c90e721e5c35d86a4806f07c403f856d038212a425e84b1006e034c0ac40db8c4a19ea069c0b107d60c5415f854101921ce401a864f01b62444115815d01a61c5c33a85af11ea163201bc4a900fe07040a181f1039209e404c8159016212dc25e83150ada0afc2a080370df21c0c37e868f0cfa1c5c11588d50b6a281422c4037896e12c425e83150ada0afc2a081dd006e1dc411586730cee1a3c38b82ff0b6a16bc0ae84590b1a1b4c0538665032d07762a081dd07e627aa01bc6290e3a16d422c86cf140a18ac30d8693006e034c31b46298d5a1a541e38a0508b216d438987170c761854314803701f60bfa31dc0a70c7600dc0ae862b0cc2065a502c6cf0c56186c01b80d305fd280e4fc874e93ff27cc4f089ed04a60da44ff81e5140309e40e7829705d127fe1b489f913e601e403b89fd876a226a327c0350456193c08249fb8cfa08aa4fcc253041607940e749f78df6147a4fac1e50501233646688ba93e70da412989ed058e079413c49ed86d227b444d49e183fe278243ac875058b0b4c16249f184fe09e42b081d10a3d27be2b68760860705c43df829900fa0254089811b06061c6a4f6c2530fd60da4036806308660e543fa834702e21a841da897b054a09dc2af49eb8ada148a4f4c7630eba18243b047eb86d204d43f549e7816a11ca3dcc3970681163e2c787b88673090c19c49e5896e11e24f1c3e707c20b8c3f1487b8af226fa35dc7790bcd1ac62f3872d0dae217232fc135068515161f383e10532025443d40a3814603721fec30f0bd217ac2bb84ad0f4d07de4dc8309039e0a741d941f58cbe065a06dc545057e00d418d83c70ee21a9c0fb81f503e6193435d8109020e02ec4ad80db01ae1ac422a83fc93c30784439471f8a861c7a3b8c7710455166612b857f0b32157a4e0c32f008a04424cfc323133d1b5605c86d4927f0d6449f40a7816a029a383c2c30e0d074e18c81d28a6f14dc4e0472986b61ca2429c00910a5204e249881290d3) (ReplayFast.packedGroup 6 0x28e1d187590f8e1d1c01a831b002e1d740c980a30eaa0dec1a78a3911ba253c35186a50d2e1de42f485eb0aee12b42aa40a38f8e005c3ae87470fee1d343ac85430636231c0518a390e8629442fa8031096e0fac4f587610eca1b64522876d1031028e23d87c70e8e1fdc3a6837301460d6c3a1838114a217d44f5803114a5028e1c1838506e60be401a85430636064c05186a50d4e1de4326867707fa0af446940a387060e1401a831b0326256445d83fd0c921ccc31388370146041a00bc017074600c43b08217063e231c2ed80d281bb00c43b082170be20c4c2ed8a1901a71d7c29782050a920a7407782cd14ca08da00bc74707460be400b875506f61f1c18d80d30e9a1d6401a8543069e070c1f5874312360dc421b8697118e11ec1d2817b066e246408e80dd0952054c058891e874b0c6c1a7894f01ba0cda00bc0170747177c3a740178662005a1c0c369111a197c2194331918e0c7c4e880310ec2057414ec31f042e14bc102854901de27845328980802f1d1c3e3831b002e1d3c1c080d30e9a03dc1dc83310be20d9414e87470f8e005c3a7838101ee0ee419887590f8e0c6c069874d06ca00d43bf84a70e86294406882f7142e27aa00bc747104a231c3ac87c70636034c3a6836500621dfc00b87610e8629441d283a30bea0b240cf807d13d6018c3368718904b0dcc3ac8747002f25442a187c707d6005c4d38080853b0d6c3a18a5105ee27ac51b829c894f1f1c18d80d30e9a0d94412894f0e8629440bd84a705ed25461ac835b01031d343a18a51010123ee0f882fe90cb12dc3cf4825830e0c6c4a78865020e0af432587790bd20c3c259857712a11fde18d83590af22092014c0290015034e15880d28c9f14e432747c78be2176c2ef873914321d7c3a789870922124c3ae8759143e24a23cac4c30865129e38989ea876b0c843a6836514be28f214ec13112760d1c14e8257033e0ed40aa871302f201b42538432867b047419e46b3863e2122297c31f13610eee18f830a858f123c20141f78ada1ada018c5df0e9e16b42ed85f1077228643af80310e8e081418f8791061226e447582c70eaa07dc1d9834f00160a9414c852f136a27bc3ac85330f8d0b1e18f8205058e26042a587590cf612fc3a18a79149500c62d688fb057e0c6c018875506f60d3c1e086a50ef227bc2f440318b5a23ec3ca874306360afc2f88a1906ce00c41dd874d14a200dc4f785410bea002c4f580690fee1a8403f86b30eb200fc01583e90a3a1c0c37e86ad0e5a1c5c1e385e70b5e06042588a308d671e543a186b30cf61d74254819f02b117d60778a16806323ec18d82bf0b5a176c4f785f5006123ee39c85df0bba176c2f8874f14321d7c4c384910f5a1d7446fc66b0eb1217e50088de87df0fbc23c458f8552163a181c2b5060519fe2a5885e8b1f0d642c741c78cfe071a040c36911f5003e040800e91130da44444a2782ea289a389c3690e2528f61908a6090bf124c42f49e38c16278a51bc369146d28be1908a5c93830c8451747d986ca1f62330c1b3138118de1b5863685370a6c33049e181e201f24aec18b07910b0e0c782c3078d2476237810291f700dc32f83411276094412b800b033e10cc0348a8091cf1d0c1b3874d14a228f2464c11d10531fe43a64693865a29a21ddc359057220a4349424b83ce0cb41b289e1144a0bda018c5410f2a1d0c15f837306f60e041c1838511921d543a7835907761d3401888e90bce12c4524824a91bf0564034800a919b12f42bb85e68d6f0fac33cc53f0a3919c60c08a5a8957074449541c3923a20bc33c40d58d5a189c33e88f1038618d406a895c886f00d435186b70e4e23c425588fb082217ac18784368cdb0cfc0a744778302239a00bc187097e005c48e40318a821ccc39684770c4e1bf40f888d9062207e4068866d0ce2256c03a803101fd11de2a087330e5a1cbc33e86d70dfa19a411588d90b6a00c446f8635097a0fb44ad8476919315b415f85e90e661ab41e488f10e5a1bf436b867d070a0e0c1c0854111b2215426988cd0455134e07e84d311bd1c4e0988a3702a5092e1c183850c6a19fc1bd82bf12a2162c46487130e2a155c37d824a950b11642d848df806200d446f47e780c61f9a51bc4c3098a28da328c65102051dfe0c3877e860714ec181479586b61e54541c77b0f192a06262815894ff153440d8991040208da096c0eb025a02ba4c8c54d1036264403e4a7d9276299253dc83313d929e63a183b90162229c53b81f706b22942495c53f125529de2b683eb0bd21cb453ac6d708e929ce1ac874c94e30ee4537ca350e8d29b6022811a94d70ae44a24a21930e1d7a4f5c1ed03ca002a4d3c9a70af2076c510492b87d615b449589ea94d3079c4cb478d86b61e32361c4bd0d85299e25885ea8607076c2b8830294cb23ac3a34a638a7222d2530ca5d05ee032c1848341039a002a52fc74d03da07940058a5d81c20c2a52dc18f0c6906fe09881bf015d29662b3851e915b22b43254a5786361ce252ac8a70e85294e3b08581148929463a68a4d0e8500be05d802e949f03bc2444a4d806e229a525c36705ed26b61f586728beb12dc2b685410bce26b439885f50dea2582524c07f0d41291e12082668e3f0a7c3c340fb81f6088a19ec2410679003e007894682c70ac438f40178172))) (q (q (ReplayFast.packedGroup 6 0xa2c14985750e4e1ccc39787310d1a19a413582670b62005421c805b0c5a1abc26e821d0aae185a053c37300220ef41be85e5002e061c0c9818f030211dc33886230c721bac26e80b50aea098c1c183430682047412080a7038221dc08140b584c60e0c3b183430682088408e82410382029c15e8a67043a1cc2053c0a714ce259c36185ee814f1c9c39980a70d1a186c135801504cd00461b980110636052c03880b5027b02e443140b5802e0dcc05a80110636052c0388313097e02e4131837301ee04f423d847313561b742ba865d028a04741a487630e8e27a442988770c0104f625f80b90286098c1b9813d0aea17bc399865d028a04741a481030e8e20cc43b413d8ec61f9418480cf02ca0d240b780ad027a12944f4860282cb157449c407186260e0c1a080710612073452a414b862e1d3a039c07305262a12084c073052616c42d7840b08b101c608482f68023004416080b5002212fc038830f02ca1b52038c4bf01721ccc32e814704ca26aa008c0b500220f243528779135e01c2081c763019f1d7444a875a80e3052c06780b50022040c1e486a50ef2259c53386a70c9a1a1c00b85e50e860d9c0384103897a15f43d1407186660dcc1a082410d92040c34f807300e20e3a081c1030d91052e00883c90d4a052c1b980170eba1d8c136c9e904b31fc43ad41038c6200bc02d857904d5033e05a801107921a943bc8a670d561bd43b5826306e6005c1c18103019e12dc0cb896512be279c15e80bb099e18841368340819f11ec1b9801701ee1794067410380220f2435280b504c60dcc00b80f70206052c0b0c7630eba033c4f487f0820700441e486a50206052e25b89bc82070dfc1be8017016a00441e486a50ef21aa42f5837307060d041318763044209641a1810300fe052603e80ff825e1d0a067c38306860d044c7876305fa29540e6885b0e9d004600880b505620a1c15b82b9054e098c199801707de033c4c287310dea05844af40cf87060ccc1b980f70ec61d741a1834110420bf40ad8165016202ac52a800704b2096c067807d026a052c0a4843308be027c01680ff137a192a1f7c28706660dcc25b882102ca1f2c131876305fa02c432842fd87060d0411081cb05ee1d3c18f874684430e0c1108340821329f43a14011816a0a1c15b82b9002e0dfc084830f0bca00441c1837305fa0d02187ca670b1e15f42f742fd84c60dcc39687310dae1bd44af86230c6a133c37784df1196256c136c1c110ee0376303876280231cc41b980dd0c460d0c377811d09ba087415e876306e603741a0872d0dae1ccc008826d01760fba136c72706e603741a1811d014e0d0431a82630c320704110c87705f9004612086350d1a189c00880bb12b6251c0eb826c82130dfc05a8287056e0ae400b84b1097a163c39785e50207188c38884bd096212dc1b980dd06821b2415e824104410046120826302060424007826d0022035c0e088770ec60bf64f486008443190c2f1859481bb0ccc1b380dd0e8a1d0421b873e816b0dcc05a80b9097e1d34110878c85f712fc32d88c902890886399865d04420512160ca83079109c63be83c8816b0dcc05a831b0253071c3a340b586e602d414383c90d4a1de44c28080816b0dcc05a812902ce0204126c9650de2257a110c11d0ff1087625886408253005c1b981c70e8e02d41998129043a2082051c0a308761e9a10ec0b506e6071c3a3812900ea1a0c19981d50e4e1ccc39686ad0c4e1bf40818109005e0bec06b83c9043a088431f88d90ace09320eaca670aaa0c3a0e3ca5104e104a646b882f11e102d61b980b502ce2194040c0810eb902d600b83330a5e2084297801706e602c41388747017602d419984a70e661cb439886ad0dfa0f2431c86350cae04a40ea861d0c4e0bf41fa81c683ab189c31986cb06660b0437a846f03aa13e422d803505fa041a0eac6270c6a256c31c86eb0bca0bf426e810703aa19041108a590f4d11be23782fd020e08741108520894f129c2aac4bd0bd5129e2978a67061f0c3c3d342718662129c473874d0e860b4c49d82ef006e197c1a0800b0dee095c01e8271088a10ca297c37300fe129e198874d142a1d0a21bc6090fe1107625e857287fb091419a43f5843a041a1d2c049013d0e1606289c50fce1c4a0f6c06903da27721c0c3590e910576196854d02b902fe32280be86f712c423841c38a9a175a0aec04b0fa503763a983670e7900c6190883a803b07f400540178f8e00743ae85df0e9e0dec00b8755069e28740e1831b0e8d005e2ef874f00621d8400b83810e8e057406e8a390e850e0600b80310ec2176c3af85470be228641ff85df0e9e1f1c18d87f714721d341988a510e8617d44f582f70a5a2914180858107010dee2ed875f0bbe1d3c00b80310ec2151c2f88a1907fe27f43e3875d096e064c1bd85f30eaa257c087879f0de21d0c1ac8779114e1d342f385f50ac227ac522401d918e0e8c00b848f00621d84231801c82bb1d1c18f836710020e1417a8a7e803b05741ff87cd0a8e27f420e842500160fd400e4385863e27441b3880105ee01f4475886f026224ec18280ae87070d9c3a1433186ce0d9439d42cd804e0bda15ec57d0ad61b22069c6270cfa15bc08240a38962224a00bc3a30146005c3ae80d30eaa0dec1a781c38f8e03743c240d38662) (ReplayFast.packedGroup 6 0x5843a640db807202ee3ad80b58bca1d3a017c1d50c1200e407b826d0e9e034c234827d0b3a17fc270815101721d0c0d7802f0a66151c0b784010eb20e14081853107d600d425481f10456036c238402f82a202ec05c826d0e9e182413e859d0c020e9c3aa85ff099e034c234807700fe00e43ad83070a52173c2eb876707f210040f88561054e0b243a384070e9a02d40ed85ed005e12c425e80fb0d0e22fa0a8c60904fa16742ff84e104da1d3c06984690072054429985490a8e1d1c2008759020614c441f803503e227ec36e415184da1d3c304827d0b3a18041d387550bfe133c069846900ee01fc01c875b0b5a004400b83070a5223dc2e785d70ece0fe40f88561054e0264164808f0e8e21643a684a9096212fc25e81db0e862954017815101f6076408e8699067105be0d780790c1205843a3874d02de0bf4143c579095226fc3ac427d80722202136c039031f17943ad40fd80fa1fd44b5403984fa00e400889ef0eba064c25b83c30ef617ba01cc4e304fa27bc3b0828700721d7c3f586b70eb100e613e8761050e27bc27180fd13be1d64247848901a214d4143851d07e626640e889df053e06040c780390d4a1de432940398daa1d0c00883c10d2a0ae4157826d0e8e00e43a68733063e0dc4313880505ed0a7e00883c30d4a1a9c3bc864d123a17ba143c0110e061bf4356872d053d075600887850eb903ae0cf80eb0f2a1dda07ec2870eba138c13e847b058214943f589ef0e9e1d843ac801107d614fc1bb86a50d720f0c50382c3030218f40ea840d0e5a03f453a43778df61ada160c3a50e9d09f6143875d0fde0b04304896f0fe2168413e8377033e1d0a13ec5a109c61824201848d02ea01f413e874285f715b43d142658f420f0a126c0b9130504263ae83ef05f60c6c3a380b9030e00441dc861304ca093435284cf078a24343aa83a7114a1acc2de82a706361d1c18989b702110bee05c8011030e0f0c35283bf0ec21de41f784bf120617bc3aa8575074e0bea1f7c14b05810efe3048264813b16742a4881b013a175a1dec07d075e169c30042c7858e12321ddc48d0832100a160c18700220b02163c2c709110e962f1875e85832a0c1e1416f85821384272807d103611a4384849905fa15340b7859b0e0a1134219438f896a290a1c2c6b509321c2406943778c12118c271880681a70ebc06943678a761c8a18bc131146e0e120fcc3a7061102d62bc81db005e0604158872d0ef202d437e8245048628b423b83fb0cde07e407d402f856200441df86a50ef217b425e802e83b306042bc82b10ce2188c3d3862f0e22091c0ec86850d12155c37e8a2d0b2900be1588011077e1a9435386870ef219340178a130bd903ee370867501f611f2188c7830bd1040e153810305621754219830f8afe1d3217ec54d0ecd0b0646d84990a210a7e1e183c1030209b2143c0110f0909f60cf8777098603ac2cd843284db1074533870684d71d3415c89e884cb25943ae42218aba0a7c2d441ed8a82076c11241cd80c209f20b2c4b90289040e15382b10baa16043a640eb833e13143bb40d38c12180c30084e50df1004600b876300221d541ba837906ee0dcc3aa80d3121a1d0a069c74f0eaa0d3c1dc80d30eba064c25b879f0bd6133c399872d0c06181c35686270dae184c4f385bd0b7216fc2ce85a10b3604243a3831b12b200bc081861f0e9a186c1b881c10f0e084403480630622002c075807c821303544404103863623f206ac31f14f627e40f589cc81a71d3c3aa834f002e03dc278806506e2040c3ad810902c205942a0831b057e17a439986ad07921cb436b885509a6034c05d80d482cb16b44f7416186e2050c3a3816503ce0c7c06282f6821313c44f487610c0618044c584e50211040e1b884f1002e11ec3f880cd04da182415f89ef0bd21e740b0406582860d3c00b80f70e9a040c0328575057217a403987330d5a0f2418d87470d662202032c4f113d21d843018601131616742d0859b09ca1d7c0cf843300fa117426280650a2e12640b7864f0e8d05be40d83a482071d34278847b019e09b42c38575057217a439786690b5e028c2a0874681471acc29a875e80e70d3c2f4872d0dae1ccc346818f0ce218bc051826b00e6040a051c247048a256c05141658e8e2994429831f14aa0bda0b0c47b019e161c2d78541019b1d1c066812f81de0eea066c74714ca0c7c17b80cd14f504262d0859b033e01f421984c500ca200a053c4a50f55004600880a701f30d6c3a140a7814e00441ac835b06960dcc07c810902530d0412b889b068604bc49d865f02522454005874f13d610cc03486a102c21d844898759007e29020b0c58103d9042607b837300220d2c17c80f912760d641ad83b9038e29344f5890681f329cc00840a786e600441ac835b01010056452880b0f5500461b98011030e00540c98080802b00441de818f0302005c00a80a70af20ccc410828b0bd202d6399868d03b6099a039c4bd087a11c200ac26300220ef40c9818f0302061c1998373002e03dc05381610aea02d441085e905160a4c2ba87270e661cb439786df0d1a1b5c334826b04ce16c42d780150872016c316862f0d5e1b340848073123611d420484db01f211f205ac0f706e6098c0b0857506660e0c4108343023a02d42f4410384d6099c00a805a816b)) (q (ReplayFast.packedGroup 6 0x14ee101807c8a6f0f8414b816b103d14c616181bf03422142297c00904a600dc2434525852e083a0d7c351035d036629280d88443149411040d381a61d7a067c0cf0ebd07660ec875e807300e43af452d8d7e1d7a1dec3bd0ebd01c6038875e8497092c3af452b93961d7a294c8490ebd149e292897e8a4324843af42cb85961d7a288c7a50ebd139e49a875e89bf149444044dd8f2e1d7a26dca110ebd135e462875e89a71dc43af44cd93fa1d7a25ac67f0ebd12ce406875e83eb14940fa44ad8b321d7a253c7fd0ebd126629289d88917204c3af4485931a1d7a23bc9890ebd11d6360875e88df205c3af445f92ea1d7a226c9730ebd111e3e7875e887b25b43af443b926e1d7a21cc8f90ebd10de47b875e883b22143af440d8f261d7a104c2090ebd0836106875e8407080c3af41ff83fe1d7a105c20b0ebd0ffe1ff875e8817167c3af44098b4e1d7a202c5a30ebd0816102875e880715243af43fb8a961d7a1fac5250a9d0fbe2a3875e878f14943c442138a4a084a108c525042108562928214877f14c43af43bb8a561d7a1d2c5290ebd0e4e296875e870b149c3af43818b3a1d7a1bbc52508090ce62928402862f0d7c3db4307896211ca17ec035113d07563058602815702ac0ea404f809603a4163804f141d0b4e39885e6858f124c26642c387ce0f8416b839485830f841f382af85c60e5214fc4ad0bcd0a762ba8724851f0ad4418401b8036027a13ec353135d09b608f833683e707cc454426b89721f0212fc3f30c35060636b818084b7030c43e40d98642002407080d90615096619b878f0bd108e61af8340845719f435683c1044a08b40af828f010907de37d892283db15b433c41d98096152c11d41d5894a213a011c023088e0fda0e6c0e30915071e25d8160833f067c51641bf87ce0f7c0d98394835f0cdc19a811f02421caa0cfc5791375064e2b284b309821e9c383895c830f15ec137843d0a4503ce0bb86e701e503f63fa80fd0c0605cc1a141818de6135a0b7c6ff145905862ba835d0bdd055e2b385e682a3119c2eb412984be073a084c39313b5041e2bc89ac820712cc1e083c302fe1c1a080c30910de0eba07dc25b068103ae37e812a81b710b4218858481ab0ad40f640d38a920c1a067c20313fd0336422852281470e043a583530ea1027618e830881030dd4434877b147501c610288d4805f12dc35d4011802e1d8c01780110636052c1ad8071069e1d52038c3a700e101ce3c3806300f900e62ce85490a510046017834b06b60d641a787430e9a1d5404080bb077200bc1a5835b06b21d0c3a6834f0eaa02043a78a4d002203dc0398747120e07444f5803902620c5c1a3875d0536064c04e876113de0afc2a083c713ee1a9204ec75910d60e92040c2f9074e04a40404039806a2934017834b077203dc4f58317142e06fc3ae80d10952064c01c4073805e0d6c3a1834f0eaa0d643a68a4d0696004407b81e7038e0e9c1d487f50e9e018c16987190506095c19f814f02ae067c04984a911161124273858300e6153411c871d0f1101ce3ac849b01a60fac244859d0a92034429481f105fe25a4348406589ce122201cca290c96041a017c0170ec600441dc802f06260c6c0a58747007227bc3b080650eba184c0c984b70bde1ccc39886ad0dea0f144b08847054e0ae426787590e9a180c0f383af009208d411f8205060a0eec4404065805e00e43b089ef02960c6c00880f7013a11ec4d5874302c21d3415c8065074e1d54329893f0e4e060434b807304860cd2032c02f00721d8407b831b013a11ec0a589ef13561d0c0b0874d05721d1c00886b300e21d7c3aa8535125e24fc2c8818100c90276278802f00721d844f7814b06260c6c3a389b70022005c3ad89f909c601fc04e80a30ca60334396872f0eb21bf4334848f0f6a01242448a4f0ebe0c1429a87ed0a3a1d3413583ed127e29ac2da84590302164442540a38eb61d844db80cf0d6629ec2c380a30b5222cc0f5855d125e0a9c0e6826a813b138c017814b06260c6c3a389b713f200e43b087f10bfe194c3978669013a1d7c3f58759019b194c39686fd03ed02762c387610e8e0c4c29285350b520b1c535855d01de0c14323874c807300bc0a5831b002203dc2d680390eba064c25b809d0eb60334084874302c21d342bc85ef0e661cb439886ad0dae1bd41e2847112c213e415482b707da0fac26c884c819b00bc04e875b00721d7425b81930f3e133c2ff859d10e9027601780390eba12dc0c9831b0b5a052c1898747136e03dc4fc829d00fe01dc170875f013a04243a180cd074e17ec3aa80d3080e264443785eb03a223ac0f381f10e4e1cb439880a10e9a1bd445488bd09f20fb41f988b708b503363a380d5019a15341b887590e9a15e429b409d805e052c189831b0e8e26dc14e89f900ee00e43ae84b70326004407b809d074e1d543cf85eb099e1c9c34b88930162034c4c8886f11d60c143cc80ae81a7126c242409d805e00e43ae84b70c06133c4b089bd0de100e60a5831306361d1c30480d300ee00e42f0875f040a027201cc74701a60b8430489b700721d6c27187ef058e240407580d101de0c143a18a6510de061c05c84bf046a1d6401683eb115a040201cc60904b100be0178039002203dc3b089ef13561d0c06d86530e661ab41e086950572) (ReplayFast.packedGroup 6 0x26aa0f0c129009223942d440f1803a1ce403880490e8e176c3b187bb0646238c07884de82530074080c0710e71012600e8739009201c6008875680931d1c03880490eb101c610283fb013a0c8c1cd88790f7621b2024c01d0e721d1c03880490e9a19b43aa832306a629dc05880b90e8612ac4304049840a012443c809c809316b402483fb0eb20b4419182050e7201e4451830d06120e74080879100161fb40f088990126022c04b81cf0b560efc2418481025209cc2a2858309e2112428741298b5a103c141874306960f2c4f784530a2904061918205116218da024c2d1064608144ea823d0f220c2443c804908020e4a038c7470ec2100c102831f1372206c11b8a650f2204a43ab80170ec601c408084008253100c294840c803b1d1c00e87610d660814201804f0eae005c3b183270db627d200ec747064e03943578a6503d21d1c0278757002e1d8c072847b064e111c4db801d0b0a08140ec863b080204a4005401d809e1d5c00b8763064e163c00e81f88253135c09444478e8e013c3ab86b303d21d342b882b90082111c2998205000e039423d8327144a0bdc1a584b30b0e24ba359c7470b0b178407243fd804e046a0f4c7470b0a1acc00581e900820c9c07283fd046a178410243fd809e1d5c00b8763064e0ff2359c747064e0394357c47b0c76137c1024585809e1d5c00b8763064e161400481fd0fda27d2355c52d07020fbc354c401077d1a8e19084911455198618282a100fa27cc33046a186422812309c3210fa2159e00b87628a97133c3cd412d8c3602f43b7410d8246047c3d340e992122612072c3270eb6043424980e50672184a072c75b0ace0c9c07287910402030c09640e58eb603a419387c500161d6c074848d0082159c267875b01ca152c19380e90f8a005c3b183af1406043c3a1410d8d461d6c19386a101d228ac08687c51382002a351c75b064e032c51546a18ace1d6c07483270232012c022882d04020814351807c81cb159c3ad80e9064e12444168201040a1a843de807d01ca1a8e0bc833911211a860228661836a04622b3c8350eb5152e0278756825b0c9c515849101d204b405789c702e212940a287e5027d1036200840c87fb1f441624345808226ca010c0210689013e10b804f0ace2992165c7ad0eb1013e165804f0b5106be1fe81ae81cb012c24a8118809f013c4fa839d1045013e02780e503fa08045128a0f064e152c40e811481cb0c9c0728235008a21e43ed404f8cc20b2c02784de8cc30c9c350887907a6011411a81fd060a289433046a18d420c9c41d84968d430b2c24884de8d3f0f741ce84f08d33128427542cb864e08141658699046a011421d46998ace23aa34ac1b5034601f2344c1b508ca1452343c2b70552187a060c369018224ec3fa83a90756069c444468583fe166233fc4630a2d19e624a888e8b9f118c2e74671865e0b7c1ee466f848e090c3d341f38632076c516884503e519b6191820513ad1996048808b0841197e2a3813700f9196e2bc85ee8caf167c492465184061f5a327c6fb0a39159e06180e10acd04b607080c10e6a04b403e437d9282256430f82ab06fa0f02326c60108d20eba324c59b12021394308416d863a0d7c46789a102da2052323c3950681191627085488c83152421e84ea8c7b0d4c2f440eb86a603aa317c32907be0f843f487ba8c5b10041c243b388160e041d94627850609ec04687d484ff1c7c13f4617918624ba309c205105910b621684310b0514c6195853085870e441b2831d05860f7c0b688508c230b242ea460f834a06e403e460d88d2145229ec54d0a7913b640d85d6828b129427640b3824202cc0a242118392084222ec45d0a2d18260dc88788beb01ec39045f387c20f9c1cd88508b7b138c2a445b180221ce22b7c4650372145229ec4630bb10bf624a81b70a2d040e1ad810285a715b41694015874e00520f9c53d05f9075e0eb81f282db05b44a9454b865e15ba192c4930a95013e192804e8b53176c3b144f189e2184224bc4f1092d126e278849a837713c40dd41bd89e206f2263c4f1098d169e278861288d713c4235446d89e211b2276c4f109d913ae27884ea899313c426445158a2a1d72287c50f0eb9144e289875c8a2f145c3ae41b5836a1d720dcc1b90eb9068e0d1875c834b06943ae44c389861d72286c50d0eb91426284875c836f06dc3ae449189221d72247c48f0eb9125624a875c8a17142c3ae45058a0a1d72234c4690eb91196232875c88c7118c3ae45018a021d7227ec4fd0eb91396272875c89c313843ae44e389c61d7227fc4ff0eb9117622e875c898b13143ae45a38c121d720d5c1ab0eb913ee27d875c8a07140c3ae459f8c1e1d72283c5070eb91676306875c836306c43ae459987fe0e4a044c4f909ea02244aa453186c214c22cac4bf137915ae16c832b0c1615aa2c8c2d106d61dd22c7c0e10fc9161602289f48b0315344c9457d8af20d4c4d4457b83fe00e2075c57501d61cb42f4457383fe0762110c2210c0d15be0d98a6c8ad7278c1ef81b30fc511d64ce843d102a11d22b3c3210cc221e41854529840a0c8c43788790a5107161c08600800707140014565862a1a522aec4bf0cca09322aac4bf10f5153e0ed88a08343068440a454b87fe07322a4c3810bfd151e1ca834281cb0cbc1e980e50f75)))) (q (q (q (ReplayFast.packedGroup 6 0xb8c13a80230841068619581a080e717743ad83ff0916148201fc5330ec6159c37585390a821d8403983a30eae0d7c18e860907221f744eb84b7041a082c1b18743031202e40c0875b07fe27844f68467007e286c166842086c71d5c1c8831d06be0d8c400881480e7085c2a087610a72159c3ab86eb0ec614cc3aa86f70e9e0c74486874306da1be4467870510f20e6c1cc83d308ce231c1b6831d0df2233c1ff845f0252229c4308a1b08de07bc2dc80728e0b0c7404e83dd0616083417189e1118d1be64b881ad073205aa37bc5df0ec51bce26184c508650f2e1e583408c130c742cf88cf0c120692377c5410ec11bb61a987548cdf09bc13380590cdd1bae2a1875885830d7c16046e98afa0b44130827886d30cac1af83e083570da40d586608dcf0cdc3b1837300791b862d6859f066e27a236ec5d90baa0fd420546db848a091c3b4469b83fe073a0b5c309061608340b545a58d2a12445044569836e220a28fc5690a3d043619a89790486043223fc11b022211fc4ab42bd857a13fe19b8762857b01e415e84ff0fea24c219bc0170ead0af62d2841282471cb43c6411f8d361cb419a83370bda090c091811f05791a9e25b85ee825f118c09745458c8a1d8a260c1ab0e850dfe2a2811483271c6c1a341038d4e1cb450384c103260dfc08146d98b52273a36ac68d148d06c60d887428d9b15340a842c18b3e0b040d246c386b2196a360c4690c2114de2ce81b70a6d1afe07883250015032e06580410235096e190825a8d6f0c843098031009220b2330c037140221c433046b58ada194c32ac6ff085115562bc835d13910dbe0d8836f02b10af631182bc85830e540dc82c0855f0d742aa41bf85420f920d0c35f03420abc0df41a187c206840df41958622096432a81948d6713942124447888e08f20c1c61b0306187a013c02712911abe05b84728303060423946a9831a12ec3c08a3a8d2713dc047828085f70afc17d464f87f22102313c3eb0c9e19d229bc5370e990d861b0874c803f007c3a64327864e1d321a2c3450e991846308874c818303043a6427f84fe1d32298c5310e990b0e161874c8beb189c3a6426384c617d2297c52f0e990b16162874c8be717cc3a6456b8ad61d322c8c5910e991a16446874c895b12b43a6410982121d3206dc26301b519b613187728147098c051407380e61d32333c9a30e99198e349874c82bb05743a6466190be1d3232bc9eb0e9919364cb874c8c9322243a646398f161d3201bc0370e9918de31b874c8b7b27c43a645b391361d3209dc263027516ae492874c8b5323bc3a645998dda1d322c2c8510e99112e225874c85930b243a645838e1e1d322bfc7d30e9915f63d9874c80df01bc3a6406380c61d32030c0610e990b6e16d874c84af095c3a6425584aa1d3213bc2770e9901a6034874c84a7094c3a642d185a21d320f7c26303dd0b9613182e485cf098c173425d84c609722bac7870e990a06140874c80db01b43a6406b80d61d32033c0670e9909ee13d874c85070a0c3a6436586ca1d320f2c1e50e990b5616a874c83cf079c3a642d785ae1d321b7c36f0e990da61b4874c86e30dc43a6453d8722275c3ee835f03a913de3ec874c88af242c2f6424b84961d32128c2510e9909e613c874c810f115c2d9808709ed02a608c80a9023514de195890486d70dac3a64529836e0cac275c6570e9912ce00b873689570ad44a244a590f20f7a230c4610e9912662d185bc89070fbc23744818ef2233223ac467008e109a212c4630849066631c86630331114e305847486c321cc005401f8fb20d844f5828304f6007c005825105ee01ac03083d1086601f409c87f8803f27ac3ec8283003e002a17ec46305f907a61ae81e8888f1f8410a443f8aea0a743ce85ee884b1a5428a441d87160cd2209c7f50c0d103e232850e881b12dc2f343fd806a150c1f5866683db0fac37d81ec85b30b643a643278b36193419343cb86c21d32193c57f0c910c7e25d831e8647109421f842301360ff218fc18d0f450c5e1d486010bc6102214cc5a10bae0a64300410986c20422083c4b7020d0c3636481c10c4106560c281950c690aee209855084e7082c21c86a884430aec4074205802a1d3a100c495036e046a0fec4a502e613aa0a2c173028907e60d982e3013d07861c08606834b167c1f081a507bd075629b83de82d705ac03e41a5834a205209ec59f0a7904be2d1841c8253082c1f7859881e30fec3424049892a198201ec5a30389005600a85a9009100563a381e103fa0804094832301e2007439c839d03f204f40ea8205025e29ec532803d044217dc139875506be0d8c00a831684e70c341398984861b0d2c1aa8a5510cd08861ce83230b220f7c4cf874d06be1d0c3aa80b90af9081626f8048827b04a43a3839d01e20c8c0f0820103f2238c00e873900fa05ac1ee834b06da04f43a141d582520e740ea8077025201243a3839d01e20c8c0f0820103f207f400e87390ec20884102812f14f61264532830d0696219c3dc8a5506aa1d52186c4b7064609cc4f785ee84e712dc39686d704e602c442e42738e5a1b5c399865d10c21d0c05c818911a1081609480490e8e0c8c471801d0e7222bc10286370eaa1d341a983230ca6269439681d10dae21841268742840b1ba43f241f98b3a183c1f241e98af2) (ReplayFast.packedGroup 6 0xe4004875506aa12fc4f785ed0e4e1a5c003801d0e9e218c32681b70a6e0f743b1838d083a0904037404783ca19343a1803900121d541aa84bf13de17b439686d70ec220f43ac87330d5a00743a782a7008e073c0ff87470b1a02f405a8756817b01942b240b5803a1d3c051c5370ded011e0f2864d0e8600e4004875506aa12fc4f785ed0e5e19a439686fd0e4e1a5c00e874f03821d84120825504c2107419a833b03b21d8c1ba81210e8e1d5c2a081dd0a6e186c407890e80130794003800906ca094c1b082090a5e0d1c09c842d0d2601f201cc01d0e9e036401c801d0e9e005c3b18047016a1d1a032c37306ea1d541b285b2808f005c3b1803903ca19343a1835b077201940588009003a085c51a804706ca094c2438347068204e41b9897b039e0b2410982790146014c3544065807207943268743003a0bdc1b58365066e1d8c05e80650e8d02f600e874f016b178c2bd40658eae011e023874e807300745128039017a0cdc3ab876300ca017c05a86e10e9e0bcc07e85e3007902d600e8a25007202f40ae87570e8e1d3c32682f70e860d94023c5e3008d019605e83370ec61d5c01c815d0e8e289400e810f05ee02d432b875b0f5a038c08a81cd022e0194057816913e6106c20b8a0d059216842e9410f86e20d941b18742816b007405a40e981821d0a05ec01d017a1d3a01cc01d0e9e00e406cc757017b0dac2b586f680731d6400e80390e8e034405e40d3803a03462f1874e817b005c3b1801d017a1d0c3268657018200f43aa834f125102f600b876306b6011c1b28929014712b41c086e101fa19142308432808f1d54166803d802e1d8c37083b9007900e600b8763144a00743a782d50bc600e40698403040610042bf8345008a002c03e80e309d202bc0b881e0807b00f424c843d127a1aaa00ec0470eaa00740648743097e240c0588856808f0ed41d3839109fd0076068801d0642011c19b87570ec6184c27380d906960dc43a184bf017a028c02f86eb0eb20fac4e185610ada27bc4f483810d81017e24a805e814712fc19b87630eae26140c6810f01d224a4399872d0e62133c26883ed0eb21ab437e86f5014613e206cc047066e1d8c3ab832105ee195c070858f0d421d541a780bd01b21d6424a898500461cb206cc0470eae0cdc3b1832105ee195c2c78755069e02f423d80d101c21a842738079003a101c1f58543092e06d412d808b012a03644e184a9097e042e0ac874281b31d8c2b0856d13de15d44f48326808f0344190801d08760dac16b81b305ee0f741f38657073a0384057825b0d4200b4023808b0eb203643ad86a3096e28a40a286b90c9e123206cc75908f6125c294850706de1d84511874281a3007410b832101b2195c17b834b0bc202f6190875b14561a8c49482ca80bf011c0da811a80471d5423d86fd0dae125425b85e510ba11c43a780b10642008c1f6805f0c9a0bdc3a1834b06d617743ab8763031a04bc08787330e62133c26886ad0dea13e426f80a38eae0634190801d080e00fc273807f01460dcc30181e10b4d028e1e183c5057e086c52c88b880bf007410b832103ca195c17980e101b218ec0578a2f041a05c403e89f304b6280c4be808d0e8604fc01f843104c216f2011c7ad092a12dc36b847107d21bf43718579092600740ed8a2d116a10a429980230ec20e04139803f0e860c8408584e7008e119c501825b0842034400583f908fa017c26781f9114a1d5c05180bc825f0d3c4c240bd8f5a02f405a41238892131a05ec03f0e86032401183210216139c023811101a2011c03f83e9092a12dc3d68743004614cc2a0851907e6146c1f687610bde0e0423386390e4e1ccc21082b10dbe1a341fc847d099e134445288bf0ea900fe01186ef09a6048c24a87ad097e008c377803f080e14cc20a812f0c161d5c13a80230c161d5c0c684bf070216b4299807f02ce174c2b085ef0e521ccc396872f0e621ab436b86f508e211cc357879b095e10d405e84d91172116c36786cb0c3618cc12482ab0c860a4c1e2416780fe008c3058757054e0b6c2bc818d097e008c2f885ef0f461ccc3988315043e1ab434686f5078a099c3cd84af02ce0a2c3378820825f0e042eb84dd054e158409782e30c021d5c1b9818d0dc904be21e829900f9048e12f86ef004614cc091812f07fe0c942118043001504be01f86ef0a66085c011812308ea0714097854900461bbc1c08533042e00fc0918475038a04bc20987550b5a17c44f4860b0eae0b3419084e6825f16b42f884cf025e27a4305810f0ead04be13883b90c8204bc23184e505920a6417241c5897e008c229875704ea191421e81c50a9206341de8373099e28cc132427580460e042d685f113d209d40f08413075e0d8e3aa82cd8e9e28cc0404275831a12fc267879e82470fa42298757097e11c436b812284bf008c377825f04e3114c3ab425f8dde008c1c08439146600fc299852d04121d3c12f85610af209d415382c904e21b8424a86b284e312fc0c6827084eb04bc27b80810ea9097e0118381087228cc25f874f038217bc399872d0d5a1b5c13a82a7025e0df445e86af04bd09d61dc831f0dce0f0201fc02306960d6c1ae87570ad61bba011c5390dd61d8c01183ff118d008e2b387570a821d8401f87390a721bac29986f70e9e10ec23381b3008e)) (q (ReplayFast.packedGroup 6 0x57425084330abe0c3c376828682a30fbc0a8427b89260dda13ac06302a909ce031810a84e30fbc2e7426d835604bc1074265825e0732130c12f01b9097e098866684ab010c063811a835f06bc0ec83bf00ee10020e1c81b038506ee0a381cc8287050c0dd41bd828606f2125c1430991053e0a7874282ab05543a1415382a61d0a124c3710e85087e26287428437130c3a1419d833a1d0a031c0630e8505360a6874280d301a43a140c7818e1d0a0d6c1ad0e85069e0d38742835306a43a1421986da1d0a062c0c50e850326064874280db01b43a14135826a1d0a099c1330e8504c60988742842717c427841f98be20eda0f0c5f109dd07662ff876283ab180c3b141cd8c021d8a0e2c6050ec507062728762836716743b141af880a1d8a0d5c3a90ec5066e1d58762832b0e843b14173873e1d8a0b8c3ad0ec505a6274876282cf10243b1415d872e1d8a0acc39d0ec5052e2fd8762828f16843b141458b361d8a09fc3810ec504f62fc8762827317f43b141378bee1d8a097c3a70ec5048e3058762821b0d44086411f86a6047a08bc351035d043e1ad831e817f0d3405f409989720262084c5410539040e2a084aa81fb1254212404986020122032c1e700c903e617086cc81970cb406540f1863a14f2074c2df027903661af862e81a7125434440cf88061942066c7bf0be903060a58756817f0de413640bd89c21d8a053c31d013a075418540a58e8e299443340a38eb21bac1f580cd0449028637082fc813302e40c481468103168c3b1407789c61d8a037c2df0b3e15a2033c42f0862131a032c36b05a209e2023c75b01e20ffc1fd8a2500960cb43d684b512ee0c8c35f853b129900f60ed824511b218fc10c82668077187c3d3861b048e230201bc4b706a61d64015c6eb10f5007615881f70d4a252a004c0d300ca000c1958337006e00740338008803b1d8c3b089e90c8a2832004c03700060cac19b876300121d5405e836500ca15843ab832d0f5e0c4c00e874f0b5a0afc2a0842d0a5e2894015874306b6040c2f782fb0dfa1ccc397818b02fe23640ee86ad0cd20f0450385af06e618d42c388290c0e186405080a680570cdc3b180c10356002c37980690ab21a1415e87f5041e00ec26b83a5057600aa01bc00306560cdc3b180090eaa0d9403287570f5e0c4c00e874f007a011c1ad874314a200dc005806900de10b42d383170336048c330406f8702283440581350752066c0a7403d817a15843ab85ef0e661ab419b876312521d6401e87610b4e0afc2a086170ac900f61c08a0d10160dcc3fa8a3b0c721d0a004c0650ac2000c19587570f5e0c4c00e874f06660dd4004834f0bc61d84506849d007a043c097808100de1c9c3a1882b0622096432b868f0d2e0324155817b030a047419a8195029e0904052806905fe1fcc005406580060cac3ab87af062600743a7806506ca043c3aa80090bc600f43b0406580060bbc032406f92521d64192818e801316b4004403f8a7200fc375406b8ec201dc3b189e908d218442ec83f50701019e177800280cb000c19583370ec60cb43d78065014601bc1288067050601ac16d80950ec215044f78099017d01ae3fa806b105102fe51280bd054e0944001832b066e1d8c3ab832d0626007405f86a501b220a406782db00d5033e05e80bf0e2a0cdc3b187610b5e161c067860081b30dcc19f83c1029e03e205ec4b70179033e3b083370ec6169c05e80bf0e2a16bc2c386070a06138c38d8112817f1bec3bc85ef0a3a011c1f4802b001502f625484bf03561d0a035c2e900fa03f40b985bf0c0d019e00e800306560cdc3b1806f04ae09440518a250e9e02f4414806700fa04dc09c800b00d610ca033c06100ce1b442cc40bd866e1d8c03787f5067e018400580b5815e038c0c7406f86820a04037827a8147094c2d984f7050201be04787f480cb00743a785e300060cac19b87630eae007403283810e9e1d5401e834f12521d64241818e80cb000c1958757003a1d3c3aa87af06261d84004c2bf001100361ff841e801327bc4154003803a1d3c2f18009144a00e43b0801d0e9e000c1a582f713de079c32b8747001a1d541aa834f0eae028c2a080a101ee12dc20682d30e5a189437e81dd11b2185405f8472801b0d2c17b8657001a011e19b87570ec60d6c074400d85ee195c0e8803913de1d8429881090cbe283c03b82d707ba19241cb874309e212fc02f85e710861d62001c009144a00e43b0800306d618dc17b874703a21ad2001c009144a00e43b0801d0e9e0cdc3ab876313de00343a3866303ce092c3a18755097e0dd400182590016047405780e301be033c162807d0cf601143ac83fb047d003601c8757066e1d8c3b0801d0e9e28d415f854110561d541b282f703a2195c05080c10e8612fc08182fb0cee1bf40bf818b044a077430e4003803a1d3c1ba800d00720024512876112061c9c39986970d5a1fec19a856502421d1c0238759000624aa023c04107f60d1415382c5078a25dc0c68494801307943268743007200243aa8355003a1d3c3b089ef097e17b439387330d2e1ab4023836b0eae019405e83350e8e090434d404783ca19343a1803900121d541aa84bf13de17b439686d70e661ab43b0801d0e9e0bdc058883d0eb2011c3ab80bd0ae61d1a023c1e505ee02c4023864d0e86) (ReplayFast.packedGroup 6 0x12541bf82008093012428b414982460cac10c81a907c20f9c0ca88148273144c00285d4823307040ea41178432024406f858500fa06b41f14113835a0f7207fc1490a8d029e0ac80a681f717cc0ce81ad0b0a1292073c1b91285038e190863b04b608344f940df8336037a048c1ab0121037e19880ff0685030e01380c281b712440e080e6818f1d8429f875880c304fc0e6401b80c21124220801b0505030e09f8123039903061b582d70d3e17ca048c2510681012600285150baa12840f08138808b0e2c08b83f1021900ae0b881cc803312a41f587c2800f01dc0ec4005800a11243708019141a10cc2ac855b005600940228265000e1d640ec850109f601dc3ab84a909960fac0808383019225a40c98675022a044c3d7802d02c5001e23186e108920064219855900560114132874f004a1d5c50680050ac207640e081c30e8e221c23183ef0bae07640e683a5052e13ec13682e5000e02541fb824a808b006450680250eae0d6401584490866156437084a9008a118c048819f07de175c0ec81cd074a0a5c0e083b100920402048c0190056112421985590dc20242022c5610952006450680250eae0d642f687330cfa00ac22484330ab21b84002804501231d1c00a80d102f101161ac819f0dd6076c158822503e206ba00cc019005700ac19b4019894200641644025804a112401c860901b60afa012c0d1004900ae2ed80258b3e00142248561095200ac01285330b8a100c0228431061e132c010832b0e721d1c3ac81db0c4e28a401a82290d7207c442083f908ed011602284490c5600e41d140458b3e1124166802b004a100c2e2859f0032112421881af099607341408301004100ae2cf80190892118c1f785d705b2036c2658219041e0a1a012c0190b3e0094060831d008a112404883a4804b167c02282d901820c741eb84490c560f3400c84a9074a009407d802a818301142cf801909520b0406085d705b200ae3a387590dda00aa060c59f0892172c2858021055616aa022c59f0032112419482df0042175c265850b086218ac2d540258a4a024200cc019004a01140fc813e808b0064012831d01a1009600c810106420cdc012874e80331564224862b00310106004810080730dac3044019807200641708100804b178c09f4019854a051c19b836b0349001600283130b6e16ec14d84490ab2006411b82a3057618ac189800905c2011200cc62b03cd001600c8005089218ac0044019800a0aec14d8313089201142cf82df004a183c28585d7003218ac1508590804b18ac275400585760a6c189844908620014022859f05be132c010c1b104320f9a002c44908620af4224829b0862008400285c10b8600940608515066e01dc26f4027832a05cc03e4005853610c42248005004b0afc0374005804200142ed8080800b001427e8040800b0a6c01280050ab6175c40d8027018313ec020c33703b1009e189851502ee045408c80c3046208cc0e7800a800b009c2e0800508620aec14d831308920304022804101be038c27d8491066e132c0e280c7022205d407a40e38196011206fc2bd0089030601385c50b8210c422480c1099606c2060c313058a0f9a054c11b0222124407a4027800e008415d829b0626009c2cf82df0bae26d428581bf0429009e21882bb05360c4c22480450082009c284850509f6141c19b85d7038a132c40d80c702ea0442022c0c10e71009e06080270102032c012c1a30049009e25980cb03461434012c50b09d9008615d829b0626100c06f859f0b8e172404085070a1a03042598027004a02a40228021047d009e0258679004e092a054c0c109660c4c29580250016011405440df859e10c414d840305760c4c224817905aa172c28584690a0a118c01282bf07cd00962958313018212cc06f800b0082046c012823e81bf0c4c061811501be038c03e840104060eea16ac4030bae0b7c19b4179880607640e684fd02f213b2167c449059e0a6c224862b05aa100c18982db046e080c19b82e18c1e13aa16dc1e705350b3e04082cd8a8a10ca164c08103b10b162248431057f132c10c42bb85760a6a15ec4cb09810aee10b80148557036c265429b85360c4c22484a90dc21d1c1558757066e29bc309800906b2036c21982bb0ab2130406481cd03b205c427d807d022a017c182819f035d0aee22484ca85571b8414d8313055608260db8219034a0f9c167820910290aae22484cb01b6002214dc29b0e721d1c18d83190eae1d3c30480db06d50a6e22484cb0e721d1c18d83190eae1d3c149c2190c11092e23183ef084d00662a6862b0c6e00642be420f8c120e8a104c17901fa032451382f683f30c741d1414d93561ce2048c5d705020824250809108c6142c2348505029a0f8c17583e4829b0e5415081f902ea122431640918412128c2eb824b0432053423580910136053c17883e6829b12842e882810536054410780db0299083e1ca82a103f205d425388c6829b092c10c83e307be053417782788413175c104820f0542132c26382190a160f8a104c5d704120e1414984c708c6142c2348505080201f4265821907c605d424442998eb21d1c1fe87388503048c09f8281050e1a742eb81d909420a4e26384fc850f04fc0918286850304fc09182810d3a0a1e40a819503990a061f78533027e048c14d81cd03b2))) (q (q (ReplayFast.packedGroup 6 0x1ccc36a8346806312ec1ad85ee801f01c43a380430eae003c00382b1062600cc0bd8003096e0d6436187330e5a1ab437e83c5145a0dcc0b5873900fe000c25b86c30e5e19a439686fd145a01dc1ac817b05621ccc35683c503b615e43468267051609041b9826f0e621bd43938697006202040d3875500ae016401e83790eb612bc01d4043946a003a019c033002a01ac019875701aa0c4c39c8003096e1b0c39786690af21cb437e8a6300ee076c1ac82b10e661a3413382410c2602043aa803701c602443b08439144a002c02182c70236008c3ad409183b60d642bc82b1096e1b0c399868d04ce090c123872d0dfa1c9c01e8a630e5e19a4398854103ba204408185970e1a1c2c388861b0ac6188c09384d5043902060978261069200c40fe40778b0e04fc081876080d700cc00a800f80661d5c001800703b60ac425b857906b21b0c39c810f032e1ccc3968321030a1ab4346867d0dae252c137826706e60a2c18481f108e2088c1f6800e80671d5c53887570e8e000c3a784b7000e0ac40ed85790d860d64415810f0e661ab4346894b04ce0dcc120875507060d02015c54b03a9008603182750156042a002c0b9097e0fac22b4003800a000c01581b303a90016002800306e605740ca80270f7600cc03f875503660ca4073834b00420dac028c579017212fc08f85ed0dae1c9c34b8335048e290c08640338006009c00281950f7600ac0d98739065e15a4069834b0eb20fac01984bf014615e41b54033800606543dd802183660082015c0770176001200cc36b014d00160028747003207a40028747003203dc25f800303660dac053874f00561d5401985610ada27bc16c805108c617642f183ee80a3000c16c81b3053201ac22780270dba183c1f1403386aa26aa015c36b03660574048860f0055006625f800303660ee4003873903b615e41ae81b7065600fc00c87550bda067c39387330e5a1a5c32e868d0dfa0acc479851f0a460fb41f5810d0eb20dcc019874f013a10ec1058a2500bd00ce0eb8389121e0e1c0cc861b016e1dba00cc15d06d1001600181b3000a086400c4005800a000c0d881b305f21d1c0288739010200cc0c74081863215e40ed800303661d64375803507d607cc3138523045a1c0415382b50d7a1d84208813f089e04e42f280770eb5014610c81b101920cac17b802102c60f843368a2700a202a2002c00311da06cc0028019814e1d3a002c00311da06c40d9818f00ee00cc00c876105b20f8c013846900d60014289403380ee06cc247856f004e075200cc747000606cc0c780770eb207542d680030366007447681b1032a009c2c28063004200640858275018a0bb40a0842d050500662a0856d003100ae1f181190b0900760ae8116800f002439c40038eae16c402080bd000611ec07287570e9e0cb400387590bc6011a003c47b01ca124403b840701021d844f4802b000e075400e8147027e00cc1d8408180ee12441ac857910fe0ae429f80cb010224ba065c373057223ac1ac849101b612fc0b087330e5a1ab436b83c5107a05ec05880ca81b723ac24884c10192032e06585a512f6002a05ec0030177085c00a80ba814724242f640818b0e0372024c38305ee054c09888ea80670ce406d402b836a183200ec077000e05e40ea400380061d1a009c3ef0749000e3ab80110e721d5c009802b062628d4001861306ae01243b089e9007e007403b84910d6e224419c8a20803b12fc1898003146a21ec3ac849508c6007405e8033028a051c09f84330d2a27cc1bb845d0886107a019c4630626000c0cf83ef04e2175c1d2829b052e1a5401940498eae004c0158313000615c42a083570562076c25f8555087e1c5453586c30e661cb434686fd0566099c0c389330a9e0d9c146845903be165a015c75700260124040876100560022024c75700260d6c00482b100561d8401f800903b612fc2aa8675044a08b40f8802d10f61d6424a819f027e0fbc125844d04e21114315402b8af20ac40ed84bf06b6150417d816103ee062c0bf87330e5a19d438a868d0dfa08940c3854f11c1007607e81470145004e3a38757003a295c06f875706b2007415883130982032453786130d460384370802b002600ce24a867e802715e40ed86eb0eb20fac29187b10e061c04029868d0d7a1894085883f08e20dec1c18013097a1d5445f803301061042015c6e10982086c10f8433028a07340ec802b09f613f403e811b012a0122070c0c90eae1d842a081f70e2a0424227867509820d6415881db01c212a44958759092a046c28b850f005a052c47f822681c31d84260867b0d861d64396849504aa017c37e811500fa28b4070817109b5037e00e80d58eae002452b40a382e2071200ec01d02010216124809101be01f200ec0090eae1d1c05180f7003a1b8415881db06b2130424a84630a2e086c10f8005086605141388a2d0a72021438140a381ee00243ab8747003a0ac40ed85790192028c0f880d50e9e0c8430986a306121d6c200812f0bc20ecc1df40d58dc2209c09f85e5000e1d6a042c6ad04560f2200ec2b103b60d642bc87610a8207dc00e86a50cea1c541e480d5045a16bc0af8291010905e61528177833601f20a8c12302a2030a00dc0630216053c09a8131098e112c00d8253001505d60ae81cc80a302540284163836e) (ReplayFast.packedGroup 6 0x11a000c0070006004400084bb05a618941264001802216b40158007001e00041b58003000a006c00a874f02b20c7404e820d0416295417b8657132a06b4060401586d600643aa8a51002900662a0856d096e1aec37881910d2219ac3ac8319003616b410b80f706d6103439686d70dfa279c0ee88d90c36243c2f2875b0d6211c421483ff01620fa40e882f707b20f6c00c806300da01a4026846d0842107c00e807d050a059c06b88fb090900760ad81690c3a18a420c401b86d6178c3a7831d0ada103439686fd1332074451f86b0802b006c0424005802200040158007001e000c00a85410ada12dc20686bb0e5a1bc438a86d70dfa077446c81cd03aa161c26785af055a001200ac01d0eaa00541b58373004e0f341e78063003315042b6840d0e4e1cb434b86fd0d6202c42de833d029d0046018802b000e003c0008761024600643a78319000620e43ac85e3002100c60008761001e048c16c836b000600c41f1819d035a06ec03e40318246007401982d906d6009c1e78063007600c401b814f0946283201dc2f1006500de01383cf04e500c60138173079e018c2ba8067021500ae007800100061d1c31b8031024627bc05886b0800f0004003401591da005416b802b0b0900ce476812305b2005200dc2d7035a006a018c1e705a20ca41b5859107ce057401380cd011a024c032855b0dd1004609f82d902a100164f38087030613d2000c005002215c40ed8003000219540e34001801e08640088003000a0ad42a0857103b6085c00084b70cd607dc16987590cea1c54312829d020601dc22780310e72279c019874f02b20c7404e820b061607c452a822705ee00b4336802901e60372019c1f70cea076c18c81d305121c342cb840d0dfe24ca018c011000600140008541001e07dc38a80770cd61d6410c85ad042e0cac0d480c905ee19b4018803702b200ca01bc3dd01ba098c0fe869902a500ce0ca817313e603d4088403187fe124c1df82550392002a008c761000a00040078003024604fc0ba8755006e0a1c0a84005800600143b08031002200ea018c005001e000400187470ec20814335875907f600c4237818e80631d1c3b08031040a086425b866b0eb200cc1fd85710652059c09b85e50d621d6c05883ff014a219c246839301da08bc089807c80670fec01882190ae20dcc0ae802707aa04f43aa86ed0a56096452a8673023a0fa40a786650bca0ffc3ad40118e8e00143b080030cd61d64102800100790016007874706520004091813f08060b7c2eb80c30136025c1f382f3047d0006008800f00060014019821703b614e439c89ef0ec228b402082b50e061bf4346867d0e5a1c5c13e829f020608842da87550b1211440ae82390d921b1412081f50c6209a402d8001051e074c18983090e9d01060b781c680771ce40e3872d0dae22aa018c219065200c416e87bb0057009c0ce83e0800b003c0018123000a00ec015875502da034201dc1230432029c0684005801e048c3a380050eaa057406c40058006003c091874706520b7c01880110e7208141ae84bb031215e42f687330cba02cc39886f50e5a1b5c39380b9000a0c1c4f28099071e05f43ac83f300aa00ec36d80510b0e155c1c387a680770b7c091854d01f2175c013844f09e60712018c219002b0f7c1f381ad004d0046001800f0022005446f8760802b05243ac835d097615e42f6872d0dfa277a008c0150a6a15c4007832b0022000c3a381db056a266c37e872d0e2e071c14f863d020606a410c80c90f521d542c382f702b6057411c866d07ba149c06e829513e611fa00ac011002a003c00187470ec2048c0d0875500570d4425d819e802b003c0a487608023003c02780d0801f1d5c00880410006003c3ac857900621cb425d8926801f0404020800f0572000c2b885ad00220d5c0c685a700621ccc39886ad0dea0f141b9802a801f000c020800f0af20044018872d0dae1ccc32e86ad0e4e1a5c25d8217040a1d842a6804b031a010c02987550076005401ec5e5008d00563b0854d009600542e6803d07d211c200ac217002a1d842a6804b065a160411e8447004623ac1e3807900f60d240de80ad022100ee0208011000606340078217040a12ec2bc80310e4e1a5c399865d00a61d540258761065a00ec09f8061019e03e40bb403b8076003a029c35710120dd419a87fb017e0aa415b8245024204b434340438976085c00a8205065a0d5c0c680b1144a05940f187e1023a08ec15381ff078e20241e287c90ea900f6213827b084100ee10b80338bc60812011c7ff088d004608080030082003c0088757042e081406487af06b21d8425b86c30e4e1cb439886970dae1bd401983830eaa0dd419a8243048e041c3ac804b0a9a008c40482a7047e23ac01d875b0596282a01dc47107da0222011c7af02f6046c01182ca8067085c10280c90f5e0d642bc82f711d600cc3aa837504b2047405a4033842e1ebc06482f711d6078c09d813106860d1c0cd81ab04ba01f421781a7098e0122008c00f042e08143ab80110e721d5c02082b90006003c10b87af019200cc1c18755096e19ac404875902f6012c08d85e5059500ce0208757001e085c3d780c906b20ae42b8800305ee07440f581e300661d541ba84b704b22024345811d02f6014c0a7403385ee074400586a70262)) (q (ReplayFast.packedGroup 5 0x2002c0030012000400b87570032000c002874f001a002c161400d800a1d3c102801900361ce400080170eae000c4768039063a1d844f785e70e5a1bf400a86590eb2003410f821b0866154c36b86fd0a8223640ee89e7122218841f686c9060e02c417b81d10851006e002874f040a00640018001002e1d5c2548015003a003618e81b111da0034288801a801b0c740d888ed001a123c43c8021081d007600080170eae000c01c87610952085c39c81b10eb2154401a81ed0d7221041fc85db063a23b4266801b94aa042c0a9806310f21b62005c1b111da2944005821f043610cc12b825f0796195c1e882f68017042c0a98069026204d4297800a803300143a78001002e1d5c39c8003007227bc2ae4013841a102c009400d8b5206e40b540078012000e0038759000616b40638001002e1d5c2b8866b001a085c18181db0a9e03ac2a8892b0dfa1d541a5835d0e5a1c5c0d888e90bce0a7408184a9096211542c3858b02b6177c3a7831d13ae0e4421b820d07ba295403e808f0215003600180070eb216b406382af0e8e003400180070eb2000433583eb0b5a031c00b87570ae206c410c80150cf62444254872d0bd21bb402482f514aa07fc0fd81cf01fe0b741ee8235067e022c0aa40078002000c003835d0ca61cbc334872d0dfa1ccc3468727080e15c400781db056a150407589170566077446c810304ce061c28f8593049e1a04341861b0d8e01d42158125093e1162006c001002e0ca43ab40078002005c3ab80070362000c2d68219001e085c18180eb0eaa006400d80050e9e03c44eb83910fba082c10683dd14aa0b9c047809505ee1194085814f0cda00a4283800d131d006e24a82190362032412a805f05ee07bc0e586468033000400b81f90ead00562ed8000800f000c2b8840d0e5a1bf4095800e80071d8400380f70af2000c1ae814c8007000c00a800105260e8a003c0150e72000c195859f003208243a3803f03b6068437687550af212fc32d819f0e4e1ccc39686970d1a1bf415989330a460fa41f580070eb21d3c24a83ef08ea10ea00cc00300321d6403782190b3e0684376857907d612fc0514019814200940744015866e0002008c8cb0619000e3b080030e7207a400782170002005c3ab82190af21034083872d0eb21bf451685dd07de1d6c1ff80050e9e0c742668a5505ee0e4c0f7820d1436119c4e9400f8002177c10240038ec2000c1ae8005040a00fc4964007808a0002002c5df0001000e00080170eae0cac10c81a901920bdc2bc80030e8e1034083872d0eb21bf451683ef00e5000e000832b009e0b7c33881070eb2153402585dd0046) (q (ReplayFast.packedGroup 4 0x17ac2ca87330e5a1bc432e86d704d6026423c808308b61b4c31883f300b90006001801105b200240038739000a000400580b9096e06240c0875b001e085c1a583550eaa0c74161839113ae0f7444b889d0b06050c32b801f011a15842dc82790fbe07d41f584830eb100460038739000a002c05c89ef0d61002e00188ed0016002418e80fa8017000c47680050002084c16c80090022002c18985dd0eb6004c0588a5503ca005c03182830ac21f7c1f58014802f21e44e982070139004e00182d911da001417b86570f22227407782a1072221e41ea80af00c6042c09984c7141a10bc2ba4011800e003c3758539063a004c52a8010802704a42884011863a003c29c86eb000623b417b80170cae283413b8013026626540d6814e801700140008213000e1ce400784b700161dac3bc802f1452120447a89e702ae15843ac80170162004452a4017863a000c476800f042e000417b8657118e0b644768791113a0a84108839110f2120c22f806304fd002e00280010426000c16c80070e72003c32586750d7217743ad800b0162295400a8407006a210424d8963020900563ad80010eb2176c094400d800a15dc1f687de80170c7400188ed000a0bdc0e886570f22227407781f110f20f54057822900c604cc016810b013e110426340098746) (ReplayFast.packedGroup 0 0x70202001c00284b700061ce400580b9001a00442d680011252))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2264135 : (runProg 6 (evenMask 217) (s2264135,get4 s2264135 0) p2264135).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h59 h60 h64 h90 h122
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u42 := (R (R (R Z4137 u60 60) u106 106) u124 124)
  have u50 := (R (R (R Z4155 u60 60) u114 114) u124 124)
  have u62 := (R (R (R Z4165 u60 60) u124 124) u126 126)
  have good : Claims4 f s2264135 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z948,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u7 Z335 7),Z1127,Z2205,Z3521⟩,⟨(R Z568 u44 44),Z1372,Z2465,Z3782⟩,⟨Z764,Z1560,Z2795,Z764⟩⟩,⟨⟨(R u65 Z67 65),Z989,Z1867,Z3327⟩,⟨Z387,(R u71 Z1172 71),(R u101 Z2304 101),Z3613⟩,⟨Z605,(R u90 Z1423 90),(R (R u50 (R Z2565 u49 49) 50) u58 58),Z3861⟩,⟨Z790,Z1589,Z2841,Z790⟩⟩,⟨⟨Z181,Z1023,(R u101 Z1933 101),Z3405⟩,⟨Z467,Z1201,(R u62 Z2349 62),Z3661⟩,⟨(R Z651 u69 69),(R (R Z1495 u89 89) u125 125),(R u50 Z2660 50),Z3976⟩,⟨Z811,(R Z1628 u64 64),Z2896,Z811⟩⟩,⟨⟨Z285,(R Z1075 u69 69),Z2053,Z3471⟩,⟨Z522,Z1227,Z2411,Z3718⟩,⟨(R u7 Z716 7),Z1528,Z2753,(R (R Z4162 u60 60) u124 124)⟩,⟨Z891,Z1655,(R u59 (R u57 Z3013 57) 59),Z891⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z956,Z1824,Z3298⟩,⟨(R u7 Z344 7),(R u7 Z1139 7),(R (R Z2219 u105 105) u123 123),Z3530⟩,⟨(R Z572 u44 44),(R (R Z1389 u89 89) u123 123),Z2474,Z3818⟩,⟨Z771,Z1565,Z2807,Z771⟩⟩,⟨⟨(R u65 Z71 65),Z994,(R u37 Z1876 37),Z3351⟩,⟨(R u65 Z415 65),Z1184,Z2329,Z3617⟩,⟨(R Z620 u5 5),(R u90 Z1431 90),(R (R Z2642 u113 113) u123 123),Z3874⟩,⟨Z796,Z1594,(R Z2855 u103 103),Z796⟩⟩,⟨⟨Z186,Z1036,(R u101 Z1939 101),Z3425⟩,⟨(R u90 Z478 90),Z1212,(R (R Z2378 u106 106) u126 126),Z3670⟩,⟨Z679,(R (R Z1499 u89 89) u125 125),Z2680,Z4001⟩,⟨(R u65 Z840 65),(R Z1632 u64 64),Z2900,(R u65 Z840 65)⟩⟩,⟨⟨Z290,Z1099,Z2057,Z3486⟩,⟨Z529,Z1233,Z2427,Z3750⟩,⟨(R u71 Z733 71),Z1534,(R u50 Z2760 50),(R u71 Z733 71)⟩,⟨Z902,Z1712,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z902⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z966 u67 67),(R Z1844 u44 44),(R (R Z3311 u124 124) u126 126)⟩,⟨(R u71 Z364 71),(R u7 Z1148 7),Z2256,Z3574⟩,⟨Z593,(R (R Z1393 u89 89) u123 123),Z2484,Z3825⟩,⟨Z776,Z1580,Z2813,Z776⟩⟩,⟨⟨Z158,Z1002,(R u101 Z1901 101),Z3380⟩,⟨Z440,Z1193,(R u62 (R u42 Z2335 42) 62),Z3644⟩,⟨Z631,(R Z1445 u124 124),(R (R Z2646 u113 113) u123 123),Z3878⟩,⟨Z800,Z1600,(R Z2883 u64 64),Z800⟩⟩,⟨⟨(R Z190 u67 67),Z1051,Z2025,Z3437⟩,⟨Z493,Z1219,Z2383,Z3694⟩,⟨Z700,Z1508,(R (R Z2699 u114 114) u124 124),Z4050⟩,⟨Z864,Z1639,Z2907,Z864⟩⟩,⟨⟨(R u7 Z304 7),Z1109,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3505⟩,⟨Z538,(R u122 (R u90 Z1330 90) 122),Z2435,Z3759⟩,⟨(R u71 Z745 71),(R u90 Z1543 90),(R u50 Z2766 50),(R u71 Z745 71)⟩,⟨Z917,(R u50 Z1731 50),Z3211,Z917⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z977,Z1852,Z3319⟩,⟨(R u71 Z368 71),(R u71 Z1163 71),(R (R Z2273 u106 106) u124 124),Z3591⟩,⟨Z597,Z1402,(R u50 Z2553 50),Z3829⟩,⟨Z783,Z1584,Z2833,Z783⟩⟩,⟨⟨(R Z164 u3 3),Z1019,(R u37 Z1909 37),Z3386⟩,⟨(R u42 Z453 42),Z1197,(R u42 Z2342 42),Z3653⟩,⟨Z641,(R Z1471 u61 61),(R u50 Z2651 50),(R (R Z3957 u60 60) u124 124)⟩,⟨Z804,Z1606,Z2887,Z804⟩⟩,⟨⟨Z267,Z1060,(R Z2033 u39 39),Z3449⟩,⟨Z500,Z1223,Z2389,Z3712⟩,⟨Z704,(R u62 Z1515 62),(R u101 Z2729 101),(R (R Z4111 u60 60) u124 124)⟩,⟨Z876,Z1650,Z2911,Z876⟩⟩,⟨⟨(R u71 Z321 71),Z1123,(R (R (R u42 Z2143 42) u44 44) u58 58),Z3512⟩,⟨Z547,Z1341,(R (R Z2461 u44 44) u64 64),Z3775⟩,⟨(R u71 Z751 71),Z1556,(R u62 (R u50 Z2771 50) 62),(R u71 Z751 71)⟩,⟨(R Z943 u3 3),Z1765,Z3246,(R Z943 u3 3)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z950,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u7 Z338 7),Z1128,Z2214,Z3524⟩,⟨(R Z569 u44 44),Z1373,Z2467,Z3783⟩,⟨Z765,Z1562,(R (R Z2800 u114 114) u126 126),Z765⟩⟩,⟨⟨(R u65 Z68 65),Z991,Z1868,Z3328⟩,⟨(R u1 Z389 1),(R u71 Z1174 71),(R u101 Z2311 101),Z3614⟩,⟨Z609,Z1425,(R (R u50 Z2567 50) u58 58),Z3866⟩,⟨Z791,Z1590,Z2843,Z791⟩⟩,⟨⟨Z182,Z1025,(R u101 Z1936 101),Z3408⟩,⟨(R u90 Z469 90),Z1202,Z2359,Z3663⟩,⟨Z652,(R (R Z1496 u89 89) u125 125),(R u50 Z2663 50),(R (R Z3977 u60 60) u124 124)⟩,⟨(R u1 Z814 1),(R Z1629 u64 64),Z2897,(R u1 Z814 1)⟩⟩,⟨⟨Z287,Z1076,Z2054,Z3472⟩,⟨Z523,Z1228,Z2414,Z3719⟩,⟨(R u7 Z719 7),Z1529,(R u50 Z2754 50),(R (R Z4166 u60 60) u124 124)⟩,⟨(R u90 Z892 90),Z1656,(R u59 (R u57 Z3014 57) 59),(R u90 Z892 90)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z958,Z1830,Z3299⟩,⟨(R u71 Z361 71),(R u7 Z1143 7),(R (R Z2220 u105 105) u123 123),Z3531⟩,⟨Z579,(R (R Z1390 u89 89) u123 123),Z2476,Z3820⟩,⟨Z772,Z1566,Z2808,Z772⟩⟩,⟨⟨Z87,Z995,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3353⟩,⟨(R u65 Z418 65),Z1187,(R u42 Z2330 42),Z3618⟩,⟨(R Z621 u5 5),(R u90 Z1432 90),(R Z2643 u113 113),Z3875⟩,⟨Z797,Z1595,(R Z2856 u103 103),Z797⟩⟩,⟨⟨Z187,(R Z1044 u5 5),(R u101 Z1940 101),Z3433⟩,⟨(R u90 Z480 90),Z1213,(R (R Z2380 u106 106) u126 126),Z3689⟩,⟨Z683,Z1500,Z2683,Z4002⟩,⟨(R u65 Z843 65),Z1636,Z2901,(R u65 Z843 65)⟩⟩,⟨⟨Z292,Z1100,(R Z2059 u103 103),Z3495⟩,⟨Z531,(R u122 (R u90 Z1327 90) 122),(R Z2430 u103 103),Z3754⟩,⟨(R u71 Z736 71),(R u90 Z1537 90),(R u62 Z2762 62),(R u71 Z736 71)⟩,⟨(R u90 Z904 90),(R u50 (R u42 Z1726 42) 50),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R u90 Z904 90)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z968 u67 67),Z1847,(R (R Z3316 u124 124) u126 126)⟩,⟨(R u71 Z365 71),(R u7 Z1149 7),Z2258,Z3578⟩,⟨Z594,Z1394,Z2485,Z3826⟩,⟨Z777,Z1581,Z2815,Z777⟩⟩,⟨⟨Z160,Z1008,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3382⟩,⟨Z441,Z1194,(R u62 Z2339 62),Z3645⟩,⟨Z632,Z1447,Z2647,Z3879⟩,⟨Z801,Z1603,(R Z2884 u64 64),Z801⟩⟩,⟨⟨Z247,Z1054,Z2028,Z3439⟩,⟨Z496,Z1220,Z2385,Z3696⟩,⟨Z701,(R u62 Z1509 62),Z2700,Z4057⟩,⟨Z865,Z1641,Z2908,Z865⟩⟩,⟨⟨(R u7 Z305 7),Z1111,(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3508⟩,⟨(R Z541 u67 67),(R u122 (R u90 Z1332 90) 122),(R Z2457 u44 44),Z3760⟩,⟨(R u71 Z746 71),Z1553,(R u62 Z2767 62),(R u71 Z746 71)⟩,⟨Z919,(R u50 (R u42 Z1732 42) 50),(R u59 Z3230 59),Z919⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z981,Z1854,Z3321⟩,⟨(R u71 Z369 71),(R u71 Z1167 71),(R (R Z2275 u106 106) u124 124),Z3593⟩,⟨Z598,Z1411,(R u50 Z2557 50),Z3830⟩,⟨Z785,Z1585,Z2834,Z785⟩⟩,⟨⟨Z178,Z1020,(R u37 Z1910 37),Z3388⟩,⟨(R u42 Z455 42),Z1198,(R u62 Z2345 62),Z3654⟩,⟨Z644,(R (R Z1472 u25 25) u61 61),Z2654,Z3961⟩,⟨Z806,Z1609,Z2889,Z806⟩⟩,⟨⟨(R Z269 u5 5),Z1067,(R Z2034 u39 39),Z3452⟩,⟨Z503,Z1224,(R Z2406 u39 39),Z3713⟩,⟨Z705,(R u62 Z1516 62),(R u101 Z2736 101),(R (R Z4144 u60 60) u124 124)⟩,⟨(R u50 Z877 50),Z1651,(R u59 (R u57 Z3010 57) 59),(R u50 Z877 50)⟩⟩,⟨⟨(R u71 Z330 71),Z1124,Z2170,Z3514⟩,⟨Z551,Z1358,Z2462,Z3776⟩,⟨Z758,Z1557,(R u50 Z2772 50),Z758⟩,⟨Z944,(R (R (R Z1788 u3 3) u33 33) u39 39),Z3247,Z944⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z952,(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z3262 u123 123)⟩,⟨(R u7 Z339 7),Z1129,(R (R Z2217 u105 105) u123 123),Z3527⟩,⟨(R Z570 u44 44),Z1384,Z2472,Z3801⟩,⟨Z768,Z1563,(R (R Z2804 u114 114) u126 126),Z768⟩⟩,⟨⟨(R u65 Z69 65),Z992,Z1869,Z3337⟩,⟨(R u1 Z398 1),(R u71 Z1175 71),(R u101 Z2317 101),Z3615⟩,⟨Z612,Z1426,Z2594,Z3868⟩,⟨Z794,Z1591,Z2847,Z794⟩⟩,⟨⟨Z184,Z1028,(R u101 Z1937 101),Z3412⟩,⟨(R u90 Z472 90),Z1209,Z2370,Z3665⟩,⟨Z675,(R Z1497 u125 125),Z2666,Z3979⟩,⟨(R u1 Z817 1),(R Z1630 u64 64),Z2898,(R u1 Z817 1)⟩⟩,⟨⟨Z288,Z1092,Z2055,Z3475⟩,⟨Z525,Z1229,Z2418,Z3733⟩,⟨(R u7 Z722 7),(R u90 Z1531 90),(R u62 Z2755 62),(R u7 Z722 7)⟩,⟨(R u90 Z895 90),Z1657,(R u59 (R u57 Z3015 57) 59),(R u90 Z895 90)⟩⟩⟩,⟨⟨⟨Z35,Z961,(R Z1842 u44 44),Z3300⟩,⟨(R u71 Z362 71),(R u7 Z1145 7),(R (R Z2222 u105 105) u123 123),Z3534⟩,⟨Z583,(R (R Z1391 u89 89) u123 123),Z2477,Z3821⟩,⟨Z774,Z1577,Z2810,Z774⟩⟩,⟨⟨Z141,Z996,(R u101 Z1891 101),Z3372⟩,⟨(R u65 Z424 65),Z1189,(R u62 Z2332 62),Z3619⟩,⟨Z626,(R u90 Z1434 90),(R (R Z2644 u113 113) u123 123),Z3876⟩,⟨Z798,Z1597,Z2859,Z798⟩⟩,⟨⟨(R Z188 u67 67),(R Z1047 u5 5),(R u101 Z1941 101),Z3434⟩,⟨(R u90 Z483 90),Z1215,(R (R Z2381 u106 106) u126 126),Z3690⟩,⟨Z693,Z1503,Z2692,(R (R Z4014 u60 60) u124 124)⟩,⟨(R u65 Z849 65),Z1637,Z2905,(R u65 Z849 65)⟩⟩,⟨⟨Z293,Z1101,(R Z2061 u103 103),Z3500⟩,⟨Z532,(R u90 Z1328 90),(R Z2432 u103 103),Z3756⟩,⟨(R u71 Z739 71),(R u90 Z1538 90),(R u62 (R u50 Z2764 50) 62),(R u71 Z739 71)⟩,⟨(R u90 Z907 90),(R u50 (R u42 Z1729 42) 50),(R u62 (R (R Z3183 u58 58) u61 61) 62),(R u90 Z907 90)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z969 u67 67),Z1849,Z3317⟩,⟨(R u71 Z366 71),(R u71 Z1158 71),Z2267,Z3579⟩,⟨Z595,Z1399,Z2486,Z3827⟩,⟨Z778,Z1582,(R Z2831 u39 39),Z778⟩⟩,⟨⟨Z161,Z1017,(R u37 Z1906 37),Z3384⟩,⟨(R u42 Z444 42),Z1195,(R u42 Z2340 42),Z3651⟩,⟨Z635,(R (R Z1469 u25 25) u61 61),(R u50 Z2648 50),Z3881⟩,⟨Z802,Z1604,(R Z2885 u64 64),Z802⟩⟩,⟨⟨Z261,Z1056,Z2030,Z3443⟩,⟨Z497,Z1221,Z2386,Z3708⟩,⟨Z702,(R u62 Z1510 62),(R u37 Z2710 37),(R (R Z4062 u60 60) u124 124)⟩,⟨(R u50 Z868 50),Z1642,Z2909,(R u50 Z868 50)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1112,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3509⟩,⟨(R Z545 u67 67),(R u122 (R u90 Z1334 90) 122),(R (R Z2458 u44 44) u64 64),Z3762⟩,⟨(R u71 Z748 71),Z1554,(R u62 Z2768 62),(R u71 Z748 71)⟩,⟨Z922,Z1751,Z3231,Z922⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z982,Z1865,Z3322⟩,⟨(R u71 Z370 71),(R u71 Z1169 71),Z2276,Z3610⟩,⟨Z599,(R u90 Z1421 90),(R (R u50 (R Z2562 u49 49) 50) u58 58),Z3832⟩,⟨Z787,Z1586,Z2837,Z787⟩⟩,⟨⟨Z179,Z1021,(R u37 Z1912 37),Z3390⟩,⟨(R u42 Z458 42),Z1199,(R u62 (R u42 Z2346 42) 62),Z3656⟩,⟨(R Z647 u69 69),(R (R Z1473 u25 25) u61 61),Z2657,Z3972⟩,⟨Z808,Z1614,Z2890,Z808⟩⟩,⟨⟨(R Z270 u5 5),(R Z1072 u69 69),Z2051,Z3458⟩,⟨(R Z519 u3 3),Z1225,(R Z2407 u39 39),Z3715⟩,⟨(R u7 Z710 7),(R u62 Z1520 62),(R u101 Z2742 101),(R (R Z4150 u60 60) u124 124)⟩,⟨(R u50 Z880 50),Z1653,(R u59 (R u57 Z3011 57) 59),(R u50 Z880 50)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1125,(R (R Z2192 u41 41) u44 44),Z3515⟩,⟨Z557,(R u59 Z1360 59),Z2463,Z3778⟩,⟨Z759,Z1558,(R u62 Z2773 62),Z759⟩,⟨Z945,(R (R (R Z1791 u3 3) u33 33) u39 39),Z3257,Z945⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z954,Z1818,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u7 Z342 7),(R u7 Z1137 7),(R Z2218 u105 105),Z3528⟩,⟨(R Z571 u44 44),(R Z1388 u89 89),Z2473,Z3806⟩,⟨Z770,Z1564,Z2806,Z770⟩⟩,⟨⟨(R u65 Z70 65),Z993,Z1870,Z3339⟩,⟨(R (R Z410 u25 25) u41 41),Z1182,(R (R Z2325 u105 105) u125 125),Z3616⟩,⟨Z618,Z1428,(R (R Z2641 u113 113) u123 123),Z3873⟩,⟨Z795,Z1592,Z2850,Z795⟩⟩,⟨⟨Z185,Z1032,(R u101 Z1938 101),Z3424⟩,⟨Z477,Z1210,(R (R Z2376 u106 106) u126 126),Z3668⟩,⟨Z678,(R (R Z1498 u89 89) u125 125),Z2679,(R (R Z3996 u60 60) u124 124)⟩,⟨(R (R Z833 u25 25) u49 49),(R Z1631 u64 64),Z2899,(R (R Z833 u25 25) u49 49)⟩⟩,⟨⟨Z289,Z1098,Z2056,Z3477⟩,⟨Z526,Z1231,Z2420,Z3739⟩,⟨(R u7 Z725 7),(R u90 Z1532 90),(R u62 (R u50 Z2758 50) 62),(R u7 Z725 7)⟩,⟨(R u90 Z901 90),Z1658,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R u90 Z901 90)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z964 u67 67),(R Z1843 u44 44),Z3310⟩,⟨(R u71 Z363 71),(R u7 Z1146 7),Z2254,Z3572⟩,⟨Z591,(R Z1392 u123 123),Z2483,Z3823⟩,⟨Z775,Z1579,Z2811,Z775⟩⟩,⟨⟨Z155,Z997,(R u101 Z1892 101),Z3373⟩,⟨(R (R Z436 u89 89) u105 105),Z1191,Z2333,Z3620⟩,⟨Z628,Z1437,(R Z2645 u123 123),Z3877⟩,⟨Z799,Z1598,(R Z2881 u64 64),Z799⟩⟩,⟨⟨(R Z189 u67 67),(R Z1049 u5 5),Z2011,Z3436⟩,⟨(R Z488 u106 106),Z1217,Z2382,Z3691⟩,⟨Z699,(R u62 Z1504 62),(R (R Z2697 u114 114) u124 124),(R (R Z4047 u60 60) u124 124)⟩,⟨(R (R Z859 u89 89) u113 113),Z1638,Z2906,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨(R Z295 u69 69),Z1102,(R u42 Z2135 42),Z3501⟩,⟨Z535,(R u122 (R u90 Z1329 90) 122),(R Z2434 u103 103),Z3757⟩,⟨(R u71 Z742 71),Z1540,(R u50 Z2765 50),(R u71 Z742 71)⟩,⟨(R Z913 u114 114),(R u42 Z1730 42),(R (R u62 (R Z3184 u58 58) 62) u64 64),(R Z913 u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z970,Z1851,Z3318⟩,⟨(R u71 Z367 71),(R u71 Z1161 71),(R (R Z2270 u106 106) u124 124),Z3589⟩,⟨Z596,Z1400,Z2487,Z3828⟩,⟨Z780,Z1583,(R Z2832 u39 39),Z780⟩⟩,⟨⟨(R Z163 u3 3),Z1018,(R u37 Z1907 37),Z3385⟩,⟨(R u42 Z447 42),Z1196,(R u62 (R u42 Z2341 42) 62),Z3652⟩,⟨Z637,(R (R Z1470 u25 25) u61 61),(R u50 Z2650 50),Z3945⟩,⟨Z803,Z1605,Z2886,Z803⟩⟩,⟨⟨Z264,Z1058,Z2031,Z3446⟩,⟨Z499,Z1222,Z2388,Z3710⟩,⟨Z703,Z1514,(R (R Z2722 u49 49) u61 61),(R (R Z4076 u60 60) u124 124)⟩,⟨(R u50 Z871 50),Z1643,Z2910,(R u50 Z871 50)⟩⟩,⟨⟨(R u71 Z320 71),Z1121,(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3510⟩,⟨Z546,(R u90 (R Z1335 u89 89) 90),(R Z2459 u64 64),Z3763⟩,⟨(R u71 Z749 71),Z1555,(R u62 (R u50 Z2770 50) 62),(R u71 Z749 71)⟩,⟨Z926,(R (R (R Z1763 u97 97) u106 106) u114 114),Z3245,Z926⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z985,Z1866,Z3325⟩,⟨Z386,(R u71 Z1171 71),(R (R Z2299 u41 41) u61 61),Z3612⟩,⟨Z602,(R u90 Z1422 90),(R (R u50 (R Z2563 u49 49) 50) u58 58),Z3854⟩,⟨Z788,Z1588,Z2839,Z788⟩⟩,⟨⟨Z180,Z1022,(R u101 Z1932 101),Z3401⟩,⟨(R Z461 u26 26),Z1200,(R u62 (R u42 Z2348 42) 62),Z3658⟩,⟨(R Z649 u69 69),Z1487,(R u50 Z2659 50),Z3973⟩,⟨Z809,Z1627,Z2894,Z809⟩⟩,⟨⟨Z284,(R Z1073 u69 69),Z2052,Z3469⟩,⟨Z520,Z1226,(R Z2408 u39 39),Z3716⟩,⟨(R u7 Z713 7),(R u90 Z1527 90),(R (R Z2748 u113 113) u125 125),(R (R Z4159 u60 60) u124 124)⟩,⟨(R Z885 u26 26),Z1654,(R u59 (R u57 Z3012 57) 59),(R Z885 u26 26)⟩⟩,⟨⟨Z334,Z1126,Z2203,Z3519⟩,⟨Z567,(R Z1362 u25 25),Z2464,Z3780⟩,⟨Z761,Z1559,Z2783,Z761⟩,⟨Z947,Z1799,(R (R Z3258 u123 123) u125 125),Z947⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2264135 ok2264135)
