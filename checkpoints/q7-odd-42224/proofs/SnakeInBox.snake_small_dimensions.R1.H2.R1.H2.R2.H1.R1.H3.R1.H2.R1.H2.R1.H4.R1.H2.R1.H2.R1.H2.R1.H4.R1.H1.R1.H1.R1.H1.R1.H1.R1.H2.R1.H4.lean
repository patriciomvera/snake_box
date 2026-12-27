import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2478369 : Store4 := (node (node (node (node (node (node (lf 1161964988953313284) (lf 15302516836) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 3959857203) (lf 48934106603545) (lf 140204578824415)) (node (lf 46731190509587) (lf 68723839311901) (lf 140202699612319) (lf 3522869)) (node (lf 1302559) (lf 869299194036617376) (lf 1908965) (lf 3424633)) (node (lf 127555698196616) (lf 1679557) (lf 1007699) (lf 117659287601196))) (node (node (node (lf 9740205138888510980100) (lf 139652339056726) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 16510337208) (lf 123709622509721) (lf 3162371)) (node (lf 1237015) (lf 106115557138589) (lf 1013431976446263456) (lf 3490121)) (node (lf 18143888220177) (lf 125908377215173) (lf 1941613) (lf 12080021511)) (node (lf 1053944579064430763) (lf 15101206733) (lf 16980549861) (lf 126455917625396))) (node (node (lf 647185) (lf 12953526453) (lf 14698569883) (lf 3326217)) (node (lf 84628054252200188107194376) (lf 69823216705583) (lf 13134568226422339960868) (lf 3473751)) (node (lf 123705863905425) (lf 57729259970569) (lf 16980484301) (lf 10201194520)) (node (lf 8707709976289488486540) (lf 1744981) (lf 16577781975) (lf 109964048269376))) (node (node (lf 10805715085) (lf 1548349) (lf 16980222109) (lf 3522841)) (node (lf 10404224882845128286226) (lf 17114325167) (lf 1108016365787996386) (lf 3408231)) (node (lf 1482917) (lf 12175328519692063703106) (lf 140203773452463) (lf 13892812828)) (node (lf 11879702701) (lf 1761367) (lf 17114816747) (lf 13422420040)))) (node (node (node (node (lf 2483200005) (lf 17046683727) (lf 2483200005) (lf 2483200005)) (lf 11363464596172608782372) (lf 53332287332425) (lf 1148555360443678910)) (node (lf 46731190542357) (lf 68723570745373) (lf 9371950412022486253726) (lf 3350935)) (node (lf 6375596055) (lf 680003) (lf 7449976939) (lf 3539321)) (node (lf 32438747504683) (lf 1679501) (lf 679987) (lf 138550008840236))) (node (node (node (lf 13490135177) (lf 139653010145376) (lf 13490135177) (lf 13490135177)) (lf 16510337174) (lf 119311307448473) (lf 3260675)) (node (lf 10256777031044682629126) (lf 139101174472861) (lf 15772459235) (lf 3178833)) (node (lf 106113677910173) (lf 125358554316997) (lf 68726792429645) (lf 647175)) (node (lf 59926672416805) (lf 15101206673) (lf 16443547829) (lf 12482797626))) (node (node (lf 1302673) (lf 94902964506261946789871642) (lf 16980336853) (lf 3244303)) (node (lf 88520954929289) (lf 106115691405471) (lf 9003074085041039229124) (lf 3490139)) (node (lf 8265006124671624773784) (lf 99135754527527676485861384) (lf 139104127590573) (lf 123155503644696)) (node (lf 3288719399) (lf 1531272257522515988) (lf 2056315) (lf 117660629778496))) (node (node (lf 11879587985) (lf 68723839311931) (lf 1135026967093543068) (lf 3522845)) (node (lf 119859250970779) (lf 4362592317) (lf 1108016365720846534) (lf 3539303)) (node (lf 12148121765) (lf 1794255) (lf 16040960177) (lf 125354795368476)) (node (lf 1450159) (lf 103367511432038939215052822) (lf 16846119099) (lf 123158724870216)))) (node (node (node (node (lf 73735) (lf 125358553464916) (lf 73735) (lf 73735)) (lf 11363464596172608667668) (lf 5973385241) (lf 9408965512754617893054)) (node (lf 46732801187861) (lf 139101174472891) (lf 15101321433) (lf 3522881)) (node (lf 14966595743) (lf 55530505183301) (lf 15906726115) (lf 3416479)) (node (lf 102816082665643) (lf 909391) (lf 2007267) (lf 12080144436))) (node (node (node (lf 24740957888517) (lf 138553901154406) (lf 24740957888517) (lf 24740957888517)) (lf 3825639449) (lf 1008925627771322520) (lf 3482023)) (node (lf 14429708439) (lf 139100905906333) (lf 1925347) (lf 3375445)) (node (lf 123708011454623) (lf 127008023060679) (lf 15906726117) (lf 17046683655)) (node (lf 90673421238059478307602444) (lf 6107603027) (lf 1040503) (lf 116560715481146))) (node (node (lf 1695903) (lf 94905178115550791936065562) (lf 16980386005) (lf 3211543)) (node (lf 6789122479188201341064) (lf 17114341567) (lf 9003074083391570215076) (lf 3514795)) (node (lf 15167996068) (lf 8560226109437932765320) (lf 16040943847) (lf 139648178307096)) (node (lf 12819243183) (lf 14295916741) (lf 8389615675) (lf 138551351017536))) (node (node (lf 1543675923) (lf 33539064438813) (lf 69825364451415) (lf 3309863)) (node (lf 10478020867438799962124) (lf 4362543137) (lf 7047274569) (lf 3342703)) (node (lf 161631296610310) (lf 1679437) (lf 130857723297968) (lf 98967589650476)) (node (lf 1450157) (lf 9076798002144061571222) (lf 139105067180221) (lf 139651399532616)))) (node (node (node (node (lf 1122313) (lf 123159664394326) (lf 1122313) (lf 1122313)) (lf 1098979476296204436) (lf 123709622509781) (lf 1040449)) (node (lf 117110136316053) (lf 103916399599773) (lf 15101272273) (lf 3227975)) (node (lf 14966579351) (lf 55531042021381) (lf 16846282987) (lf 3441023)) (node (lf 129205167038635) (lf 1958095) (lf 2023635) (lf 116560312827956))) (node (node (lf 112711552868493) (lf 12416622745) (lf 1794259) (lf 3383707)) (node (lf 31337759301641) (lf 9298023808193998979228) (lf 57731139018789) (lf 3490133)) (node (lf 106113677893777) (lf 1646665) (lf 139104127639725) (lf 102264782405656)) (node (lf 130304812884109) (lf 14430150867) (lf 7986798679) (lf 126456320278586))) (node (node (lf 1140957193) (lf 1126004373065261226) (lf 16980385949) (lf 3408153)) (node (lf 7969822190145161560200) (lf 12819325087) (lf 108203214782563847118798886) (lf 3457381)) (node (lf 55528357404677) (lf 647245) (lf 16040911023) (lf 105563585773596)) (node (lf 16040583343) (lf 14564368533) (lf 17114833147) (lf 14362001475))) (node (node (lf 15944596496403) (lf 35738221977629) (lf 140202833862871) (lf 3391797)) (node (lf 10537312397) (lf 106115557105825) (lf 15638257865) (lf 3506547)) (node (lf 15637880969) (lf 14027432133) (lf 974947) (lf 109962706092076)) (node (lf 12953460881) (lf 1777753) (lf 16980484285) (lf 14362992726))))) (node (node (node (node (node (lf 872488965) (lf 15436734566) (lf 872488965) (lf 872488965)) (lf 3557187603) (lf 6510288983) (lf 140204310388927)) (node (lf 46732801122323) (lf 33538661785629) (lf 140202699579551) (lf 3359035)) (node (lf 2080595991) (lf 869298094524989600) (lf 15638241481) (lf 3449251)) (node (lf 127555698294920) (lf 15906480325) (lf 1007667) (lf 123156845821996))) (node (node (node (lf 10268844169) (lf 125359358771296) (lf 10268844169) (lf 10268844169)) (lf 135252682408086) (lf 119311441666201) (lf 3195139)) (node (lf 47830433718291) (lf 139101174472885) (lf 1859683) (lf 3195211)) (node (lf 35736342732825) (lf 125908377247941) (lf 68726792478821) (lf 12482723847)) (node (lf 1417261) (lf 15101206729) (lf 16980549845) (lf 138550545711156))) (node (node (lf 647199) (lf 106115288703129) (lf 15101288661) (lf 3244301)) (node (lf 88520954929301) (lf 11732696719620923834398) (lf 130307497681093) (lf 3490135)) (node (lf 123708011454617) (lf 99135754527527676485877828) (lf 16980484269) (lf 13892780056)) (node (lf 8707709976289488437388) (lf 46734814781461) (lf 2023655) (lf 12885549120))) (node (node (lf 10805715081) (lf 35738222026805) (lf 1135030266031145164) (lf 3277083)) (node (lf 102815008792731) (lf 17114325151) (lf 1071984270166999238) (lf 3424615)) (node (lf 1876133) (lf 1695949) (lf 9372022478413690945710) (lf 116558702215196)) (node (lf 106114751783085) (lf 103367511432038939215151174) (lf 17114816731) (lf 13893173320)))) (node (node (node (node (lf 4630683653) (lf 17047347326) (lf 4630683653) (lf 4630683653)) (lf 11363464596172608782356) (lf 6510288981) (lf 1148555360443547838)) (node (lf 46730922074117) (lf 106115557187765) (lf 1843297) (lf 3375425)) (node (lf 10805829787) (lf 811075) (lf 7315742763) (lf 3187075)) (node (lf 58827831877675) (lf 663631) (lf 13651140118577370775602) (lf 139649520484396))) (node (node (node (lf 109961364504713) (lf 126459138850916) (lf 109961364504713) (lf 109961364504713)) (lf 1515577) (lf 123709622395033) (lf 3326211)) (node (lf 10671562903) (lf 103915996946589) (lf 1876195) (lf 3211601)) (node (lf 123705863954589) (lf 1630279) (lf 68726792429613) (lf 14227767303)) (node (lf 59927477723173) (lf 8265082710607389065360) (lf 16443416757) (lf 109963645616186))) (node (node (lf 1433745) (lf 94905178124558541550665770) (lf 14698586269) (lf 3260687)) (node (lf 119307817394327) (lf 140200686117051) (lf 9003074085041039229092) (lf 3211615)) (node (lf 8265006124671490523280) (lf 119311039013063) (lf 9298226494919463764140) (lf 125354526933016)) (node (lf 7449485359) (lf 12544182333624451366932) (lf 8523849851) (lf 123158187999296))) (node (node (lf 14027071633) (lf 33539064504365) (lf 1135030265628426396) (lf 3178789)) (node (lf 1286173) (lf 4362592289) (lf 1908841) (lf 3244399)) (node (lf 15369347237) (lf 1925327) (lf 16040927409) (lf 126454307012636)) (node (lf 12953460911) (lf 122609976631495) (lf 2072701) (lf 125357748158536)))) (node (node (node (node (lf 188423) (lf 126458065109076) (lf 188423) (lf 188423)) (lf 846777897163456660) (lf 6510288969) (lf 1040509)) (node (lf 46732801122309) (lf 103916399665325) (lf 15101321425) (lf 3547567)) (node (lf 10671579287) (lf 55531042054213) (lf 16846266603) (lf 3441021)) (node (lf 129204361732267) (lf 1712335) (lf 2007251) (lf 109963242962996))) (node (node (node (lf 42334217805837) (lf 139653412798566) (lf 42334217805837) (lf 42334217805837)) (lf 4362543129) (lf 1794139) (lf 3514795)) (node (lf 117658348617879) (lf 7084401006900703232156) (lf 1876069) (lf 3391829)) (node (lf 88521223381137) (lf 117661570236615) (lf 16980484331) (lf 85772107743256)) (node (lf 130304007577771) (lf 5704933395) (lf 974951) (lf 117660227125306))) (node (node (lf 1695919) (lf 105016045559979) (lf 15101239453) (lf 3227927)) (node (lf 7969822190145161576596) (lf 140200686117039) (lf 9003074085041038983332) (lf 3375461)) (node (lf 1351717) (lf 8560262138234951729288) (lf 17114718443) (lf 94568469331996)) (node (lf 16040468655) (lf 14295916693) (lf 8523833403) (lf 139650862661696))) (node (node (lf 1812127763) (lf 68723570860077) (lf 105785658228184424664121374) (lf 3326247)) (node (lf 10478020865789331144716) (lf 96716463925156082222497824) (lf 7047258185) (lf 3482023)) (node (lf 11879620745) (lf 7315529805) (lf 130857723101360) (lf 102266124582956)) (node (lf 106114751766673) (lf 9076770979996205891734) (lf 16980598973) (lf 14227767375)))) (node (node (node (node (lf 40133852209157) (lf 125358687682646) (lf 40133852209157) (lf 40133852209157)) (lf 1098981675319459988) (lf 119311441764553) (lf 1024097)) (node (lf 98966516727957) (lf 139100906021037) (lf 15101272225) (lf 3375433)) (node (lf 14966841503) (lf 97926090784102505085681668) (lf 16040943787) (lf 10200743943)) (node (lf 15772016811) (lf 1712209) (lf 2056419) (lf 117659824472116))) (node (node (lf 112711552966797) (lf 1581241) (lf 2056411) (lf 3178761)) (node (lf 84628054144109948558278664) (lf 1564735) (lf 13134568226422340206660) (lf 3539285)) (node (lf 123705863938193) (lf 57729259987013) (lf 16980484325) (lf 105563317338136)) (node (lf 6936768500368374268044) (lf 14698586323) (lf 17114783975) (lf 138550948364346))) (node (node (lf 3288473609) (lf 1126004373065261210) (lf 16980287693) (lf 3424537)) (node (lf 32437673631771) (lf 17114325179) (lf 108203214755541699262988326) (lf 3506533)) (node (lf 55528894275589) (lf 876621) (lf 17114718383) (lf 10469531676)) (node (lf 1071961176731410602) (lf 14295802005) (lf 16980599019) (lf 15301640259))) (node (node (lf 29138736029715) (lf 68723839311925) (lf 123710025162911) (lf 3424565)) (node (lf 12684861589) (lf 869299194305118384) (lf 1908967) (lf 3252619)) (node (lf 101166882259080) (lf 1712333) (lf 974931) (lf 11543371820)) (node (lf 1581233) (lf 53332287348821) (lf 1139548161054703804) (lf 15033172047))))) (node (node (node (node (node (lf 2483101701) (lf 16912449615) (lf 2483101701) (lf 2483101701)) (lf 3959840787) (lf 5973401673) (lf 140203773386943)) (node (lf 15944596496389) (lf 68723570810925) (lf 8265145767599913156766) (lf 3522875)) (node (lf 4228112411) (lf 565315) (lf 1908937) (lf 3473785)) (node (lf 1044936280432214152) (lf 13758931085) (lf 811091) (lf 125355869110316))) (node (node (node (lf 110511187435657) (lf 126458870415456) (lf 110511187435657) (lf 110511187435657)) (lf 16510288022) (lf 123709622493385) (lf 3227907)) (node (lf 47830836387863) (lf 106115557073053) (lf 6913040483) (lf 3244363)) (node (lf 53328528777241) (lf 116561924391109) (lf 59930565189677) (lf 12885426183)) (node (lf 24741897609229) (lf 123709085524113) (lf 16980549813) (lf 139650057355316))) (node (node (lf 647215) (lf 12416622745) (lf 16980386011) (lf 3162383)) (node (lf 84122774184073) (lf 12953575611) (lf 134706081079493) (lf 3539287)) (node (lf 123708011454609) (lf 99135754527523827993837576) (lf 15906480301) (lf 116558433779736)) (node (lf 1433647) (lf 48933972254741) (lf 2023639) (lf 13893107776))) (node (node (lf 11879456905) (lf 35738222026797) (lf 1008926177527169180) (lf 3391773)) (node (lf 120409073885339) (lf 9371810785588751483038) (lf 1108013067185963206) (lf 3457383)) (node (lf 12148121765) (lf 1794253) (lf 16040960233) (lf 117658213859356)) (node (lf 11879702701) (lf 103367511432038939215151126) (lf 17114816699) (lf 116561655005256)))) (node (node (node (node (lf 4630814725) (lf 117661971955796) (lf 4630814725) (lf 4630814725)) (lf 11363446580124630417428) (lf 5973385289) (lf 1148555359906676926)) (node (lf 46732801155093) (lf 106115557187757) (lf 6510338081) (lf 3408193)) (node (lf 10805829783) (lf 1613893) (lf 7449960547) (lf 3219847)) (node (lf 58827831894059) (lf 647239) (lf 2023669) (lf 102266661453876))) (node (node (node (lf 1155085) (lf 138553766936676) (lf 1155085) (lf 1155085)) (lf 35737953542169) (lf 1008925627905638600) (lf 3416479)) (node (lf 118208171548823) (lf 139100905971885) (lf 15772475619) (lf 3244369)) (node (lf 106113677910169) (lf 56630687899719) (lf 59930162339885) (lf 15301640199)) (node (lf 59926403915789) (lf 1728595) (lf 1135041811574325428) (lf 12482895930))) (node (node (lf 1695889) (lf 94905178124558541550665754) (lf 16980336797) (lf 3293455)) (node (lf 119307280507017) (lf 12953575599) (lf 8707908163813707907236) (lf 3318163)) (node (lf 1400997) (lf 8560262142083443769540) (lf 1957999) (lf 126454038577176)) (node (lf 7449468967) (lf 1531272257522401300) (lf 8389615723) (lf 125357211287616))) (node (node (lf 14027202705) (lf 33539064504349) (lf 1826911) (lf 3211559)) (node (lf 85835946946058649289785356) (lf 4362575929) (lf 7047274597) (lf 3285391)) (node (lf 15369412773) (lf 1925339) (lf 15906709713) (lf 138548935098396)) (node (lf 12953460909) (lf 9076798002144061571270) (lf 8389500989) (lf 126457259802696)))) (node (node (node (node (lf 319495) (lf 138552693194836) (lf 319495) (lf 319495)) (lf 1098981675520925860) (lf 6510288921) (lf 8523849793)) (node (lf 99516339658901) (lf 103916399665309) (lf 15101321377) (lf 3178821)) (node (lf 14966579355) (lf 55530236715013) (lf 15906726059) (lf 3473789)) (node (lf 12550774955) (lf 1695943) (lf 2056439) (lf 12080242740))) (node (node (node (lf 9887797121270329483268) (lf 139654889193596) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12953526453) (lf 12765696389844703002650) (lf 3522821)) (node (lf 1253401) (lf 9298023808194401632412) (lf 57731139264581) (lf 3424597)) (node (lf 106113677893785) (lf 126457663258823) (lf 15906726061) (lf 94568200896536)) (node (lf 130304812884139) (lf 6107619411) (lf 974935) (lf 123157785346106))) (node (node (lf 113261375897744) (lf 138001528627387) (lf 16980385997) (lf 3277079)) (node (lf 7969822186296669536392) (lf 140200686117023) (lf 1892455) (lf 3391845)) (node (lf 29140078338053) (lf 8560262142083443769480) (lf 16040943791) (lf 98966515908636)) (node (lf 12819226795) (lf 14564368581) (lf 8255266875) (lf 13422362691))) (node (node (lf 82814444134824463330082835) (lf 68723570860061) (lf 123710025195735) (lf 3522861)) (node (lf 10478020867438799912972) (lf 106115691421873) (lf 15638257893) (lf 3359091)) (node (lf 15637815461) (lf 7315497029) (lf 130857454665904) (lf 105564659515436)) (node (lf 12953460909) (lf 9076798002144061472918) (lf 16980549869) (lf 14228774996)))) (node (node (node (node (lf 40133852274697) (lf 126458199326806) (lf 40133852274697) (lf 40133852274697)) (lf 16577454231) (lf 119311441764505) (lf 1024065)) (node (lf 116558702772373) (lf 139100906021021) (lf 15101206689) (lf 3408201)) (node (lf 1318945) (lf 117111747322053) (lf 16846250155) (lf 10469212167)) (node (lf 129205167055019) (lf 12396644407632502292496) (lf 2056403) (lf 123157382692916))) (node (node (lf 112160656195725) (lf 12953526425) (lf 1794203) (lf 3211529)) (node (lf 84628054252200188107210772) (lf 35738356244527) (lf 13134568226422340206628) (lf 3359063)) (node (lf 123708011454621) (lf 40136939708425) (lf 15906676941) (lf 10201096216)) (node (lf 8707709976289488486564) (lf 14698602707) (lf 17114783959) (lf 139650460008506))) (node (node (lf 5435957257) (lf 1126003273486385306) (lf 14295867549) (lf 3473689)) (node (lf 32437539397651) (lf 140200551866543) (lf 108203214782563297027211302) (lf 3539301)) (node (lf 1315106069726666756) (lf 745551) (lf 140203773485287) (lf 109961632350236)) (node (lf 1450033) (lf 16443416725) (lf 16980599003) (lf 16912449603))) (node (node (lf 46730922074131) (lf 35738221912093) (lf 140202833862815) (lf 3473717)) (node (lf 12684861581) (lf 869299194305118368) (lf 15638257865) (lf 3375481)) (node (lf 127555698294948) (lf 15906513101) (lf 974899) (lf 13892943916)) (node (lf 1450129) (lf 48934106603593) (lf 2089087) (lf 15034081376))))) (node (node (node (node (node (lf 4630585349) (lf 16913129596) (lf 4630585349) (lf 4630585349)) (lf 1482805) (lf 5973401625) (lf 1148555360443678942)) (node (lf 29139004497941) (lf 68723570810909) (lf 9371954918371161129118) (lf 3244351)) (node (lf 6375596059) (lf 581699) (lf 1925227) (lf 3506553)) (node (lf 1400875) (lf 1941709) (lf 811059) (lf 126455380754476))) (node (node (node (lf 13490069641) (lf 138553498501216) (lf 13490069641) (lf 13490069641)) (lf 135252682408086) (lf 123709622493337) (lf 3252619)) (node (lf 10256524826167014998022) (lf 139101174472877) (lf 15504023779) (lf 3342667)) (node (lf 88521357631641) (lf 125358017413317) (lf 68726792478765) (lf 13422362631)) (node (lf 26941055082509) (lf 14027399313) (lf 16443547861) (lf 105565599039546))) (node (node (lf 9961593105864873607174) (lf 12953526425) (lf 15101288605) (lf 3211535)) (node (lf 119307280507029) (lf 106115691405487) (lf 130307497435301) (lf 3359067)) (node (lf 8264866511433774596240) (lf 99135754527527676485877768) (lf 139104127590605) (lf 117657945423896)) (node (lf 3288719403) (lf 1531272257522516036) (lf 1693418338057388088) (lf 116561118134336))) (node (node (lf 14026940553) (lf 35738222026781) (lf 1135030266031145116) (lf 3490077)) (node (lf 119857371906203) (lf 1581121) (lf 1108016365787996358) (lf 3506535)) (node (lf 15369412773) (lf 1925325) (lf 16040960209) (lf 123155772080156)) (node (lf 12953460911) (lf 103367511405016791359471638) (lf 16846250171) (lf 117661166649416)))) (node (node (node (node (lf 78582687194285503361908741) (lf 123159530176596) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11363464594523139899412) (lf 48933972287513) (lf 1148553160883421374)) (node (lf 46731190509573) (lf 106115557187741) (lf 12986944728738332016672) (lf 3440961)) (node (lf 12819112095) (lf 46734412161093) (lf 16040960235) (lf 3391869)) (node (lf 11745468587) (lf 778319) (lf 2056437) (lf 105565196386356))) (node (node (node (lf 24740957921293) (lf 139653278580836) (lf 24740957921293) (lf 24740957921293)) (lf 4362543157) (lf 977398781112287384) (lf 3449251)) (node (lf 14429659287) (lf 139100905971869) (lf 1892579) (lf 3342673)) (node (lf 123705863954585) (lf 98530627489893313900199942) (lf 68726792233005) (lf 16912449543)) (node (lf 90671650296583557193433100) (lf 5839167571) (lf 2023543) (lf 13893058618))) (node (node (lf 1433759) (lf 94905178124558541550600218) (lf 15101239501) (lf 3522835)) (node (lf 88520954912905) (lf 12953575583) (lf 9003056068993060733092) (lf 3490145)) (node (lf 1859749) (lf 7969930299079227113608) (lf 13503584176538449985582) (lf 138548666662936)) (node (lf 11879702699) (lf 14564368595) (lf 8389615707) (lf 126456722931776))) (node (node (lf 7674638256168252833928) (lf 68723570860085) (lf 69825498701911) (lf 3227943)) (node (lf 10478020867438799962132) (lf 4362543153) (lf 57731273498697) (lf 3309935)) (node (lf 125906229502117) (lf 128657491869900) (lf 130857723298000) (lf 139648446742556)) (node (lf 11879686289) (lf 8191327264458147414166) (lf 1711436586065690684) (lf 138551887888456)))) (node (node (node (node (lf 581639) (lf 139652204838996) (lf 581639) (lf 581639)) (lf 1098981675520925844) (lf 5973286937) (lf 1040481)) (node (lf 117108525703317) (lf 139100906021045) (lf 123710025113761) (lf 3211591)) (node (lf 12819095703) (lf 55531042086981) (lf 16040943843) (lf 3383707)) (node (lf 15772000427) (lf 1827023) (lf 2023651) (lf 13893009460))) (node (node (lf 95118293082253) (lf 1515701) (lf 1827035) (lf 3547567)) (node (lf 18143619768341) (lf 9298010295745849426076) (lf 59930162520101) (lf 3473749)) (node (lf 123705863938201) (lf 126458200178887) (lf 139104127639781) (lf 98966247473176)) (node (lf 130304812884133) (lf 5839151123) (lf 8523800679) (lf 125356808634426))) (node (node (lf 1187857) (lf 855787295844155546) (lf 15101173917) (lf 3375385)) (node (lf 7969822190145161576584) (lf 12819325103) (lf 108203214782563847118798918) (lf 3424613)) (node (lf 55528894341157) (lf 8560262142083443753096) (lf 17114718439) (lf 102265050841116)) (node (lf 16040452267) (lf 16443449557) (lf 8255135803) (lf 647235))) (node (node (lf 1220629) (lf 35738221977645) (lf 140202833862875) (lf 3375413)) (node (lf 88521223348365) (lf 106115691421857) (lf 15638257893) (lf 3391859)) (node (lf 15637717129) (lf 5167947789) (lf 129757943038128) (lf 11543273516)) (node (lf 11879686289) (lf 9076798001593970114710) (lf 16980549821) (lf 14362001487)))) (node (node (node (node (lf 9739988966106397196292) (lf 138552827412566) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12752191638) (lf 123709622509769) (lf 794689)) (node (lf 116560313417877) (lf 106115557138605) (lf 123709622460577) (lf 3457353)) (node (lf 18144022470681) (lf 125907840344261) (lf 9224444023324234498218) (lf 11543085063)) (node (lf 15772115115) (lf 14027432137) (lf 1126035163149254866) (lf 125356405981236))) (node (node (lf 112161730035853) (lf 1515673) (lf 14967070875) (lf 3293449)) (node (lf 84628054252196339615170568) (lf 35738356244511) (lf 13134550210374361710628) (lf 3408215)) (node (lf 106113677861009) (lf 57729259986953) (lf 15906676909) (lf 109961363914776)) (node (lf 8707655931444491223180) (lf 119861130461395) (lf 2089207) (lf 12885450816))) (node (node (lf 9731940489) (lf 1126004372998013082) (lf 16980287645) (lf 3490073)) (node (lf 50031738724379) (lf 140200551866527) (lf 9076870068535266394310) (lf 3359079)) (node (lf 1417381) (lf 876623) (lf 140203773485231) (lf 10469629980)) (node (lf 35737416622125) (lf 9002984002601856041108) (lf 16980598971) (lf 17046683715))) (node (node (lf 29139004465171) (lf 68723839311917) (lf 140202699612375) (lf 3506485)) (node (lf 6936696433977169445004) (lf 869299194305052832) (lf 15638241481) (lf 3408249)) (node (lf 127555161325704) (lf 14027432077) (lf 1007715) (lf 116559775957036)) (node (lf 12953460881) (lf 5973401685) (lf 115457101795695841518534718) (lf 15301640271))))))
set_option maxRecDepth 524288 in
private def p2478369 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7ec3ac49978ec2155c3b78613132b21643b6493791121d9c1d1885109d626543b584ed0ed214c42bb856f03f6154c49b8758932b214427584ad0aa2137c2dd876f0c261db44c9c5330add264623a83bd07d9263e23b8606931b14c44c5c4a909912226444861f0eb1262625784e4930f155c27048899112261630d876c911322242ec89849113214444489858c2e1dba45cc1fb048e00a40c1488989d61d8445c85570ab6154c3b584ed09e21da43ae81fb111214ec2d087330bf615dc430826105220a8c1bd83a70ec61d5c3aa836f00aa0234100843705aa082c305867f0b2e16f431984c90eca1ae418688e2917313ac4c286090b761dac27688b90ed12616275876105a60b5402a88fb0ae215d429d83a70ed213cc3ae498385a21822428c8510b5e16c42d9876f0ed6260c3b3861f0c361d643b682d1122f176448b498390a216d43b285b30ed616c43b785af08f2155c303860f0bb20b444bfc76d12fb18743ac48518b8e21443b786190c2e184c3ac87670eda25fc3ae83a312fa1d8422888590ec614cc1ff876508f623ec4c0c5050aed25fe206897e92fb25f44bfc4510ec525f61fc8411081a1ccc4bf875c90a3171c1fc88510eca100c203840507fe1d9c399875d0ec625f4228876d0c3a1d644bfc3a3028612824bec5c710a21d94201876707fe1d8c202875d080e1ccc23e8761074611443b6861d0eb2050c227887711f6154c4be857291f707fc47d497d8ec214d428a897d00aa07ac16981da92fb07fc0128979807e01ba428c7610b7a21443b3840b0c3e186c20987630eb21db43ae85a30bb225e424188610a66154c456860905ea0b4c2b9897b874e01524bcc5d90b7a1d84303855310c125d62a0836e90a316f423c876110a21d6430e876d0bb2181c2a9885890a30fe43b089751082181c305855b05aa214402a4977875212824bac3f9074212840a1844f0e6610443b1497380d2074c02a49718402098c104496f894a12f2286c70d0c45052e19b84fd066505260a4804902951426284850d097525b61d783e480bb0d1402e834292d702342078969841616241e549678ba6092a4b2c55b03d215d24b1c1d30305258638986b58e061ad24afc1430605251e4a3805501c60b6412d495d864213224adc23b118125662d5883692af09042d288c892ab065412c495384c225462d2894f846e20da4a6c4ab09951a8e3518360929708dc15785a5106d2526149825a928f064416b82588ccf18cc333494584ca1eea4a1c5bf044525060fd830285bf0b7416f8054927f14ec3e6493d88f216f4305493b8b3a0fc212ec19504b924e62ef85e510690b2616382c8926f18643b7493583c20152499c5bf05b6088a498c381065124be2ed85dd06dd23b628188ec925b09dc131877292570b4c494c2d500a9249e44c83ca924b09dc13d87889247152426546658e221992490c53b0995247e0f885430aed24762df82e30445246e2d282ad042924662ad8054922f155c3044915848a244e2d589118132219a38ac6f30e29243e44f820c921b129427684be92170b44484c5bf0c11241e3d7805490cb219425f490582be05ea164c2c900a9240e36c86f30d6d24060f4805491ff0b3410f48ed8b4e23b2334c6370cd123f62d282a311d1211e42386d491f7079c02a48f98b4a23a247bc505030523d638886d491e7140c478c163030123be20588d511ad23b619084ab02c6133a475c1e7030523a6122883691cf0a2413887ba91cb0d541a983790651238e1ff88e1875e0f2a46fc53f03ea23761d1857691b705843b848d98662139246bc40b0799235646685c691a707c40fd877491a31bfc2e348cf8b4215242fd48cd90ba1bfa465c3a306a91b5e38186d691930a8c41b48c78856050c06b48c583f615c2461c247118307ec0c148bf8b4a16ac40a48bd8a0609140b68180917707ec2ba48b983f614ec2b848b78962167a45ac11501cd22ce04c82169163011c1b086470e1a1a8a457c221044a045c05948ad8bb217ea367c6d10d9d22ae1dc83f28dc71c0c37148a98a02132a380c7030e01229e43686fc914b0ee41f848a388ae111c1b748a1880e1f9a44fc6370d0122761dc83ec913719e43888658913321f433f4897899e132c1c18324912b050402a488983f6091c168888891271bd42c5488991120c02448c1fb025a0c02447c04700421914385863a911b038c12d488b80ce05fa444c12d027e0152443c28502ae0822442c131028a0152441c6810b8e18dc384416f8a7e05bc26548818a7e132a43fc1fd0046060a43ec6330d7121ee100820a90f3070c0a681c090ef110c227836e8e1f1c44387487582da0862439c1fd004621c60b0817a90df090417d486d8e2e1b7a435c16d10d314040fe818500ce15da433c1610431190e38087030d1d189e00080470c461c34323403581ea03bc01a80dd0c86189600086270c49219633e88638de61b62348c6370d212186224845b06dd217e16882db0565217638886b290b70c942644859888a11541b7485780020d8431286fb0d49215615185fa90a70db4234485187520514250484f8c5e19ea426c3a903fa15d2425c5bf0c0d212638788478e221bfa422c6ff10871c4433c48418bc2178c1b7412b827604ac02a483f89f6060a41ec44d08c20dba41dc403082a1d1a41cc80d0806203a41bc1610429) (q (ReplayFast.packedGroup 6 0x186c3e587c50cf219ec33f87110e061b4437f87130d720f242bd85810b8e17bc30984eb0a4214ac3e987cd14461f0427887cf094e155c4cb83a10add288e208808d0cfe1b4435c83c9075e1f24118861b0f9615ec30987d308f219e438886ff0b8e13ac1d18a231443128408e8a20944708c40468411083e12443e483af07921ae4368867f10f6184c3d387d30bca16fc16d860a9443023433c867f0e221b4432c86b913f20f3400c830d06ad287e2e2859e8377057c0ca81ba943b057c0ca8150943707f450cc0270305285e100826f041d28562c6859109c9284e38586210001284605083e6919b23341e34a0f85c61822506c5bb0aae137a505c5bb141312bc2cf48ff847623fa503c5d10bde14842bb40cf80c6033c0154a05841622641e4451b8a3615ca109c2410425280e13d87d28d4f021c50043618d4e0d82500c0c11136082a4ffc20104c6082a4fec2bb045127ee150821293f308c404680c093ef165411046d98b06161c2f786d9097927d62c083c893a316a44e8487b84de21ea4f9c22d0421273618989cc93e308344f7c589079125862f78961079127b619684da83c707cc0f180548e2b135c2a685728db31c5436c465b8e06196a4f5c5d91016176c2118861102d198638480c10c6f18dc33049e9845a1f4a323c647008d279e44d80c093cb129426b49e3847e08824f0c0c70449268e4d185c693bf1bf42e349dd839e06824edc61f0fa5276611b822093af090441b49d58b6a274e1d785c7119a0f224e8c16d0dab090410a462d8daa18b437f85c70af215ec25f89030795273e37f862d0d660f324d5c23704311a962c283c68be71a941b04423884605842ec8423101624bc2f985411355271e11b821493571764405858f042a26ac414861f046a1f4a36ac6b30daa271a4e6c4a50975272e05783f2939302444e249c7897e16141e549c5881226ca4dec31311c126ce18983cc935f02bc111483d861a0f32211c5d91016176c41e8422935b16cc41948598a06132a31cc08d079518ce4328970884717643d28639104226cc2ef87bd0402202c497859b0b1e1dbc1368091041619e433f862d0c661bfc35c8423106621643f8840d135e171c2bd83cb061a0c4c4178547135926be2ec880b125e13cc4d7882e90b3176431c882109f20cc42cd859509c9108e2ec87a50bbe1ef43b7826d0122080431c88211366082c33c862d0dfe202c497859b0b1e16cc4e187f108461d4420885c709d613b441785411379108e2ec87a50c7220844d985df0f7a1dbc13680910402082c33c862d0dfe270c3f8867f0c661ae4405892f0bb6108c01488591052235c186839f0a0a0d5a4e1c5b3081a270627885c690b3202c42c49bd863e13224d9c5d90b2a08ac11889b29373055c41746398bb2202c2ed8639012226e237ac61f105118e62ec880b125e15042ec86f50c7220ba4ddc39f115307ec2bb46f58bb2177c3de82010b1e176c4dd83af07fe166c37a830d07961ae4319867f041e054c45446398bb2177c3de82010bb626ec31c822f0fa608c43a8822b075e0ffc2ca89bd07961ae4319867f041e054c0ab878b054e07b41128303137f03240bd49bd8bb2177c3de82010bb6202c49789bb0c7208bc3e983130fe20e7c0fd89808deb166c2c7816309a118e61d783ff0b6a17242cd858f041619dc33c867f0c7218b431986f50dfe1ae42c585c711c612d4275830d099220ba4ddc80b04da26e641e876e8cbf1b4432f463189522162317c67b0cfa18bc31887130db226de2f7857f097926d60b1817c912b04bc44a49b38ea226c60578224935f151c2d084a7070226b627a84c8935717ec2ed8858935313dc0be49a78b3e097c1dd811301cd26962fd8381125d268e422820893430234108499f8e2e1af24cec2c504b5266e09f81f9126f091c180488985160852088c11100d301a402a4851854622b21a5c76110a213ac444876706961d74278876b09e61da425389370742265c3b786190eb2184c0fd876d0a7615c42a88858932f155c2dd884109be181c23c8332926f21441a5875d09e21dac2798769094e22243b384eb0ec224dc3ac86190ede155c2dd856f09be14f4199884112f311e4303493790a20d2c3ae84f10ed613cc3b488890ece13ac3b081fb12fe15dc3b7853b11bf184c3b6434b91121d9c42884eb0ec20d2c3b686130c3a1dbc3ac83a3126e25fc3b584ed0ed207ec4b288df0aee14f41b78841132e01540a28978932f11dc16a85bf0c1525fe2ab85bb0aea23ec16a847d0c1d24de444876710a225fc20f834b0eda0e8c30e87590c261dbc2758761126e154c2f083370aea16ec47d82d50c110d2e42888890ece25fc20f84eb0ec2266c49b834b132e0cda4cdc8890ece26563b0885892f3009c4bc497f92fe2144444876709d61d841d1899503f61d6430e86190eda1dbc42c89998aa6264a4cbc5330aa215ba4cac4eb0ec215d42bb850f132e1dac19b84ed0ed214f429d836f0eda11d4309861d09421dbc3ac898f8262051448c497f90a222243b384eb0ec224dc4c7876b09da1da41d1834d06aa0c7c013836f12fe26540fd85770a761db4309876f0ab611dc02a8131094126563b087590c3a26524bfc56f0aea14ec0fd897e931f24dc42888890ece13ac3b083a3069a265c2b7857507060dbc4cc876f0b7621044c749998c32) (ReplayFast.packedGroup 6 0x118e309878a8323118c25b81f5032119e61ff84110e8d119e2e280b1044506462f583c114e6119c35e867b0c26064453d88530476265c08e8751110a1044046823111fe19e405087110cb202f2429c6bd0cf628d2381c6810b8d1ace21d84370c1519e633c86b28d031c2437f86930e221a04359c6b3038327bc105419194e6119c14682ff14da22142348191070e0e240e046df8b8a088233dc5eb078229cc23382c514f60b1416886130ea21ef436c8411011a08c41d4892910f619e433d87110e061bfc38985c709d6281a35ec5eb0782293411e8301078217ac53986d90bd60f045268a7310a6119c01182cd05a208f41d4883f0606183c2b181b90ae512de54484b68d73156c2b944b788c612dc35c86df0e751ae63ac828701221af42f583c114e6119c20882310d72184c3d387d30bca182c49e843709261f2452784eb13a91b7e35e84b713c51af62df8a5c896f2a24231875901220a1c2f583c114e6119c53c87a70d721cec25b889505c2297235cc5d10402104411889290c26082c3e986790cf6288c38887030f821bfc38989c30b8e17bc3e784eb0a4229da25bc5eb08c60f0453984b7148a297225bca790f4e012c02482e50bd60f042318467147e16fc0118a43047e17443ac8091050e0ea441f86bd14d61f3c248842b084210ec3e087c90c0e13c41d7832d0a9a0f244b086b10d72148438b86d10aee1b7c33f850109ae285c25b87cc94f30b6c52e446388c629e40fa8a8a951b02bc1f74a8b827a0a9411d830294f329e4544c49911a52a1601480d8948716bc5214a7994f2118c3e288a308ae1f1430987d30b7e2104541c5530c1129e623187c51146297453c8a4488c72a0c0fa8a83054a186c309846305a220a2231c5eb0782118c17f813902522a1402a85bf0ab618244208a8786f60e1c2b94a858c3620a2541c61b0f952a062e1822094ff0b6c4aa4a7d8bce145412c4a6789e6171a446c28f111a299a53dc28704de1d5a424c8490bdd29e61d48a5e87870f0c1e3488d8bca0b2c147888d11f529de2ab857094eb103420587e8869f14fc0b584cc82f305e41a743f58aba18221f7c3ef0b320fd2539c36306d211a2325c6ed0c9529c620584110e9129be20583ff103129b621d843d04b5118e1b1836908c529ae0378389006e11a2534c28d14cf0b2c17f4a6589f2298e2ab8574948f07fc5234a6181d611a252fc5530a6a15ca52ac495028a2214495855b0c1924ee1238302915316f423c841f1276182a1e1c585078612fa24cc8a90932295452ec6130fa5296e1d783c894b301dc0694a578b5e16d44d8882094ab068c2f582070c36184c414880b0ea2050c12381fb06060c040fd8143058a0b3416782b700aa03f41d4860e94a71b6411048c1848e2302528c2c5056d230628280291181293e2ba8577070e143c1b74a4d826a050c2334a4b887210dc1f649ad8b6226b2524c38106f60d3236cc2cf059a0152317c6d90c5e0822523c8fb145724ac23e860c893328ac45485bf0932290639d8a3385a208ec1104499847e12640a18a32893308fc2df8a41147e1f1411f81a3093212540a08a4889331f14523823f0b7e1af424c8491149207f430783891082181c2a9836f088e00fa524c5bf148a18342ad8a3994720152523c23f0b7e008c1108a4585c20b8c02a46bd8f8a16fc06c80d700ee028405780ab0f920ebc1e486b10e2e1af41f2846d09420ea41d0805510820b843054a3f847e16fc1ff8a3e948708fc520c5b5147f26c43e44a3d933e1bf2307c02300dd183630785950c1928ee2f2884108ae0ada429c36710a528e60558226946f0e641c98574946b08ec1804a2b8c3628aa519c1fb09a70b4418044cd89a616442664a318af60f22517c3af07cd28ae45487cb1453289c3a4446b89fe1322233c46b06ca119a513c24714430b444cbc5bf044122a605a8411011a08c44cb88a9050a24a430d861310522884105821110f6160c2c4815302ae1ed44b08823058a179429085bf03f608ec17d860b10d2088c180828f0232051a510c61310521ff41e085eb0cf219ec33f87110e061b4437f87130d72171c1e484eb0b020ebc2f788190a4216f45108a2b06f62104305860705a60b542ab8055104a0e9c4e187e8944311fc241846311f60dec2bb49298afa15ec50248a9846202342088285125219e433d867f0e221c0c36886ff0e261ae41e483ad0af616041d785c70bde184c27585210a5622a440588211442124c23d8a2694431044046867f0da21ae41e483af104208c433c87110dfe15ec2e384eb075a0f3432c8a210fe213c41a08833017e07ec2e080a10aee12641f84a2187462882454c4eb145222a2510c2310cf21c4437f8411011a19fc36886b9079215ec2e384eb083e2882454c4eb145e22a42de839307460e8424c83ed066a21042ab8606945f13ac40d87f914560e8c19987e709e22074516c4a7141928ae27588a894530e5c249847d144f23ec2bb4929850a082c43d857d0b0616244b083c90a421acc38886ff0b8e184c27588a907260ea424e83a1092624a43de82c9144b08ec0fd8300925321042df86070c16156c4944997850a104404682310c361f143e589970416084443d85830b12055c3d389610f9a148428086130fa617942df82db0c161824249847d0ab615dc0fe8054932f0a14208808d0462))) (q (ReplayFast.packedGroup 6 0x1e9c30987bd09aa2b943d987ab065a26bc2d9854d14552c06282857495ff25bc57ec8470b8d2bee30d87b5074615ac3d884250f5e18743d386130f7a110c52a84a108fa23ec2828a1a95cb16f423c8419113a0cd41d18a55094115ae30e87a703f615aa515c6fd0dfe21b438784d70afe17ba2b5c56b0c261ef430e87a70c361ed43d78a2b08fa11dc23c8ae5074629942ba8577066e154c2ad836f00aa0e0c57ac02706a12b9623c87b3075e0ffc2da847708fa11b43d787ab15ca25fc2ba87b90ab61814196888506020f8c115899f0dfa270a572c7ab07fe1ebc1cd83a9074224ac02a884106de156c2b886090a6216ec3db87b9135e0c4c252832d0e2d28ae30987bd0c3a1e9c30d87b50f5e06443c682d10482263a2b5c6130f7a18743d3861b0f6a1ebc2b58ae50a0a1eaa2b5c1ff11f615ac5154ae58c361ed430e87a715ca1ce411e81430c26134c3de4ae595ea2b9457a861d046a1e9a57cc70f10ba0f1c57bc5810bdd2b96115878d0a021edc189896b09f61bfc57287b895eb184c3de861d14421e9a4c7c301131e1832365c1f10ae11976431865c88e71b2c2394af380fa022c311471789761c5c1a14af18dc22bbe42e83c695db193c35b466b8cd60822111c10d04452bae2838856814f01c40534ae98b8608a2573c5a5138d2b9611889c295c70ebc1f148618aa62182570c86d09ad074e2bb856f03a6158a56fc13903f20c0a56ec3af07920f8c56dc85d0d7d2b6625d890392060f1a56bc4990ced2b5644c89a095a72b4c29c886095a717ec2ed88608df70f9437d80bc95a30a8c4e84acf8772167a566c237115d21863d788609597049405e49a58a7617ec4d2859b09912b261c084cc864f0e041934ac7894e1392562c16d13552b0e1228218958314044904abf84f609a43c64abd82b60832480c1fd120125ae421885d12d52ade1d18356918f08f40578ab7118d2aee043826d0415294e11e8a52957308e411248ab8b8a02bc4554627814a028c3134ab7847a050c01286d906012ad623c889c9507179c16d85bf1505157e2af8608956707d415282fe956307d414f83028d4b1a9425d4aa7853e2a9a470c40111c12abe2008a5a955b036c08f80ee95571fa4198881895530ecc1e54aa785fa0c0c0f9892a8c9308141d98648954b154c2f08606954713e4550c5c3153f12bc2704a9d84d209bc3c74a9b8e621f7c4584a99882e1f924a1c2d112852a5e1848305078d2a563ff87db0e5a22c2549c2d112792a461de859e803b007406048a3846a0c0c45182fc951f13fc1924a8b8b5220b2544c5bf14f708d4168822094f3201c1b74a738fea0dba400c53b100129be2a086f6900320044ba4a6d8b6a25b2535c53b0f09297629d8768925f1d0c4974a5185460abc3ac4a4f846a085a526c2ad055e1d4a521c08d13fd28fe1e583190c45251e1538946947713ac2bb4a35814202f2511c3b1079111ae18f846a928f0c0c17e82cf03c522860508228890f0e842bb43f3890e0fca41dc345097e1c5e47a869c8e231adc43184be8e1b1b7425f470b814202fa37dc99f0cad121e058848707d91be61d983c88def1f141b746f3811a082a0c4c1890c4d1bb61d485768dcb1d4420a88288da320ec40c84070e911b363a884170fe11b2636488a10e7d1b2620284170e8d1b1e3638749082e1fa2363c41508261cfa1f7c3ef07e2170419a46c38b4e12a42cf425781c60b6412b46a385b6139e2f2825889c7138c2cb84e68c6708bc31946898532251a0a5c39502950cde1ca833686670e541994335872a0cd2197c38d060e0cba315c6890c5519ce34486728c831a2432040478d9a011a31fc6cd0c7d000637680008cdf1bec33746538df6194a34cc6fb0d311a4e38686a28c471c3431146358e1618d203ac69300e9003e349800e8ceb1a4c33a46498e221922322c6d10c891a8636886c28d3f1b44350464f8de61b92326c6f30d3d10d638b84348b171be42c546498dee162a21ac6c708691916364843480eb193c03a40478c9a011a31ac645008d18a63248046801f18d400740018c520002315c62b0001286e51b8a4e93ab0ffc4ea488f8022223a4fcc41113f122461238890942f141450d496f89da25ba4f7c22f12e123ae11d88ea917b00a445e4171802a05c2053c013014d153e1c8854e88e70e3c239431b860a0c6a010c0110041007e008801e865f005c197439d87160e72054c013015105be2d4816e8c230b6c3084973873225ca088c39702210eae1c983aa907329bc41c4487872e121a244c397091112161cb84848ac70e642b149af8f7213c43d546518b8a26ba26fc5c10662137a325c64b008d1436000850d0ca118462df85e50c21188e3118000832f065c0de47058e0a218c26046858d261a12341c7170d0524d625581509127166c270466b8b0e12f2310c02302f50576000815d0c421c2c33542d785ae088224cc717112511a60fb8934832312640c8877511a611a2451c1f90db119ee30784b7871200fa234c4b70ea60244143877d078217ac10388a30e6a19ec20882311252184c34085c70f1613ac2df86b308d20dec52748a3949a08f41808a51060512de25b877d114627bc11d8a0783f2079c17e812900a927be25b88a304760bea451c77d0bd6081c309861b0f161e0c2df8a3b1506228a429c0550d7b02ac10f44b785a2) (q (ReplayFast.packedGroup 6 0x2b7e27e88d90b2e13f4598498b8642140c4c54a07940e2b7c36c4ac789ee2b1a5a9c04b005623aa5a8c6d908ce0152503ca0705f52d3e04489c4969b0a5c41b4b4b8e1e17ba5a1c06516852d260b0817c968f07c40be49ed89de12944f64b4586220c5442b4b43805606025a0c225022e088259fc57f0b022b622c5c3e70d42162a59ec3af0112258259dc6a10db52ce62f787130d6a1b5c3524b378c12181c08d8484864f0c9c1ef4b3585c20882599c07702a60862598c2210306009c36c4b15870615da490c16d12412c461c1832896130c644474aeb85b60882549c3a70aed2a46162822094730b1417d49e985a6156c30449c993d21e924d7c399072e181a4c7c50f0ac5260e01481848c53009c0c24113822602ca0c6c5f3031a18a24b9c4770bc6182a032c17d00ca06024b4c091010e1d123b0c28704f21f42085c76106dd01a60858068920f1ef413a876e91ef07540a845498a9222b2463c5e30b7a2a42455c2710499218604889d4832f14d40cb47ab85a20bea391c3cb0b0a12ea34ac57d0b0e25a42e3456b91561e9c2b587b50e461eec30b89eb0f7a1a5420a84030e721ecc168899b112216f4304855b120d1a5645587a70e461eec2b587b50c2e27ac3de88c703f625cc3dc85b309da1eac28285c710c21ec404886950d02055c13089af0ee6150c4c748c783f61ebc11582310e720b442df84d3130604fc46348618e461eec45587a70ad61ed430b87bd13d616fc43047ab92e61ee427685b30ad61ed430b87bd0e461eec4f588ab0f4e1eac51c88f70dfe21744e487b110c321844c14a398ad61ed430b85bf0f7923de3d785c704620b444c188f70e7125ce45587a70ad61ed430b87bd0e461eec4f589198b76155c4c142278b8608920a3c24703f2079c36c8a38821b07ec11d85c3107e285c01486d90602089c086814691ef266c463c89112311c8e2b5861b0f6915ae391856a90a700a447b472391561e9c39182310e72050c11580eb040e1ebc4a3877310a610ac4b984f30f55214e0a187af10a60c0446386d892e7055c141872304621ce4210842b084e1ecc3d587b10626024458886bb0d6e227c4318b15041d231e01180d908a2027a429c7af03f2079c36c88528e4722ac3d381fb11561e9c2b58a930e462bac2e387af12e61ce422887b1081a0ffc3d588c70f6525ce45587a70ad62a4c3918aeb12e6171a575c8ab0f4e15ac3d78aea8e471c8c2b5c56b0f752bae27584f309da1eac3dc81fb145623742a88541088a0dba391caeb0e721c8c4b9c41112e52bae45587a70e12227c3d487730506055c108809112e711443d847a9848e0a9c0f6895e8e4722ac3d386ff10ba021c34a815702b61dcc15389730f621ebc39187a90f5a115422283c9079a0dbc1d983b1062e2baa34ac6ff10ba1c2444f8211041a1a542c483c90f612a4e2da85b10f661ef44f58a928ad70a1c2b54a538b86294a4bac5531215245e2ec86b90b76245c47d82d312f51a56130828312e61dca18dca130d2a0c6a4b4c847097922ae13c896911561ec404889750f72187c3da861d0f760e8c276822f0a0a247c3b98157042219f442188630dfe2434584830d07f2104455b80290e7125d64b484fd0c3e25d43da4b2f946a08a24bac61d0c321eec1d18974965b280400c817e965708fc3284b29847e02ac06b4b27847e20fa592c0d9021a035258cc23f0306036406a810d120125a64b487ab09e609e4117861f0f6a2c645848709113e084404887b108a22c862b587ba96331eac20687b1080a1ecc1dc84170e720fe430f87b5015e2c641f749698f562c844b487b11157187c3da861d08a21eea20ec41d115525a613c822f13860244189840d0e121bfc44f885d12d1072e0e581c909b12c860ab877316421ee24fec0a113f92c8e11f89b09643187430c87bb0f7a13ec2a181f114ed2c7e27d8a0c963b187c3da4b1b8b76245a4bac7af0f7a27ac2ab85bb1332181c2b7847712e92c6623c86190f792c5e1048b158b0e12fa584c5c70c3a16cc2da87bb0f722c243d94b1389ea2c32588c091161f0c4c4714b0d894e2c2e2d084c89613170430c861f0f7a27ac3da8b058aae25e257dc551095a137a57bc1fb048205f2572c551095a1382569c32b15c5271e0b489c6948f16944eb4a2d847605f2515c3a30ae9283e2d089a492f7299435c897a931f263c2bb49af84c21ebc4d78a0f0f76186c30e86130f6a1e9c3de8553148e15d2507c261133214cc2ed87bd0aee17ec30c86170b4a1e9c3da878d03ea11643b982830ead26be3d783a3074e1ed430b861f0c361ef43d387bb0bb224ac2a985330bf61634304498f8f5e0e7c1d183a706de1ed42ee86170bf61ef42c6892b0d6525fe09a893a92e7168c569422385a216fc17e82fb044625ca4aec4f5145921062d3895c8d73155c2dd8a0e8ad7187430d87b50c261ef42b588410a421e9c3d781fb04760c044c78885092e1ae2420c2d10f4d15ae30987bd0c3a1e9c30d87b50ad61ee416885bb0aae1ebc3048841074213ec4bf456b8c261ef430e87a70ad60b4411589968ad71ebc30d87b50c3a1e9c30987bd0ad61ec426a8ae50f662bec3d5832d080a26bc2d985c70dfa1bfc4cf870f14562c142368af707c52c1e311866d02e12c1630987bd0c3a1e9c581c2d10c1928ae2b587b115f61ebc30d87b50c3a) (ReplayFast.packedGroup 6 0x176413c82630eca1ecc16d86890dc9133e19184ce8fc7129c2cf46e5853a096a344c11304510e4e2d880b5135a1b942da882115ce08ec0f387f10726205c04684fb03f605f43f18153105e13cc34443938b6220a41c98a138c3620d21c9c5b113d616c42da8821135a2b9c0f3823b016a1b9441484fb03f6060c50980190056018c1c9830305521dba573c5b115bf276c4144aa788b611245ad4a6f82c62b0252ac09b07bd294e20f84a086470c8c1b74a138b46098422f825d0bf611245094a098b460ee45044a4f8956167a523c55712f129161d1855709f215ba506c4f9141924e613d82630f7624e42cf46a7913e1a9a51bc53314dd28d644a860b0c12120c50ac55b00a90e4e2be83928447088c4854a138ede2d6c14185390f15103e44c840e941f208c4e68824940f203c22c8762940720a422c876e881f103c2f849fb8bc229e24d7c45b0ded22062ab84e28a3b05ac2538880809b14740a8403b809a00ea0f3c04d03cd269602689a4935301345c04877809a21da034c04d00d1051e026814692f701345a8495f809a281a086c04d02192546026897a928f013458c4917809a245a495c04d154d246e0268a0e9203013452948fb809a2402451c04d11452366026894683c701340f1436f809a0dba36cc04d0db122560268a4485bf013416f488d809a24aa442c04d14a9202e026888c88d301342344807809a23ea318c04d0c61200e02688948ffb013444242c9809a0b2202ac04d00a904ae026812a81ff1e2c142883481d303fc21e80e88ff324943e882850ee91d863b0876d04f61d623faca0310691ebe20787af0de51f8e0b189a88f8b13f41988a148e8713dc3a1470589fa1c123d7c8990be11e5e114877d8cbe28d23a1c16316851c1625788d88d4f0984104465386560d12054c653015118e640a876d08ba112c53c461188be112422d810a8be30c4c31c4399865a0f8a1cbc22115be087a1cac09513f50e4e09286a681cb05b4560404d809a039440383950b7e18420b2c165046e246a1b5c02b02f50136026839307321f141b4c1fb0ae50d8e03b815304250b962d589d6853305a410942578b4a0a8c04e8a4e84a70b1417e421b881a0c4c38285c6836723d44e6404d809a0da42a18b7301cb0e5c1cc861d0c261f14581880a80a702645b4404d8efa01341b583630a9606cc40340518a0205b457b404d809a0da41b5880101ca094c3d7821b0f8a099412b88030a42014c02882990be225443cb82010c220b94110822b04122e1c33e46118bb226ba2f8c15302ae2b9c3cb42998b7e0e52129c21b0f8a17c41ca85bf135d086e12b88030a420e4c1cc88bb03f613ac2fc87af094a094c4f58a470f2e08040ab826b097a1b7444f8209045608c43a1895f0435094e3d78253148e1e5a129c4a5073208040ab826b097a1b7444f8209045608c43a1890b12be202c10dc6170ff9039610d80e50f8a177c162825884370a443e280e5872e0e643088394809b0da4029836b07260d8c1cc804d0a8620040d085df029a095c40180e511761f1412984ed0c320a6430f880b0ffa26bc4bc858d0ff2114422c87f50216275403b809104361e5a129c3970732094c3f140e5872e0e64072829104a61f143f1c60d072b186440540e58a0a1f8c27585df073203943e286190c3e202c3fe89af12f21fe420284510fea0ebc5b040e58bbe0da402883970732039440586170ffa1164073899c853308ac11787970b4a2d32026c36b06c6201c026854b036706cc30e87c4836714040fd8a36809b0654403805306d606840a681b3036a187402687c484af13ec1ca404d8476201c026817b02fa141401583030286186c3fe40e58596183201dc299032a00ec12b80e4908f2044046874a8d130c4c316463b83221f1a286ca130c75029e04980830a1a029a0ddc8471219039623481ba8077039401d803706de179c344425d870e17ea072c29901ca17a412e46f9811a0f2203ec07d0df1139e16584e6971b0eb41e44b8b8bca27a21bec57506fa15c25c4c33507ed2e1e431896e94c713d45314b8586261034391490f921e1c225c1c5530c191bbe02386ee833b0b1c0ce825897030c0c17e81ff12552dfe2958313167127c642e89f0951f13442658381151d2df629884ca96f717a4072825a8cab14cc2fd464b8c9619540544b79968208840a881d505c92dde29e853114f128762578a1c96eb156c2b84b738a8a14d453c4b71848e008c0684b6f8476288255dc2311575290e1168a42872b0e541cc84e296db0c1442b4b1989f62c6206ac5b901a92d161828b448c4f004c31341e78476079a5b5c23b1521281e11d8a0686370c1418d4b698b4e086254dc80915350fce2e283f29577080455d498b8b4e262a4e6c4ef13992cd62df8b3492f316f44bc49cb8b8a272a560c5a1158111ae29e846a94db0ffc5364afb89f22bea589c53b162529ae2a18a6a96cf1df41b74b65907a13224d2c2a313492d8e21b848896c30c4c2ca858d0bf6148448189cc879712941d7832d07fa0c4c26d8aed079503561fe832d075e12942778313097e1b4c36d899f0d3e21f41f383450796028400c807701a92d7e29c85fa96bb0c540ad84be96b7202c1b74b59894a13bc25e4b578b2e16342654ac78b862b1a5aac31307952cc62e2822495bf171408941e78b862b7c0fc81e716a1)))) (q (q (ReplayFast.packedGroup 6 0x5aa007c085001d0f0e20483c2920713bc4814a5b8b862e8210dc4f304351f8e2d387e287f70fec52d47f58b7e1fd22f8c2e7175915262d08548802300442f8400f862a003a55ec5ab15792b5e1c98ad6974308ec5d04a358b722f2a2d7c5c30b5d1f8e2e187e2934b16fc51a47058b861c124d1c3931345051e2e18146912716f444943cb8b720f2a14dc5a11349066614d819897f716e45fd49218b4224825e1c027178521662d0885893db16e44f64bad81d62eb2372c5df0dc9147627a851c96e304fc5b84549854e15224a6c5a912992afe1738abe89a3168426849238b7a248a31cc5bf0c710fd62dd83f4927316ec49c49898b86262214cc29f05310e56121839496e7150c5b94b778a762dda0b5c4a702d5020e0418c0f8406082a606c0b100a9302e0918089017907860f08054937b0ebc4de86b114230cb44cf8a1104491c362ed85dd02150c2e222836e860b0c1418584ba803715d42bb85330ac5003e01881590036003c3864c098a0a3022314c50511f618a402a4c0991f605f2603c16d17f1301628280290301300e2d085010a7618c426448cb885600a44654c018b2e147a5ffc4ab1581232e28288ca951b10845464bfd860e0c2c26b4bfb875e0ff41cc4bf98c622b021e5c4ef07952fde1d783ff079125360b3894c8c9708cc3a740138026192a5fac53f0aed2fce11b86de97e30e2443c4bb996822ee25f7c0eb01392fb60eb85628d5f0abc41b46418c821aba5f5c461089a1bda5f4c2310e7527164e28b12971b2e342cf41998a7206640de4be7862e0f325f2c53306dd27c642189f08be3162410185f10043188c31e802097c714cc5ad44d1895213425f0c4f30a112c0e1308836957b08640b68b02924313ec253892093cb13b44f2492781260c64493809315792aa60418aa88ca7060427280190ca52f7e48687ce97bb1e24134877297b711241914bd98a6629ca5ebc44915cd06ee4e1831303752f56189890c97a703544174bd182ae08425e7c6170f952f3611f88fb015608925dbc7b500761e0a492c03b124924165db890486a700a4190850306a52f2e53683e9065a1f925e1c50517852f2611f88f3805223ca5e3c53b0bf52b5e1008ad6978b12a428f4bc3874e0d524d7c449135d110622083be975b099c5d64bc1864213fc1a6431b86ea0c6a5dfc5df0b46167a56fcbbb15bd2ef60af846902f52eee30b86190f952ee647d817a826716ac4334127824e04ca5dbc0ab00522ed628288fb03052cc60578b30957302bc2e28904920712941898903097d22ce2d588b2818f031c55c4ad795ae25c25d9c46106dd2ec612e8533089a0dba5cac5df17290706421885d03812ebe196875c90b314ec42c4bad96c21e32237c46f14d9296e0488a5a96d315ac3db49c587022da2492c9250f4609fc3b8492d925a1e34132877087870c4c47a885d0786271255fcabf153a1e8a5b4c32516252c8e2ef85fa819b08fc2e182251682033244cc89904212c0e2d583268b5f08dc257816116f10e4e58185b30b5e2c641c98b230e992c0e5818b68868b0d1402e801e97472e8c3054bab8f92187c40c4ba982ae1e0a467c2a7119d2e9e30e861f104d2e962f085e306dd2da62d885b510420e4c5b48750923b0e9c53240e98156247201bc03701d10fd62f083f49747120c02a4ba1828e060a5cfc0230db12e7601180d6973704fc0968054973313ec36549238bc611fc303416b8b4205ac4914b9780460152099c13300a92e5614d85fa9727111c53c4b69815e2da2066c0cd172323ec41f4b69847e16bc1124905847e08920f7c1ef12092c162b78a3380da15c2494c055112a119a3fac89513c51ebe36183228d1311b4306457d912a08821c9c2310d1228cc2da8689072616c405a85af135a20842be881708320ee427d8ae50f5e113c23a8b5a8f5f079c27d8b530ffa08ec1f780b1100e20fc0158067094115f62d88689047616bc4d68a910f7a02d42da882103ce24a43fa882f0fe215ec2be87ae92530984136895f0edd1fd611d81e70e851a2634489290b662c143fa8812960b24a41c989ad163211e42d78419077222741f88335016214141d188fb0886286a54cc61d106129562298a54943b176430348938aae224a504c4111531224e27d8892829713a40a584e092532c0c4944893912625e2440c4fb110124a649485b10fa6254630e883492530e4c2d789290bb22c142f589509273157425684e8925316c44f585b10b6a208434485af1412205c3fac08d082224a2344c5b10d1226b458c83930b5e24e42d987cf04c62da43dc4689872616c405a85af143a1fd449c8689153a2da616d893c953b081c5b48a9d04f61e9a5b4cb690fa11a262da87c904f61a2250ec3930b6202d42d785eb143a24e4582868896c32d8413c82630ead28763e9827704c61e2c50e87bc971f17641114b878c3e1f3a5c0c61f0f8d24e6103859b0b1e16742ec85e512721f4454e87a696d3098c3dd4b618f4e09b43ac46898b6a1a243e44b518552257a268c53709a12c662d985b510390e4e58c8393146716bc5194b4d89ee129c4c34b198b660e4c58c8b030f9d2c662d98b190c3e209258cc393160713ec2ab8aa092a313ec2ab85b5103e176458d84e30d720b8419988fb12a11a262da85af0d12207a573c45b06dd18e616d82288c230f0430886388d13) (q (ReplayFast.packedGroup 6 0x1044340834a86a30d4461983510eaa213622c812a86a30d4442689298c3e1d9a400c5331001213609582af0c32108c3b2cbb10bf50d46095845906961bfc47a83c1109a01dc3b2875d0b7e25cc1d18237180e141410c87691332054c4988929148a15dc19b817306a124a6290854112de042c3b584770aae28723b2c5bf08b210443b283af06961bfc42e8c070ed20c4c1e3476592e61d92426c5bf10ba104430c8459084621344d989290eb925ce23c8aa5132924a611b892917ee1d92494c5050746259449481fd183121363b48631171904ae426861d0eda2e9c3d1808d072625cc379867f108621f437f84110b8e13ac4fe87ef07462594095894f17ee207a4fec5bf138613cc4188b4d105925ce10084dd0f760b6c4b949c98902182a4a7c3a308f2294a426c61d0b7e02d43b6884d129d05de0bb806e93732bcc51f494f903e16fc5d3847905d3115c174844713f521361f08acc85d3111c174479788da18141f2899f0dfa171c37ac4eb10990bae282884c85d3181c2a9845706dd0af617486190c3a0bac41a82bd0b1a169437a42bf8402281215ec2bf0802186430e82eb106a0aec11982bd0f4a253c4dc85210a8614ec3c5882f02ae268433f867d0cbe218c605896f0f2d26e61758619057e0af43d2894f0466023420083af0c3a20d415d886103821be450284eb0cb21aec1008c0b113e1ef405089a1172a08a40a9878b16ae26e24a7c2eb0c32187441a861f14050af617586190c3a20d44a789c9052e1ef415e8233057e100404481230c320bac3ef8809155e1aec31b86691816030407a800300b2189a4e4c6190c3a0bac41a84230bf6097430f882912db11145f1494f85d6186430e88350d5e1dba15fc2eb0c32208430e883508460aec15f85a50f4a253c17586190c3a20d42d285c50deb187c17586190f4a023420882e713921bd24aac45910691e5e41980a115d10afe17586190c3a20d421182bb057e1e943cb894f84c209dc131878b12aa1ef23cbc61f0c320bac20882bf0f4a023417389c91042171437ac61d106a0aec50181c10cb2228460542bf8c320bac15f86f48027022431b801301810afe11982eb0c32187441a82bf0bf2253a15fc41105d6186430e883508b21dbc04482bb08461e5c3de826702460afc15e88090bf60ab422a84450f162d6c28389fd0182004c4b686bb146127f632c866510ba03d45118033005e2a6a4b6c41101120bac30c88211012006400986bb0e120f342e3830d068213ac3f8841f156d004e04481230c6e19a460580ef01ea01640094797852e09742fd844514fa2d6a2a3c55317650e0622c82b286770e042a38b0c85d70bac4b6879706760aec30c8423045a02341d78393080230e24efc6951345276661480bc92db1044175896d0c321e5c21182bb05ce16fc5d5496d8c3e0aec30c8797084624f419d896d132f09e413b8263176e1d9a4b6c2bb0b7a0cec046822d165e070432c479786760234116861d057610444b6859509ba290c33f82eb0f2d25b630e8411067602341168393057616fc61a876d12da048c1d78c3692db2e9c30e881f057624f232bc93d174d0cee19d822b0576265a19dc9d9067627f432b46fb8c121acc4ef4657857618642df85b5084610041d7860b08da195c4b682eb133e1bec37e80890695277e12e89df0bf527f615d86190b7e108c61849df8a1e0dba19dc9d90c3a1e8c2df84010c3a0aec19d858f0b5220b432b85b50c161824236855713be25b232bc5bf13f90cee30e85bf0b6a100461d859b0bc6178453c8bf30eda02244fe8c0b0cae196432f899f10ba1c1c51788e10b8e0cac19d87ef08d620b450684ed10612fce61d861d174e17842f18bf2987718742da8401075e0aec61a876d0246022461cc5bf186f182c23688a10df530d630e82bb174e25ce2df860912e6154c5f9c45714f1277e418899f09da277a4ecc2bb13b22fcc30c85bf08460b9c5d5c6090aa62eac4b9845506dd2fce4ec8bf305761864211893d186530c623086090d6630c24ecc61d0f46187440f82bb0b7a2762619c61f0f3930c62a9836e89bb17642f287ba89b30e3c617433f89ba136419f832e971311a42b948a988f216542ce88a9171130be1c68ae30fed30b6305860908fa2852615c229016a02ca45ac60b087f10fc45a4c29814218e2613c5a9112d309601d876e984716fc566416b8b9e05aa610c76f0ece1dac5238764958b16a45624b0988b21d5a0d4c05b03522c2260fc533021530760b08bdd846e3022581c237160525165ee827f1289121e243885a98370c9460146a982c62df218fc31f0d5130163f28161180930662228a1a982f028411341a9939a06a45ea4c1584721942609cae10df9210627f8840911f1b0c05e82f3014a016c0ef888e97e70aec5f9431d863a0dba608c4a914dd01ce03d807301792ffe0b68bfe881f0ebc2078a4292b308dc4ac49e78bb62f5a361c9e704211aa629e84cc8bcf179c36146358c6a1aa41ce44c98a7a13222f4c5e90b3d2df62548b7c972f02ac5cb4c05847e3012478c02911e11436286801e979700a41934bad82c23022378c4f109da1faa00bc017002a136a339c6730de1004e081807300251abe11b86ae974308dc5404227846e089a5b0c41f06690dde1e6837701e919162d085a50f3d13de5b0875482d70ec4322408589ee) (ReplayFast.packedGroup 6 0x441d7808b011a10440d382db057e1eea0d3c0130b1e02a4024812b0b1a30aa008c08b0726187c09588190822004c2c780a90c3a207c2d0881b0022171c27684f3103a1f9c2ab82ea802304ac009861d103e168440d808b0c3e20642c780a900ae1f6404684110e121bfc44f863710ba1bcc4d08a4302b61ecc008870b0c71022e30f801301161e742d28ba6811707240d483af0822004c30e808b016e077c04481cb034e1e8a174ca0d133e2b4a0e5c58d0b1e155c30486070b6a072a0efc58d0b1e155c303846d0b6a16440ef80a90dea171c37e86ff133e21745718b0f065628343c941df8b1a163c2ab86070c1216d41d781cb8152305c3cb40b7906216943d0408b839206a400981df0112022c2d281a68117022c04480130b6a0ebc20884ed094a171c37e818d0256267c26c87090d2221b430e858f0b1a0af43ee876d0152015c1748797016e072a0efc1a90b6a10440e484ed13a5072e17981cb0c4d0726009861d038d06a609580130c3a06a20e3c64515161e8a0d4c79b0b4a207a0c6c58f0b1a182c236858d133e22841f24149816a2b3201acaed006904ae30e80130b22104409581490726187c41385a1104606342ab8b1b05b62c7452188430dfe171c27584f309be1fa20c6c1490726187c09580130c3a209c2d08823011a104441284ed0e0505260958149186504ae208861d02920f84009858f0b1a18641e0848b08f2291c4bc860b031a15342ad81170142015402b81a9025612cc2d682db038e1ee4521867f0cbe302c22c8c20838f02341c9841109da171c37e87090dfe21b444f863710ba2ff437989a1017e056c008412b88f2163c523818d014216343058aa508220b6c0e385a102561edc605889b1485071e046841110621eec521867f1086197c37f80bd138604744b941a988221e8c3d085a10b661e7c27685c70e1218dc60581a788b21d520c6c5930b1a071a0a4c0130b4a18742d4882d0b26163c2c68ba7082211e45238979154a20c42a685b3094a13b42e386fd0e1221b431b84d706560fdc0508c0b0eda115c5c9412b8ed2115c223836e81db229c2e3403581122aba009c233002500b61d38980802704ac0098ba7082200d4346868f0c3e210c32d8c0b014200b458d82db0f6a290c113879c806b04ac00984110c322e9c211812301d60af41e082f303ba16fc0168b1b0aae00d4303402d82562e9c044802d0d1a1a3c30f885d0e0220942d985c709d613b441180a502da07043ce402d82562e9c0448123057a0bcc30f87fb104a16cc01685210a8614ec3c1882303be13b42e387090dfe18dc334885d11ea302c060896f0e46069c0d4810301d900b62d987fb03ba16fc30c812b174e108c17380eb016a05240448123005a0b6c44a87b503921bfc42e8bf7031907262d989c30b8e1fa42758a92805b0f0401686b3103211944ea837b1475029629d883d0999016e27585c6806b181421b8a8708c900b62de86090c161acc2ad848308ca01541bd83890aee01bc27580190cc2171a009c6190026108c2df8455005a00d42ab860708ee0dbc29984ad148a0ccc27440358256004c30c8423005a11542088123057a2c6405483a90c860c2a016c4550b7e11e4552830a802704ac30e802d0b3617242f185e109ba29e40098035109a20c201ac61d103e1f74402872f011200d4416846b0fde13c44ea40358b6a0ebc208808902460af425284ed0b8e1bf438486ff10da1a4431b885d0c920bcc60580c11372016c0e580a50c8d004e30e85e30bc229e4426861d0bc6178453c84dd006a0e1c30e883107c21f74402872f002500d623c8895115218342ad8c0c805b04ac30e8411011200d440f85b5015201241d488fb005a247453187ef105a13cc46a8b0e805b04ac091861d006a207c054804911f60ea40448831066e2fdc4ea86bb09e219a43f780f5004e2f0c016849b00dd02a62df8895185900d6095861d0fba201439784110b7e022409182bd07c211e449e8979148e269455282db0a9a20c43dd803514f2004c2b280a90e121bfc348885d05e606361e4858913ea0632054c831078202a426188c6831b048c15e818c8153270c3f7841f004e2ada009c5b30822022409182bd039202a42bf801313e907262d984110112048c15e85870b120f24009c6b10d7621b4348801305e6072c0ee84eb0dd902a6208808902460af4054868b05e61a34332885d06ed00d61c383710c3a20c42d9805707c21f74402872f0822022409182bd006a02a42bf85d50bae27d42f986b10d761a6443686910c6e004c17980c103920cfa01ac61d0fba201439784110112048c15e80348153015c208808902460af434580a905e51a2e2088123057a077437684eb0b8e063637e818d0e11071e49483f6831b1a0c00981c7049500d62c483c90d761a4431b866900260bcc06080f503be000c01a40a98d161a3434786830cca196c1258aad181621741e4807d076202a40c646438aa614cc4cc857309d607742e3864305e5223e18c888e92e7253c3f7492996c20fc2426c3a10aae13ec1c3856e8987130c588412b846604aa37dc07710cd04ae426812b12510d462df829d05b61bea095c84d0b7e0d4404683930c3204ac211841108c21134340897306de151c552860905c612124b9c44d08c2171c1b78be509d626942a38a33133121364268351011a))) (q (ReplayFast.packedGroup 6 0x1f3c330881300221d3411c862d0ccb1fd40248023177919863e78a99170e196e22888248c5b18b43e746578b4a192611c89108c8b1fd4011823903fa21c2321c23f0c421fd231cc3ff081a186440e87ed129e20ca1cbc23b072d18b630c883289fb23d438789b680f701ec6074181805213f40c0447f877a0fb44c8847f15bd189e1c283288c4b0bdc10e80d283130c0c17d813f0591036e2e9824d12ce036c06e81888be70dec1d545f18db20c020b3c167151d05e60bc834c8bcf1534570455f8bc2157a2e4c3930b6a1e6a2d6c27717a1147e258851502a113de299844906dd137e3ac853317d513763888b0e8993219410744c3874e15d225cc5c1159d067e0cf851e896b0a4459144ad8402055c1358208893716fc1108a171129120e5dd89ea88bb023404387c708be1d62225c8430dfe103e20a85c681f705843c781630f9a053c0a6815f08ba112c130839300ee054c07d848b0906084442186ff0936025c39d8617082a103c3e9449b89161e3c1c982b905662b7c20784030f920ee42de8bbe881f103c2e344838f1e08c439d809715be0acc2f286390b7e0b6c4d340fb82c2057c22587cb01f6025c22882b881f703ec04d446b882e299a22ec5a70f9a168c2c8844b02c21e3c03b815f0572025c39d823108d61f440a9815f0eea1fe429582110cfa218c4b7845c88970f74225446b88121f4a225c4830fa6112c11581610f1e058c3e6839300ee054c39287c317d2025c3ac815f029a053c3ba85bf0fea0bcc3518283044a285c3e787a7014202bc3e082010f92083c202832d0cee19f44cf886307ce25bc17483b7076a14945a2444b82c21e3c0b187cd00ee054c23584830fa6057c3ba814f0136117c3fc82110cfa218c225440f89d613b420787ce890710242288bce88d705843c781630f9a01dc0a980970eb2057c0a787750506084433e886308961f4c56f84510811112e2fe844b08bb0bcc3e7444b92de148429587d113d617ea207c5bb130d102630987d087870d941b6854a86ef10142e343718da619dc10883c5162d0cfe2798231082e268a183c50117e908a62df82290442028411583e9147a171a179c5bf09f6261a175c393081213cc2e383c30dfd0ba65ef87cc857b14040c2428183f6134c59a87fc84ff16d419684f109b509f611a822081db10142d980ed13d9072622e83b90bce0722134c3910dde153a133c30706120f9a113c4790b7a2a9443b41f78022078630e881483bf14f42bb41dd8b7e2baa032c06503c205f20a4c5bf0291072e19184c88393112c1b7408b8a56055c5ac405b88322ad2008c61900b6004404587a504f209dc131876f0f1600ec3de41a782b61892045c05b0022186404587bd04d2099c41a894b0edd022e02d80110c32022c3b7828104fa20d40b2878a8117186402d808b129620d2045c61900b6004413f803b0f15016e00882e70392016c0d385f109ed016e04581c900b6004422c81ca8117186402d801104c2108c04541cb8c3e1ed4131879c8393186402d8423002209840e482db04b616fc45a41c98022098416d8b7b0b7e186402d84230a8e18220d3c05b12a60042045c5a50ec9016e008805b0bca251455f858f04c2271a02dc01100b6022c0d387bb04ce1db20d3c28104d21d5a045c01105ce016c3b0808b0eda09f43c487a305b6252405a82371266195c089408b80220984140827f14fe1d4a02dc01100b6251430e8ba7015207dc1d4845714be2e4a02dc011124a016c2c6823715d5016e008892516060042009c8fb0ae5004611986190022004c02d85a50f4a0e4c30f88290b4220bc09587f107460af4045876f0246023420888090a0a247c3c58157134219fc42788430cbe21f434786ff0b8e13b441987c5034d04ae1c9841109e60c4c2e3896b0dfd022e22c882880b7004430c89508027004430c812b0ede048c02d87a50726187c414808d0c3a20d42088809057a022c41780130fe20e8c282891f0f16055c4d0867f109e210c32f887d0d1e1bfc2e384ed10661c140d3c821111e2382045c455011a0f045fc8c1b02a62b54045412b8022186430f88290c3a2552045c53b0c6213fc5b2405b8c32004430e88350846104415e80b50c3e20a46038459105e1dbc091808901160e8c282812b031a0774179868f0cb61c0460580a1044e20cc4d6805a831b17e42bb412b88aa25b42fd408b846e1fc42798313002618b44d6815309f62d0a02dc4ed0b8d004e27985c70dfe21744d940118466004404583930c3e081c20880130b1e16342c883c100b612cc2d6812b031a20942ab8b1b0c0e0b6c2368b1d1486103c33b82e90fd1063609580130116016c00883af0726104427685c70dfa1c240c6889f05b6290c58e412b80b600441d7808b07260234208812b148619fc421887d0dfe238c2e384b5097227d456b412b8026022c02d81a705b6081c1e084b3025616b20d4c54117c904ae2b58b0880b7187430f801300b6208c2d0882680b718740458393040e1044009858f0b1a0f0409581a90b42069c41582db112a155c3db83a90c0e290c23b884310021bfc02d856e8353163c2c685ad106202a427a85570752181c2b7847716ed04ae008808b011a0e4c208812b0026163c26a83370352168405483a9034e0b6c3db8a430cfe210c43e86ff11c6171c4e1830d09d62bd43f541a98c3a) (q (ReplayFast.packedGroup 6 0x194c0544855924202a2066c0cd015116be2d780a8828f051c054485189aa283a426c91d015120fe5cc80a88a3b14740544833972202a21fac3f5015120c652280a8905724e405447e38fc602a2412c8930151207648c80a89027262405447fd94b602a20a5c14b01511d0e3a180a883cf079c054410d821a02a20e9c4d503a51fee4a380a88ff32bec05447ed95ca02a23e7cb1b01511e8658980a88d731ae40544787922e02a23b5c95d01511d3648080a88e472aac054470594ee02a2346caa30151196e55080a88c07299405445c3941602a2198c331015115662ac80a88ac31584054455d8aba02a22a8c551015112be25780a88b7716ec05445c18b8202a227dc4fb0151158e2e180a889f313e405444e989d202a2271c4e30151138627080a889cb139405445578aae02a2253c4a701510cde26a833689eb13542b1433589aa0cd221fc83f01510c2e27a80a8858f169442a42638b4a214205bc1fb0a0215da054c2630f9e02dc382882501521e1c16387a910610b1e30187fb102502a6301881301521fec41840a981521e84163860310260244185876a858f02a43d0874d1056055c3828825016e098c3e78143058e2074301881307fe196c41882850a56184c419843f13be08ac140465b8e0a20943a6882b016e0b1c19b868d103a180c40980a90f42055c13187cf08b22fdc4ea876b0d7608ac141889f041e07ec39146038c061c1441282630f9e20c430988330ff2110c227865a858f1c1441282c71026180c3f642c7816e1c14412842104c61f3c0a182c70ffa12841d1833515191ff63828825016e098c3e7814308f6201c49b42c78ff620c405b8705104a10840d182630f9e050c163847b100e1ff41d484590cf51ff613186d90f9d0b1e3828825016e098c3e782c70db11fee13180a903221e823f6c8310c26089c419474d84c61f3c05b82470e991f6640382f50d791ee60f683028e9b098c34c87ce8d9707ec4da4639942a15c221fc0b70e0a2094279868d0fda253c19b438185b61794305843f04b50b1e0a0897684c72a6430c883304c61c144128a83058d0c2e38284591049098e18586190e0a209413187ed08a2204c4f5883301521e843dc874d0d960e0441584ad10861bfc1c986390746171c2758455088a26641b7426381521e843dc874d0d960e04415815704c60804382882509e6268c206845110250e062d083810c3227aa1c0c7b90e9a1b2c0d180a905ce1c141c0882486171c1441285330a820c2a1c0c3810bf51d36054822f0f411b2e30c88330e0a20943c380a90f4211643b58451102602444ff88430dfe02a438288250bb2150c22888130f420e4c31c85c709d61b2c2a981f10aee0e8418546cb89d61b2a0f2c1e516e918e605b8705104a18e41ff8803103a18c62ad8978816f18c440980b70c0620c205bc0b70c3a1f3a348c1d90ac5196e4ba836e8c631d3400887cf016f08ec05b41eb850e070205bc1eb0f9e02dc54c41eb8e0a20940f580b7816e180e382865a83d71fec41840b7902602dc0b181ea890f168429d863111ba121a0f5c0b70e9a00443e781fb0a0205f205bc74d00221f3c05487a10fb220ac05b812b0fda1ff43c381eb02a607b4282817c83d71d3400887cf0ffa1e1c0f68691106202a43d0882b0fb202dc09587ed03d61c1441289a10cfe0e8c282865f0c0615d23fec691106202a43d0874d10561f6405b812b0fda07ac00887cf08221c14412852b02ae277c4d084eb0cfe07ec32f8a2b0c07219430983010c0620ca348c0a90f421d3441587d9016e04ac3f681eb0b2a163400887cf08221c1441283930d221e1c0ab89a10cfe210c32f86ff0b8e13ac0fd83a314562194180860303b2006a348c705104a10a4163c455061502de3a68011016e1f3a0f5c74d00221f3c42680b784c21c1441280a90f4207ec0f58303016e1ff43b582c70d212136415874d00221f3c3ec80a90f4204ac42687ec90cb04743fe89f90032258a426c1fb0e0a209414086f5107b1b64110472381521e8410087228ff7184c14088328ff31c14412844f17491f663a680a904621e823e2c5bf0bb20b44305479787aa0f6c06c4429854e2d7a065cb9b019623fa1a9c42906a515f62df823f004615f2372c029048e06120f9c30305fa07cc1644397858a0e5c4ce40e38592015407186e48ecb091c0c447618b7a22345d14695855225fa19fc23109e61a5419f47238dda1ee2388c20102ae0cfa382c61f0f9e08ec30b8a2110651bd61d3804b0a0a1bd2380c23b0df7285c36c46f58aea263c01646ef8db2008c4ad46ed852228e2351c0230be11a660fd850113691a4613687b884a30804128411585b617942df829d0dca182c5bd8b2b02291a3e16d8b2a8d1b13cc46587ec822b0454242468b874610945e04661910a253a05bc13d060502a633080a9046a20c41518207016e20da330c0a9046a184c30d8833050220920f5c2fb05fa07ac3fe404d896201342cf462d846a219a054c7cf040e02a430e80b6815318b45c388250cc2176422a80a907520124222836f0a66154c00946618f9e198440980110e9a08e4345809510cd1a2e3e78661102600443a682390c5a16fc34585e505b624cc60a80a1103a2c641ff83af0d1a1bec5fb468d8d62267c1f2846d0c151a2e346868b05691a363e7866110260044474874c8d17) (ReplayFast.packedGroup 6 0x39c3e580a5006e1e7407387cb0e9200444078c23104e176401b879d0b4a0ee42de859f09622f5a073c827006e255c3ce4037904e00dc22480e6828f13ec3fe410d911a272402a40e7821a00dc41381470e9208c43e583930476039c40c86d116a21d9c043819b0cfe210c32f86ff0b8e07ec12c88d5030101a611d806883371d240f387ca81cf08ec3a4819b0e12227c1a880eb15761ed42ef8291058a267423380e683cf08ec0fd8b510dda1d9c55d87b483370ee411d874904620e4c0fd8b510dda1d9c3da8087157619dc33f886d0cbe066c1fc86c717ae079c28285db0a66262c1e9802d0ae2208c4d2854d094a0fcc19584d68337171c12c84f1030313b43f488231002086a0a3c47f021a209c01b87830f960e4c0c0819b06de0c8c18e8383070a0de441181570fd213cc1868147094a243455c86d3103221b419684d70a9a0da20a3c1470e9a04fc307419b8f9608740c087cb07b60f541e885470bb6091c2d185fb06a62f2c17c879703362e6a1a9c3d107aa0f6c55c8337048e12a41a9859f0c4a266c2f983ce85f30f441ea83db048e2f2c3cb8b9b05ee0be42aa81da8a8f091c2d185370a1e14542fc8bcb12822c945cd8807059a076a1e7c99b03f622441e7857283031f2c4f3818087a713c427687e91316208a10ec4fb04390f3e2aa8054843b07ec29985510ae1060612383d3019608740c08300843b0f641e78bd70b461b645b8821d116d0f4e1e78bd7048e168c1ef84b10b3e0f4c16686d9043a2e6c5ce43d3848e087c05580c3100e0c021e7c2470b320f3c1e9854701b2008c36c89e28a8f16645cd82cd13c5120e5cd80d688ff04343e58827033200da1e2c4af0ac6167a0ccc2a70b46150c4f385fa821b00dc413810d03320d4622f87668333066417385a3040e03ac1a882b3014a176432a8bd686a303ac5eb82e715be06642ef85a3040e14cc2a985fb10be242210dc98b17ad06660f8821b17ae057c0cc421b88be1d9c0f88543045e0e4c3da80a50bb211245eb85530ae2140428288230fd20cd410d841d0e920b7e55d884508d5086e2df8b36833f17642dd8900822b0cc4409410d895e0bcc052c619105100de413810d0f96120c01b80a5022a067c41c8521101e0e4c30c8829045e150c29d878310461c8c0ab87b513be086c27687e90f9e1ae416f88fb1099067e290880f0c3220a40088749045e067c105867d10c6150c3c1853b0a822f94411892302ae25bc2ab4115821a265c3e540a5901e1f2c30c8829045e120c05285fb0b1a1684480882309da275440c8997101e0e4c3e586191052240441184a509da00443a4822f033e082c33b884310da1bfc4e185c70fd20fe401485050e16153426b832b11c90296241880f07261f2c30c8829045e09842df890100221d2405283f9107229d40cf850504161c2c33b854d10da045441184ed094a135c195847f1492151c232411582c612ac42c40a587261f2c30c8829120200443a4822f0d02171c27584ed1046045440c819f041619fc43e81630149067e100868f0f6904565fb86bb113e084411f87f502a621a201bc80f021a1f2c30c882900221d24413848300ee02443b38351022a0ac42fd8591089a11841b7819f006d045640780910ece0e4c3e58619105200443a4822f09061e0c2fa858d0b42208c0ab890109da045433e884310c61bfc48683c50b8d04560ab89ef022a1ed2480c55709f61c2a2fac783101e02443b385f5104611842268c1106dd17d640780910ece120c2fd829d0f6a0e4c3e5861910521184226836f045e055c256867d1086218c37f85470bea171c41c8a75078a24343fc45f589d613b42dd870a86a3203c0488767021a1f2c30c8829104e120c29d882312021ed42fa835092031c8c2a187828e47148440783930c3220a41178157095a086c33b867d0fd2267c431896f09f216ec2a085570c0e11b4271853306de248c195872310722b8a0cfc553033d1c2e3048b0511291bbe4f886fe821b0434118880f082202341c9882703f62d4411d87670dda1ed455d867f1086197c37f88cb09d6096427689b5104509662b1843f044a006438540698bbe0a441628259133a250451c81cf00d104364138749048e203c0fd8695144e0434377899b11220c0443b821f00aa032c05780c9103223ac0bd85010a0a054c41180d50fd11bbe12381fb12421d943da82010d2a1d9c04886d90046224c37a87e90dde140441184a506262402490c91105f60b345cd476585221d92086c24709d604343f484f10ffb1ff448ecb9f10ed04360fd82470052043447586f5173617c248cc28317a1245e11e84d2922308f44a041818d7a201a093c23f030100de11f8b350fea049c0248036920309841538ba90991238e19685b9145e2cec4e648e1913e12b20fcc1f90c1d235620289c081b709c406d48cb8822171a388c26b0e21231e20d83ec8d13021c56543a78a0a0e9c57a44e589f6158c27242298d1208a245ac55b05a61832454c091050e1a44107867f109e21f438988a793ea17ba348c5830b12258226ac4d50d211bd626a86f4913713545f640a9963e02a225cc4b9015106060c080a885e70bcc05442e989aa0ba2440c88101510cee19d80a891272c9c054401b89aa006a447ca9f015122165d080a890ef2a040544871958e02a2042c085015121964e280a88ca7))))) (q (q (q (ReplayFast.packedGroup 6 0x253c3f983ff0fed06661c981b50ffe13b408686e30e320e3c1c88199045608c43a081fb144e202416f86170eca00dc3d681430ba60c0415d85fe83330e4c0da87ff09da043443686fd0b8e07fc16f8617006e0a043bd81990fe610443d48740850306d43ff84ed0726043443686fd0b8e1b8447a86e9113e055c256896f0f5a148422c84b50ebe168c14183710fe507fe40481ff100a186c140803683ff0e4c0da87ff09da043443686fd0b8e20241ca87f313d6114401b840f08061d043fb85bd13d22e6c3b081ff122d0e5620589c307fe00dc3f086610fed0da64e1835388a21fca0dac501036a08ac11786cb0f8506d62808393044e1bf4384886d113e043427887e1036a17f416f835305f222e456f4353840e1d041a987c3073e2b7a1a9c53b0b420d4c48d42df8c2620120dac2270e0e1b3c37e899f0726081c40482df05f21d040da87f30022104426c86610f850b7e404838f071600dc5e48741082a187c3e1861b06d22012113c50105be1d0411380370c3e186c30b87c3100a20240fd824705a214ec18085710ab62e6a113c2df0e820e4c17c87e1138623543f987f7044e2024309845110090be6280842b00520e8c55b8355066e0be440486190f8607ec46e84c70dc90be61d189651006253a16fc393040e02d40f687e105f219fc367839505be00da1cfc011036a1fca1cac38f0716105430b861b0c3e202440287c306d3168429d88ad0552123c092875e85f30be401b86170c36187c40488050f86168429d88ad06a712d415487ad15761d7a17cc39303da1f8405a820705bf06d428087f300221f0c0fd8487100a184c404828184760a020f6c417138106d62d383210d16109419b83b914a906562028398821b0e341c884d6819f08c4117873a813708044d140378136033c0868767006e1d2411882330f3a1f2c155895e806f033c1158037036904360ca810c83b72e6c4df88fe821b0434067822b036b026c3328ade832b043401bc037144e0da20c7c91d087d04363a480eb019e026c11882330f3a1f2c0b482de819f026c0af82f91046033c3e581950f6a0d4c3b3809b03da063c0868241048e1e743a481db0fd21414013817e821b063c024804b021a0be441183db019e1f2c0ca87b506a61d9c04d86290fd206d43a481db0f3a0b7e14f821283b70e4c16f41b583da0e5409f8023037206142b6806e831f0f6c04d810d019e1f2c0ca87b506a61d9c0f6888d07aa1e740c78247072a22440da80550ab6076a0c7c521006e09d42e887491576213c38985ee821b0f6c2df83db019e1f2c04d81ed031e04343ce829f0482070c030892a821b043428287e905f2208c27d85b3019e1f2c1ed81950f6a0d4c3b382df1451063e08685050fd213ec2d982f910460f6c06787cb032a1ed41a98767013607b444683d50f3a0b7c3a4889100aa156c2b9839f031d0f560f6829f10dd0e7e1bf83aa831f0f6c06787cb111a043427d85050fd216cc17c8823032a1ed41a98767013607b40e181bf053e1e7416f87491122063c02a41e5908a2aea086c2f910460f6c06787cb032a1ed41a98767013607b438281e50ae215dc2d985531116223402a810d11220dbc3a4839f06fe1fa40e1846b053e1c243ce8385913e2aea086c5e302190b9614f82e4832b026c06787cb051a065427383da86a7026c06787cb054a257a11cc5051305033e01b85eb174d026e01b85eb01360d4a04ec5631521026e04d879d02c2026c3ce809d048207ec1c2817b15ee14140678302813b0f5404d879d054208e404e838488ff1c3c42e8289114d0e1623f809b0f3a00dc3c185470b52208c29583d5101e07ec1c2885112de1fa40a9850515ed0e1604d879d0a8e16a44118235006e1e0c29586d70e260e143d58368870b09841c24547813618b43ce447f81360fcc3ce43d587aa0f6e1ed882887e7058427d8af687b7184c01b43d581361e742d581610c5a026c3ce824103f605ec57b8505019e134a1e9c4af05e5084e1208213042a16ac04e439593520bec09f888c83130a2c0c44385806e17bc2e8861d0f6a0a2c3e5423984722b7c04d86450f3908e604d879d047200dc1c285d10b961ed40ee8828870b026c3ce8239072a219c01b83850156026c3ce82390186184c41483cf900e134a1cac783006e0e543b3828901361e741c280af103202ac2d585a9101e20e441183af0a5617bc38986b5078e0c4c60e87e8872b026c3ce816107290e1601b809b0f3a08e44a1836887071b6410f409b806e026c1b441c9847e220441980290665026e04d80370bd6289c1a9409b8f060e0c1fc86d10d8e29c4407809b109e1c4c33e88630b8a00dc14281c91046184c41483850a4214c429e85ef06de174430e86b30f6a0b2c3e5438594e2203c36383210a0a21040a784cc839300dc295815712de0de419887cb11021854414409b8b8a1d2411880370bd6026c41184ad0f6a2dac1a9409b8772171401b82070642169c1ef807710f61ed40e4809a87071d2411880370f060a142f582f9104614ac0ab833f13be1fa4276835306f308ec50b86d910ed0da6309882886a72e9c3e543518a021aa217cc501006e18743e5823b0d95086e2dd85570c11079e08d82fc825b2484073c12d100d02962ab8606806f00dc3ce8161014a039c3e586191052066e2df8bcd0c85060627d84e2814b) (q (ReplayFast.packedGroup 6 0x5b45be404188860dba004c009100a187430987c316de2022004c0430f860024020805b0c322024036c5bd08a62a9202dc009008b10fc24a4043892600260a380090f2a187c4ab87c28083016c19180410fe6016c0a380090f2a0a8c2d28617101227ac131825d09ed010602180410f85010e30f805a80830e341c781470fee16e402d840315c61b0432780090f2a16941af835d06b201140218041054601b40868617094a27ac5e38a9480db051c004879506be0d741ac804500860104072405b828e1fdc2dc80090f2a0d7c1ae8359008a010c020838f071a016c05c87c3054601b43a08407072a1fcc571899f0dfa136446580e589d613b414d8a9480db02e43e1814700121e54151838f00da10ac1cf87e10fe60ebc26c828080db051c004879501721f0c12182a302860bf418181d10b720e3c1c68037072a01b43f9805507fe045c52c8adc8173051c2dc838f071a0e543f98011075e0ffc3a083e30d82267c32786fd01ca1f841d180b9085600dc222812f068d02e605c827a80b7016c404828500b6051c004879505460904222847903ce122202dc45508ae051c3fb805b0fc20d1c1c581990dfa0d4a0ccc5b9071e0e340cc438b87fe0f4a1a9c1470b720e3c1c680b90dce1a8457183d2868f051c27584ed100223ec0dac3a30aed02e60a380090f2a0d7c1ae8359008a010c02085c7021a129454a80b90f8608cc45e8740817317640a380090f2a169405c405b88ae1fdc02d86c10c9e039205cc2a304c614dc24b405b8716051c27887f7080a0e3402d869b06860c341a386fd0b720e3c1f483530e8202e40fc40e5828e13c42dc80090f2a0d7c1ae8359008a010c020810d036a128c0728a9486a7051c3fb85b900121e542d2838f071a0e6457183ad0fe602641a9405b8b720e3c4cf886d00b60e621efc61f08a50d4e22483df090a0e7a0a3c14706a620242dd85d90bf22402113c2350445051e1a988090bb2089c3f081470f2a16941c6838b04ba17ec29084f70fe6103424f87ff09e60c4c1a187170d3a1614577449f844e1f840a387950b4a0d4c40485d904ba17ec27b886486a7089c3f081470f2a0e341c583530b6213cc30c86170f860a8c24f84d90b8e1c1c34f834306260f4a26cc22b098f228c0988145100e128636c82fa893f10341e9c3950fe50d4e1af835d06b201140218041152a089c3f0814710aa1e52113c353044e0a121a9c3d31011089e1138795054616941a984f907460da424f4493844e1e5415185a50926127e24b85dd093b10fc1b7449784ba1256222836e8927089c3ca82a30b4a176c32a44918b7228421b2c5b913790a062dc8280802b005458341cb86ca072a0edc24703b504b611e812c873316e41cc41f98b722352076c4ef01d904fe09f81f8891f08ec4a0434f8a020d3a245c395140d10b6245842c8863122c2184465891611921d5c48b075512162458484806f128401b4141828200da0a2c145006d04be0978036826304c401b447588ea00da223c447006d111622280368887110c01b4143828600da20cc419006d10862108036883f107c01b442b885600da243c49d006d11f624f803687530ea401b447b892e00da1d2c3a5006d0e8e1d1803688f3125401b4477892600da22cc47b006d115e23e803688ab11dc01b445388f200da1d0c3a1006d113e227803688a3115c01b443f88aa00da213c453006d04de09b8036827704ec01b442588b200da1edc491006d0e7e2138036872b114401b413d827a00da1c8c425006d0dc61c38ac886d315444c9427b8c322022113c009044e051c3f08353006e09ec3e18619101214ec418427b86a600dc27c827a86a7187c3e186170f0e2022113c009028e1f841bc8227006e0c8e30f87c285f30b6c3e74227844e0a140a387e100120de2113c1470fc211443f98809001213e411387c300221d04215802910622c4455b4227828e1f8440480090f0d051e11380370672002427d81471012155c41282df8666138a0a3c009028e105c3a08285031f07ec123818e828f051c142c6190f85051e1c98009044e00dc0a3828505be1c1c34f84fb071a0e2c10e82f90ffe13cc1a1831306a50be60fd848718061114191428589f6171c30c861309e61f0c40287ff04f707ec6018445043a0c8c2434147801208ac118822f0e82051c3e142278c2e202400485570c36187c40287c30bb2242a0ffc4510c2e00da0dac4a509de04320ccc99f10da0f8c02dc585021900260048037036a186c4024009833212943ff800900b623b43f9405b833212943ff82271012002413d81ff0b0e016c17c874080b70e3c1c980110de610443e186770cc2267c6174009833212943ff8227101209ec0ff85850b0e1f5c0208729071e0e341c58393066a1f8427882810fee16f402d87f31386103438487071346227c34f820b0de6020c1a380090a190a060ca8a3d11a909ee142877b04f61d7c13c828705021f0a13dc459100a09ec13787c30f5a04f44054285850a0a0c40284590ebd0a062a48804844f07fc16f8199094a1ffc2c384a3044e2b04280870902a61a9c48d41ff833212943ff822b045e1a643e141b5833212943ff84a314dd06661c981b50ffe13b4086886d0dfa06643e1822f0c3a187c30c85c7100a00dc40489eb03fe0d4c00883ff0e821fdc318880283ff20241b487e108a2) (ReplayFast.packedGroup 6 0xe3c48a89310a0a0e8c1ab42f1942623f44ed42ad968220ca0c4c52d0a4a0d7a078c915102e0e3c41787df0e620c4c20680f10dfe217447a8189106a169447482ad055e1e2c3b782990a5a14941d84299881a13cc18986a483131bfc47a885d07be245440b840d071e20bc279831303120a643c5852b170a0d8c2604299922a205c14c807707990626130828b053e0bc43de40f1922a205c206838f105e13cc12280f10fa623f441a861b03f6050c0c4830315621ef413082f18f1617445bf41e78b4a079a078c4d3071e20bc2798915102e10342e3824505ce187430f82ed05e220d42d286af02ca23a43b7878b052e1ef421885af099e149407844cf905e2cc411288210142238a078c40d06260ce43ef8731087e11145ad847d01e20cd41e383ad075e272c41040f18d761adc334886301e22f5223ec4fb0fd903c62968159035a0fb40784431881a0c4c218847d078e149435886b7133e21b432684ce89a7091452b44cf881a13cc18987310c3e108441080cd094a0cb45fd89ed00ba135c5178109039a09a21d8c85d078e0f341d883b3011e0d7a25fc85d11ea1a9223ec40d09e60c4c21883c70d6e193443189cd0976130427d84a302a6194a218c3af1042187c21043e391d2098448a8817081a0e3c41784f306260f8c3c58b7f0a562cfa1f1c8e9053e0f7e30e87d2871f09140b6838f00a6205a1c7c2450a020f040b685a9095623c444b400d801a002c1084329845e187c30e883513d60e3c194882f0b4214ec28085fb087e0e54501844504c2205c0488b5b0952036a194c61d106a187c1ca881700221d441ef87f108560ca21efc22f0c3e187441a838f072a205c1c984f30626171c37f885d140602441e6432989660e8c282802906ae10fc194438f8c3a20d430f8395102e00441ff87511572208211ec8e10e11041e30f861d0c32205440b810707be186440b861d102a176430f838f0c0e115422b823d00250f7e30c85bf102d0e3e30c88170c3a205430f85bf0752205c2ec88950c11041e2a9810683c313c40fc832d182500e61c787c700720f7c29d81e087bf0f7c01c41678952059a1efc94d0a0200e21c7c0510071067622a80a48073067423e803907e5067645f881507be067401c8815071e205c151849e871f13ec2ec87cf014a1ae422a838f11f60f8a1efc24d1701041e222810683ab04c422c80368073075401c87e5046e126a1dec1fd0de9075640b83bd07be18640ea87c687bf185c40b43bd807230120e8c1d1039e30042af427b886e099628281fb143506760ce85db0bba041e21f8a72807308dc08387c70c3a041c3e38039101a171419c8335102a099440b827b07be2a94539861f087d09ee2e28445086e0ef452583f7015e10c2132c49f020f00e4406810704f6205a126c815117e05840f34107928602c440387ab09a60a8c40a861b08a6051445a897a807312fc40b85bf007229ec3e34039897e205c40880390efe08dc08382330e8a21cc3fa4107902e16fc1968405067213b425285b30e5603b40fc86fd03ba08941108683133e21b43d880a10576225426b8265146a0f9c02b81cd0b121604126824b020e062c13444bf84f6127e30c87c684f7127c05a861703ab184c40a82a3114609ec0ea449f8e8a18643e3812d0546125e3098814862b056418a84be89271b640a2848e87db037406f835e86ff0bec17e82278262201a0eac23505fa04f412b41bd82d208dc27d8b46832707c44c040f788a60fb201ec2ad115900e6249881508fa00e4113803c80c3070c0de8061032500f60fa829f02d2090414c81c31562018407b803c8327043c0ea40398072124c40a829f08f900e6113849703e200e41bf8572807313ac1b38493102a089c43c803902d206f427d889b08fa186c0c94497844e07c42bb837f86fe21e2249c2ad044e16942fd85db0bba29cc0f88bf0844f089c2a18814844f0fa430988170bc6089c23ec61d0f8d089e14f8226842705a414f812d042511ee098814500a908f62a08bd8833b17ec12e85330479038e1488465033a038a1aac3a306a90f8e1d083a900aa29cc2aa85330ae10f561d4803685ff0a3c09e82fe87a70ea423e85f0832711ec446819300aa115c3068557170607d41f1830104562acc3b183a1074629cc3f285e307a620341ea81f888f722340c9805508ae07d41f182ff053e1e641c9830104562acc3b1803707f20f542e3419383ea156c45a845507d215cc1d08a730bc2157c0c98c0087d3151429a8a7287c707d409880550ab622d422a847b14be15cc2a28a7287ab1c2444f888d03ea29a418087b107aa091c3cc8abb0e8907560ea8054836b14140da43d38b7a114c305438f88ae18141c6c8fb0ae907ce14681f305f60514164423d888a29ca012c0af047a050c06b80250db219421c5c5a716fa133a1b0c321131a0cc6227844316b5016e1dc85c10662231c27c805a814b16ec05240db8b422c2c265830d02a622641e640098012036a1afc00910ad0d76004863486b30024458435380122db21a3c0090d250c8e00483608537002432340478012011a142c08d121e232a0a3c163028d09ee0a286d883cf0a8c36a41998ec61bcc39941478b362b02096c12d1221043639a80110ee903961d28145006d02e6185816d13a2221417a817c80b70e8c1c8847506621fe418e834c8087))) (q (ReplayFast.packedGroup 6 0xb6419a861f083203da16cc5ab078909463ba82510ee10b0e457811589f20452128c2370c32126c3c5424f8eea092630e8788841f1dc408687750c3219143c5402587fe103439a8781004a1de20f7c23103b5073e0e78445087e2d9a0edc08b0e69073e2ed836d0b760fd42ae86070236170c41583eb09ee0e541df41c988f60c020bdc3bd0db105060ab84c8826b141c1af412f8a020ea407cc5750aee143c26a40d786020bec09e82b681a310042958b3c816702cc47f40c984760b3c36c8807143102ae282817a80df29343b64049826a0124011823f03dd012630f81350282008c02480c9015618643d285bf020a1e641d7879f07c208fc0e488fb07520cdc2dc84a500de189c1d3879307fa13bc19680c301ae034405083e711c61b04290864f0e29035e11f89e081870504011806f01b203e433d40ab8c3e08fc0978097039e035c05580c3177a04d41d481fd0cf5035e30f839f047e035c0ed41cf804604d63fa8134825f187c1cf823f041e008c0e78055015604bc06941cf84921e9430f81ce8497184c3d14249847e2cd2107c61f073e08fc06c814103b71fd43d281cf8c260e543d1418f868e11ca0bdc02908560d52064c4b302f603220c1c501019105d61248583049d04d630c87a481af008c0a080d6820b2ae409a85050fce060c40d84fb094a13ac0ba808b0f9208fc30f861d103e066c0ee815302c21ecc3cd8633020a0c4c245418b8b5626aa09ac1750fea008c11f8134830705d42df823f02c615f45dc417581161f2430c882082e713ec4094105847e16fc4d881750196039c2d98279020a0244406822f02e61c2444f820902a6066a0bac23f040207743d94173845e18742e3881f08260e52082c22f0416210c30f861d0dfe207c4e18395101903f60e6801481cf022c3e080fd0336039a07ec0fd0f2604140ba815f01161f0430c861f0c3a0ca43f787f502820ea4212867a81fb058407e808b0f8208fc30c80430b7e2ee207ec08b0f82008c07e4105847e21fc082413583fa060a082c08b0f8203f63fa80e78c321fc2065c4eb09e213b43f580c9847e058c49a89b5039e23ec0f880ab1682087c2c682d916fa0682045c23f0116076c073817301921a8a045c23f166208fc0c588070306141411f818b100e039c0b1818f144e058404580fd019604140508153041e036409a824b0c2e2082125c24b0c2e2f4a125c7930fe21d742378adb07f5083e0b081630782054c04f861b0d2a20b43f780d5103d03f6065823f0316201c5138b6307a9032e065823f0316201c04583c101ce057c460842d099e0f4c24986d90c1e0e2407e803e8117022c461418b859e1af2045c5050115041611f84828117022c0738175047e057c51388170c2e184c26788150db22d441d484b7027d022e284850d031e0cd420e8515080a13ac2d980e702a60b9c0af816302c2289c39887df0f1620bc3d2812d04c2083c3de8201020a062c4d186d30ede022c1c78834841f039c0b18175047e0b14548821f060216342cc80cb01860c9a0c5c18f094a101419685b301ce054c1738201020a19dc369820f121a25bc5ae807700fe0c44292838306be02841da410584021294196868310da27b426b81cd02e219bc34386eb0a9e17540c5824b04a204141614515944e2082286c23f0c2e143404b851487ab050c26783d50db114560a180e702ea08fc0af84cf0db20ea433d43b58bae0ed42c5450d82860e7c06c45098fca289c3f8861303fe1fba241c8ff09050e0e11f88ff173603420edc23f00460e0a0bdc5010f3d039e073848f047e1f640bd40e781ce076a27bc437090905ee11f817b03b61a8a273c419077216f407b44e3828204bc02a44238c32108a159c1a3056513661c980db09d61c0a269c42b15090a5e14b82a30f4d133e0a18300892708ec0fd849305f50c960ab852b067d027611d809c84df0e8419240ff8bd609bc14380ff184a1ef21f1c0430f490e5e280885a86c72d443e9804306c50e3e02187a5045e2d443e9436386521e921aec3290fa50d6e043828707261044078c6811195014627680508087084c41a804301e21d44008881705e3187c1ca42138c3a010e3e980430542257a028c3790fe1010e3e9823700a220d402182130b1e05844444213851603c41cb405192ae1f4a021c7d30f7a241c30d85d1046e07ec109878b05e201443f8835b1042171402180b9028a21ac1d48301105e15dc2b984f309f613545bf85170a32205c2d58ace8173171441e404380a208dc0788043075215b45a9897a80870bc402881fb046e03c41ae85a90a02010c05c8b5309ea15d21aec7f10f1617ac41784f316fe205c0b0844f0a3e152a1adc61b00a207ec1f08161046e03c4457859702f60544015804b0752068428a851a80a307ec2f58505074606d42ba850f00a20e1c2a542f181e21d4420888170ea21b3420a83a308860992134c4270edd03c617880f10b1a0d8c3f883e3106a23f44748297122a205c206838f105e13cc18984d30e6216bc2e284a510420cb426786e10d7e1a744f684d717f628bc02e8343039a04241ae835b04d1133e48a881701e2171441083af06c61fc4206838f105e0c4c5774431865a129418986fd0dfe1c1c4cf886d11ea1a7c5fd8a2f13da135c02e8109039a142413440f181e21fc41b1c36305e210aa1b1c2f10052) (q (ReplayFast.packedGroup 6 0x7c1a48249073905062df82d103ba0504359836e8283150422d84610e66098c39b89690e8a06a42ec819f09e20a341bd81410b4217dc3a58223062608ac47741418a8213c412e84b504c20a9c39c8025040207ec2bb85010e9612941898140835306a43e242038672067c19a85bf0c3a186c39d82d103ba06a430588b50b3a178c23d836f074200dc2278745085e06441fb8737016208d41e741a983ba0b440cf83390b7e0a34236845308aa115c3a386c906de201c1d082030e9614f4107857313d206a40e4858504560a02101c32d05a213c42528229035315342ad81e1045607220cfc203033e1d3c40e861d0e75067e19c819f066622020cfc557124606a40cf42bf88a60292146c5b3095e16c43a885b305e509ee2d584b884df0ee4476833284cf14fc01242178b56085407d8216846716cc4f241ff874607fa0edc23303b507d63d08bdb10c901860fa82a70a86018417d42518fda15442e082de844f0e1c1b7421f80221d2a0b7c16f004908363a38011101907fe271803683cb236401241cf83ea00920d8c28d004906be5ca802481ef0a9c012406b8462022c399405d94a20a9c3aa84ad0049011e55d8b68803701a4249823b171e022c02187510f7a1e941c981fb06c6123c17d876f059a1b64035801b09d62aec118844a802f021c48c4003865a101425285b309e6005c0ac81e503fe20ec04986d30dba000c436867501ee27b426b866f039a186417686eb035e06c4285854e802f0cb420284a50b6613cc02380170d82267c32686fd03f208cc0c64047865a101430f84a509e61b84373886d11ea1a7c37e84bb068601740fc852d04660e743208344802f0cb420284a50b6613cc4f684d7039a005c02e869d11ea2f8430c854f0ce603da00bc9ed09e6129419685b309ae073400b840501ee073c338830904ce011c084839883ff10142d982ef012507be25286fd10da005c30c843083cf106444e41e589e60c520edc0490e6d073e2d9832d09ae073400b80f7002a19c41db804707ce04240ca418d81ee0d1431f867082f714b4292885d06262a5c1d841198ba60fb44554113862610341e686bb0d6e19a44318bd5139a056429681ad07da03ca086c3a304dd039651983aa819712bc2b1814a815312ec4e684a30151024e2768afd1219020e16881fb1336224431c4025810608ec01280830226024c3c580e5059a0b1436c847b0ee605ec0c6877105ea032a072c0930f1603943bc8083044e184c3c482a303ca1dc2049c11301060b441bf82510e6a020c0ed877103de0e4c08982d101ca1de4012810d02a6024c13089a10256046416c88430f0a0adc37f85a103da073a0edca890105044e041861714421e2a072c08303b6079c10f80b503fe1e040728025021a054c050811311b60094049808303de023430d878904f60834108820104c21dcc2ef899c84f719dc33f899f0cbe29b424680bc83ff1b7c0f3c6fb0105039604181ff0db20e940f3841f04f603920ffc6df03cf094439a80250126020c3c083af03ce09840ff82f103de023408c82bf0ee50bc60f380830ee20a8c3c4861315121e2a0ffc02501060b4416286d905ea05ec3c5877301961dc20f3c08303fe0b3416781e683ff0dfc041418d81060bc417e40258126020c1fc841108160092086c083021a0b4416286d90f161dcc18d82f503fe032e13085b10126020c0f782010196185c15487530752024410588430dfe171c275818c8637020c08682f185a21e2c16782cd0c2e079e23d88070605043604981e70ee2089c16c87530122043216cc7710126020c17382a903221e22086c1e70ee20e4c04181ef044e098408c87730402082c42186ff0b8e13ac086411981060a443c486130c361e2c2df89431716179430581c90232201a113c9f701060bec11182fd0f16185c11342518116020a0f3c08303ce2dbc3c541e78106079c065424f966a07220ffc77102f7020c168878b059a185c309847b0f120a8c451414989f615d2064c17b09f20322049c0930f161dfc0a481ff0f11079604181ef0726022c11d806916a21cd443b87730ea607940f6424986ea0dcc1a441498126118a086c08305ce234c516409381061dfc0498789021a07740a4420f8c02115c40385728407166c17941dd8bc225d20a4cb670c36113a086c77f0b7e020c16885e30c161154049861b0f11024e04185d91216154c0494083841e1e24041810d0efe0bc43ba41278c461a5c336832f01ef135c26d81cd02e1032e30987888127116c2248b66801b082458b866b0406003418d4083847e020c3ba81dd0291020e3ba80f7045e0e4c103871f0ee624b4124877f0c3204343c5810507c20ffc04980830ef20ccc27985c708622202041c10d020a0ffc07b8201075e1dd4117892707261ddc38f8029049e171c4d186fd0e121bfc0a9889f10ba049c04184a50c5612642eb85d506460c5c1e3409384921dfc086823f0f0a23cc3c282490efe043408283ff07c203dc3b98201040e1dd4496822f0eee1c7c3bc833310e2032c0fc89a30e12227c4ff808301260572127c4ed0fea07f444942498eea0bc4127420f8c3a1dd207bc77504921dd407b85d9029103de3b8820f0efe03dc10cc3b90b3216ac11b81610432026445740f78eea1dc4107877f04a203dc0a4c6190f1503de2d580f70c921cd207bc1490b7e) (ReplayFast.packedGroup 6 0x1ef4192846b054a1c241c2876e80b302d402c881702f201943e981fb047609a436c812f0e850196010895080b300443e98007023a01643f883a309fe07ec1bc823b01f1016600887d30822008441a80b50672010c3d283930462023402c867f1086197c37f81ed00b707ec11d825880b321ec15e87bc80a3054c1d24021800e0d8c3b78123024a1f4c01088170822022402181fb0f4a08c4028882f004a14ec11482830fe2069c4324051800e0d8c3b781230fa604942498021102e010c3d28231000e0d8c3b781230fa60984148812b0f7a1fc40bf80dc8043001c1b1876f024a0e52003c3e3000e03fc41a83630ede09b43de827900d21f4a003c05b1426016c4ed83630ede021c02d806504620e4c3ef8731012619fc42180510cbe199c43e86ff102e27e407788d70b8e01cc1a0800701ea01640104093957601a43de405184620e4c42186ff0b8e0144417853b154e262c10e81ed0fe10146118839308d6014202dc05b102e00443e9806504620e4c093882f02561fc404988430dfe171c0bfc4ed06f1024e118882f02561fc428283a300221f4c0fd808d1342024c0ab82f11069049e02d881700221f4c0fd808d024e1ef40bf82ff04210c560d8849285ff05fc02d8817011a019411883930cfe210c32f887d0dfe27e42e38341079905fe09387bd0a02016c40b80110fa607ec046806504621fc41d181b50aea148429d8531106a05fc26a82ff0ede22a43488153165905fe3f8805b102e00441bc87d2824f08c4032805b102e02341008a01003200443e981fb0a02058c0bf405b80ca08c41c9805b0fe2049c41783290fa60c543de820103f614040ef83b7041619fc421865f0dfe02f40f680a1063a10641dc85c107de11d43f68b5a863b0ccc43841df8742077a18ac3290fa6049c417805b016a0af6162826983f6140411d8b53039108460328231072608440a982690cbe1c1c0f6809c84d3030400c823b057907560f68314824f016c3f8806504620e4c259846b0e12227c19487d3024e073c1348087077d049e19283951069024e118887b077e1ef43b7828f0925016e1e0806504620e4c3ef8731067205e4417850501260f8402d84ed094a171c37e87090dfe21b444f88f500f600340ad81268127024c1b68330812707540bc882f07220e8c032823107260cdc1a6830d063a024c0ab82df06c307c40da41d583aa0c742a880ca83ab05e44178391074601941188357003207541db86c302ae0b6416f8b5a83ab0e8c19885510add019605a841508221b3440b806502f313fc1b04065877a02d436684150822205c203882100b620bc25284ed07460fe419487d303aa109c403876f077e19dc33e886d10c614140da85750a4215344b784bb0466054c0ab830d065605e403243bf905e08c40238919047607ca1dec4150822205c1dbc08704d10d862d3836084a70b240a2825281a30a2406843b58a5622a21d9c74f002220521d8c73f00221f92053c0a7079103e607c8300874b14045be438f87261cec067846a87070ecc04083c885270a4c10a421f843e2042153c2ef135d087e10f87cc83470c4c26e4025854e0092030c0610049035e0d180d68187068c061437b97e200921bacb8900490dce1f4802483e707cc0124193832600920dec1bd00490d563dc802485cb0b94012434f885200921a2c83f00490cbe0d183c2860f0c1c0124327938e0092032c06500490c8e1a78024810b0214012416582ca009218dcbbd00490c5628e802486132dcc012403b807600920cbc1970049078e0f1802485fb11a401242f383462772178c91f004900fe0d1803e837306e401242ef8a720092176c1a30a950ac615880248343068c0d041bf837e00920e1c1c300490ad60d182b4856f068c15b42df8a6a009216cc54500490b362a18024836f06dc0124293852600920afc15f004907c60f8802482d305a401242a5854a0092155c2ab00490a7e14f80248573068c15c40dd872608c455d8079908a232a03ac20501ba01e41db80750d8a0f9a153c147119d0a360a1824304932ac40124229874613fc2bb422380721e62107c0110df20f240448a510ea9080e22784430ded074630c873a837706ec3a88617003d06ee520819f8c3e007a0a0c1fb036a14844b78378803f0114299801f0ea2186439d81fb036a05042fb849282cf217437f89c282831cfc02285330a0e0e543a284250e6610fc497801f0ea2186439d871b0e7a17ec25a842904c20a8c39c80250e6e25a40b38113028212a43a54167803e1d4430c873b043a01120a0c2a30e6e25a4130873f0e8a1c6c39e8113072e1d2a00fc5d9003e01142998553133215c4582847703a20154054c2e30c19007e282801e807b0d5c20f8336803f1cfc101874f02821cec30f801f0e6e059c3a580a904061d3c0a0873b0c3e007c39b81670e96067c01e85330a82125201ec5a5007a0094222843f00060dbc036874682cf169429d8395088a10fc0b3836e803f080c3a781410e76187c2ec819f045e007c3a5853b0b4210941ca85fb0e661d141308969035310340d3c6811385007e101874f02821cec30f801f01530c4c1ca8744803f080c3a781410e7608bc30f85d90672067c19a84f10bfa0a3438d873d072a1d1420681bb1386056c37f87070862217447a869f0e8e2aa405489a5034e188c02b86ad0c7a)))) (q (q (ReplayFast.packedGroup 6 0x51e20f8475006d04f611a84c682330a2c53e4109889a0082080c0130fdd01ae145806a81d305b41d240d981b202d43648a09082a03a400384e7174a0cd415f40e981d2184c3f740e9941210541ca40d99412105422740b9847602e2054c3b30fa1027e22b80a88103178c0ce407980f22682022c4f306ed004e222801280670e8c2ba402f89f605f2009c045002613ec0174031881a217447a80d8805f004c09e82508027004c2d083510089004e1ca809f01020e8c00980070296186451b81090026001c01c86190e4a1efc0bd84a509da16940b285b10a0e176c2fd829714a205fc20881470f92107c04485fb04c210941d18013000e06d428288fb0ade04042a6845901d200dc195811d09ae1ba437086850cd2217407a820f144600cc01780310b1204641608358828f02242e987250f7e12942d883af155e1ac435b849910c608140a3815901be06320a3c3af0ba60c5c18c818f028d05fe00f817f066e02aa0bfc42b036a07a447d845903fd056639287bf094a13b417484bb02b2062204fc013000e052c1ca817b09da027c0bf853306c202020bfc0810746004c1b78541021314140e9409f893e001c0bd8619013e1e3a040c14b01020112047c2f302a1020600980070de2141c29985db072a05ec24f86190f7e1c943e0840d02fe1e3c2d281650bf60a5c52881090112023c040801f020a174c18984a5075e2b641e3852d03121ac40c7c3ed031b11c421a417f8026001c2068313094a16c4212802101220f3435886b710ba21b432688630dfe2d741c780b5031a0cb4082409f800e16c404f8157003e033c097417b8c321f320a5c3950296087424e414b83f605ec27584f109da200409b85770fd60e840a5836e82f7004c003849d0a0e14cc2ed8395084a00842d8849304c20a4407b808b003e087409b814b141205ec1188883008d05ee1ca8137058e088c3c887210f1a1e4c3cf8089022505e60a1893a829714cc1b384a90b420e5a0a3c31706320d4a09ec3a309f20da209bc1fb036904be20888cb011a1bba078c08904620a0c078412d89da16cc57f4013808a17642a980131095049e1d887c08217041c3e340138a66154c22b84770025042613087bf0e4a0a5c08987cc81ff08343e440f98c3a1d3a077c78f0c761f42074c931069903660bd829881a70ffc00385bf06c903261d18602816f067400340a582ae0ed204fc007013e0292053c8451231027e30c8091014e03ac1e08207020a0f8430b8029085602ac19b809f0ff5029e0ab87c109e604141f081a306660272052c0070c2e00842128096813b128c25284e4812f18642044093826e0082041c097004101be152802080cb21c413787e280bb109c010404389c603645cb80d2800f010c3d2835d0116001c3a84059827a0082028c4ed0aad0086037876f00a2184c010405180a21d5c037876f00b20a4446f405180a21da4032834b0e12227c02c82e701061db402e80218eda00843b185a3012617ec299861081271db401087630bb61842041c06f0c261dba037c06f010601642df8b6a81071d5c30d80210ec61db430885d900421d8c2d1805900a21da4032834b0e12227c1a78533095a098c3aa40738a0a130a037c05900de0b4411d824e80df07ec02c405180de01443b686130ede186c02c81fb0a0206d405b808307522234134406f80de01443b6861b00421d8c29e8443021501be028876d0c261dbc0ee805880a300843b185a7096601941a58709113e01642f5814714ba2b4425a85fb0c221d54130875704020144104406b84a60dfa032c06500b201ac3aa82e700421d8c11585ab106e29444c2406580b208ac032876f166a0b440fd81c880cb237c010876300b201ac3aa85ab04562322012c02507cd01663ac80210c3a187c245876c804301643b6897d004213ec0fd806f0ede155c1be82d100c901be02c88de80cb086c1fa85e3021501861d0837480b3008402c806100b2008430c82f90edd018604e875880b317ac010806500b21d54528806f00221864399876f0b7604141f084af0296058432181510aba0bca02cc0650042081c02c876900c20acc04240618eae0194035806101ed0166032875700b201ac07b823d069501663ab82070eb20acc0088619045e1ccc3b7834b0e12227c02c40658eae01942d285a10eaa1da403987590022186411787330ede0d2c384889f095a01664b88153047e0162039c0650b4a1d54010806b06961c2431b808b0e661044046805a80cb01943ac80930eae01cc3aa806b00c1024e0e782cd06f61c342fd407380ca1d6409683c104ad019601084230c321dbc05285fb04ba10dc60f402180421d6430c876f00ca0044399819b02c21d52032c0210eb2187c010875900221ccc08283e1066e02ac010875900221ccc08283af07fe08bc1a586ff10ba1bf44cf85b30eb61c743ae8baf050228bc08480a680b32cd4074805505fa1882012c109031d0086010876d0c262dbc3b7402180d21d5c02c875500d60184012802080c309ac10083c106961c2444f808b03310166568802180d21da427685b30eae022c399823b00b200843aa405984620804142815302ae01840f2402185ce294424986170035001e00380211425001e010883507be07ec010883504261e9407f8231072601644178007023a02d4249823b0602032416287f10d9a) (q (ReplayFast.packedGroup 6 0x167c0038255029e159c2718ac3018e00da153c20d047a09da0fac233043627ac116823d04e1039600981f50a760c2c19d855101c9096e118808b0e9508ce30b801281f7004c3e840c5840a08fc07d820d044a03145dc42058c2e004c20441e5845a06020efc3b90832083c0c6820507dd003638486ff113e23d400641bf843a09c20cac2a70bf504ee145813a830f167c220825a8277042437b411784aa0152087c21d0441017e2c7858d006b094c13b40278bd6164c2c7858d0c26186c15b810b032a001c13b8235045a009c19a803507360ea402a811707ee03bc2d480c0806b0adc08580270f821034309858d0b1e0654003822d046a153430d85eb006a1cec2718037084203bc3e485a9075e0cb43e6823306262bc201ac6130b1a163c0ca8007045a009c19a822f046a09dc30d8593006a1f241fb811700aa017c06fc2a1054a1bda02fc0570c2616342c78195000e08b401387c109e20adc085840d04ee0aec30d87bf011207ac3c785a90f9a0c4c25283cd0d621adc42e86830c9a218c37f82e90976270c0a985210bda14ac294852304562ee4469821d0032017c3d38349037e0e740c386ab02ea037c1a34035816a009c3e086130b1a163c0ca8007045a08d42a68277056e042c30d85eb07c20cb4217803701de043c2d480550f9a04ec01a8232804f184c2c6858f032a001c116823504ee0adc085861b03da1cec208825300aa00b4013852103be1f2419b83af074e0c3426287cd09da129456c41df8a0a0e8c20f8357098a24c201ec5050746015447d82bd004e079401e41958c2616342c881df032a13e411684e0832b077c30d861302b2065437b83a104da0ae430d8613031a0cdc0ef8159032a1bdc136823500aa0af647d850503ca0e9a0efc61b0c2605640ca86f707420adc085818d0f920ebc1ff826d08da1f0415f8399065a1afc36088f50c9e23ec15e854d04661f3428081de857b0df42b985010a420af215fc61b0c260634199858d0b2208b427442bd939a1f320cac613045e0adc085861b031a1f24136846d0bd603bc23b85a90f9a06543e082b991f62c020cac3af07fe16342c8833906260ccc1e386b1133e065427442b78c36184c2c7858d0b56169c3c787cd08860adc13688fb07ba0f5c02e844f08ee0a1c37b822f04e215cc2ba852105be14140ab82b10f8207dc021873a856f110c2c7858d000e08bc22786f6856b08d413842b38a9a08b425281e08563184c12a40eb81d60aca157c0eb05690ab60758464855703ac15b403f81d600fa010c2ab00410aa61588020827704ec01042a588a20082150c447004104a60948020827304e4010429d88be008214cc29d00410a3e1478020852f0abc010429585520082148c2a10041025604a80208517118401042858bfa13d213cc5fd0911001e303800684ef182c00342718c12001a137c60d000d09b622b800684d31204003426385ba001a12cc2d5000d095e169800684ab0b84003425385c6001a128c561000d093e1658006847b0b4400342358ab6001a117c553000d08b62ab800684531814003421d85b6001a10dc5bb000d084e2f1800684231784003420f8b7a001a106c5bf000d08262f28006840b106c452411384e2044a071c0e3002504be1c9812e83df16e40f741ff8b7210c2078c41101e1028e1448b7e80eb028c03a41fd80f61d0a0f0c5b903c107de20b833e808708fc02141ed885607fa0f5c23106b5077611b82ac832b16d40ca41d58b6607b20e5c09103d504ae118812a80e707f403941a3800a11720aec1f1060d00b60fe802c8103176c040413389fe0c7a091c56308f9036620b80d8819308ac10b859501f60264566813302460322099c5950b36088412a8b7882471764083c61b0fa1032611583b9083202c40648133042e16542c7859b01f60884026815111ee09540d08055004e0c6a064c419077216542c78abd01f60134227843b0ded03063e487cd0f820ebc37883ff06260cb41a18aef0d39020629b8bc480f7041443883e1066500160088107000a187c2134051974a001a002c61d03321f7439780c900a212cc116803b0726008404381230102068c384889f0c6e01ec4f980c1000a05720d1c011020e169c30f818f03aa1fba040c61d0332186400380510022041c11683930c3e063c3f7850103ba210c37f81ed094e068c04081cb13f5077630e81990042186410382e70572001c55d81dd0f75056622a8006819301440088107082e10540c780d880a3187c02880210022109c08340b18b8a02c422c83f0813f186c416406d8c3a187c0ac40518332014430e882c80a3021c0088107045a0e4c30e861f0c32001c00981f70b5a210c37f806d080e171c0648051013d07de30f80130c32001c30e8123010e0044083822d072607dc0f880c90e12227c31b89d9008d032623585c70fde13b406441f7880e01b630e881f00da07a6227844314f1067e0838011033d00ee0cc8279004209dc173803b153907961d08b1483bb16fc1c040f58112049407a41cb8b4e0d9c0e541db845e076a0e9c2950041069e00385bb0aba223a0d1c76b057e0cca0cec19903ed066e011831a8333187c009418f8b4e110c19084ff131a113c1b741718ce605c204fc09f11f506362298006831307ec0bc417f8c2e184c0acc01310590396072856e82971b6417a83a90aed) (ReplayFast.packedGroup 6 0xaf2005c20d04aa09c2000c387000214c41b7800b00a310dc21d82bc801700041338097002600e41168025001614c41c3836f086e10ec22182a7021500963f78b770f460a8414180ca801708b401c854d000205c42988267012e0e1c290836f09e216cc4e186fd10da2ff437f870f10ba103421982a103960e0c144847f0e422be42f7800b061e17341af4001812e0e1c2908013004a03b400087eb10221034028850f007208b41b7879f13860a840e586fe80a30e1c0008051004a20443f58071081a025c029881b0b6a171c37e899f019a2fec23682bc80e30e1c378807080030e1c00086f1045a01c602880cc8003004c012838702fa0db453082df0a0e025c0a2814f00a205d402987e70b6a171c37f870f0e0e1bf43f280e713aa1484076899f062e002c02987e7075e1c9c3ea82bd08da0f94038835f0002173c0b586630bde040c13980e082fb0e1c028817506de10dc15e4175804a05143f280130a42025c076803902e31e4c30e8190829f0e1c02887e507fe08943f380530a1e159c11a821e828b004c2908097004a03b40a283f901b210142068745101a042c0a1818d006e159c1d4814f04dd051604b8521025a171c38486ff113e23d438781710626088c0858145097a055c1b9843708760a9a0a2c0970a42161c2bf8887028905c638788f50a4212fc25d84c1044615fc0ab81458bde0dcc14382a0825b15e42bd839304460c4c56c40ed8fde20b440a84f3081a0c4c25f86ff0b8e15e42bd8ad881cf16d41d788cd0b8d014e0c6820f000d00962218387004a0b7c1b7402580ba004c04b83870a420bb4289850f004a20b43f58289019a0cd408c881b03f21bfc30e870f0f9a17bc2c085d105022c84236824f04dd0096009838705da143c289850700ba025c290812d01da0a2401280cd066a16cc37881190f9205143cd80e700a61ecc0db85d1109105160ab862e804b0174009838705da141c289850f01da04b406685b507c20a24009838705da025c378802503f206dc3e080530286091c0fd81b90601009625285070a421bf437f899f11ea1c3c27e84bb060a17bc0ab85810ba2173c59080250f82039c3c940258b6a10141968311004a0a02076c097002603b2096c013070e0bb428785130a0e025c30e80ed8fde033419a84a50232207c07681e1039a05c42a74119831a083c0f340f3841a06fa073c24f0231032e22182a1102a02440d4402b8056014e1468243070e07ec0a2801306da0cbc0be850100a500ae3098013012e032c103802b0446110c02e85ab0b6e0e1c290874f0e5e1f745bb882d0fde29e418480d90de21294096846b001e141c12086fd0e121bfc03586830cd223d43dd84bb06220fb4009824100d6239c0a989ab01ce01dc15d80f3034a05d2015c039036609040fd850102da00aa0d9c0cb0de20f0411280cb0b6e025c29080130b8e184c37f81b31059032e27d80ca849300e409142259412103439f40cb819600e41c38013048207ec091817b0aea2984243836d049205f41768053005506de36485c6819706dc2888513007209ec065421f89c6089201cc2370071031e0e88011081100e62878013070e00e417680c7043e0dbc15085a917de21d210fc50f036f0e1c02040c7870e143c009803905da15a42878565002605f402940398072026614f813c8073099c10f8039013216ac45981b7158500e60638267043e004c2b3850f012e0e1c29080390c3208d411684e30b66089430e882d061213b421b85c703da1bfc0d9c1b30fdd08961fc8037086e0dba063c267043e143c1c386f7086e10ec21c80c6843f004c2878097070e14841b784370876110c1508039043e061439d87d10c26083411682770b6613b410e88cb0f4e1bfc13a85d11695061630e83b280a708e4029818483730624009824f029e0aac1d481b9027d06162558c2682fb05b4176816882f701641488302828b004c0a28188829f096412b8054828b0a444898a60824714141d188ba819b13ec10d800704e211dc08d838c812f053c00980cd024605141158387012e14c41b7843b02f614042b489b4812f053c00980cd0246051404b822b070e06141b782ed087607c40bd856502f9061600981450a26143c0bdc613057900ae2ba8185075200aa0a7c013019a048c0a2822b029e184c0c6414f8c26083445741458c961f42091c4930456033404b80e705ee004c0fd8123070e07ec115817d0a02184c3a782310f46092428f82ec81cf07ec1808145026230241b540978456025c0fd80e7024708f418081c908f208d413740e78026033407382310c26004c0b087a281cf184c3a74097870e004c073844306de025c10680cd0456144c2878007031a22ba073c153019a08ac1c385210026042c15b816902da0bb410f81230a26143c4b786d3133e025c106800708da11dc0c6826d057219e411280a1146a03fa066c0130116033415b816101cd0336066814f0116004c48a81db0fa20314158804281cf053c045822b00260afa066c14f020a022c115838700260fe41ed839f0856042c15b83af019a039c0bd82bf812e0954129805511f618820bdc10b02a605a40b6890305da05ec289850f057b083400342b783b603ba0a7c22b029e022c00989f7012e083413b414f829e04141f0843704f208344f1414f84561af2063c0130fa2184c013820d04ee))) (q (q (ReplayFast.packedGroup 6 0x8340814071814608ac085801b00421f4429587c9016e01c2051c7d100a21cec010801b014602dc3e040a38a56042c20884f3025a028a05bc505074602da056c44f088602b205bc2a1054a02b601c86f7045e15ba051c46b0dfe0c4c27984110a5612fa028c051073e083406280e2812702dc15c405181f6006c010852b0bd60144115810b020a0ffc0388093014a1e3c0b080b717b9024e04980ee80e30ffc1d783e1041a006c3e0833309e60c4c04e84bb0da612440f240558512028c2c080d880a303ec085810507fe08fc06180210036014402a80a50f1e02dc5d640558216024c0c8878e80a30ffc1f0801b0e4a1f0419984f30b8e07fc1598180807b066c02a402181f600f401089150082048a01ec02100361e3c1c980ad00a21cec06788d3008200cc3e484070b8e1c2444f80470412083404f821d00e209dc11782b3045a09b40ac86f7007a1f02028c021073e0144115820d018a0302028c051003600841cf80cd0f920acc11f80c5008609544fb800a819b032c101403389d613b4279822d00661f02060c103008502b602e80218036042c01080ad019a03040b4802717de26aa060c8d30036042c01080ad019a05a411582390f8213cc189840d0186009c14988e90f4e09842e88b390a4202542528105065a0f841d780c1078e0e6c35885e70ae50336115878f019a02441f088d302221f0419980d303c902b607b878f0216008400d80ad00a301443e040ad86261034073873b0112273c05640e789e6103418980e7020903de085802100360a1c04888d301ee1f04088c3a30a0a0d842ba82df05b208d411686f709da05640f581ed0e7503de1c984f3081a1c0a04ac22d0689008604a8021004e0c9a056c1d5037902562f580ee8127024c04a824509a5026e009822f03d1018604f8053013615aa029c01300a6207c20287ef074602dc07b4053819610840c6820f00a6167410983f106120dbc056806081ef00041ba40f384a6015206cc52b06262dfc2bf8ad881af034c59980d48083113c02080cb842208bc02940b7809e03da00fc01f0e9d02ae05785c8813f08240794069842602da00dc069003501c610482630569006e0bf801b0f9a01b611e823b0285006e00d81390f3e00143a5810507c202ac19b822d0d19006e106801b027201b43e6823b047a01c40fd81c905ae035a038c06d0f9a022c3a580d9019604e43cf8087013e08ec0e7807103e6047423d804711fe1df433f405180a20d8207bc26d03d902be05781de819705fc06540dd841a043a065c06901ba032a071c04304aa278a06ec059047a2892065c01b105a18743e6409f8272096c3cf4069813e006e00d81990f99006e0098617002604e406e879f072627ac045874b04621054071806904760a9c00d87b7052a08040928087008e2804421801910021bfc0fa8269081e2ed4378401b847a27ac06582a70476123c00d825102220bea071c13901ba1e7c071828314d5038e13081390f3e01a411d812904d61eda03cc39300f1037609c879f01c6168c25a80dd0bb617ec14a83950726022c3a58231008e185c421822f0dfe07ec2b884eb081d038e0458811027203742ed850706da0d9c3cf83930fb61cb43a588470462104407b814502aa051c46586ff0d022174135807d14460f343db835f01c60c3c01687ea828f07ec009814701b9051600981390f3e08c406e812f0c2e13ac11788c481ef004c408874b02721e7c11880dd01ee073c0a28153025e051e30b84eb045e15c20a2c1cf032d037606e8811028a2b9a078c23313d503760a2836f051604e43cf839303ea051c045874b04620374078812f0f6e06c40e781530712070a0a3c4eb13761bc20a2c5dd046610dc1534139827220b403687cd0546081c0e389d68287083411041398c2601b43e6823d041a09f2094c355025204e40f184a0827f083410e89e282470834566410384aa0882076c5fb04ba0bbc084836e81c3086c11684fb111d033608280ce819708f41068270818f0f443d740c38b6a041204bc22d04e101c611e83008047008c449405b807200dc2b9843704f208a2018c4f3081a00c4468403980a2004c000805b00720096009802500a22ddc41683090002025c29087ef01da13cc02e8071005607ec3d1828302ae277c0fb83f90e9e091c0c484cf05560b241d480c280e3004c02dc6190fa10146309800080730e8c1328025804a01442158437074600dc0a181ed009e110c00080130c3203bc01c82b880a3000430980250542110c00080970a42004c07686190fa2099c0098001070e00ac0fd824702f2133c155803f05920ea409f40258542110c00080970a42004c0288497044a031c309802b01da1d3c3d18267004a022414181c10cb2016a028c4430002004c24b80010c32004c06380510e9e0644124873680a3048c04b80010822184c1508089074610f421d85b10026159401c87a300a207642ac81d70196107c0a3811d00e21aec38483c9079a171c2c4830d09da05fc1ab826700320a0c50040cb8112207c5fb86bb00e3227c55d825f0f75014604b80010822184c00982a101120e8c1b6828508f6051c40f8bf70d7618dc02d400180260004028823500e210dc22181ed030a01440388437088610ec0098039054e03ba038c0510ad2159400083a31435014602882270a2600041d182b904da) (ReplayFast.packedGroup 6 0x201fc4ab000100f62548000807705bc000403784ce0002018c501000100be29d8000805705b400040298b520002011c5a10001008628180008037169c00040198f46184c0704015877617a2007c00106f208ec0fe400d80020c2c5be40098966000601080010012003400984968013003c00480990052002400a83a30072064a00ac015003e003c00d8017020204ac1308492802f004c3d140158116003e0008619005203ea006c0010c26000430c80fb0116004c3a7801300120b943d18231000216c400d8493062a01bc02388430dfe11ac3f78039026d002600086130042000430c80fb001a0fcc01080010c3203ec0068009117e09340078017016a0cd400a8019026202cc23d4019801a008409e824103f605ec00083010db20b3c1d4805b0056113c1ec814b007e05dc0c540158432004c2e281e708ea0584227804d14f1003e010800d049204da004c021001a000430c80fb048207ec0048161005d002601080010c3203ec006824103f605ec00b80890822004c03587bb0fba1cbc2d8801b094a13b400c87ef001e002405c86d9103e072419683cb038a01d400a400980360c4c27684a500ae012c0e482bb001212ec29281128013000400d86d30db61a0c43e80090b122d5200cc24103f605ec0448411026e1414380852103920c0402788ff11d604745ee80a10032054c05d865d12dd005e00080210c3203ec045801e801b0004010800d0026092a006c029001a008c01080010c3203ec00f8231003600042d8801710861bfc235867d10c6055c00987ef0282006a006c00d0053184c00040238002184c011800104661e8a011c0010c260034000861900360084009801f0fa201640fd849304760a3c18087bb0e021c443f740218c2e0002008c23f0ac62412006c08b00021864005c2330fa10006036800100be00343e0801b0016008400880230f1e00a4083822d09f6086c4f58049000e046c47d805106fa0eac03381dc8053017c00d8021001600343e0801100461e3c00084f30c361f4439d80290216048c011878f077227ac2d28a1f096226ba014c4a5169e0c4c35d86b70cd2218c5ea84bb035a06ac07a40238e76033c04380a7071d0046000805f001a186c3e889eb0022012410d84fb045a001c08d88fb00a20df401183aa8023017c005802113d6004408580530cae04fc075401180be030c00687c10e4a002c010800100360f04018822b0022169408283e1085a035a008c22b0f1e041404880d2801b017c000800d045a086c30d87d113d6012403980070236045a006c05f003600840058725067200a439d8001082a00343c782370022048a016c02d01e500362d984ed02ae08c414185c700f20032014c029048a0182014c05f0002041c00089eb0052086c08a8036805300a401d822b041a00f44f1403b80be006c276800b00421e3c141815701860ce43928001020a100c430800d0b8d002e02a805f0016000c3c7400b800200ec02f80550042006c005829d0215002e39d823102ae27ac17587c100c608b40248073001603ca031c23109da04ba01dc0550076015414e810b0036008402f878f02ae0004082823f07c2018c3e08333085a03540f24063847e01861068904807b094c5da403b852e23e2010c0010c3e0154000801b02ca0b343c78095072613b401d873b019e10542078709113e18dc1068021008e1a2410e88a080431cec2768393019e103c37f88f510ba10543df872513d60aa4010810b034604ec0308a2317ce01f409a403b82ca1e3c16688d313d6041410683e1007a018c01d810a80c708fc04a809101a6214c3e0403d841a27ac09d81090079018618c815b1219015602a805f8c3e000202ac1070001014e2d185fb089228da01bc22d006e012610d8096808b08340dd4043855203b201ec22f04e2001c1298484807726bc1178271006f001c12984f6806703ac4d7822f013d00862d18194800729442d289eb09be17ea000c06d0026000c0108001000a017c3d18237041a256402e80330146086405a8123031a077c20c80b1181a0c6c0338063006d00ce08782ae8003008407c80030042006c02a81db0156012400080330c3a041404d809f0ad612b442186ff008a00f2000c02100aa012401d80030156076c00d805f0fba08fc08280af008607c4000809b0fde0ccc029809f09e602742b585c700c21bf4384815302b621b444f802f13fe09fc0f0807f01f9010e11f839f0106028c0214055922a000a01ec0550fdd00ce02e80038026000a008c0b71839000e01080030216004401e40038066042c55c801b0042017c40f823f0146138c00187ef085600a45948bb480070ce41898333000605ca02fc61d004101561d1809280a308b40a44033803600840858011006600f630e801e8067042c11f81050c3a00043f7803303b605a40de80a301a601dc5618051007900ce27983ff0b6a00ca028c26d00bd00060f88001036900ce2e383ff056607bc1a28069061100860098033008200cc03880510e7600843e4840700aa1e3c11b8217014b03741574055804201c43e88289003614ac01980510e76055c067832513be1f0427583a3015900ce03880510042006c08580fb0e761044052878f046e030405b88fb0066015460e87c081831cec3e480d10ba203743d3407180ba004c03880cb01bd02de12984668147)) (q (ReplayFast.packedGroup 5 0x33c3c7861b0091001e006802900b208640648070800700ac014821500d6012c01d4001801a002c2d9873b0e4a1efc00e800f0002042c208800301f600240448007024e0cd427889c313aa1bf438486ff01fe21b431b885d08fe083c0c68011079a288c1e4852f0a4e0eb42c2834707ee028405f80bd067a047c26b84db039a0a6a003c01d000e00a4035802b00fa0dbc1098159007200840da804d006a23ea004c003000200c4003802900d600ac004802500a1002603e82a106dd001e006801301dd000e006800b003a1cec000810b0006186c3e8802f01e202242d98031001200ac023804d00be0c3415688ef086e13c400382770f8208d40164009801a0004085801d0e76003c001878f0c36006401f80088007003401880150006041a00ac00d08221e3c30d8019011a008c078802f0bf604ec130803d00cd0006005800d001e1cec00e80010fa2006c03d83350f8204643e48027051200543c78033803a048a00ac00d00160754384889f010e2aec10580150f4d009e02e801b803a003c013801a800300340788449135e0834000822f009e053403c4027801a186c3e880f100c200cc029401b801a0a74083400f801a002c00780370e76015400d830d02161044044802706c2049c0b383cc804f003404480370c36235c3e886bb004605940d7889f0f1e2aec3d3400f801a010c3e88027006e00c4007404b83a600fc0478b48807700fc01d404980c21f4200ec00d0c32081200dc031003600dc0074019801a1e8c00287d0802b161c04f854d03c10046090801c801f00fc0af8048801b08ec01881fb00b5002e005801100c5002e008800d001e00540cf878f001601d425785eb0216033c00480fa8017005403f8015095e13e4021800b003201940d381a100960542032c0f10046158c00684af043a0a6408a8186801700542f5800a808703c4011804280c7158c0398237058500460088076802b005407040198ac612bc12884e0802b186400c40098122102c141800900d10036006806300ed0036070800d01e20192006c015001a001400cc613001e1f4200ac00f03a1003600c81bd09f6158c257801b0056196c0a8800d00da156400a81a080e708dc0394001818e000203fc0e5000101f6099800080f7063c00040798102000203bc07b00010196032800080eb0214000407383fa0002038ca4f000101be0c1800080db0e2c000406b81d20002034c4d90001019e06d800080c723b4000406197fe000202fc3710001016e4da800080b32b14000405782ba000202ac323000101464a68000809f1344000404d96ae0002004c009127d012e0b180008093132c0004047899a) (ReplayFast.packedGroup 2 0xde00340018001033a007400280450151001630e80008007000c00e80410066000430e80030002007c00280168007187c000c00d003a000411580cf00621e3c10680290056085400180070012004c0528055021a015a004c00d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478369 : (runProg 6 (evenMask 217) (s2478369,get4 s2478369 0) p2478369).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h60 h64 h81 h84 h91 h110 h120
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u83 := (R u91 (R u84 (R u81 Z945 81) 84) 91)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have good : Claims4 f s2478369 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z4121,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,(R u57 Z1242 57),Z2227,Z3251⟩,⟨Z447,Z1516,Z2424,Z3570⟩,⟨Z705,(R Z1657 u128 128),(R u120 (R u84 Z2686 84) 120),Z3860⟩,⟨(R u84 (R Z1020 u83 83) 84),(R u110 (R u101 Z1936 101) 110),(R u57 Z2924 57),Z4009⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4146,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u91 (R (R Z1389 u83 83) u89 89) 91),Z2256,Z3317⟩,⟨Z493,Z1538,(R Z2486 u128 128),Z3658⟩,⟨Z769,Z1752,Z2753,Z3903⟩,⟨(R Z1073 u69 69),(R u120 Z2051 120),(R u121 Z2977 121),Z4029⟩⟩,⟨⟨(R u7 Z306 7),(R u84 Z1431 84),(R u101 Z2320 101),Z3359⟩,⟨Z572,Z1568,(R Z2567 u58 58),Z3721⟩,⟨Z802,Z1834,(R u120 Z2793 120),Z3949⟩,⟨Z1126,Z2117,(R u121 Z3039 121),Z4067⟩⟩,⟨⟨(R u71 Z362 71),Z1500,(R u110 Z2375 110),Z3439⟩,⟨(R Z620 u5 5),(R u91 Z1597 91),(R Z2642 u83 83),Z3786⟩,⟨(R u84 (R u81 Z892 81) 84),(R u37 (R Z1888 u5 5) 37),Z2850,Z3970⟩,⟨(R u84 Z1209 84),Z2170,(R u121 Z3142 121),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4130,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1310 u58 58),Z2234,(R Z3259 u128 128)⟩,⟨Z453,Z1520,Z2434,Z3613⟩,⟨(R u7 Z723 7),(R u37 (R u1 Z1677 1) 37),(R u37 Z2703 37),Z3864⟩,⟨Z1025,(R u110 (R u101 Z1940 101) 110),(R u57 Z2928 57),Z4015⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4152,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u91 (R (R Z1393 u83 83) u89 89) 91),Z2264,Z3323⟩,⟨(R Z519 u27 27),Z1542,(R u121 Z2519 121),Z3689⟩,⟨Z787,(R (R Z1763 u66 66) u97 97),Z2770,Z3917⟩,⟨Z1089,(R u120 Z2057 120),(R u121 Z2981 121),Z4051⟩⟩,⟨⟨(R u71 Z320 71),Z1468,(R u110 Z2361 110),Z3385⟩,⟨Z577,Z1582,Z2588,Z3739⟩,⟨Z807,Z1844,Z2797,Z3953⟩,⟨(R u7 Z1135 7),(R (R Z2140 u46 46) u58 58),Z3105,Z4071⟩⟩,⟨⟨(R u71 Z368 71),Z1504,(R u110 Z2380 110),Z3458⟩,⟨(R (R Z651 u69 69) u73 73),(R u64 Z1610 64),(R Z2646 u83 83),Z3792⟩,⟨(R u84 Z901 84),(R u101 Z1895 101),(R u120 Z2889 120),Z3974⟩,⟨(R u120 (R u84 Z1215 84) 120),Z2195,(R u121 Z3150 121),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4134,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1314 u58 58),(R u60 Z2239 60),Z3263⟩,⟨Z459,Z1530,(R u110 Z2462 110),Z3619⟩,⟨(R u71 Z740 71),Z1724,(R u101 Z2732 101),Z3875⟩,⟨Z1051,(R u37 (R u7 Z1974 7) 37),(R u121 Z2932 121),Z4020⟩⟩,⟨⟨⟨Z264,Z4160,Z264,Z264⟩,(R u60 Z1410 60),(R Z2275 u124 124),Z3335⟩,⟨(R u91 Z538 91),Z1546,(R u121 (R u81 Z2532 81) 121),Z3707⟩,⟨Z794,Z1799,(R u120 Z2780 120),Z3937⟩,⟨Z1102,(R u57 Z2070 57),(R u60 (R u57 Z3000 57) 60),Z4056⟩⟩,⟨⟨(R u71 Z331 71),Z1472,(R u110 Z2367 110),Z3424⟩,⟨Z593,(R u91 Z1586 91),Z2592,Z3763⟩,⟨(R (R (R u81 Z859 81) u83 83) u89 89),Z1867,(R u120 Z2833 120),Z3959⟩,⟨(R u71 Z1163 71),(R u110 Z2148 110),(R u57 Z3112 57),Z4077⟩⟩,⟨⟨(R u1 Z389 1),Z1508,Z2394,Z3505⟩,⟨(R Z676 u46 46),(R u64 Z1625 64),(R u60 Z2655 60),Z3825⟩,⟨(R (R (R Z938 u17 17) u20 20) u27 27),Z1905,(R (R u120 Z2907 120) u128 128),Z3999⟩,⟨(R u120 (R u84 Z1221 84) 120),Z2219,Z3193,Z4113⟩⟩⟩,⟨⟨⟨⟨Z141,Z4140,Z141,Z141⟩,(R Z1338 u89 89),Z2250,(R u64 (R u60 Z3271 60) 64)⟩,⟨Z482,Z1534,(R u110 Z2472 110),Z3645⟩,⟨(R u71 Z749 71),Z1732,(R u101 Z2740 101),Z3883⟩,⟨Z1058,(R u101 (R u71 Z2000 71) 101),(R u121 Z2937 121),Z4025⟩⟩,⟨⟨Z289,(R u91 Z1423 91),(R u110 (R u101 Z2307 101) 110),Z3341⟩,⟨Z554,Z1552,Z2557,Z3713⟩,⟨Z798,Z1818,Z2788,Z3944⟩,⟨Z1122,(R u121 Z2093 121),(R u57 Z3013 57),Z4060⟩⟩,⟨⟨(R u7 Z335 7),(R Z1495 u89 89),(R u110 Z2371 110),Z3433⟩,⟨Z598,(R u91 Z1591 91),Z2616,Z3780⟩,⟨Z883,(R u37 Z1873 37),(R u120 Z2839 120),Z3965⟩,⟨(R u71 Z1175 71),(R u110 Z2156 110),(R u121 Z3132 121),Z4087⟩⟩,⟨⟨Z441,Z1512,Z2414,Z3564⟩,⟨(R u110 Z696 110),Z1646,(R u120 Z2679 120),Z3840⟩,⟨(R u84 Z1016 84),(R u101 Z1932 101),(R u57 Z2920 57),Z4005⟩,⟨(R u84 Z1225 84),Z2223,(R u110 Z3204 110),Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4123,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u57 Z1245 57),(R u60 Z2229 60),Z3255⟩,⟨Z450,Z1517,Z2427,Z3589⟩,⟨(R u7 Z716 7),(R Z1658 u128 128),(R u84 Z2689 84),Z3861⟩,⟨(R u84 (R Z1021 u83 83) 84),(R u101 Z1937 101),(R u57 Z2925 57),Z4010⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4147,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u91 (R Z1390 u89 89) 91),Z2258,Z3319⟩,⟨Z497,Z1539,Z2488,Z3663⟩,⟨Z770,Z1755,Z2758,Z3907⟩,⟨Z1076,(R u120 Z2054 120),(R u121 Z2978 121),Z4032⟩⟩,⟨⟨(R u7 Z315 7),Z1432,(R u110 Z2356 110),Z3375⟩,⟨Z573,(R Z1578 u27 27),Z2573,Z3722⟩,⟨Z803,Z1839,(R u120 Z2794 120),Z3950⟩,⟨Z1128,Z2126,(R u121 (R u91 Z3040 91) 121),Z4068⟩⟩,⟨⟨(R u71 Z365 71),Z1501,(R u110 Z2376 110),Z3446⟩,⟨Z628,(R u91 Z1598 91),(R Z2643 u83 83),Z3787⟩,⟨(R u84 (R u81 Z894 81) 84),(R u101 Z1889 101),Z2858,Z3971⟩,⟨Z1210,Z2191,(R u121 Z3143 121),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4131,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1311 u58 58),(R u60 Z2235 60),(R Z3260 u128 128)⟩,⟨Z455,Z1527,Z2435,Z3614⟩,⟨(R u71 Z733 71),(R u37 (R u1 Z1678 1) 37),(R u37 Z2710 37),Z3866⟩,⟨Z1032,(R u37 (R u7 Z1962 7) 37),(R (R u57 Z2929 57) u58 58),Z4016⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4153,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1394,Z2267,Z3327⟩,⟨(R u91 Z525 91),Z1543,(R u121 (R u81 Z2523 81) 121),Z3690⟩,⟨Z788,Z1765,Z2771,Z3921⟩,⟨Z1094,Z2059,(R u121 Z2982 121),Z4053⟩⟩,⟨⟨(R u71 Z321 71),Z1469,(R u110 Z2362 110),Z3386⟩,⟨Z579,Z1583,Z2589,Z3752⟩,⟨Z810,Z1849,Z2804,Z3954⟩,⟨(R u7 Z1139 7),(R Z2141 u58 58),(R u57 Z3106 57),Z4072⟩⟩,⟨⟨(R u71 Z369 71),Z1505,(R u110 Z2381 110),Z3488⟩,⟨Z652,(R u64 Z1616 64),Z2647,Z3821⟩,⟨(R u84 Z903 84),(R u101 Z1896 101),(R u120 Z2892 120),Z3975⟩,⟨(R u120 Z1217 120),Z2207,Z3158,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4135,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1335 u89 89),(R u60 Z2240 60),(R u64 (R u60 Z3265 60) 64)⟩,⟨Z460,Z1531,(R u110 Z2463 110),Z3620⟩,⟨(R u71 Z742 71),Z1726,(R u101 Z2734 101),Z3876⟩,⟨Z1053,(R u101 (R u71 Z1988 71) 101),(R u121 Z2933 121),Z4022⟩⟩,⟨⟨⟨Z267,Z4161,Z267,Z267⟩,(R u60 Z1413 60),Z2276,Z3337⟩,⟨(R (R Z541 u67 67) u73 73),Z1547,Z2541,Z3708⟩,⟨Z795,(R (R Z1813 u67 67) u97 97),(R u120 Z2781 120),Z3939⟩,⟨Z1106,(R u57 Z2074 57),(R u60 (R u57 Z3001 57) 60),Z4057⟩⟩,⟨⟨(R u71 Z332 71),Z1475,(R u110 Z2368 110),Z3425⟩,⟨Z595,Z1588,Z2593,Z3775⟩,⟨Z864,Z1868,(R u120 Z2834 120),Z3961⟩,⟨(R u71 Z1165 71),(R u110 Z2150 110),(R u57 Z3118 57),Z4078⟩⟩,⟨⟨(R u1 Z398 1),Z1509,Z2406,Z3506⟩,⟨(R Z677 u46 46),Z1627,(R u60 Z2661 60),Z3830⟩,⟨(R u84 Z1008 84),(R u37 Z1908 37),(R (R u120 Z2909 120) u128 128),Z4001⟩,⟨Z1222,Z2220,(R u110 Z3194 110),Z4114⟩⟩⟩,⟨⟨⟨⟨Z156,Z4141,Z156,Z156⟩,(R Z1339 u89 89),Z2251,(R u64 (R u60 Z3276 60) 64)⟩,⟨(R (R Z487 u66 66) u73 73),Z1535,(R u110 Z2474 110),Z3652⟩,⟨(R u71 Z751 71),Z1734,(R u101 Z2742 101),Z3895⟩,⟨(R u81 Z1062 81),Z2011,(R u121 Z2939 121),Z4026⟩⟩,⟨⟨Z293,(R u91 (R u84 Z1425 84) 91),(R u110 (R u101 Z2310 101) 110),Z3351⟩,⟨Z568,Z1553,(R Z2562 u58 58),Z3715⟩,⟨Z799,Z1821,(R u120 Z2790 120),Z3945⟩,⟨Z1123,(R u121 Z2096 121),(R u121 Z3036 121),Z4063⟩⟩,⟨⟨(R u7 Z340 7),(R Z1496 u89 89),(R u110 Z2372 110),Z3434⟩,⟨Z602,(R u91 Z1592 91),Z2618,Z3782⟩,⟨Z884,(R u37 Z1876 37),(R u120 Z2841 120),Z3966⟩,⟨(R Z1177 u83 83),(R u110 Z2161 110),(R u121 Z3136 121),Z4091⟩⟩,⟨⟨Z443,Z1513,Z2415,Z3566⟩,⟨(R u110 Z697 110),(R Z1654 u128 128),(R u120 (R u84 Z2680 84) 120),Z3854⟩,⟨(R u84 (R Z1017 u83 83) 84),(R u110 (R u101 Z1933 101) 110),(R u57 Z2921 57),Z4006⟩,⟨(R u120 (R u84 Z1226 84) 120),Z2224,(R Z3206 u128 128),Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z4128,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u57 Z1254 57),(R u60 Z2231 60),Z3257⟩,⟨Z451,Z1518,Z2430,Z3596⟩,⟨(R u7 Z719 7),(R u37 (R u1 Z1666 1) 37),(R u120 (R u84 Z2692 84) 120),Z3862⟩,⟨(R u84 Z1022 84),(R u101 Z1938 101),(R u57 Z2926 57),Z4011⟩⟩,⟨⟨⟨Z185,Z4148,Z185,Z185⟩,(R u91 (R (R Z1391 u83 83) u89 89) 91),Z2260,Z3321⟩,⟨Z500,Z1540,(R u57 Z2490 57),Z3665⟩,⟨Z771,(R (R Z1760 u66 66) u97 97),Z2760,Z3909⟩,⟨Z1082,Z2055,(R u121 Z2979 121),Z4033⟩⟩,⟨⟨(R u7 Z316 7),(R u84 Z1434 84),(R u110 Z2358 110),Z3382⟩,⟨Z574,(R u91 Z1580 91),Z2584,Z3724⟩,⟨Z804,Z1842,(R u120 Z2795 120),Z3951⟩,⟨Z1129,Z2132,(R u121 (R u91 Z3041 91) 121),Z4069⟩⟩,⟨⟨(R u71 Z366 71),Z1502,(R u110 Z2377 110),Z3452⟩,⟨Z635,Z1603,(R Z2644 u83 83),Z3789⟩,⟨(R u81 Z895 81),(R u101 Z1891 101),(R u120 Z2886 120),Z3972⟩,⟨(R u120 Z1212 120),Z2193,(R u121 Z3144 121),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4132,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1312 u58 58),(R u60 Z2237 60),(R Z3261 u128 128)⟩,⟨Z456,Z1528,(R u64 Z2445 64),Z3615⟩,⟨(R u71 Z736 71),Z1712,(R u37 Z2712 37),Z3868⟩,⟨Z1038,(R u37 (R u7 Z1971 7) 37),(R u121 Z2930 121),Z4018⟩⟩,⟨⟨⟨Z247,Z4156,Z247,Z247⟩,Z1406,(R Z2270 u124 124),Z3331⟩,⟨Z526,Z1544,(R u121 Z2525 121),Z3691⟩,⟨Z790,Z1773,Z2772,Z3927⟩,⟨Z1095,Z2064,(R Z2998 u124 124),Z4054⟩⟩,⟨⟨(R u71 Z322 71),Z1470,(R u110 Z2365 110),Z3388⟩,⟨Z581,(R u91 Z1584 91),Z2590,Z3756⟩,⟨(R u81 (R u65 Z843 65) 81),Z1865,Z2806,Z3955⟩,⟨(R u7 Z1148 7),(R (R Z2143 u46 46) u58 58),(R u57 Z3110 57),Z4073⟩⟩,⟨⟨(R u71 Z370 71),Z1506,Z2382,Z3500⟩,⟨Z673,(R u64 Z1619 64),(R u60 Z2649 60),Z3823⟩,⟨(R u84 Z905 84),(R u101 Z1901 101),(R u120 Z2897 120),Z3978⟩,⟨(R u84 Z1219 84),Z2217,(R u64 Z3173 64),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4138,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1336 u89 89),(R u60 Z2242 60),(R u64 Z3268 64)⟩,⟨Z478,Z1532,(R u110 Z2465 110),Z3632⟩,⟨(R u71 Z746 71),Z1728,(R u101 Z2736 101),Z3877⟩,⟨(R u81 Z1054 81),(R u101 (R u71 Z1997 71) 101),(R u121 Z2935 121),Z4023⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4167,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u91 Z1421 91),(R Z2299 u46 46),Z3338⟩,⟨Z546,Z1550,Z2544,Z3710⟩,⟨Z796,(R (R Z1814 u67 67) u97 97),(R u120 Z2783 120),Z3941⟩,⟨Z1111,(R u57 Z2076 57),(R u60 (R u57 Z3002 57) 60),Z4058⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1477,(R u110 Z2369 110),Z3427⟩,⟨Z596,Z1589,Z2594,Z3776⟩,⟨Z881,Z1869,(R u120 Z2836 120),Z3962⟩,⟨(R u71 Z1169 71),(R u110 Z2154 110),(R u57 Z3123 57),Z4079⟩⟩,⟨⟨Z410,Z1510,Z2409,Z3534⟩,⟨(R Z678 u46 46),Z1634,(R u120 Z2674 120),Z3833⟩,⟨(R u84 Z1009 84),(R u37 Z1911 37),(R (R u120 Z2910 120) u128 128),Z4002⟩,⟨(R u120 Z1223 120),Z2221,(R u110 Z3201 110),Z4115⟩⟩⟩,⟨⟨⟨⟨Z159,Z4142,Z159,Z159⟩,(R u91 Z1386 91),Z2253,(R u64 (R u60 Z3277 60) 64)⟩,⟨(R (R Z488 u66 66) u73 73),Z1536,(R u110 Z2476 110),Z3653⟩,⟨Z758,Z1749,(R u101 Z2746 101),Z3897⟩,⟨Z1064,(R Z2035 u56 56),(R u121 Z2940 121),Z4027⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R u91 Z1426 91),(R u110 (R u101 Z2311 101) 110),Z3352⟩,⟨Z569,Z1555,(R Z2563 u58 58),Z3716⟩,⟨Z800,Z1822,(R u120 Z2791 120),Z3946⟩,⟨Z1124,(R u121 Z2102 121),(R u121 Z3037 121),Z4064⟩⟩,⟨⟨(R u7 Z341 7),(R Z1498 u89 89),(R u110 Z2373 110),Z3436⟩,⟨Z605,Z1594,Z2620,Z3783⟩,⟨(R (R Z887 u17 17) u20 20),(R u37 Z1879 37),Z2843,Z3968⟩,⟨Z1182,(R u110 Z2162 110),(R u121 Z3137 121),Z4099⟩⟩,⟨⟨Z444,Z1514,Z2418,Z3568⟩,⟨(R u110 Z698 110),(R Z1655 u128 128),(R u84 Z2683 84),Z3858⟩,⟨(R u84 (R Z1018 u83 83) 84),(R u101 Z1934 101),(R u57 Z2922 57),Z4007⟩,⟨(R u120 (R u84 Z1227 84) 120),Z2225,Z3211,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z39 1),Z4129,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1288,(R u60 Z2233 60),(R Z3258 u128 128)⟩,⟨Z452,Z1519,Z2432,Z3609⟩,⟨(R u7 Z720 7),(R u37 (R u1 Z1672 1) 37),Z2700,Z3863⟩,⟨Z1023,(R u110 (R u101 Z1939 101) 110),(R u57 Z2927 57),Z4012⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4151,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u91 (R Z1392 u83 83) 91),Z2262,Z3322⟩,⟨(R Z514 u27 27),Z1541,(R u121 Z2516 121),Z3670⟩,⟨Z785,(R (R Z1761 u66 66) u97 97),Z2762,Z3915⟩,⟨Z1088,(R u120 Z2056 120),(R u121 Z2980 121),Z4050⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u84 Z1437 84),(R u110 Z2359 110),Z3384⟩,⟨Z576,Z1581,Z2586,Z3733⟩,⟨Z806,Z1843,Z2796,Z3952⟩,⟨(R u7 Z1132 7),(R (R Z2138 u46 46) u58 58),(R u60 (R Z3076 u58 58) 60),Z4070⟩⟩,⟨⟨(R u71 Z367 71),Z1503,(R u110 Z2378 110),Z3456⟩,⟨(R (R Z647 u69 69) u73 73),Z1606,(R Z2645 u83 83),Z3791⟩,⟨(R u81 Z899 81),(R u101 Z1892 101),(R u120 Z2888 120),Z3973⟩,⟨(R u84 Z1213 84),Z2194,(R u121 Z3149 121),Z4106⟩⟩⟩,⟨⟨⟨⟨Z61,Z4133,Z61,Z61⟩,(R Z1313 u58 58),Z2238,(R Z3262 u128 128)⟩,⟨Z458,Z1529,(R Z2457 u46 46),Z3616⟩,⟨(R u71 Z739 71),Z1723,(R u101 Z2729 101),Z3874⟩,⟨(R u81 Z1050 81),(R u37 (R u7 Z1973 7) 37),(R u121 Z2931 121),Z4019⟩⟩,⟨⟨⟨Z261,Z4157,Z261,Z261⟩,(R u60 Z1407 60),(R Z2273 u124 124),Z3333⟩,⟨(R u91 Z529 91),Z1545,(R u121 (R u81 Z2529 81) 121),Z3696⟩,⟨Z791,Z1787,Z2773,Z3935⟩,⟨Z1097,(R u57 Z2067 57),Z2999,Z4055⟩⟩,⟨⟨(R u71 Z330 71),Z1471,(R u110 Z2366 110),Z3410⟩,⟨Z583,(R u91 Z1585 91),Z2591,Z3762⟩,⟨(R u81 (R u65 Z847 65) 81),Z1866,(R Z2830 u56 56),Z3958⟩,⟨(R u71 Z1158 71),(R u110 Z2144 110),(R u57 Z3111 57),Z4074⟩⟩,⟨⟨Z386,Z1507,Z2388,Z3501⟩,⟨(R Z675 u46 46),(R u64 Z1624 64),Z2650,Z3824⟩,⟨Z908,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R u120 Z2906 120) u128 128),Z3979⟩,⟨(R u84 Z1220 84),Z2218,(R (R Z3183 u46 46) u58 58),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4139,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1337 u89 89),(R u60 Z2243 60),(R u64 (R u60 Z3270 60) 64)⟩,⟨Z479,Z1533,Z2470,Z3644⟩,⟨(R u71 Z748 71),Z1729,(R u101 Z2738 101),Z3881⟩,⟨(R u81 Z1056 81),(R u101 (R u71 Z1999 71) 101),(R u121 Z2936 121),Z4024⟩⟩,⟨⟨Z287,(R u91 (R u84 Z1422 84) 91),(R u110 (R u101 Z2304 101) 110),Z3339⟩,⟨Z547,Z1551,Z2548,Z3712⟩,⟨Z797,(R (R Z1817 u67 67) u97 97),Z2784,Z3942⟩,⟨Z1120,(R u57 Z2080 57),(R u57 Z3010 57),Z4059⟩⟩,⟨⟨Z334,(R Z1494 u89 89),(R u110 Z2370 110),Z3432⟩,⟨Z597,(R u91 Z1590 91),Z2615,Z3778⟩,⟨Z882,Z1870,(R u120 Z2837 120),Z3964⟩,⟨(R u71 Z1171 71),(R u110 Z2155 110),(R u57 Z3124 57),Z4081⟩⟩,⟨⟨Z440,Z1511,Z2411,Z3563⟩,⟨Z689,Z1635,(R u84 Z2677 84),Z3835⟩,⟨(R u84 Z1012 84),(R u37 Z1912 37),(R (R u120 Z2911 120) u128 128),Z4003⟩,⟨(R u120 Z1224 120),Z2222,(R u110 Z3203 110),Z4116⟩⟩⟩,⟨⟨⟨⟨(R Z162 u20 20),Z4145,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u91 (R (R Z1388 u83 83) u89 89) 91),Z2254,(R u64 (R u60 Z3283 60) 64)⟩,⟨(R (R Z491 u66 66) u73 73),Z1537,Z2479,Z3656⟩,⟨Z759,Z1750,Z2748,Z3901⟩,⟨(R u81 Z1067 81),(R u120 Z2049 120),(R u121 (R Z2945 u89 89) 121),Z4028⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u91 (R u84 Z1428 84) 91),(R u101 Z2317 101),Z3357⟩,⟨Z570,Z1556,(R Z2565 u58 58),Z3718⟩,⟨Z801,Z1828,(R u120 Z2792 120),Z3948⟩,⟨Z1125,(R (R Z2112 u73 73) u97 97),(R u121 (R u91 Z3038 91) 121),Z4065⟩⟩,⟨⟨(R u71 Z361 71),(R Z1499 u89 89),(R u110 Z2374 110),Z3437⟩,⟨Z609,Z1595,Z2641,Z3784⟩,⟨(R u84 (R u81 Z891 81) 84),(R u37 Z1880 37),Z2847,Z3969⟩,⟨Z1184,Z2167,(R u121 Z3138 121),Z4101⟩⟩,⟨⟨Z446,Z1515,Z2420,Z3569⟩,⟨Z699,(R Z1656 u128 128),(R u120 Z2685 120),Z3859⟩,⟨(R u84 (R Z1019 u83 83) 84),(R u101 Z1935 101),(R u57 Z2923 57),Z4008⟩,⟨(R u120 Z1228 120),(R u60 Z2226 60),Z3237,Z4120⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478369 ok2478369)
