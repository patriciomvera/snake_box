import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2225677 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362894422) (lf 57349) (lf 57349)) (lf 100616656707747) (lf 102762974726248130400632852) (lf 3490077)) (node (lf 253969) (lf 11879653521) (lf 53332555702301) (lf 3539287)) (node (lf 47832446984211) (lf 12953559197) (lf 57731273498697) (lf 819207)) (node (lf 86441664369572614550798358) (lf 116561454579844) (lf 70927023825007) (lf 14227767340))) (node (node (node (lf 872488965) (lf 16644636744) (lf 872488965) (lf 872488965)) (lf 97318121808009) (lf 1777753) (lf 3473717)) (node (lf 2214731785) (lf 103915996881045) (lf 140202833862875) (lf 3424615)) (node (lf 1677910025) (lf 140200686117039) (lf 69826438324327) (lf 10201194520)) (node (lf 53330676293657) (lf 128107668906181) (lf 17249067201) (lf 123157382692916))) (node (node (node (lf 73735) (lf 14227898452) (lf 73735) (lf 73735)) (lf 11068316686594672508964) (lf 119311441666201) (lf 3375425)) (node (lf 84672462880915) (lf 3691421737) (lf 123709622460577) (lf 3252619)) (node (lf 1269787) (lf 8657575997) (lf 958563) (lf 109961632350236)) (node (lf 7084274890716363292816) (lf 5436448781) (lf 3195139) (lf 126456051843126))) (node (node (node (lf 92918464454789) (lf 16644882534) (lf 92918464454789) (lf 92918464454789)) (lf 12819226795) (lf 9150593986187843141784) (lf 3342667)) (node (lf 117110136283283) (lf 1548349) (lf 107598678058756990325784612) (lf 1105964)) (node (lf 1286173) (lf 565315) (lf 2089175) (lf 11274936360)) (node (lf 55528894308389) (lf 12396576851988690042896) (lf 3244303) (lf 109964048269376)))) (node (node (node (node (lf 9518817198302440767492) (lf 15435874371) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875314855) (lf 121510599237781) (lf 3391779)) (node (lf 9961593105864873607174) (lf 3959857203) (lf 14832853149) (lf 3408225)) (node (lf 87421443301523) (lf 69823350956087) (lf 16712016103) (lf 2031751)) (node (lf 14966595743) (lf 127008023060679) (lf 14093889002893577404510) (lf 15435874348))) (node (node (node (lf 2483200005) (lf 14362001487) (lf 2483200005) (lf 2483200005)) (lf 1044931881915957384) (lf 53332287348809) (lf 3408183)) (node (lf 10805715081) (lf 103366241058964) (lf 9371954918371161129118) (lf 3441003)) (node (lf 119307280507029) (lf 140200551866543) (lf 17114718383) (lf 123155503644696)) (node (lf 106113677910169) (lf 128107668906121) (lf 17249067201) (lf 139650057355316))) (node (node (node (lf 1122439) (lf 123159664394326) (lf 1122439) (lf 1122439)) (lf 1433647) (lf 123709622493337) (lf 3522881)) (node (lf 15944596496389) (lf 3691323417) (lf 9445746397716005126304) (lf 3416479)) (node (lf 50031738724379) (lf 106115691421873) (lf 1007667) (lf 123155772080156)) (node (lf 2886000675) (lf 663631) (lf 3350935) (lf 13087752250))) (node (node (lf 92919001391241) (lf 8781505959783715651750) (lf 6107586587) (lf 3211601)) (node (lf 99516071190661) (lf 33539064504349) (lf 61029808365639) (lf 12483354682)) (node (lf 85837127663781805736280084) (lf 1614019) (lf 1761463) (lf 123156577386536)) (node (lf 99517145063587) (lf 14027399313) (lf 3408145) (lf 117660629778496)))) (node (node (node (node (lf 1597573) (lf 17047249022) (lf 1597573) (lf 1597573)) (lf 2751782949) (lf 120960574849172) (lf 3522857)) (node (lf 1695889) (lf 3691405331) (lf 1826911) (lf 3375461)) (node (lf 118208171548823) (lf 69823216705567) (lf 128108608430249) (lf 10200907800)) (node (lf 14966579351) (lf 1646665) (lf 14093884496544365527102) (lf 102266661453876))) (node (node (node (lf 11074084997) (lf 1695844) (lf 11074084997) (lf 11074084997)) (lf 32438613270563) (lf 53332287332377) (lf 3178809)) (node (lf 14027071633) (lf 4228309031) (lf 53332690051153) (lf 3285391)) (node (lf 88520954912905) (lf 7084410014100092207262) (lf 2105577) (lf 139648178307096)) (node (lf 106113677893785) (lf 8560262138234951729288) (lf 2105569) (lf 13087719478))) (node (node (node (lf 1122313) (lf 139652339056726) (lf 1122313) (lf 1122313)) (lf 4228243495) (lf 136904298930377) (lf 3408201)) (node (lf 29139004465157) (lf 4362412057) (lf 7181475939) (lf 3441023)) (node (lf 102815008792731) (lf 141300197728433) (lf 7852564565) (lf 11274649640)) (node (lf 11476983971) (lf 1712335) (lf 3514795) (lf 117660227125306))) (node (node (lf 6198790635083801870468) (lf 26941055115281) (lf 14967070875) (lf 3473749)) (node (lf 117110136348821) (lf 35738221912093) (lf 13208364209916567142438) (lf 13422362631)) (node (lf 121506840682645) (lf 55531042054213) (lf 8523833435) (lf 139649252048936)) (node (lf 1368103) (lf 6107603027) (lf 3227927) (lf 16644571200)))) (node (node (node (node (lf 1597587) (lf 117661166649416) (lf 1597587) (lf 1597587)) (lf 97318121824421) (lf 12617996333166656897046) (lf 3522861)) (node (lf 1695903) (lf 3557187621) (lf 69825498701855) (lf 3506533)) (node (lf 7896026205551422750854) (lf 106115691405471) (lf 136904835670185) (lf 105563317338136)) (node (lf 53328528777241) (lf 99135754527527676485861384) (lf 70927023611969) (lf 12080242740))) (node (node (node (lf 13221601413) (lf 17046683727) (lf 13221601413) (lf 13221601413)) (lf 11678343330) (lf 123709622509769) (lf 3391803)) (node (lf 1812127763) (lf 105015642742935) (lf 106390194929471084095537184) (lf 3391859)) (node (lf 972865490711134356) (lf 9371806279240076607646) (lf 15638077617) (lf 100066027552796)) (node (lf 106113677861009) (lf 12175328519692063703106) (lf 17249018049) (lf 116560447045686))) (node (node (node (lf 40133852209157) (lf 139653010145376) (lf 40133852209157) (lf 40133852209157)) (lf 11879702695) (lf 9150593986187843240136) (lf 3162443)) (node (lf 86321931657363) (lf 94905178115550791936065562) (lf 57731139264581) (lf 10201653272)) (node (lf 120407194820755) (lf 1153027620231151792) (lf 2040039) (lf 105564391079976)) (node (lf 29140078338083) (lf 1712209) (lf 3178761) (lf 16644522042))) (node (node (lf 24740957888517) (lf 11879702697) (lf 53332555816989) (lf 3408215)) (node (lf 1237015) (lf 12685107381) (lf 131407143297191) (lf 14228185172)) (node (lf 8117414157133615939724) (lf 46734412128261) (lf 2105533) (lf 12885426220)) (node (lf 56628540137507) (lf 1744981) (lf 3195163) (lf 1695939))))) (node (node (node (node (node (lf 155653) (lf 15033983072) (lf 155653) (lf 155653)) (lf 127004935774371) (lf 102762974708232082422267924) (lf 3522845)) (node (lf 385041) (lf 12953460881) (lf 51132995575837) (lf 3359067)) (node (lf 47832447049751) (lf 12685058205) (lf 57731273498665) (lf 1106020)) (node (lf 10805829787) (lf 1630279) (lf 70927023824991) (lf 14362001452))) (node (node (node (lf 1409359877) (lf 139651399532616) (lf 1409359877) (lf 1409359877)) (lf 792726454291169416) (lf 53332287348821) (lf 3506485)) (node (lf 3288473609) (lf 12617949348) (lf 123710025195679) (lf 3457383)) (node (lf 84628054144109948558278664) (lf 140200686117023) (lf 69826438291503) (lf 13892780056)) (node (lf 53330676293649) (lf 119310502109321) (lf 17249067257) (lf 12080414772))) (node (node (node (lf 188423) (lf 126458065109076) (lf 188423) (lf 188423)) (lf 11068316686594672508940) (lf 136903762043033) (lf 3408193)) (node (lf 1220629) (lf 3691421721) (lf 141302345375905) (lf 3449251)) (node (lf 17044376608787) (lf 4362477601) (lf 958547) (lf 13892812828)) (node (lf 8264866511433774596240) (lf 6241755205) (lf 3219847) (lf 16644489270))) (node (node (node (lf 92919001325701) (lf 139653412798566) (lf 92919001325701) (lf 92919001325701)) (lf 12819226791) (lf 1794139) (lf 3440973)) (node (lf 86321931657349) (lf 35738222026805) (lf 13134604253569890156580) (lf 12080701492)) (node (lf 15944730714125) (lf 581699) (lf 2089143) (lf 13892911144)) (node (lf 29140078338053) (lf 12396644407632502292496) (lf 3260687) (lf 12885549120)))) (node (node (node (node (lf 1106053) (lf 15436636262) (lf 1106053) (lf 1106053)) (lf 6715398561535624495238) (lf 120960776315076) (lf 3211559)) (node (lf 1187975) (lf 3557187619) (lf 15101305045) (lf 3440993)) (node (lf 100615582834835) (lf 69823350956079) (lf 15638257865) (lf 17046757502)) (node (lf 10671579287) (lf 7896134315035445444742) (lf 14093889002893577404478) (lf 2031660))) (node (node (node (lf 4630814725) (lf 14362992726) (lf 4630814725) (lf 4630814725)) (lf 1044931881915941000) (lf 53332287348761) (lf 3473719)) (node (lf 11879456905) (lf 1499191) (lf 9371954918370892693662) (lf 3457387)) (node (lf 88520954929289) (lf 140200551866527) (lf 1144045712428351662) (lf 10201366552)) (node (lf 123705863954585) (lf 8560262142083443769540) (lf 2105593) (lf 102266795671606))) (node (node (node (lf 1237127) (lf 14362116182) (lf 1237127) (lf 1237127)) (lf 3288719403) (lf 136903762026697) (lf 3547567)) (node (lf 29139004497941) (lf 4362510377) (lf 9445746397715736690848) (lf 3359103)) (node (lf 10404224882845128286226) (lf 141300197744829) (lf 811091) (lf 126454307012636)) (node (lf 87650737709102135901454371) (lf 647239) (lf 3416479) (lf 109963645616186))) (node (node (lf 110511187435657) (lf 1450033) (lf 104576584825608357357961242) (lf 3375445)) (node (lf 117108257235077) (lf 33539064438813) (lf 13208364209916567371846) (lf 12885426183)) (node (lf 85837127663781805736230924) (lf 1630403) (lf 17249018073) (lf 11275108392)) (node (lf 99517145063557) (lf 15101206673) (lf 3490065) (lf 123158187999296)))) (node (node (node (node (lf 1204359) (lf 13422420040) (lf 1204359) (lf 1204359)) (lf 22542605918217) (lf 990910679573102740) (lf 3195179)) (node (lf 1302663) (lf 3959840803) (lf 53332690034775) (lf 3391845)) (node (lf 118209782161559) (lf 96114251522628260181950494) (lf 16712016073) (lf 98966247473176)) (node (lf 14966841503) (lf 99135754527527676485877828) (lf 17114718399) (lf 105565196386356))) (node (node (node (lf 13221568645) (lf 15436734566) (lf 13221568645) (lf 13221568645)) (lf 58827831877675) (lf 48933972287513) (lf 3211577)) (node (lf 14027202705) (lf 4228309015) (lf 53332690018385) (lf 3342703)) (node (lf 119307280490633) (lf 9371810785588751548590) (lf 1908913) (lf 92369446043676)) (node (lf 123705863938201) (lf 8560262142083443769480) (lf 2105537) (lf 109963377180726))) (node (node (node (lf 13745036271621) (lf 15033204832) (lf 13745036271621) (lf 13745036271621)) (lf 7449468967) (lf 123709622395033) (lf 3424585)) (node (lf 46731190509573) (lf 1405152774043533336) (lf 6778806307) (lf 3473791)) (node (lf 120407194837147) (lf 141300197728417) (lf 7852564533) (lf 98967321215016)) (node (lf 93469629776035) (lf 1695943) (lf 3522821) (lf 123157785346106))) (node (node (lf 7379382255801213173892) (lf 35737416605713) (lf 122060556427418) (lf 3490133)) (node (lf 117110136283269) (lf 33538661785629) (lf 13208364209366475784230) (lf 13422878792)) (node (lf 103914386137229) (lf 46734143692805) (lf 8523833403) (lf 12080021548)) (node (lf 30239321546787) (lf 5704933395) (lf 3277079) (lf 139650862661696)))) (node (node (node (node (lf 1597603) (lf 123158724870216) (lf 1597603) (lf 1597603)) (lf 92919941079177) (lf 12617969311018801217558) (lf 3309873)) (node (lf 1695919) (lf 3557187605) (lf 69825364451415) (lf 3539301)) (node (lf 1253401) (lf 106115691372719) (lf 1117020816129196200) (lf 10201096216)) (node (lf 35736342732817) (lf 119311039013063) (lf 17249067257) (lf 13893009460))) (node (node (node (lf 11074183301) (lf 17047347326) (lf 11074183301) (lf 11074183301)) (lf 12483674283) (lf 136904298930391) (lf 3440955)) (node (lf 10134659219) (lf 12282290327) (lf 106390194929471083827036192) (lf 3424627)) (node (lf 972861642219094152) (lf 1581121) (lf 17248690353) (lf 102265050841116)) (node (lf 123705863905425) (lf 1794255) (lf 141303956119745) (lf 117659958689846))) (node (node (node (lf 40134925950981) (lf 15435874404) (lf 40134925950981) (lf 40134925950981)) (lf 12819243183) (lf 8265118743802991411352) (lf 3195211)) (node (lf 99516071190675) (lf 104466222637226) (lf 13134604255219359170628) (lf 10470088732)) (node (lf 837756402579759250) (lf 1153027620231151776) (lf 2040023) (lf 11274838056)) (node (lf 55528357404707) (lf 53331750395977) (lf 3293449) (lf 139650460008506))) (node (node (lf 42334217805837) (lf 12953460911) (lf 51133398294557) (lf 3424599)) (node (lf 47830433718291) (lf 12685107357) (lf 15503777959) (lf 14362001415)) (node (lf 8117414157133615890572) (lf 55531042021381) (lf 1810621) (lf 1597484)) (node (lf 56628540203047) (lf 46734814781461) (lf 3375389) (lf 14227767363))))) (node (node (node (node (node (lf 286725) (lf 819267) (lf 286725) (lf 286725)) (lf 100617059377319) (lf 102762974726246480931749908) (lf 3522847)) (node (lf 647185) (lf 864788446912512144) (lf 15101305051) (lf 3318163)) (node (lf 84022336846697872777953286) (lf 1564735) (lf 57731273269289) (lf 15436144742)) (node (lf 10805829783) (lf 56630687899719) (lf 70927023726687) (lf 15033172012))) (node (node (node (lf 2483101701) (lf 14227767375) (lf 2483101701) (lf 2483101701)) (lf 1044931881915957412) (lf 48934106603593) (lf 3522869)) (node (lf 5435957257) (lf 12617949332) (lf 123710025162911) (lf 3506535)) (node (lf 88520954929301) (lf 105015911309487) (lf 13503516619794991923246) (lf 116558433779736)) (node (lf 88521357631641) (lf 128106595131529) (lf 141304358969569) (lf 126455917625396))) (node (node (node (lf 319495) (lf 16644735060) (lf 319495) (lf 319495)) (lf 11068316684945203691532) (lf 123709622493385) (lf 3440961)) (node (lf 29139004465171) (lf 4362526761) (lf 9445746397716005191888) (lf 3187075)) (node (lf 32437673631771) (lf 8657575985) (lf 1007715) (lf 116558702215196)) (node (lf 8265006124671624773776) (lf 5167947789) (lf 3227907) (lf 139650191573046))) (node (node (node (lf 110511187370117) (lf 17047683198) (lf 110511187370117) (lf 110511187370117)) (lf 16040452263) (lf 6241869851) (lf 3457357)) (node (lf 99516339658901) (lf 35738222026781) (lf 13134604255219358924836) (lf 12214255623)) (node (lf 51129237069845) (lf 680003) (lf 1892567) (lf 116559507521576)) (node (lf 55528894341157) (lf 15101206729) (lf 3293455) (lf 13893107776)))) (node (node (node (node (lf 1204357) (lf 2031683) (lf 1204357) (lf 1204357)) (lf 8486322024707295297670) (lf 120960776315028) (lf 3260711)) (node (lf 1302673) (lf 3557187603) (lf 15101304989) (lf 3490145)) (node (lf 118207768879251) (lf 69823350956063) (lf 15638257833) (lf 85772107743256)) (node (lf 12819095707) (lf 8486430125394151096454) (lf 14093889002893577273406) (lf 17046683692))) (node (node (node (lf 78582687194285503361908741) (lf 15034081376) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1400875) (lf 48934106505241) (lf 3506487)) (node (lf 14026940553) (lf 3691405351) (lf 9371950412022486253726) (lf 3539307)) (node (lf 119307817394327) (lf 140200551833775) (lf 1958097) (lf 126454038577176)) (node (lf 123708011454623) (lf 7969930299079227113608) (lf 17249018081) (lf 105565330604086))) (node (node (node (lf 1368199) (lf 126458199326806) (lf 1368199) (lf 1368199)) (lf 3288719399) (lf 119311307448473) (lf 3260743)) (node (lf 46731190542357) (lf 4362510361) (lf 9445746396616225063072) (lf 3383707)) (node (lf 10404368998033204142098) (lf 141300197744801) (lf 679987) (lf 16644276252)) (node (lf 11208532131) (lf 778319) (lf 3449251) (lf 13893058618))) (node (node (lf 110512261177481) (lf 35737416622125) (lf 14967087323) (lf 3391829)) (node (lf 117110136316053) (lf 35738221977645) (lf 13208364209916567371814) (lf 12886007872)) (node (lf 103914654638235) (lf 1613893) (lf 140754200363224) (lf 126455112319016)) (node (lf 92370051022980) (lf 1008921229322158224) (lf 3162391) (lf 12885721152)))) (node (node (node (node (lf 1335431) (lf 13893173320) (lf 1335431) (lf 1335431)) (lf 2751782921) (lf 1761367) (lf 3440941)) (node (lf 1433735) (lf 3959840787) (lf 69825498701915) (lf 3424613)) (node (lf 100615985488019) (lf 106115691405495) (lf 16712016041) (lf 100065759117336)) (node (lf 1318945) (lf 99135754527523827993837576) (lf 1153061708313116862) (lf 13087703092))) (node (node (node (lf 10000375941) (lf 2031695) (lf 10000375941) (lf 10000375941)) (lf 10994736881380318601250) (lf 119311441764553) (lf 3277113)) (node (lf 7674638256168252833928) (lf 3691307031) (lf 106390194929471084095537232) (lf 3482023)) (node (lf 119307817394313) (lf 9371810785588751548574) (lf 2105521) (lf 10469343260)) (node (lf 106113677893777) (lf 8560262142083443753096) (lf 17248821441) (lf 12214460470))) (node (node (node (lf 22541129293829) (lf 126458870415456) (lf 22541129293829) (lf 22541129293829)) (lf 7449600047) (lf 136904298930329) (lf 3457353)) (node (lf 46732801187861) (lf 94905178124558541550665770) (lf 7181492323) (lf 3506559)) (node (lf 120409073885339) (lf 141300197630113) (lf 7852433461) (lf 100066832859176)) (node (lf 1351717) (lf 1827023) (lf 3547567) (lf 12483067962))) (node (node (lf 7379454313395251101828) (lf 11215841098488869093392) (lf 1810525) (lf 3539285)) (node (lf 7822122132367603810436) (lf 106115557187765) (lf 16040911047) (lf 1695879)) (node (lf 121508719730837) (lf 55530236715013) (lf 8255266875) (lf 12214255660)) (node (lf 56627600613411) (lf 6107619411) (lf 3375385) (lf 13422362691)))) (node (node (node (node (lf 873787397950718084) (lf 13422592072) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104447402149) (lf 12617996333166656798742) (lf 3375413)) (node (lf 927837191354318982) (lf 3557072917) (lf 69825364418591) (lf 3359079)) (node (lf 13745439023113) (lf 106115691372703) (lf 13355992209000575549482) (lf 13087473688)) (node (lf 53328528777233) (lf 114912455614601) (lf 2105599) (lf 116560312827956))) (node (node (node (lf 13221666949) (lf 117661971955796) (lf 13221666949) (lf 13221666949)) (lf 12483649698) (lf 123709622509721) (lf 3522875)) (node (lf 10403094675) (lf 104465886920854) (lf 106390194929469984315408416) (lf 3473779)) (node (lf 972865490711134344) (lf 4362592305) (lf 1153052362061512880) (lf 105563585773596)) (node (lf 123708011454617) (lf 14631420098) (lf 17248821441) (lf 123157516910646))) (node (node (node (lf 40134926016521) (lf 2031716) (lf 40134926016521) (lf 40134926016521)) (lf 16040468655) (lf 9150593986187843240088) (lf 3244363)) (node (lf 117108257235091) (lf 104466222637210) (lf 13134604255219359170596) (lf 11274616839)) (node (lf 981871590655615122) (lf 1153027620231053472) (lf 2039991) (lf 13087604776)) (node (lf 29140078370853) (lf 53331750395921) (lf 3162383) (lf 12885450816))) (node (node (lf 9664831620) (lf 106114751733905) (lf 53332555767885) (lf 3473751)) (node (lf 47830836387863) (lf 106115557138589) (lf 1071984270166769830) (lf 14362402902)) (node (lf 1302559) (lf 117111478853765) (lf 17181671612) (lf 13422362668)) (node (lf 88858040197222780681601030) (lf 102762974726248130400632900) (lf 3391773) (lf 14228676692))))) (node (node (node (node (node (lf 548869) (lf 1597540) (lf 548869) (lf 548869)) (lf 127005338443943) (lf 102762974726248130400518164) (lf 3359011)) (node (lf 385055) (lf 3691421747) (lf 14832853205) (lf 3375457)) (node (lf 84023517438318590189256710) (lf 69823350956091) (lf 57731139051561) (lf 2031623)) (node (lf 12819112095) (lf 98530627489893313900199942) (lf 69827243663455) (lf 819244))) (node (node (node (lf 4630585349) (lf 14228774996) (lf 4630585349) (lf 4630585349)) (lf 1044928033423917192) (lf 48934106603545) (lf 3359031)) (node (lf 82209907429036952849055752) (lf 12148048020) (lf 140202699612375) (lf 3539303)) (node (lf 84122774184073) (lf 105015911309471) (lf 16040911023) (lf 117657945423896)) (node (lf 106113677910173) (lf 119311039013001) (lf 141304358969537) (lf 16644472884))) (node (node (node (lf 581639) (lf 139652204838996) (lf 581639) (lf 581639)) (lf 11068316686594672459788) (lf 136904298930389) (lf 3506497)) (node (lf 46732801122323) (lf 4362526745) (lf 9445746397716005191840) (lf 3219847)) (node (lf 32437539397651) (lf 96718788228421268288176160) (lf 1007699) (lf 117658213859356)) (node (lf 1335331) (lf 12249052440094493409292) (lf 3252619) (lf 105565599039546))) (node (node (lf 110512261111941) (lf 16040583343) (lf 8255168603) (lf 3178833)) (node (lf 117108525703317) (lf 33539064504365) (lf 1892455) (lf 12214919222)) (node (lf 85835946946058649289785356) (lf 811075) (lf 1892535) (lf 117659019165736)) (node (lf 55528357404677) (lf 123709085524113) (lf 3326223) (lf 116561118134336)))) (node (node (node (node (lf 1335429) (lf 2031811) (lf 1335429) (lf 1335429)) (lf 1384489) (lf 118761551593620) (lf 3309863)) (node (lf 1433745) (lf 3959873587) (lf 14832803997) (lf 3514795)) (node (lf 100615985504407) (lf 69823216705591) (lf 136904835915945) (lf 92369177608216)) (node (lf 12819095703) (lf 8486466157489704943750) (lf 14093889002892771967038) (lf 100067638165556))) (node (node (node (lf 10000343173) (lf 819279) (lf 10000343173) (lf 10000343173)) (lf 32438747504683) (lf 53332287332425) (lf 3522871)) (node (lf 11879587985) (lf 3691405335) (lf 1843297) (lf 3211631)) (node (lf 119307280507017) (lf 140200551833759) (lf 1958065) (lf 16644243480)) (node (lf 88521223381137) (lf 8560226109437932765320) (lf 17249018049) (lf 12214362166))) (node (node (node (lf 1630343) (lf 16644751446) (lf 1630343) (lf 1630343)) (lf 7449485359) (lf 136903762026649) (lf 3375433)) (node (lf 46732801155093) (lf 3557105689) (lf 6913040483) (lf 3408255)) (node (lf 10404369013426501148690) (lf 106115557105825) (lf 13651140117477859147826) (lf 139648446742556)) (node (lf 11476967587) (lf 909391) (lf 3482023) (lf 116560715481146))) (node (node (lf 110512261243017) (lf 35737416605737) (lf 14832853147) (lf 3424597)) (node (lf 99516339626117) (lf 35738221977629) (lf 13208337187768711561254) (lf 1597575)) (node (lf 121506572230805) (lf 55530505183301) (lf 8523833451) (lf 16644374568)) (node (lf 98967120789636) (lf 5839167571) (lf 3211543) (lf 126456722931776)))) (node (node (node (node (lf 1335443) (lf 116561655005256) (lf 1335443) (lf 1335443)) (lf 89464347790445215167578120) (lf 12617996333166656897094) (lf 3457325)) (node (lf 1433759) (lf 1482805) (lf 69825498701911) (lf 3457381)) (node (lf 7895918115861830975622) (lf 106115691405487) (lf 15638012073) (lf 102264782405656)) (node (lf 35736342732825) (lf 99135754527527676485877768) (lf 2105473) (lf 109963242962996))) (node (node (node (lf 11074117765) (lf 2031823) (lf 11074117765) (lf 11074117765)) (lf 102816082649251) (lf 119311441764505) (lf 3359035)) (node (lf 1204243) (lf 11437260579116744491030) (lf 106389051217826615441096736) (lf 3359091)) (node (lf 720660063086346376) (lf 9371810785588483047582) (lf 1712305) (lf 98966515908636)) (node (lf 123708011454621) (lf 876635) (lf 17249018081) (lf 13893025846))) (node (node (node (lf 40133315338245) (lf 16644833376) (lf 40133315338245) (lf 40133315338245)) (lf 11879702699) (lf 136903761928345) (lf 3490121)) (node (lf 46732801122309) (lf 94905178124558541550665754) (lf 6913024035) (lf 3539327)) (node (lf 102815008776339) (lf 869299194305052832) (lf 2089209) (lf 102265856147496)) (node (lf 24741763391523) (lf 1958095) (lf 3383707) (lf 126456320278586))) (node (node (lf 24740957921293) (lf 106114751783081) (lf 53332555817045) (lf 3359063)) (node (lf 7822230220957683957892) (lf 12953559227) (lf 16040911015) (lf 14227767303)) (node (lf 8117414157133615939732) (lf 55531042086981) (lf 8255135803) (lf 12482723884)) (node (lf 56628540153895) (lf 5839151123) (lf 3522841) (lf 13423370312)))) (node (node (node (node (lf 1089541) (lf 126457259802696) (lf 1089541) (lf 1089541)) (lf 97318121824393) (lf 999917878962077846) (lf 3424565)) (node (lf 1187857) (lf 93091568025196665124454420) (lf 123710025195735) (lf 3408231)) (node (lf 1677910037) (lf 140200686117047) (lf 1957999) (lf 109961363914776)) (node (lf 53330676293661) (lf 119310502125705) (lf 17249067233) (lf 117659824472116))) (node (node (node (lf 13221798021) (lf 123159530176596) (lf 13221798021) (lf 13221798021)) (lf 90671650296583557193433100) (lf 136903762043081) (lf 3244351)) (node (lf 10403111059) (lf 4362526773) (lf 123710025212065) (lf 3506547)) (node (lf 972865490711117960) (lf 8657575999) (lf 1007733) (lf 13087506460)) (node (lf 123708011454609) (lf 6241787981) (lf 3187075) (lf 12214632502))) (node (node (node (lf 79790579942186610048679940) (lf 17046683748) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11745452199) (lf 9150562459341049888920) (lf 3293515)) (node (lf 99516339626131) (lf 103366643761306) (lf 13134550210374361710628) (lf 11275395112)) (node (lf 981886983952629915) (lf 1153027620096835744) (lf 2089191) (lf 109962437656616)) (node (lf 55528357437477) (lf 53331750363153) (lf 3211535) (lf 13087801408))) (node (node (lf 10470137988) (lf 12953460905) (lf 53332555767837) (lf 3490135)) (node (lf 47832447000599) (lf 12953559221) (lf 1908841) (lf 15033491552)) (node (lf 2080595991) (lf 109964384813188) (lf 2089087) (lf 1695788)) (node (lf 96218610196643) (lf 102762089264516544363790356) (lf 3440925) (lf 14362001475))))))
set_option maxRecDepth 524288 in
private def p2225677 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x247c42b47f98c2e0d440038553003e014414b890d0ff20bbc0b080f90142027c0128023004e008449b88fd027a04ec07b801703de089c12c809d035623dc1048909057e1ee2484c91f0a76215a47bc38f0ad20832003c0530102000c00087871082155415f800712660412326c5f30d621932477c1ab0139223644684ee8c2f015c30b8517125d238e21088f9076d185e07c805700a2007c468861691a715642ad838e91a31bbc02786e30de61c24464845711f9185e00f80510042009c02b80f902820d4405180250c2e1fdc3be879710420bc4435881d12821fdc440877d044e0a9c06d801d0406234440f4617803e014401080270046015c05080f902820d4430b88d311c6203c48587a691db130c1d948d3803e014401080270046015c05080f902820d4430b80a3004a089c46988e30f16203c3d3808505e2154415380db003a080c468886091c7115c471879b0a75238e22b88c90ff214ee2b6853b0ab2156c1da83b306d20e3a469c85d08ae20c440388d28c2f08a4115804d039a185c3fb87971212007230bc22b0452073402688f712760bc430b890d11c61544476842108ae114c1db885707de11fc48d840291db08a4026822b0276036c49b887691c708a4026822b121a201c477885c8c2f23643ce88e302750d46029805711da1c7c28b801f00a2027c029805701f205044768351052e185c38c493f8896236a1a8c72f0db21c7438987190e3e0d4449f872486a3146422588ab0ada0d44115894190ee0a84060493f8e3e146436c87130e321c8c0b083f9127e02744a0894304320bfc2d7894586be061c1ac4943854e03d400b85590aba08324a0c71f0a32232c38c493f84ee08a413185af112124f60de8455027924ee22688e91273007449bc36906d60ec2442c88509c11fe63fc83d107a60e041d7493584c60272499c6c70bdd23ae40788eb108924c618c809c92471a5c35a867091db015c47687e1124624be28a8820925b04f40d4809d124b0814492492380ae03e4050809f004a008c013802100a2007c48b8923104124ae10082bc92471df43cb82f30de6205440e890d0aa609dc04e81a9027a113c22a8817123e206a48bc297122d23b628b801f00a203e40a088ed1246249c3f8491d84b6061c04e40078bf20bcc05180a10102009401180270042000c48e84650906001a493c457124e2432494c2790139249e37687e50fbe234e2b6853b0ab2156c46949238a2e248a492c31b0579248e02880f9003e0504476861784fe243211fc277040a08a2003c007029e08fc1448617053e173c310492187a20f4c1d9491f88fe24760b585ff0b9a187c337829f0a9a1012476c51711d9246e33a816b0c07175430149198d6a185a476c8ed06d20dac40784570761245e3fb86f30f2e245617f886a922709dc04e491185c221aa349c6c90d25243e22b813d0352027413b890d845608a40e681ee920f07a415148ed920e013437688ed0e11241e483890b90ee242606d80c0920f08ac13f87f1120b115c472490385fe0a8a480c8c911ff15642ad838f11fb0e041d848fb8b9a1a2a47cc3ef080523de3bd86e10ee623bc3c548f58bde1b1c2fc48f385fe0a92476c8ed045123c606d82a491df21dc22b80db027523b622b856d06aa04f2459c8b30cd923a622688e891d7113400e88e981ba04ea309c517044d02163d388c91089001e04180050c26021400348e788961464472c5ab0ad9238e46481e901b61ff63fe801c91c30fbc2a8854e91bf0f941d948c58f2e231440b48dd8b5a15b246dc5af0ad9236622b844d1089235e37c8827013923561f284cc91a70e3c1d948d1899e091c27188cf8c2a1f2636186948dd31f24374801c919b114c0de813c919709fc11448c981da113409d48c5918a113c41048c78f2616bc3d348c581da04ea1dbc4570882213a11ac27f0a7902161db81490469001e32d85f9010a02040038003029e08cc1dc460d8d62183245bc8a1068d220644088170aa22072454c8ad0d0d22063fb8815110222dc454857c917303b415248b7916e03b438f855d11721eca461c2c50ebd22e616388b891830b1c3d948bf81120ee42ef86c70cb522de45c88b7117b15743d948b7916e1bcc3fb82c50ebe21dc15348b5888e22d245dc48f0af922e617f87e0916f22dc3fb8815110122de070800d0fee0dfc20848b589161032346c68f0d1922ce36486889163038415248a191421b2a350c6c30d4118be2ea862e915f11fc0cf84b8915b1b3436548ab85460a940708876915316ac41048a78aa62072452c6d111471b0c33d48a18d9a1902312c5d50c49227e44a8622913b0374206489b8376027244cc6b70a9d179e13f81a906b9172604485c90bcd225e2218818912b1744339489387de2062448c2ff06b1223e26781df03ee1374276888d8d221a76366869c8c4f1b34313488b801a005c0f6488982d605a403c8147028a221e00480890b821b1c2ef45c58012171c2e248858c42220e35a86968c9317543244881890e0ef243fc6c90cd921f62ab882090f700241dc85c50d82197243cc3eb050214f243bc1e903d6007243ac50d041208a2439c7cb0faa1f3c438c37107f9101e0e7823887ff0ffc2a1840690df11e424984b890db1f0c1628869058e1dbc397886b85460a9406d80e903d20072434c2bf0f4d219e15f82c70e25) (ReplayFast.packedGroup 6 0x600f8051004e008c012809f00ae052c0b085cf01f200041aa87a7080a215c2cc8865057e158c3e14001829603e40288941003e014404f80f902960d543d38909108a0bb402880f9080a215c05280a30142014c04f8083010200940118027003e000c00082bf020a1f0c2f885c70c7e14ec21083b711c619b433985cb0ba2190c3448623068e12ec14f849705120c4a29dc80f0e1220dc09e813b034a036404e801d12560c14192832d0ad20d1c3ec8865109e19042b984970bae1b2c2c6435588ae146409d89371242039c2e18937009e23f20a5c00701f2028402b809f004a008c013802100a2007c1aa814b0b2e11943a687a7120a1d340b385ff0b9a187c3a687a711ee04f429d85ed053e154c42e45ed827a1c2441b828705121f0c2fc87d9030e0c9404e453b8f4e1c2441b874d1212211414f891f050e0a2442b87c30fb206ac04e84c3840a0c9415e44658a3211921aac8150de61e5c3a0882109861f8449e881b06aa059c2ff85cd0c3e1fe440b844f125a1ecc14388a7053d0d56179877c8297028402b809f004a008c013802100a2007c0a585cf01f217b446683f9089a04f41aa88370e121fc447581a9013a09dc49d4355889a04f428c84650a7601343768355045114ee2268519124224dc474853a919b03e44778909108a1fc44668857123e2416179878a91df03e422b85190276248407b8013121e249a2f6c7a70a32231c232414b82961d3428c89048297001c07c80a301420154029809f0102009401180270042014400f80030002052c0b385fd0b96190c1a38305056604142f685bf0c620b4c47b813d027617e407b8013002e259441b88eb12121f0c48f82bd10ae081447749658a3215743dc8555123e23743de45f987f217e438488eb12c724ac3e145f991d2146449b89210aba1b9c29dc01d0a7625420a5c2f105de1dca003c0f900aa015c0298051000e17e43af87330e1e052c3a980e50ede115c09d414b80aa17e43b7805500a617e438780570ebe115c003873301f2014409d813d01ce06c43b2814b0eb1256e28984648bf3014c4ad85f9000e257c386496181be0a924afc6d90e3a257618182a50546037c43b495b803e014402b80f9000e17e4480895981ca04ec4ac845712af1c24407895692b31fdc3798957860621aa480c73f0db61d0c3a0874d08ae14644804955891e254e180857c926b0f9422984cc8bf3001c02b8053013e0094011802700a2007c2fc85cf0e3e1b6439187190e1a1c4c3978519129a24fc392855512a624bc33985d10c460a7c17085b904fe08a41af8359034e24d24a9c05300ae1c7c38c872f0a32236a2e7c0f90b9e20843a687f10e12203c0d8813701b2007413f893b8a2e254234bc321064602722e7c0f90b9e1e4c3cb873708ae06c409e45cf81f224ec3fb86f30fc21d040d8813d026e1084227844301b2205c40c801d0aaa0fbc20186710b9e1a5c4a9850f89fe143c40e881f099e13824a9c27f12a308a40e6822a927703e449d494f8c461744339892f11b5253614389469277115c28c856d124224dc2dc86ed0b861cf22fcc00701f2015c02980510bf21c7c3cb87411042052c40b844f127517e602985f912971cbc4a4c867128f157438a494388961c8c36c871d0aae234c39883b30b320f94394492f884210fc20183ef0e4d17e600380f900a217e428c885d0e9a1e9c2a9892f1283113449dc0e7027517e600380f9013e014400f85f9089a24dc490813b1276039c15f874d0aba1ce22fcc5f908ae242449745f9800e03e404f8051003e24dc49085f91276052e2aa814a92771b8c2e187368bf31be42e1874485db0bb43c545c3827604f406c81a5003a02740ff846984f208a2232c4570ad9101622981b30279052e00380530102009401180270006000415f81050bde170c2fc814d029611a4232828905c61014499c89f053d24be0038053010200940118027000600043d38869020a17bc2e185f9029a052c234846505120b8c14f86230d1e2114339840492131e9c2aa884486a324243ce85510f450986130809c800f0d4402a800700ae1d7c289876e8c2f115c46d435180aa001c02b875f00a61c3c482876e800f015c02980070e3e145c02980070e5e014c00387230db21c7402b871f06a2050407c80a50142008c0138051003e185c389891b089622ac4a0853b0455246e39186d90e3a1c9447f842108a21ca423f83ff0cda172c34484bd0b32242e2ab87308c2f014c00383510aba0afc38a400780ae001c1a8861711db2084261c55d057e1eca0a7c45511b9001e1a8861705de02840298081004a008c01380210006000400384ff0a221464430885d099e154c27086950d2e17342e785ff0c4205ac14f8465050e0a240a788f50209001e010802700460094050861706a20bbc47b833b02c203e404f8051000e013c0498709076604f40e284c30ad9001e0288021004e008c01280a10c2e0d4417788f7003e001c49082970676058407c809f027a24ec47681c5030e2434495853b121523b600f805101f2001c49d8021004e008c01280a10c2e0d4417788f7027a24dc4908297013e06ac04e81ff121a096c15e890b11a623b42b6490b857e1f0a484c5530aaa210247bc45708a6236442b87f98aaa247a003c3510c2e0bbc05080250046009c01080070aa61fe422b845311b2)) (q (ReplayFast.packedGroup 6 0x1aea35cc6e70d711ad637686b48d5b1b8c35646ab8df21ff2354c6fd0d551a8e38286a88d1f1b6c35146858e061a3a341c70b0d0919fe36f86828c971b8433f43bd8de6192a1c7c6f507790dae1e9836a871b0f4c1c7438b87a60e2a1c3c3d307190d8e1e58363070d0ef637783bc8037006c1de401180220ef200cc01907790076401801c8d7b1c7400e46bb901e007235cc7b100391ad63ef801c8d5b1e5400e46ab90020072354c80b00391a8e39f801c8d1f201c00e468590220072341c75d003919fe3bd801c8c971fdc00e436986d200721dcc6850771022634280888bb71a142ed45f18d8217c229dc6c70a75002636380088bbb1b142ee41818c960602016c64b0059184632586108c33192c30c46098d861822329c6c30ca5181e36486068bcb1b242f246398d9218e22f0c68f0bc11996347867e8caf1a3c32b45eb8d6a17aa2f4c6b50bd1198e35a86a28cab1ad432a446b8d9a11aa0e5c6cd0395153e35e854e8cbf1afc2a746098d76153a303c6b90a9d1476354851c8c0b1ab428e45eb8d561472235c68308d50f1e33183c68bd319941e343b98cbe0ee20e5c6070395179630481ca830318140c040a78bd2029a2f0c5eb014d02262f280888bbb177404445d38bc20222016c5d300591b2e17588888ce7155c33946438aa2190a30fc5510c3d196e1e7865a86cf0d9c36547f98aa21fe2041c0990105238e49b88fc91a7238c46c488f8a06223a436c80f10d922ae213891c8d6f145c4764065889a01920fec04503f90416021810487c30f241f04525879e149202fc04100bd0e1e023838687c70f241f141078086041a2dbc5b70d6d0dae1b588d280eb012403a4071809201c2039c04900e50fb61e883ec822f012c08b411980960462105c04d04150836026820c89530f54254437f86d20dfa256c3d5095912ae1ea84aa871f0dac1c7438b86d60e2a295c3d70a550e361b5838c8ba30124455416f82de1742490c31f0b520d7248ec3ef01fe10622f1c5e3011117061d7881480131704004489986e20e5231ec64b0c7918de3668636815f02bc48e43358d9a2262199c335012e0cca32dc3b90a4a196c36386ae923f01a447d813f006a01fa48dc49d093622fa1fdc3fb07f9245e0f882288d63023c0468338894b0444252841e8bc71ac42f1446f88de0b723edc7d30fb6125c3e8438186d20e021fdc54b07f6138248ac3ef0801244628f853c81ef00ec07b490f863a0c6c04e490583ca07743b5490181aa1c32197c27d12250cb6196832f013923fe089813c91f701a405a48f787ae0f4429e48ef87de106a476c28111d701b4114449387ea124c20b48e580de08a2470c39311a3105c2f6864e8cf723ec33d48cd8a122392462c2c30f8922ae054802f026201ca44fc89f0801229e28a88e491370dc442f489380620aa2330c661077119ce2ae867291030b1c3e24877890e11ca1cbc3df072d21ae15e821b054d1fe61f7842506e2100c3a1c92309b51b2e26a84d710f51ade28984510ad919661b886588bef0e1427745d58baa17da2efc5df01111a5617f88b881e303c4152467788220db41ca4673858a1f12337c649068d19b62d688588cbb19741dc4659899e136a321c4cf07de100c470866b0d9a1ada31fc47f0bfd187e270854b080517fe21785fe8c030dc447c45ff86e20ffa095c12b044517f60d5889a8bf3121c20845ed8d9a19da2ebc31505b9174605e846f02b9173e0dc827d06b9173617a82a28b9702bc04e45c785fe15f21d8c0eb081d0196032837d0761170e3a1873f077916fe141827b013915262df86590771097626784dc81430fbc20c4057872a02941c940558ae60b52029c5490b19009e132825d04510096361866e8003015402980010e1e015c3af876f0047115c00fc51311c9001e13182288003014c00080270046009402b80a1014a001c00f872e8043152c271401f8e321c7c28c893f0e4a0084389851905fe007c0b3c5510e55008628c893f0e4a25342aa894f053e0b8400fc5af11b61084228843f125e155c39487270cda15f439884970b9611d434484b6800f014c000801f00a2008401180a10146001c02b871f004e02940b3872e8a77196c1dc41678db21c7428c89490a761c944a188ab0aae157439887150612257c17083470e1a191c0b385d10c0114ee36c871d0a320fe448d895d0e19143e072840586060a92195c27f06bd0ca6194832b01390c4e073848f081905460a8832705b90bb62d9835e84c30c5c498414b8b660d62042c4970b19020e0c182dd05be061c130408185e21dca000c00701f2028c0508057013e009401180270042014400f800112b203e40418081122e1f82040c0810e12203c48a87f0810703e4480829701061fdc3798821118a220443582e102ce17fc2e6866f0d2a02142cb814b0842110c449840282972204287856c810b059c2fe85cb0c860d1c15988bc810703e4480829701021c2440780850296059c2ff85cd0cde0bb409e813b01b6007404183130356215c2cc847f10ca0ffc21183558ac2213a189c709101e21dc00e8837013a07fc30942ed8842114c1ff847f10ad052e40787091221020e07c81670bfa172c3218347060a0acc4b1408191920a5c22b8519126e248446888fe8003015c04f80250046009c028801f029605842e7800111da1e5a001c5150ad9) (ReplayFast.packedGroup 6 0x108438a87ad133a1ef421589e38ab61eea4f0c421114d277e17c82a293bb219c3c749db8aba156c3dd82c70e4d2766037822a93af14644eac06d0455274e2cc80848fb30be417f87d9060e1fc24e8c5630ad221944e7c497109d062e0c58116939b01d409e49cb827200bc09e49c993921d64166870e93930b2c1678718938f27143ac82bf0ea9271616582c10f59270e0198380938308940558226937f003400b81ee937b03540658724873f0e7c1c5492d870a10a424b892d0a8a152c3d842358b6608d22e5c1830b951b8641b86e09377026404d833893730bac16b48d5888a235226dc4030a96136a4dbc479092a12e24dac10b11d126ce08e87d8936309ac28b822a935f043c09e49ad827e061409d49ab80de0eca4d4c27f0449269e0848136934b25ac20b49a3854e00bc03949a1806201ca4cfc08f00e526762dd856c933726344ba48a98b1a22a425c499981fe0e14477488989b622241c949978a2a236a4cac69f0cf721fc1fe44b58cf612d24c7c6630ce1262618688be930f0144114491392261a2233dc67b082d26162f8810492e713bc459c985083904762d5811c90e722cc1fe47cb8ade1f2a3edc3ef082d1f461c984eb0d3a193a3e5c571117d1d5e07282a48dd3105c2a584ea88fb03ac207803302750ec61be83b0823b21cc3e3811d131111de34e84ea81af078406b411d823a256c3e5411d823a261a063c47708fa031a08ec8730f8e04743e7844f114e15743ab82c50f55047608e87d4842714042678212823b140408e87d3085e1ba42ab855b0fb61f441c283ef082e19e43498658922721fc20042138cf219f434986550cc613841ca821309dd21ce30b855d0f5615643eb891310e524b649684ea9227244c3ea492d8d4a1a8433286d1082e151c2c4491383ee156c3e8861709fe133c28987cb070a13bc34f86930dd2202c3bb46ef836a25cc48781a712260d620dac1b504fa0d7a30bc9870aba1eac4c787910dde185c49646ef8f9616bc2ae87ab131e1e4408e87d30aae236c2ad87d10fb60e1437783010e76265406a80cb0f9e113c38b499588421ba41618717089e1f3c4c9c47f13211bbe210857d08ea264c4ca87cf07de105c33c887f0ddd2656227848f0e2e032c39d499388ea108437489910f9e113c496499187de10044c68416931f16bc2ae87ab023a1ba417f88db0aae10842be85590ab611d415287d70fa21f6c06184090f9e0fbc200866b0bda22ac20b8717070a115c3e5498d90fe19e2496c2c30e2d04762d6892d023a1f3c223856c823b04744c3c5590fad04762d6855b0fa2261c22887cb0faa140408e498791ba24b62d684ff0ab61f444c387cf0faa15643eb892d023b133c1f786e9084a04741b884751317136c491c92307f90476212838507de1ba426783710ff2136c34886990bda195c20d841707260e5424883d9023a131422a8716930f111c245840b116a00f4289837e90e714543ab46ef87de0fe437487cb084a21ca374c7d90b561ba43ab86ef0faa154c2a887910f9e03b438b898705fe0b443e34987930e15f2374c7d90faa15443e785530f221bbc07680e10dd20a8c17f87c713131c5c163855d0f55261e3e689868ddf1bbc3e785510fa9261633286a48dd307ac0f486e88ddf1f344c285f90ddd26163ec87cd130a112c2068987890e1bba4c2c7d50aa61e441bf803f054d260e37f82cb12b126062a883710a0e17fc49184e483a3097c0e8823892530a04494497f87ca0ed24bec40b081a00f41bf497b87ea0fdc43d49798a9a105a2c4c4970b1103be39c80ef0d7123e621388f892ef0b2416887ac92eb109c48a4973921e0d6a4b8c0250f92139426d81d50a960aa4061840288d70524235496f89a2202a357c6af0a49093e127865a92db1484275496b8a9613ba4b4c5b30b8d25361af894d06b51c76418801b00221c724b3c3e50991259606f80ef0d79258e17f83030e79257e1e483cd09750f0e20083c3080511ae1f88477092a11aa4a0c573093225024acc76312b12576369866309d5182630486d092b3004400d80190cfd253e090841a929b0c742df4949859e1e9a4a1c3f108ee10024a0c3110b1924ee2ae87b8926f0c0c2be4931828e0b62497c55d0ee924b628987ca924f155c2ae87c4923b0c2c18685d291fb15743c748ed846622fa44cc39509c22226349865090db19c444184e090231a6c270480f8ae60c1c04246ff8f361bfa405c1df09b9201e05d811690071edc00d801100321ae2400c87f0fbd0ffe43f83fe8ffb1a4c26e47f781be1ad23efc431019a11fc200425d8ae6021210ac2150729035e281825c818f031c06b887a8f63162445284168f2b0c04386466188ee11f4330475d87be0f6c3ae477f83ee140c30fc4cf09dd05ee28383710c3d00de01b817a8ddf0044377477b831a064c23946e180221b823aec495093222fa39fc23109ae072a138c27100ee091a379c77f00221bca38ec0190d091c0e2d7859b0fe51bfe00d801900221ab237ec57505a91be601b86ba8deb141c44c46f38032006c32546ef8036006437446e18036006435d46df8b5e16b43f546db845e221a366c5130ad91b2616282c70e1d1b1e2ac855b10991b1620f8565070d1b0e03583e901690ea61d4840e8d83134419a40838126020a35fc70910d9007637f801c8d7b1b6435e46bb8e12))) (q (q (ReplayFast.packedGroup 6 0x47c47742af8ab214542ab806d12ca0f6415749a193e227d438c496592ca14f2157c5150ada0abc21d8447084225ac036855d13ae062c37185d5118a26844edc7ed058e1efa4ebc71f0e4a1cac393872d134315441b883850a02133c44442af8a2a155c036855d055d25ae28a855700da16e413f856d0ab2157448982af92ca14f41f6808f015a0aba4b2c52d0a5627b404780271342089249fc53d01620fb2489c27f12260894114803100e6023c2958878922709fc4f684c107d60d74131820d001e01cc4a8490b815a231e295853c918b1fbc16387c08bcb0a3c26781f90462076c27785e50d3d230620d88678cca197a371c7e9058e1eea30bc7bd058e1faa2eac7b9058e1f9a274c12108390d0e3328698867b0e1407f88b309d50ace2a8865883330dfc207418b91821f820b8c501099e0dc401287c90bfe138406181d5054d03ee1128031045102164b5841a80db157403682b3010a155c462406d8566021428c80fb0ae604740b886e30f3615744ee89f1118e01b20b8c2b30586157407d8573023a0acc042851913e227cc37385af00db0bdc2ac806d04fa09dc27440fb8566021428c86170aba27744f88171058627944f182c30dca1ed437389f30afe146424b818b12260fbc06785550b5e236c2ac87c104fe01b41a1811d067a1ce414482e1033211fc3ef87750cd619d42f6846b066a189430180a1053e05ac07d81e300f60d9a0c5c519127d05c615980850aba27c44ee878f0afe231c2ac827f02e2175205fc0bf0315185e2ae82b3010a146444f896513e10ace15989fe89d3098430b809c8567155c39880850e2613a428c855d0e2a219c4f3827f0b7215b4225843f0e4a1c9c2ac890b05651e5618585230b15185e041835a85670a1c24b83ef08460acc30e866b0d0e16bc30b847508fe1e542be46178aaa100425c829d032a185c1af490b8e461b6428c8573023a16bc03644e9921614642cb856d087e1c9c225872507de155421087230db215fc2cc84970e3209fc2ae85590e2a1cb40368287023a0cf42b9830f06021c3406a847f0802264433588ad066a13a42c84901833e11fc480499d85fe267438c49a988a223724cec3030cde067c386496588a22672337c2e105f204744078307116d059e17c82dc81df1ce44b082a3054a07a407740858a3216ac4d489db0aae15b4228844b084215642ae808513ae27fc39887150e5a1c942cc830907de059c39584cf13d6047417c857d05460a94388847503d2030c4b284010e1a19d40cf82f10cdd27ae2cc8573101e0a3c30449d786760b1c44087bd0f72125c2cc81a113ae27f42a887be93af11d423f89370e7126a628c85ab0ada1144225855d0ab6275c4f589a90fd21fac3f387ad07de125c455867910fe1fb42a887df1402258c23a857c94030fbc4ba87df0186258c15249eb8e3226a628c85570ada11442ac855d1351275e28c85570ada11442ac855d0fe626a613f89a903d227ac11486b7074e14f4295809704ce275a4f5c9ed041a0fa404b826313af0d741ac82fd038526a613f85190ada114422585590aba26a44eb822b00ce27aa4ffc5b70e5127f625c86870d1217b443f80a1023e25d24fdc5b90fdd231646287a893f3249c16187a893df16e435a4987881a102c0708368810b16ac042488191021fca489c7b905861e7244fc7a105861ef2400c049009a08a23fbc6870bda02820dac31506b1021628c856d087e11442258421010a155c0da87f7058e227c3f487eb0fce1fcc39e83ef01fe125c3f684190aa2200433c489f8fee06d44f780850a3215b422584510aae09ac2ae85590baa07a40f5889105fe23cc44f80f5017a0c5c11c82de8bab0b0c28c856d087e114422584210dc61e743cf89f30f421ea439b83ef01fe125c03680cd0332106408e8681061e0a3c2ea862f056e048c0f889868fef06d44f780850a3215b42258451087e155c13581d50aba156421089270f721eec3de86e70f6e1ce41f78497019a1fdc036811d113e1e3c2aa828905d224cc3ef489f91220bfc358835f030e070a3fbc47f03321eb41a287bf097215444008688836b27bc042855704d615742ac81b5068627c406fc1e903d60c0c15280df0d710d0e28c856d0f6e1b9c180806d067906d64f780850aae09ac2ae82c7058605c44f881e903d60c0c3fb82a482e314642b683010afa0d641af81b502e223cc37189f304c20cf2042c90b0b5614642b6844b0e4a059c2ae85190ada1084225872508a21ca421f87270e2a15641f7857f0e461b644f781d504d602141a2871900da0474147833d05fe0c04389870d0c2e035423f889e867b0d641af86b1030e0274131826704520e9c29e40858a321c542b6842108961c942288729087e1c9c19e85590e5a125c1f787230db209ac0428573023a01b438c834310ce0be42be82a508ea030c480c913097101b617b835904c20c5c03682af845225441064085892e0fbc04286cf0daa199405082af0c0e133c395461785c20c04480829e867b09ac182833d061e1c6430b89f785ee0d62159c4970bda22b405082b3010927d6433871493e71e6c16187b693e327744f387ac93bb0b344ee49ef84d615642ab85190456089445383a70ad627b629e82650a5527ae15182a705fa03d400b820d012e098c0e1835c93d30a3c18782b693cf1e4c161871893cb) (ReplayFast.packedGroup 6 0x26c04c836b0aba15fc19b41d18776026c11686f30e3a08ec11c81d1039e07722e6c79b048320dc2ae82bf0f6d077612087630b9a221c41981dd106e15743db82c105461e6a2e6c7630a6614c449388330b9a077617082f705f21f943cd80d7119e0772493c509106d246e286888684830904462c515106d09061e883d7046a1f9441b855d0f6e072415f879a83bb09bc0ee824080e304cc01780708b9b1d8c46287b7058a0b043f285cd0f3523161dd81b50fca0a8c4c14803933622aa1cbc2c10f850d364e28793058a1e3a067c0cf0e5d017602e839685db121c40141a7819e10020a9c153034e0d34462857c834f054c3db86e7034e16fc0a5415382a60a0c176418d8b660d6a0a9c2ed0f6e1b9c0a988c50b7e16cc1ad818d02f200d403e41538dce1edc0a985bf05d9054e462817702a6200a489c35f06b60a0c34b48f988aa15b246ec27f0ea923462d985c7118b1224401461f88aa187a0aac15508e5226e034813681af154c06b488787a60f5c27e45bd8b7a244a0b8c55102e122062a8897086c30d844e9475d879a1d7226dc55109b5203e21688f886cb0d944bd4577884a2662235c57708d51cfe149873e85671404159471b8b32203a041c08d01051c0e2ae89d0873f25243b7404f809e0e7a1c6c04f07190e1e02783868c17114c4bf436b8aae182c3b886ed06d5182e305836a8ddb046c044467388da12b232cc3710afa11d4491865889d3133c2a883ef070a10941b884ef131e100a25ac1df0f19106e212838507de1544267850106e2138434886990bda195c44a841b072a100c07c8051018604ea1b5c5570e620dac21084570aae208c25a88470ab621442ac8863124e13a43d4885f0aaa0fbc26785010dd913a62ab867310450dae2ab8731124e0dac3b882c1058a1ea43f984e91206155c1b587710ab2218c282855b10a212d44238425124e0fbc0ea885f0aa2133c1b8870289d3155c41185130aae236c3f9436b896a155c385836b09d21ea438d88230a3201bc47187af81d207ac153471b8aae13a43d48673896a211c38d889b0ce51c6e2ab84b5108e154442f46738aae156c42884b5108e10941f7855910c6249c38d82a70186100c335867310bd1c6e0ea885f099e1404381c6730d221382274c927057e13a2376c3710ce619ac34884030dc70a742704673870a17b434e841b056a068a274c703000512d62ab84b50ce613a43b889f90e62113c006855b0aba03ac031847d0db326b408c44e98aae19cc27487a88d431a740d146738ce612d407982a68ce712d42ab8927007e00ec207844f0e6219cc0f582c90ee119ce2ab84b5007e00ec207844f13f21cc225ac4b50112194e22788a6896b249c2ab84b50f520b043b844b5896a155c17f87f30ce61dc44538557124e113c1638730896b16ac2ab857d090e12d230fc51511b9182e16489268bef016c44345d5823204f2274c2c1124d12d641d801b00321a0a203c4cf0a02137218bc317080e0b7a24dc42907bf15a442743c183ca1e2a05fc569017d0e6617b835a847f08fc1028277073200c4112438b809e0e2a1ccc08f00e608fa19ec9c100e6089a157c7a705861f0a0fdc1fb0f1e0b243a941fb85860b3c3aa41f9819a18fa0e4c2f9120d068e280861e811316ac044418b87be12ea08fc501099e17da077c3df073102de15a84ee811325ac28a855700da15b421082af04d60a042ae89a10ab2156c35086d9125205f408f804503e225cc0ea81e903d6022438f87310e4e1cb438c87150d7a1cac1c2830903f60ad40fc8501099e02dc07784470e4a154437688ee81df1c9c22d872912ca22c205bc0b70e361c84210836d06e20dd43928009088e03842ef872908220f7c24b8599034611d425a85471151022628a855b0ab215b40c586e3110223144ed833d0f5a1dd435c808906e2175422388b113ae185a044c5150f5a03bc2ac88c513b6133c280855b0dc60e142b68421039213ac290808909be1a6c34c86190cae091c1e0839283931a7c35286930cae199427083950a86253a044c5150f5a03bc3d787b50ab223144ed85010ab61b8c1c280450ada10841078523011207f424d81c90c2a0902077c2e105e203ba24dc6531146015c1ca891b09d10226305860f0a76022424d83f511a2015a19ec4cf0a020e140228421058e03fc0fc82ad05621f743f186b5016e23e42ea84471162185c1708497083a0cf434086790a4218f434982f912c604742b982d70292137c4e9c36f06ea21ea47cc4cf0a020dc42a889990ddb0d0c27046d98dda1b9c16386d88d431f9439182c70f6d047e28a896b0aba26842ad8559055e0a042b684210aae01b447c897303aa047c395871f0e621c9c39687190e2a14042678385061213bc34f86a50d421a4c33286d1133a1ca4223872513470dc42a884e0933b125c4e98547082d047e210818b0dc62204462838513b61404267811f09de175434f86a5088e1a4c3328617092e105c2a184dc823f0e141b885510a02133c08f49739346089a47cc51512d615744d0855b0ab20abc13c826b0ada155c036820d0432005c0078907054e26740c586e31102231447c83850842111c30b849713ae1fb43d68501099e03fc4b949d7834219be2cc866e933b15b439887270e3223e4223872912cb16644ce48f9860603d208fc4ef0d3e1a9443f866511f2)) (q (ReplayFast.packedGroup 6 0x166410782ab0236038c0298305061a0c2c15e81f1029a17cc2f1818b0d0e1a74094414d870a04141fb8417028719f4331812983462172029c2ef033e125c1c2880d106a1664155858d00a6163c4ce85450ade15c429186810cfa17b432486250caa198c3438347031612e419b8475000b0ee42a4861b0c1e176413a805f09de00140fe80c303b20a7a02fc50110b9001615584ef03fa001402f867681c7067c24b83850b32107434085ed0d0e26dc0c584b9066e04a418680e28253189432482ef0b1a014c2c783470ade148c1dc88bf0cba186c0c0814304ea059414f81d903c61712071c30b117e1f2c2908588806f125c06384210556046c0b08037136615cc183871b05120b8c36b86d50c7a199416b841d092602e40bf814d11ea041201bc0e7006e130c17d88bb02a2027429a8531100100de03481af026d00ae1fc8599018e10843a7806f005603e4025810b021e04a409683b7092e2234050874d11461b4438d89b305f6038c04e8205064a0b6c11b82570d76088c3db803681c701bc28b85bf0d86254437c822a8057031c3ee874f00de0fe42cc856708421e9c41a870710c20edc38183ef111a1d340d281370186036407186bb12560c1419389b30ae60a24171871b114a1b5c36786250c7a21fc303829f05ae234c4a183c3017200ac1b343279256080438484c3064e20520d2c709035e069404e84c3136615cc144871b10ba1b3c26786068f3719b43cd82bc8fbb0fe4484474f87f215a422c44b584021aea063c567018e1f7442c8863129a1dc422b88230a0a113c423844310a20fbc210850f0e9e11fc42f8551096a1fca4a6c8650fbb159c21087dd0eb21fac3f787f10886115c22787e90fc21f9c491c49707de0e1420b87ed0427154410947dd8aba1f723f9c4cf06e2248c27047dd90ae25342ae80c70fba143c3f98845129203b40cf88b70549253e17082a501da1d1417887808fe7213c21b88448fbb166406384210a1e1d340cf83df092e0fbc45b82a501861bae48082cb8aa22172063c56708420b2c3c987f10fc61f7437587f30eb21fac3f7844308ae113c3f487e10fce125c1f783850a0a155420b80c70cf10b2e4a787a105961da24a7c5670842253c3d387a90f4a1d4c2218457089e1e7c3cb879d092e0fbc1c284170f3a0d443d1821386e2084a4a7c2cb129b15743b749498e9a113c3a2415585f6055422c4929909e113c41e491d930a24723a0c74b070a1d0212fc325057a097c16d406b809201aa493c77305e21cda48ac47f01aa24520cec0e30d59062e0ce818a818f031c3f6473b892e1f6a146c28d020905ee3a3871b0e75031e1b8869310fe078427083fb02f6134426980c687f70dc4349887f07f617fa48dc48912b1244e0858129119e0a9a45bc2e10b321f6417c878b136609bc45b871a921f036c07486ba914b125c12e88a50141123e2cc87670eca1ccc24b8555091d19ee1b8867a91ef0b2c3d348a191421c6a446c7a7108a2424247c3ef1119055624781510956055437048cf83d207ac35d4887920e0a9444382a2918b00c401f83ae80af0e5402b805e911b035448048318022006c418488780761aea41dc1b90352027241bc10d027520ce221856c9063006435e482d835e0272415c0e301b21aea413c827084610bc40c4827907a10a440b406b80d6027240ac6b701391f9631b80548f9b0b2c3b745c1860217023dbc4890dc11e6e102809c8ec7004400c801b0d511c8e00c801100360072377c0190036004435146bf898a104e24286e086fb0df4209469780360ef2336c04b009a0af22fec1f1060a0af22cdc59b0cd9082e0e6820a8b9b144c3af432f865e1d7c280876c865f141c281881e80e301c419745cb80e2244a2e1c0710b95170603886ee8b7f01c4494457980e22532008c071002100660388018803701c400d43d780e2243a057c071015d0cb6038832c865301c419443d580e21a5a1e9c0710b7d0f4603885fc84c301c4130409d80e202721dfc40b007a10321ddc4870dc102ce05680b304510e8646687c086af00f41d6433789720efc25d43178a2a218216fc1eb03a10a161c2841684830c5c16e40bf817e0af211cc1b106ad08d61f784971201074607482a882bb03e420e409b85f20a92048c411081a00fc1d0837e80e320dc41881d100e214cc2ae809081331a4c15940918f6e0244160879a81231edc04882c50fc902463db85ab0776026417f835f06b20b2439188f1036205742ab82a3062e26ea038c5ab041e0f4c04d809107a20f5c29e82850aba1edc2ac88330a0607dc2b6855b10560b043cd85c705fe23cc1518409007601c441383810b8207762678385111a0aca0e8c763106e07441e883d70a2a16ac11a88f70fca0864120879b05be0a8a0e8c91b106607441dd809b01320f541eb871d03ba1f3411c87e5066e15e43db8331051e170c2be8595106e20ec28a855b0ae623dc41585cd0a2a0f4c1e888a708420a8c152822103d6030c20488270702190c1d783711029170e2d586be8af3157441b433784721f942bc82410f3620dc16fc3bb0606170c1b585150aba23dc3db855b04d620ac16387230c3e20b40cf866e84730f441eb833683bb026411c88870f360b7c0ee85b30b8e05bc15241dd85b6077441b488787a20f5c12087e5066f231411a423985ee0be42e687e483bb) (q (ReplayFast.packedGroup 6 0xa3c36b86d50c9218f434683130e66067c172834705aa0b5c0a287510496067c36e875b0ec208cc13981af0b5610a42e6856c84df0c342cc8257000a1764162834d0f7617f408e80a10a1e1c6c39c86d7033e0b94324834704de1dd22fec0ed013517662ad830c8a4b0eec20643378a4a196c35983dd0b9109d6243895884af0c3413a875901e21f9c2d5856d0ab6144c3f487e1104e095a13ac30d01e2001419b85d9138e1d4c13a8764898711fc0cf8599115214fc2a384c284eb11fc2cc85ab119a15b43b6855b0a261d9c3b582750ebd176619b87330b1e143c3a9458f800a271a25cc3ef07e6041a1d0c8a90972151c4394337858a0cdc18680050f72001407889c707421e3a2c4c09b05b60a8c06d80e9039e1ae21d0c3a108fe16642d5856d0ab6144c3dd87bf0f6609d613a825c8ae30e1c088841e866f0b1419b456f8b5615f424486fe866f001439c8005066d097624b825c8a6b00143e14531890e1c8a247c1f7023d03c6078844f0ede0014078844f05dd11f60b283fc81e30f0c21080f10eb21f9c23e844308ae1fa43f082578ab2248c3f740f181e21084002859904ae1d543b28733061211fc0cf876f0886123c3b38753092e0fbc454853f098715cc480811d0186026a12bc0f1000a11f422b84430b321084162834d0f721ce43dd87b3092e09743438689115a21fc38d811d05f20a9412b87be88fb001417742bb85de1d62078c2bb089e0014078834d0edd03c618180f085770aec1e1c7eb000a1ef41628768857700144e382bb0a1e1e4a15dc005061a115c221842105760cde287834c85771d942ac85ab05750c962ac87a4861b0014185c76f05df1fc416287c2859716643f842bb8ebe1d9c3b683850e76228c368871b023a0bec12fc91b0af906063c383710ef9028618483070f55019616588448057066401f840e800b1574432855d0fe200140c0802b00ca02840bfc06f00c603b40cc40a18302019403480050056028406d810b018204e4152818302da0712050c56910ae05fc4274065800a060401580a1049a159c032425781860542126c0ed02760a9c3d7804b03d20da420740658056060400280650ad20e343d7830a82ff021c24b8599119e211442e850f0e9a0a9c2a883ef01862402043c423108901960158181000a215c2b483df10c2209c42e80650a022082032c599014220840328087054e012c045809301ca071409e4087892e0e140438037018619ac42281518aa21802050c0db021604ea043c9ad027616fc07c810b04ae07c4111806583aa106c08240058aba0012029c0a1066d001642b87f10ace16640c0802b0ad20e340a8885d0e121e9c430884f0e9a1c0c2a9817f000a2084029810b021e01bc032405380de23a423e813d0d7624ac0c3824d03890016383880d106a083c155811b0936014c04389b301f20012032c5170b7e019419241518ad20604015831310ba0d4417787a710c2213c42284cf07de0c34384806f05f6054415d825e87730bec1b3c7b70af90aee15d814c85df15a401582ee866f10741c2881684bf054409e825f1059093628b824c864f03ac35d432592a224e20bfc845084605fa186c9b30ae60a24304871a8617145c47142ef8f4e2184410884f108a0f0420d42e383aa106a13ac1710d15097621188ae82bb1d143a0873a806f17b40ae803684af047c2148385116509361f483b2830315740c042378ace21820ecc7910e361e7a0c0c85703021fc20d7c33710de22fa0c0c1810ede06bc07688f6835f15a442788f7054a143c45b819f0e9906060c080c30b3215a44278845092e108c1f781a50a1e1bac3a641a591ee1dba0c0c7cd0ede1e9c2878569054a1d34427819f116d05fe446874c80571574015886482ab145c2df8950829b145c06341298a2a031e2df82288173155406a8992805715740158856806f22b401b402b8fe200ac0638913017104160f481eb0d5502e601580c70ace02e408282cb11b102e62cc8421020a236422683b7092e143c3a688af0d0e22b438d80b9136504164308599084220842b4884f08b2125c1c283f901da0a9415388cf0f1603040a0850f12920be43ec89b304ba15cc36b86d50c7a19944bc89b881c707ac1c040b985f20a9448380c301b603a434786ab07de2402015c02b0fe100de2f6869d082e151c2a5858d0bfa13ba015c0c7041e159c210802b0f4e20d4406870710c2211446c8437104224a41c28497006e03e420e88a30da21c6c4d9808702aa1d32043c385092e107445186d10bda1a1c2cc819f01c626dc0c583370a7e16242c687950a42262201bc845086e24a424b856710c2236441083850e0e203441a8599018e1084155811b006e25240cf80531366001429f8543082e1ec42f688a30a42148c34386d1136e062c19b89890b19014e177819f092e0e142cc8573060e1c6c14488a90dae1b54369848108f2192431e86650d1a198c1a382d7083a105c0c581450172152c082400585de067c24b83850e0e20d42cc82ab0236130c02986d70daa1b4c32486250cae19943468663083a124c20b818b09720cdc2a6854b07ee11d40028347061a2472002c3850e121c1c4068835041e0aac08d826b020a021c0be809d00d204a4290800482530e1449684f309fe245a082c1050bde17cc29d85e30a4209342794053892e0e14383880d106a) (ReplayFast.packedGroup 6 0x5fc389417b8afe0cec1fc817a8393154411a417f85a207620bdc17f02f607242ae86168393215c0bdc17f04a207240bd82f9060605fc0d084310b321d3423f82c70f861f644d985730e0622a20bdc17f04a205ea0f6c0f5002e02240f64251858e0b442ae824d8dda1d520c5c7330b56097a0bdc17f0862062c3a680cd058e1f0c032817b07bd062e0e4818b12c2221a0c5c18b0edd08d628383fa83b302243a941c9839200140c58753000202220e4c0050f4d062e168817f80021cbc07880010e5e0b144a3417b8b3208d20b8c25109d900160028001139202243f8410587e60cd2078c0890e1d0016000800501122722040c57d091220c2002c001059a1cba000c00106d62194000c00101e200143298856800b03c400288a70101001600080050f7a03c421080810886115c42481050f4205c43e98853103620fc1f78573051e154405b855910a902de1c28501099e181c460869f016d0576483815c82e3072417c815d85be23c400e410580021fac00282bf0f79020642b8001800203c432987f1000203c43298105000216640788005010205740b880ed0f860c240bd809b106a20343838313109e1d344d98497033e15cc147871b0f161b5c36a86490c5e18f4346834700aa0b5c135827304da08cc0a281af0852208403788c90a2e03e411481f113d105ee076840d090e05ec0c581d102fe09320e8c01304ad062e0c484a882f703b40bf813e82e3001408288690f1d057617088b90626249a040c0010b320fe40788005084210dc22687c3061224a424b815d033e02044348835101a1c1c410824b05f21e2c4d98573051e1c6c45486d70daa120423c86490c7a1a341a389b900aa062c136814511d902060ae816100020fe4082894f0101057600083f91292001400087c310d2039c2024105800203c432982bf0a69037e09d80f913d1029e06182a8800303c400089e101be029c3f380f10002041445382e10612166441287fb0dee110c41e8497057e1e7418182f90e8a04743c0819f0ae60a3c38d866f0dae1b54139826d0c7a1a3402a82d7046605140d7410581be029c07887e7020a0afc3ce40a7800203c4453815d014e000406f84210886115c3f481710f26258c23f855907de1f843f783850e7619e43f6887f0aa221c20b8c4970fc205c439e80b9070a15643f741718aaa0a1c17d87c70ae60fbc3f085590fde0e1439d86790c0e133c3f6415d82e210840ae417181e2229c000415d814e03c4000826f0f26155422184570fd21f841f785ab0ab21fbc3f685010cb1029e00080f113c2029c06f80f10002057445385990612067c15f847f05c2110c22b81d109860be424b811d0f061bec3ff88190ae60a3c363884b02e218ec34586d100aa12f43ca83c282bb029c06f80f10002229c2218457057e076418182f90e8e05ec36a86650ab205720ecc7370f3e1e5c17d81d90daa199439d83850649029e00080f113c2037c184800101e2029c48388f105be1d5c34784c3092e156c35440a781be000407880a7057e229c0e8c47f0b32110c22b879f0f2e0fbc12e868906a219ec3d140a781be000415f856f0e6d000642280010fe1008611482270b7e0a844d6400180420b2c06f80f1000a0c240e8870912ae092c3a682e105f2067c19989b30f16029c211842f109e2084037837913620d1c320862700010de646782a1106d0006037884f051e15cc0cf8707101a20d4184811b0c6e22b44dc8055128216340a3822f046212442598257119e184c0f889e9020e17bc2f980090bc601e400082730bc2191c1a340a78ae611fc0cf824b05c20c244548491092e213c12b88cf06f2189c0534379919e092c1708707101a20d42fd8641068e09cc13687af0d760a9c0e380c30d95029e23f85730612067c4548497093212541478707101a20d408d8637115a26e402a858b028e08b411782310466147c1d081f113d2041c2f785f30a7600242f1807b06f2034c000827307ba0ffc05343a1892e213c2488707101a0e841a386470d1a12f43ae882100de184a1d0c26b04460894134806900de0274286857083a321a406f402180422112082c90711e21aac08281d0804300843f8426f920e23c416f86b48043037c1848421059603c4434878b12ae1d340cf847f04960be44d985730042273c454402184960be44d9828f0ae6255c3a682f108fe067c383880d0612108408d84411042019442e837107421264010802504de07c427289e909720d1c32086470c6e137a25cc707106a09ac139826d0456174c28685f110c212e426783fd112a197a272c6290c5a18e426fc68d00aa12f411783c384661d72137c8210446089c135850d068e21840b88644804b04cc153402183aa233c150810d018205044dc863b004a1f2401083fc8497241c48782a481bf03c400287ad0f7214d4137878f0496037c05088a70842110c26184970f7509be29a80f1000a1dd445387b90aaa108422184570f761ecc3df81e506e215643e084cf070a140427083430e75095e06d810d027601bc362424b85f2241c04d87af01b61ae206fc73901be1ce418182a281e30f0c12b826f049603c42c7879301da16ac2b68513061b00ac15342e5885214141c289a48577137c2a084e484df001415d824b861a166412b80f1000a09bc3aa8309138e1d4c2ad85fd0ece047424b85730e36))))) (q (q (q (ReplayFast.packedGroup 6 0x69439780e90262208404c885c8263114c037826f0276044c1c64099804a00dc43084cf02f6165c1a28341067e018c3d383f91212017c1b88099053a0a6c2708691110617b41ef83ef029a160c2a740e9818600dc0bd80250b2e0d141a0833f00c60694397885d039e0266012803710c2133c0bd8597068a0d0419f80630f4e1cbc02f80990ad2213c1c28299084a05442c084770cd502662678025006e1cbc0bd8421087a213c1c281510cd617b434e814d0b0a13aa031c2ab0e5e0a5c17d82f91366018c10782d30c6a18c430685670ad2213c1f7820f0f16143c3a68307055620d440683f910c2073c02f842510ba0194267837101320a9c0ea87f309c2120c23d87c90a9208cc290851c8133133c21283850186243c0a8825f038e19ac0fe869d04a613aa031c56710c21dbc17d82f913661e2c287874d060e20d4383880d0e1215fc1fc885d00ca018c267850303be208422983e505b6124404c85690552213c04b83ef095a118c40586910d3622b419a86190b220a4c14a82470a4201e403d887a81330bec1508569054603a422983e5071a15ec49a813107020eb2031c78b10ba077c28184cf07f201941b88214806f00940bd833b0aba00dc031861f0625018e0bd861f02f6165c2ac855b08aa15b427f828d051616dc1f782ad05960dc4212841b0aa219640ea82f9054e04740618573042100de04481a2804b018c01b8099029e059c1ab832506760bbc384817b0496009441084530a2201bc10182270452097415082790741080e0378453040e080c1e8890f027d00963e1832504960be44d9828f0afe0cec199885d05de1c240bd802506f207a412e82a1047b0e84103852704f208f413443a187a204fc09c8069021202721bcc32504960be44d98565064a092c42782a7045b1094116402582f616c43e1885d06e20e44192824b05f226cc14785730f16255c3a683f900ca0cec1778709084210f41c5884f07de009412e82a1069a147c2c586d70d9e18f443f89b908fa05421a6c50d10f213f4103821b07a2269c04e40258a1a00941138203121e0a9a116c2e10186243c0a8820303a608b4335432586760c2a0b3c5590131053e0b381a2813300dc031814f069a0c94430809906af21a43e140998e1205ec1fc809904af2084071c06f08a6145c137860b071a038c28b806f08a6089c11582590b7e0f44088c11102790266384817b07f20e441c387c310ba019412583070b620be44d9828f06a202dc42780990b1a124420f825702221ebc35d88cf0b7e0a9c09281270996088c1f581ff0139026604c86ce816f0fbc21280b686a3108421e884f07de02da192c34d064a053a1a6c167029f00dc19d81a30626053c1854313938e0d343a9414f82f6053c2db82ad91861eca0a7c28d029e156c145414f82f60fbc21282ad0a7e15cc08e814f0b5a0be427f865905950ab6212817b08aa0b2c1b8841b03aa0a9c061821184be190c10882ad0ea90b2e3df82c50ed50a363e082c50ed90a2e3dd82c50ecd068e364871482af01a409f40378ace0c4c0a1817b006e187c0e7403782ae0fe42ae87a710c2242402f8569109e10941c28037084a0fe40ab89090f4e2174189820f034619ac34883508347133c1c283ef05561a744568335051a068c3ca828b0be618340fe403786ae151434e82cb006d017e02f886086af19ac348885d06a3133c1b886e302a10a66212837105310a361f782ab0bda00dc19a88ef093a0a32192c61f02f50a6620d829d05310c4e0ab855d0349067606c819c85330a64321415782ae08da184c55d10c10aa622983d1027204fc087806a846f157411b41578286018c2ae815707f20c240bd419b85e2066c154430989ce073c410878b0ede114c032885d099e140c1f282db09220c1c2c686cf0d26202a183c5b10ae626cc17c82fb882615f216dc5b10d7d0b2e2c384ea855309cc1a3415782ae083c2ae829702860aac169850f0c6618d4125874d0c1a0be44d985730ad2213c42e83710a02133c1fc8065106a20341f78425070a0aa415381d509c21fcc348848308f61a744b6853a85531094061890f02a2097c0e3866b03fa22b43ca41578aba050c3c5876f02ae05ec1fc806510ba133c1b881df042b138434886990d3a195c10a841b07bd0856210843d109e0e1410a811e84df145c46f41cf9042114c037851707ca0ecc2b4838c82af14143b7414d87de109414241438aba1cba053c09d04ce14f2050c1d5014d018e0bd833b0612028403189a10f1e271c30f87c280c70c1c05089b3060a05ec336894b0aba06942b4884f00c60af42b380f9021e050c4308157104201bc0a64157884a0e14477867910fe16c41dc874d01aa054442e41438aba1e9a031c305060e26cc2ae81a50ad2213c336817b03e208041048205071a073c430882104de08244308385084a19b410283d1040207c40ab86bb00c604dc07c814311dd09be061885d04bf140427441cf87a20694229806f135e04fc09e809d01760f9c1ab86ba82cf022439741578cda042c09b80690182055c04e40a186120c140b380a10e2a0be42c44167860e0c1412f81670aba1f644d9809b121e073c16d41678e2e026c17c816700760b6c05e81cf0d79097e183825f0fb20a8a12fc9df02390976467876e846b133c281880a805f00bc01e897e845b08b43f2417f8f4e) (ReplayFast.packedGroup 6 0x9cc134861f0f2615744e3428b8aa6221414f426f84de1c62139c7190aba09be37689770eb109b6019821084d309a43f380ed0aae22d4000426980461fb43f0826904da11542ad85590fd20a9c17187ee84db155c00042698fda030c072873d04d21fac31f86711106156415987ee84d3030c3f6855d0f5a156c3f485590fde187c2db87590fc2095e0fb825e84a30fa429e424d892e107211ec36d057508ee2438830845b00840bf87308443003400b810903de036c09b421580421e2c2d7877884231b6409d4203830a045a0fac6810d4e1ba20f4c6a10c9d075e0f2840683a715fc1b5419b84c608320bfc0210236066c0bf41cf86e21d0a0d0c0cd00c618fa0cdc5630241065e0c3833082ff0b443b8808910c905ee0eb81f50e7d056e02c898d0299048616381210f850566149823100a9038628b853c8043079c0e7802102fe079c070874d03420084181817e81c3079c42e81590406079c3c581e710ae00840cb82f103a603820a1c15b01fb21dc37040e18b3208b40f3870901fa0084168819b0ede1f6417c8517136615cc2b4884f0856125c0bd88a904d611d407081e90285074e0f3822d01fa10d4427849708420bc42cc8021032e20d4406839105a2066c3b787d905f205ec28b89b304d609cc2b9871b01c222a436a86d3054211d424084790d1a12ec20883e1074619a443a853b10c2134411985210bd505ee2cc81e70fb20be41a388a11365056601081e7045a03f424584450a4a16c41f2815911aa13140c4817b0042079c38480fd054200dc10841cf8f860b1c01040e1854e089407980e10969069e05b857c834300840cd822081fb03f40f38021058e15a43e1419b85a207443b740fd83ce008407e817b859a1e9a07ec21503ce21744108021109e1c1c40681cf10ae05ec0d08599108a074417087d905f20c0c4d9878b0e9a1c6c36b86d5058e1924332868d0f86066c1a3826d046e125c2168501070a24b420e852101fa069a0e7c21503ce008408d81cf045a074c16387c283a7122c0e982a7082207ac1bf41d382b203cc07082a10d7608040e9833d0a6608ec4cf8222845b079c110c0251089073e0f381ce842b079c010821185a21dba101c02102ff046c166817e83ff0b243dc41e784a200820e8c8b1110d06962ee866707c5055616487bc82430cec163812082870efc4c3405f81ba0c9a010c05f02860d5c02f872f004215fc19d80010916112444e8709034a07440ee806f0d7605540d589ae834b050c02f81a483bb03ac1be41d180be00842bf833b0e5e0004224848b12f9053e01f83688043017c010884480bf050c0a781dd067615fc0e880010916079c02f897c83cf0cec2ae831283bb053c0ee8025067615fc2ae87b900020b040f341dd828600943ce41d188aa00020a7c143067615744d04143804a15fc19d814f0286211407681d08287053c2bf833b0286000422780ed0b6e0c320a1c025029e050c2bf833b000207740f3c61f0ec9077616287b8829f053c0a1c0250286157442280ed0afe0cec0e8c001089214920e7c2f902b1068e3b7872f04961e9a064c501034500b6064802c82cf14040b34151884605420d7c4230e75069e4af81ae8347154432c402d86ea00b20cec3cf066d059e2a887f28173108c05c415f8a0207720acc5b105f505462aa8914826315540d341238b52172a090c9770499043622683b081d316e419540e38372226a063c0e5033902de245853081330bfc48340678b7623e202fc51913510166212815080a300640088696807b0eac4e183b2805f0b243df402582f60cec01082cd05a20b1c01287a70f86016441085b105f60c0c3a681970ace16c417d83030e9a03343ec83e50ede145c183811b0afe0fe401782a703d600f435b8569109e0e341c08427075e0144110853d118e147c2bd809704ce1e6c0e080f912ce048c24885f5115a164201ec2050432231a017c5b105f60c0c1fc83e50a2e1c2408d857f054200dc04b802f01ea02ec2b4838d118e0e041d7821f057a064c0c3805e805f00f4017405f8af6259a017c3e50a2e019c01783af08720e3202cc021004a0b343d382c70f8605ec2d882fb10ba0c0c3a68567019a0dc4219886100be15a4427838502a219ac33885ed0caa23bc0908394805b01e40f38059005a2042031c67111060aca01bc5170b7e00dc1028224806f145c2df89d501390096128802182f600dc397870900c60c943e188690496026428680251042114c03782030041009601b8063064a009404c817b0f8621a442e872f04960be44d9828f0afe0cec19982ef0e120cfc2cb8391016e031c1bc81e9047a0972063c3250a1a1f0c434833b05de1c2421e838b054e09741a6852707a213dc063813700d2027406081590dc1031e0978109018d02de3e18869064a092c17c89b3051e0a841168565109d02660bd803700c60c943e188690e121cbc1fc8257013200dc43080630f8621a4192872f04960be44d9828f12ae05ec183833b05de0fe41c8838710ba019405b8351109e1294153825d03a2043424f815f0181026601b886100c61f0c43483250e5e092c17c89b3051e255c0bd83070e120fe448782a110ba01940718821070e02dc1a8884f094a16fc04c81ff0446049c20f849f0dc102661e885bf013a0fac48f40638ace00dc0bd80250b2e0d141a0833f00c6)) (q (ReplayFast.packedGroup 6 0x79e05b81e686370c6c194c1a90125079e2d980250b8e1e82012c02510ad063617b818d062a175c1ad827703cd0c960ac804a8637054c1ac831b03d90c6617b8216862f04ec1ae4265821e0af2033c10f0099009618c883f00ce1b7c012859a80cf0c6441f8067004a0992033c319107e1fac18b88530aaa156c424832500ce0474144895b103615f417083010f0a1d240f280d512660162192c85308ea0c943c2432785d20a7a192c55b10920fbc0f2895b103610940b382da8633099401086df016e0c643b48317089e11944be4317862e1ca218cc55d05821ef218bc2970aba227a132c55710b109861c288ef06860aca0ebc55303ad02162f6869d0109002e005826484af002c2e0419b8016066a089c00b022504b6005812c8247002c09140a78016029a0a7c00b029d085e0058216806f002c01b4129801604a20f6c00b107501c6005807083cf002c2e1417d801616fa0a9c00b0af104ee00583d6815f002c05740c780160cb204ec00b0651025600583d48127002c1e9408b80160982026c00b0139012e175817c80931eb40a98738803b1aec01085570d05005617c857c802714a4190859480170134384836b002a004c005801d0cfe079c01086b5062e1af434a82c10d590076005801500261c2400e89ef0e12005400580130042168c341401d83da00540058013062e1af433f8685002a002c009808b012a024c46b8325077a0124025801d0d59012e16081e6803b1c2400a80130016110c35483ef06e2154418c801d085e079c14b80c70d1e11fc1fe866b0d3a123c16d4049802a002c0098325077a022c04a809311ae1c240f38049009604ec061855b05b6095c35443258e12115c3668708862f0054009800b062d0c6602680150016004c0f687090096012449e86bd062f19fc16481e683db0054009800b03d90b4e27382d2814f139c05341b589ce06d2189c4e7118d0c26273832e80c323340304207840e0182183c4f900c10bee1c4806085df149c030420984120182172c4fb00c10b8e2af806085bf159403042db8ab20182168c50d00c10a6e288806084d7139c28d42698a160182106c4e70419096e27e8060848313d4030423989ce0e320f9c50900c1013600a800b002601340f6c1ed0d6a008438541ed8aae1c22026c7090a2a013402488ca818f06c402480150096031c09b41e78dce1574384419183220a620cdc2f7042e0d6c13e8260822701bc089819b124a20ea096c83b025a24920cdc44111fd019e17b85af0af9018603387a500c21db416083090f81048e1ad835f05060982053c51704fe0d641af80a712a2066c11440a7830e02a41d380a680c3079c43083170ada048c2328060821b01bc086890c83cf079c2d987ee836b0fa40478517118d063617b81b482df0c0411c414b886e1032099c44f0ad9019e03381e70fdd019e17f8066824702244304067831a2184033811b054623cc2e3803b0dde122424381ec8157026c4ef831902de0902033c8610b721c14184814b0e5a23c40f9886100ce215442d87890eda077c182895b00a6207c05581b10e9611fc15280c3130102ae42d855111e207cc430895b065e207c38283090296019c42a87890eda077c18287c110120d7c091826b07a60a0c4318319031e1f5c14785730532110c426849707de02ac09b80c301ca01643a5866b0cea19c4175846b0c6e22b419a861911060b54134859109a208bc32d40ab80ea04cc4494067837a16ec2ad806708aa0d7c12d80ab013a064c29c84ca8157023405585d483e7241c16f86a28297052c13f8359031b0a6c430414b8eda052c396830905921f020a5c18d0e0a20ec13d814a8397134c0f9823103950a6e19d89fa84cb0d7c1ad831d00e1079e43080fb80420daa030c7050ad60dac2ab855d03ce000413f82d101f601841328069026a0d74130829b05a7099c295426583ce000413f8073011e242a07dc27f12a208a4106802704c624fc1ae4061801e018407d820d04ca0fb429e42d180ce16f2166c0010fe100e601c838085970a242b98334855b0eec2be421786be0d640dc826082fb15cc16b8055028a051c36d405380a60a744208765055a1e742ac884302fa16e42ac88430aae211c4ad88170ab6157441e87b9070a123c34f86a50d26199416581bd107e209c24b84170a8608d43c0417d855a1e7417f828304f6235c0d4817d01261e0413587650aae211c2dc895b102e15e41ad87b904c2063c3e782170533272c4e642178ae607dc26781df0a0e1bdc3fd882508421154221883f107a0a3424b8385091e27a414c85e50d4e1a9408085230c22195c10b805d0bed0b2e2dc82b585fe0d7a156c7650aba0b043dc42a983720d7a14ec5b9089e156c2ae856d0a2609b4076829d05da25f214ec5b9089e156c2b685130aba09b414e840b01ba03ac15486ad090e006a154c4870582256214ec0eb06fd09b60cc840f001a09b2146c4970c5618b4331866505c9014e2d784650ab2194c49d881710860aac2ab88a704fe145430f88470ab61084400883f107a125c1c2828d05ee1f3c2b9829b0a3e164436a86d30cca198c20b80530a960ad4279429b927e14f41ae86b107d90a664ae8590851b0d641af883b04ce24fa139c38f0036004400c8369081509a612383c505750006134800084df21b402c40018aae1574000826e84d3) (ReplayFast.packedGroup 6 0x21141ab892110ca09343fe8678824f158c43240e780be00ac097812d021e039a092c38511de0d0c01840e780e216e409482b906b900c62678501134500ae02f810f0062039c0f68205025200c4073805f024a06c40de810b001608dc107884f04ba1d343d3838507221c0c05c802b108900c602f83910016075411b8031024e1574427885d0332106c42240e780be039c09d81430161039e0738143827e017c08780711242265c11b800b0076017c0878071021603e40ea820f109e126c12e86bb10ca0e143d38951049a217427f8679099e154c3fe40e7827e017c087807107320ccc1c483ab02ea247a058c10f00e20fb202fc92503da055c09e800b00be02c415e821907d902c602f813b04fa002c49281ed02ae04dc01d8399016223ec0b9807e80bf157449281ed02ae04dc2b183910792017c07380dd12560c7418a83b90285055e005821b00d204ec15e412b876e225c410400b846e16cc095800b04ca08040ab821f026e09fc0dc835d062a08ac27f851501860b842058821121e26cc42e87a7099e0dc414483c105150ffe0ac804a843f099409585b300d2087c18b434980de0e3409e415784ca08142d9815684cb16cc095800b07fe01c41a4826482af043c15c85cf009904ae13b812a80cf07b40ab80670271102e02f8844880b00141ae43ff844604ac0348316835706ec0d5804c87f70ecc1d8838708bd0fde1fb8101083109de13b81ec82ef0bdc2be846f0e3900d60bb803502f10fb619981bd06b90e6613f839906660d621ccc33307310fae3c788d10e710f9e1b5886481630ccc05840e3840e11a206dc0db0216038a1f2c489126d045618e811505790f861f0884487c714b42ca4281850206d21f0c0e90fce00842ab884687bb02ac2e34399827606fc005438f8c6e064a1c5c14702920f520ffc38f0759054e0d681bf009903a62ab88470b7203a402983050aba1ee418787cf13ee16e407480530aae211c2ae87b9061e1f3c182809303520e62074c08307ba1c92058c38907160c5a041c79d05fe020c28a87650b7203a41ac830500a602c2074c0830a2a1d942dc809301d20d6c0a9830507ce1ee2074c1a901631c942ae81fe81071e742dc83e1010603a43e782f50116048c14180b10a7903a63ce85b90ab61574041830500a60f842b682db07ca1d9413f853d05fe03a405383bf0715020e3ce85b901061f3c1f283e30ec90f962ae87b90aae0fac42343e18f3a16e42ae87b90aae211c1f083e50eca020c3e783eb861e0f9e02983e681070bd409183590106024a1f3c2c90e490f962dc83e384fe22421f0c55705a60b6a1eec089059e1d921ebc2fd12c10c9616087148327064c192404b8326012a1eac19310f506960c981a486c3064c1b043d3832619821b2c19306c90f360c988be8797064c2e4432d8326177a18dc1930ba5033e0678844861b0c6c0a94259835a0132116c0ed089e0c3204ac3890129079e1b885511111064e0c9855b1069064e41a8193105208b42898813085215740f3422d906a16ac2ae81e7084215b20f3c7b510520f4c0c9822d105e133c0f386a50cca0cb4412883504b21e641e683cb083a03fc390844f01da007c136432d879a0f2c21187da845b20d40c983d3105209643cc83cd07960cb441283ef0846105c33c887f0b56157441785010aa2140c409876108ca155c4538721045a1f7c3f18963014d0cb641a83d3105e1404281881311ce1d820c9c8351052064c19687e306660f4c12c879905fe0f543908351037a15b4012853906bd0f561e982590f321f8c19982ff079a0f2c15285c7018611d405b882f104a1544213899086fb02dc1d6838712f9064e1ea883907a609643cc883500420cf43f182ff0afa0e8c1be819309590f562bf836b10690f4e16d883487a30e340de83aa864b0bac19241cb83b6072a105c5170415004e2d48012879f16e44ad41dd889a0772002c5b300090f262578458878b12bc22e41c3895e070a0e2c4af03890f0e2578460877f12bc22d43bd895e0fb21dcc4af0955009626580248767132401243b1898e00921d6c4c500490eae2668024837706ec01241bf837e00920d5c1ab004906b60d68024874f127c01243a3890a00920dec1bd00490e8621e8024871f10e4012438d88a600921c5c4c100490e261f58024870f0f94012437d897e00921bcc4a300490db62508024836706cc0124369891a00921abc44900490d4622a8024869b16c401243478b3e00921a2c5bb00490d0621d8024867f111c01241b7836e009219ec5ad00490cde2d28024866716d401240058b3a16c4002433185ee16cc13f8216865f1144012425984b21f8c196c0fb10690966196882f106a0cbc3da82c104b21d82197c55d10690cb641a8721059e02243b042598c3e009428a85b912b620cc0998813104e20941e783cb0792133c28083710fa1082e13f88e483cf0f2c1e784ea825707b4102812b124906e628b89d882af06e40ab415d84b2082a071c92501c607b409d886b026d05561b88642804b215c01280fb0fd5009642b82db02aa214c26780250f42215c17f815d0ed2140c2d7855b109222e4479883f01861fe44ad881a82ab215c39481e70aba0554453876883cf00943d088570e52079c195876910ae15740aa432b85fe16bc16d855d014d079e0f388570ab6116a0c9c19306b5))) (q (q (ReplayFast.packedGroup 6 0x112c3ce8551087e1e7c1f7832f0aae1ea424b816b0e2600843c9855d0f1e22ac33c887f0fbe05a20b5c79708ae050a0afc15f0ea505a639b83010add057e16488fc82af0d440a7c55d0b56053a0a8c08d03520642033c5b90b46019c3c9414f8f1e0dac01087930ada053c18789b305ee14cc10b414f8f46050c01087930ab61e7c16d800300a61d4c00f81df0835050e0a180fb0f25050e3cb81318b721b3206dc55501b5032e1a280ca825f17b41fa833508ce0a1202bc6550cc6015a030c25502e1015e03080570bb6183a096c2370f8504a61758573137205641c540ff81fe211407487e681ff03fc1664127852e045e1cf872e821f0a5c082c2af0e5d03fe2d9895481ef00143e140f384ee066a06cc2910209032e0db835e810b0ccc1ad8359035a024a03cc209053603da009c5a90026054c1d9406189d613bc12981fc803f01e43c5801f00c21e1c042877305fe032c39a80d90ea20b6c04c82a501e61e040d0877d0a320cac46d40f3916203cc32540d98f160184164892e8197032c042877307ca1bca042c78b125e0b0c030401f8f160b6c3c5892f0f16007c19f8781065e1df41a087830842018407f82610f0d007e3c580610aba1dd42ad878301fe1e1c0428781084e098400f877c810b1e2c03c834500c2046c05b85c7021e1dca03cc78b01f61de2030c0cb0f16036404280610f16045c388807900421de43c081290ab61e0c21187750ea21e1c2a882db12b6049a094c47508fe254c39a40858aba1e2a030c78b125e1c443c5835100c2045c3c080790ea207dc04280210ef20f3c2ad877d0f06057c3c3408581b21e2a02dc505070a07dc1f783fd0cd619c42f6869d010a195424984ef02020e4c1ca84d709aa0f6c02d83d4824f0fbc3be87870302265424741178e22032c3c581170a26113c3798125890e25f208bc1330f15032e065878a80f31e2c28a807881fb02dc4be407981fa1e2c03c85570f1a085401084650ada20cc49787790efa113c3c18331070a1e041f78777035e1e1c14785730cca133c2a8865e80f31e2c1a8856d066e0d1403c410f8f161c442ae82c30ee903f616d878a81b3155c3c640cb8b4616e403cc78d00421de203bc07900ee02f614783fe80e7148411986050c7a0152002c76f017a001409280050ede01cc05e823701b215a411c884f03e2240c17f885d043608740f581d1054a21141e280c311c6097c41040bf8b660c4a002c563000900b602f89b2800b1dbc06c8237021e02f4039802d0e5e21143d3820510ba02fc002830105ee1d343c589b30196208408981b506ba01340c4818301f904560b5816900f204b2065c0cb0aa6079402f86211106075a089c13b06960a0205fc7a7108a027e00282ac805b1f743d382050e5e1e2c04f80bf063e00b204fc005031a26cc3c582570e9a2174174828903ca036c1ef402d90ca00140c689b304ae1d341748707101a0c1409d809f050200b441040bf8666049c12c835c80e702f4087823701b21dbc08987a700e621140678909017e0c544d9828902761adc42e8821099e140408a40bf8ad2213c1f7872f084e158c43280bf0f4e1c1c406878b025e04a40ca8475022e04c4170830105ee19ac33a874d13660b2c312860309ae135402f816b02d2078c096c07b071504a62b48563057a04bc0c2811706a6005c37083b908e5045e3d3800506b104561b8878b01230b9c0f2828a80e7044c3b780bd021e08dc06c872f022a04a415e8569025e0614101804d100e0034096823f00e6088c08b80b70121045e0c28116825f10143d3412d857a02ec4df822504460e941d441298e5e045435b8127011a0af408bc5690786201c08b800d0331049e0df833306b904563d38707101a0c1409d831f062a027c43289b3000a1adc12b82ad10421d34170878b005b21740658289099e154c0f28501053e00b41c7861c806f0b4c29e4017857a0d7410181bf030a003400b81ef044600dc03941138ede02f4089884505fe0742089c76f017a044c12e8569109e045442e823701b21cbc1eb874d019a0bfc15280bb124a01341cc870302b61adc410412585fe0e62089c9030179043e3b7827f0179042e1bc83b281ef0c7409d807111d5039e3118621112a220c26d40db82a2035449940d98ede002c05ec7f10042049a058c36d07460eca033c0210f5100ae1b7888880171574033800b0056208405880d9105502c6015882100de042c058813b05721ada058c06700562084037810b021e01c40b74067841e002c05e825d0f4e21742a98237099e00ac4108113109e01bc0ea874d01b626cc033884501ee0fbc06a810b00be187431182cb112a21940a8831f0161019e005802b10420fe403380d90815019e0158821089a019c102820a81b702f401588210016036c0a786bb01ce00ec226840e81cf002c05e83150e9a083c12e802b104201bc07b810b01ce049a085c92503da04da073c02b1042044c427884507de083c00580bd04ba1e9c07c80b1010e125c0a8898d0831036e005802b104203660e6820a817b00ac4108113109e01bc00581d501b626d408587a71212211449281ed069204dc06180d9017a1d340a886750c4a017c4d9831505ee0b7202fc289064d00ae2b4800b03aa08dc107805f01f2042c08780710056108409680e7109e09741c287a710ba133c28081250aa6) (ReplayFast.packedGroup 6 0x7400d80fb0002003419f834101d200bc01b855d02aa0b6c06680470ece1d5402c898d0aed011e0068088808b07540f2890300cd00de2ae801d0a0e00bc07d800100360cfc0748341001a055416d80cd099e007c0ef82c9027e1eea017c02f01f6000400d855d001a055416782c907d500be16d855d01f6000400d800d02aa00bc399875506d20b0c4b48066805f003400d815501f6000419f80e90682108400e85b904fe009c3a383010195009e1f780c905fe0c0403382c30e71007600e8026805303ec0898000804f0034014401b801a006c013802981121daa013c01b003b0034395855d005d006e0138029003a03ec00080e9003600dc2ae8754806f16e4161806704ea171a00dc0fb00020b6c2dc800d0aae1454001827f0aba112c4aa80ad003605dc189401d87f200a401380fb000216e400682db003a019c17f803700061574053855b077d00de07d8001004e00a400e806705fe0b6c2a8836b12d211d40c581a1019a15743af8755006e1d9c24b8802803b007c16d80fb00020794022855b07f216e400683bf000615743aa8767101e0072022c297001a15740364029804e0034078402786d603ec00085b9001a009c16d80290e3e0114392818100ce15741924045808a156c393402985b6140c267800d01f600042dc80810e1a007c09880370842112c393872507de06242a8847f00921002013c55b004e00a407d80010b72011c0258513059222f2025c56d11e610242e34047808e03ec00082970106033423f855d0592154416d8503099e007c3dd8975009319c4441880a808f03ec0008297008d00a6167802901f60004023c2c90aba0faa014c55d01f6000416782db00ce16e417f81a101d215f416482ec804f0b3c033402385ea0102006c00d0a2a00a4155855706d6008400085b9079e000c1a8802305b607b413f8157003601a41de4023801a16e4001835104fe0f3c28a80290556008c1ae813501c6009c0594023801a16e4001835104fe0f3c28a80290556099c05982da801b008c2d5800c8083012410b828301150036023829d0052011c16d855b001a155c07488270082217c40e8701100a1dac425850503ee125c1c2828d029a19f432a866300ba13bc278854109ae135429182c1009627a40818101065a0f2c00483d306e6016a025c06705fe0cec08e83dd02d5010602380e90ab60b6c00680290082019c16083090ece1d7c0c689050ea1010616d830901d2156c2ab82ff00821d9c3b8875f092e056c050818c8083007c074855105b6133c2ad88270aae01040fb81df0096208c3fa8819092e0fbc2e3847500a21374447898b08c61a4434c852106f60ddc2f6889507ee10041ea80c30e7e026c08e404b803e156c16d8557032221440ef80310d32225434d86190d2218dc3ff85c708ea059c2ff87630a9a030c1f2809b0e8e26cc06981cb05d60c3c138804a808f00a42ab8046801b00a42ab800d008f00040108771058a0002006c35100520aac2ab81bd0ada011c1f6835f001a0bdc358400d86a215b402383ed037a015c01482ab053200342ad8118801b003403a80ba805300a419e835112b603ac001856d09fe07cc02383ed060a014c06e813b0f7e1ecc3aa801f0ab606443dd40dd80520d4419e895b01d606f4001856d008e0fb402b8557071200941d5846d0ab612b202bc08d031e0a62023c1bd012614e40a8802480530b6c08d8557008e03744d980eb0b720f3c2ae87c50f7e1ecc3aa8573099e14040018421089e110c07487bb0aa20dc41f78497070a06340a6815b030a00a433e829300ad037606e80eb81f6000206ec0470b720bdc18688dd042d011e1b58021000216e4023811d079e15742ad87bf0f661eec0228053060a0bdc024c35b0652085a023c5ab041e256c1b5855d0ab615cc01087ad0f7e1ecc37287bb099e0c241c28429092e01143dc844f045a09b403380c301d6037414480490aa60784145829f0d7206141b783750c4a071c1b2852103e9011621481328083011c020804502861bc2024c33b05c20124179801e8323077c0c6c0310d32195c34885ed06e20e1420d842507de05341a883930962059a0abc157045100de21f8130803b0b043af401b806e0d7200cc0890009004600d80190022007209fc55106e209ba079c0f3063102ee09e80bb027d05ae3f6816b0fa9062606180d511e61c4a040c301010100ae1ed802a830b219c20b41818476171a0bbc08f012e070a0b8c3a7076105561a681730e62008438c817102ee1cbc089871f0b8e1c4c17b8717051215cc180870d05b606042108341067e1c9c39289bd02aa1caa0c0c9970aba0c943874113865e04c203cc11300f1005e102801682ef0d340b8857c82eb0dac397417383a61cba0b8c3a310610246144809082df019c3d3416b8b6605da0afc38707a102ce29e80ad877a02cc04780ad02af2544106414f870e0d1c1d64055851e0c3c02a406780ce0b6a0a1c1e90de9019e0a1871300ce14540af414380ce14543a985570f521e8c0a181570ab6053c227879f08421e74099c385042606ba033c7a3099e050c28085570f52019c010879302d61c4c0ab855b029e04cc3cf84210f3a125c1c2837107de06bc470867d04260f64331875309d609fc488416b8aba1e3c08d82c903b105a606680588287050c3d1406d80da07ea0a1c1430f2e)) (q (ReplayFast.packedGroup 6 0x11d4004803505f60e0c000801100ca000c0f6835b031e00c406183e1007f213c24b8087132100d600880090b6609a4001800105be08dc0248035007a0f140f6835f04fe012c013403587d214dc4a2804c804f009c3b7403380021dbc01a8058802316cc034400980220024012c5b302de0bfc03440098022000c000880d0e0e217441080750aa60b8417b801f016626cc0f28289001213fc012876f025a09fc0218055053e030c2fc837f006600fc115405588c60c3c2b9861d0c4218dc456891900aa26e403b8159046608bc0a08147028a091c1b0887709221644127819d090217a2066c12500850026000801110ba2084004812c808b0004292400980ea0bdc4d98289003e079405982e10aa6000438382ab00260a7c06180c501a20eec004810f0296213a004c0c305c20004383880d0006125c0048691008a010a004c30f0ae618dc456805502b21644119822f0011004e18785730c3a188431b888313720564009814702920d8415d400980121aba022c23d0bf1004602e8045019a0004032885d0ede04b4143827f00060004422842f06e216cc00f80dd0166004402080ce8023007c0f2801101c30a1c14f82e7003103760f280d50c7e0bcc49940cd808a16cc000816f0ede001417f85c704fe23cc15a85d106b2061c03880810155020e0b782ff0345011602e80430b66000c0008025008a0f8421780e101ba034c066816f101a1c1c42e82370e5e0bfc00f83710f86008c0ef8881136618ec30a82eb061e09c404140e18b6602cc00e857c81bb000c1f0847f0006000442e801f03be2602022c0dd000216cc42280cf01aa02cc02240dd841e007c48280030b66000442e8845059e260439782c108fe1f0c059830c8083006c1af40198b6626cc17b804100320162065c26904a103262208238818f05f407040bf82c2070a05ec161038902de0b080f480ff058403f401b8362006a059c301003502c617e801a815b039400d40ab8afe0ce2053c59507cd029619183e681470c841f340a1894e0f9a04fc52907cd02762ce83e6813716841f340958b4e0f9a045c2e307cd02262b083e6810b158c1f3408385d602f203bc2eb00ed01ce2ba807281030bdc055407d8aa2262a03cc42f039100b6000802c80db01b415740758002027a038c2d101c501a600082ac80330a5c00c40678002217202ec0011041016e000870680b30004397405780022032029c415072201bc09589d900e206a40884051814603ba027c31b079a17141198295126100e601c83ae809309ec0248358809707b41af852f04b60574151404985de098c12d4045861a0e5a01ac2c90f8500b623f801b0b660c041b34027872e05ba012c0011042141c42e401d8912006a00bc96f07a9004607386230c422254441802709c5000e1a680430746004400b800302aa01142e38001073e0e641574011809200740008003005a117c0228011069a02341c481bf0049005e016803500060554021834d074601142e38001002e04ec157403580060124022804307460d340008093069e0de41fd4017805a000c0aa8043069a0e8c02285c7000200d40a9804b002e0e7a025c00302aa010c1a683a3008a171c00082ae806b0d341ae8044805b0114000834d00860e8c00181550b8e15a4157401d80860e8c1a68387003a0e9c0ff401d80060554021834d074601142e38001073e0abc1c3800300860d341d180450b8e004413f8517073208dc03c8017017d000e02281bd00060c0401a4003803a0e841a68043074601140af85c700020124484801f003621740b7884f104221140f280d500b219d40018625005900d6022804307460d341af80930a6e042a001c04505ee000a00ec001069a010c1d18045003e171c02481bd02be00741d8837901260eac1c48471006a006c484885d02de213c410884503ca035402c867506be189417b802c806b0c040bc803500f90126022834d00860e8c024815f06ae0492024c04500860d341d185c702aa05bc00cc001024e0b3c00c404580220f9c0008044808f08c411983d480870004370401980320aba009c4d109b900460008043008e00441a68013012a0f8a023c00100910046008834d00021b841b683a306fa053c1d6884510420f64023842500950046000801100870db437040118842000400883d9070e158c021835710fa2114025c2e30002011c1c2885d099e14040f340438002012c3f84011869a00040218011069a165416685290ac606ac025c12102e500461668011069a00040bf81550376010e05886e080230d340008043108a069c05b83570766061c0e0816d01fe21dc00840438002010c024c3a30dc1010e1a682e300020b340bf8155071a21f4063809d08420ecc0578197036604d42c9824904c6006c023853d09fe09ac11181d510ba0e141f780010aa2133c1b8826102ce22644448043090602943e181030349011e0008354808b00843f840378606006a018c139009e04da017c0c301ca18fc00d402980021dba013c54b09b2100a012c3ab0ce6009200ec3a302e1000e19980030109006e000874c801b15d43604003811606fc09140018002006c014855d0f660034044871f05921d7a000c0fb000216e4017856d03e6000c00e801b005200340aa855d0ab603f400f80e9008a10cc0188699112a00dc0b48026806f1d9c16487ba805f) (q (ReplayFast.packedGroup 6 0x16cc00e80010052001413f82b506b200540c380ab011e02fa004c00b0002046c02d8057000e0084166800d052e019c17f8025010616cc004801100ca077c011830d0a0600b44d9803105d60a3c007842f00f200aa007c11b052e020c0fb8007061e0a3c175857300ce133c00786910c4e18dc34e80d9066a0adc16b877f07de05141b1864d020d003e033811b052e08d4041400b801a001c010800b05990036000801702de003402d8057000e0084166801100120bdc4d9801300ce07942a9801900be03140688289000e15cc179806703ca035c348869b0c6e05ec30c800f0b8a09c4117819306220c6a00cc0670aa6009a009c00700420b3400b801105ee26cc4228005020a001c07b830f00420b34014827f02de0a2403380090006003417981e50aa6016c02b803900ba140400980e101a2001c2b98067099e01cc20386910f9218dc16b812902ca0dbc0174017800205bc006805b00ae001c01082cd0006002400d80170031009e31088830469005e0338503099e03540f28553000e017c048861d0c420ddc1bd817b059611ac44183f3002d006e033800302de00340038021059a002400d882101aa0bcc0f28553005203dc002828701c2036c30e884f0c4e009c0368058804f145c13f85b3000e03cc095806f0416014c4d9890d03e200ec06f401180222112006c001004e00c40038021059a02cc006820f02de16cc1868126804f0004006816f05560e5a006c001000e0084166802904fe00142d980b300820412003c007003d002e05880ad0549001e0458085001605d400382c90061001e014800d0066026c01a8099001605d417f8085052e000c0338001004a09fc03283e1056a0d6401380a30152083400386b709fe00f4410403585fe0072019c03302de002c00082cf0e5d00ce0058001000a041200ec01d0af9002e006800b01360bfc01a835906520d6a015c69f0ca200da005c00b000205bc16080850f85006e0f2855308fe03742a6803e8017002c02e805700b600a400080f700ce05bc2a9800d03ca0cc44d9840700ce154c0018287001a00cc06e884505e614040f2800b099e1a4434d86370d3a189407080d1018a03342108437109e0e1408f812f0056179415883d5008e1bf2005c01b001a000404d82ff00160c343e1400b801a026c005801b00021dbc14b80670b8e0bfc012804300ca223c236851f006a029a00dc00b02de00a416080850061002e006801b00de002c13f8517000e055c006809b04fe0d6417f800d0016012c3e1809b013e029c13f851706b206e40ea806f000605bc486828705c215ec02181dd0142211406d884e803701bc005801b0089012e04a84648067006c04d80b306b600cc020404584fe026c28b800706b900f626781cf03f100de1b8847f099e0acc03e86910d361a643e4854707e20fcc31b8619112a18fc069802f008e0b6416a800f02c6051403081db04860144027402f80f60f6c1e3400f848a058c16c400d859a012c006820f0002016416380f6801b00f4006800f00d20f82007c00d00ba000c01e8001011600dc033847f001e0a9c001806703aa00fc1f7804c801f018c017400d807a00341f088d901da0112006c04b0a2e01bc001803d013a083c000800504960be404589b300b6015c01b819f07f20034035827902fa0154106800f070214dc1da80c9075d0156025851700de01541138109119d01ae23f851700de083c00281b902ae0a84467808f012e027c05e80c7014e02ec09b83d9092210841db80f90fee12da006c037000611fc03385510096145c037820f01ee0a3c002803d003e0bc40cf800704f205f4057818f027a015409b8421076e083406183ef038e10043358675001a180c08a406981da012c02185f90f5e0dfa003c00702ad0156025806f0a2e08a4113817d0542233c1108183018100f6025820f007a0afc0b74037806e05bc166804b041e000415f80f6809b0224427404b80020214185403f885e059a01bc09d006e007600e8042807b000407b4037806e15f201cc517021900560408014806b02940138093055100ce13e8026806300043e14027814a028c02640098116010c01a803105fe002413485b3004e024c065853d009a08dc134804b040e096c1ce8070804f00cc3bd803105fe000401c8237004d00e601882ff0b66000411b85e7020900d62968001006a00e401e8127004900f601a852f00620bbc01980b3001216cc0ee844d03da01fc13986c3009a1dec1ae4039806a00241348241007211344d54039846e00040878024806b00c417f8009000200e411b8035060e082c0824035801200e4297803105fe09a40018001007a00d44ec806f118a243201cc03105fe000429782ef001209a400185b3007e015401c82ff0002045a01cc08d03da01ac01c80b480ab00040018009006202cc17f838305f621140b7884f092e02e201fc241007a00d40f68317004d00d616f83c4806715ec018c5b30afa00c41af8359030e00cc040803505de08dc05540358b6600440048035006200cc1f0835f06b2061c021857d003a11d417d83830002019413480030a7a032c1cd839d017e04ec4788211018600fa019c5b3001200d4018803280970004013403384d2000411b82e5048214f41ce8229004d00c613f8031046e00ca024c2a311e6222c01d80b68063024c13d85b30afa) (ReplayFast.packedGroup 1 0xf80030012001c01082cd001a0a5c17f80250b660074000820f0091000601082cd05fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2225677 : (runProg 6 (evenMask 217) (s2225677,get4 s2225677 0) p2225677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h60 h118 h120 h122 h123 h126
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u54 := (R u118 Z2753 118)
  have u117 := (R u126 (R u120 (R u118 Z2781 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2790 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2793 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2794 118) 120) 126)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2225677 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4088,(R u1 Z3 1),(R u1 Z3 1)⟩,Z945,Z2140,Z3456⟩,⟨(R u7 Z304 7),(R u120 Z1227 120),Z2344,Z3724⟩,⟨Z509,(R u126 Z1542 126),Z2650,(R Z3927 u114 114)⟩,⟨Z728,(R (R Z1763 u102 102) u114 114),Z3213,(R Z4008 u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4111 u60 60),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1008,Z2223,Z3568⟩,⟨(R u7 Z339 7),Z1331,Z2411,Z3787⟩,⟨(R u28 Z554 28),Z1588,Z2817,Z3949⟩,⟨Z777,Z1858,(R u126 Z3294 126),Z4027⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4134 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1098 u54 54),Z2258,Z3614⟩,⟨(R (R Z436 u89 89) u105 105),(R u28 Z1396 28),Z2479,Z3854⟩,⟨Z599,(R u28 Z1619 28),(R u57 Z2916 57),Z3968⟩,⟨Z805,(R u37 Z1909 37),Z3319,Z4045⟩⟩,⟨⟨⟨Z179,(R Z4159 u60 60),Z179,Z179⟩,(R u71 Z1169 71),Z2274,Z3670⟩,⟨Z476,Z1500,Z2565,(R Z3902 u86 86)⟩,⟨Z652,(R u37 (R u1 Z1666 1) 37),(R u123 (R u121 Z3037 121) 123),Z3988⟩,⟨Z879,(R Z2034 u56 56),Z3385,Z4067⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4093,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z952,Z2156,Z3479⟩,⟨(R u7 (R Z317 u5 5) 7),(R u57 Z1242 57),(R u126 Z2365 126),Z3759⟩,⟨Z520,Z1560,(R u120 Z2678 120),(R Z3934 u60 60)⟩,⟨(R u71 Z740 71),Z1799,(R Z3232 u59 59),(R Z4012 u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4116,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1021 u92 92),Z2228,Z3574⟩,⟨(R u71 Z365 71),(R (R Z1340 u92 92) u122 122),Z2432,Z3805⟩,⟨Z576,Z1594,(R u120 Z2841 120),Z3953⟩,⟨Z790,Z1864,(R u120 Z3299 120),Z4033⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4140,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1129,Z2262,Z3619⟩,⟨Z451,(R u28 Z1402 28),Z2485,Z3875⟩,⟨Z609,Z1634,(R u57 Z2925 57),Z3973⟩,⟨(R u1 Z823 1),(R u37 (R u7 Z1962 7) 37),Z3328,Z4052⟩⟩,⟨⟨Z184,Z1177,(R u37 Z2294 37),Z3690⟩,⟨Z480,Z1506,Z2606,Z3908⟩,⟨Z675,(R u101 (R u65 Z1692 65) 101),(R u123 (R u121 Z3041 121) 123),Z3992⟩,⟨Z892,(R u120 Z2056 120),Z3393,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4102,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u28 Z972 28),(R (R Z2168 u105 105) u122 122),Z3515⟩,⟨(R u71 Z322 71),(R u57 Z1251 57),Z2382,Z3775⟩,⟨Z526,Z1569,Z2683,(R Z3941 u86 86)⟩,⟨(R u71 Z749 71),Z1818,(R Z3237 u59 59),Z4018⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4121 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1028,Z2236,Z3581⟩,⟨(R u71 Z369 71),(R u28 Z1346 28),Z2437,Z3823⟩,⟨Z583,Z1600,(R u120 (R u118 Z2896 118) 120),Z3959⟩,⟨Z796,Z1868,(R u126 (R u120 Z3304 120) 126),Z4037⟩⟩,⟨⟨⟨Z141,Z4146,Z141,Z141⟩,(R u7 Z1146 7),Z2266,Z3653⟩,⟨Z457,(R u28 Z1411 28),(R u57 Z2493 57),Z3883⟩,⟨Z628,Z1647,(R u57 Z2954 57),(R Z3980 u86 86)⟩,⟨(R u65 Z849 65),(R u101 (R u71 Z1988 71) 101),Z3337,Z4057⟩⟩,⟨⟨Z188,Z1194,(R u101 Z2317 101),Z3712⟩,⟨Z485,Z1514,(R Z2619 u59 59),Z3915⟩,⟨Z691,Z1726,(R u57 Z3117 57),Z3998⟩,⟨Z917,(R u57 Z2070 57),Z3425,(R Z4076 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4106,(R u65 Z32 65),(R u65 Z32 65)⟩,Z997,(R Z2193 u59 59),Z3534⟩,⟨(R u71 Z331 71),(R u28 Z1290 28),Z2392,Z3782⟩,⟨Z545,Z1582,Z2693,Z3945⟩,⟨Z771,Z1844,Z3274,Z4023⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4130,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R Z1072 u69 69) u86 86) u117 117),Z2254,Z3591⟩,⟨(R u1 Z398 1),Z1384,Z2458,Z3835⟩,⟨(R Z595 u92 92),Z1605,(R u120 Z2904 120),Z3963⟩,⟨Z801,(R u37 (R Z1888 u5 5) 37),(R u120 Z3308 120),Z4041⟩⟩,⟨⟨⟨Z156,Z4152,Z156,Z156⟩,(R u71 Z1161 71),Z2270,Z3661⟩,⟨Z467,Z1472,Z2544,Z3896⟩,⟨Z638,(R Z1654 u92 92),(R u123 (R u121 Z3027 121) 123),Z3984⟩,⟨Z869,Z2011,Z3351,(R Z4062 u60 60)⟩⟩,⟨⟨Z264,(R u120 Z1215 120),Z2333,Z3718⟩,⟨Z493,(R u126 Z1533 126),Z2639,Z3922⟩,⟨Z702,Z1730,(R u126 (R u118 Z3199 118) 126),(R Z4002 u86 86)⟩,⟨Z932,Z2117,Z3443,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4090,(R u1 Z5 1),(R u1 Z5 1)⟩,Z947,Z2141,Z3458⟩,⟨(R u7 Z305 7),(R u120 Z1228 120),Z2347,Z3733⟩,⟨Z512,(R u126 Z1545 126),Z2651,(R Z3928 u114 114)⟩,⟨(R u71 Z733 71),Z1765,Z3214,(R Z4009 u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4113,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1017 u92 92),Z2224,Z3569⟩,⟨(R u7 Z340 7),(R (R (R Z1336 u89 89) u92 92) u122 122),Z2412,Z3789⟩,⟨Z568,Z1589,Z2824,Z3950⟩,⟨Z778,Z1859,(R u120 Z3295 120),(R Z4028 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4135,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1100 u54 54),Z2259,Z3615⟩,⟨Z440,(R u28 Z1397 28),Z2481,Z3861⟩,⟨Z600,(R u28 Z1623 28),(R u57 Z2917 57),Z3970⟩,⟨Z806,(R u37 Z1910 37),Z3320,(R Z4047 u60 60)⟩⟩,⟨⟨⟨Z181,Z4161,Z181,Z181⟩,(R u71 Z1172 71),Z2276,Z3674⟩,⟨Z477,Z1501,(R Z2566 u54 54),Z3904⟩,⟨Z657,(R u37 (R u1 Z1672 1) 37),(R u123 (R u121 Z3038 121) 123),Z3989⟩,⟨Z881,(R Z2035 u56 56),Z3386,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4094,(R u65 Z19 65),(R u65 Z19 65)⟩,Z964,(R (R Z2164 u105 105) u122 122),Z3500⟩,⟨(R u71 Z319 71),(R u57 Z1244 57),(R u126 Z2367 126),Z3760⟩,⟨Z522,Z1562,(R u120 Z2679 120),Z3938⟩,⟨(R u71 Z742 71),Z1813,(R Z3233 u59 59),(R (R Z4014 u60 60) u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4117,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1022 u92 92),Z2230,Z3577⟩,⟨(R u71 Z366 71),Z1341,Z2433,Z3806⟩,⟨Z577,Z1595,(R Z2858 u117 117),(R Z3954 u114 114)⟩,⟨Z791,Z1865,(R u126 (R u120 Z3301 120) 126),Z4034⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4141 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1132 7),Z2263,Z3620⟩,⟨Z452,(R u28 Z1405 28),Z2486,Z3880⟩,⟨(R Z620 u5 5),Z1636,(R u57 Z2926 57),Z3975⟩,⟨Z833,(R u37 (R u7 Z1971 7) 37),Z3331,Z4053⟩⟩,⟨⟨Z185,Z1182,Z2299,Z3707⟩,⟨Z481,Z1508,(R Z2615 u59 59),Z3909⟩,⟨Z678,(R u101 (R u65 Z1698 65) 101),(R u123 Z3084 123),(R Z3993 u114 114)⟩,⟨Z904,(R u120 Z2057 120),Z3397,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4103,(R u65 Z25 65),(R u65 Z25 65)⟩,Z973,(R Z2169 u122 122),Z3519⟩,⟨(R u71 Z327 71),(R u57 Z1253 57),Z2383,Z3776⟩,⟨Z529,Z1579,(R u120 Z2690 120),Z3942⟩,⟨(R u71 Z751 71),Z1839,(R u123 Z3255 123),Z4019⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4123,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1032,Z2238,Z3582⟩,⟨(R u71 Z370 71),(R u28 Z1347 28),Z2440,Z3825⟩,⟨Z587,Z1601,(R u120 (R u118 Z2898 118) 120),Z3960⟩,⟨Z797,Z1869,(R u126 (R u120 Z3305 120) 126),Z4038⟩⟩,⟨⟨⟨Z152,(R Z4147 u114 114),Z152,Z152⟩,(R u7 Z1148 7),Z2267,Z3654⟩,⟨Z458,(R (R u28 Z1418 28) u60 60),(R u57 Z2497 57),Z3884⟩,⟨Z629,Z1648,(R u57 Z2955 57),Z3981⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 (R u71 Z1997 71) 101),Z3338,Z4058⟩⟩,⟨⟨Z189,Z1196,(R (R Z2325 u105 105) u125 125),Z3713⟩,⟨Z486,Z1517,(R Z2620 u59 59),Z3916⟩,⟨Z695,Z1727,(R u57 Z3118 57),(R Z3999 u86 86)⟩,⟨Z919,(R u57 Z2074 57),Z3427,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4107,(R u65 Z33 65),(R u65 Z33 65)⟩,Z999,(R Z2194 u59 59),Z3550⟩,⟨(R u71 Z332 71),(R u28 Z1291 28),Z2394,Z3783⟩,⟨Z546,Z1584,(R Z2697 u114 114),Z3946⟩,⟨Z772,Z1849,(R u126 Z3291 126),Z4024⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4131,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R Z1073 u69 69) u86 86) u117 117),Z2255,Z3593⟩,⟨(R u65 Z415 65),(R u123 Z1387 123),Z2460,Z3837⟩,⟨(R Z596 u92 92),Z1606,(R u120 Z2905 120),Z3964⟩,⟨Z802,(R u101 Z1895 101),Z3309,Z4042⟩⟩,⟨⟨⟨Z157,(R Z4153 u114 114),Z157,Z157⟩,(R u71 Z1163 71),Z2271,Z3663⟩,⟨Z469,(R (R Z1495 u89 89) u125 125),(R Z2562 u54 54),Z3898⟩,⟨(R Z646 u69 69),(R Z1655 u92 92),(R u123 (R u121 Z3028 121) 123),Z3985⟩,⟨Z871,Z2022,Z3357,Z4064⟩⟩,⟨⟨Z267,(R u120 Z1217 120),Z2336,Z3719⟩,⟨Z497,(R u126 Z1536 126),(R u123 Z2640 123),Z3923⟩,⟨Z704,Z1732,(R u126 (R u118 Z3204 118) 126),(R Z4004 u86 86)⟩,⟨Z935,Z2126,Z3451,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4091 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,Z948,Z2142,Z3467⟩,⟨(R u7 Z306 7),(R Z1229 u86 86),(R u126 Z2358 126),Z3756⟩,⟨Z514,Z1553,Z2657,Z3930⟩,⟨(R u71 Z736 71),Z1773,Z3219,(R Z4010 u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4114,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1018 u92 92),Z2225,Z3570⟩,⟨(R u7 Z341 7),(R (R (R Z1337 u89 89) u92 92) u122 122),Z2415,Z3791⟩,⟨Z573,Z1590,(R Z2829 u56 56),Z3951⟩,⟨Z785,Z1860,Z3296,Z4029⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4137 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1101 u54 54),Z2260,Z3616⟩,⟨Z446,(R u28 Z1399 28),Z2482,Z3866⟩,⟨Z602,(R u28 Z1624 28),(R u57 Z2923 57),Z3971⟩,⟨Z808,(R u37 Z1912 37),Z3321,Z4049⟩⟩,⟨⟨⟨Z182,(R Z4166 u60 60),Z182,Z182⟩,(R u71 Z1174 71),(R u37 Z2285 37),Z3675⟩,⟨Z478,Z1503,(R Z2567 u54 54),Z3905⟩,⟨Z659,(R u37 (R u1 Z1677 1) 37),(R u123 (R u121 Z3039 121) 123),Z3990⟩,⟨Z882,(R u120 Z2054 120),Z3388,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4097 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,Z969,(R (R Z2166 u105 105) u122 122),Z3503⟩,⟨(R u71 Z320 71),(R u57 Z1245 57),(R u126 Z2371 126),Z3762⟩,⟨Z523,Z1563,(R u120 Z2680 120),Z3939⟩,⟨(R u71 Z745 71),Z1814,(R Z3234 u59 59),(R Z4016 u86 86)⟩⟩,⟨⟨⟨Z61,Z4119,Z61,Z61⟩,Z1023,Z2232,Z3578⟩,⟨(R u71 Z367 71),(R u28 Z1343 28),Z2434,Z3809⟩,⟨Z579,Z1597,(R u120 (R u118 Z2888 118) 120),Z3955⟩,⟨Z794,Z1866,(R u126 Z3302 126),Z4035⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4142,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1135 7),Z2264,Z3647⟩,⟨Z453,(R u28 Z1406 28),Z2487,Z3881⟩,⟨(R Z621 u5 5),Z1642,(R u57 Z2928 57),(R Z3977 u60 60)⟩,⟨(R u65 Z840 65),(R u37 (R u7 Z1973 7) 37),Z3333,Z4055⟩⟩,⟨⟨Z186,Z1184,(R u101 Z2304 101),Z3708⟩,⟨Z482,Z1511,(R Z2616 u59 59),Z3910⟩,⟨Z681,Z1712,(R (R Z3104 u92 92) u122 122),Z3994⟩,⟨(R (R Z913 u86 86) u114 114),(R Z2059 u102 102),Z3422,(R Z4073 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4104,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u28 Z978 28),Z2170,Z3530⟩,⟨(R u71 Z328 71),(R u57 Z1254 57),Z2385,Z3778⟩,⟨Z531,Z1580,(R u120 Z2691 120),Z3943⟩,⟨Z758,Z1842,(R Z3261 u125 125),Z4021⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4126 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1049 u5 5),Z2251,Z3585⟩,⟨Z386,(R u28 Z1349 28),Z2456,Z3830⟩,⟨Z590,Z1602,(R u120 (R u118 Z2900 118) 120),(R Z3961 u86 86)⟩,⟨Z798,Z1870,(R u126 Z3306 126),Z4039⟩⟩,⟨⟨⟨Z153,Z4148,Z153,Z153⟩,(R u7 Z1149 7),Z2268,Z3656⟩,⟨Z459,Z1469,(R u57 Z2499 57),Z3885⟩,⟨Z635,Z1652,(R u57 Z2956 57),Z3982⟩,⟨Z864,(R u101 (R u71 Z1999 71) 101),Z3339,(R Z4059 u114 114)⟩⟩,⟨⟨Z190,(R Z1205 u56 56),Z2329,Z3715⟩,⟨Z488,Z1527,(R u123 Z2637 123),Z3920⟩,⟨Z697,Z1728,(R u57 Z3123 57),(R Z4000 u86 86)⟩,⟨Z921,(R u57 Z2076 57),Z3432,Z4079⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4108 u114 114),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1000,(R Z2195 u59 59),Z3563⟩,⟨(R u71 (R Z333 u69 69) 71),(R u28 Z1302 28),Z2401,Z3784⟩,⟨Z548,Z1585,(R Z2722 u54 54),Z3947⟩,⟨Z773,Z1851,(R u126 (R u120 Z3292 120) 126),Z4025⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4132,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R Z1074 u69 69) u86 86) u117 117),Z2256,Z3596⟩,⟨(R u65 Z418 65),(R (R Z1388 u89 89) u92 92),Z2461,Z3839⟩,⟨(R Z597 u92 92),(R u28 Z1611 28),(R u120 Z2910 120),Z3965⟩,⟨Z803,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),(R u120 Z3310 120),Z4043⟩⟩,⟨⟨⟨Z160,(R (R Z4155 u60 60) u114 114),Z160,Z160⟩,(R u71 Z1165 71),Z2272,Z3665⟩,⟨Z470,(R (R Z1496 u89 89) u125 125),(R Z2563 u54 54),Z3899⟩,⟨(R Z647 u69 69),(R Z1657 u92 92),(R u123 (R u121 Z3029 121) 123),Z3986⟩,⟨Z875,Z2026,Z3382,Z4065⟩⟩,⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),Z1225,Z2340,Z3721⟩,⟨Z500,Z1538,(R Z2643 u113 113),Z3924⟩,⟨Z705,Z1753,(R u126 (R (R Z3207 u122 122) u125 125) 126),(R Z4005 u86 86)⟩,⟨Z938,Z2138,Z3452,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4092 u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,Z950,Z2143,Z3477⟩,⟨(R u7 Z314 7),(R u57 Z1239 57),(R u126 Z2361 126),Z3758⟩,⟨Z515,Z1557,Z2663,(R Z3933 u60 60)⟩,⟨(R u71 Z739 71),Z1787,Z3225,(R (R Z4011 u86 86) u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4115,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1020 u92 92),Z2227,Z3572⟩,⟨Z360,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2420,Z3792⟩,⟨Z574,Z1591,(R u120 Z2839 120),Z3952⟩,⟨Z787,Z1862,Z3297,(R Z4031 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4139,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1102 u54 54),Z2261,Z3618⟩,⟨Z450,(R u28 Z1400 28),Z2484,Z3868⟩,⟨Z605,Z1630,(R u57 Z2924 57),Z3972⟩,⟨Z811,(R Z1931 u54 54),Z3322,Z4050⟩⟩,⟨⟨Z183,(R u71 Z1175 71),(R u37 Z2290 37),Z3689⟩,⟨Z479,Z1505,Z2594,Z3906⟩,⟨Z673,(R u37 (R u1 Z1678 1) 37),(R u123 (R u121 Z3040 121) 123),Z3991⟩,⟨Z883,Z2055,Z3390,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4098 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,Z970,(R (R Z2167 u105 105) u122 122),Z3505⟩,⟨(R u71 Z321 71),(R u57 Z1248 57),(R u126 Z2374 126),Z3763⟩,⟨Z525,Z1566,Z2682,Z3940⟩,⟨(R u71 Z748 71),Z1817,(R Z3236 u59 59),Z4017⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4120 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1025,Z2234,Z3579⟩,⟨(R u71 Z368 71),(R u28 Z1344 28),Z2435,Z3820⟩,⟨Z581,Z1598,(R u120 (R u118 Z2889 118) 120),(R Z3957 u60 60)⟩,⟨Z795,Z1867,(R u126 Z3303 126),Z4036⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4144 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1139 7),Z2265,Z3652⟩,⟨Z456,(R u28 Z1408 28),(R u57 Z2490 57),Z3882⟩,⟨(R Z625 u5 5),Z1646,(R (R u57 Z2929 57) u59 59),Z3979⟩,⟨(R u65 Z843 65),(R u37 (R u7 Z1974 7) 37),Z3335,Z4056⟩⟩,⟨⟨Z187,Z1193,(R u101 Z2311 101),Z3710⟩,⟨Z483,Z1512,(R Z2618 u59 59),Z3914⟩,⟨Z685,Z1724,(R u57 Z3116 57),(R Z3996 u60 60)⟩,⟨(R (R Z915 u86 86) u114 114),(R u57 Z2067 57),Z3424,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4105,(R u65 Z31 65),(R u65 Z31 65)⟩,Z993,(R Z2191 u59 59),Z3531⟩,⟨(R u71 Z330 71),Z1288,Z2388,Z3780⟩,⟨Z541,Z1581,(R u120 Z2692 120),Z3944⟩,⟨Z770,Z1843,Z3264,Z4022⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4127 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1060,Z2253,Z3589⟩,⟨Z387,(R Z1367 u59 59),Z2457,Z3833⟩,⟨(R Z593 u92 92),Z1604,(R u120 (R u118 Z2901 118) 120),Z3962⟩,⟨Z800,(R u37 Z1885 37),(R u120 Z3307 120),Z4040⟩⟩,⟨⟨⟨Z154,(R Z4150 u60 60),Z154,Z154⟩,(R u71 Z1158 71),Z2269,Z3658⟩,⟨Z460,Z1470,(R u57 Z2503 57),Z3886⟩,⟨Z637,(R Z1653 u92 92),(R u123 (R u121 Z3026 121) 123),Z3983⟩,⟨Z865,(R u101 (R u71 Z2000 71) 101),Z3341,Z4060⟩⟩,⟨⟨Z261,Z1213,Z2330,Z3716⟩,⟨Z491,(R u126 Z1530 126),(R u123 Z2638 123),Z3921⟩,⟨Z701,Z1729,(R u57 Z3124 57),(R Z4001 u86 86)⟩,⟨Z926,(R u57 Z2080 57),Z3439,Z4080⟩⟩⟩,⟨⟨⟨⟨Z35,Z4109,Z35,Z35⟩,Z1002,(R Z2218 u105 105),Z3566⟩,⟨Z334,Z1313,Z2409,Z3786⟩,⟨(R u28 Z549 28),Z1586,Z2806,Z3948⟩,⟨Z774,Z1853,(R u126 Z3293 126),Z4026⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4133,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1097,Z2257,Z3609⟩,⟨(R u65 Z424 65),(R u28 Z1395 28),Z2465,Z3840⟩,⟨(R Z598 u92 92),(R u28 Z1613 28),(R u57 Z2915 57),Z3967⟩,⟨Z804,(R u37 Z1907 37),Z3318,(R Z4044 u114 114)⟩⟩,⟨⟨⟨Z162,(R Z4157 u114 114),Z162,Z162⟩,(R u71 Z1167 71),Z2273,Z3668⟩,⟨Z472,(R (R Z1498 u89 89) u125 125),(R Z2564 u54 54),Z3900⟩,⟨(R Z649 u69 69),(R Z1658 u92 92),(R u123 (R u121 Z3036 121) 123),Z3987⟩,⟨Z877,Z2029,Z3384,Z4066⟩⟩,⟨⟨(R (R (R Z298 u69 69) u86 86) u102 102),(R u120 Z1226 120),Z2342,Z3722⟩,⟨Z503,(R u126 Z1539 126),Z2647,Z3926⟩,⟨(R u7 Z716 7),(R (R Z1761 u102 102) u114 114),Z3211,(R Z4007 u86 86)⟩,⟨Z944,Z2139,Z3454,Z4087⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2225677 ok2225677)
