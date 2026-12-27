import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2456849 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 7449600047) (lf 123709622395033) (lf 14020088513050675347548)) (node (lf 82209907429036952849055752) (lf 8120705049) (lf 107598678076773038304280612) (lf 3211529)) (node (lf 6375612447) (lf 140200551833775) (lf 9150634525732254580904) (lf 3490145)) (node (lf 125905692565637) (lf 7315497029) (lf 62129722499121) (lf 1277980))) (node (node (lf 11074183301) (lf 62126769446959) (lf 16980386013) (lf 14093884496544902529118)) (node (lf 10268876933) (lf 68723839311931) (lf 108203214755541699262988326) (lf 3178785)) (node (lf 8191210140627843104918) (lf 1153027620231151776) (lf 62129722466349) (lf 3211631)) (node (lf 127005875298467) (lf 53331750395921) (lf 9445818464107210014928) (lf 109962706092076))) (node (node (lf 110512261111941) (lf 132503030833321) (lf 17047478430) (lf 141304358969569)) (node (lf 88520954929301) (lf 139101174472861) (lf 66527500754985) (lf 3375425)) (node (lf 88521223381137) (lf 15369543813) (lf 139104127590605) (lf 3408249)) (node (lf 1044931881915957412) (lf 1810649) (lf 8389599349) (lf 138550679928886))) (node (node (lf 95118293082253) (lf 3691307031) (lf 123709890961569) (lf 9482770506747171700928)) (node (lf 12483526811) (lf 69823216672799) (lf 132506789404841) (lf 3244363)) (node (lf 11476983971) (lf 128107132035271) (lf 132507192090855) (lf 3383707)) (node (lf 1053944579064422562) (lf 1777753) (lf 141303956185305) (lf 139651399532616)))) (node (node (node (lf 4630585349) (lf 16040468655) (lf 6376104027) (lf 114852565098911132447113276)) (node (lf 11879456905) (lf 94905178124558541550665770) (lf 130307766132933) (lf 3162383)) (node (lf 6375858207) (lf 9371806279240076607646) (lf 15906726059) (lf 3424613)) (node (lf 1368103) (lf 14027432133) (lf 13577312605488242360368) (lf 1376296))) (node (node (lf 1122313) (lf 62125695672337) (lf 16980353181) (lf 14093884494345342271550)) (node (lf 1677910035) (lf 35738221912093) (lf 1071984270166769830) (lf 3211559)) (node (lf 53328528777233) (lf 1613893) (lf 132507057873125) (lf 3375473)) (node (lf 1384489) (lf 62128917192721) (lf 9445818463007429755056) (lf 1490998))) (node (node (lf 110512261243017) (lf 106114751733905) (lf 12986944728738600517712) (lf 141304358772929)) (node (lf 119307280507017) (lf 1564735) (lf 66527500738633) (lf 3547567)) (node (lf 123708011454621) (lf 179227241021511) (lf 9298240007368016167116) (lf 3506553)) (node (lf 1044931881915941000) (lf 1810581) (lf 8121147495) (lf 131953878499386))) (node (node (lf 918828892453707908) (lf 12752183462) (lf 8302034753247350751392) (lf 3162371)) (node (lf 85837127663781805736280084) (lf 106115691405471) (lf 136905372803301) (lf 3342673)) (node (lf 55528088969251) (lf 7969930299079227113608) (lf 132507192058031) (lf 3506559)) (node (lf 97318390292621) (lf 8120901705) (lf 16712007896) (lf 136354743648356)))) (node (node (node (lf 4630814725) (lf 12819226791) (lf 68725987057755) (lf 139104127525053)) (node (lf 14027202705) (lf 104466222637226) (lf 129757943210148) (lf 3293455)) (node (lf 12819112095) (lf 106115691421873) (lf 68727060930667) (lf 3408231)) (node (lf 10847144912193109418018) (lf 15906480325) (lf 132507191877809) (lf 125355600674856))) (node (node (lf 40134926016521) (lf 97318524526761) (lf 69825498701915) (lf 140754603065534)) (node (lf 10256632915856673923090) (lf 106115557187757) (lf 62129454243941) (lf 3457325)) (node (lf 53330676293649) (lf 1459221259950268420) (lf 130307900350637) (lf 3482023)) (node (lf 3288670245) (lf 132506252353737) (lf 958515) (lf 1835104))) (node (node (lf 900812294652502148) (lf 8855234388183685070992) (lf 12986944727638820388896) (lf 141304224686305)) (node (lf 972861642219094152) (lf 69823350956079) (lf 62129453998121) (lf 3227975)) (node (lf 123708011454609) (lf 1646665) (lf 69826572574827) (lf 3375485)) (node (lf 96218878664867) (lf 14832672917) (lf 1040503) (lf 125357211287616))) (node (node (lf 1433759) (lf 4362526761) (lf 9445746396616225063072) (lf 3252619)) (node (lf 121508719730829) (lf 140200686117047) (lf 136904835899561) (lf 3473751)) (node (lf 55528357404677) (lf 8560262142083443753096) (lf 140203773452463) (lf 102264782405656)) (node (lf 6936768500368374268044) (lf 66526963769369) (lf 8389615723) (lf 136354877866086)))) (node (node (node (lf 13221568645) (lf 26941189365801) (lf 53332555702301) (lf 1153060608667254972)) (node (lf 15944596496403) (lf 104466155389082) (lf 1062977070777794724) (lf 3277079)) (node (lf 14966579355) (lf 141300197744801) (lf 68727060930661) (lf 3359083)) (node (lf 100617059377319) (lf 1712209) (lf 141303419347121) (lf 139649252048936))) (node (node (lf 84122371432581) (lf 132503030849705) (lf 8523604059) (lf 141304359002361)) (node (lf 1253401) (lf 139100906021037) (lf 66528037642343) (lf 3359035)) (node (lf 106113677910173) (lf 13490495621) (lf 132507057823917) (lf 3391859)) (node (lf 97318121824393) (lf 1080987069898653896) (lf 1007715) (lf 2031736))) (node (node (lf 9887797112474236461060) (lf 1499191) (lf 123710025212065) (lf 141303956250817)) (node (lf 32437539397651) (lf 69823216705591) (lf 128108608659657) (lf 3457353)) (node (lf 2885984291) (lf 99135754527527676485877828) (lf 69826438324327) (lf 3473789)) (node (lf 129205167038635) (lf 1540295950055702550) (lf 974903) (lf 125357748158536))) (node (node (lf 5435957257) (lf 8120623145) (lf 7181492323) (lf 3522821)) (node (lf 8117414157133615939724) (lf 105015911309471) (lf 132506789159081) (lf 3375457)) (node (lf 125905692565667) (lf 5436448837) (lf 1974385) (lf 131951596797976)) (node (lf 8707709976289488437388) (lf 16711885001) (lf 8523833435) (lf 138554572243056))))) (node (node (node (node (lf 1335429) (lf 91277957943850287122169894) (lf 136904298930329) (lf 14020088513050675347516)) (node (lf 10805715085) (lf 8120508441) (lf 107598382910851810972958756) (lf 3227913)) (node (lf 2080595991) (lf 140200551833759) (lf 1925227) (lf 3514795)) (node (lf 1026915284316102818) (lf 5167947789) (lf 13577312605488510992464) (lf 102265050841116))) (node (node (lf 13221666949) (lf 62125695672361) (lf 15101304989) (lf 14093884496544902529086)) (node (lf 10537312389) (lf 33539064438813) (lf 108203214782563847118569510) (lf 3277089)) (node (lf 1318945) (lf 9445602264933595480224) (lf 68726792429645) (lf 3285391)) (node (lf 127005875364007) (lf 62128917192777) (lf 9445818464107210014896) (lf 131952938975276))) (node (node (lf 92919001391241) (lf 106114751766673) (lf 1843297) (lf 141304358969537)) (node (lf 84122774184073) (lf 139100905906333) (lf 66528037642341) (lf 3440961)) (node (lf 106113677893785) (lf 1026932878649892996) (lf 139104127590573) (lf 3424633)) (node (lf 8560081976655523119240) (lf 1777861) (lf 8121131109) (lf 139650191573046))) (node (node (lf 95118293049477) (lf 34638307581975) (lf 123709890896033) (lf 9482770506746634698944)) (node (lf 12483543195) (lf 96111964126363120197550110) (lf 136904835915977) (lf 3342667)) (node (lf 93469629776035) (lf 128107132035269) (lf 140203907735787) (lf 3408255)) (node (lf 1417261) (lf 6510288969) (lf 140754200363224) (lf 138553498501216)))) (node (node (node (lf 4630618117) (lf 11745452199) (lf 6241869851) (lf 14020088509751603462204)) (node (lf 14026940553) (lf 94905178124558541550665754) (lf 130307766132901) (lf 3211535)) (node (lf 86441664369572614550798358) (lf 1581121) (lf 16040943787) (lf 3457381)) (node (lf 56627600613411) (lf 14832771277) (lf 13577312604388730732592) (lf 100066832859176))) (node (node (lf 13745036271621) (lf 62126769446953) (lf 1135030266232406172) (lf 141304358756543)) (node (lf 3691192343) (lf 68723839311917) (lf 127558852591782) (lf 3227943)) (node (lf 53330676293661) (lf 55530505183301) (lf 139104396091627) (lf 3408241)) (node (lf 26940786663461) (lf 12396644407632368042000) (lf 974965) (lf 1523770))) (node (node (lf 756688309946753156) (lf 132504104607913) (lf 12986944728738600517664) (lf 141304224751857)) (node (lf 720660063086346376) (lf 35738356244535) (lf 66527500738601) (lf 3178821)) (node (lf 106113677861009) (lf 1638599) (lf 9298226494919463764140) (lf 3539321)) (node (lf 32438747504683) (lf 1613973) (lf 991351) (lf 138550948364346))) (node (node (lf 148437157003280) (lf 12752183446) (lf 9445746397716005191840) (lf 3187075)) (node (lf 85837127663781805736230924) (lf 140200686117051) (lf 132506789388489) (lf 3359063)) (node (lf 55528357404707) (lf 8560226109437932765320) (lf 140203907735727) (lf 3539327)) (node (lf 130304812884133) (lf 8120901657) (lf 140754200363224) (lf 138553766936676)))) (node (node (node (lf 78582687194285503361908741) (lf 16040452263) (lf 53332555816989) (lf 140754468831452)) (node (lf 7674638256168252833928) (lf 104466222637210) (lf 1062977070777794724) (lf 3326223)) (node (lf 14966595743) (lf 106115691421857) (lf 62129722712109) (lf 3424615)) (node (lf 96218610196643) (lf 13758931085) (lf 141303419347177) (lf 126455112319016))) (node (node (lf 40134926082057) (lf 106114751783085) (lf 8523620447) (lf 140754602934462)) (node (lf 100615985504407) (lf 106115557187741) (lf 66527500755045) (lf 3522861)) (node (lf 87045020344130017658339344) (lf 13758963909) (lf 139104127639725) (lf 3506545)) (node (lf 89464347790445215167578120) (lf 123709085524113) (lf 1007735) (lf 1867876))) (node (node (lf 1155085) (lf 3959873587) (lf 123710025212121) (lf 141304224686273)) (node (lf 972865490711134344) (lf 69823350956063) (lf 66527500509225) (lf 3375433)) (node (lf 8264866511433774596240) (lf 44535120453701) (lf 69826572574823) (lf 3391869)) (node (lf 102816082665643) (lf 120960776175764) (lf 8523800631) (lf 131954281152576))) (node (node (lf 11678236816) (lf 4362526745) (lf 6913040483) (lf 3260675)) (node (lf 6936696433977169445004) (lf 140200686117039) (lf 128108474212521) (lf 3490135)) (node (lf 10773096719422698307588) (lf 181426532859980) (lf 1080995317913796782) (lf 105563317338136)) (node (lf 8707709976289488486564) (lf 15101272265) (lf 8389615707) (lf 138553901154406)))) (node (node (node (lf 10000375941) (lf 35737416622125) (lf 68725987057693) (lf 139104060407996)) (node (lf 15944596496389) (lf 1548349) (lf 1892455) (lf 3522841)) (node (lf 12819095703) (lf 141300197728433) (lf 62129722662957) (lf 3391851)) (node (lf 127005338443943) (lf 53331750395977) (lf 132507057660081) (lf 1409068))) (node (node (lf 92918464454789) (lf 132504104607919) (lf 8523603999) (lf 141304359002353)) (node (lf 2214797335) (lf 139100906021021) (lf 62129454243913) (lf 3440955)) (node (lf 106113677910169) (lf 125907571875973) (lf 139104396091597) (lf 3424627)) (node (lf 128104984289447) (lf 1008921229187940496) (lf 1007667) (lf 2064508))) (node (node (lf 9887797121271134789636) (lf 3691405351) (lf 123710025179297) (lf 141303956119745)) (node (lf 50031738724379) (lf 69823216705583) (lf 128108608659625) (lf 3490121)) (node (lf 87650737709102135901454371) (lf 99135754527523827993837576) (lf 69826438291503) (lf 3506557)) (node (lf 837765199746654370) (lf 1540295949652901910) (lf 2039929) (lf 131954818023496))) (node (node (lf 3288604689) (lf 8120623129) (lf 6913024035) (lf 3547567)) (node (lf 8117414155484147122316) (lf 140200551866551) (lf 136904835670185) (lf 3408225)) (node (lf 95119098552453) (lf 6241787981) (lf 62129856946257) (lf 136349643374616)) (node (lf 4228259887) (lf 14564270233) (lf 8523833403) (lf 138555109113976))))) (node (node (node (node (lf 1327236) (lf 11879702699) (lf 136903761928345) (lf 14020088513050675216444)) (node (lf 11879456909) (lf 1531963) (lf 107598678058756990325784612) (lf 3260681)) (node (lf 6375596059) (lf 9371810785588751483038) (lf 109412288176133265261609002) (lf 3375461)) (node (lf 1026915284114751620) (lf 7315628109) (lf 13577312605488510992432) (lf 105563585773596))) (node (node (lf 13221798021) (lf 35737416605713) (lf 16980353229) (lf 14093884496544902398014)) (node (lf 85772108734596) (lf 68723570860077) (lf 130857454854342) (lf 3359011)) (node (lf 53328528793629) (lf 1153027620231053472) (lf 68726792429613) (lf 3309935)) (node (lf 1035923583082487970) (lf 53331750363153) (lf 9445818464107209818288) (lf 138550008840236))) (node (node (lf 110511187435657) (lf 132504104607917) (lf 53332690051153) (lf 141304358904033)) (node (lf 88520954929289) (lf 864795044787617948) (lf 62129454227529) (lf 3473729)) (node (lf 123705863938201) (lf 1630279) (lf 130307497500845) (lf 3449251)) (node (lf 1044928033423917192) (lf 1777813) (lf 8389566565) (lf 105565599039546))) (node (node (lf 112711552966797) (lf 105015642742935) (lf 141302345474209) (lf 9482770504547611443392)) (node (lf 1286173) (lf 106115691405495) (lf 136904835915945) (lf 3457357)) (node (lf 1351717) (lf 114912455598217) (lf 132507192090799) (lf 3441023)) (node (lf 59926672416811) (lf 8120967257) (lf 17181909224) (lf 126459138850916)))) (node (node (node (lf 2483200005) (lf 12819226795) (lf 12765696389844770185242) (lf 141304224653501)) (node (lf 11879587985) (lf 94905178115550791936065562) (lf 130307497435301) (lf 3244303)) (node (lf 10805829787) (lf 35738356260913) (lf 130857723322538) (lf 3539301)) (node (lf 56628003282983) (lf 15906513101) (lf 132507192107185) (lf 105564391079976))) (node (node (lf 40133852209157) (lf 62126769446929) (lf 1826911) (lf 140203773386943)) (node (lf 3691175955) (lf 68723839311901) (lf 130857387475110) (lf 3326247)) (node (lf 53328528744465) (lf 55530236715013) (lf 132507057873069) (lf 3441009)) (node (lf 2751782949) (lf 12396716465226405969936) (lf 1007733) (lf 1572928))) (node (node (lf 900803498022609028) (lf 132503030800529) (lf 12986944728738600452128) (lf 141304224751841)) (node (lf 7969714099905612644488) (lf 69823350956091) (lf 66528037642313) (lf 3195205)) (node (lf 123705863905425) (lf 15436677319) (lf 1957999) (lf 3187075)) (node (lf 32438613270563) (lf 14832836805) (lf 8121147447) (lf 139650460008506))) (node (node (lf 1302673) (lf 12282282134) (lf 9445746397716005126304) (lf 3195139)) (node (lf 121506572181645) (lf 106115691372719) (lf 132506789388457) (lf 3408215)) (node (lf 55528357437477) (lf 8560262138234951729288) (lf 140203773485287) (lf 92369177608216)) (node (lf 130303739076749) (lf 66526963769417) (lf 140754200363224) (lf 139653278580836)))) (node (node (node (lf 10000343173) (lf 16040583343) (lf 68725718605853) (lf 140754468831420)) (node (lf 3422740499) (lf 855787295844155546) (lf 127558718357668) (lf 3440913)) (node (lf 10671579287) (lf 141300197744829) (lf 68726792478821) (lf 3457383)) (node (lf 100616656707747) (lf 15906611405) (lf 132507057856721) (lf 131952670539816))) (node (node (lf 9740061028098951421956) (lf 132503030849709) (lf 6510338079) (lf 1153061708313116862)) (node (lf 10604445847) (lf 139101174472891) (lf 57731273498697) (lf 3522863)) (node (lf 87046201075363972919787536) (lf 125907840344261) (lf 139104396091621) (lf 3539313)) (node (lf 92919941079177) (lf 132505178546321) (lf 974947) (lf 1884262))) (node (node (lf 24740957888517) (lf 3959840803) (lf 123710025212113) (lf 141304224555201)) (node (lf 972865490711117960) (lf 34638576148527) (lf 132506789404901) (lf 3408201)) (node (lf 1335331) (lf 48933703852103) (lf 62129856897071) (lf 3416479)) (node (lf 102815948431523) (lf 6376071239) (lf 974951) (lf 138551351017536))) (node (node (lf 1187857) (lf 8120705079) (lf 7181475939) (lf 3350935)) (node (lf 8117288054694580748428) (lf 140200686117023) (lf 136905372803273) (lf 3359067)) (node (lf 95119098552483) (lf 1925325) (lf 1144046262788374702) (lf 109961363914776)) (node (lf 8707709976289488486540) (lf 16711950553) (lf 8389615675) (lf 139653412798566)))) (node (node (node (lf 11074117765) (lf 62125695688749) (lf 68725718491165) (lf 2089087)) (node (lf 86321931657349) (lf 35738222026797) (lf 108203214782563847118798918) (lf 3522845)) (node (lf 14966579351) (lf 869299194305052832) (lf 68727060930637) (lf 3441003)) (node (lf 127005875314855) (lf 62127843418185) (lf 141303419314385) (lf 102266124582956))) (node (node (lf 92919001325701) (lf 106114751766697) (lf 140202833862815) (lf 141304359002305)) (node (lf 1677910025) (lf 106115557073053) (lf 62129454243881) (lf 3277119)) (node (lf 123705863954585) (lf 15369609413) (lf 139104396091565) (lf 3252619)) (node (lf 128104984289445) (lf 1080978823225868432) (lf 811059) (lf 2080894))) (node (node (lf 86321394720901) (lf 4228309031) (lf 123709890961617) (lf 141303419248833)) (node (lf 102815008792731) (lf 69823216705567) (lf 136905372803303) (lf 3162443)) (node (lf 11208532131) (lf 99135754527527676485877768) (lf 13503521126143666995246) (lf 3539325)) (node (lf 1053937981860438178) (lf 12618104422856315682838) (lf 8121131113) (lf 136352864600136))) (node (node (lf 5436088337) (lf 4362412057) (lf 1876069) (lf 3383707)) (node (lf 8117414157133615890572) (lf 140200551866543) (lf 9150666052579048063176) (lf 3440993)) (node (lf 125905692598437) (lf 7315529805) (lf 62129856946225) (lf 138548666662936)) (node (lf 7449485359) (lf 16711884953) (lf 8255266875) (lf 139654620758136))))) (node (node (node (node (lf 1089541) (lf 12819243183) (lf 1117015867454455960) (lf 14020088513050138345532)) (node (lf 10805715081) (lf 34638710399019) (lf 107598678076773038304034852) (lf 3178765)) (node (lf 4228112407) (lf 9371810785588483047582) (lf 16040960235) (lf 3391845)) (node (lf 1026915284316102788) (lf 100344827939109294114897932) (lf 111225344864161882050265136) (lf 139648446742556))) (node (node (lf 7231862348606289805445) (lf 62126769446957) (lf 14832738461) (lf 14093884496544365527102)) (node (lf 1237015) (lf 68723570860061) (lf 130857454854310) (lf 3326245)) (node (lf 53328528777241) (lf 1153027620096835744) (lf 59930162339885) (lf 3342703)) (node (lf 1035927981531652258) (lf 62127843385361) (lf 9445818464106941382832) (lf 139649520484396))) (node (node (lf 110512261177481) (lf 132503030833297) (lf 53332689952801) (lf 141304358904001)) (node (lf 119307817394327) (lf 1135011022429847708) (lf 62129454227497) (lf 3522881)) (node (lf 106113677893777) (lf 6912811079) (lf 139104127393965) (lf 3473785)) (node (lf 1044931881915957384) (lf 1810629) (lf 8523817079) (lf 125356808634426))) (node (node (lf 918828892453732493) (lf 104465886920854) (lf 9445746397716005191888) (lf 9482761497348356702400)) (node (lf 51129505521691) (lf 106115691405487) (lf 128108608430249) (lf 3244369)) (node (lf 24741763391523) (lf 8560262142083443769540) (lf 140203907735783) (lf 3473791)) (node (lf 90673421238059478307602444) (lf 6510288921) (lf 17181909208) (lf 131956697071716)))) (node (node (node (lf 4630683653) (lf 16040452267) (lf 1810525) (lf 141304224522429)) (node (lf 14027071633) (lf 105015911211163) (lf 129757943210180) (lf 3260687)) (node (lf 10805829783) (lf 11806208975238779502624) (lf 1941613) (lf 3359079)) (node (lf 10846928735012546469922) (lf 14832738501) (lf 132507192074417) (lf 109962437656616))) (node (node (lf 40133852274697) (lf 91882494649641645491191848) (lf 6510338139) (lf 140754603065566)) (node (lf 3691241495) (lf 68723570745373) (lf 1908841) (lf 3522857)) (node (lf 53330676293657) (lf 1459208065542299652) (lf 139104127639781) (lf 3457393)) (node (lf 3288670247) (lf 132505178579145) (lf 958563) (lf 1638472))) (node (node (lf 900812294115631236) (lf 132504104607889) (lf 12986944728738332016672) (lf 141304224751809)) (node (lf 972865490711134356) (lf 69823350956087) (lf 66528037642281) (lf 3227973)) (node (lf 123708011454617) (lf 1884359) (lf 62129856929895) (lf 3219847)) (node (lf 58827831877675) (lf 14832836757) (lf 8523800679) (lf 109964048269376))) (node (node (lf 1433745) (lf 104465886920854) (lf 9445746397715736690848) (lf 3227907)) (node (lf 121508719730837) (lf 106115691372703) (lf 136904835899593) (lf 3424599)) (node (lf 55528088969221) (lf 8560262142083443769480) (lf 131407411994799) (lf 1245208)) (node (lf 130304812884109) (lf 53332287234073) (lf 8523849851) (lf 131956831289446)))) (node (node (node (lf 11074084997) (lf 1450033) (lf 68725987057741) (lf 140754468700348)) (node (lf 1220629) (lf 103366643761306) (lf 129757741613220) (lf 3227927)) (node (lf 12819095707) (lf 141300197744817) (lf 59930565189677) (lf 3506535)) (node (lf 127004935774371) (lf 14832738445) (lf 132507057856689) (lf 138549740404776))) (node (node (lf 9740205152083120300036) (lf 106114751783081) (lf 69825498701855) (lf 140203706269886)) (node (lf 12215107735) (lf 103916399599773) (lf 57731273498665) (lf 3178801)) (node (lf 88521357631641) (lf 15369576645) (lf 132507057823949) (lf 3359091)) (node (lf 128104447402149) (lf 132506252353681) (lf 974899) (lf 1966192))) (node (node (lf 42334217805837) (lf 3959840787) (lf 141302345490653) (lf 141303956250849)) (node (lf 32437673631771) (lf 34638576148511) (lf 136904835916005) (lf 3424585)) (node (lf 2617548835) (lf 57729796874311) (lf 69826572574767) (lf 3441021)) (node (lf 129204227498147) (lf 1540295950055702598) (lf 7986798647) (lf 123158724870216))) (node (node (lf 5435957261) (lf 3691323417) (lf 6778806307) (lf 3416479)) (node (lf 8117414157133615939732) (lf 105015911309487) (lf 136905372803241) (lf 3318163)) (node (lf 125905424130211) (lf 1917132) (lf 1144045712696983726) (lf 125354526933016)) (node (lf 8707709974640019669132) (lf 15101272217) (lf 8523833451) (lf 136355548954736)))) (node (node (node (lf 13221601413) (lf 62125695688745) (lf 15101305037) (lf 69826438225983)) (node (lf 10537345173) (lf 35738222026781) (lf 108203214782563847118798886) (lf 3440927)) (node (lf 14966841503) (lf 1153027620231151792) (lf 68727060930605) (lf 3457387)) (node (lf 100617059360931) (lf 62128917192781) (lf 141303419314353) (lf 105564659515436))) (node (node (lf 110511187370117) (lf 97318390276241) (lf 15034212510) (lf 141304358969585)) (node (lf 84628054144109948558278664) (lf 139101174472877) (lf 66527500755017) (lf 3350935)) (node (lf 123708011454623) (lf 13758931077) (lf 132507057627309) (lf 3375481)) (node (lf 792726454291169416) (lf 1080987069898653840) (lf 13651140118578578866226) (lf 131953610063926))) (node (node (lf 95117487743109) (lf 4228309015) (lf 141302345474265) (lf 9482770506747171700960)) (node (lf 10604478619) (lf 69823216672815) (lf 132506789404873) (lf 3195211)) (node (lf 11476967587) (lf 99135754527527676485861384) (lf 13503584176538450182190) (lf 3359103)) (node (lf 1053944579064430763) (lf 1540295950055555094) (lf 13872496543863466164312) (lf 138551887888456))) (node (node (lf 5436219409) (lf 8120705065) (lf 107598678076773038304280644) (lf 3178761)) (node (lf 4228128799) (lf 140200551866527) (lf 8855486620552901755048) (lf 3473761)) (node (lf 125905424130181) (lf 6241755205) (lf 62129856716849) (lf 139648178307096)) (node (lf 7449468967) (lf 136904298930377) (lf 2072701) (lf 139654889193596))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ee2139c2730edd 0x12cc3f7480184ea 0x12e43f348038986 0x1f5a401c8030fca) (w 0x112a3ebc3e507d2 0x1142402c413085e 0xf6a403c39f0832 0x20262ec80ab07ce)) (q (w 0x202e270819d038d 0x1d4c406c7550e81 0x20462fa8602901f 0xdcc337873d0dc1) (w 0x10941bb48138002 0x1b1e33d86c6902b 0x19ba40bc7310e15 0x1a2a337c0010ce2))) (q (q (w 0x4035866d0e9e 0x1d0c3a286c28cdb 0x206627b85e48ce3 0x179a40dc7610e1d) (w 0x1d543a9481d87fa 0x7d40af81e0903f 0x1ce42df415f83f2 0x5840d341e18cee)) (q (w 0x1ce620d844a83f3 0x19d603586750d25 0xc92349c1d50009 0x16fa410c24b0276) (w 0x1239bc67d0e6e 0x143c301482382ee 0x209e2a08376904b 0x1d94377c7450ddd)))) (q (q (q (w 0x186a415c3d91053 0x14bc413482d8852 0x20be219844a904f 0x19f633e86eb07b1) (w 0x129a418c81b0e7d 0xf1c24b483389b6 0x20de3a28742906b 0x20e638987450ec9)) (q (w 0xc3a3afc7610ebd 0xd0424b483b8256 0x1c4e3a28712907b 0x188441fc75f0e51) (w 0x207c39548418b0a 0x1d4c3aa86fa9087 0x17a2423c44b108b 0x1c0c380484987fa))) (q (q (w 0x212e26b85e48e03 0x178a426c4290c2d 0x46c05a484f89d2 0x1b7a428c26904da) (w 0x1ac1b9868b0e9e 0x215616c862490a7 0x169a42bc7610e51 0x193c3dc48598496)) (q (w 0x1eda42dc7ad0f76 0x123a42ec7b309d6 0x1ecc42fc33709e6 0x1c263a2870890c3) (w 0x17b2431c337091d 0x192c2f648658c9e 0x21a619b849490cf 0x13bc2f4486b89e6))))) (q (q (q (q (w 0x1e7c12587a290db 0x8f412087d28f47 0xfec06947a38f46 0x21be28383768fa7) (w 0x17a2438c52d06ed 0x5740c2487389f6 0x1c1a43ac1c9038e 0x21e639588778eaa)) (q (w 0x1ca43dc58b090e 0x2034383487d846e 0x1d6439886b08e0f 0x1a7633d869c8d63) (w 0x71a406c40510c9 0x99a432c2370332 0x654136487f85da 0x220e08880729103))) (q (q (w 0x6541334885840e 0x22260cc887e910f 0x18c2174c2e900e5 0x193c2f3488b85e2) (w 0x11cc2598484911b 0x22460ca81be911f 0x5d411881930385 0x224e1fc85e88327)) (q (w 0x180a44ac7310eb1 0x12358c1e70d62 0x225e0e381c902ba 0x181244cc2f104d5) (w 0x1494301489b8bea 0x1d042ef489d8bde 0x6740e246778cee 0xe441c78612913f)))) (q (q (q (w 0x22862078612871f 0x178a451c5350921 0x150c24848a58c7e 0x22a62958376914f) (w 0x7122f6c6590bd9 0x5f40e448ab82ee 0x8e40e348ad8482 0x22c60cc8072915f)) (q (w 0x224a459c2e504d5 0x215c38748b589f6 0x71c0ae81c88e1f 0xbcc17a807290af) (w 0x22e63af8750916f 0x185a45dc53b1151 0xf4a45ec4290582 0x13d42f148bf866e))) (q (q (w 0xfec04f80cc8bc7 0x66417b82669183 0x231617d826a9187 0x1892349c693052d) (w 0xb9c17448c78866 0x232617c826a85d3 0x1ca465c175037d 0x1f2a466c2fd05fe)) (q (w 0x18e430b47cb853a 0x14cc2a38376919f 0x10a4468c61b0a8f 0x235617b829091a7) (w 0x185246bc6df06e5 0x5f445348d98c7a 0x236e2a98582914f 0x235246ec211038d)))))) (q (q (q (q (q (w 0xbe414948d583a6 0x235403988df81ba 0x238e11e88ca91c3 0x23961098209038d) (w 0x16de2db85bb0c49 0x189a473c5fb0511 0xd62313c6290b66 0xa4203cc35b00f2)) (q (w 0x141c2ba8215041e 0x18a62f78602841f 0x23a61a784e70695 0x1202475c3a90b15) (w 0x189a476c5c308e6 0xdca477c5530866 0x1ca335c66b0dba 0x18c236ec08d0412))) (q (q (w 0x8ec03948f185e6 0xce41b648f3849e 0x8e403948f5807e 0x23e60bb849091ef) (w 0x1ca47dc561094d 0x14d430948fd8166 0x5fc1a0849491ff 0x240e26c88689203)) (q (w 0x44c482c08d00e5 0x24260bf81c4920f 0x14642ef880f0c05 0x1c8c35e490b8986) (w 0x92419246bd8d1e 0xc0c3490d8296 0xb9414941838306 0x1bae3b086ea830f)))) (q (q (q (w 0x243e27486590bc9 0x180a44ec5c51139 0x702488c4810b72 0xe8c1ae491389b6) (w 0x136c47c491589a2 0x125619d849491f3 0x125a48bc11501c5 0x6541344919867a)) (q (w 0x31606281be9237 0x9a23fac5c90fe9 0x1b841b9491d8592 0x247e1d184508dc3) (w 0x1242490c64b1031 0x193c2f2492389aa 0x177c38388ec924b 0x24a60ce8268924f))) (q (q (w 0x38a495c6c7061d 0x11cc24e492d8232 0x1aa498c347125f 0x19ec34d468b8d16) (w 0x171428c86028cf7 0x247e1f7891e8d37 0x1142385c8950e15 0x8cc0394895824e)) (q (w 0xd1c25049338486 0x24de0a382e8926b 0x162a49cc19510a1 0x24f6301893b9086) (w 0xdb249fc6591031 0x250620284fb0092 0x16f4304870b0901 0x9a22ddc5c50b76))))) (q (q (q (q (w 0x84444149438332 0xd72441c26d04d6 0x1b8c1b94945874a 0x251e20d86048dc7) (w 0x13dc43349498bea 0x252e27b85e890cf 0x1a0a4a6c53b0c25 0x1d1439646838e7a)) (q (w 0x1240e347438e86 0x172c26185de929f 0x1b3e39e86ce92a3 0x19a63a686690001) (w 0x254e030814101f9 0x18924aac5cb0bbd 0x10bc1eb49578bde 0x256e02381c692b3))) (q (q (w 0x7540b1495d849a 0x5d40ea81f092bf 0x258e194837092c3 0x123a4b2c24b0649) (w 0xe8c2c5496789d6 0x25ae124807292d3 0x130c24085b50bbd 0x25be021809292db)) (q (w 0x1ca4b8c6eb0e7d 0x21f24b9c3010606 0xbb403949758492 0x29c137497785de) (w 0x25ee05383d892f3 0x188a3fac5c70fe9 0x21ba4bec2c90a9a 0x25fe2d385a9072a)))) (q (q (q (w 0x9ac13480b31161 0x19de33b87529303 0xc8a249c17d0925 0x1a3a3a9c2b105d6) (w 0x1af4035468f8e46 0x260e2f786048d7b 0x1a82249c5390925 0x1ac09986890e9a)) (q (w 0x1a862a684ac8267 0x261621d843910a5 0x261e2e484b90bbd 0x3524c4c80f0c01) (w 0x6c034498b8092 0x10c4b780d5072e 0xa3e14781f0872f 0x1c824c6c75f0e7d))) (q (q (w 0xdcc2ae86df0e9e 0x75e0eb816286e7 0x1ca36fc1d50521 0x24a11ac247046a) (w 0x2344424247871a 0x1ae63b086b88e43 0xb8a442c03b037d 0x153431b42e38d7a)) (q (w 0x1a3e347806a8d7b 0x263e17886490649 0x26462a98473093d 0x264e17886470649) (w 0x223a0fcc20b03f1 0x13b4456488f8b86 0x23b625988ec915b 0x257247ac3fb11e9))))))) (q (q (q (q (q (q (w 0x170c4a8495d89f2 0x25561f2895492a3 0x25b2485c5c51215 0x19cc000496d8b86) (w 0x4e33c80128003 0x1aa339c68d00d5 0x1a4403546798d12 0x20634a808080d7)) (q (w 0x56a085c69f0215 0x1ad4101415b8d4a 0xe1e37283868407 0x1412206c6f50819) (w 0x1c7c28246898e36 0x1a4638c85048d1b 0x16fa282c71d0a09 0x1d840ad45bf8e76))) (q (q (w 0x10363b0840c82b7 0x1b62348c7610d21 0x1cc438a46958e62 0x1a96398872e8d3f) (w 0x1a321c3c731070d 0x1c0c36d468d8e62 0x1b6638186f28d6b 0x1b5a344c7550d11)) (q (w 0x1d142df46d78e8a 0x1ace36486b28b7f 0x4a357c6c90d5d 0x1b2410140138d92) (w 0x19e63a686788407 0x235a364c74f0d99 0x1cf436846cd8e9e 0x1a5e39e86968da3)))) (q (q (q (w 0x1a12355c73d0d55 0x1c8c00046858e46 0x1ae37b806a8003 0x1ab2353c6bf0d4d) (w 0x17044aa46ad8d7e 0x1b6e15b88e08d7f 0x32a372c87103e9 0x37414a46f3816e)) (q (w 0x8cc12182e900e6 0xec04946f58562 0x1c0e17d82908def 0x1c5606e82f90529) (w 0x1c661f483eb0ee9 0xc7238dc3b30125 0x2cc135471d847a 0xac418e89330e3f))) (q (q (w 0x6540b1472385ca 0x11a2397c1d502ea 0x7c2398c4710c56 0x2da39dc2b700c2) (w 0x1b4128473d822a 0x1d36113858a8e8b 0xf6a3a7c2230b15 0x72c33647558db2)) (q (w 0xcc1f789148cdb 0x21c6287858a8ec3 0x214a46bc4dd0bc9 0x1c942ae48e1873e) (w 0x11ec0ad406b80d6 0x10dc429415b839a 0x11cc25041cd8862 0x245636b872c8e4b))))) (q (q (q (q (w 0xd2633986d10691 0x1b462e785530c45 0xd62463c5d1118d 0x123c2528329068a) (w 0x162c2c4850f0a9a 0x1b324aac6950d4a 0xe8c43d49958aa2 0xf5a43dc2230a36)) (q (w 0x266631089979052 0x129425582130ae9 0x26762fd86d09337 0x1cca4cfc5fb118d) (w 0x21e42c249a18e02 0x269628385729347 0x231a4d3c16d0901 0xdda4d4c5fb059a))) (q (q (w 0x1c3424249ab8a5e 0x1b5643b86d4890b 0x1c3616882d30ce5 0x25e24d6c54d0949) (w 0xbbc49949798312 0x186a4d7c3270642 0x20fc2c249b18a5e 0x12f42a988409367)) (q (w 0xcd619a89669083 0x18824b3c2dd0c49 0x23ca4dac5530b9e 0x155c31149b785de) (w 0x26524dcc5fb05b6 0x26562c58585073e 0x259e2fd843712cd 0x3fe07f81010c49)))) (q (q (q (w 0x4063de863d0f59 0x1a2a4ddc2c90da1 0x26562c589950752 0x1e6a0b4c1690901) (w 0x14d43d945478a8e 0xbc413449bd8f6e 0xc9c4db8320937f 0x270637583da936f)) (q (w 0x188a0b4c47702d1 0xa843d6447785b2 0x6460c881b29387 0x137c4e2c1a1094d) (w 0x27262b1862e938f 0x269a4e5c42d12ad 0xb5433949cd88ea 0x138c3da42d585ae))) (q (q (w 0xc824e7c7af05af 0xaf43cd49d192ee 0x88c49e49d38f02 0x10b41eb49d58a3e) (w 0x276629289a693af 0x276e30188430b05 0x27762e884330c41 0x205e40b87590c05)) (q (w 0x123a4efc9d90a4a 0x1a942c549e18652 0x210e421858493c7 0x20fc2c149e58c52) (w 0xf5a4f4c62113cf 0x12844f5c7170db2 0xcbc364868093db 0x1b2628b89cc8d03)))))) (q (q (q (q (q (w 0x9a413581a311f9 0x62448e49cd92ee 0x27c64d1847e93df 0x77247bc24d11ed) (w 0x1f120eec20b02c2 0x1a9436249c39386 0x89c28f830f0b16 0x27ce15087aa8d8b)) (q (w 0x228a4fac5bf0ead 0x60400248a389da 0x18e42f349f782f2 0x27ee34a86fe93f3) (w 0x1c5a4fec9b313b9 0x25543b349ff8db2 0x28063af88c692ab 0x2052501c8bb0c29))) (q (q (w 0x205630a86170a66 0x2702502c3f50bcd 0x19345024a07868e 0x51c12483269413) (w 0x4e443e831e9417 0x21f650589d112ee 0x12724e8c9eb0939 0x146c2c2470f8e1e)) (q (w 0xe8c268858893d7 0x283e3878588941b 0x1792508c40f0c2d 0x4ac2264a1389ca) (w 0x285637583d6889b 0xf043094a178df2 0x2ac1f383d89433 0x23861d488e09437)))) (q (q (q (w 0x6fa50ec347132d 0x287e0b28029042e 0x186a510c5f910a5 0x17dc5104a238586) (w 0x19e434380589443 0x289619b837080b3 0x289e36885b90939 0xc7a514c3a3089d)) (q (w 0x27fc1ee4a2b9266 0x185c2c9861a93ff 0x28be321881c945b 0x24c24c4c9890bbd) (w 0x2642498c5d10aa6 0x154c49749918962 0x1122518c4b10b9e 0xd72519c601108a))) (q (q (w 0x283a51ac4bb068e 0x283e25d83470aaa 0x63436888390945 0x24f2168c55305a2) (w 0x128a51bc519098a 0x49c39c4a398312 0xe8c25d88da9477 0x211e4238604947b)) (q (w 0x28fe2ab855110a5 0x290625e85550b11 0x1802521c4e90bc9 0x24ec3054a458b72) (w 0x291e27885e49277 0x51c09c89771455 0x2926087826a9457 0x292e524843f0c65))))) (q (q (q (q (w 0xf6a526c58f1115 0x29c1364a4f868e 0x10d4217885294a3 0x295650b844894a7) (w 0x179a52bc81f0dd9 0x195c40e4a598c86 0x297632b884e94b7 0xc7252fc4d70bd1)) (q (w 0x33a530c2c90246 0x1f22531c143013e 0x13c42f447c98aa6 0x17b627b85ec94cb) (w 0x1812533c63f1031 0x295e2f9895914ae 0x1b5623f86d506b1 0xf4a534c3fd14c9))) (q (q (w 0x13d44524a6b813e 0x1b442a989b2914b 0x162c48a835e94db 0x27c628c89f0922b) (w 0x28124d9c9b30c45 0x1c2c3144a058cb6 0x29c62588a6c94df 0x22dc19089070c65)) (q (w 0x241e12482370c86 0x128a539c1230649 0xd1c1eb48319062 0xc7c52486dc94eb) (w 0x124236ec2f10642 0x29de29c8a4982fa 0x1ca53cc53910c5 0x123a53dc1470272)))) (q (q (q (w 0x43c0684a7d89aa 0x2cc0694a7f81aa 0x2a0e04480d49503 0x1e72478c57111e1) (w 0x1c1c2404a858a36 0x2a1e365832e8e0f 0x10c422446698cd2 0x10b439c4a898826)) (q (w 0x2a3631e86329517 0x1cc137c0b304dd 0x2a3e124823712ee 0x1122548c6530c25) (w 0x6741364a938746 0x104c218844a952b 0x17c428a8602952f 0x714124804c9533))) (q (q (w 0x136c48181971226 0x1ee414187889537 0xa2a54fc76f153b 0x150c46c4aa18546) (w 0x83410881629547 0x1f3415387868423 0x1f3608689048f0f 0x10cc4e885b91331)) (q (w 0x24161a385d107c6 0x18924e8c4e50bd1 0xe741d3875f130a 0x17143018a370ea2) (w 0x13144d985510aae 0x2a962f785d10a32 0x12aa553c0250009 0x208a554c19d09ca)))))))) (q (q (q (q (q (q (q (w 0x17bc4a34aab82fe 0x2ab620d8846928f 0x12ac1a5840510a1 0x2abe27285e9033a) (w 0x2ac60e080890389 0x34a45cc8b912ad 0x34a00ac0cf002a 0x6841364ab3809e)) (q (w 0x27c1fd83d2956b 0x2ae608a80b4956f 0x722023c0470391 0x9cc3d44abb8092) (w 0x11cc258849e84e7 0x154c3a8881b157b 0x54e0a98324957f 0x22dc19281130c65))) (q (q (w 0x9cc3d64ac180e6 0x2afe2e78abe84e7 0x1122561c5cf1321 0x207c38086010b02) (w 0x28ca2c0c7630ed2 0x16044ee857f0afa 0x69a2bec5ef0866 0x12c4240457f90ae)) (q (w 0x171428c858188e6 0xbcc2b58630958b 0x2b26172831e958f 0xc72565c5c50f65) (w 0x2b12566c2b314f6 0x29be2e2851914de 0x2b3e2e2851913c9 0x29c24cfc2d9133d)))) (q (q (q (w 0xefa538c5ef0a32 0x5fc0e44ad1871a 0x27f256ac04115a7 0x2af24fec4b10aa6) (w 0x1ca4134881b0312 0x12c453885850592 0x29c62e785530a32 0x1eec56bc2a50f35)) (q (w 0x10419d836a95b3 0x15cc285829886d7 0x9ac0ce81991572 0x17d431b87ab04d2) (w 0x16b43034adb885a 0x29243d946078c16 0x143c28f85190f36 0x292648080048c17))) (q (q (w 0x2b6c5144add9236 0x1c5c40f87010c06 0x11cc1a384a10e22 0x6240ce87b50baa) (w 0x2b2c3d984c510a2 0x17a409783e115ba 0x1edc32087b10c16 0x1ebc31c87bb0c7e)) (q (w 0x2b6e3218273116a 0x27cc1498ab904d5 0x190c1398adb0536 0x72255cc6390f76) (w 0x2b6e11f803b02f6 0x1e6c56d89390009 0x2abc3da84bb0d8a 0xbec4b989f30592))))) (q (q (q (q (w 0x1eec09782731572 0x18fc3db83a30c72 0x19043d888b50f5e 0x5c0e3412f8c86) (w 0x205c56246c58382 0x1d5438b48178a32 0x11cc55cc4a10eab 0x16e455c4adb8baa)) (q (w 0x4bc3d64ab98baa 0xc04134412f8c86 0x21143034add8332 0x49c20d884588a2) (w 0x2f435a8a3495bf 0x6242508adb0e2e 0xe8c42885d5068e 0x1ed41f784730f6e))) (q (q (w 0x9cc3d887af0f66 0x4bc25784f109ca 0x190431f8643116a 0x4ac422412f8ede) (w 0x62450f44f18836 0x12841ae8ac50b16 0x206c36b87090d4a 0x11cc3a887570eb2)) (q (w 0x10fc31748458a32 0x4441bb8507143f 0xc9c18f839508c2 0x179c48388d90c2e) (w 0x2b6e387858291b3 0xc9256fc3a315bd 0x99a525c2f11496 0x6ec0398ae1823a)))) (q (q (q (w 0x18cc52581bb8492 0x54a525c2f10bca 0x54e0378071046e 0x263a525c2f11496) (w 0x18cc22d843d12d6 0x25ae2f38add05e2 0x292c53d81bb0649 0x2b7431985e512d6)) (q (w 0x1c3c2c341bb85e2 0x11cc2eb83470a36 0x1ed43d4879b0746 0x1b456082170f5e) (w 0xafc22987b1087e 0x284c2f388d90c26 0x1272387c5e5095e 0x175c1a380ab13fe))) (q (q (w 0x1f7c3f987c108e6 0x15342b985070e1e 0x12bc3198631085a 0x284c2f383e10bca) (w 0x116c0a9470f8af2 0xc943dd82c10c66 0x22d43878237063e 0x4bc0dd85e70ede)) (q (w 0xd1c36c880882a7 0x12742a68a1e88b7 0x12bc1a3845b0e2e 0x1ed42eb84730bca) (w 0xfd43d487af0f62 0x54c17a8a130bce 0x4bc3b788b50376 0x10fc1818ae082a7)))))) (q (q (q (q (q (w 0x28d405e83dc8377 0x128438b86b50db2 0x1ec41d181bb0312 0x1794257842d07ea) (w 0x175423985e707c2 0x1ebc50987b5068e 0x2f645a876f025e 0xc042b985071431)) (q (w 0x284c2f386330c5e 0x6ea22dc12f0af2 0x1bc434f84a10312 0x6ee1a385d508e6) (w 0x1eec13980bd08b5 0x4bc52387b302a6 0x54e52387b2817b 0xbac22dc907063d))) (q (q (w 0x2b7c14d82a70f56 0x282c45b845a8ae7 0xf8428c85730f02 0xd1c422445b8bce) (w 0x17d430187b50baa 0x14642e282b30f56 0x116c3c0829b0746 0x17942578a130ae6)) (q (w 0x116e28c85e707c2 0x14162a781cf0a09 0x54c3d7845b0f61 0x179c3b788b507ea) (w 0x275a0a9c0bd025e 0x2b6c2a6862f0376 0x11cc2ea83470746 0x9cc3d787b50f62)))) (q (q (q (w 0x17942578a13116a 0x179c1fa851907c2 0x1ecc05e8153025e 0x299c3db812f148e) (w 0x9b408d8268817b 0x54e21983d6825f 0x6ee195832d1025 0x116e25a84731269)) (q (w 0x11422b9c3a5089d 0x27b2098c3a50262 0x1ed41a384b508e6 0x1ecc4288189033a) (w 0x1ec41f784330ba2 0x1ef440c87af0cae 0x1c3e3b788b5017a 0x1c3a348c1cf0d21))) (q (q (w 0x24e400284f71202 0x1c9625a87248e1f 0x1c3e49f870f04e5 0x2412404c197094d) (w 0x1e22422c4bb0aa6 0x241e3d488d984ee 0x139449ac8450f69 0x65c002496b920e)) (q (w 0x27a24c7c9010956 0x174c1d189d7935a 0x263c3d984c50866 0x263c3d985190bde) (w 0x1eec3d489350696 0x2e4139896b124a 0x1ea24b5c351120e 0x27b63dc898f84f6))))) (q (q (q (q (w 0x27b445a896b0f5d 0x27bc477496b920e 0x27be40d875f157a 0x2b12505c8b50f5d) (w 0x6bc0d6858510f2 0x6c42c248798a32 0x206c43b8729158a 0x146443c8abd0e22)) (q (w 0x216c3d985cf0aa6 0x179c25784ef139e 0x1e2413e85db1126 0x1ebc1fc8a0b0f5e) (w 0x286615f879a90f3 0x286418f4a1f8c2a 0x278a525c2170446 0xf6430986f10a1e))) (q (q (w 0x278e13580a70782 0x287e287851b143d 0x179c2e8843313c5 0x278e26883a31496) (w 0xe8c2c58a010e51 0x1e6c15f88149497 0x17ec5258223102b 0x278c16482e50f56)) (q (w 0x1ecc26883ef143e 0x1eec42287b51096 0x216c4b588790f5a 0x1e024f1c27d0bb6) (w 0x2b5c15383211456 0x292c51b82c90536 0x212c3d98acb0a32 0x13441d188450f6a)))) (q (q (q (w 0x10cc5144a4b8bde 0x1ccc19087010246 0x146451b858b0536 0xe8c1f787b31596) (w 0x1eac17285ef09a2 0x1eb44b588791496 0x135c49a4a4b84fa 0x274c515832689af)) (q (w 0xe8c2198a32957b 0x88c4e94ac18bde 0xca400f891501fa 0x29ec00280a307a6) (w 0x153425681a30342 0x1744219834b13d2 0x1eb426883a306a2 0x1e0420785ef04fa))) (q (q (w 0x1ecc28c8ac10836 0x25ac49a8a5f1596 0x21e41f780330bc2 0x135c43c493593c6) (w 0x88c55e879a89af 0x106c5258781042e 0x1ecc56585191582 0x25ac4f1893509ae)) (q (w 0x9f43d6887907de 0x24d6051800489af 0x211421989d70f69 0x1ecc28c834b0ba2) (w 0x21e426883a306a2 0x1eb449287bb0bde 0x1ed24ebc4d704fa 0x26b642289dd135a))))))) (q (q (q (q (q (q (w 0x21144d689550f69 0xe8c1f783510696 0x1eec2f7887909a2 0x9f43d684d7124a) (w 0x27841af495593ae 0x1da44cd86b50a62 0x21141a587b5135a 0xe8c1a885790c3a)) (q (w 0x275c4aa82230f36 0x135c49287bb0bde 0xcc13e84d10f5a 0x1ed226bc87907de) (w 0xd441a588451552 0x66417b8268924b 0x25ac492878892ab 0x9a226bc4d710f2))) (q (q (w 0x134432487985ca 0x5c0e0492580de 0x21940cc8237124a 0x266e14187b8924b) (w 0x124d6c4db0955 0x1a842c149d782fe 0x170c2ef87470d4a 0xe8c2e389ad0f66)) (q (w 0x1a863da819d099a 0xdfc2188437147d 0x11442278583005e 0x1c04352835d06b2) (w 0xe8c3a487470d6a 0x2aac54d800493c3 0x170c3d984db1202 0x1a841a289e10bbe)))) (q (q (q (w 0x13342e383f10172 0xd2c4d649e38f6a 0x103c30d4a4b833a 0x1d2438084511537) (w 0x292c3d985c30bbe 0xd442e389e30a1e 0x21143da84cd0746 0x1e024f1c7b907e2)) (q (w 0x1c04228841b10fa 0x197c2e085df0e92 0x15e430e89e30f76 0xe8c2e383f10886) (w 0x292a4f1c7b9099a 0x1eea554c7b506a2 0x2af628c851b1432 0x2af4350834513c1))) (q (q (w 0x2aa43d985c30bbe 0x171c1f8884513c6 0xf62350c7b9099a 0x177c39f86eb0866) (w 0x278626685c70b86 0x1ed44f08a4b0f65 0x1a8405d884506a2 0xfc44cd878912d6)) (q (w 0x135c3dc82810f5a 0x1a86160882c8177 0xa6c416c90b10c1 0x1eec32f85ef10fa) (w 0x171c2bc861d0d42 0x8f456446a18f72 0xabc153879b0f56 0x197c2f7882d0536))))) (q (q (q (q (w 0x110c2bc861d0f76 0x1612416c7b90b8e 0x20ba43ec51b043a 0x130c2ef87490e02) (w 0x2a6c4f0c5c70b86 0x278e3dc885f0f66 0x28fc42984750d21 0x259c4dc89950452)) (q (w 0x1cfc3a3875f0d4a 0x27842ef84130832 0x171c2e184c3157a 0xc5430944138bf6) (w 0x1e6c20988609497 0x278c15a82bf0f56 0x1a843c08127105a 0x104e3dc83f10886))) (q (q (w 0x13cc43489011045 0x67427384a68d43 0x20b62a685530f6a 0x1116223844513c1) (w 0x11fc3358011150d 0x16e42fb85f90902 0x160c1cf84450c42 0x1d0443b873f0ebe)) (q (w 0x130c2ef87470d4a 0x1ebc41685c30b8e 0x4435087b28023 0x463d787b907e2) (w 0x1ebc008850f0825 0x1ee414087ad0176 0x135c4cd878912d6 0x2ee0bd88848023)))) (q (q (q (w 0x26b2209c9e70c4d 0x2b4424c4445833a 0xdae279833b06d6 0x111e23984b50901) (w 0x1eba24cc3890779 0x2dc06944d7908a 0x17aa2fbc06d0086 0x2452416c4f70cae)) (q (w 0x12ec1ac48618052 0x14cc30a48858746 0x1e6613b87988a67 0x2da4b5c087009d) (w 0x13dc2f5499b94fe 0x278e0b081a493c3 0x29f238dc0610e35 0x14dc19a49e78a6a))) (q (q (w 0x270e4f989c2866b 0x2b1a53ec0b904e5 0x13cc56a4a878c8e 0x2a662e28a989537) (w 0x56a05dc23f0175 0x17144ec415b84aa 0x24c6258893093b3 0x252210fc21f1481)) (q (w 0xab42784949854e 0x205e2e2881689e3 0x27021b5c17f06d5 0x17444cc4a418baa) (w 0x277e2e289de9333 0x283a420c5cf1081 0x176450d4a0f8baa 0x28de2e28a369437)))))) (q (q (q (q (q (w 0x54a515c2bd1455 0x134443d41538ba2 0x29362cf8a4c90f7 0x21ea168c5cf05a1) (w 0x10c065487b82da 0x20b6201882c9553 0x224a4afc17512bd 0x83418244f589ea)) (q (w 0x836097826902c6 0x1242560c5090521 0x8043104ac78a52 0x20dc2ef42018c4a) (w 0x2b7e479831c95ab 0x1714292816d0d61 0x2b8625985de8d63 0x168a571c80f1139))) (q (q (w 0x268a572c5a7071a 0xb9c14a49a38aa6 0xb9e4c688c6852b 0x1122573c2eb0521) (w 0x17e421886210af6 0x15ee01889448863 0x18e430a83950c2d 0x251628c84868bf3)) (q (w 0x1e4a574c6f5060d 0x1e463c887950962 0x1e4e25b84c70fdd 0x1e4c3f284bd0fcd) (w 0x81c57447918f22 0x1edc36887b48f27 0x1f962a283768f2b 0x1b960fa853f0dc9)))) (q (q (q (w 0x45c2868215060d 0x1941bb82970a5a 0xadc32c863f0dca 0xe341dc47ef83aa) (w 0xba4030809303ea 0x1fbc13982b70632 0x1794001805103aa 0x57439d80728fdf)) (q (w 0xadc38a885105ee 0xadc4694ae983aa 0x1b9433185e491a7 0xb9417b807300c2) (w 0xadc3f787030e2a 0x1ca38ac8d303aa 0x64c14b87ef822e 0x1c540ba873b009a))) (q (q (w 0x64e0ea8003056e 0x1cec14b82110fdd 0x1c560ea82b702ea 0x84410a81ed0a19) (w 0xa5c08b86db060e 0x1841bb82e9119a 0x7b60ea82b700ca 0x141c39dc34b0959)) (q (w 0x83e107873a95d7 0xbec139473b919a 0x24c53d820f15db 0xddc39d838d00de) (w 0x122c0ae84ff15d6 0x1440fa81f10dca 0xc15b81930e2a 0x9ca0c9c1ed03aa))))) (q (q (q (q (w 0x122e0ea81930dea 0xa5a39dc5310fc9 0x231a3f2c1d5056e 0x6841074aeb8bde) (w 0x2bbc27f85e495df 0x1cec24587030cc6 0x75437a88d3056e 0x8d41038073047e)) (q (w 0x122e0c987e5022e 0x1bd45768851060d 0x64c3f28117040e 0x75424581f702ba) (w 0x24620c9c2b703da 0x1b7a183c1790a8a 0x1b920c9c2b70326 0xa5c08b81ed046a))) (q (q (w 0x8d60ea82b70522 0x1cbc11f88cd0f25 0x7b40ea82b712c2 0x81c54180728917) (w 0x198a2a2c1170e42 0x1c0e40e870305ca 0x83c397c4ff0bd1 0x8ac3c4479387fa)) (q (w 0x50406749198f6e 0x1c0c39e8793119a 0x7d40f8873b02ba 0x45c11a848b0a8a) (w 0xff4148829703da 0x75415b8193013e 0xfd4397419391a6 0x7c40ae820e8917)))) (q (q (q (w 0x1ca2a2c1d503ea 0x1c8410384690122 0xa5c08b84410a8a 0x179a2a2c1d50522) (w 0x7da397c3f50c82 0x122a0fbc1790e76 0x8d4211872f0a8a 0xfd414881ed03ee)) (q (w 0x64e15b81d50326 0x258411f821100e5 0x45c0c9848b82ea 0xadc148829703da) (w 0xf1c07e419383aa 0xd3c1b485458796 0x224048889309c6 0x844390808980e6))) (q (q (w 0x7b414b811703e2 0x64c1fc81d50522 0x138c1a74211856e 0x222397c37106d2) (w 0x2261fc8721040e 0xd861b084a7069d 0x1b6c2118ab704e5 0x1eda3c9c2e915a2)) (q (w 0x1d9c35287b511b6 0x224e3d885ef118e 0x1dfe3e187990efd 0x1fcc21985530825) (w 0x1dfc44987e30ff2 0x104c17582728827 0x104e164873d1182 0x1c6c209870315d1))))))))) (q (q (q (q (q (q (q (q (w 0xdb425684af0f26 0xe341bb850706c2 0x8d4469872f0732 0x143c108815d116a) (w 0xa5c08b808903ea 0x75414881ed0a8a 0x84615b819307f2 0x11a21b0c08b0f25)) (q (w 0x1143b744138846 0x198c17282e9120e 0xd8422084130bce 0x2240fa85450422) (w 0xa5c08b81ed116a 0x75415b8291046a 0xd860c983f911a6 0xbac17d804504e5))) (q (q (w 0x64c1488361119a 0x84610881d5056e 0x198c0a28ae904e5 0x45c04482110632) (w 0xa4411a81ed052e 0x64c46981d5056e 0xbec0a082728113 0xc640448273919a)) (q (w 0xadc0ea82910422 0x2260c983f90bce 0x8ac43b8ac50fa1 0x17bc3688a6d0ec6) (w 0x1e243c887b70f6a 0x1f5413f87fa8423 0xc6410887bc8633 0x9cc16482118f12)))) (q (q (q (w 0x1b942878165126e 0x1c8438a81f503e2 0x7540f681f70112 0xadc1934273856e) (w 0x1e5c13f87d48633 0x104e13f87ac86c3 0x104c3c682750f15 0xb2410882fb0f72)) (q (w 0x84449983188423 0x1fea18cc2b7109a 0x15163f487f70a32 0x7d437a851906c1) (w 0x7dc11a85450a1e 0x22415b81d503da 0x7540f681f70f66 0x22418c87b7056e))) (q (q (w 0x8d408b81d503ee 0xadc42682730fca 0x104c3c4431983da 0x1bd42a2c7b906c3) (w 0x22418c816503e2 0x122c0f682b703aa 0x7b415b87e5022e 0x81c3f787e48633)) (q (w 0x7b415b8961047e 0x1cc41e280fc8917 0x24433386610846 0x1f9408b823500e6) (w 0x22439082070dea 0xadc0ea81ed11a6 0x27c54f42078632 0x2b9c32f842301fa))))) (q (q (q (q (w 0x1b9428781650422 0x22410381f503e2 0xc6415b81d503ee 0x7b446982730916) (w 0x257a0f6c2b70dbe 0xadc36f41f5832e 0x1ea413887ac83ef 0x84613c87a8840f)) (q (w 0x7dc3dc841305ca 0x7b40fa87890112 0x7b60d082688113 0x1ee20fbc9a30b01) (w 0x8d63d987890996 0x1ca139c3a30b05 0x10fa18cc12f12aa 0x298422543c58c82))) (q (q (w 0x1852245c433118e 0xaec30c4581856a 0x198615589de8c33 0x37a333c6591039) (w 0x4a422746e581ca 0x147c30147038752 0x89c28f89e48e2b 0x1a362a8868c8e37)) (q (w 0x1c32398c3471109 0x19342f346ab8d56 0x1394424464d8806 0x112c1bd844e8e1b) (w 0x1dfe19d800486f7 0x16ac28d84c7134d 0x2440e345ab8b6a 0x641a145b58116)))) (q (q (q (w 0x1e3655589128033 0xcfe051833f07a5 0x184a19ec33d06ed 0x123a244c3d30912) (w 0xb241334791879a 0x1b7636e888a8f27 0x16823ccca2b135d 0x23fa1d7c53b075e)) (q (w 0x133c3ed463b8c76 0x17543f847c389a6 0x1f8e19c83d28fb7 0x22f219fc427067d) (w 0x150430947e58c7a 0xeb422447ef884a 0x1fc64138862875b 0x1b723edc5cb0fb5))) (q (q (w 0x1fd43fe46dd8c7a 0x13842b384a88fe7 0x12b447484a68feb 0x21364a986da8ff3) (w 0x224e27284fb0699 0x180a45ec22b1419 0x50406a48439086 0x234e02280729183)) (q (w 0x35249bc0451181 0x18e440e49538072 0x5fc02e802692c3 0x22ae0ca88aa80bb) (w 0x12aa4d1c9731301 0x2442d14a2b8342 0x29ae2148a6a94c3 0x2ec11f88cb0009)))))) (q (q (q (q (q (w 0x29b61e580d49197 0xdda541c8f71015 0x4ec0394ab78a52 0x60424b4ad18296) (w 0x2a3c0e341818682 0x6745474ae7833a 0xc6018835c95d3 0x27401c81410199)) (q (w 0x288e2148a22819b 0x1ef2576c90d1345 0x109c1bb4aef8ba2 0x2bce1fe87b895e3) (w 0x25ee375897b04d9 0x1eea57ac0390009 0xa743cd4af793e6 0xaac3cd429d8f56))) (q (q (w 0x9fc3c44af98f76 0x186c29e866495f7 0x2bec579453d8c2e 0x15ce094857295fb) (w 0x1eb2083c10707b1 0x24744634afd95fa 0x25ec39f4aff833a 0x1ecc2e184c90bbe)) (q (w 0xfec3d7834b135a 0x274002497b8866 0xf844bd87bc9603 0x25ee5798afd033a) (w 0x257c18c80bb0009 0xaa414f879b0f56 0x20dc4a84319833a 0x28a44d686fd0f66)))) (q (q (q (w 0x1ec24afc7af0696 0x17044c1497b92f6 0x4ac1568aac95e7 0x170c26585de955b) (w 0x2c1610a87f89607 0xbdc133820b0521 0x25c64b883d8960f 0xb0e21482c30a79)) (q (w 0x2c229ec1d102c5 0x7642864b098d32 0x278e10589e29617 0x26a2586c29104d2) (w 0x285439f4b0f932e 0x189c2fd87c89623 0x177c39f875f0c4a 0x99a3e4c4af09f2))) (q (q (w 0x10cc3e448b19162 0x10c0a080ca8f93 0x230c46480729627 0x1eac1a38b0e9187) (w 0x1bac0a948c98f5e 0x12fc0a9c5df0e7e 0xf84587c7af068e 0x27c58988c2962b)) (q (w 0x25ec58a87b49187 0x2a5c2b98852962b 0x4ac16986f906f6 0x156c3c086250dd6) (w 0x230c4cb83d70ab2 0x12fc4648347120a 0x2c542d687b50f5e 0x10cc57e897b07c2))))) (q (q (q (q (w 0x23243da48c387f6 0x2c3c3da48c98866 0x72445589d6962b 0x1ecc3db84ed11ee) (w 0x2c542e187b509ae 0x2cc06483fb07c2 0x230e57e897b1186 0x1ee24bdc5c10f75)) (q (w 0x4dc03948c39186 0xf404e8b130196 0xd1c58885de826f 0x230c3d649d7897e) (w 0x17042e187ea9187 0x2c462f78aac95fb 0x19da58ac7010e91 0x23dc54d4b178966))) (q (q (w 0x17619d805d06d6 0x6fa19dc8c30f61 0xa7c3c0436b8332 0x2c6626b87b69187) (w 0x1ca19dc3fd0675 0x6fc11fc231047e 0x19dc3024b1b82ea 0xcee19d87bc8c0b)) (q (w 0xf622dfc5bf0d75 0x113a58ec43307ca 0x13ac431407f80fe 0x2c1c0438072963f) (w 0x2762043c0d1019e 0x1eaa583c473096e 0x2014429429f853e 0xcd455b437b86f6)))) (q (q (q (w 0x1eaa402cb1f066b 0x13643f84b219352 0xcd619a88629647 0x24dc58682f700e5) (w 0x2c9604f82bb11be 0x1cbc06f83390d25 0x1d9c35285890732 0xbdc17c88ef11a6)) (q (w 0xaa4586879b0592 0x154c48c84af0536 0x2c943c088490f6e 0x207432587b51632) (w 0x1a4e2a989ee85ef 0x146c58682b90f35 0x1ca418785850592 0x4ac17b86930d82))) (q (q (w 0x24642578b250f02 0x13bc3d987b70aa6 0x207432587b51632 0x230c41d42f79092) (w 0x146c3cd8a230f02 0x1dac42086c70a1e 0x1eac59085fb059a 0x10cc27787b305ee)) (q (w 0x1ed448c87b71632 0xb3640e864b1092 0x83c1328ac106ed 0x237c30d80870722) (w 0x192c04f842914d6 0xaec42484e3103a 0x10945858376810f 0x146c3cd82b90c36))))))) (q (q (q (q (q (q (w 0x22f42c5854d0a1e 0x4ac51486ff0d4a 0x1ecc25780870f02 0x273c1d183e314be) (w 0x192c3db849b1092 0x288c3cd4087903a 0x4ac287851b0f02 0x1c043528a290b16)) (q (w 0x21c59087690ece 0x1ecc21983e30746 0x297c4e789190f6e 0x212425782cd0936) (w 0xcec2a2881d0c96 0x50404940878f12 0xae657a86da841f 0x116c1f1834713fd))) (q (q (w 0xae4031820e8577 0x64e0c980050db6 0x1e040c989971641 0xd1c330879b155a) (w 0x17bc565843307c6 0x1eec3d987af08e6 0x1e2442484af0f6a 0x13a427a859f0b3a)) (q (w 0x2124043866309ba 0x1ec43d68545103a 0x64e58c87b4810f 0x199404f84290911) (w 0x83e19d808709da 0xae648088231145 0x29ac309852f0679 0x83c15c86650852)))) (q (q (q (w 0x83e3d9833b010e 0x2741a78a7f00b9 0x12427988ab000a 0x15cc169837a80bb) (w 0x15642ad86f90c4a 0x2c3c4828a150b5a 0x12fc1a38a1d0256 0x1ed43d787810fae)) (q (w 0xdb215cc4330f72 0x12427988ab0efe 0x83c15c834f0f66 0x54a107c0870676) (w 0x1f5c2e184b3068e 0x83c3dc87b50f5e 0x170c1f287c882a7 0x1c8443a87b90f6a))) (q (q (w 0x1cc4aa89810592 0x24dc53f80d50672 0xcec04f8a6b0586 0x54c024820f08fa) (w 0x28400242b9810e 0xdbc27c87b68587 0x1c0422783990d26 0x4ac2ef873f0e92)) (q (w 0x170c259843307ca 0xd3c3dc87b50f02 0x83c0a980490572 0xdb20a9c0870676) (w 0x124107c33709e6 0x23dc47a88968573 0x2302166c04909f2 0x9a410a80730086))))) (q (q (q (q (w 0x67404f87f9025e 0xb4e19d808702a6 0x1ecc187867112a1 0x227c0e38aab042e) (w 0x2a0c3db895f09ce 0x9a4164812f07ca 0x2c1403942f7833a 0x4bc13482f70086)) (q (w 0x1e040958319033a 0x227a17bc0870866 0x1ee218cc4db1556 0x54e169815305ee) (w 0x177a169cb150bbd 0x54c3d642f792e2 0x33c589888282a7 0x1d7c590437b813e))) (q (q (w 0xb3440185df0e7e 0x1cc4aa88c900ba 0xd3c4bd80d50282 0x1761bd80b3013e) (w 0x12403989551191 0xdec059805d0086 0xf940a980870676 0x1e0458887ba80bb)) (q (w 0xf94219897b059b 0x2bfa02ec15300ba 0x10cc3dd85ef1056 0xdee1bd80a707ca) (w 0xdec21983e50599 0x21c19d897b00ba 0x26d202ec7b902a6 0x1eb20a9c5df131a)))) (q (q (q (w 0x64a02ec7b100ba 0x21c42488b509ee 0x1744e887b100ba 0x26d202ec33b010e) (w 0x206c3af849f0b72 0xb3634a8746810f 0x1fa02ec05d0f79 0x7c1a1407b80f6)) (q (w 0x1fe4548614803f 0x21a08bc11701bd 0xa843ce40878aa6 0xe8433a433b8f4a) (w 0x23842ae83730e4e 0xa4408b829686e7 0x1e2402e8206822f 0xcfc0ec8376852f))) (q (q (w 0x22415b80050522 0x10cc1f18a9283b3 0x120c2d78486867f 0xe86259892e86f7) (w 0x131428d83a30e99 0x2442bf85b48907 0x17a2243c3bf00de 0xccc24344899126)) (q (w 0x12427d894106de 0x20043d4433387fa 0xccc0c9448780ba 0xff438688670912) (w 0x17614b805d090e 0x17433184f71091 0x121c40e8487052e 0x126c1a7405d8f5a)))))) (q (q (q (q (q (w 0x206c3af8a268327 0x1743d842978aa6 0xe141bd405d8f7a 0x1ba41d6433386fe) (w 0x16a20e6c675039a 0x1c3c3c4434f8a72 0x1dbc008827d0f6e 0x1df414087fa875b)) (q (w 0xeb414087b8890f 0x12dc4d343ad8ede 0x1c2c476448988e6 0x7da26ec89d0a4a) (w 0x2b3a271c16d0a36 0x177a27ac5530962 0x12fc1a3861f1062 0x674428455d93ae))) (q (q (w 0x1b444c689868aff 0x1986495874a8b3f 0x27aa338c40314bd 0x10c06a4693844e) (w 0x81e10387888d83 0x1ca1cec39d1309 0x11e27c88f7008e 0x23dc02381990381)) (q (w 0x4c242404789f2 0x4e02a8171005a 0x1c6a016c6ab031d 0xffc43644858556) (w 0x3f403180048d57 0xadc42646c78112 0x1b4441c89308dd3 0x55c167802c8e37)))) (q (q (q (w 0x206c3af89910c46 0x13d43a8822d0442 0x14642f7862914de 0xf4002402d8aa6) (w 0x2240a28b0101aa 0x2be43b787810806 0x55e0d4802d055a 0xb3c1868a710f51)) (q (w 0x1ed420189d0861b 0x209c30d474d8ede 0x1df602181be8ed7 0x2a8a00fc393003d) (w 0x52c5544393857e 0x1e7626a8a788eff 0x116a3d2c4d514ed 0x17144a2445b8baa))) (q (q (w 0xb4625e82d08f93 0x281a282c5fd0a09 0x175415d47d78baa 0x208e2ea8a1c8577) (w 0x21a14bc5cf052d 0xadc36340878b9e 0x20ae2e289108d8f 0x7da25bc4b709c5)) (q (w 0x104452b41f78962 0x4e196801289c7 0x208a282c5130a09 0x88c25b482387d2) (w 0x4e04d8012896f 0xda204dc4db114d 0x9f43c4483191a6 0x12fc25987d89073))))) (q (q (q (q (w 0x10cc50b844a9077 0x173c016484d868e 0x43c05a48518b8a 0x100c577805c90cf) (w 0xf7c1aa83d89127 0xb24375826b014e 0x24f4552861f0ea2 0x17142f78acf0c06)) (q (w 0x108c37443558a32 0x2be41568781013e 0x273c57783551386 0x24643db84af14e2) (w 0x18741858a5b1092 0x108c36343558bfe 0xab43c08145013e 0xd5410346e993e6))) (q (q (w 0x55c4f943558616 0x1d343db85cf005a 0x17fc1aa81a9105a 0x1874577402d8b8a) (w 0xd5632687ba82af 0xc2c0ab805d005a 0x254a016c7b30c3a 0x7c07a464d8142)) (q (w 0xb6016876e8e9b 0x2612416c30b040d 0x26d4288851d074e 0x1ca43b285850b12) (w 0x154c2f7881b0e26 0x261452883de8a23 0x1ca436c8589074e 0x24743ca82970ed2)))) (q (q (q (w 0x1e6c37489e50a3a 0x6242d78479090a 0xb4428884a3093a 0x1ea435587af068e) (w 0x154c1158271097a 0xc2c0ab805d0af2 0x8ae2f7849b0c3a 0x224c1158a5d0f6d)) (q (w 0xc2c0ab805d0f12 0x55c02e83550c3a 0x1ed2115c61d0616 0x55c02e822b0ce2) (w 0x1dbc016830b0c3a 0x1dbc449802d14ca 0x2c22016c61d0616 0x28ac55340018002))) (q (q (w 0x55e26a8923091e 0x8ae2a984bb0939 0x9c61a080a107a5 0x1ee2168c0a10fc5) (w 0xd5613e802d805a 0x1edc3c486571031 0xeb61d687b087bf 0xb405c885107be)) (q (w 0x1ed42bf8788890b 0xd5401684850172 0xb41858a7c890b 0xc3438d4485890a) (w 0x17bc1ef857f0f6a 0x2e41d687890f5e 0x3ec390828e861b 0x28c0bd80630d8e)))))))) (q (q (q (q (q (q (q (w 0xfd421181d9000a 0x20a450d40fb8112 0x3ec3d8843315d6 0x1e0418687a9059e) (w 0xab414d878915f2 0x121415087ab06aa 0x3ee3dd87b3005a 0x2b0a147c0a301f9)) (q (w 0x20e401642a18312 0xfd407d8a65061b 0xf7e23c849c86ab 0x198a242c537091d) (w 0x18741858a470e1e 0xb41aa830d0172 0x3ee50487b901f6 0xb407d80b90759))) (q (q (w 0x16dc550402d8f72 0x3ee2fd80d7086e 0xd563c082b70f35 0x1a4a1d6c5ef0d35) (w 0x5c43445118aa6 0xdb41b3808b0096 0x5e1fc84ef066e 0xb618688b50059)) (q (w 0x1ee2025c1950009 0x2844225402d805a 0xdb61f3882e861b 0x170c26483e90bbd) (w 0xcec15587ca87cf 0x14de0b2888e8677 0x20e2285c50b03b9 0x56a2bfc0b9017a)))) (q (q (q (w 0x1ee20adc1670316 0x12e424f41678afe 0xe3c2a0848e8b6f 0x195e17d8268871f) (w 0x9a0b3c28102cd 0xee194803b02f6 0xaa63cd82a90f01 0x57e0af806100e5)) (q (w 0x2782338c6d9149d 0x5dc0e046ab8c7e 0x14d43c8863a8d8f 0x1ba60ce87f48c77) (w 0x3aa242c33d0909 0xdfc23f405380a6 0xd1c25f84a086ff 0xf1431b470f8b96))) (q (q (w 0x534568805c878b 0x1c6e0ae826880bb 0x1f123c8c5f5102d 0xcec3ea879f054a) (w 0x1e7e4cd80d08677 0xd3a3e5c5251055 0x65458d434f89da 0x1fd620d86048fc7)) (q (w 0x188431381fb1441 0xf5c057834883f7 0x146c0fb481987b2 0xf542ef41f78b86) (w 0x1d7c40d8a31136a 0x1c1643b87410e0a 0xa523e4c4c30f91 0xa5615b8a7b03a6))))) (q (q (q (q (w 0x18921efc54f07bd 0x41616e828b020a 0x169a414c43307b9 0x1b3c37343b5876a) (w 0x17c428a86008dcf 0x147c15786068be3 0x20e64fa8608905f 0x13a6274863b109d)) (q (w 0x35c1ee86ef0215 0x17ec23b410b886a 0x15540c684a288ef 0xf162a683c48c77) (w 0xdea33ec5d10cf9 0x79e29381e70706 0x1fe21c1c2810edd 0x1eca0c1c18302ba))) (q (q (w 0xa9c3c0484f8b86 0x52c19348938f76 0x227e00a8ab2912f 0x19b2333c6670f6d) (w 0xa2c47380d701b2 0x52c174466d8bf6 0x20ba451c327063e 0x73c346482f8836)) (q (w 0x139c0e241cf8bf6 0x203c303468d8092 0x1464262847e901f 0x194c30a48a78b8a) (w 0x21dc0b687ca9157 0xa5407c47cb903e 0x18c14740f9856e 0x6543be89a2851f)))) (q (q (q (w 0x3ee16e80fa852b 0x184a15bc32906f5 0xbbc4ba42dd9356 0xdca3bec3270642) (w 0x1544225844f0822 0xa9438a43738c3e 0x21562fd88548e2b 0x17ce2f984110c01)) (q (w 0x1b1a066c0b70199 0xf456946c7832a 0x230e3238aec9183 0xc84193824f05d1) (w 0x237e17282909193 0xc9c190824305d1 0x239e15a861691c3 0x222215cc3fb0571))) (q (q (w 0x2242063cad1018e 0x7ec2c4489182ee 0x113c2b98125147e 0x2a2419f84330832) (w 0xafc29941fb8746 0xf341e880d48a67 0x1c8c46a8ad0879b 0xbc45464911857e)) (q (w 0x1c562fa8714923b 0x228c190824905d1 0x1c2c34d4923856a 0x24ae4bd87b88e17) (w 0x24be12584ed0b51 0x1ed2425c84b0f69 0x202c3da44d589aa 0xd3624d834c9017)))))) (q (q (q (q (q (w 0x15da27ec49b09f9 0x159c3da45778936 0x200e24d88028acf 0x1ed2252c4a50f69) (w 0x129c3da44ab8956 0x12a625487b4894f 0x69a256c4ad0f69 0x126c0d241a78936)) (q (w 0x7e624d81f8834b 0x1ed226fc4df0f69 0x126c28044d989b2 0x139e27387b48a03) (w 0x1ed2272c4e50f69 0x13843da44db89b6 0x13fe24d84fe89c3 0x1ed20cec19d0f69))) (q (q (w 0x15843da456f8ade 0x15b62b687b48ac3 0x1ed22b8c5710f69 0x6843da45698ad2) (w 0x65e0cb87b48343 0x1ed20cdc19b0f69 0x244c3da41a38346 0x240e48187b49227)) (q (w 0x1ed247cc8f90f69 0x271c3da4937938a 0x25164e687b49283 0x1ed24a9ca5f0f69) (w 0x279c3da495f9426 0x23ee47d87b492e3 0x1ed24c8caaf0f69 0x26b43da48f191e2)))) (q (q (q (w 0x7d60fa87b4932f 0x1ed23cac49b0f29 0x27443da479d8f3a 0x1e363c687b49337) (w 0x1ed24d3c49b13c5 0x7b43da470d8e1a 0x26ae59187b483db 0x1ed23fcc7f90f69)) (q (w 0x2b9c3da49ad952a 0x271e51587b4938b 0x1ed23f9c49b0fe5 0x1e943da49cd9506) (w 0x24a649487b48f4b 0x1f6a419c8330f69 0x2ba43da47db8936 0x278655a87b493a3))) (q (q (w 0x2c3218cc3190f69 0x26c3da49e38936 0x111622287b48137 0x1ed2404c8090f69) (w 0x1ba43da415782ae 0x126e24d89a48dd3 0x1ed2346c68d0f69 0x235c3da41838306)) (q (w 0x235e2e3802c8f6b 0x1f5c0538793052d 0x161214bc347097e 0x3fc22547938446) (w 0x65c25440ff886e 0xa8e151866c886f 0x45e0ea8089022d 0x24ca0eac24912dd))))) (q (q (q (q (w 0x19b647088a30276 0x269648f89fb0ec1 0x68449b897d04d1 0x25f627f85e4926f) (w 0xc7414980dd12e9 0xd1c51c829693cf 0xa5e40d85530972 0x27ae18b826f12e9)) (q (w 0xc92461c2f11185 0x10c4bb49ef92ee 0xad445149f59252 0xc7c1768ad093ff) (w 0x17ec2cf4a07936e 0x2b2410287cc9413 0xb9414881870efa 0xba41494205856a))) (q (q (w 0x24a415082688527 0x1f36329894c8543 0x2b440a582ed1301 0x10c4bb8980929b) (w 0xf244a680d51423 0x183c1924a138782 0x6743c6460f863a 0x285612585a48f1b)) (q (w 0x218a50bc5610a19 0x19842ef4a1b89b2 0x13641a54661844e 0x4ec4794a1d895a) (w 0x26ca503ca071447 0x12f428f82230aa6 0x2cc44f4a278bde 0x7a406e80f8913f)))) (q (q (q (w 0x188a07cc6f51266 0x64c15c41e98bde 0x25744bb89288deb 0xb5c2f4495d833a) (w 0x2734024834a85af 0x2b8c1f346e98dd2 0x139c02489c49457 0x2c0c3e587409473)) (q (w 0x295e0a5894494a3 0x1252360c14b0d81 0x25dc134449589e6 0x16e438385de94b7) (w 0x1b9c1d545b38b66 0x2aea1bcc379065e 0x84c0d343ab89f2 0x202e4fa880a8dcf))) (q (q (w 0x2b440cc80c51111 0x190c1788324818b 0x19b6158866c94bb 0x253a52fc34907ad) (w 0xfb44c3494f8496 0x281650287b094d7 0x186a1ffc3ff0f61 0x92c4514a71856a)) (q (w 0x1ec253bc2b50ca6 0x19543d843f387e6 0x190632087b08cab 0x1ec20a4c1490f61) (w 0x19243d843f587ea 0x196e32d87b08c93 0x1ec2328c6510f61 0x10843d844038806))))))) (q (q (q (q (q (q (w 0xfde1fb87b08843 0x1ec222fc45f0f61 0x114c3d8465d8cba 0x5160a287b088a7) (w 0x1ec2211c4230f61 0x107c3d846458c8a 0x115e22b87b0883f 0x1ec221ec43d0f61)) (q (w 0x11643d8445588aa 0xec61d887b088b3 0x1ec21d9c3b30f61 0x11743d843b7876e) (w 0x118e23187b088bb 0x1ec2200c4010f61 0x11843d8414f829e 0x119623287b088c3))) (q (q (w 0x1ec209fc13f0f61 0x5443d8413d827a 0x5360a687b082a3 0x1ec2238c4710f61) (w 0x11ac3d8446788ce 0x11b623687b088d7 0x1ec2234c4690f61 0x110c21f446f88de)) (q (w 0xee622183b8887f 0xeea1dfc443077d 0x110c33243bb8886 0x101e22184068ccb) (w 0x197a215c4430855 0x110c331465f8886 0x198e2e787f28887 0xb423d8c5ff1255)))) (q (q (q (w 0x13b424942d187f6 0x176037805c8927 0x13a22f8c5c50be1 0x174c42a44e98c96) (w 0x11de2e984768c97 0x2f20eac14b03a9 0x13e44a740bd8172 0x8ae2e7822a8fe7)) (q (w 0x18ea414c5d11051 0x175453a463b897a 0x24ae2e78a2690ab 0x212a2d9c5ad0b65) (w 0x17ec082484b8c86 0x42e092810a820b 0x2062382c4b10e09 0x173c14b48198bb2))) (q (q (w 0x253e2e789d6852f 0x11c22aec5cf0ab9 0x169a4ebc401029e 0x289e03988f30ad2) (w 0x16a253ac6eb10a9 0xfd42f34a798762 0x2a262e583e69507 0x2a3640d873f07cd)) (q (w 0x2a562d381b90951 0x177a551c56106ed 0xec41b342cd859a 0x155410e8588954b) (w 0x26de50389b68aab 0x1d12052c0e50149 0x40c000474580e2 0x40e0a889768003))))) (q (q (q (q (w 0x20ca3c7c4cd0f1d 0x9a43d44833833a 0x692503c2c905b2 0x108416e41a582ba) (w 0x107c1bb42dd8fde 0xde34080368fdf 0xcbc340c6cf0dc1 0x54409f8a268d9f)) (q (w 0x1b444f4a278cba 0xc7c0a882e8913f 0x29e2470c2b111c2 0xd1c0184a7989f2) (w 0x1e6615e87988063 0x1882554c3b106dd 0x5440394aad931a 0x4742354aaf827e))) (q (q (w 0x36406d88129567 0x25dc0a8877c956b 0x13f40c48ab09593 0xde41a983510e4a) (w 0x11fc2c5816502e2 0x206c43b86a511da 0x146c39f87410e8e 0x1d426185c30bb6)) (q (w 0x2152567c4730b92 0x187c2064ad394a6 0x1641518ab5082a 0x26e40058105147e) (w 0xdec4f285bd00ee 0x16ac364816903ce 0x131c4ea89df0d62 0x17bc28d816d0446)))) (q (q (q (w 0x2e3af86b9054a 0x267202cc3ff0bd5 0x253a03bc8db107e 0x20420f3c3e90866) (w 0x92c4bf42a3854a 0x13e455243ff89f2 0x10562e289f0881b 0x184a2d5c4210c25)) (q (w 0x23ea2f5c4211176 0x22ba358c4e1033a 0x174039483f8336 0x13e41d8837080bb) (w 0x236e5558902915f 0x23ee1f684c90c09 0x5b428d87071605 0x172425e85c308e6))) (q (q (w 0x25fe0ce88788e0f 0x283a3dac6590f69 0x165430949d58442 0x90c56b87aa93bf) (w 0xc9c19088b705d6 0xfb42ef49f18536 0x2a9632e8ac8941f 0x92c552865d063d)) (q (w 0x4fc4ba831e954b 0x2aae32a877d1592 0xc9203dc43300f5 0x1122564c65d029e) (w 0x265c3f5407d80fa 0x194c47f4ad78f2e 0x26f42a6827291ff 0x136c47c84370a1e)))))) (q (q (q (q (q (w 0x24043d780050f66 0x1dbc3c484db0572 0x65c52442738f66 0x1e5c3f58ad709b6) (w 0x1a941eb834504e6 0x231c3b487670db2 0x16b42e085c30bba 0xcfa139c43307ca)) (q (w 0xcfe1f284cd05a6 0x10de02483fb01a9 0x130c39f85b31401 0x1edc3d989510a36) (w 0x1fcc350879b02ca 0x140cb88e3038a 0x1241fd879f0142 0x21c22eec3e509ce))) (q (q (w 0x103c099861b00f6 0xe8c0fd8a290aae 0x1edc057833f099a 0x1eec15a8a7707b2) (w 0x267c57586270f56 0x1bac3af87010d4a 0x173439f87490e8e 0x9ec3b7843307ca)) (q (w 0x9d43d682790f12 0x65c0bb89128f3f 0x1edc480824b000a 0xf9c25784cd0f66) (w 0x17743d7879f0bbe 0x9643b787890f5a 0x9e413d827307ca 0x1b9a139c5cd04ea)))) (q (q (q (w 0x194c2d1804910ae 0x26f43d7824b0fe6 0x12bc25f84b30f6e 0x173412c85df130e) (w 0x1b9e53b87b68bbb 0x267c477879f8f56 0x1eb42ee873f0ebe 0x9d41f2876f0f12)) (q (w 0x1776139827b04f2 0x1e243d782b90f65 0x177c25987eb8ede 0x231c3b28823106e) (w 0x9e421983e50b9a 0x21c6139819304f6 0x21c42f785dd0f75 0x231c41187ea8bbb))) (q (q (w 0x64c2ee85ad0b86 0x10cc13c827b04e6 0x177642287b684e7 0x1dbc3d687eb14ee) (w 0x21c63d587890326 0x98c33e48ef8b86 0x1eb2131c81b1586 0x19f63b787890dce)) (q (w 0x177c39f87ab04c6 0xf942e688710966 0xb3c16c88ef0866 0x98e13d827904e6) (w 0x1d7c0fd81331451 0x1d1c35287490e02 0x1bac40c84330e7e 0x112a099c4330e7e))))) (q (q (q (q (w 0x5fc24a407d80fa 0x1ecc25787f0892b 0x19f426684c30f5e 0xb6413d82790f56) (w 0x186a33ec273059e 0x29c428787830582 0x18643c246e78a1e 0x143c37387c50cca)) (q (w 0x103c227858b0252 0x4cc03d807d0752 0x10cc30e85db0af2 0xb7c17082d9059e) (w 0x1c0413d826304e6 0x177c3a386a50e92 0x4ce1f285cd0cfa 0x92c19181230619))) (q (q (w 0x1db43bc82b50ca6 0x4cc3cf87730ee2 0x19f42ef87490e02 0xb6413d82790b9a) (w 0x10cc13982c9059e 0x9cc16787ad07ca 0x22aa099c2790f12 0x1eb415a87b7137a)) (q (w 0x1241fd8a24861b 0x112454983990f5e 0x97c1ec86eb0df2 0x10cc13c878909b6) (w 0xf9413185c3061a 0xb643d582cf0b9a 0x4cc3b7884f04e6 0x98c207876a84c7)))) (q (q (q (w 0x1eac16787ad056a 0x4cc427827305b2 0x98e2a684a68267 0x1e22099c27b0265) (w 0x1faa186c8db04f2 0xc340c9827904f6 0x2b42186c47d06a2 0x228c1908619846e)) (q (w 0x15e4485865f0536 0x12cc169467d8bb6 0x2b443c0883f0e72 0x21d2169c1230286) (w 0xc7421b82b10042 0x92c27c8abb05a6 0x1dbc024867d0f6e 0x1ecc13c827b0f12))) (q (q (w 0xf9430e85cd061a 0x1eac4bd82c90866 0x9cc16787ad05b2 0xb4e09987bb0bde) (w 0xc743c0829b128d 0x12a40cd8ad1159a 0x1d7c40f89dd0a9a 0xaec39f874109c2)) (q (w 0x92c2f7843307ce 0xf741ab84488577 0x1d443ad86eb0e02 0x1e0420d89470fea) (w 0x10cc1f2829b0566 0x74c0f9430d8bde 0xabc3cd853902fa 0x2b443c0841b108e)))))))))) (q (q (q (q (q (w 0xc3418e81230286 0x1dbc12582bb0f66 0x97412f827b0f12 0x10cc1f285cd04f2) (w 0xb643d5897b0592 0x17bc13982cf0f5a 0x1ebc1a581330f76 0x147c3cd41f385a6)) (q (w 0x1ec191899501f2 0x27741b98a3f0246 0x1d7c38086a50566 0x1cfc3a487470f02) (w 0x103c20d8411082e 0x1edc266833f0bbe 0x1ebc0f9865f1632 0x1eac3d685ef05a6))) (q (q (w 0x17342ed897b0f76 0xb3c16483e50c3a 0x9cc16f82e105b2 0x92c18e407b8266) (w 0x1cfc37588288267 0x2b605683d883e7 0x97621086550c2d 0x11c212fc4011315)) (q (w 0xaee1f982738762 0x86e112821b0ce5 0xc62112c19d0ff1 0xae602482b90326) (w 0xb3e0a6813d00e5 0xb4e1c0837d06b1 0x21aa16fc17f1079 0x27dc24b42e182ee)))) (q (q (q (w 0x126404580d4861b 0xd2c222433f87a6 0x31402189ee86af 0x202c3db4373837e) (w 0xee41fb437d93a2 0x354112857506ea 0x14010801d0dee 0x1bc4e8880b1472)) (q (w 0x24a417889450296 0x16cc2fd8a84844b 0x177c39f875f0c46 0x284c525861a8703) (w 0xe043de43dd9252 0xdf43dc87b3109e 0x1394257831912fe 0x1e1a24ccaef138a))) (q (q (w 0x120441585b90c46 0x1cac3af8877103e 0x12a628c85830e52 0x1ecc25483e90fbd) (w 0xe641be87b9109e 0x35404f806912de 0x141c1ee849907c2 0x60c2a6857506ea)) (q (w 0x2bbc112800302ea 0x28e449482c905e2 0x5944e8880b12fe 0x271427284af0632) (w 0x27d44a2814b00de 0x60c4fa81be8307 0x13f20c1c19d13a2 0xfda112cac90802))))) (q (q (q (w 0xc662ed88990cbe 0xfdc32f843f0c6d 0x3240df81990936 0x176c30683190166) (w 0x13b418a831b0306 0x172452787de8633 0xb7c002437d814e 0xc6c064889105bf)) (q (w 0xc6618a826b0632 0xc640e480431301 0x9aa18cc3150636 0x79c3f643dd862a) (w 0x22743d0449988b6 0xdf424c87d90fc2 0x1d04375881b103e 0x142ef805f0e7e))) (q (w 0x194c2ce896f15fa 0x89427e80731326 0x6240cc8195095e 0x2cc06481bf0392) (w 0x31c1f0831907ba 0xa6c0c185c90bb6 0x17e1fd83150636 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16321753065004891730231300),(5,562205626884240126046530701210012839419945),(8,69826572460057),(9,2353017036080757964170407656497157),(10,972865490711134341),(11,9187509983536232071320),(12,1026932878649893001),(15,125357748953229),(22,8523808833),(24,812120101642945080629108482065),(27,22972247214594934089785348),(29,52292277364442094474666053),(35,8892235967669762031774),(37,100616656707716),(41,85838935588831610712334356),(44,1153058409375408224),(46,9371729704300905177206),(47,5213116592453173643911121238958201),(53,33854018603831619093774352),(59,314470926117855854011290730555),(60,99135754527523827993837585),(61,69827109330999),(62,12986944728738600517649),(63,1153060609002668220),(64,126940162754778232313184264),(67,124826276857169123925016614),(68,102815948365981),(77,1139536611417333862),(82,83572884013085),(86,12618104422856315559955),(93,779215655408902277),(94,140204444033049),(98,58337423097463289532391577),(99,8006756223334684565657),(102,65288709585687868767084677),(124,8117436689976502100125),(125,945881095376780154737839562781),(127,7748752016770491319457928920629279),(128,141304223744064),(129,869299743725199456),(130,945881095376874730880709836831),(131,12618104422856315625503),(133,2393564520197469328746881833213974),(139,103366643785891),(151,12282282143),(152,106389051208817216156344337),(153,8892199942722308874400),(155,6420228132309881241733),(158,88521357598816),(159,106113677910112),(162,88521223381088),(164,106113677893728),(166,88520954880096),(167,106113677860960),(168,106113677795424),(169,21103969186674342085033905772875726936),(171,8892393618947433750630),(173,15237474508084322050083),(175,4787228079226556281432398797979805),(179,17113292825),(180,107598678076773038303813667),(192,129757741424773),(193,869295344739098726),(195,869298094726373530),(200,402943173672859391269022351191967659212808),(201,1630311),(203,92919941062758),(205,96218610196582),(206,100616656707686),(208,100616522457190),(209,100617059360870),(210,783718705347731559),(211,819750800901554279),(221,32040260867454665727688722),(230,3925104036995127626244711270189104147380551696),(231,1052287420956796606389116428333),(234,7674714822310257369228),(235,1058441031329284259),(236,972881985667440797),(238,128654404575399),(240,15385134061507276718130),(243,4686017994055725359177),(244,14093884498194169970750),(246,104465886896230),(249,13909417042061898072086),(250,842268249416818790),(251,314473344153958019305449037860),(252,100067035111527),(253,520012608282722731225037562319684032339997),(256,14093884496544902397999),(257,130870278536229392593797158),(258,9445872482560438100137),(259,12886393000),(262,76773873933023404207931555),(263,8449581673792694198408),(264,12214804521),(269,1783461189855322142),(271,13577312601638340780073),(277,108203546837467422681276486),(282,136354744041577),(287,97318390276254),(291,71636418769958504596865160),(302,139101174464608),(303,7416352313939464454240),(305,127554489802854),(311,855784545655709849),(312,1031445275443667077),(313,77380144776890473952575584),(327,8117414164280642871429),(329,869298094726135952),(330,77075773301490041740353689),(331,1022593785491989468757877260361),(334,102266124640317),(335,102258943959069),(336,108205871442508969830916197),(337,14020088509751603191853),(340,94568469504061),(347,13134969048988400787492),(348,1031434827868741785),(349,9445818454209255964768),(353,10872889493),(358,12138502600934768312408),(359,95668317397088),(360,120959769190533),(361,99135939067030405934293062),(362,1783460091014864912),(363,136903694819430),(366,140754468773984),(367,129757741392034),(368,125907571646627),(369,19345137664825822487494672),(371,1697926886695116862),(372,106115691405456),(379,36574359997418665677619222),(387,125907840114851),(390,129757741613229),(409,13134550210374026240036),(410,132506722279625),(413,1135012671697289277),(414,15705350341),(415,594277717746996138682736648340),(420,3763460089245669244944),(422,13423403111),(423,77380144817418470874783913),(426,103916398542876),(427,1031434278112927846),(432,12886278265),(437,6752301060730723270792),(438,12987079838376688615449),(441,633883637537212164038018236569),(444,3542139693309100163076),(445,13134568226422339960868),(447,881448370804924729788667240525),(448,16991874570942369420592564020294683008649746956324),(449,10201538625),(451,128452353245149422426816524),(455,1153060608398893261),(457,1148557008569901229),(459,36724304899068945175001638352756875409),(462,314470926044028333224708390928),(464,108203325499060384929980486),(469,8892235963821471334553),(470,14020097521898996146236),(471,77380587593335931865243849),(472,132505178546272),(473,114912455172192),(474,77380144857964063338397841),(475,132505178087520),(476,1080978823225868385),(477,941364485729419361),(479,1080978823225409633),(482,9482775008693638643823),(486,995403830282887304),(495,108203214796076295335501894),(499,1693419988264460361),(505,14564270176),(506,16711884896),(507,14563876960),(511,77380144781389675533705385),(512,119310501748832),(513,136903761535072),(515,1117012018022514785),(518,72845750530553640209686624),(521,12885893161),(522,309519166034501308108228821040),(527,14832738400),(528,16980353120),(529,14832345184),(533,1135028615823720545),(536,63477776521382655778766344296101273688),(539,905316444572688532),(542,140202699120736),(543,14966571105),(545,9482770506746634436705),(546,1031433178601300070),(547,107598678076772488548261924),(550,106389051217826614904102941),(553,122610379333728),(554,122610379268192),(555,141302211256416),(556,122610378874976),(557,1612345298226061350),(558,121510599204960),(559,141302077005920),(560,121510598811744),(561,121510061940832),(562,141302076547168),(563,9445732885817342951520),(564,8191345279406278180960),(565,9445732885817342558304),(566,9445732885816805687392),(567,9445732883617782431840),(568,9445723876418527690848),(571,1720444884026351671),(577,111225344823623436009480237),(578,1085496168627871949),(579,1135043455740772417),(580,107598678076772488548032553),(581,63477776684811899490650628418270101592),(585,1085493417432424617),(586,125907571646597),(594,130857454583910),(595,130857454321766),(597,127556637737062),(598,130855172620390),(603,38387674926352966432956457),(618,132506789388390),(619,900789752046608481),(620,128108474212454),(621,128108473950310),(622,314474553374925539114781876260),(623,132506789159014),(624,132506788896870),(625,309520677413105224583591018556),(627,128106594902118),(628,1148557009912471781),(632,37782916796574630708518941),(634,38388006967746293205008432),(638,9150666052578913615975),(639,8855486619451510816871),(640,9150634524630863642727),(642,126941380505638513257439277),(645,131403183644839),(648,911162256478245238453284905005),(665,1153060608599924909),(667,13134824940947083403332),(670,788225053687054499),(674,16644571304),(675,16980484140),(682,111225344837137533896089645),(686,314473344264638476602558636070),(688,132507192090726),(691,140203907735654),(692,132507191599206),(694,140203773485158),(695,131407411535974),(696,140203772993638),(697,106389051217824415410790417),(699,1144045712696524903),(701,812120101421584147896101838865),(702,314474553190503132177084645425),(703,140204443181081),(704,1153060608667033787),(719,314473646680619381538012463166),(725,140754468831328),(729,37178933551661625973080100),(730,1044950023857815697),(731,886401642488316187993707397158),(733,309517654655852345188011106340),(735,11621998270470528188466),(750,1080933736470290505),(753,1153058409979510985),(757,140754468872288),(758,1121528812863496361),(760,1711436585059000412),(761,14020088509751603503195),(763,7969813187894178947217),(764,1148557009912176828),(770,2535603294400404433199147340464188),(771,1711436585126035516),(773,1044928030672035949),(775,9335047902930306203808),(780,869292046204280985),(787,1720444884026638398),(788,14020097521899197530172),(797,108203214796074094030086185),(800,141304358969440),(802,141304358903904),(804,141304358510688),(805,1720444882952609847),(806,972865490711093381),(808,141304224686176),(810,141304224292960),(811,140200283398310),(813,141303955857504),(814,141303418986592),(815,9482770506747171700833),(816,164716274055711363733189135976519390568480),(817,139654620700775),(818,9482770504547611181153),(819,136902150922352),(820,2804229396312455528452),(821,213862125879372),(822,1153027620029702297),(823,218255339962372),(824,15827837896629580013590),(825,217706389553168),(826,224853215133712),(827,14056963984600561680472),(828,213858098855952),(829,3547417),(832,178677753790540),(833,3252489),(834,3285257),(836,126035018195834416413818922),(837,215507366297616),(838,7416352317238737576038),(839,220455168622608),(840,1022575348745992497062811754541),(841,111225344864159682825560109),(842,3481929),(843,3252503),(845,14020088513050473963580),(846,3547421),(847,3481959),(848,15369576617),(850,3481969),(851,3350821),(853,1148554810352140457),(854,3350823),(855,3547433),(856,1085496715094859878),(857,3547437),(858,3514697),(860,3383611),(862,140202632265839),(863,1693422187489067105),(864,7969862727489610219665),(866,1044931881915957381),(867,8560320675133026279587),(868,107598678072269438676475945),(870,216061149134924),(871,3911115109379162546180),(872,14093884496544566927422),(874,19275996696640531701773554442528407620),(875,3449161),(876,3514711),(877,842273747243344016),(878,1148557006153941175),(879,855787295844180131),(880,217710416576588),(881,224307486343244),(882,10604470301),(884,77077913155327789037199462),(885,3383639),(887,3449175),(889,6715335505642343530632),(890,1031434826929086567),(891,62870636635070970534658181),(896,3514721),(897,106389641527148872540069905),(898,7241134702150326969739555914965093),(899,36574175471429483755839529),(900,3449189),(901,13171538285659834589244),(902,136900540309606),(903,13208413748962376884262),(905,3449191),(906,14020088509751938736173),(908,109961364316249),(909,104465886912675),(910,7121298999746791547040),(911,104465886863513),(912,12819243169),(913,7121285486199130292377),(914,108203214751036998446268454),(919,9187451440589568508040),(920,99136086636484344523857988),(923,15237560108917600305202),(925,15906676909),(926,12215083159),(929,3088753),(930,1080961228892078239),(934,564567156213797136540489695380),(935,111225344855152482161369129),(937,77380661164111403284799648),(938,1616857143318200342),(943,3383679),(944,99136086609449551411879961),(958,9445602263833748250784),(959,7121204404911619604625),(966,1031424931794329702),(967,7379454300749256532008),(968,37783101291044111051612196),(969,111225344864161882049978409),(970,14094393406051842842686),(972,1153027619761266845),(974,1085493417767968870),(977,797230050293841964),(978,1085493415888887910),(984,16644022389),(986,136905372475494),(993,1080973869852729385),(996,107599010176718108034105380),(997,126035128849273409461657641),(998,1139543211641512129),(1001,905311496300576904),(1003,1860043276859023382),(1005,16643973223),(1009,6752287546632903573640),(1010,140204712665245),(1013,891767706632912920),(1015,15705284704),(1017,8892235973167320187033),(1018,20771662187728113116767417761861697565),(1020,130853226463334),(1024,16643530807),(1025,1080989263015518311),(1026,16175112393),(1027,106389641527145573267013661),(1028,1071984266005733478),(1030,9335174025161087656089),(1031,1697925786243924028),(1032,14020088509751603200059),(1033,3911115109376611991556),(1034,140754468479020),(1035,37783433377474536360345636),(1037,3383655),(1038,17181909145),(1039,3416445),(1040,77380144655278988214919321),(1041,1724945184649363529),(1042,14020592917858611003452),(1043,16980484325),(1046,12215189569),(1047,14020088508101597437981),(1048,534852968530387177594783252633),(1049,1071982617677865062),(1050,129757741818020),(1051,3449209),(1052,2535603293493636245479785067151410),(1053,1026930674324283495),(1056,314473646385435442063478226985),(1057,2535603292889062664220725840674864),(1058,572019281996030025),(1060,16712007833),(1061,1148554809546645606),(1062,314472437090631400316495011872),(1063,15301812341),(1064,314474553079777633935764717608),(1065,3911115109377417396240),(1066,1540287703718494281),(1067,1044931881915932808),(1068,77380144857964063808299177),(1069,141295566651456),(1070,128106594435172),(1071,129757741654185),(1072,2778969922793991792745972505280560),(1073,129757943210185),(1074,8560158545546373832840),(1075,10805772439),(1076,127558718398628),(1078,136904567357641),(1079,16040960204),(1081,136903694819497),(1082,70126110045674207448203396),(1083,3416421),(1084,106115422937254),(1085,287236244995291529240704819241),(1086,111225344864159682825412653),(1087,869295345141858454),(1088,100616656674966),(1089,100616119697552),(1090,812122821726079750339444654148),(1091,855784545857069206),(1092,869295345141883030),(1093,1153061708312879287),(1094,139104932790465),(1095,13134626772667739963428),(1097,138548934582331),(1098,106389051208817216625811481),(1099,9445602263833278357649),(1101,14020088509750529458235),(1102,14020097521898190503981),(1103,65289373781070560779034777),(1104,140754468831325),(1105,9445602263834016743577),(1106,1148554810352140489),(1107,107599010140682713744089156),(1108,139104396091596),(1110,1085493415888887944),(1111,72845750530552538885849184),(1112,7010586999660775391376),(1113,106115422937238),(1114,16711753897),(1115,140200686117008),(1116,14056991010046750736446),(1117,16980517101),(1118,111225344864155832655814697),(1119,1031445275444060308),(1120,8560320671284265689221),(1121,9408924951217222000793),(1122,140200283398294),(1123,1720444884831969342),(1124,9445818439364976795808),(1125,779215655408902280),(1126,140200551866512),(1127,1148557009912299708),(1128,139102986404013),(1129,905319193217540233),(1130,846779546565206189),(1131,8523800641),(1132,11274739737),(1133,125907571646566),(1134,8560149534498828394632),(1135,869298094726373546),(1136,9445602263283522707552),(1137,7121222428107295973512),(1138,1076487866035806344),(1139,1153060607593291963),(1140,15637995689),(1141,111225344855152483302244369),(1142,13134626775416653520932),(1144,1153061705292832870),(1145,132504104607902),(1146,1044945627757355141),(1147,132503030800542),(1149,20771662187728113116753906963248128060),(1150,824254399589310608),(1151,1139543212245614785),(1152,127558718136453),(1153,125907571605606),(1154,4685968447862754517065),(1155,12215189529),(1156,8560320667435773526149),(1157,309521886523486867637536489532),(1158,9445602264932320223377),(1159,136905372770497),(1160,9334921798841735159961),(1162,2292179711696442697310855957446664),(1163,12483518615),(1164,131952670154801),(1165,104465886945443),(1166,1148557008100139191),(1167,106389641527147772021833753),(1168,139104932995241),(1169,77380587377135107976724633),(1170,70125077104573321095487640),(1171,2454463750953957205017653802631204),(1172,104465886945382),(1173,38388006967746290587639849),(1174,14966800539),(1175,77380144848955215286116521),(1176,13208440776058035019849),(1177,106114751766686),(1178,10872922261),(1179,945856314463810666059197759590),(1180,100616656674968),(1181,2535588436701712380475322606780464),(1182,2535603292889062655211325952065584),(1183,136905372475561),(1184,8892402610752518905958),(1185,104465886994601),(1186,869295343665283174),(1188,14020088509750864994333),(1189,136905372663977),(1190,869295344739164313),(1191,38387859407304501941174345),(1192,1693419987928916056),(1193,136904567357542),(1194,102816619552937),(1195,14093884498194169839678),(1196,12618104424505784598598),(1197,8560194570494699421841),(1198,8892235973168259735654),(1199,140754199847014),(1200,140204713123993),(1201,8560262142083443261509),(1202,9445818439365110866080),(1203,14093884494344469569567),(1204,111225344855152483302449200),(1205,900812295256481924),(1206,931038508405172700696701239332),(1207,62870636635070971071570060),(1208,1139543212245418086),(1209,140200551833744),(1210,106114751733918),(1211,106115691372688),(1212,104465885880343),(1213,16912425077),(1214,77380440014874242855534695),(1215,869297544702009446),(1216,855784545856987280),(1217,14020097521899197399100),(1218,4685950428514630352912),(1219,13872496542763753201752),(1220,2535603294400404433201347169058904),(1222,3137913),(1223,12214804505),(1224,136901479964774),(1225,9408924951217222058144),(1227,1031433177661751398),(1228,4686022494356213792838),(1229,136903694557286),(1230,14093884491596093177915),(1232,3023201),(1233,1148518521636069520),(1234,279803768724151307705702940697),(1235,94019519832167),(1236,1720444883153985595),(1237,139103590490214),(1238,100616656568422),(1239,9445602263833748283552),(1240,1139539913710731452),(1241,2576168112700828914875934930616368),(1242,14093884496544566927454),(1243,9445818439364976763033),(1244,14093884494345543311407),(1245,14094172729670101770343),(1247,140200686051494),(1248,1860051523196207126),(1249,105565599539261),(1251,1044943977483362406),(1252,1153061708514549982),(1253,14094316844858378993726),(1254,8892154895179149541478),(1255,136904834859080),(1257,106115556016156),(1258,34155954874789207199981615),(1259,77379369959587935748825184),(1260,107599010100150317097525289),(1261,2535603292889062664220725840838716),(1262,1720444884832075873),(1263,9445872508951804477649),(1264,100616253915238),(1265,7010609527556194762855),(1266,2576175539736601717350269737992240),(1267,58337681405933412934746269),(1268,2576168112700828914875934930878544),(1269,77680605177708426292412569),(1270,16644489241),(1272,9445881489757880426557),(1273,102262970523709),(1275,15369347237),(1276,140204713124056),(1277,2892105),(1278,314473646385435442063948390448),(1279,9445872482560438042777),(1281,140754468872380),(1282,16711688288),(1283,91267988447291),(1284,314473344264683520846176174139),(1285,16711491656),(1286,111225344864155832655675433),(1287,113643491687329514818117705),(1288,869295344739098761),(1290,77380144857966262831554729),(1291,1085497268340342886),(1292,139101174472748),(1293,129757741654118),(1294,1071984819788103782),(1295,9445872482555471437925),(1296,4686026979260921790480),(1297,1085473624947957913),(1299,72846340857886445178503264),(1300,106389641527148872540430368),(1301,314474553374993093110064971821),(1302,1139543212514050236),(1303,140204444229785),(1304,13208440776058035019846),(1305,2535603292888878138225496202870864),(1306,99136086636479396184662024),(1307,309521886228262383120697229360),(1309,106390084249006641569308697),(1310,111225861386506744732852297),(1312,1860043276858998806),(1313,140754200436965),(1314,14020088509751603519580),(1315,140754200338601),(1318,9408924973208125759665),(1320,2535600817613114921330769142325289),(1321,3911146645022182850576),(1322,35666890770370808720785478),(1323,869295344202227814),(1324,140204444418241),(1325,106115154362512),(1326,9408960980014241022112),(1327,6936876269129219419150090198302736),(1328,77380144857966264442298513),(1329,972883632921452694),(1330,136904567357609),(1331,140204444623017),(1332,136904566972569),(1333,113643491678320666228826185),(1334,972885832146034824),(1335,38388006967746293205008420),(1337,1153027620231053345),(1338,1860043277261799497),(1340,77380144848939819975647328),(1341,106114550341789),(1342,12886392857),(1343,972864940955304072),(1344,7969817686545936883848),(1345,17181909088),(1347,140203907358895),(1348,206716307021897),(1349,106393699936947527475265565),(1350,1616858794599161929),(1351,7121267468501817540761),(1352,1139543212715376833),(1354,5192893617573409675001220320796774),(1355,106390158035981287140098077),(1356,1711436585059000380),(1357,1031434827398979717),(1358,16644374553),(1359,16644374680),(1360,777463219196379063835288641562),(1361,132507191836774),(1362,8892199941622461702240),(1363,13221798050),(1364,72846340893919642727284832),(1365,9334921799391490941024),(1366,13909417055807807012958),(1367,106114550341728),(1368,1044928033423917201),(1369,77379369995594190497701984),(1370,32039338390617948640468996),(1371,132507057823948),(1372,37178306339836323537666070),(1374,869298639515525221),(1375,14056991003448674394150),(1376,1067482317055295675),(1377,13208440776058035019814),(1378,13134644792563942072356),(1379,1085496718383685796),(1380,8892199942721503436896),(1381,15301845109),(1383,4204017178881692529236712812309208149856223277),(1384,106114550341785),(1385,6936846558870618705393793005633552),(1386,15532703510497325809752),(1388,138550008324155),(1389,2393604140929220610521119094079558),(1390,140200014897321),(1391,8892199942722308800670),(1392,113643491687329514751041624),(1394,9445818464106941358256),(1397,1720444885033295934),(1399,2080887),(1400,15705284765),(1401,14020097521899532943420),(1403,138550947881021),(1404,138550008356925),(1405,11275280449),(1406,138553766912117),(1408,89070979195029),(1409,13872496543862459400233),(1411,13134644787066249257001),(1417,6235706646178032681105),(1419,115154648961847801219424344),(1420,1080973870255366241),(1422,12618144970098382479382),(1423,132506990715081)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456849,get4 s2456849 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456849 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32c4b7801b0009 0x7240ca82650b3a 0x4cc4bb8043037e 0x89602f80c70496) (w 0x1bdc1dc838d092d 0x32c00280230036 0x7240ca826509fa 0xc744bb8043037e)) (q (w 0xfec02f85db018e 0x260200dc2250306 0xfdc00d8249062e 0x99c06481be8037) (w 0x209416f402393d6 0x116c25087e90b5e 0x1f6c18e829b095e 0x25d40e485e1068e))) (q (q (w 0x27043a88ab90eaa 0x12bc2f087db068e 0x17e1f089750392 0x194c30682df09f9) (w 0x17843ee805f0ff6 0x3244ba81c9063a 0x65413580a70166 0x31c0c180230312)) (q (w 0xb0c3bf401b8036 0x6fc0ca802384ca 0x6c4bb83170086 0x28440df401b87f6) (w 0x23f4067405f93d6 0xb0a063cad10d82 0x66400d80c7032a 0x1d54387401b80be)))) (q (q (q (w 0x270439f85df0b5e 0xfa41a384bf0b92 0xc94540897480bf 0x31630c80c4818f) (w 0x2602064c433010d 0x3143be82490622 0x8c4bb42258036 0x8941b98325032a)) (q (w 0x1f4a00dc0c50036 0x100406940238092 0x13b43d940c58092 0x25dc13342258f6e) (w 0x6d600d81b50086 0x6d406588810585 0x1fa20dac88915a2 0x1ff40028a6f02ee))) (q (q (w 0x196c3fb829b0ff6 0x2b2418e86550c92 0x25d40b28183018e 0x6c06a80210166) (w 0x140bb84fc818f 0xb7c32d881c85bf 0x6c01083510306 0x11c40778396862f)) (q (w 0x2a9432e83b71196 0x31c13281c7062e 0x3540da80b312ea 0x9962f687b881df) (w 0x199c42287910ffd 0x207432788930f66 0x299400d81650306 0x25d452e83178f56))))) (q (q (q (q (w 0x21e404f81b50166 0x6c06a8849036e 0xb7c42b40ef81de 0x60c13280ef000a) (w 0x6d4059897506a2 0x3be00d80d50042 0x21e448d8b01062d 0x219413282df14ba)) (q (w 0x25dc03980c70332 0x60c06a802101de 0x2cc4ba83510036 0xff4508894d036a) (w 0x2b4406540c78f72 0x282c3dc40ef9112 0xf942ef40c7818e 0x53c1fb80d4836b))) (q (q (w 0x9940f387bc84cb 0x8442784fd1186 0x31c2ed801b02fe 0x89216fc1830f5e) (w 0x60c42281e70b86 0xe5c2384317818e 0x19744bb83b70633 0x5d40bb84fd1592)) (q (w 0x6f406385db0306 0x27c002814f0036 0x1ebc18b83f704ca 0x230c3de41bd85be) (w 0x176c00d817709fa 0x6f400280c70306 0xe2c1df41bd85be 0xb4413286c106d2)))) (q (q (q (w 0x64c012802107f6 0x11a43248440804b 0x53c54083cd08e2 0x21dc44787b285bf) (w 0x6c0b281b50e82 0x31c42781830b92 0x21dc3a081b4862f 0xd8c18b82de836b)) (q (w 0xfec27984af0652 0xda41d98a5a85bf 0xc5e0c1819307f6 0x1f1a0dac5c90369) (w 0x23b43f687e700ee 0x1f1c1f28a088637 0xe021b1c7ed0fce 0x1e9c2e4855307ca))) (q (q (w 0xc6c1b187b70a36 0x246c16482e5036a 0x6c0b2818302ea 0x26fc00280c7109e) (w 0xb7c1b48399062e 0x13cc0c9802507f6 0x12bc0db81bd09f2 0x215a012c1830036)) (q (w 0x23d4540800512ea 0x64c4328ad107f6 0xbbc13741b58306 0x5745478856836f) (w 0x17c3d7415d8036 0x2cc4ba81c70312 0x1401080ef014e 0x31c00d8183036a)))))) (q (q (q (q (q (w 0x1bda00dc02502ba 0xedc27e401d803a 0x6e508801a804b 0x654363812f11ed) (w 0x3be25f87ae818f 0x352042c0851345 0x142424b83cb0786 0x60e118836a82bb)) (q (w 0x5760ef808d02b9 0x6d620186410bcd 0x14642fa870b08fd 0x6f625884730b8a) (w 0x8c63c08b011625 0x9be021814d01a5 0x44441180230f5d 0x6c3d583051352))) (q (q (w 0x32a011c7bd0866 0xf405082f900ba 0x6540cc80050046 0xb4136819d0baa) (w 0x16bc50740238f7a 0x175438988370e1e 0x16f42dc828a80bb 0x16b42d8828a8223)) (q (w 0x1c3c40d873f141e 0x17435d85d50222 0x1ad401d835a8223 0x86c38b80350f36) (w 0x1a6434b870f0d0a 0x36400080b108f6 0x1b0c187811101ae 0xd1c077805f00ba)))) (q (q (q (w 0xfec1fe87af0f72 0x32c068808307c2 0x6a400280070142 0x62416480b904b2) (w 0x1d446287ab033a 0x25cc118812b0086 0x613681950046 0x1e06d80d710a5)) (q (w 0xee3c081370009 0xec14f88c50045 0x9b40cc81950002 0xd040bf80268003) (w 0x6000826a8047 0x29544d1807514a5 0x153c04f83d3081e 0x2b6c194832b0f02))) (q (q (w 0x2b2c28c86d509e2 0xe8c4b089d50f76 0x1edc23983e3068e 0x1ecc25787af0f7a) (w 0x22d401685d51296 0x1c341fe8a691092 0x1f8c00240278bb6 0xee05980430176)) (q (w 0x13f43cd819d1346 0x1ecc00085790906 0x12bc2ef87470d4a 0x1ee41f285cb109e) (w 0x1ba202ec7af004e 0x1ebc02e87b70fae 0x1cfc00080b3014e 0x172c42784af0bbe))))) (q (q (q (q (w 0x17601387b907ca 0x223c00281650529 0x23c1b483290672 0x20e1fd8049011a) (w 0xb243cd829d0cc1 0x246c3f1812b0cae 0x27c0028781032a 0x268c04184370c9a)) (q (w 0xfec27c84e70f6e 0x1d0443b805d0092 0x2cc25788e90bbe 0x213c1f285cb0002) (w 0x1763d980270f72 0xdbc00281950b69 0x20e02183fb11ea 0x1e6c12684830f6d))) (q (q (w 0x116c0c4803b038e 0x206c35280830f5e 0x12cc2ef873f0e8e 0xf942e580010326) (w 0x1ecc01387b9109e 0x98c349408d8086 0x254426187470d4a 0x1ba401d87b70f36)) (q (w 0x4059808d033a 0x1ecc01387b907ca 0x1fe202ec9a300ba 0x8fc3db879b03ee) (w 0x71c0b2821711ee 0x23e0cc88e5038a 0x1ebc00281e7138d 0x23c024803d0696)))) (q (q (q (w 0x2ee25782f68163 0x405980a70162 0x1ee442783e50b96 0x1ef421987b3004e) (w 0x29c05d40b180ba 0x213c1f285cb0002 0x1ef421980270f72 0xd140f940bb80ba)) (q (w 0x27343db84ab12a2 0x10c05d808d033a 0x1743de80b100e6 0x405980a70f66) (w 0x17601387b907ca 0x23dc06388c10009 0x5dc55889a2811b 0x1401e89088163))) (q (q (w 0x23458c87bd0162 0x6fa058c34b088a 0x2840bf8023010a 0xec0ae4085807a) (w 0x195c14a81630086 0x140bb8add1346 0x13b458c87bd010a 0x111402f81890162)) (q (w 0x17415c834b0f5e 0x29c05980270f72 0x29b424b40018002 0xec0ef850907ee) (w 0x195c0b18043029a 0x22040bb8add1346 0x12c00087bd000a 0x1242008aa8804f))))))) (q (q (q (q (q (q (w 0x89406380048077 0x221a02ec47d0f6e 0x1c4c00287651376 0x261c2d685af0456) (w 0xfa41a382970e7e 0x26b40c9805d0fd6 0xb423e80b90352 0x1d54115405d804e)) (q (w 0xa5c39f89870b5e 0x1ebc22283e9068e 0x235c01682b90696 0x9e02e80a7004e) (w 0x9c3db82250119 0x9e23e805d0166 0x5341bb853100cd 0x8c41a841f0846))) (q (q (w 0xfdc050827101aa 0x4013803d02fe 0x6fc39089808047 0x3540a680730332) (w 0x9e00083f714fe 0x1c24476856f0ff1 0x14943dc86090eae 0xddc40e85f50f62)) (q (w 0x107c23287ab0f76 0xaa44aa840f0842 0x2a9c0bd83d30f36 0x1ecc001802702ca) (w 0x1cc0cc81450046 0xfdc53f80d5029a 0x21443db40038002 0x28ac3d784f909ce)))) (q (q (q (w 0x1eda013c02d0352 0x17ec516888f0e0a 0x1eac16281650ff2 0x26044aa820d042a) (w 0x1eec21083d30652 0xb4047884f004e 0x1e6c1548aef0f7a 0xc00287e31346)) (q (w 0x5140a680730332 0x1ecc00d8a7f01aa 0xe00083f70046 0xd0c16283910c35) (w 0x6c21083d312aa 0x17601e804907ee 0xaa402e8a2b0f75 0x1ebc01187b30002))) (q (q (w 0x1ef40168aef0092 0x1763cd800315ba 0x7c07a8955122d 0x51421180cf07a6) (w 0x14f202fc04907ee 0x174002819902ea 0xf4000802300be 0x4f4067405d8006)) (q (w 0x10c02e80730166 0xe00083f70006 0xcac0c786ad0dc5 0x12741ad855b0ab2) (w 0x10e440d86b50e4a 0xf9c4a7873f0e92 0xd1c016884f07d2 0x2bbc3de8473096a))))) (q (q (q (q (w 0x30c3d789a313c2 0x6a401480490086 0x55401187b304b2 0x17600180a1000a) (w 0xfdc137888301a5 0x1da02fc05d0002 0x11a428787b70732 0xb24220861b145a)) (q (w 0x25544c087ab058a 0x12bc06083f70036 0x23c01387bb0842 0x2bbc3de8073005a) (w 0x1e6c04f82a91346 0x1402f80b30fc6 0x1ecc02e80030142 0x1fe2013c0010046))) (q (q (w 0x1cc01381ed042a 0xc0508005032a 0xada013c05f0166 0x139c346837102ca) (w 0x20dc1f387af0766 0x1a4c395872d10ee 0x15342e584c30a36 0x27343fc87b90f6e)) (q (w 0xfdc01187b31322 0x1f8c3cd81950002 0x284002805f0166 0x19e013805d0006) (w 0x1edc1f48acf130d 0x20c10b824d0f5e 0x6543d98001038e 0x17c05987e30f36)))) (q (q (q (w 0x17400180a1000a 0x213c0338193004e 0x6d43de40778046 0x92041c02d0f72) (w 0x18ac22040258766 0x2161cb831908d2 0x18ac39685110f79 0x11fc23484710e12)) (q (w 0x146c1b48329079a 0x21412687b709fa 0x11cc0c9879b07ee 0x943d984b3109e) (w 0x20c03b891b0bb6 0x3043f1802700ce 0x1402e805f0166 0x400180a1013e))) (q (q (w 0x3b423840018046 0x10c04980d50632 0xd2c2564003829a 0x9627c803a8047) (w 0xbbc4bb897512b5 0x6742738929004f 0x117c23083248077 0x17e55f83ac80bb)) (q (w 0xc92033c86704d5 0x20e203bc65d155e 0x20e2df828b0816 0x1d5c35987090015) (w 0x17141d687510eba 0xf7c429400b854a 0x1d44116881b0442 0x10fa042c6071276)))))) (q (q (q (q (q (w 0x29342f2408d823e 0x27f2047c65b1326 0x6ea058c5ef0afa 0x62c39b83db012a) (w 0x11fc1a98582812b 0x2ee23985531462 0x55a060c81b0541 0x197453c40c38696)) (q (w 0x35e0a782ba818f 0x9a033c0670649 0x2222013c19d09ce 0x1c603b8071016a) (w 0x237c53d820b10f1 0xc7c09f88f2816b 0x24a06cc65d0642 0x18c206dc14b049e))) (q (q (w 0xcfc238408d811a 0x180429186e281db 0x15b431b40f58be2 0x4ae20383d28223) (w 0x15e43d184f90b45 0x4f620d8894826f 0x4fe200814f01a9 0x10fa0aac6191245)) (q (w 0x576317863105ea 0x1dea0bac3a70b15 0x1ea20bbc3ef07da 0x5fe00d817b80f6) (w 0x2d605a82e513cd 0x1eb20c5c2c90c1d 0x5ec080418f911a 0x6564f6876e8203)))) (q (q (q (w 0x8a0ccc22911d5 0xa5a0e2c1a11282 0x25ac06841df87d2 0x29841dd40d1819e) (w 0x158c04689c883db 0x1144204844e811b 0x7de340833083e7 0x2d418e810d01bd)) (q (w 0x2d611e82e5030e 0x1cfc3de80c90f6d 0x200c42783e50bbe 0x25fc33186531556) (w 0x81432787b90dba 0x32617282690312 0x217c3de86531631 0x32405a81dd0a5e))) (q (q (w 0xb944bf88df04d2 0x2d655586dd040a 0x178a064c6dd0f79 0x6ac56140df8cb2) (w 0x1d9c43b869f158a 0x154c4fe89dd0ec6 0x190c32d87bd0bde 0x179c44687bb0a32)) (q (w 0x13ec27787890f66 0x1edc3d785e9139e 0x6ae0ec8780821b 0x7320eec5f906ed) (w 0x43203ec07d0402 0x234a06fc7af01be 0x12086c005033e 0x2263c08089019a))))) (q (q (q (q (w 0x1ebc06f8873040d 0x2cc01f810c819b 0x1ebc134826b0e5e 0xc0c469872e821b) (w 0xca41cc810d0602 0x9f40de893d0ede 0x24643d589c30bea 0x3344398789097a)) (q (w 0x22943db85190b8a 0x179c31c87bb0f5e 0x37c3d6802d0f7a 0x1f2c1aa42058bb6) (w 0x162c49d872b0836 0x82e14d85190b8a 0x43419483c50829 0x278c059820b0732))) (q (q (w 0x1edc25e8919118a 0x1ebc4398789114a 0x179c31c87bb0c82 0x33410282fb08e6) (w 0x37c3d6802d0f7a 0x9f43b740cd8bb6 0x1ebc4398789019a 0x1eca066c0df0f5a)) (q (w 0x3363d780cd10da 0x37e3c081d915f1 0xb5a086c9350f01 0x222066c7af019a) (w 0xab457c88cd05fe 0xb43de85ff13e6 0x10d404240898bb6 0x27c1e9840f14aa)))) (q (q (q (w 0x1b543c083290656 0xf8c1a384f109c6 0x20b44cd84730bae 0x14642f386410746) (w 0x1ef43d480cd098a 0x81a042c5db005a 0x22404287b70d56 0x176c185802d0f7a)) (q (w 0x332042cacb0f66 0x27c3c040898bba 0x204c0b7837a83b3 0x15440b480ad0376) (w 0x21dc36c84170822 0x1d8c3b48a3313d2 0x1e2446383e30866 0x14641d180891336))) (q (q (w 0x1edc2e985ef098a 0x190c32d86590f7a 0x2b2c04287ad0bce 0xb243d487b3019a) (w 0x2b601687bc810b 0x1eec2ed863910b6 0x176c016818e82df 0x63c4fc87bc831f)) (q (w 0x1eb2042c0850f76 0x196431f80ad815a 0x1d341e9418f8bb6 0x50c531809f0e7a) (w 0x28cc207841b0f02 0x110c2f783e30866 0x2b2c2ff83510f7a 0x63c3db83a30a32)))))))) (q (q (q (q (q (q (q (w 0x3343d985e702de 0xd1c35e8ada8377 0x81c4cd84730bae 0x146426280850f52) (w 0x5bc0c787b70746 0x6ec32180cd0f66 0xab406f42058bce 0x7641e940df8bfe)) (q (w 0x181c105c40f0836 0x207c453832901be 0x113206fc51910ee 0x120c3cd81ab0836) (w 0xe8c06f86fb0e56 0x266c23980cd0f6e 0x5640b940df8f66 0x1b8c35c86a70512))) (q (q (w 0x20c2a782270ea2 0x180c40b832d0656 0x94c16589db146e 0x1eac57b85f5037a) (w 0x266c23985d701be 0x81421682070352 0xe8c0dd86430f5a 0x2b2c2ff80850f52)) (q (w 0x63c3db8519098a 0x1ecc06685e702de 0x196c32080ac8107 0x176c2f38083010b) (w 0x196c0da80ac8107 0x68400240ad8bb6 0x35425689450072 0x15343c08143013e)))) (q (q (q (w 0x10cc51989e90836 0x2241a58aef07c6 0xd443de84430bde 0x14642ff85e9095e) (w 0x63c3db80ad0746 0xe606685e702de 0xf4c06a832910c1 0x1124227840f0246)) (q (w 0xbec4f940898746 0x103c578893b0222 0x1b6c4f940df87a6 0x16e406a8a370282) (w 0x2454453879b0052 0x10b406f832910f6 0x13c43c0809f0112 0x1ccc1f188770e02))) (q (q (w 0x13fc48c89690e56 0x190c3d680010f12 0x146405683a30072 0x63c2578acb0f6e) (w 0x20c2f385e902de 0xe63d980cd06a2 0x17fc185857f0885 0x1eda041c16f031e)) (q (w 0x1ef40c780898022 0x1dbc04187ad0c86 0x443de40838072 0x176c0418084815b) (w 0x216158879a8107 0x1f32046c08d06ed 0x1eb404680df884a 0x2363dd816f02ce))))) (q (q (q (q (w 0x11f4088c3fd0071 0x50427487b28283 0xfe406641418f76 0x9143cd41598f5e) (w 0x5ce13b87a882df 0x23620d5c3f90f5d 0xff43b741b5927e 0xff40b3876e8377)) (q (w 0xbc40da87a8837b 0x1dba0dac1bd0f5a 0x1eb42bc81b50cce 0x25243d541b5837a) (w 0x207c583879b0562 0x29ec388878110ee 0x222c2a6856b093a 0x1ea45268325063e))) (q (q (w 0x1e2413b85d5068e 0x1dbc2f28a6707ea 0x11cc56581b507fa 0x1ecc1fc87af096a) (w 0x1eb43da863f1486 0x23c3d441b5837a 0x1e240468aaf04ee 0x504490876f150e)) (q (w 0x6f43d681b50f76 0x23431f85e6811b 0x23e0b387ac811b 0x5ca0a0c54d02b9) (w 0x1edc506854d1116 0x59e0478643011a 0x1cb436b83470ec1 0x212c04687b702ce)))) (q (q (q (w 0x190c4f84173811e 0x3e43a941b5811e 0x17d4207879b0f56 0x6d434d86070f96) (w 0x146409e878114f6 0x1ecc47887330e02 0x2343db84d10746 0xf840b9872b103e)) (q (w 0x10fa07cc08f0c86 0xbc448e8267023a 0x5b40d989070312 0x6a446782bf0f36) (w 0x15b41bb41b38066 0x1eec0d9842502ba 0x190c39a86af01f2 0x2343db84d1011e))) (q (q (w 0x161a07cc1730f66 0x5063218a1f0282 0x1eea0aec51912d1 0x28d20a0c15d0282) (w 0x59c39680f90dae 0x1edc1d183e10066 0xcac56940f9811a 0x22141ef849d03fe)) (q (w 0xd1c2ea845b005e 0x1bac40d86d7146a 0x12c41d187290e5a 0x257c239808d0f6e) (w 0x23c3218a470f66 0x257c3d984b10282 0x190c07c8789148e 0x2343db83a307c2)))))) (q (q (q (q (q (w 0x2ac33840f9811e 0x190c44541418baa 0x190c05e897c82bb 0x23423e808f06a2) (w 0x257c0ae8906817b 0x57605e808f0c86 0x57c03082470a91 0x1d4c45b82f500a2)) (q (w 0x2bc453d8323051e 0x160a028c7e5057a 0x57e28c813d1342 0x57c3dd82bf03b9) (w 0x15c42b680510f02 0x88c3cd815d0a9a 0x131405e895f0f12 0xf8432180b908fa))) (q (q (w 0x2343db83a306a2 0x14607c8217011e 0x106c4d283471095 0x1e6c1c987bb024e) (w 0x190c52387890446 0x1443d9808f01f2 0x241a05ec08d0f6e 0x1e24111879b0f32)) (q (w 0x1edc02887b3148e 0x2f43c080f9011a 0xfd40d5808f0c86 0x14452c808e80a3) (w 0x144517876e80a3 0x18ec2bd868a811f 0x101406640bd8d9a 0x1440dd40cd8f5e)))) (q (q (q (w 0xf7c05e40f98bce 0x1ca4396881b0dae 0x27ec2bd40bd8976 0x87c2a78a530262) (w 0x12ec1d180bd117a 0x10bc21a85d5068e 0xff44a98038817b 0x576028876f0263)) (q (w 0xd6439d83290619 0x181c3968af90dae 0x23c3d6851d12d2 0x19041d186390f76) (w 0x2343db80cd01f2 0x1443b783fd0072 0x1bfc2248347017a 0xe8c04787ad0eb2))) (q (q (w 0x1edc25d80f90c82 0x29943c480cd011a 0x1443b783fd0072 0x23405e87b682bf) (w 0x3e4320808f0f5a 0xe45328789019a 0x2954028876f07fa 0x57c35289690a3a)) (q (w 0x19041d186390f76 0x2343db84bb01f2 0x1443b780cd068e 0x29c06840bd8baa) (w 0xd6436986eb07b6 0x1e0404f83d30652 0xd44207841b04e2 0x19041d186390f76))))) (q (q (q (q (w 0x2343db84bb01f2 0xd1c1fe803914ca 0x1754028876f019a 0x246405e409f82ba) (w 0xe40ae8a65013e 0x1443b7808d07fa 0x3341f1808f0f5a 0x3e432080510ede)) (q (w 0x1464a980828073 0x1dba041c0390159 0x142046c083103a 0x20c3b7808d07fa) (w 0xd4401c87bd1632 0x1eb4502857902b2 0x176c01c87bd005a 0x14448787b680a3))) (q (q (w 0xe43de802d0f5a 0x63c2f240838bb6 0x442046c0510f6e 0x22ec3dd408f8106) (w 0x143c0d684470b8a 0x1bb443b818f0b4a 0xfbc34a835d0732 0x12d424e854d0066)) (q (w 0x116c2e7834708e6 0x20c3d986f10d3e 0x1edc04684f70f12 0x564047876f00a2) (w 0x23ca019c0390f7a 0x116c0c48033025e 0x20c3d986f10d3e 0x13dc3c482770f52)))) (q (q (q (w 0xb43d6876f011a 0x1edc2ed80390f7a 0x2154047815900a2 0xfbc01c87bd0866) (w 0x2a0c047876f02b2 0x1ed402887b7031e 0xb43d680510f6e 0xce2ed80390f7a)) (q (w 0x1ee201cc2b504b9 0x17ca028c03307d6 0x1cfc3af84110862 0x1d243808741103e) (w 0x1ecc26487ae8107 0x1ecc42e8862811b 0x23e28785250a3e 0x1eb204fc19306cd))) (q (q (w 0x41a056c0331002 0xac43d540bd886a 0x133450740cd8f36 0x3e43a1896881f3) (w 0x2c5c44e4107899a 0x11e428241118b8e 0x56628f8584825f 0x22c0aec857034d)) (q (w 0x1be1dd85b500de 0x2c2045c5a715ca 0x5f43cd40b18a32 0x52e0a585f682bf) (w 0x1eb20b3c1790f35 0xcf44b8402d805a 0x5e63ce879a82e7 0x28820bec3e108d5))))))) (q (q (q (q (q (q (w 0x189c310818d017a 0x1bac3af8433010e 0x12f42a983a9073e 0x1a3c3518134810f) (w 0x63e55685de826b 0x9d457d80010f51 0x17aa0d3c0330f72 0x69c3b741ab8ca2)) (q (w 0x69e01987b90502 0x6ce3dd81ab0f6d 0x160a0dac5c90741 0x1f2a0ddc58b03fa) (w 0x14e43cd41bd855e 0x111446d834a83bb 0x64c1f2840c83fb 0x11fc19483e10e32))) (q (q (w 0x289a102c7570e12 0x5d2106c3b109be 0x25dc18f41758452 0x2d615a80b48437) (w 0x12e421985fb02a5 0x87e28d874e82a7 0x150c2c282230f35 0x2c7c3d742218a1e)) (q (w 0xcdc39d8496844b 0x8ae32a82dc844f 0x1e6a028c0510edd 0x5544ff41f183e2) (w 0x74e0e9879a82ab 0x11bc235838b0779 0xb540858672845b 0x8c617289e28217)))) (q (q (q (w 0x1e6a11fc2430f35 0x7ac3cd42418482 0x90e29f879a83d7 0xb1a122c52d0f35) (w 0x78c0c2424783c6 0x196032879a830b 0x9420edc1e303b5 0x8f43cd424d83c6)) (q (w 0x18e031879a847b 0x1e6a128c1e30a95 0x7bc3cd42638a62 0x1a60f1806883df) (w 0x1e6a119c2330f35 0x1843cd41d183a2 0x9be0f1887480c3 0x1e6a138c8ad0f35))) (q (q (w 0x23543cd427591c6 0x9f6391879a84ef 0x1e6a144c9330f35 0x27dc3cd428b8e3a) (w 0xa564d7879a851f 0x1e6a14bc3070f35 0x1cec3cd429d8dbe 0xa863d2879a853f)) (q (w 0x142a04dc09b0f35 0x124c3cd42a983c6 0xac60f1833a855b 0x1e6a15bc34f0f35) (w 0x23443cd41d783ae 0xaee488879a8573 0x1e6a15ec5330f35 0x45c3cd41f583ea))))) (q (q (q (q (w 0xafe336879a822f 0x1e6a162c1e30e89 0x23843cd41818302 0xb2e0f18ad8858f) (w 0xa0c1c1830f35 0x89c3cd400383c6 0x89e2768ac683c7 0x23220aec15d038d)) (q (w 0x1da0e3c2e902a2 0xb5612584ed124a 0x35a16bca5704f9 0x53c13e40d78cba) (w 0x27642928a4485bf 0x26e217bc81f10ee 0x5ac33442f98b8e 0x5ae240847f02e2))) (q (q (w 0x149425986770545 0x283a17fc5c90b82 0x132c52843058992 0x19740e380d8860f) (w 0x71e32a85aa81b3 0x2042186ca1904b9 0xa9c44d430f854e 0xc662688968862f)) (q (w 0x9ca0a4c1490f01 0x2b42106c3f3041a 0xf8c398427384ee 0x88c28f831884ef) (w 0x67c0e881628633 0x746211878082c7 0xc9a0e1c2130385 0x7ea18dc23d1432)))) (q (q (q (w 0x1bbc35286f90eca 0x1e02196c6f10dd6 0x23cc5644145828a 0x1c5426686768663) (w 0x2b43d443398b82 0x8de11b831c815b 0x29ca19dc0330f71 0x53c193433f842e)) (q (w 0x954009866e8687 0x168a009c5bd04ae 0x2e438c42558ad2 0xd16326894484af) (w 0xa3c481434f94ae 0x83632e820c86a7 0x25dc18883b70b51 0xd6628b869086ab))) (q (q (w 0x536022814d01a9 0x53207ec0fd0f01 0x7b42d0414d8802 0x92c32e834283db) (w 0xd6e32287bc8687 0x12121b1c11d01a5 0x15455a436786ea 0x143202ac0e901d6)) (q (w 0x2a3449840e98a5e 0xcc11a40eb8b8e 0xdae2958a16846b 0x2492046c08d0675) (w 0x90415b43718036 0x31e12580c6856f 0x73a0b1c16702c5 0x2401b41cf8a26)))))) (q (q (q (q (q (w 0xdce2e58b1c806f 0xc1210fc4c7043d 0x17f41ac43058b86 0xdee2e485b686b3) (w 0xcea1bec4e11529 0x170408841018202 0x41e2e081068223 0xb521c0c4cf0f25)) (q (w 0xc541aa42d58036 0xe2e2e087f486ab 0x1c121c8c5c10c09 0x170c47d43938b96) (w 0x3d62e280f4872f 0x2c20a9c5cf02a5 0x171c0c740b18b8a 0xe7e1f4894e831f))) (q (q (w 0x1572043c5cf010d 0x176408543a187d2 0xe9e31e87bc8217 0x1ef21d4c6470f79) (w 0x18b43de42fb85f6 0xeee2b387bc875b 0x1ef21dfc5630f79 0xbc43de43c38ad6)) (q (w 0xbae17587bc85e3 0x1ef21e2c5710f79 0xc043de43038606 0xbce17987bc8603) (w 0x1ef217ac2f50f79 0x15b43de42fd85fa 0xf3632087bc8797 0x1ef21eec6490f79)))) (q (q (q (w 0x18d43de43e3887a 0xfae31887bc87cf 0x1ef21f7c6330f79 0x18dc3de43f58c5e) (w 0x100e30e844087fb 0x15da202c61d0ae9 0x187418444078c3a 0x102630e865e8613)) (q (w 0x1e02205c61d0cc9 0x109c3c040dd81ba 0x1960328780881b 0x1e02160c2c10f01) (w 0x10a43c042b38566 0x50e0a18780882b 0x1e020a3c1470f01 0x2743c040a38146))) (q (q (w 0x18e0318780813b 0x1e02078c0f10f01 0x4e43c0406180c2 0x3de07b87808273) (w 0x382079c0f30f01 0x39403440e181ca 0x91e072824680d3 0x1ca072c0e50855)) (q (w 0xf0c1f544238786 0xfc04e80d4884f 0x10a62a683e6813b 0x185a215c54d07d5) (w 0x49c20a442f882a 0x153421683f48863 0x10f617d83fc886b 0xf4e0ec81d107a5))))) (q (q (q (q (w 0x3f2220c2fb07d5 0x3f2221c40f03b2 0x213c570444580c2 0x222223c33b0f66) (w 0xcec2e3844711fe 0xed626f83b48113 0x3ca226c43f0355 0x50c19340e381c6)) (q (w 0x10ba230c24b01e7 0x15840f6442f8582 0x5cc29a84d5071e 0xb2449441738356) (w 0x153423b86230f52 0x17ec270824b0b46 0x8042b9806a871f 0x1cfc3af83ed031e))) (q (q (w 0x171c50787490e02 0x15c195838680d7 0x1aa02bc5270832 0xe3c3c486c90866) (w 0x1d7c43b88bb12ce 0x17ec507873f0e82 0x1ebc04687b3109e 0xad450c82c10f56)) (q (w 0x171c32981730af2 0x194c50181ab0676 0x5ce3298a0280d7 0x15841b58161094d) (w 0x1ac21284df06ee 0x76c1b5837682c3 0x5cc50c82b502c2 0x8ec12a4161884a)))) (q (q (q (w 0x137c329861102c2 0x2a440b0c17300d6 0x76c29d8aa283b7 0x806108878883b7) (w 0x76c1d788a90c25 0x194c03584df02c2 0xbd422683f480d7 0x194c03583bb07d6)) (q (w 0x5860198a9c80d7 0x1dba0edc2f107d5 0xbc41f7425582c2 0xedc20385a68657) (w 0xbb64bb82ed0622 0x170417b87411605 0xd8419d42f78996 0x171c2f783908623))) (q (q (w 0xedc201846e86d7 0x53c178897705de 0x46423743878cba 0xcc4123859b0532) (w 0xe1c12285091592 0x26dc0e883f706ee 0xc4432e814f0402 0xe540d582550676)) (q (w 0xc460d387ac8233 0x6121c7c1190036 0x1cc47b8939003a 0xc04181845508b2) (w 0x141c12283eb07ea 0xd6c1c781190a52 0x1f4415784dc803b 0x91400e83830faa))))))))) (q (q (q (q (q (q (q (q (w 0x7441bb85290d62 0xcc3dc83950356 0x760b2838f0232 0x1eca0c2c1ab0f75) (w 0x2bcc3ab870911da 0x1ac4287840f030a 0x74552829b0a52 0x46401987b902ca)) (q (w 0xb54231809e830b 0x1974176805d064a 0x1e342768aa50496 0x6ac0c28251091a) (w 0x2a940f5824b072a 0xf9a02ec119003a 0xc9403b84590786 0x92c02e807785e2))) (q (q (w 0x7608c801d0cba 0x1c202ec65d00ed 0xdac3dd40718496 0xcc3dc81c1095e) (w 0x12fc1b540778496 0x3c412381ee813f 0x1da078c24b0dee 0x17414d840f0096)) (q (w 0x6ac17280f10496 0xedc32e846f07c2 0x74038831312ee 0x1de08c8aa5071e) (w 0x3c6270819d0381 0x1da0c2c8b915e5 0x17403882ef0806 0x1761c781190496)))) (q (q (q (w 0x177a038c4870fa9 0xe7c17d4077901e 0xaac15887cf1582 0x143c20780770536) (w 0x7be2e4839506ee 0x7ba155c5ef1311 0x13e40f7c719085a 0x9143588071095e)) (q (w 0x1741bb852915fa 0x1ee40d58395071e 0x7ba158c1190066 0x64c0dc836f1076) (w 0x23dc08f811d04ce 0x91457e82b10b4e 0xddc29486b10a0e 0xe5422b845508a6))) (q (q (w 0x17403881190f72 0x6e601981ab071e 0x7be2e082ab06b5 0xfd4155c5c10555) (w 0xa043e841ef83de 0xd6c1fa42b18eee 0x17bc10286008603 0x143c28381ef0602)) (q (w 0x17240d580710b82 0x11cc01987b90966 0xe5420782b106ee 0x1ee40dc838f00ba) (w 0xe5455b81190066 0x1634419825080bb 0x17435880f10482 0x4641ca81ab003a))))) (q (q (q (q (w 0x17612381d0803b 0x1c653e83f70edd 0x314069834b06f9 0xb3c038846f023a) (w 0x8e447b8a7d0ede 0x1c627085a70496 0xf406a80210391 0x202453e876f000a)) (q (w 0x46c00a81948043 0x14362819b00e6 0x11744048021064a 0x1c42cd8463076e) (w 0x464270801d0066 0x117c2328020802b 0x138400a865d0b32 0x22ba00ac01d0232))) (q (q (w 0x1004024825f07a2 0xec432e88588043 0x74056403d89f2 0xedc174805c80e3) (w 0x92c1a18ac90b4e 0x9140d580710cba 0x6143dd405d8232 0x1cc17985cf0676)) (q (w 0x11bc001842d023e 0x1ca038c2c9029e 0x1c2069c2f505e6 0xd0c564829b07ee) (w 0x46420781ab015a 0x164c2cb8595003a 0x65400a824500ba 0xe541bb8033003a)))) (q (q (q (w 0x57402180d2802b 0x5200ec215080e 0x1da00ac39510de 0xedc001405d855e) (w 0xe564824705d2 0x3f2038c1b70661 0xc7200fc3d3003e 0x74c14841198566)) (q (w 0xbc41ee83248237 0xeec1d483ea823b 0xc941e2824c830b 0xc920cdc18507d6) (w 0xfaa0dcc24f0752 0xe6c02b41d3877e 0x7be069818480af 0x6dc102c2830edd))) (q (q (w 0x163c074833c8473 0x269c0d284970922 0x6a4479823b0472 0x14d411240e98a6a) (w 0x89632982bc834b 0x1ebc1f685c91099 0x208c0c586248473 0x8e4091843301d2)) (q (w 0x1ebc2e4840f0bf6 0x3a603582790f52 0x1ea407482f103a5 0x194c2c087ab04f2) (w 0x3942958b1f0826 0x76c10840e986ea 0x3942098653077e 0x3c367418b86ea)))))) (q (q (q (q (q (w 0x80a02aca9700aa 0x63416d855b0432 0x15409481cd0396 0x3ec244888f0a4e) (w 0x56c34e88770e02 0x1d043a486b90ebe 0x1724223873f0e96 0x1563d9816d109e)) (q (w 0x103c281835107ca 0x185414d82250af2 0x16043d5818b01d2 0x104c035852b0ca6) (w 0x241207dc37501ca 0x1ebc28081ed0a9a 0x13040c580e901f6 0x104c295865300d6))) (q (q (w 0xdd407281a90bb6 0x1c0407f807c81cb 0x1f639f875f0e92 0xc944ba83e307dd) (w 0xcec1f487ea81d3 0x3fe37a878881f7 0x17241f282e7088d 0x96c0f041298676)) (q (w 0x6c34f87a91586 0x1e543d687630ece 0x4a401287b7034e 0x3fc3d9884f08e6) (w 0x64c19d85c90f12 0x2af412e87ba81ff 0x6b40d78841158a 0x1a7c0da8ac307aa)))) (q (q (q (w 0xe4c20987950ece 0x213c3d987b70aa6 0x1eaa0adc33b0252 0xb7c20781d1062e) (w 0x2c1c209820101ae 0xcec3b18877103e 0x62e0d587bb0352 0x6360a7865d08dd)) (q (w 0x62c312842d0826 0xfa43d7815b0762 0x213c3d985c907c2 0x3d20adc1290676) (w 0x261433a852306fe 0xcea07ac43b0872 0x35c12a41b584fe 0x19740b785a5002a))) (q (q (w 0x6a41d881b50f5a 0x1ecc3a08877160e 0x1cfc3af81e90a9a 0x17240d587bb088e) (w 0x25403c41b58676 0x6d43d7834708b6 0x15642ad843901ea 0x207c35a81e90c4a)) (q (w 0x1bac40d875f10ee 0x111c39f87410e92 0x167c3db81ab0f76 0xcec42784c10b92) (w 0x1e63d984730252 0x1e603c815b00a1 0x25614f81810009 0x71a07ac28f03c5))))) (q (q (q (q (w 0x24ac4d987bb0a1e 0x13042e480f50446 0xcec40287b70aa6 0xf941f487af0826) (w 0x104a094c0790676 0x1d9c3528221038e 0x6ac3db85530c46 0x56e19d84c10b92)) (q (w 0x21fc2c483991061 0xdec0c481af036e 0xcdc05387b70aa6 0x16bc1ec81a507f6) (w 0x1a9441b85df0826 0x1d943d786d90d3e 0x231c41187690ece 0x56c03d84330f52))) (q (q (w 0xcec26081930b92 0xc203cc12900f2 0x11b44c287af0732 0x18a4207838501ae) (w 0x19744db829b15e6 0x1ad43a0881f029e 0x172426085df0e92 0x156c209842d0676)) (q (w 0x7a431287a90ab2 0x1cfc3af827915d6 0x1eec2cf87b70bbe 0x13042e4807912f6) (w 0xcec10281290676 0x103c218844a8063 0x69c3b787ad0112 0x1ebc380883701fe)))) (q (q (q (w 0x231c41187690eca 0xc419d83e50866 0x69c11587ac80f3 0x188c3b28837088e) (w 0x6ac3db85c90aa6 0x1eba03cc33b00f2 0xcec02883e901fe 0x103c57940898062)) (q (w 0x19741a1846b0536 0xfdc0d387ad029e 0x207c5758625085a 0x177c39f87410ebe) (w 0x172407f87af097e 0x25ec2cf87b70f76 0x1e2419d808900f2 0x28543c440798062))) (q (q (w 0xbc1ae80310732 0x12fc32e80510ede 0x25dc4c740318676 0x11b41fb83b70ede) (w 0xb244ab842d08d6 0xc92044c33b0b8e 0x103c0be40ff8cba 0x207c41b89830bbe)) (q (w 0xa9c08f87630eca 0x17bc3d583090c46 0x25dc17482150b8e 0x197407f82c901a6) (w 0x25ec3dd854d076e 0x1e2207fc1ab0676 0x23426984bf0542 0xec43d7833b01fe))))))) (q (q (q (q (q (q (w 0xb2413387a881ff 0x7a405380ab0312 0x206c3af8a410946 0x12fc1a385df0e7e) (w 0x1eec19d85c712f6 0x2a8c08fc7af0356 0xf841f983f70ede 0xfa404f41298a9a)) (q (w 0x164407f82af0f5e 0x11bc20781d10762 0x1eec19d865d08d6 0x15941bb409f8356) (w 0x4a4551809f155e 0x940c58788813f 0x20143d9844700a2 0x25ec0c988230f5e))) (q (q (w 0x20dc0d5833b0b8e 0x10b43108aa30eca 0xcec2f785c7013e 0x962a681ab0f76) (w 0x9a204fc2fd0235 0xf3454140ff8552 0x4a612480d28237 0xc7c1908233155d)) (q (w 0x5f60a3807282b7 0x4e40a382890435 0x374039418b852a 0x51c18e41a58526) (w 0x261c3a18158835f 0x5662e084b90aa6 0x196206806501f9 0xcc20dac3c507d5)))) (q (q (q (w 0x6de1d483e707c6 0x225a0e5c3ad08d9 0x40c0ad41cd91e6 0xbac1f74103852a) (w 0x74e17583ea82b7 0x786164899d004d 0x3f408b80630009 0xfdc0ec801e81fb)) (q (w 0x24b4234401f83a2 0x7c06a80f706ca 0x7441fb81d907a6 0xc8417a8288822f) (w 0x62a0f1c143064e 0x34c1f541ed93a6 0x8561ee8a828407 0xdda074c2f101d1))) (q (q (w 0x22ca10cc2450486 0x26dc19882470166 0x89600a84668437 0x2aba115c2fb04d1) (w 0xcaa119c2f11286 0x8cc074423987c6 0x8406b424387ba 0x2734059826c8043)) (q (w 0x25545574245833a 0x93617280850516 0x7be1d483b503dd 0xa72127c2fd084d) (w 0x3fc14c425185f6 0x3fe372844105f6 0x1da12ac1d9086d 0x29e212dc4c30a32))))) (q (q (q (q (w 0x312112c3b1044a 0x15341fe40b7816e 0x46e08d87b884bb 0x6211cc2390511) (w 0x11c4132838906ca 0x5241fb81d907a6 0x8e408e401983a2 0x4861f181208473)) (q (w 0x3fa0cdc0d30335 0xc8410d8247058a 0xf740a782f1064a 0x9961d989d681ff) (w 0x964133c2010675 0x9fe1e583ea84db 0x210a147c2f10401 0xa242fa83e30852))) (q (q (w 0x47414d87ab042e 0x14641008103057e 0x53c26585c307ba 0xa460b78ac88207) (w 0xf741f182890649 0xefc3f74293829e 0xf9c235832b0f7e 0x53c1ee83f70526)) (q (w 0xa443db41038206 0x1ecc14781028523 0x76a081c33b0622 0x40c3b742938786) (w 0x53c11c410384da 0xf743c5876d0473 0xa6638f8288852b 0x40c3b782390f81)))) (q (q (q (w 0x9b418883dd052a 0xcec14783108207 0xc441ee80188473 0x15340ed87a8852b) (w 0x88c0de872b0b0a 0xa76265852507ba 0x6dc1f185910319 0x1efc1fb8ac90662)) (q (w 0x8e414a829d01fe 0x40c136833b0f66 0x3fc00c418d8622 0xc441ee818d0f16) (w 0x1eec3b7810304da 0xfdc2fb410382c2 0x27b20dbc151031b 0xf741f74215842a))) (q (q (w 0x176c0c681948473 0x40c178811b02a2 0x8e20a8c31101a6 0xb1a0c6c97507c6) (w 0x53c0ca4239847a 0x176c1ee818d064a 0x54408d81030622 0x8cc0c6811c8237)) (q (w 0x40c18881510236 0x46e1fb822c8207 0x5463d984c30f6d 0x2441fb842108e1) (w 0x53c08e820900e6 0x99c19583e303b6 0x2a7c18883dd0206 0xef2048c33b0bb6)))))) (q (q (q (q (q (w 0x11ac1f180b70bee 0x71c2108471071a 0x1dbc00d814f07ee 0x40c0d5831107ba) (w 0xf7407441038122 0xc440818091042a 0x3a4119821481d3 0x24618880910206)) (q (w 0xdda074c6a5043d 0x10d42c140e581ca 0x2b2081c3a31452 0x572000c7ad0002) (w 0x1724493418d91ba 0x1da104c5c30966 0x85629282af0836 0xdc04c80a9017d))) (q (q (w 0x11fc403819902d6 0x19ec43b87010d4a 0x1d2c3a087490e8e 0x170c1f88127130e) (w 0xde23984c30a36 0xc9204cc5c30429 0x92c1d484f9031a 0xc8409480f28153)) (q (w 0x3ce0a183a70582 0xf9a094c14304a9 0x57409d83c3087e 0xea427c80a9031a) (w 0xc44024801b0496 0x6c0a540a98122 0x160c2a682030297 0x11fc19483690732)))) (q (q (q (w 0x1d043a388770d4a 0xfec0c983e5130e 0x146c0248473074e 0x1edc19d85c30962) (w 0xc443d980910152 0x1eec1f2809882d7 0x12c4188812902d6 0x2a43db833b0b92)) (q (w 0x10ba054c7b30122 0xf94383416b874e 0x1c7c039418d8f12 0x6e61788ad10372) (w 0x8561d482038526 0x1eda116c3c30371 0x2a419d8201042a 0x1ecc19d818d0622))) (q (q (w 0x34a054c0a90122 0x4620c6c2f5039a 0x8ec192411985d6 0x3ce0798788839b) (w 0x2084486842307d5 0x10c3794215874e 0x85417a80d30626 0x37c00d83a700fe)) (q (w 0xf3c4ef407f8622 0x10c2fb80db02ba 0xe9c06982f30626 0x1a410a824b0036) (w 0x1fc18880df0142 0x1edc07987891406 0x80a034c311074e 0x1edc100807f874e))))) (q (q (q (q (w 0xc4419d80690352 0x7040c4845a80d3 0x1e240b2858b042e 0x1c1c104881b0d4a) (w 0xfb41d1873f0e8e 0x146c27e87af060a 0x2a404880690af2 0x17243d984b30bb6)) (q (w 0xacc3d540698676 0xfb404c82ff08c2 0x172425987af0f76 0x36e3db87890752) (w 0xfb4079c5250411 0x36c0b687af0f76 0x1eac0a1811881b7 0xce404c8119842e))) (q (q (w 0x1ebc3dd83ed020e 0x172403480db0a36 0x2443d9833b0966 0xc82034c0a90622) (w 0x2a60c6831f1446 0x5f206dc0c90329 0x93c19183ef0226 0x6361d482eb0566)) (q (w 0x36e2ed82c101b5 0x92c4f682f100cd 0x1e243b783a70bb6 0x19e18880690676) (w 0x1d1c38086a50205 0x146c01b84470e92 0x1dbc09380670f6e 0x1a404880db00a2)))) (q (q (q (w 0xcec2e487b30966 0xdda01bc311074e 0x81401b406781be 0x63201bc33b00d2) (w 0x25d40d740db8496 0x25540c380dd034a 0x6540c6c2b305d6 0xbfc0b687ab0f12)) (q (w 0x1443dd80f30132 0x176c25985c9006e 0xc4404887b30676 0x51c069403780d2) (w 0xf7a034c31f064e 0x1ca079c12f0e26 0x6d41f78ad106c6 0xe9c024814b01a6))) (q (q (w 0xc420d7c3fb0297 0xaa421e41b582d6 0xbc44944203887e 0x2a43b68215832a) (w 0xea41dd81d3048e 0x1d5c2e58ad483a7 0x1ebc04682a307da 0x92c06d81ef0f56)) (q (w 0x170c01b83110776 0x6d43dd87b30a4a 0x69206dc0910676 0xacc11b831d0492) (w 0x207c38a87ab05d6 0x4e40be41a58e82 0xfb412a87ae82fb 0x8cc0d285de8467)))))))) (q (q (q (q (q (q (w 0x54410a81430b96 0xc443c480db0f6e 0x1ecc2e185db006e 0x24419d81b50f76) (w 0x6963a086be81b7 0x132c3dd82cb0f96 0x8ac05982028467 0x8043b788df1166)) (q (w 0x8cc3d582b30506 0x1ecc0da80db0352 0x36e19d83110122 0xf841f6814b0f5d) (w 0x6be0d787ae8297 0x11242fe80e71541 0x1c9c164842d0abe 0x153433a83eb07ea))) (q (q (w 0x40c2c181bb024a 0x1a940d781990746 0x1d243a386b90e02 0x1eac2ef82530e7e) (w 0x5540a587a90b96 0x146c1d385c30036 0x54410a806b0f6e 0xc4404887b300d6)) (q (w 0x36c19d85db006e 0x74c0a886be81cf 0x176c01b83110172 0x106c3038757106e) (w 0x1ecc29280db055e 0xcec3c480e70f76 0xc443c482150122 0x39e19d85db006e)))) (q (q (q (w 0x21dc41b83e512d9 0x146c1c0872b0e5a 0x1ac0ed87b70a9a 0x692081c16d074e) (w 0x80408187bb037a 0x36c07381a90996 0xc4404887b30676 0x1840714037806e)) (q (w 0xeec0b781ee81b7 0x39e1d3881481c7 0x40e3dd80370622 0x27e145809f15a1) (w 0x1db20a5c23105ad 0x274c0f18069047a 0xee403081d480d3 0x76412a80d300ca))) (q (q (w 0x50c4e987890516 0x24403483a90ede 0x27a032c0370622 0x4da034c2eb010a) (w 0x38c0ae821303d6 0x12427c87f30756 0x1eac2fa83970f5e 0xea405482bf0536)) (q (w 0x172c11e841b0616 0xf9412d409f8036 0x172c20d85c5054e 0xdc3c4809f0f6e) (w 0x40c3d980910622 0x27c03487aa813f 0x1dbc01b83110f12 0x13a032c0650676))))) (q (q (q (q (w 0x45406780cb07f6 0x34c07b831d0512 0x110c030806303b2 0x13e0a189d3081e) (w 0xa3c031c2990639 0x6a44e981430402 0x1d5c41b86be80d3 0x52a04fc5c51292)) (q (w 0x80404f87ab010a 0xcec265876f00d2 0x2443d980650352 0x19608180370622) (w 0x4e40a3894300e5 0x1e244f682f10516 0xdc03289d30066 0xcec03282830622))) (q (q (w 0x1eac216815a80d3 0x17d43d540739476 0x172414d80850716 0xbc4494831f0966) (w 0x2443d983a913da 0x144019833b0206 0x8f403480650172 0x96a04fc311006e)) (q (w 0x2a62e282a70b96 0x61c18e810f0dc9 0xbc411e80851166 0x32c05487aa8197) (w 0x1e2404f87b713da 0xcc01b83110f66 0xcec03280b900a2 0x40c04880690836)))) (q (q (q (w 0xde032833b0506 0x26dc10d82e5048d 0x12412240658cba 0x25540be813280d3) (w 0x197400c409185ca 0x1eb416081728033 0x27e3db81a70f76 0x2b7a054c17f006d)) (q (w 0x3dc3d580dd05ca 0xbdc14d82cb081e 0x8040ec83e5060e 0x171c0a180a90f12) (w 0xdc3d985ff0f6e 0x32e19d809f0622 0x20206ec5590d11 0xbe096802f074a))) (q (q (w 0x232040c95502f9 0x38e3d984b312ba 0xa8c14d80910f55 0x177c3a0881f0c52) (w 0x14454e89ed01c6 0x176c18880cb0ede 0x14943db85c70b86 0xcec01b809f0f66)) (q (w 0x19741ff80d68123 0x8d41d88069015a 0x1a63d984b3011a 0x660d380190f59) (w 0xa8c14d80d90f55 0x38c2ef40ad8c52 0x1dbc028819502c2 0x2b43ab88370032)))))) (q (q (q (q (w 0x149404881a70f5a 0x170c2ed87b7013e 0xdc19d85c70f66 0x704020804a8033) (w 0x1cda025c1650392 0xd62009c6e10026 0x5fc19d40918ab2 0x27e01b81a70f5a)) (q (w 0x143c28b88a100a9 0x5b403583e50412 0xad43d5829b0f12 0xcec04f8201136e) (w 0x69c3d687b70ca6 0x1ecc00c87bb006e 0x1eec03585c303ce 0xdc0d387ad0f6e))) (q (q (w 0x113a02ac33b0f66 0x143c2d483990866 0x177c3a487010412 0x171c3d985c30966) (w 0x1ebc27c804b006e 0x12e035824b0ca6 0xdc2fd80130f65 0x2a5c02580570122)) (q (w 0x1d243a387ab0e02 0x2a742ef80b50e7e 0x1dbc0288195024e 0x1ac23984b300aa) (w 0x176c0d387bb0f5a 0x642e387b30b86 0x4e3db833b006e 0xc4405482350d7d)))) (q (q (q (w 0xabc44e8757106e 0x2572025c7b3006e 0x14454e89ed0222 0xe5c3d7804b0ede) (w 0x17bc157841b0622 0x176c3d987b70026 0x6401b833b0b8e 0x227c201846a8027)) (q (w 0xd0c12580028097 0x802001c65d0356 0xf843d6800300ca 0x170c03485df034e) (w 0x22743ab88370b8e 0xdc0d587bb055e 0x38c3d640038f66 0x69c2ef819502c2))) (q (w 0x20dc001876f00a2 0x1eec157889d0eae 0x6400987b70356 0xcec2ed85c30b8e) (w 0x2da001c0370f66 0x4e0a780c51566 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12886286489),(1,15301738541),(3,32039338390624545710235664),(5,38388006967745190874685481),(8,69826572460057),(9,5192841617441523915453853601046624),(10,132507057758304),(11,9187509983536232071320),(13,106115154387097),(14,39715433032384132140569281051145478247),(15,68916151262428047923216412),(16,72845197092186686569521248),(17,130855306838118),(18,8892407116002084511840),(19,7416460417374965014630),(22,12885942392),(23,126940790056675525752135692),(24,245460755489324746446885617866590898431779074357051409),(25,249),(27,1867902),(28,139101174456416),(29,905329640255856742),(30,8892402610753190043744),(35,8892235967669762031774),(37,42539758530080661314945128225703977056),(39,58336869591534642550636572),(40,1245273),(41,85838935588831610712334356),(44,1153058409375408224),(46,20771641897890264471326996922496294941),(47,38388006967746293205008422),(48,79724055724060),(49,58337681405931213307453484),(51,139104396067009),(53,139104395731046),(55,4706036548646205145038142409859169),(56,72844901930778405318631520),(57,58491224589277774174993604052376592409),(59,2535600817613557674722533804015676),(60,689120570164174910),(61,69827109330999),(62,4203863353638538836302729160824583425656193096),(63,9335137974922383663230),(64,7121285486198861864988),(65,7646782895129944053456180968382552),(66,106115557187628),(67,1022576860013924956295171547177),(68,63475829692341864735720902680871149664),(69,42540184515161371762390037945014607969),(70,15302459497),(71,110509308092461),(74,15369257004),(76,2535600817613114921335718823698461),(77,1139536611148349484),(78,7969898751338826735644),(81,10000310300),(82,83572884013085),(88,314474553079777633937912463448),(90,1139516821147672745),(93,500955134281285083936391244451401886900297),(94,12618104424505583067167),(96,124828601462210120983126117),(97,8892393618947567968358),(99,8892393603553935302752),(100,1139516821214781566),(102,106115556130860),(104,65289373713508319360090244),(105,106115691053182),(109,465521675725584817320467202076),(110,1032480380660271915317838233642),(111,139104395829441),(112,12483518493),(113,72846193216374364070420585),(114,72845935011462838344818717),(115,139101173956652),(116,15680241424941718020137),(117,4686017992406457950281),(118,5192891136252574584114791717175392),(119,109959283810407),(120,8892154899028178665574),(121,292188005373825520915016278061),(122,15369576492),(124,113643491687329515422097481),(125,891767707773763608),(126,66497856896837420581224476),(127,5111645120289940146118888201232413),(128,1157564204669739072),(130,945881095376874730880709836831),(131,309521584181328978790801023024),(133,65798753402983495213803280728001265680),(134,10872856604),(139,68915708531563079639236636),(140,7121132332467999875100),(141,633897843854546755122548047968),(142,7121267467951457419360),(143,596747549912502471272642052121),(144,57429880105955486069669984),(148,905329639316201500),(149,74961518284327128849875041),(151,15495773987504701005869),(152,16711360614),(153,8892199942722308874400),(154,29016581061176261829918736),(156,106113677910044),(158,106390084249003342497554457),(159,7416460396481895006304),(160,15827770334387825467417),(161,106113677860892),(162,88520954478620),(163,106113677795356),(164,106113677393948),(166,905307647674294368),(167,106113677860960),(168,131956697145449),(169,314473344264683520846780366907),(170,9445872482560437985433),(171,8892393618947433750630),(172,314474553374970576212446281773),(175,125905424130092),(177,1031424931727171628),(179,125905155678252),(180,107598678076773038303813667),(181,139101173956636),(183,132504104607788),(185,139104395731132),(186,111225344855152481691607057),(187,1116976276981882953),(188,1085493417767387180),(189,100064081944673),(190,106114550341660),(192,129757741097004),(193,6752296553832225243180),(194,1085473625820086374),(197,9445602263833747226652),(198,7121285486198861578268),(199,314473646680619379888812179544),(200,402943173672859391269022351191967659212808),(201,1630311),(202,16644489368),(203,92919941062758),(204,111225344855152483302219793),(205,633883636983737770486113550381),(206,100616656707686),(208,100616522457190),(209,100617059360870),(211,65),(213,16980516960),(217,8322416736),(219,7121262960503069745248),(220,8892199938873078521982),(225,72241877803954047448023176),(226,1085498364362252390),(227,139104060186720),(229,633897541549340921010334974048),(230,9445818439365110915232),(231,128453054316014660380745773),(232,14831845404),(235,1058437182904361004),(236,10268876828),(237,1153052359444062334),(238,132507057823788),(239,124828342955565120697983049),(240,7748378178828449101712023232585787),(243,4686017994055725359177),(244,14093884498194169970750),(245,130304812818476),(246,1153027619760209948),(248,6936768498718703976492),(249,12986944727089064575008),(250,842266049990410284),(251,3911160153072286081028),(252,100067035111527),(253,520012608282722731225037562319684032339997),(254,125906363687014),(256,12215189625),(258,10201538601),(259,12886393000),(260,4464598511229095051300),(261,7969876229490519842909),(262,8892321545959896825952),(263,8449581673792694198408),(264,12214804521),(268,16175177772),(271,13577312600538829135913),(272,911200342216918585003840700457),(274,633898146086073738915411730528),(275,1085496718181867684),(278,8892407109954099683454),(284,9445602263283052314668),(286,106114751733804),(287,106114751537196),(288,132503030800428),(289,869295344738877536),(291,1135011022428807197),(294,7121285486198861332524),(296,6936818045461363408940),(299,109959283679257),(302,122058542399599),(303,7416352313939464454240),(305,130307900350508),(306,77379369928058337626300512),(311,70126110045672555966136365),(312,1085493415620182060),(313,58337607614451318908985388),(314,7121204412059317501996),(315,12101573075742717714500),(318,7121285486198257819692),(319,1153050709974827110),(324,106114751643692),(325,7121298999746523037740),(328,7121298980501243822124),(331,125907840032812),(335,15906676780),(341,314474553374993096960436306008),(342,1085493417432391724),(345,106115557187612),(347,9445818459157528125484),(348,139102986403884),(349,9334921798841734996012),(352,139101174472732),(353,10872889493),(354,1080961228623568941),(358,12138502600934768312408),(360,120959769190533),(361,99135939067030405934293062),(362,596756317318293158699419902048),(363,7121285486197787639852),(366,140754468773984),(367,7121285486197787590700),(368,125907571646627),(369,19345137664825822487494672),(372,106115691405456),(373,106115691405438),(374,348489191467072316947604424771989727404128),(376,106115691372670),(379,309521584181274926798575345705),(380,14093884495994810753071),(386,13872496543862459473993),(387,309521584181274924597673041961),(390,139101173710892),(391,14020088509751603191837),(392,192),(395,14020088509750529450013),(396,111225787599524400567001129),(397,9445872482559229952044),(405,1153043563351040126),(406,6957180966489982553223644047810589),(409,13134550210374026240036),(410,132506722279625),(412,309521584181328967794074017837),(413,120),(414,15705350341),(415,1153027620230012961),(417,8892199941621522047072),(418,65289115526649130328825958),(420,3763460089245669244944),(422,13423403111),(423,7969862735186191491174),(425,125907571097644),(426,596758434119069105568045523040),(427,1031434278112927846),(432,12886278265),(435,132506722279629),(437,38388007003775639376035900),(438,12987079838376688615449),(440,8560190076241860485289),(441,1540300899670040598),(444,3542139693309100163076),(451,72845750494520994027479136),(453,2535603294400404379152103252656157),(456,309521886523486862689130184764),(462,314470926044028333224708390928),(463,4686017994055725334601),(464,38387859407304500531683366),(467,141304224292990),(468,141303418986622),(473,114912455172192),(475,132505178087520),(479,132507192090750),(481,132507191599230),(489,972885281919991836),(494,141300197212256),(497,122606217838688),(499,1153052361390276734),(503,140752388079742),(505,14564270176),(507,14563876960),(512,119310501748832),(513,14966571135),(514,1080995317913337983),(515,1076488965479981159),(516,9482761497348355907681),(517,9482743478548578689121),(521,12885893161),(522,16980353052),(527,14832738400),(528,16980353120),(533,140750240071791),(535,140754468479004),(543,14966571105),(546,66497856775233633371127836),(557,1612345298226061350),(564,8191345279406278180960),(565,9445732885817342558304),(581,63477776684811899490650628418270101592),(586,125907571646597),(594,130857454583910),(598,130855172620390),(603,38387674926352966432956457),(618,132506789388390),(619,900789752046608481),(620,128108474212454),(621,128108473950310),(624,132506788896870),(627,128106594902118),(634,38388006967746293205008432),(638,9150666052578913615975),(667,13134824940947083403332),(674,16644571304),(675,16980484140),(682,111225344837137533896089645),(719,314473646680619381538012463166),(729,37178933551661625973080100),(733,309517654655852345188011106340),(773,1044928030672035949),(788,14020097521899197530172),(805,1720444882952609847),(806,972865490711093381),(810,141304224292960),(813,141303955857504),(814,141303418986592),(821,213862125879372),(828,213858098855952),(829,3547417),(833,3252489),(838,7416352317238737576038),(845,14020088513050473963580),(846,3547421),(847,3481959),(848,15369576617),(850,3481969),(855,3547433),(858,3514697),(860,3383611),(863,1693422187489067105),(864,7969862727489610219665),(866,1044931881915957381),(868,107598678072269438676475945),(870,216061149134924),(871,3911115109379162546180),(872,14093884496544566927422),(876,3514711),(885,3383639),(890,1031434826929086567),(896,3514721),(897,106389641527148872540069905),(900,3449189),(903,13208413748962376884262),(905,3449191),(906,14020088509751938736173),(908,109961364316249),(909,104465886912675),(943,3383679),(958,9445602263833748250784),(967,7379454300749256532008),(970,14094393406051842842686),(984,16644022389),(993,1080973869852729385),(996,107599010176718108034105380),(1003,1860043276859023382),(1005,16643973223),(1020,130853226463334),(1026,16175112393),(1027,106389641527145573267013661),(1030,9335174025161087656089),(1034,140754468479020),(1035,37783433377474536360345636),(1037,3383655),(1039,3416445),(1043,16980484325),(1047,14020088508101597437981),(1051,3449209),(1065,3911115109377417396240),(1067,1044931881915932808),(1071,129757741654185),(1076,127558718398628),(1083,3416421),(1084,106115422937254),(1086,111225344864159682825412653),(1095,13134626772667739963428),(1103,65289373781070560779034777),(1105,9445602263834016743577),(1112,7010586999660775391376),(1117,16980517101),(1119,1031445275444060308),(1123,1720444884831969342),(1129,905319193217540233),(1139,1153060607593291963),(1142,13134626775416653520932),(1151,1139543212245614785),(1152,127558718136453),(1153,125907571605606),(1157,309521886523486867637536489532),(1158,9445602264932320223377),(1167,106389641527147772021833753),(1172,104465886945382),(1175,77380144848955215286116521),(1179,945856314463810666059197759590),(1180,100616656674968),(1182,2535603292889062655211325952065584),(1186,869295343665283174),(1188,14020088509750864994333),(1192,1693419987928916056),(1194,102816619552937),(1196,12618104424505784598598),(1201,8560262142083443261509),(1202,9445818439365110866080),(1203,14093884494344469569567),(1208,1139543212245418086),(1210,106114751733918),(1211,106115691372688),(1212,104465885880343),(1213,16912425077),(1215,869297544702009446),(1218,4685950428514630352912),(1219,13872496542763753201752),(1222,3137913),(1227,1031433177661751398),(1228,4686022494356213792838),(1237,139103590490214),(1240,1139539913710731452),(1241,2576168112700828914875934930616368),(1242,14093884496544566927454),(1244,14093884494345543311407),(1253,14094316844858378993726),(1257,106115556016156),(1261,2535603292889062664220725840838716),(1265,7010609527556194762855),(1266,2576175539736601717350269737992240),(1270,16644489241),(1283,91267988447291),(1286,111225344864155832655675433),(1287,113643491687329514818117705),(1292,139101174472748),(1293,129757741654118),(1294,1071984819788103782),(1300,106389641527148872540430368),(1306,99136086636479396184662024),(1310,111225861386506744732852297),(1325,106115154362512),(1327,6936876269129219419150090198302736),(1333,113643491678320666228826185),(1338,1860043277261799497),(1348,206716307021897),(1349,106393699936947527475265565),(1356,1711436585059000380),(1357,1031434827398979717),(1359,16644374680),(1362,8892199941622461702240),(1367,106114550341728),(1377,13208440776058035019814),(1380,8892199942721503436896),(1384,106114550341785),(1405,11275280449),(1409,13872496543862459400233)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456849 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x11fc0b8822906f1 0x205c27a89db0033 0x146c2a984730962 0x1a6c3ab87090b8a) (w 0xdc2f780030f66 0x15e008876e80ab 0xcea032c003006e 0xd22034c03700f6)) (q (w 0x231c0cc83d7017a 0x1bac3af86a50aae 0x16cc39f8747031e 0x1ee21983e512a2) (w 0xdc3d98475039d 0x6c02b40918006 0xc01b87890f52 0xcea02bc0690622))) (q (q (w 0x146c03d409f84f2 0x5b42bc81510b8e 0x170c0018037096e 0x15e02b87b30676) (w 0x100c03dc2c50649 0x1084132846b12ee 0x6c0a787970caa 0xc2bc803707ee)) (q (w 0x4e12c80128153 0x1954009827b0edd 0x1eec21083f30f12 0x642c140138f5a) (w 0x154c23982090b0a 0x1a943a088770a36 0x15e40a885df0e8e 0x171c3d985c30006)))) (q (q (q (w 0x24a400cc0370676 0x177c39f875f03c2 0x4c3d480a900a2 0x170c3c480390f56) (w 0x15e40a885c70f66 0x1eec02b80030676 0xdc0d387ad0f5e 0x1dbc13289448027)) (q (w 0x27c3d482830842 0x1eb432a8013096e 0x170c02b87bb0f5e 0x69c001833b0f66) (w 0x6740114013806e 0x1e242a680690f52 0x1a9451e821f0b06 0x146c18283a30e8e))) (q (q (w 0x15e40a885c70f66 0xd4400180370676 0x192c4c68a888047 0x55423587ab085a) (w 0xcec3d9814f07ee 0x8c2108655006e 0xcec2ed8259032a 0x4c3dd81a70f5a)) (q (w 0x63c114839c80af 0x1fe42a685850b06 0x2444dc80eb033a 0x1cfc3a3875f0d4a) (w 0x1ea400d80510bbe 0x239c3d585fb00ae 0x1ecc2e1851b0842 0xcec2bc81510b8e))))) (q (q (q (q (w 0x1eec01186550006 0xdc0d380130f5a 0x108402587a880af 0x1dbc13c814f07ee) (w 0x195402b87890506 0xd443dd87ad0046 0xdc0d3833b0026 0x8e2ab887c8027)) (q (w 0x1ecc2e1851b0175 0xdc19d857902a2 0x21dc39f881b0006 0x12e3a386a50e82) (w 0x15e40a880230f65 0x8e00180370676 0x1d1a02bc27b0675 0x1a618283a301d2))) (q (q (w 0x62000c0010f11 0xa043d6401980a2 0x619d80010ede 0x1eba048c3e50675) (w 0x1ecc04880990252 0x15e419d81510b8e 0x24601b80130006 0x5941cc89630f91)) (q (w 0x65c10b868d127a 0x139c384800504de 0x28434d80550eae 0x124094825f055e) (w 0x5443d985c30a36 0x17bc001833b0af2 0xfdc0a780370026 0x43d787890122)))) (q (q (q (w 0x1d4401380c080ab 0x176c3d9869b032a 0x4c2f780030676 0x25fc0ca4027806e) (w 0x176c01382a50f56 0x19400c80130676 0x15400087890f5e 0x9e19d83e90033)) (q (w 0x102408382171145 0x146c2bc8143003e 0x171c2ed87b30006 0x4c2ff80370676) (w 0x15600c83510002 0x1ea402a80570edd 0xa6c15787ab12fe 0xce42ef890b0096))) (q (q (w 0x171c3d985c3004e 0xc19d857902a2 0x401b80130bde 0x1932000c7890032) (w 0x25141f28005155e 0x1ea443c81a10346 0x14400587ab04f2 0x170c01b84b70f5a)) (q (w 0x40d48afb0f66 0xf8419d80030026 0xcec14180008017 0x2435481908033) (w 0x1a404186cf0d9a 0x1abc25b8223013e 0x1b2428d81690e96 0x21dc19987c90b86)))))) (q (q (q (q (q (w 0x5b42bc81510e82 0x1a94011801305ee 0xc0058b030e8e 0xcec2e387b30002) (w 0xfdc1e94023806e 0xca401180190ede 0x1d0415788770f92 0x5b40058b03060e)) (q (w 0xcec2e380130002 0x601b87b30006 0xd52001c19704e9 0x138449480f103d6) (w 0x2612005caa50482 0x15340ff861f0062 0xd1c22d811f073e 0xc3c54c841d0a1e))) (q (q (w 0x1eac14d89d3062e 0x27b411c8aa50016 0x1d2440d881f0d6a 0x95c2ef873f0e82) (w 0x19742f787b30b8a 0x2343d780370b8e 0x1edc019876f0002 0x1440c7400b8366)) (q (w 0x1534216820d0966 0x31c01e8225002a 0x1ecc2e2800b07e6 0x90401b81b30bde) (w 0x1ee43db865d0002 0x1d7c044400b8066 0x177c1c8873f081e 0x2341f4865d0bde)))) (q (q (q (w 0xc943d985c50f5e 0x174432e814f0482 0xd0c14d80370002 0x660a780208027) (w 0x2c00c80130f71 0xc443db81b30066 0x274c0a2801e8017 0x2c3c440138002)) (q (w 0x25dc08684448017 0x5243d4828b1272 0xa6c00082a704f6 0x242c3d5840f0ede) (w 0x1eb4028824d0556 0x171c28c85ef0002 0x6543d984c3006e 0x6619d85db0016))) (q (q (w 0x400fc30d0f75 0x69c00c87ad0043 0x1eec32a831a8033 0x215a011c001029e) (w 0x1b0416181f509fa 0x21414582e90086 0x242a013c001047a 0xc63d582a707d2)) (q (w 0x8c2f787af004e 0x2c2bc80330f66 0xfdc2e88013029e 0xcc3dc80370032) (w 0xb243ca40138622 0x1c4c14d87650516 0x9d40c48ac300be 0x8c2f782c30006))))) (q (q (q (q (w 0x15e400080370f66 0xc440a7825f0092 0x1e2400580130032 0x2a7a005c2050007) (w 0x2c19d40138352 0xb7c10880028017 0x1eba00cc0010016 0xdc2f785c70062)) (q (w 0x643d98001003e 0x281c4e58468803f 0x24f40d083990047 0x53c0d681b11586) (w 0x1ecc28c84cb0b86 0x9e01b85ef0b8e 0x25140d083b30045 0xb44002802711da))) (q (q (w 0x171c1fb814f0006 0x2c3d98519006e 0x75c56181a08047 0xdc3d98165035a) (w 0x14c04940278002 0x8fc02283b3026a 0x16ec4a2810500ea 0x25c161802711da)) (q (w 0x171c0a780b90616 0xbe43ae869d0d72 0x8c20f8377081e 0x206c3af87570e12) (w 0xa9c2e1830f0ea2 0x146400c82010f56 0x7c01b81a90996 0x2c3d980030042)))) (q (q (q (w 0x23b44a240318002 0x53401f8005004e 0x107c1bb8031027e 0x206c3af87090046) (w 0xa9c18787510eae 0x146400c82010f56 0x2c0d4801f0042 0x6600187b30b86)) (q (w 0xfdc3db83870521 0x80400c80010016 0x6619d80030352 0x274c0ec80fd022d) (w 0x2c0a7801903a2 0xc209800b8002 0xb6c2ad81e88007 0xc01640198b8e))) (q (q (w 0xda001c0370016 0xcec005c00302f6 0x44e982b8803f 0xbbc06d4021882a) (w 0x10240b7831d12ee 0x9e0bd833a8047 0x8a016c5db0329 0x50c13e803303b2)) (q (w 0x274c001803703da 0x843b7801f0002 0xcec3d4827b003f 0x24dc36280048047) (w 0xdc2e3819d09c2 0xa2a018c001047a 0xf64e982e50102 0x156406e828703d1))))))) (q (q (q (q (q (q (w 0x17bc2e385151532 0x1ecc239881f006e 0x3c006888e807f 0x11a006c02b017e) (w 0xbc3d7832f0a6e 0x22c4053800d00b6 0x25dc117828b0272 0x4b434386b70d96)) (q (w 0x105c429866b00ea 0x15e44e9830b0822 0x21dc3a5867b106e 0x1eac01f801912ce) (w 0x1cfc3af8001007a 0x1e2407185df0e82 0x170c00f800307e2 0x122c01b85c70f66))) (q (q (w 0x1d243af87010062 0x102407185df0e7e 0x274c3c4823d0316 0x171c3d985c30bb6) (w 0x17bc00f800307e2 0xa0c0118001006e 0x8419d87bb003e 0x1c041b6400d8622)) (q (w 0x1edc07185df0e92 0x106c14187890022 0x171c3d985c30f76 0xfc40068127006e) (w 0x3e001802d0ede 0x4400cc1730f6d 0xdc3b7800f1432 0x3e3d680030002)))) (q (q (q (w 0xdc001843314bd 0xbe41f284330e06 0x259c00683510f6e 0x4600180370b8e) (w 0x1eac15383e50715 0x1e2426585c705ae 0x17bc3d980010036 0x7e0068003006e)) (q (w 0x2c428a852300f9 0x10cc35f81e70556 0x17bc20d801f07ca 0xdc2e385c3001a) (w 0x6c3c484cb0006 0x7ec3d7401f8f66 0x1d7c38086a50022 0x1cfc3a487470dd6))) (q (q (w 0xdc2e383e512a2 0x6c3c484cb0006 0x3415d87ab0f66 0x1eec50c81730f6e) (w 0x54a006c001003e 0x1eac3db800d07ca 0x1eec50c82bb02e6 0xdc3d985c3003e)) (q (w 0x9f2000c0010006 0x4007400384e6 0xcec0d387ad0016 0x2005c47d0003) (w 0xabc314400d86a6 0x65c4cb400f8a3e 0x136c48080050696 0x4610080010d42))))) (q (q (q (q (w 0xec1ab401f8676 0x94404a40218002 0x2a7a011c001010a 0x774061402b8042) (w 0xe2a016c00102f2 0xf9420481ed054e 0x1014256402f8bea 0x59c0d0816303ae)) (q (w 0x341a2834b000a 0x1eec01783f7029e 0x133c16b87ab0b96 0x843c4802d0f6e) (w 0x2832017c0010676 0x112410b842d04ba 0x50c4e9804f063a 0xc63c483a31292))) (q (q (w 0x53c08e889f0511 0x1c04352803107ee 0x1d043a48747103e 0x343d783e90bbe) (w 0x1edc267802f05e2 0x1ec416b87ab005a 0x172c01087890f76 0x13543db400d8676)) (q (w 0x153435284a50632 0x134c507818f0e8e 0x17bc2e587af0696 0x4219833b07ca) (w 0xaac26787b6805b 0xfec105850f066a 0xb419b8a1b09b2 0x172c010878907ca)))) (q (q (q (w 0x712016c0010676 0x426a8367004a 0x153450e8936804b 0x147c3a889b30ebe) (w 0x1edc26782230e2a 0x9a43d582c9004a 0xd1400281a110f2 0x17bc01683f7029e)) (q (w 0xcec2e580210f12 0xd1400240258002 0xfec417871b0286 0x1d043d7881f1206) (w 0x133c2e586bf020e 0x843c482230676 0xf4a016c0010a3e 0xf7407f827f067a))) (q (q (w 0x6143db802d07ee 0xac006802505e2 0x1eec3d8801f0042 0x2006c3110002) (w 0x13cc000401f89de 0x9619b80008043 0x2015c4ed0001 0xd04000402d891e)) (q (w 0xc62a08000805f 0x201bc4eb0001 0x14a4000403b84c6 0xfe1388000807b) (w 0x2023c8270001 0x25c400040499362 0x13e54d80008097 0x2029c8690001)))))) (q (q (q (q (q (w 0x217c0004055852e 0x16e4d5800080af 0x202fc20f0001 0xab40004017802e) (w 0x1a615b800080cb 0x203ec1570001 0x1bd40004081917e 0x22624a80008107)) (q (w 0x7da046c8050001 0xb8400040918016 0x2560b380008127 0x204bc29f0001) (w 0x26c00040998302 0x27e11080008137 0x2050c15f0001 0x1a8400040a985aa))) (q (q (w 0x2c60fe8000815b 0x205bc2270001 0xb7400040bb925e 0x2fe47f8000817b) (w 0x3ea000c0f50001 0x75c1bb400b8016 0x36019800c8183 0xb8a061c7c30f1d)) (q (w 0x30c3db40c5850a 0x95c0bb87748187 0xae01587b6818f 0x4aa065c2050f11) (w 0x302051c02f0146 0x15602a81a1012a 0x2560ca80b10195 0x25c04c80550009)))) (q (q (q (w 0x25604a833a80ab 0x252018c03106ed 0xc2c08040958066 0x3440a8547038e) (w 0x154006809b040e 0x25e32a80bc80ab 0xc202dc05b0019 0x102a018c61b0092)) (q (w 0x126023861300fa 0xdca03ec2c10061 0x2662e387af065a 0x141a783e10f6e) (w 0x9a413581a1014e 0xc40238613062a 0x12403e806b0186 0x44058805b0696))) (q (q (w 0x262018c095001a 0x34405387b707ca 0x10541e0834f0792 0xc41e3804b0186) (w 0x25400880b1001a 0x66a018c31100b6 0xcac21f811300da 0x340588055074e)) (q (w 0x11c0588360808f 0x1512018c0110062 0x2c401880bd0caa 0x4c419d800d0022) (w 0x147c03b400d812a 0x38405981208023 0x28402940318512 0x2b454f40478042))))) (q (q (q (q (w 0x1df409984088093 0xacc0c6895502fa 0x2b4100404b85ca 0x234c0cf8a5a80a7) (w 0x35400280b3008a 0xfec0ec809d019e 0x73202ac14300a6 0x16e17881b90752)) (q (w 0x15619d80550091 0x17c04980410009 0x16200bc3f9002e 0xcc02a40418cb6) (w 0x92c027800480ab 0x3425c8010800b 0x4400287b68023 0x1f6c1f28047055e))) (q (q (w 0x24c3d880550836 0x1eec54f87b9001a 0x14c00d8788800b 0xf941b54011800a) (w 0x1eaa023c00d0982 0x1dc2fa808f0046 0x106c02383e50716 0x8e00684c10b82)) (q (w 0xabc15380030f55 0x14c00880230536 0x343ed800500aa 0xbc404289e28007) (w 0xc19d4005801a 0xea001c0330f76 0x15c010860b00ba 0xddc3c485c90972)))) (q (q (q (w 0x46006833b00a2 0x20405280890f11 0x107c008402187e6 0x1543db8021081e) (w 0x4c3d88003011a 0x4e04687b68023 0x1b4412381090189 0x8743af831d136a)) (q (w 0x27943a882170452 0x4157851f001e 0x154185804512ee 0x154c2f78003029e) (w 0x14c12c80130972 0x147c4ed4021801a 0xda41cc8001055e 0x15401281930042))) (q (q (w 0x154c2f780030802 0xcec00680130972 0xc2000c7b10022 0xbc407f811d04fa) (w 0x20c029814f0027 0xcec006800300aa 0x4a000c0110002 0x1eea008c14f0036)) (q (w 0x7c02040018002 0xb2000c0030002 0x54c3d540039176 0xdc0014013801a) (w 0x1622010c0250002 0x2011c0870446 0x154c0114025812e 0x843db4023801a)))))))) (q (q (q (q (q (q (w 0x1d1c35280228043 0x4c4c382bb0e7e 0xf9400d87890972 0x25e424f4013801a) (w 0xb2436c869f06e6 0x26d403c87690ece 0x10cc00985ad0b5e 0x342a984b90b92)) (q (w 0x8402480530002 0x10fc09d807a8027 0xe9c07382f10656 0x6c01085790026) (w 0xcec024800100a6 0x203400b4013804a 0x4c0008193003e 0x1bc05d4001801a))) (q (q (w 0x194c45d824b01be 0x3400087b70056 0x40f387ae8027 0x5e3dc800d12f6) (w 0xac05f83c70005 0x3400084d70f6e 0x2fc06f80e48007 0x135c00c87b70582)) (q (w 0xc54f40198f12 0x400c4003802e 0x3200cc01b001a 0x6419d401f94ea) (w 0xe00b80270006 0x1ca009c0130401 0x1d2440f87011292 0x12fc1d485df0e82)))) (q (q (q (w 0x1eec3d787b70ede 0x344bd85c90002 0xc941b8817c802f 0x2a7c000802b0496) (w 0x65417887b70752 0x406380170006 0xefc00e40178006 0xac12583250116)) (q (w 0x6600683a90002 0x6404583c315a1 0xea4000802b0496 0xc00b8201001a) (w 0x1c0454540198f6e 0x1d241f381230286 0x283c1d4805b045a 0x1eec3d787b707da))) (q (q (w 0x4077897b0b92 0x5c00c800d05e2 0x19a00bc33b0006 0x1edc0ca81db077e) (w 0x6600b8003074e 0x1eda009c013002d 0xc00c801300fe 0x1dba009c33b002e)) (q (w 0x1d241f687a90282 0x172400087af01f2 0x7c200bc00d0026 0x10c03081bf03f2) (w 0x50c4e9828b01a6 0x66006823d0142 0x48c17580850515 0x106c18b84510f56))))) (q (q (q (q (w 0x46408340198032 0x6428f8339105e 0x1d0440f83a307da 0x1ebc07c87490e02) (w 0x80400685c90002 0x4c00187bb002e 0xcfc2c5401792f6 0xfb425c82d3100e)) (q (w 0x1d2438086b50746 0x24400687470d4a 0x28d41a3800912b2 0xe9c21785c904ee) (w 0x43d783a307da 0x1d2435a873f0dd6 0x49433c4019801a 0xd4048867f100e))) (q (q (w 0x28d41a3800912b2 0x64069807504ee 0x1c04352812f0aaa 0x1d1c41b86eb0d6a) (w 0x172407c873f0e92 0xfb40d480e70972 0x5543d580b90746 0x43d7842f032a)) (q (w 0xc00b83a70026 0x9843874019801a 0x1724375881b07b6 0x162200ec00d068e) (w 0x242010c2170856 0xc94091880703e6 0x9dc51a80090042 0x7436986f90e52)))) (q (q (q (w 0x12e42e4834701e6 0xe8c1f6842f01ce 0x5543d580010f5e 0x42a010c00d074e) (w 0x19fc3418679015e 0x28d42aa8009006a 0x74369872904ee 0x840698075068e)) (q (w 0x5543d580190b5e 0xfb41d181950172 0x43d787a9085e 0x39c1d380130972) (w 0x340d48003002e 0x28c02640098402 0x5f448f8183081e 0x274c18e8123028e))) (q (q (w 0x1eac19c80a1047a 0x1dbc1d1813d0096 0xbc42e487bb0f5e 0x261c3a487010006) (w 0x4004801b018e 0x5e006897b0026 0x274c0314019953e 0x143d589490286)) (q (w 0x1d1c40f86a50632 0x1ebc3c480f90e82 0xbc42e480010f76 0x5c00c800d12f6) (w 0x1600480130006 0x8a40f280070519 0x16b42d885210a26 0x29ac2aa85830b12)))))) (q (q (q (q (q (w 0x1bfc35c88370d4a 0xe8c51486f90dfa 0x3425c87af0f56 0x406480b50536) (w 0xbc41f7842d01ce 0x49c1d381db0a9a 0x31c0b58a9f0ede 0xc00280130002)) (q (w 0x7c39440078012 0xfb41d182230b12 0x3425c87af0f12 0x10b42a680070036) (w 0xe9c07383ef03b6 0x400482f1000a 0xe19d80130006 0xb2416c80cd0515))) (q (q (w 0xfa002c01b0f52 0xca41cc835f0052 0x1e32e806500d2 0x34176803d06a9) (w 0x197400080a9154a 0x12fc16680068013 0x172400087af0f12 0x343db830d12f6)) (q (w 0x1340e18406800f 0xedc006802f016e 0x19403480a10b46 0xc32e80010056) (w 0x1edc54f816f0432 0x2ac0ef87a88027 0x1c643d7876f0fae 0x1cfc00bc00d0002)))) (q (q (q (w 0x25ec25c85df0033 0x1c642e48003061a 0x4e00680130002 0xc01580090329) (w 0x261a004c7b7153e 0x438c87b10032 0xe7200cc00d0012 0x16142c18175043a)) (q (w 0x3cc0e389990a1e 0xe439487ab0bf6 0x1ebc3dd8017068e 0x154c00087190b92) (w 0x2400c800d0972 0x1a004c0030026 0x34000834d0016 0x17bc2cf40078172))) (q (q (w 0x1e2400587bb000a 0x25ec05c8001069a 0x53c1868007001a 0x2b241648078800b) (w 0x1e243dd824b0bde 0x1e3db800d0356 0xc74159881f001d 0xb243d58741042e)) (q (w 0x1e419c898702b2 0x41a687af0016 0x342f780b90b92 0x1ec40038005029e) (w 0x1e2002c0030012 0xe43d585fb05b2 0x6c00687bb0f52 0xc00480050f12))))) (q (q (q (w 0xb240c48070800b 0x1ebc10080790742 0x6a43db800d0002 0x77c39f40078bde) (w 0xfa44c3400b801a 0x43d782010016 0x1ec400680070352 0x1e00480050006)) (q (w 0x71a004c1df0019 0x8040048729013e 0x6a400087af0f76 0x340d985530982) (w 0x160018005000e 0x2ec2d380150395 0x92c1ee80d3076e 0x6541218a9e800f))) (q (q (w 0x1eea004c003000a 0x34a005c003012e 0xf8c08d400d836e 0xf74486832512ea) (w 0x3e2bc8001029e 0xac3db800712c9 0x3c100814f07ba 0xc0028009001a)) (q (w 0x74407640078402 0x17fc00883f703b2 0xf740a7800100b6 0x1400480070016) (w 0x1eb4019833b0006 0x34e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h64 h73 h90 h105 h107 h109
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u43 := (R (R (R Z4026 u26 26) u90 90) u107 107)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2456849 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u7 Z1149 7),Z2267,(R Z3179 u64 64)⟩,⟨Z360,(R u28 Z1413 28),Z2563,Z3352⟩,⟨(R u7 Z714 7),Z1597,Z2697,Z3762⟩,⟨Z909,(R u37 Z1911 37),Z2875,(R (R Z3962 u26 26) u90 90)⟩⟩,⟨⟨(R u65 Z69 65),Z1191,(R u106 Z2367 106),(R Z3232 u64 64)⟩,⟨(R u106 Z481 106),Z1504,Z2618,Z3469⟩,⟨Z754,(R Z1655 u92 92),Z2769,Z3820⟩,⟨Z958,Z2026,Z2906,Z4005⟩⟩,⟨⟨Z183,Z1221,(R (R (R Z2434 u103 103) u107 107) u109 109),Z3296⟩,⟨Z573,Z1542,Z2656,Z3614⟩,⟨Z795,(R u106 Z1758 106),Z2796,Z3859⟩,⟨(R Z1018 u92 92),(R u106 (R u105 Z2144 105) 106),(R u57 Z2947 57),Z4048⟩⟩,⟨⟨Z287,(R u28 Z1349 28),Z2474,Z3312⟩,⟨(R (R (R Z650 u69 69) u73 73) u109 109),Z1572,Z2680,Z3665⟩,⟨(R u65 Z849 65),Z1850,Z2833,Z3881⟩,⟨(R Z1075 u69 69),Z2223,Z3095,Z4113⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u71 Z1165 71),(R u37 Z2278 37),Z3183⟩,⟨(R u71 Z366 71),Z1469,Z2579,Z3382⟩,⟨(R u7 Z725 7),Z1605,(R u101 Z2736 101),Z3778⟩,⟨Z917,(R u101 Z1932 101),(R Z2884 u64 64),(R (R Z3981 u26 26) u90 90)⟩⟩,⟨⟨Z141,Z1198,(R u106 Z2374 106),(R Z3236 u64 64)⟩,⟨(R u43 Z497 43),Z1514,(R Z2643 u113 113),Z3500⟩,⟨Z773,Z1712,Z2780,Z3826⟩,⟨Z970,Z2031,Z2911,(R (R Z4017 u26 26) u90 90)⟩⟩,⟨⟨Z187,Z1225,(R Z2456 u64 64),Z3300⟩,⟨Z581,Z1553,Z2661,Z3620⟩,⟨Z800,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2800,Z3863⟩,⟨(R Z1022 u92 92),(R u106 (R u105 Z2150 105) 106),(R u57 Z3001 57),Z4061⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2483,Z3317⟩,⟨Z675,Z1582,Z2684,Z3696⟩,⟨Z868,Z1866,Z2839,Z3885⟩,⟨Z1105,(R u43 Z2231 43),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u71 Z1172 71),Z2332,Z3204⟩,⟨(R u71 Z370 71),(R (R Z1495 u89 89) u125 125),(R (R Z2589 u113 113) u122 122),Z3388⟩,⟨(R u71 Z739 71),Z1634,Z2755,Z3786⟩,⟨(R Z943 u3 3),(R u101 Z1937 101),Z2895,Z3993⟩⟩,⟨⟨Z160,Z1209,Z2385,(R (R Z3259 u123 123) u125 125)⟩,⟨(R Z514 u3 3),Z1528,Z2648,Z3531⟩,⟨Z778,(R (R Z1737 u33 33) u42 42),Z2786,Z3830⟩,⟨(R u28 Z981 28),Z2054,(R u57 Z2918 57),(R (R Z4027 u26 26) u90 90)⟩⟩,⟨⟨(R Z191 u67 67),Z1231,(R Z2461 u64 64),Z3304⟩,⟨(R Z596 u92 92),Z1562,Z2666,Z3645⟩,⟨Z804,Z1818,Z2808,Z3873⟩,⟨Z1050,(R u106 Z2161 106),(R u57 (R u43 Z3011 43) 57),Z4073⟩⟩,⟨⟨(R u71 Z330 71),(R u28 Z1399 28),Z2487,Z3322⟩,⟨Z698,Z1586,Z2688,Z3721⟩,⟨Z883,Z1870,Z2850,Z3944⟩,⟨Z1123,Z2242,(R u57 Z3110 57),Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1183,Z2344,(R Z3208 u125 125)⟩,⟨Z441,(R (R Z1499 u89 89) u125 125),(R Z2593 u122 122),Z3427⟩,⟨(R u71 Z746 71),Z1642,Z2764,Z3801⟩,⟨Z948,Z2011,Z2900,Z3998⟩⟩,⟨⟨Z178,Z1215,(R u43 Z2394 43),Z3291⟩,⟨Z546,Z1535,Z2652,Z3589⟩,⟨Z787,(R u106 Z1753 106),Z2792,Z3835⟩,⟨Z1002,(R Z2058 u103 103),(R u57 Z2923 57),(R (R Z4031 u26 26) u90 90)⟩⟩,⟨⟨(R Z269 u5 5),Z1341,Z2465,Z3308⟩,⟨Z605,Z1566,Z2676,Z3656⟩,⟨(R u1 Z817 1),Z1839,Z2817,Z3877⟩,⟨Z1058,(R u43 (R Z2193 u41 41) 43),(R u57 (R u43 Z3015 43) 57),Z4108⟩⟩,⟨⟨(R u7 Z341 7),(R u28 Z1403 28),(R u57 Z2499 57),Z3338⟩,⟨Z702,Z1591,Z2692,Z3758⟩,⟨Z897,(R u37 Z1906 37),Z2859,Z3956⟩,⟨Z1128,(R u106 Z2263 106),(R u57 Z3117 57),Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1151,Z2268,(R Z3180 u64 64)⟩,⟨(R u71 Z362 71),(R u28 Z1414 28),Z2564,Z3353⟩,⟨(R u7 Z716 7),Z1598,Z2700,Z3763⟩,⟨(R Z912 u90 90),(R u37 Z1912 37),(R Z2880 u64 64),Z3964⟩⟩,⟨⟨(R u65 Z70 65),Z1195,(R u106 Z2368 106),(R Z3233 u64 64)⟩,⟨(R u106 Z484 106),Z1508,Z2619,Z3472⟩,⟨Z758,Z1656,Z2770,Z3823⟩,⟨Z961,Z2028,Z2907,Z4013⟩⟩,⟨⟨Z184,Z1222,Z2435,Z3297⟩,⟨Z574,Z1546,Z2658,Z3616⟩,⟨Z796,(R Z1761 u97 97),Z2797,Z3860⟩,⟨Z1019,(R u106 (R u105 Z2145 105) 106),(R u57 Z2948 57),Z4049⟩⟩,⟨⟨Z290,Z1358,Z2476,Z3314⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z1574,Z2681,Z3670⟩,⟨(R (R Z859 u89 89) u113 113),Z1856,Z2834,Z3882⟩,⟨Z1076,(R u43 Z2228 43),(R (R Z3099 u122 122) u123 123),Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u71 Z1167 71),(R u37 Z2285 37),(R Z3184 u64 64)⟩,⟨(R u71 Z367 71),Z1470,Z2580,Z3384⟩,⟨Z728,Z1606,(R u101 Z2742 101),Z3780⟩,⟨Z921,(R u101 Z1933 101),(R Z2885 u64 64),Z3982⟩⟩,⟨⟨Z152,Z1200,(R Z2379 u109 109),Z3247⟩,⟨(R u43 Z503 43),Z1515,(R (R Z2644 u113 113) u123 123),Z3501⟩,⟨Z774,Z1724,Z2781,Z3827⟩,⟨Z971,(R Z2033 u39 39),(R u57 Z2914 57),(R (R Z4018 u26 26) u90 90)⟩⟩,⟨⟨(R Z188 u67 67),Z1226,(R Z2458 u64 64),Z3301⟩,⟨(R Z593 u92 92),Z1554,Z2662,Z3632⟩,⟨Z801,(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),Z2804,Z3864⟩,⟨Z1025,(R u106 (R u105 Z2152 105) 106),(R u57 (R u43 Z3002 43) 57),Z4063⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2484,Z3318⟩,⟨Z678,Z1583,Z2685,Z3716⟩,⟨Z871,Z1867,Z2841,Z3886⟩,⟨Z1120,(R u43 Z2233 43),(R (R Z3103 u92 92) u123 123),Z4156⟩⟩⟩,⟨⟨⟨Z61,(R u71 Z1174 71),Z2333,(R (R Z3205 u122 122) u125 125)⟩,⟨Z386,(R (R Z1496 u89 89) u125 125),(R Z2590 u113 113),Z3390⟩,⟨(R u71 Z740 71),Z1635,Z2757,Z3787⟩,⟨Z944,(R u101 Z1938 101),Z2896,Z3994⟩⟩,⟨⟨Z161,Z1210,(R u43 Z2388 43),(R (R Z3260 u123 123) u125 125)⟩,⟨Z525,Z1529,Z2649,Z3534⟩,⟨Z779,(R u106 Z1749 106),Z2788,Z3831⟩,⟨Z993,Z2055,(R u57 Z2919 57),(R (R Z4028 u26 26) u90 90)⟩⟩,⟨⟨Z247,(R u57 Z1248 57),Z2462,Z3305⟩,⟨(R Z597 u92 92),Z1563,Z2667,Z3652⟩,⟨Z806,Z1819,Z2811,Z3874⟩,⟨Z1051,(R (R u106 Z2169 106) u122 122),(R u57 Z3012 57),Z4075⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u28 Z1400 28),(R u57 Z2490 57),Z3323⟩,⟨Z699,Z1588,Z2689,Z3722⟩,⟨(R Z885 u26 26),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z2855 u103 103),Z3945⟩,⟨Z1124,(R u106 Z2260 106),(R u57 Z3111 57),Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1184,Z2345,(R (R Z3209 u122 122) u125 125)⟩,⟨Z451,Z1500,Z2594,Z3439⟩,⟨(R u71 Z748 71),Z1647,Z2766,Z3803⟩,⟨Z950,Z2022,Z2901,(R (R Z3999 u26 26) u90 90)⟩⟩,⟨⟨Z179,Z1217,(R u43 Z2401 43),Z3292⟩,⟨(R u28 Z552 28),Z1536,Z2653,Z3593⟩,⟨Z790,Z1754,Z2793,Z3837⟩,⟨Z1003,(R Z2059 u103 103),(R u57 Z2925 57),(R (R Z4032 u26 26) u90 90)⟩⟩,⟨⟨(R Z272 u5 5),(R u28 Z1343 28),Z2468,Z3309⟩,⟨Z609,Z1568,Z2677,Z3658⟩,⟨Z833,Z1842,Z2824,Z3878⟩,⟨(R Z1070 u69 69),(R u43 (R Z2194 u41 41) 43),Z3052,Z4110⟩⟩,⟨⟨(R u7 Z342 7),(R u28 Z1404 28),(R u57 Z2503 57),Z3339⟩,⟨Z703,Z1592,Z2693,Z3759⟩,⟨Z902,(R u37 Z1907 37),Z2862,Z3957⟩,⟨(R u7 Z1137 7),(R u106 Z2264 106),(R u57 Z3118 57),Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R u71 Z1158 71),Z2269,(R Z3181 u64 64)⟩,⟨(R u71 Z363 71),Z1447,Z2565,Z3355⟩,⟨(R u7 Z720 7),Z1603,Z2722,Z3775⟩,⟨(R Z915 u90 90),(R u37 Z1913 37),(R Z2881 u64 64),Z3965⟩⟩,⟨⟨(R u65 Z71 65),Z1196,(R u106 Z2372 106),(R Z3234 u64 64)⟩,⟨(R (R Z487 u73 73) u90 90),Z1509,(R (R Z2641 u113 113) u123 123),Z3477⟩,⟨Z762,(R Z1657 u92 92),Z2771,Z3824⟩,⟨(R Z966 u67 67),Z2029,Z2909,Z4015⟩⟩,⟨⟨Z185,Z1223,Z2437,Z3298⟩,⟨Z577,(R Z1547 u90 90),Z2659,Z3617⟩,⟨Z797,Z1765,Z2798,Z3861⟩,⟨(R Z1020 u92 92),(R u106 (R u105 Z2147 105) 106),(R u57 Z2951 57),Z4050⟩⟩,⟨⟨Z293,Z1384,Z2477,Z3315⟩,⟨Z652,Z1580,Z2682,Z3675⟩,⟨Z864,Z1857,Z2836,Z3883⟩,⟨Z1080,(R u43 Z2229 43),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u71 Z1169 71),(R Z2299 u41 41),Z3199⟩,⟨(R u71 Z368 71),Z1472,Z2586,Z3385⟩,⟨(R u71 Z733 71),Z1608,(R (R Z2748 u113 113) u125 125),Z3783⟩,⟨Z924,(R u101 Z1934 101),Z2889,Z3984⟩⟩,⟨⟨Z156,Z1202,Z2382,Z3257⟩,⟨(R u43 Z509 43),Z1516,(R (R Z2646 u113 113) u123 123),Z3506⟩,⟨Z776,Z1728,Z2783,Z3828⟩,⟨(R u28 Z972 28),(R Z2034 u39 39),(R u57 Z2915 57),(R (R Z4019 u26 26) u90 90)⟩⟩,⟨⟨(R Z189 u67 67),Z1227,(R Z2459 u64 64),Z3302⟩,⟨Z594,Z1557,Z2664,Z3633⟩,⟨Z802,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2806,Z3866⟩,⟨Z1028,(R u106 Z2154 106),(R u57 Z3003 57),Z4064⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2485,Z3319⟩,⟨Z696,Z1584,Z2686,Z3718⟩,⟨Z877,Z1868,Z2843,Z3940⟩,⟨Z1121,Z2240,(R (R Z3104 u92 92) u122 122),Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u71 Z1175 71),Z2339,(R (R Z3206 u122 122) u125 125)⟩,⟨(R u1 Z401 1),(R Z1497 u125 125),(R (R Z2591 u113 113) u122 122),Z3394⟩,⟨(R u71 Z742 71),Z1636,Z2758,Z3789⟩,⟨Z945,(R u101 Z1939 101),Z2897,Z3995⟩⟩,⟨⟨(R Z162 u3 3),Z1212,(R u43 Z2389 43),(R Z3262 u123 123)⟩,⟨(R (R (R Z541 u67 67) u73 73) u107 107),Z1530,Z2650,Z3543⟩,⟨Z783,Z1750,Z2790,Z3832⟩,⟨Z999,Z2056,(R u57 Z2920 57),(R (R Z4029 u26 26) u90 90)⟩⟩,⟨⟨Z264,(R u57 Z1253 57),Z2463,Z3306⟩,⟨(R Z598 u92 92),Z1564,Z2674,Z3653⟩,⟨Z811,Z1823,Z2813,Z3875⟩,⟨Z1054,(R u43 Z2175 43),(R u57 (R u43 Z3013 43) 57),Z4077⟩⟩,⟨⟨Z334,(R u28 Z1401 28),(R u57 Z2493 57),Z3328⟩,⟨Z700,Z1589,Z2690,Z3733⟩,⟨Z891,(R u101 Z1892 101),(R Z2856 u103 103),Z3948⟩,⟨Z1126,(R u106 Z2261 106),(R u57 Z3112 57),Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1186,Z2349,Z3211⟩,⟨Z477,Z1502,Z2615,Z3458⟩,⟨(R u71 Z749 71),(R Z1653 u92 92),Z2767,Z3805⟩,⟨Z952,Z2023,Z2902,Z4001⟩⟩,⟨⟨Z181,Z1219,Z2418,Z3294⟩,⟨(R u28 Z554 28),Z1540,Z2654,Z3610⟩,⟨Z791,(R u106 Z1755 106),Z2794,Z3854⟩,⟨Z1009,(R Z2060 u103 103),(R u57 Z2927 57),(R (R Z4033 u26 26) u90 90)⟩⟩,⟨⟨Z284,(R u28 Z1346 28),Z2472,Z3310⟩,⟨Z628,Z1569,Z2678,Z3661⟩,⟨(R u65 Z840 65),Z1843,(R Z2829 u39 39),Z3879⟩,⟨(R Z1072 u69 69),(R u43 Z2195 43),(R u28 Z3067 28),Z4111⟩⟩,⟨⟨(R u7 Z343 7),(R u28 Z1411 28),Z2541,Z3341⟩,⟨Z704,Z1594,Z2694,Z3760⟩,⟨Z903,(R u37 Z1908 37),Z2863,Z3958⟩,⟨(R u7 Z1139 7),(R u106 Z2265 106),(R u57 Z3123 57),Z4166⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R u71 Z1163 71),(R Z2274 u107 107),(R Z3182 u64 64)⟩,⟨(R u71 Z365 71),Z1449,Z2567,Z3372⟩,⟨(R u7 Z722 7),Z1604,(R u101 Z2729 101),Z3776⟩,⟨(R Z916 u90 90),Z1931,Z2882,Z3979⟩⟩,⟨⟨Z87,Z1197,(R u106 Z2373 106),(R Z3235 u64 64)⟩,⟨Z493,Z1510,(R (R Z2642 u113 113) u123 123),Z3496⟩,⟨Z771,(R Z1658 u92 92),Z2772,Z3825⟩,⟨(R Z969 u67 67),Z2030,Z2910,Z4016⟩⟩,⟨⟨Z186,Z1224,Z2444,Z3299⟩,⟨Z579,(R Z1551 u90 90),Z2660,Z3619⟩,⟨Z798,(R u43 Z1773 43),Z2799,Z3862⟩,⟨(R Z1021 u92 92),(R u106 (R u105 Z2148 105) 106),(R u57 Z3000 57),Z4059⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z1388 u89 89) u92 92),Z2482,Z3316⟩,⟨Z656,Z1581,Z2683,Z3691⟩,⟨Z865,Z1865,Z2837,Z3884⟩,⟨Z1102,(R u43 Z2230 43),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u71 Z1171 71),Z2329,Z3200⟩,⟨(R u71 Z369 71),Z1487,(R (R Z2588 u113 113) u122 122),Z3386⟩,⟨(R u71 Z736 71),(R Z1630 u64 64),Z2753,Z3784⟩,⟨(R Z938 u3 3),(R u101 Z1936 101),Z2892,Z3987⟩⟩,⟨⟨Z159,Z1204,(R u43 Z2383 43),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u43 Z512 43),Z1520,Z2647,Z3515⟩,⟨Z777,(R (R Z1734 u33 33) u42 42),Z2784,Z3829⟩,⟨(R u28 Z975 28),Z2049,(R u57 Z2916 57),(R (R Z4022 u26 26) u90 90)⟩⟩,⟨⟨(R Z190 u67 67),Z1228,(R Z2460 u64 64),Z3303⟩,⟨(R Z595 u92 92),Z1560,Z2665,Z3635⟩,⟨Z803,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),Z2807,Z3868⟩,⟨Z1032,(R u106 Z2156 106),(R u57 Z3010 57),Z4067⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1392 u92 92) u123 123),Z2486,Z3321⟩,⟨Z697,Z1585,Z2687,Z3719⟩,⟨Z880,Z1869,Z2845,(R (R Z3942 u26 26) u90 90)⟩,⟨Z1122,Z2241,(R u57 Z3106 57),Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1182,Z2343,(R (R Z3207 u122 122) u125 125)⟩,⟨Z440,(R (R Z1498 u89 89) u125 125),(R (R Z2592 u113 113) u122 122),Z3425⟩,⟨(R u71 Z745 71),Z1641,Z2760,Z3791⟩,⟨Z947,(R u101 Z1940 101),Z2898,Z3997⟩⟩,⟨⟨(R Z164 u3 3),Z1213,Z2392,(R (R Z3263 u123 123) u125 125)⟩,⟨(R (R (R Z545 u67 67) u73 73) u107 107),Z1534,Z2651,Z3545⟩,⟨Z785,(R u106 Z1752 106),Z2791,Z3833⟩,⟨Z1000,Z2057,(R u57 Z2922 57),(R (R Z4030 u26 26) u90 90)⟩⟩,⟨⟨Z267,(R u57 Z1254 57),Z2464,Z3307⟩,⟨Z602,Z1565,Z2675,Z3654⟩,⟨(R u1 Z814 1),Z1824,Z2815,Z3876⟩,⟨Z1056,(R u43 (R Z2191 u41 41) 43),(R u57 Z3014 57),Z4107⟩⟩,⟨⟨(R u7 Z338 7),(R u28 Z1402 28),(R u57 Z2497 57),Z3331⟩,⟨Z701,Z1590,Z2691,Z3756⟩,⟨Z894,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u109 109),(R Z2858 u103 103),Z3954⟩,⟨Z1127,(R u106 Z2262 106),(R u57 Z3116 57),Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1189,(R u106 Z2366 106),Z3231⟩,⟨(R u106 Z479 106),Z1503,Z2616,Z3463⟩,⟨(R u71 Z751 71),(R Z1654 u92 92),Z2768,Z3806⟩,⟨Z954,Z2025,Z2903,Z4002⟩⟩,⟨⟨Z182,Z1220,(R (R (R Z2430 u103 103) u107 107) u109 109),Z3295⟩,⟨Z568,Z1541,Z2655,Z3613⟩,⟨Z794,(R u106 Z1756 106),Z2795,Z3858⟩,⟨(R Z1017 u92 92),(R Z2061 u103 103),(R u57 (R Z2929 u41 41) 57),Z4046⟩⟩,⟨⟨Z285,(R u28 Z1347 28),Z2473,Z3311⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),Z1571,Z2679,Z3663⟩,⟨(R u65 Z843 65),Z1844,(R Z2832 u39 39),Z3880⟩,⟨(R Z1073 u69 69),(R u43 (R Z2196 u41 41) 43),(R Z3073 u64 64),Z4112⟩⟩,⟨⟨(R u7 Z344 7),(R u28 Z1412 28),Z2562,Z3351⟩,⟨(R u7 Z713 7),Z1595,Z2696,Z3761⟩,⟨Z906,(R u37 Z1910 37),Z2869,Z3959⟩,⟨(R u7 Z1148 7),Z2266,Z3158,Z4167⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
