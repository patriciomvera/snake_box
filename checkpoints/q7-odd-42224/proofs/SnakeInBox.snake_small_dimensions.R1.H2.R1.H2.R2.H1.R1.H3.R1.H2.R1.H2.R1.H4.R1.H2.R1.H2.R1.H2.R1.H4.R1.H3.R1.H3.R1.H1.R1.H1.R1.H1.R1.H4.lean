import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2459842 : Store4 := (node (node (node (node (node (lf 1161964990027055108) (lf 34638576148511) (lf 9076870068535266394310) (lf 3359079)) (node (lf 1237015) (lf 5436448837) (lf 62129856929895) (lf 10469531676)) (node (lf 123156108116112) (lf 122610110881991) (lf 141304224768221) (lf 16912449600)) (node (lf 16040583343) (lf 139103053652125) (lf 3260711) (lf 139653412798566))) (node (node (lf 1155085) (lf 46734412161093) (lf 13282160193960349040712) (lf 3424633)) (node (lf 14698127515) (lf 663631) (lf 9372026984762365821102) (lf 11543273516)) (node (lf 11208532105) (lf 53332287332425) (lf 210015244501054) (lf 138551887888456)) (node (lf 12684927125) (lf 140202833862815) (lf 3522875) (lf 12684927125))) (node (node (lf 1695889) (lf 127008023060679) (lf 16040960235) (lf 3473791)) (node (lf 8117414157133615890572) (lf 62128917192721) (lf 9445818464107209818288) (lf 1695798)) (node (lf 128655344107691) (lf 123159866687688) (lf 141304291786976) (lf 16913129596)) (node (lf 1126003273486385306) (lf 123709890961569) (lf 3490121) (lf 1126003273486385306))) (node (node (lf 11879587985) (lf 114912455598217) (lf 139104127639781) (lf 13422362648)) (node (lf 35736342749213) (lf 119311307530437) (lf 17114783975) (lf 125356808634426)) (node (lf 1433647) (lf 53332555767837) (lf 3211535) (lf 138552827412566)) (node (lf 139100906021037) (lf 130307766132933) (lf 3490135) (lf 139100906021037)))) (node (node (node (lf 4630585349) (lf 140200551866527) (lf 9076870068535266164902) (lf 3457387)) (node (lf 47832447049751) (lf 5167947789) (lf 62129856897071) (lf 116558702215196)) (node (lf 55528357404707) (lf 9076798002144061571222) (lf 141304224653533) (lf 15301640259)) (node (lf 35737416605713) (lf 53332690034775) (lf 3391789) (lf 16912449656))) (node (node (lf 112711552868493) (lf 55531042086981) (lf 132506789404873) (lf 3539321)) (node (lf 120409073901723) (lf 1712335) (lf 62129722695761) (lf 116559775957036)) (node (lf 1908913) (lf 48933972287513) (lf 141304358756543) (lf 14362001487)) (node (lf 170428463505430) (lf 9371954918371161129118) (lf 3440961) (lf 170428463505430))) (node (node (lf 113261375897744) (lf 57729796874311) (lf 16040943787) (lf 10469212167)) (node (lf 6375596059) (lf 132506252353737) (lf 2023651) (lf 15435874358)) (node (lf 33538393350157) (lf 6241869851) (lf 3252619) (lf 123159530176596)) (node (lf 35738222026781) (lf 8302034753247350751392) (lf 3342667) (lf 35738222026781))) (node (node (lf 1237141) (lf 745549) (lf 132507057823949) (lf 14362001432)) (node (lf 53328528777241) (lf 119311307415701) (lf 17114833147) (lf 138550948364346)) (node (lf 7449468971) (lf 139103322218715) (lf 3375385) (lf 131956428636256)) (node (lf 16980091037) (lf 1044961022799544484) (lf 3277151) (lf 16980091037)))) (node (node (node (lf 319495) (lf 1441187619047702576) (lf 57731273498697) (lf 3342703)) (node (lf 10330573015638421454868) (lf 14832771277) (lf 69826438291503) (lf 126454307012636)) (node (lf 15369347237) (lf 1777753) (lf 1153060609606910172) (lf 13893173320)) (node (lf 11879702701) (lf 69825498701855) (lf 3359031) (lf 11879702701))) (node (node (lf 112161729937549) (lf 125908377247941) (lf 16175145189) (lf 3391869)) (node (lf 85837127663781805736280084) (lf 1712209) (lf 13577312605488242360368) (lf 126455380754476)) (node (lf 32438613270563) (lf 66526963769369) (lf 9445881521099197104318) (lf 15301640271)) (node (lf 1414164371881812010) (lf 12986944728738600517712) (lf 3547567) (lf 1414164371881812010))) (node (node (lf 3288473609) (lf 99135754527527676485877768) (lf 62129722712109) (lf 983047)) (node (lf 10805829783) (lf 14430150867) (lf 1859795) (lf 17046683702)) (node (lf 90673421238057828838834188) (lf 16846135515) (lf 3350935) (lf 14228062292)) (node (lf 35738221912093) (lf 9445746396616225063072) (lf 3211601) (lf 35738221912093))) (node (node (lf 115459056910484) (lf 1695949) (lf 132507057627309) (lf 16107044888)) (node (lf 35736342700049) (lf 972894631594852500) (lf 17114816747) (lf 1695808)) (node (lf 11879702699) (lf 123709890928845) (lf 3490073) (lf 126459138850916)) (node (lf 35738356244535) (lf 61029942616103) (lf 3375457) (lf 35738356244535)))) (node (node (node (lf 40133852209157) (lf 1441187618913386528) (lf 66528037642341) (lf 3482023)) (node (lf 32437673631771) (lf 13758931085) (lf 140203907735783) (lf 139648446742556)) (node (lf 56628540203047) (lf 53332287348761) (lf 1153060608667254972) (lf 125357748158536)) (node (lf 16174686353) (lf 123710025195735) (lf 3522871) (lf 16174686353))) (node (node (lf 647215) (lf 1630279) (lf 7449976939) (lf 3359103)) (node (lf 103914654638235) (lf 53331750395921) (lf 132507192074417) (lf 139649520484396)) (node (lf 102816082665643) (lf 123709622509769) (lf 141304359002337) (lf 16107823216)) (node (lf 105016045559979) (lf 12986944727638820388896) (lf 3342663) (lf 105016045559979))) (node (node (lf 5436219409) (lf 119311039013063) (lf 68726792429613) (lf 442392)) (node (lf 12819095703) (lf 1761491) (lf 991317) (lf 13893058618)) (node (lf 8707655931444491223180) (lf 1810525) (lf 3178761) (lf 125358687682646)) (node (lf 12685107373) (lf 128658297356515) (lf 3424597) (lf 12685107373))) (node (node (lf 46730922074117) (lf 1925327) (lf 139104127393965) (lf 94568469331996)) (node (lf 123705863938193) (lf 1540282755513507910) (lf 16846119099) (lf 15301640256)) (node (lf 12819226795) (lf 139103322218653) (lf 3391773) (lf 139653278580836)) (node (lf 35738356211743) (lf 1612349146718330918) (lf 3490145) (lf 35738356211743))))) (node (node (node (node (lf 872488965) (lf 69823216705591) (lf 9076870068535266394278) (lf 3457383)) (node (lf 30238650343447) (lf 6241787981) (lf 69826572574827) (lf 109961632350236)) (node (lf 2617548835) (lf 135804653084887) (lf 141304224768189) (lf 17046683712)) (node (lf 1450033) (lf 8265136760400524181660) (lf 3309863) (lf 16107110512))) (node (node (lf 24740152582149) (lf 55530505183301) (lf 132506789404901) (lf 3449251)) (node (lf 120409073885339) (lf 647239) (lf 9372022478413690945710) (lf 109962706092076)) (node (lf 1450149) (lf 66526963769429) (lf 1720444884026638398) (lf 139651399532616)) (node (lf 12617810068) (lf 140202699612375) (lf 3350935) (lf 12617810068))) (node (node (lf 1433759) (lf 117661570236615) (lf 15906726115) (lf 3506559)) (node (lf 1302559) (lf 101553901283135817486237712) (lf 9445818464106941382832) (lf 14227767350)) (node (lf 128655344124075) (lf 123159866671304) (lf 141304157569248) (lf 17046683727)) (node (lf 1126004372998013082) (lf 123709622460577) (lf 3195211) (lf 1126004372998013082))) (node (node (lf 14027071633) (lf 8560262142083443769540) (lf 130307900350637) (lf 647192)) (node (lf 35736342749209) (lf 121510330785989) (lf 17114783959) (lf 126456320278586)) (node (lf 3288719399) (lf 53332555702301) (lf 3244303) (lf 139652339056726)) (node (lf 139100906021021) (lf 130307497435301) (lf 3539287) (lf 139100906021021)))) (node (node (node (lf 4630618117) (lf 105015844126878) (lf 1908841) (lf 3211631)) (node (lf 14362591383) (lf 7315628109) (lf 69826572574767) (lf 117658213859356)) (node (lf 1417381) (lf 9076770979996205891734) (lf 141304224653501) (lf 983107)) (node (lf 62126769446957) (lf 69825498701915) (lf 3457327) (lf 17046683768))) (node (node (lf 112711552966797) (lf 117111747322053) (lf 16175145191) (lf 3187075)) (node (lf 14698373275) (lf 1695943) (lf 13577312605488510992464) (lf 117659287601196)) (node (lf 1044931881714614408) (lf 66526426865689) (lf 9445881521099734106334) (lf 14362992726)) (node (lf 170427993604118) (lf 9371950412022486253726) (lf 3473729) (lf 170427993604118))) (node (node (lf 1140957193) (lf 44535120437257) (lf 15772442795) (lf 14362001415)) (node (lf 6375596055) (lf 132506252353681) (lf 2023635) (lf 16107044918)) (node (lf 59927477755949) (lf 6376087579) (lf 3285391) (lf 125358553464916)) (node (lf 68723839311931) (lf 9445746397716005191840) (lf 3391821) (lf 68723839311931))) (node (node (lf 1269909) (lf 745551) (lf 132507057823917) (lf 15033171992)) (node (lf 35736342732817) (lf 121510330671253) (lf 16980599019) (lf 139650460008506)) (node (lf 7449468967) (lf 139103053766869) (lf 3408153) (lf 15033368672)) (node (lf 139100905906333) (lf 1062975421309026468) (lf 3293535) (lf 139100905906333)))) (node (node (node (lf 581639) (lf 1441187619047702560) (lf 66528037642343) (lf 3375473)) (node (lf 10330573015638421454856) (lf 15906513101) (lf 110620845065368920025317422) (lf 131951865233436)) (node (lf 1368103) (lf 53332287348821) (lf 1153060609606910140) (lf 116561655005256)) (node (lf 16174686383) (lf 69825364418591) (lf 3408183) (lf 16174686383))) (node (node (lf 112161730035853) (lf 116561924391109) (lf 15638241481) (lf 3416479)) (node (lf 85837127663781805736280076) (lf 53331750395977) (lf 13577312604388730732592) (lf 131952938975276)) (node (lf 58826892337187) (lf 66526426767385) (lf 9445881518900173848766) (lf 15302516836)) (node (lf 1414164371881811994) (lf 106389051217826615441096736) (lf 3162439) (lf 1414164371881811994))) (node (node (lf 5435957257) (lf 99135754527527676485861384) (lf 68726792478765) (lf 16912449543)) (node (lf 12819112095) (lf 14698586323) (lf 137455464104146) (lf 12482773050)) (node (lf 90673421238059478307602444) (lf 14832853147) (lf 3449251) (lf 138552693194836)) (node (lf 68723839311917) (lf 15504023779) (lf 3244369) (lf 68723839311917))) (node (node (lf 1220629) (lf 1794253) (lf 139104127590605) (lf 983064)) (node (lf 53328528744465) (lf 990909030104334484) (lf 17114816731) (lf 14227767360)) (node (lf 12819243183) (lf 139103322218709) (lf 3522841) (lf 131956697071716)) (node (lf 35738356244511) (lf 57731273252903) (lf 3408225) (lf 35738356244511)))) (node (node (node (lf 40133852274697) (lf 565315) (lf 62129454227529) (lf 3252619)) (node (lf 50031738724379) (lf 15906611405) (lf 140203907735727) (lf 11543167020)) (node (lf 10847144907794593103878) (lf 66526426882121) (lf 2089087) (lf 126457259802696)) (node (lf 1548453) (lf 140202833862875) (lf 3359035) (lf 1548453))) (node (node (lf 9961593105864873607174) (lf 56630687899719) (lf 7315742763) (lf 3383707)) (node (lf 103914654638229) (lf 62128917192777) (lf 9445818464107210014928) (lf 12482723894)) (node (lf 129205167038635) (lf 123709622493385) (lf 141304358904033) (lf 983119)) (node (lf 105016045559963) (lf 123710025212121) (lf 3375433) (lf 105016045559963))) (node (node (lf 10805715085) (lf 128107132035271) (lf 68726792233005) (lf 12482723864)) (node (lf 14966579351) (lf 1794259) (lf 1024101) (lf 116560715481146)) (node (lf 8707709976289488486540) (lf 53332555817045) (lf 3227913) (lf 126458199326806)) (node (lf 12685107357) (lf 1876069) (lf 3359063) (lf 12685107357))) (node (node (lf 1286293) (lf 1925339) (lf 8855504637150434525356) (lf 10469425180)) (node (lf 88521290514576) (lf 1540282755513507862) (lf 2072701) (lf 15435874368)) (node (lf 16040452267) (lf 139103053717709) (lf 3440925) (lf 131956831289446)) (node (lf 69823350956087) (lf 1612345848116068390) (lf 3514795) (lf 69823350956087))))) (node (node (node (node (lf 1409359877) (lf 69823216705583) (lf 8781695141208057757862) (lf 3506535)) (node (lf 47830836387863) (lf 7315529805) (lf 62129856929839) (lf 10469629980)) (node (lf 2886000675) (lf 9076798002144061571270) (lf 139105067180253) (lf 14362001475)) (node (lf 35737416622125) (lf 9298167940976811278492) (lf 3326247) (lf 138554572243056))) (node (node (lf 24740957921293) (lf 55531042054213) (lf 128108608659657) (lf 3473785)) (node (lf 12550660251) (lf 778319) (lf 1974385) (lf 11543371820)) (node (lf 1351817) (lf 53332287332377) (lf 141304358953151) (lf 14227767375)) (node (lf 34638307581975) (lf 140202699579551) (lf 3375425) (lf 34638307581975))) (node (node (lf 1695903) (lf 126457663258823) (lf 16846266603) (lf 3539327)) (node (lf 2214846491) (lf 132505178579145) (lf 9445818463007429755056) (lf 15033172022)) (node (lf 1417261) (lf 1794139) (lf 3195139) (lf 17047347326)) (node (lf 1548349) (lf 141302345441441) (lf 3244363) (lf 1548349))) (node (node (lf 14027202705) (lf 8560226109437932765320) (lf 139104127639725) (lf 1695768)) (node (lf 53330676293663) (lf 121510599237829) (lf 16577781975) (lf 131953878499386)) (node (lf 7449485359) (lf 68725987057693) (lf 3293455) (lf 125359358771296)) (node (lf 12684992669) (lf 1062977070778040516) (lf 3211615) (lf 12684992669)))) (node (node (node (lf 73735) (lf 139650795946142) (lf 62129454243941) (lf 3285391)) (node (lf 48929945346069) (lf 100344827939109294114897932) (lf 69826438324327) (lf 123155772080156)) (node (lf 15369347237) (lf 9076798002144061472918) (lf 141304224522429) (lf 16912449603)) (node (lf 62126769446929) (lf 69825498701911) (lf 3178801) (lf 139654889193596))) (node (node (lf 94568470151309) (lf 125907840344261) (lf 15638257865) (lf 3219847)) (node (lf 1286173) (lf 1827023) (lf 13577312605488510992432) (lf 123156845821996)) (node (lf 1400875) (lf 66526963769417) (lf 9445881521099734106302) (lf 15033172047)) (node (lf 1396149973036613654) (lf 1843297) (lf 3506497) (lf 1396149973036613654))) (node (node (lf 5435957261) (lf 99135754527527676485877828) (lf 9224444023324234498218) (lf 15033171975)) (node (lf 86441664369572614550798358) (lf 8265082710607389065360) (lf 2056419) (lf 983094)) (node (lf 90671650296583557193433100) (lf 14967087323) (lf 3293443) (lf 126458065109076)) (node (lf 33539064438813) (lf 9445746397716005126304) (lf 3457357) (lf 33539064438813))) (node (node (lf 1269911) (lf 876623) (lf 139104396091597) (lf 15301640216)) (node (lf 53328528777233) (lf 990910679573217476) (lf 16980599003) (lf 13422362688)) (node (lf 7449600047) (lf 121510733455517) (lf 3424537) (lf 138553498501216)) (node (lf 1135011022429847708) (lf 1062977070777794724) (lf 3318163) (lf 1135011022429847708)))) (node (node (node (lf 1122313) (lf 11806208975238779502624) (lf 62129454243913) (lf 3441009)) (node (lf 10330573015638421438472) (lf 14832738501) (lf 132507192090855) (lf 10469965852)) (node (lf 30239724199971) (lf 48934106603545) (lf 1153060609606779068) (lf 117661166649416)) (node (lf 11879686289) (lf 105784551419033653416149022) (lf 3424567) (lf 11879686289))) (node (node (lf 647185) (lf 125358017413317) (lf 16175145161) (lf 3506557)) (node (lf 85837127663781805736230924) (lf 62127843418185) (lf 141303419363565) (lf 11543707692)) (node (lf 58827831877675) (lf 123709622509781) (lf 9408965512754617893054) (lf 15436734566)) (node (lf 11584834534455803985946) (lf 12986944728738600517664) (lf 3211591) (lf 11584834534455803985946))) (node (node (lf 3288604689) (lf 114912455614661) (lf 62129722662957) (lf 10469212184)) (node (lf 14966595743) (lf 1745107) (lf 1024121) (lf 109963645616186)) (node (lf 103915728511117) (lf 14967070875) (lf 3547567) (lf 139652204838996)) (node (lf 68723839311901) (lf 15772459235) (lf 3342673) (lf 68723839311901))) (node (node (lf 15944596496389) (lf 1925325) (lf 139104127590573) (lf 16912449560)) (node (lf 53330676293657) (lf 990910679573102740) (lf 17114816699) (lf 14362001472)) (node (lf 16040468655) (lf 123709890928797) (lf 3277083) (lf 15301804132)) (node (lf 69823350956091) (lf 61029808136231) (lf 3440993) (lf 69823350956091)))) (node (node (node (lf 9740205138888510980100) (lf 581699) (lf 66527500738633) (lf 3375481)) (node (lf 1270064574955225115) (lf 14832738445) (lf 140203773485287) (lf 102266124582956)) (node (lf 15436464295) (lf 48934106505241) (lf 210015244632158) (lf 131954818023496)) (node (lf 1548437) (lf 123710025195679) (lf 3391803) (lf 1548437))) (node (node (lf 1302673) (lf 98530627489893313900199942) (lf 7449960491) (lf 3408255)) (node (lf 8117414157133615939732) (lf 53331750363153) (lf 9445818464107210014896) (lf 524342)) (node (lf 102266259734699) (lf 123159866687700) (lf 141304224686305) (lf 1695864)) (node (lf 1126004373065261226) (lf 123710025212113) (lf 3424585) (lf 1126004373065261226))) (node (node (lf 10805715081) (lf 128107668906183) (lf 132507057873125) (lf 524312)) (node (lf 14966841503) (lf 1744981) (lf 1024085) (lf 117660227125306)) (node (lf 8707709974640019669132) (lf 53332555816989) (lf 3326217) (lf 131955757547606)) (node (lf 16980091067) (lf 13134568226422339960868) (lf 3424599) (lf 16980091067))) (node (node (lf 1745045) (lf 128657491869900) (lf 9298240007368015970476) (lf 102265050841116)) (node (lf 123156108132508) (lf 1540279456911376406) (lf 1711436585126035516) (lf 16107044928)) (node (lf 12819226791) (lf 121510330736797) (lf 3490079) (lf 15436021862)) (node (lf 69823350956079) (lf 131407277777123) (lf 3539297) (lf 69823350956079))))) (node (node (node (node (lf 2483101701) (lf 140200551866543) (lf 9076843046387410583718) (lf 3178857)) (node (lf 47832447000599) (lf 5436448781) (lf 69826572574823) (lf 13892812828)) (node (lf 1351717) (lf 8191327264458147414166) (lf 139105067049149) (lf 15033172035)) (node (lf 62126769446959) (lf 1826911) (lf 3309867) (lf 139654083887216))) (node (node (lf 24740957888517) (lf 55530236715013) (lf 15638257893) (lf 3506553)) (node (lf 14698143899) (lf 909391) (lf 62129856716849) (lf 13892943916)) (node (lf 1908901) (lf 66526426865737) (lf 141304358887615) (lf 14228774996)) (node (lf 170428463505446) (lf 8265145767599913156766) (lf 3408193) (lf 170428463505446))) (node (node (lf 1695919) (lf 1646665) (lf 15906726059) (lf 196615)) (node (lf 2214846487) (lf 132506252353741) (lf 2056439) (lf 15301640246)) (node (lf 59926672416811) (lf 6376104027) (lf 3227907) (lf 117661971955796)) (node (lf 35738222026797) (lf 9445746397716005191888) (lf 3260747) (lf 35738222026797))) (node (node (lf 7674638256168252833928) (lf 647245) (lf 139104396091621) (lf 14227767320)) (node (lf 35736342732825) (lf 121510599237781) (lf 206716307046488) (lf 12483231802)) (node (lf 3154468903) (lf 123709890978005) (lf 3326223) (lf 126458870415456)) (node (lf 16980091053) (lf 1062977070778040484) (lf 3244383) (lf 16980091053)))) (node (node (node (lf 188423) (lf 11806208975238779502624) (lf 66527500755045) (lf 3309935)) (node (lf 10330320810210796666888) (lf 14027432133) (lf 69826438324271) (lf 125354795368476)) (node (lf 1876133) (lf 9076798001593970114710) (lf 139104127525053) (lf 13422420040)) (node (lf 11216124826914795126800) (lf 53332690001951) (lf 3309873) (lf 11216124826914795126800))) (node (node (lf 112160656195725) (lf 125908377215173) (lf 132506789388489) (lf 3375485)) (node (lf 51129237020685) (lf 1958095) (lf 13577312605488510795824) (lf 125355869110316)) (node (lf 32438747504683) (lf 53332287234073) (lf 9445881521099733975230) (lf 15034081376)) (node (lf 1531963) (lf 53332555800657) (lf 3522881) (lf 1531963))) (node (node (lf 2214731785) (lf 99135754527523827993837576) (lf 1941613) (lf 15301640199)) (node (lf 10805829787) (lf 8855378520966094717072) (lf 2056403) (lf 16912449590)) (node (lf 90673421238059478307651620) (lf 14832853203) (lf 3326211) (lf 131955623329876)) (node (lf 68723570860077) (lf 9445746397715736690848) (lf 3178833) (lf 68723570860077))) (node (node (lf 1728667) (lf 12175328519692063703106) (lf 139104396091565) (lf 15435874328)) (node (lf 53330676293661) (lf 990910679573217428) (lf 16980598971) (lf 647232)) (node (lf 91277957943850287122169894) (lf 139103053766813) (lf 3473689) (lf 139653010145376)) (node (lf 1564735) (lf 1892455) (lf 3342687) (lf 1564735)))) (node (node (node (lf 13745036271621) (lf 1441187619047604256) (lf 66527500755017) (lf 3457393)) (node (lf 1269787) (lf 15906480325) (lf 140203907735787) (lf 138548935098396)) (node (lf 56628540137507) (lf 66526963769431) (lf 1139548160517701820) (lf 123158724870216)) (node (lf 16174686381) (lf 105785658223678075989245982) (lf 3506487) (lf 16174686381))) (node (node (lf 647199) (lf 125358554284229) (lf 1925227) (lf 3539325)) (node (lf 88521223397525) (lf 62128917192781) (lf 132507192107217) (lf 138550008840236)) (node (lf 10994736874783114616866) (lf 119311441764553) (lf 141304359002353) (lf 16107044943)) (node (lf 1414164371814563866) (lf 12986944728738332016672) (lf 3227975) (lf 1414164371814563866))) (node (node (lf 5436088337) (lf 119310502125765) (lf 68727060930605) (lf 11543085080)) (node (lf 14966579355) (lf 14698602707) (lf 991333) (lf 12482895930)) (node (lf 8707709976289488486564) (lf 9224371956933029675162) (lf 3383707) (lf 123159664394326)) (node (lf 68723570745373) (lf 15772475619) (lf 3391829) (lf 68723570745373))) (node (node (lf 46731190542357) (lf 1794255) (lf 130307497500845) (lf 17046683672)) (node (lf 53330676293649) (lf 1761367) (lf 16846250171) (lf 15033172032)) (node (lf 11745452199) (lf 139103322218701) (lf 3326235) (lf 138553766936676)) (node (lf 35738356211759) (lf 1612349146718330950) (lf 3473761) (lf 35738356211759)))) (node (node (node (lf 13490069641) (lf 1613893) (lf 66528037642313) (lf 3408249)) (node (lf 12550643867) (lf 8707854109071898083468) (lf 8855513644349823500462) (lf 11543248940)) (node (lf 1368229) (lf 66526426882073) (lf 210015244632126) (lf 13422755912)) (node (lf 1351829) (lf 140202833862871) (lf 3440955) (lf 1351829))) (node (node (lf 1433745) (lf 98531217785703672605851654) (lf 1630363545496281130) (lf 3441023)) (node (lf 8117414155484147122316) (lf 62127843385361) (lf 8892402629997261095088) (lf 13422362678)) (node (lf 128654538801323) (lf 119311374647496) (lf 141304291885280) (lf 16912449615)) (node (lf 1126004373065261210) (lf 123709890961617) (lf 3457353) (lf 1126004373065261210))) (node (node (lf 14026940553) (lf 119311039013061) (lf 139104396091627) (lf 548888)) (node (lf 1318945) (lf 12544200349672429617172) (lf 827477) (lf 123157785346106)) (node (lf 8707709976289488437388) (lf 53332555767885) (lf 3162383) (lf 14362280022)) (node (lf 103916399599773) (lf 130307497681093) (lf 3473751) (lf 103916399599773))) (node (node (lf 14295474325) (lf 1679437) (lf 1957999) (lf 10469507100)) (node (lf 123156108132496) (lf 12617996333166656798742) (lf 141304224768237) (lf 983104)) (node (lf 16040452263) (lf 139103053717661) (lf 3227943) (lf 138553901154406)) (node (lf 69823350956063) (lf 131407143526567) (lf 3391845) (lf 69823350956063))))))
set_option maxRecDepth 524288 in
private def p2459842 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x234626b8778919f07a443948cd81de1fd2465c1310a9d232608881a2918f13a4462c4d90f15230e21183e6900b20141dc48c185760ee245fc1c9117917162e2826e917b039c10948bb824e068a45cc32501ea024245bc321044a0b7a45ac43307cd171e21383e68a9709bc2a585c6805700ac0af48b389ce024431385718bf615c23d4c4cd07aa1ea428847b38f6615b20aec1e102760572457c33309cd22b640a8513052a2162454c36b1159176e31d85da8d0708c417642e389ae1a3c08782e309b21a2426b868f11521a441178683082e139c199865485c7136434484d70d1e135434b8687115e0fac26484cd09a20b8c458c07d05e522be454869109b21a2426b868f09aa1a5c343846708c211cc349827d0f62104c169881d05d922b616982f2915322a426b810f0d1d22a626b868f07a622b445484e691570f4c117842507d122a626b868f07a6136434484d50d2e1a1c45483730f621a34230832d11560faa456c4d90d12135c34784d50d2e102c1f483e7045e119c341841f0d2522ae11786829153136434484d70d1e135434b8687062222a4345831f0ca922a61e984e505a2134c17684eb114f13b4118827c914b125c451c45f097522861cc82d70609227e16c8304913b064c024489b88ba22661ea83e4912f10d4262489588be224e236827c9123063416084b2911f1104250818102f606f240ac5190a2a117c23688148203090442284d1080d03f607e803d0201013e028804f042d223612780530499222e3a7853d0e91176631185d89113080c0d44887845e0f92442c4cd0a2d220e120830e910301ac0d1487f821e21ca43ec47904f921ee1ea827c90f3170c1374877821e068a43ac1e9021621ce03d81a290e3071c3744209840e0824024486f8df2119c37e486d8a7221ae1cf84e30a5d21a6101870290cf07bc0fd8863037d21961bf82d105dd218e27784f50f1921861c6852090bf033c42bc1bf0382034c42b463983c614522abc5570c72148242ec1ef0429216e26a875290b313ac40ac4ed04f9180640a860090af05e4024485587a60f92429c11108ea0f9a2bcc6330af12146087822f08ce0fb2427c46707cd213626c866690970a5c14a8510909313a4288484783e2083a422c24109ca0c2a421c4df0ee9210626483e6907f135c336483d89aa19d241dc22f07d120e60b980d3009120de26c86b48bff18cc2ff4835825a0702419c4d90ee920c62378512905f0b4c177482d8772154e2a985f49057144c28c84eb0f6120a61cf882789c60c22412c5a70b1318cc2c4480380fa20622ebc3b91006175a411c4750a252086086843302550e761ce8356903f01f40d1481d8622139a40dc4d90ce5206616a80708c1b14e437b45818c1a16023fdc7fb04211f6623087d8902f1fb42f848158c76184a409c2030a4116462c8863b0ad112062448481102300ec13785610c5a170a170c4d105c20fa2407c2130f7a06a2406c37505dd202e1bf8514901313a42894807876a20162d685f98bf617e2318c631100718cc2f944ff89fe1c8426a871e90030b4418547ff8fda184a3fec487042a1fee3eb851e8ff301ac0df47d78fae18e22ccc5550b311fde1b080ef07691fb631d86388f7313bc26944ff89fe1c6426b871e89ff1c443dc871f09b21c4c27f87ed0992132c087866107d60f9c376840b08621c743fb850d05d6068a3fbc4d90e26145c0e281e703d20674351868305de062c07383110feb08643da84e68fe7188c31047ed8e221c7c26c871309fe1ee435f86610fda1c7429e85370e2e1c8c376833101ea07ec218810f07ce0b8c1e985170e361fc60e282130fdf16942d485570aa6164431c8621034e147c1f884e68fdb1984388871f09b21c4c27f87b90d7e1bb43f6810f0a721c5c19880f505c6145c0e281e703ba1a8c36a818b03e2083c2d485530c42139c205841307ce0f4c38d42e38f620f541f582e309a51fb639184a50cc21c4438f84d90e2613fc3dc86bf0dda15040fd83730a2e07140f381e90d461a0c0c580e7041e16942ab85910c72069c28f811308fe121c38d87eb87a6109c20147b98fd61ee438947eb8e2211cc230827d0a161424169807d05e60f8c0d147e98aae176c17d4501890e12b227fc4cd099e13ac27684ff0a0209f411883eb033e0bca3f3c2d106111f961bf85168fc707ec043852103521f8631f85958c4616523efc2fb0fbb18fc3edc6230bb91f66239827c8faf18ec2d247d5863e1c523e9c2d106091f4616a82ee8f9f00ec00e855f0c5615622b3c07f0345154601d85510acd1f361b283b482b711ac08883e68287050c0ad47cb8b4e1f2631986308f8f1eec30e47c585b6134a3e1c3570f8301b418747bf8c7618023dec5a50f7718ec2c847b989b21c7a3dbc2130f6b18843d9c6230b511526000803b0a8a18b42b04547800215242a345af8aaa16ba3d8c36b06f609f23d7c08103511eb631985d68f5708cc1f247a986d20ddc13e47a7807a00fc10547a580e6068a0dcc179037204f23d1c2cb0332130a2a7c26f0b9200042a8854e80bf017c095458d8076063c2af862b0b191e8626a87208f3f0dbc1c0827c8f3b046424483f88f3702241c782fa8f330adc1b183b88f2f0c5c19886688f2b08bc17647938f261dc420987728f271064207877a8f231b9c35a87830f1f071c0f8818b0421) (ReplayFast.packedGroup 6 0xdac32d86bb12ca0ccc29e853709ce1b7c375862903f616bc4b449178daa107c48b86e507a6263a4cac65b01ce0ccc3fa4993834225924c8c32d1199229e4c888a705e5264617983e30a2d263e218884e931b07e4072821282ff162c2d5417d82fa05fc296417782ee04fa439c09f037d18ee46e88730c7522760cc889c931700642a4489f873e227a2ebc5d7116d2626043831f035a261e2cb85c105f5261611787ff07d1260e1cf87d28fff134417845c98a3a1ffc2554577871a147204ec1b1036610ec04e85770b91260648d81aa90e717042cb47e183ca21ca240c4b3095a0b0415b848083e721843f088dc82b70f4c0ad40c7818e032c1da40c583e6084c06281b28403020c1004681892e13c429546498c921a044084979873e25e24bfc2030a3d06de10181b6891f123c28f497d86661c4a4bdc2a1054a0ec2327c7310e12193c408497986720f2a4bbc2d709a525d607388d291071394441497381e215324b8c1c711a525be071821292db03a44594201840206a24b5c74104f925a607a821292cf1c9c13e496588ce1442449c9611125258e2b7846d0df9258623384730e7209f2449c7730e66224a4afc0f50fe92166332885892bb0724077821292b70d6c1da400d801e0034049460d8c1a1c0a4acc9590f0e14f43b749598a7214dc3b4495785420a9c258428185060a0416f495583ce07a433c49538fe6139a4a8c2a1054a0eda396c72d0a7a1cda4a7c7030a6e1bf24a6c4750a2d252e07180cb01212526102848b0a3d221644283ea8b0311fc201457583e2084c2d287bb0b361fb444481a7036206cc4a385210a3e020c0b581050696027408d85810ae9251e0fa8920928b121c28e4943876e129c29148158e7a20524a0c22d084a0f9249fc097070e0d5a49ec7ff095924ee27584610a2d24e60fa88be926f07a428a493583ea2182499c441093d24c607a80e70d1924be200840702fe12823eec7dd05f124b623f84ac925707d410889298fae2482493c2bd0566161a492c3d30aca162c25984b1089e11fc1f28401043e248e11c824c9243121c28f491f8a9a16dc11f491d88de146243ec73d10f9161e1c58391102115be378827c826f15942b740018002161c09b487d8a2a146427584ed10f917a62f483949237165c48cc5c105f9244e0c584b290f321e433c81c70cf923ae1f483e7052e08ca43cc1c903a21a72416c4e1093a1002383c4cf05dd1936383872d0c9a1522165c2cb0a7613123eac5510bdd18ce489827c8c5b241c1be809f04fa13dc0df461b8c361cba315c7970eae0c7c335462389f20d5a30dc3170e55186633b83330e45185e30b87d50cc1185e18d83330cd11826301866b06661c5a301c331065a19822fdc3070612139412245ed87aa134a2f5c29b052e0bca1cec4f9015606fa054c2d309f202a41b3839c881313e405581c0880b101426484088bc30cb441645a389da23aa121c2ab048509161558244847f0a8c11f423d854608f211fc21d047d08f610e823c8b0b168c2c245778b4615da2aec5a30ab900ee2f6803a800317b400045cd8bda17aa2bfc61b0afd16de30d85b68b9718b443c45458c5a15122afc62b0abd16ce31585b28b7b188c2de45638c66158a2cec6330b3903362fd80cc8b8317ec2f045bf8bf6170221fc619087d0a3630c828c82df18640b7458b8c32185a2bec6190c05159630c85be887f182421f428d8b9a0a322b1c5cb051905be2c5816e819b15f4066403b8aca00ea2afc55f007515362b1803a8003153400048e1801e2382137c2a704dd20b620f882c90570744415488f855e223a42fc04510bd1f3e00687ce8c770c5431d410189ca0402475c2d311d50576232815c914b14dc452411b8022046a161c2a10585124e1538492872f0a941cb4395854a0e5200ec00d003908fe009823e847b004c11e48ff855e23fa167c2a9059d0b3615482cc91fb05dc08e449f855e127a1d4c2ad0751128615784a087570ab41d543a7855a0e9a251c2af094505ee0bd88fc922f1b8c20b86d4922b139412084008c77021c17d45458a8a00022d8c3870a6916862d885a08b3718ec2cd483980c220e2305c3870aad170e1cf82c906720f1a137c26f0926170c316860a86a30d441a6852e922713dc09d81bc92230a4414d84c0921f11ac1f6490d89ee111c0de490b89c614d23f5c4e50fd50c36235810d07d90c1e18384cb06192426191832b0cd5241e1a88353037d241624c84c2920704d40d849018826107c38d4533869e0d3418245318a66131c29845dd87a6177247fc3d307aa128a47ec449027d23ee04f80bc8c43188431186148ab7186c2ad45dd89c2126420045538aa6177247cc4c708da144247bc2f305ea0b441a045c98b9209ba47ac8dd0f7a084a479c1d903451ece04987b3043123c6227851691df0cdc43248ed85a20cdc17748eb86d60d5a474c449097d239e10981f10dd520b615d84e7105a1882472c1f1041e238e3de88dc91c3020c2a448df81ce1a6246ec0870351236e19788c091b301f43aa456d8c4615b246bc1f1117d1ec6274874509d6231c3aa87b110b2133c11888b091ab01f4177457389ae1e2a2aac5550ae5234e0c587f4834313a40d0878a8ac3158401d482b8662062c46641a189d22344274874509d6231c3aa87b110b2133c2668473046220ac17981a107d5)) (q (ReplayFast.packedGroup 6 0x129413c86a708f6062c08781a300e614043a2853906461cbc07a8217012207bc043890b0e55140613b86f10d4e062c514827104a2011c02282790a3608340de81770c361cd42098500855f07c410840418c5216bc02082ad89b21c9a020ca290e8209dc378827106fe0dcc343872f01de0ab4020825103ba2172020c68714521d0413b8047008209e413886d90392211c0c1818b0d4e079c0178142855b28a43a0837f0d0e1bc41b9872f0a12141436c895d055a0abc0f781f51459211e42386c08a0b28a43a085050a1e0dfc34386f106e61cbc077827710bb207c3538a3b0316074442e412184ee104c20c873502421cca524c0f511a50aae13b84a505560ab418382d1066a0c3c271854092170ab4157890a924f03dc0c682188553135c3994007800e1f3a131c2ab055210cc131491785aa245a090c427124e0aac154822f024222aa3f0c10b0fc128c603d8a388e7308ec17c461b884e249a081c10303550c8e30d84e3064509de39e84d70e6628c439c82a9055e09dc21884ba84ef28c439e84d70e661ce45248a4b11861cd4138827704f213543a081e913c2077436c86f109b21c9c29b853d0e8a1cbc0fa895d0b521fcc21883ed108208bc1918711082e139a525c73d09ae043c3994a498e7a135c39984d50e8213643938a310e72292428b8431021e068c17583ec94931cf426b873309aa1d0439c84cd148f043c4c743238e5e0aac15683110c360c8c3e98726948b13bc521c1dd0a25290608588f2947f042c0ab481f8216207a51ec1f112b928ee0238279027e06f251cc11111e528de08589c2946b045c2a2489f89c6227a519c3ef023928c639e827704f2135426b88930e8128be2e5818503121582516c5310e89098e11782629457039c4724a2989aa1cf2513c59d0b25289604088b2944713bc4054a218a260a6c28a4a1f8f161dac29d8782806302f405f805b0061287610181a6943707ac23a8a1989da145a50bc3e7086608ca50ac379118e1452261c4c3052612f2509c45d092e1302482c4231209284622e83e6941f117c289455792d2155c2d24a0d88d211744b545918b2206a2505c1ef03e214bc27a86d48b03044c2c046238146188a504c4d107c926e60d0897586d61442342c1450d0904de00d8136924f0aac15784048903255c24047e9871a1fa2342c0ad12e904de1978136844f086c11342ff863a0bfa324c2a5124d08de4dc823689070a9c2414389854a0e222c3c2a50b0d175e19485d68c63075431844718d0a1922015c471005509ee27c827a93a3138c4e848c387a6230a4a0c3d31281217e01e885e90ab119c42a496188c22582416c3d71059277e353827c857b1cf413e425189ee277a09bc2bd01e6094409b8092940f04ec0e04a05845e0bc2501c4650a25267e0438319133d28060ee851493cf1d1413e439d8ea20b443af427b815609ec1ce89e703810976187825d061127fe1178899886622624fec4610a2527ee11a82f293f30b5417949f7843e0fa24fac2d909a527ce15e80f70771153e15e83b6844f088c113854e93e30e3417c49ef89be1c9a24fc4e90a5e14ac0c0849f04ea09ec22085110a2607a41c142ff8476021c17f83f693db07a432a463186ca03bc3184917922e0bc2318c3b90c6213f2248c1fd0922147a4f5c4ef03ba06fa427c10f109d27a6379818b0d51279e0bc813e86270c4c4f2874906321d1a4f2c325062a1d5a189c6670cd60c4c33446e783ba1b9c0fa86fe915b119c4568513099a0faa4f1c39b09e614ba4f0c68704f91f6639e87d8912b1cf444a49df89de13e44b5497789e6138c4bb41cd839a06ca4eec2db00d60d5a4edc35d07160ed24ecc4cf05e5275e2bf854c93ab0e7c271830490ab108c42a415b8846056a4e9c38108da145a3cfc49507ae100a132c6d90f3d00ae0cb802a8243048413245dd884617724e8c39f0a7614aa4e7c49909c214ac06e852c939b03d410c49c78bb6271a147c28f0465272e043831d047626024e4c521102e0ed24e3c08704760bf24e2c0810bf5203603f880c927b24f428f49c383ca159a4e0c921090e24f24dfc211043226340fb80f710210e261c783891021122e2ed82f88907122c2418810937b03a43e649bb85a21e522a9c55305f12656206848707ed0bfe4ca82fe937308cc2398295136f145c26683e6936b0aec1db49b380d20c2a253c4a70a3d26c612683f70f7e16ea4d7c1fd030e085a4d6c2d105d91f7611d87dc93570f5c26949a986d60bba0bac4c5097605d425148ff898a12ec0ba88fe8fd30c644b487e90b49180630084b0934f115425649a589da0dac28a46018c020fda302c6050b820be22ebc07701d20d842eb499d89d6144a4bac87912e91b5636a86e709b226724d1c79d11c1268616884d2933f03a4048499d80fa1b6a36ac6d50db61364373499b8fda21824ccc4670a2622b426683e4932f0a541f649958b8218120bfc17f0431245e17782950469212e4258234914f07e42a446d58daa1b9a43dc081070e17ea36ac6d909aa135c37486e10daa0dfc0f4893b03460b5445346d589ae1b8426a86e90cfa1b4c43b81c503ce1a7436a88a903ce1a740e2810f0cb6039c43d82f305ea1344188898f07d21b9420588d290f71b64287837b10f60faa36ac22f04621b540878917021e1b644ca818b0dca263c26683d504fa) (ReplayFast.packedGroup 6 0xc944ad80e5076a0ee41c3838d05620acc2d385a90b121eb42b684d90e161c7c3af84350bee1ad4026827f05720a1c142828100e601e402c86d5038e147c0a9815102ca152202cc4ef055a29840d182bd024623a403681c0809b1c2c55180f515960c94247805300b2013404a809300e601e40408a610daa071c28f8153029a10e446545f78216065c237802b02ae23a45168a1885670c9407a83b905620ed41c6838701ca256c5518acb094a25a410b8aa103061364385871f0ebe123c21a827f0566071c36a84ef055a0af4474809f03810ace0728aa3031d0a3640d80f515960c9445b85fd0be617dc2d787ad12d2085c26c87330d6a05240a58a9113921e941598221051922de40d80f515960c941da83b913e60acc26c87a58e1629cc3be884f15091cce399810b0eea1e9445b4ad1838e061436a864909de0ab421b89d305792b362338431097d063e0c7851e836b1c7c3858521070e0e343af8a670ba2145c53588950d6a0ab41ab86d5012e071c0da851f026a05a42c345d1871a1d7c38584cd0a3e29cc23f8acd0ef9123e16185d10b9e172c247855e959f0f545164acd88522452565c4d90ca1250e10b818d12851576004855c91d3117c47442ad86de0ab2564c06d133126de233810f086226da2eac4730a2d157619282df07720254029828104960b0c00e855d0ba918e627786389583147c5608520958f00540954a6992ca29a442a4ac588ca04ec0ab4ac386be0adc1dc4943842e163c1c8894295830e442414abf87aa0f9a55ec45f04f92aee1c084790a2d28be1c5852092130cc44848666937f263451789be957313543c64a87899e13e427b8a86956f18743f6894694530f545144ab589b21daa559c4d50dfd26a616989a89563109c1f4415d88ca078409d815d02ae065401747b78f6e0b8a557c4d70d8d213e215884e955b13743c44aab89ba2aa626c87889227106c22a82bb1225213e1e9884e954f09141834aa5890e148a072c39101c9063e10b83b902ca063a550c0f7042e01641dc4733821a11d40f58aa1145a13ac1ea8733131e1502551c2a7054a148a550c9b70a3210c42a04a9f81de2a760e88212953703bc0ea821295331eec3f681a910f721ec2904a978f5e2112032c06509792a5635b81cb0d392a4e0ee86d4940f24a44ae458f8906147a190c3211181129e04f8a0704f9063e02c803b094e163c0c74a9181ee062410b4a8f80a60ee24e8c36b13a12a362128a8b87a6214a007c00f002206b2544ca711276133c2768a8792c60bca529c47514a529fe02a8a7e9193079c46446bb83f607d435d4a8590861d42530c2d914c115962b2862495071364540c4d70e951cbe1b5872e94ff01641db495b8716256a53ec10f14f7135c3b24a7989ae1dc253bc4d514eb135c3bb4a738a3e1244246858694a713bc52949f1843a27c43824a718a2e1454233854094df13643a9454f81da153a536c1e11299247e151891e94d30a545344a6b8a2a145c237854081cb03941da4a698466215249ac95d0fae24d2533c4cf05ae299644a851694c713ac4d54a1994320af2432c07f10c9298604f8070908f14dc4234a5f88c60faa52ec4f510e5296e09a88ca94b311a422e82bc94af13cc1d1852a80cb01941664a5583de084a529c1e10a251526098854894a312ec03284bc949f0dc415e48478bba119c42a824304aa211a526c4f312c5292e2f68962947713a429c852a92fb0cac4be4a2d86de0e0415e4a2988c20faa511c469057927be27885ec93cf0bbc12b82f293c314dc28a49d186f609f24ddc2630ee6107438e4263883e106438c412185ba0484131482d89e6258c1f4461b860a26cc41683a30c360bba4ccc0bd017e034402d80fe930f0dec1b589e692d70cd44d68963846209f2485c37b08e62122456c23108ee0fb244ec51514420dac15e485d8932274242bc33906e626ea425c5390a761e12423c499085212ea41cc1eb1299202e37e845f12c51fe629b89648f53126c02447458342202a3a0c74906f21a2239ec3d3021a0fa239ac18b13991cce0f588228e5f0dec2b7437d85a20df2020c04111591cae02089988e4f010444e427d808209f2316c0410c5918ce02086328e23010441c420980820822378c0410f511b6602088568093010402446c18082241c13e46a787a608c426984f709f20af2155c2ab0d691a1e16b87d88ccb078c511462386d6186e1bd82bc8a0b212c176437d866e1e52191c4eb09da0af2156c2d70c450aae43e837706d20af4154c4eb140509de354894d0e9509c63a8869506fe1e22131c7530d2e0df41b6896a82430dfc1b5837b13c1010639e82ad0e7a048402087110676098a020c73d04ee107c02083330cc9010639e804109cd048633282710e7a0484131c26305510486332873d04ee0104090872b066e1c4413cc41f115d0486188873d00820bdc1a0812109cd09c6388873d04ee107c02088ae808f0e344c3404180821cf2022c31d138d010631485af04ee1bc402086c1008a1b640f8878f0d4e1f8434388bf0cc901163608a290e82011c022827104a2077428b851504f2042c4a688f30e6601cc155820d0ff10aae33286f10c52155451487410a720c8c39780f501220204043872b055627ba280c0090f9d09e6332844f14521d040ee827104a21bc436082770c4a162c31485550b5e))) (q (q (ReplayFast.packedGroup 6 0x206c07380ad0efa00ac17b86cd03f61cec3288aab0a3613bc0ee80090652063432286410b5e16642be84bf042e26bc0c1818b0d6a042c47981a9010615442dc823d132a1dd44a6847500d506362e786cc8013206c03b80e70efa121c026873b0ca22aac28d82dd0b9a06340c3818b0d6a173c322863d0c8215543d6857d0a02025404185610aa216e41fc87cf047a00244ca82df0a921dd21fcc77d0e1619440ec8019146a0fe22e7c1fb124116462c885008b9b206c07381fb1252085a015c75f15561b3440d8087062a07ec1af85690a021a540f482dd0b9a00ac0d145cd8d9a206c043831503f60d7c2b48501050d0ae615c8a1c8293109c54540f781ee05220a6c31b0fb903ce079814c82bb09d40ae41cd8a7a07322c7c1f5126916360e48a2a83d707ac55d41e183c22b122c3c3d31561160e009891e8567077c159458189d227822b5c4270e79158e1b78a1a8abf0eb4484455d89c6295a2acc46714190a6614c823487930e641e4454986b22532280c0e700ee02420c8c191009112fe078818d042d129e085828711e5123e0ea86b50daa0a1c51c44398906020c0d4441588e6277a1cac45f07230da413e435f8f7623721adc0e312e50ae60d8811b820a046a159c4a709ee09f2154c0f100361eca119c1f503921ff20a8c10f02a1087644a82bd06ee14420e6c81506ee0da415e88951339032649e85a50b56166c3f6858b039a1484259809b01920afc15a848282a314f40a8421b8316269a0ecc77d048e102c20884150eea1e0c29e846703b208cc13a82c702e9076629e843108ce1bc41f240eb83a203ac0c48214831f08741fb415188ce1bc44c740e5814a0122026c0071569008e3468931153900363dd87ed143a160428f400789ba0aa440d8aa9001a001c01181070345001e26e82a910362aa426c800703b207a436a821b0369001e1438073103603d4154832506c21364003818302a2085a003c81b064a03d4154807306c2013428d802309ba086c0c780ad15522b2c083870b0e761b5435a84ef14d601ac23780070f0501ae0af8157053a00bc09c806b007a08344f5400d83ce07a426c86b5031e06d2003c32501ea052400689af0abe15644e4838b000e17c42fe85f30fda15543d6851f012a039416f400781ea0c940a4800d135e0c8456189430c8a1554003809483b307740ec81db0d6e063c34b42a98d76008c26e81fb03de041c36781dd051b22044f5428983460a1e03d86948047146c16e8022850311ac262402380462aaa125c5790ad508a61ca85cd0b0508861c085d48047008c55a421b86c201dc0fa80f5064a054445f40238046206c0f481dd036a079c41b86bb031f0d8403b80f5064a063a0dac4d90d29063e54f8151829a00362d685f901ea0c94026800c829b16a42d6856d0bf22a3c04a4149831a0b04402821681cb086c004848304420072026c3911391003619283b912b616942d385a90fda1eb42b68325001a2a8c04a82df0502086c0264023804607ec04ec4d90d99014e08581a28057043c54240238046136434a8361103601dc328870b0e7603d4192802b03a22a7c2d285a70b5216b43f685790f5a15b42fc80b505be02544ad80e507720a24012804d84962b04247402b8046136434a8361103601dc39d80f5064a00ac3c1804d0c8a18f432185af0aaa1eb42fc89af012a0b7c0728aa1009f0c84280404d89b200ac3c185410d6a008c34a8361103601dc328870b01ea0c9402685a90b5a15b42fc809512b603941dc8ac30a3e014c241404d8d2a24e436a84ef10462a12015c02309b21a541b0881b00ee03d419284a50056191431e86430aaa1eb42fc80950aba0b7a015c4a50046136434a8361103601dc328870b0e7603d4192804d0b4e16a42d687ad0ada17e416f809512b603941dc8053050200aa026c4a509b2008c34a8361103601dc328873b01ea0c9410b804d0bfa155404a804f1392147c1c881650b19013634a832501ea0d8407286510e76063a015c24b091d008e40d802b0a82136439d870b0ca21e0c02686b5031603d419282170b4a169c2d687ed0b1217e44ad8ac3013a0d6431c85190daa113c56081c70045027619280f50b5a17e4561895b0b4a1fb407283b90582163a026c87d055228b2015c81b009a0d6426c802b0d6a027432285af12d2071c36a84ef00b3016428b409d809a0d6426c802b0d6a1c2c39d835b06be206c56580ad02921c7c2908861070e0e443af814d0b4a169c2cd8589036a06240a886d5038e0274011c153029e008c52d414d870e25a454881c70ba2053436a41498d6a0d6407a8325048e0d0c2908861070e1d7c53385fb029216a44b481c70daa0546277814d855a29920a4c08106b215b404880731591016613d88948057042c535802b0645013640d80f515961294192804d0c8a18f432185af0f5a17e44b482171542254407283b5077213641c3838d05621d7c0a4871f086a21d435a81c7030a1b542af84ef0b9e274c161805900e60a020a4c38d0ebe1c2c1c3873315a21ad2026c81b01ea0a3402685fd0be616bc4b4821709b2060c38f843510ea1ad454881c70292052c0c286d509de274c0a68521070e0e343af82ad112a0af428f847f097e0ac42b1821f045222643ba414d8e1603d45658325139221841c385870ebe10dc15682bc809b2a8c07a8acb094a) (ReplayFast.packedGroup 6 0x123c33980f50a7e0d943e6857f0be217cc23f85db0f920bec27e8081089e115c3c1842f07ca12ec03e881907aa0b1405582bc845728dc34a42278ba2001c033818d8676048a098c131067610bc443812508ba13da098c33b09a20f5427b8794824b0b543ca41238866043c03e898481fb0b5446a40e583b621fa033caad0ea101664e68825029d011e176822b04f900ce26888d480570d7c3b0401783f62a92003c0070e3e194438585f70ce6146c015876b01ea0cbc0c683f505a21b340fd80170eea04c408780330daa072449c85a50b5a1eec2cd87ed0ab617e450e81b10366148428f8167012e0e1c21e86490b460ee43ec835903460ba4442403389de29c40d1862305d628a200bc18d07ea1b34015876b0e3e1cec328870b0ce600cc36a80590d6a042c00b85670d29005e0fd832f01ea072449c85a50b5216b43dd859b0fda16f42fc8a1d0362148428f89db020a059c21e8047044e19240008799083610e400b825280b300cc36a83f50d9a07ec00382d100561dac38f873b0ca21c2c33981c70c2216942d485ab0fda16f42c5852112260e2c023403387ea063401585f7000e13ec28d84ef00b202b401986b5021629ac0ae862280b30b7434a827100fe2b245304033828a06341fa85f709de1b340fd86730e3e00ac3b5832f01ea001c328870b015a2a7c07e85a90b5616b42b6858b0bf2244c3c1805906b20dec31183b5077210dc1c382b10c92058417381a3024e048c092803311d2019c07281c085cf0b4403982e7138a024202cc5f709de063402c413185ba13ec34a827102610636015876b0bee001c0ee86e703ce07a436a86b50d2a06341fa82d1153e16943dd87ed0d9a287444485210a3e044c040838708fe1fac3be8245140e0c3c3c184c9148d0fd6015804d0ea106362fb81e90d2a079c35a81dd0daa1b9c0e286730e3e00ac3b5832f01ea1cec328870b0eea2a7c2d285a90b5616b42de858b0bf2276c48986cd008f1fb428f85210f760cbc0c68a1d082212441fa848d022e1a1a015c5f7000e0bdc01580470bee03260048638808f17dc0038a8506e60b442ba402b8ea20e741b98574800f011c36a80c90a361d7c2fb84fb00561dac003858f0ea21a5413881e9026301fc544402b8bee03242cf802b0ea20dcc09886b508ea04444a681a3110a0ba415c41318bee167c0e68783008e1b540fa875f0ce6071c0c58131042118e60a887828b3f19cc2fb81e90d2a039c0e280470daa07d43af8213026316941af86cc808f1c7c339875f063a1a9c02340c98e3e19cc3af831d0192011e3b586730d9a07ec043804711b903262fb871f0ce61d7c18e873b0ca21c2c35386d503ea2a141b980c90a7a073431c81c503d21ad434a80e70d9a021c47288dd030a06242ca85970b3e15c40d881b3012604c404c898a81932a1435386d503ea1d7c339878301921b3446e87bb0b4a22fc3c886950de3042c2b340c983ea1c7c3ba841b0bee19443858673038a079c0f486b50d2a062c22a80e701920852353c5f70ce607740e6878300561d441b986f10d6a062c35380df01ce1a5438cc07f11f51bc60ee881e8d4f1d7c33986cd03f6238c10b46878c92089c12642b9899e13ac27682b88c7b01fc0f481a28c73079c48e45f78ba21c7c36685f705ee2ab43a8839d03f61e2424786510e16043c30885a50b521eec3f685bd0a42147c1c3847f03522a640d3808106220cd4089816b0ed61fac3be8245091a24841fa83f1061e19243c1824d099210c44fb46118ce625a4109876b01ce1a5419a880c8bef1b340fd86730f121744247871f0ebe043c55687510bee1ad41af85a50426039c4e186948bef1d44339873b03f6123c043810f063a19443f188dd0726164c2cb87bb0b2a16742e085a50c7e0bf410982110a3e08ec07380f10316061434a803b0b9a183c36a89030925123e0e5848e8aeb0cd446a448f83a6123a1adc33505a226b41ad85748bab01f451c45d183b21e222e7c695146e1d422e6c1db0acd161614c82f28aeb0ce42ba446988d20f922bfc38d0aee205c4de457585a222842f6896a8ab71fb43dd887b111115260fd80870fd113e61ea8a1089ef0d9c52744a789de29b21fcc53d12c90f26169889486b71a9c1224339899e13dc27c82b992c60bb20ecc4db0ee9004e20b840f0e310046009801107f502de26c84dd016e1e220c6c7bb0b361fb450e81b10a3e05ac21e82b90926161430840b780121e0c02681511085002626c84a515561b34026802b031a1a5405b80090c8a16bc43a87908013206c55586cd009a00ac004818d0d2a02dc36a83ef12920764114c8750d69076636a81fb0e7619442528145038e1e442ba85a506b61eec2cd857f057102de34a81e909de076407c86d900da02dc53041d986f207a4467819f11f5063600483ef00560bdc366804d075a07ec40d818d0daa22fc0e485a50f76166c3f6820103662524290809b04520ae20c6c00900562aac42184e507a6109c08787b90d0e0f9a00ec5e70ab60072004c0090d2a1b343be84a5031a1b544a386450b5e1f843c8418d95561b3402680090d2a0de40f4877d090e00ac0fd851b05ba13bc28b844f00d6062c49086450c8216bc2c58217095a12bc06f81d9081a0ac438f877506720f243ec406b894e1ad2004c77d0d9a07ec40d80090daa251c3eb88be8013)) (q (ReplayFast.packedGroup 6 0xaf405b88c7014e0a44237850f04f50a4655680b7118e290a129c77d062a1b34144821d155a02dc463825b014e1dac1b0870b0e760cac03b80e700822884236829104a6012e10785a50b4e16a43dd85790ada02d404a800300960f92129c4e3016e2ab4463852b093614bc16e81dd041603641298343154d0c56144821d070e1dac1b0832b01ce201c07380410425029e2718515109222542ae82d70746126c1ab852f0376029c1054287861e0974122421d8512087426c825b80820c54366421d89b202dc144821d1556231c43684e3073e28ec0c085c30526167c105835906ee0da406180d9057a0a1c220849d0d9a0e7c55582dd0aae0c44194889f079e209c38f825b04aa282454245578efa1c2c39d807701ce01040f386b50316083c2d285a70b521eec2bc87ad0ada069c05a82df012a0464025800b0aae1f3a2e1c0b7118e170c0ee828685270a4c42445c386d20b5c1ab81bb0a29087626c8289008202dc3668783155a231c10e83158ebe0c542c8c0870b210876271839f10ba1a0410e83690aea1526122829489870b1c24c842b098614c425d87110a910a4e271886d073e0a4c0698a3b0302082a149c4e310da0e7c4bc87a714760f3425b8292859f0b34260429585ae0e8c3e1429385260b3a144c041052a0a2449887b70d290a2626c82888b7b2584449845f0ee50a2616e8a8505122aaa2d8c517159e0f9a144c10f03d20a222cfc0d3041515fe0f484dc852b02dc5558539052a06d22bdc4d70d1d15d629d85c28aaf006c00c83e4835b059c0d6454985360f32195c32b064a1daa020c041016e2312028c0510f9d0c8e4da801b06450e4636f81f10d8901065558041072207bc26c8395838a1a540e481d10daa0e5435a42ab838a1a543b581d10a720aaa0e6c76b039a1e0a1c8c4d907221b540f886cc89bb14dc40a851306de2252247c4b1076e11fc2d8439593d6042c440439183de01040e28a5c86471f541cb4313828a05ea125c1f10d9d01060208aab09b2092a143ca210a26110415e424b862a07bc14383130a721b343b581f10daa27ac0ee8097064603d403b8501049602c2189c0b7118e07bc36681f10daa07740de8a210a2a144c483844705790ab60f38822852b07a450a4287810e1b3204ec5391429010602081f10139010626e81ef05ba1524020832b064a1b543c4828707220c4a143c86d0ed5013e1d182ac80831b5402084d90ebd010614a81ef155607740208a5d126101060208aab052a13640f789eb00da025c3b586cd0e7607dc0fc828700ee0d84058857b0af215b42ec85a70be6025416f8927009d0a1e34a828714c10a5626e854903de0a541c8c7610a72077451085130a2a06f42238390852b13742a481ef10d614e4554404189ba15240f7839500820c944f286d50aae1da2058c36101610106020826589b21e0a020c1ef09ba0a542718549091e1ba429b80410a5a01dc24b867d04ca24da247c1ef09ba0a542a4804100ee138c26e81ef091e14dc0ee852d0a2a28842ba448f891e1a5a14ac5490ec21b7429b81dd0b0228842898907157901060f784dd072a152436a84df03de13742ab80f509c60b7414a80410eee14dc0ee852d0b0215d624b86c08083043c555853703ba010214ac4e3052a1ddc29b81dd14410a56139810f0862156446183e707da134414a822d01921c841a182450f121dfc20b8a250615155e271876d0a6e0774297852d14420e8c24b827c872b1524425886b0ec21d7436e81dd1442144c1ca85808a9313a427a86e888371ca420d427f8e16194439d82bd04fe2042283c40b07cd124629d852f0a5a0e843d4448f83b629721c5c0ad0715123613f827c88371c1432588108717106c1c5843990e61a5220dc1db0d290e2e27a878a8647297434a42ed89d613b413e42e7952a074c438422788ce29120f0c0b70e9604ee26b800680e320f4003404d94ee001e113804d05ba13ec28d82ed05ce0dec311837304e20c8c00386b508ca144c2a0807103921b5409d8197147d01c633986cd03f6089c02682e706e61dac28d82ed06f60c8c31180070d6a1194289854112d216942cd8465032e042c0ab81e1025a06c436a4007809a19cc36681fb044e0b9c1b9876b03e60b741ce837f126213ec138835903a22a7c2d285a70f7615e400380b5016601cc04b87af00e1001e003804d05ba1b3433981fb044e0dcc3b581f30ebe0cdc27d8271153e16943dd838b0efa1cec385802507eb009c1f2c1a70352046408b88e085cf013400386730d9a07ec1f2876b03e61d7c19b82dd05cd0f960268007067603f21dcc2d311a90e2e3af839d152d0bb60e286cd03f619cc02682dd044e001c0ee86d505da188c1b985070a1e1dac2a489690ebe0e742d283370f76166c3f688890362147c2908081025a11fc1c3838b08990bb636681c50ce6013416e800705da1dac2a4875f073a0cdc46a438b89920c22176c007009a0cec366822703ba1b540f4869503f619cc16e89390b4a1eec46e82e7873a2352162ca290c45032627781dd0a2d01363a8804d044e2a14064875084a7060c44b422780ce001c2e8812300ce17443c4848f0ce6089c3b58007066e1d7c1c6855700ce001c2e8822f03de07d436a85d50d6a094c34a807f03b60b5431682f284a7089c3b58067000e0cdc3af838d0a360c442e8822f0f12) (ReplayFast.packedGroup 6 0xdac3118895086e125c28981dd0daa16340f8818306be13042dd85f105620ecc1268223071102c63af8087047604dc4e5811702320eb429b80030ea21c2c39d865109d202c41af8569133e01cc03a89a90a8e22542a688490186188c1d38680815f14dc27484e3014e0dec1b58623112a125c34085130a5a0e940ee87a70e4e0b3a054c0030d9a1dac0e680791526039c0e881f1101d00563c4801503b1027624c84e1073e157434084c3057901de271839f0aea1a0427b405d8ea21d7c1ce833513a9005600e80030ea21ad434a81d101ce1e24366870b0e7619440878015089e115c229845b0f06017421884f911860fb43be8963068a01f404e85c5137e068c2d285a903da1eec2b680ab1032020404881ab00ea045c2a340158d6a074407386cd00061d44385873b0ca200540c582190b4a169c3dd87c909fa0d641b2876b00f206a40fb81f903e21b540c6871f00ee0c743af84e306b501de07381d1043216a42b685a70b1216943dd87b301220aa400c80af0ac215140818152802b043c35a81d101ce1b3400187510e761e0c218805d06ca13f431786370c6a16bc2aa85f9153608644c681ef03ee07c40c186d5013a18c41da8387015201dc27184e10ebe1df4043899f012601d400a812b0226272c028407789f201dc29a817b096a070c1f680ab12c502a615880030ea22414505877d0992138c41d875f138e1c7a04ec311065e048c38f405d80061d440878783086213e403b851b0ed6287c02e4077899a20b202ec0030ea204c438f810f086213e427b86cd00f202743be80770992132c271884107d21d7c4b1831d04760e6c1ab809700ba1b540f881b3144e237202ec39b015201743d182090a610176393849b096e01241e6805d0256044c4c0407780061d44098809d0efa043c21880c703de01da04ec5dd10ba090a03bc71f00061b3403c875107de09140cc875f063a0d7c2b485a50126083c00a80f6809f0d04282401d803a13a427d80ad00061d4435a827100ee02740e281c70daa01fc0be885f009e03fa071c4e90ff1027603b876b01ea000c3a880ad09f609c436684e9126e01fc0f485370a2e1e0c22787350316169c2d585890b16027436a88e50ebe0e7443282f3066e1c7c48987750fb20f7c4bb4077800602b427d827109d214e449b401d80ee1ad4366878900061d4407a83ad003a1b540f881d301ea084c2d287bb0b3606cc04b80030ea201fc3d78818803b01fc0e980ad09ea076c2e6810f0872027c40c877503de266422c821306b2007203bc0030d9a1dac03c87890d6a074c3a8837500ee03c407181cb0daa07c40d485930f7616743e485a5036206cc1088791026a04bc0a3809709fa0d2426d877500fe043c21884f9029e09fc169839b06ad072e001876b0ea20dd403b80df02f9066619a898282fb076c38c414f899a133c27983e70bd60af207bc183025605f408e40c78a5a278c24884970332288c165407780ee1b5417380030ea21b343b581f106ea084c2d287bb00fe23743af839d066a0bba058c1ef141614b41c3847f05fd02760ed85cd020e053c04f883480f31d4404080870ebe0e7419a882880ef000c3a8851b0ed60dd40ed807f07160824027c09f009d000e05b8003118901ae110893b04f9016e26b8772809f02fc02d80bc800713640014041904e095c187400380d602c40018041009e1a5415583250d9a01dc2c8875e80ef000c34a81c90daa074435a810b038a068c0ae80b7118e072c15583ad05ba138c03b8209032a007c03c8479057a0e8c4bb89dd0a1214ac24f83fd07fe04aa03cc4e30216068c0ae85130a520b6403487b9104e0974441830f04ae0fb41ec4077872a000a027c0b100d6091c39d80b7118e000c0e28041013a13743b5832b0f061b3407a804f0ebe021c46e863b0b2e1eec1c785710b4a22e40498217097e01e4063404f816208a405b80b100060714463806b05ba071c36a804f150a043c21987d90b6101ae001806b0daa071c0e486b50fc21a52035c0b10e3e0ca405b88c70006071416e86cd00d61a5415580e700ee07441b083ad0d6a0d0c0e5878305760c842eb85fd0eea15540a48501048a020407b899f0ebd03de00181c50d2a074435a80b7118e0aac0e587830576175c3ba882301ee14a418341cb8a6e20c207bc0030d2a074435a810b038a0a32035c0b10e3e02dc4638003038a0104056809d0afe01ac3b58783031603d410b85ab0b16244c43f877481e70b5c1d18308816302c43c440c7830e1f3a058c003009707540e981cb00d61b52001c4d9016e000c3c5401d8f9613f2005c8070425000e26c8003051201dc0738041016e1b3410985a70b5216b42bc87ad0ada17e40258783155614e4195876b0a0202543fb8361133e03cc05880cb016a230416f834b072e002c00e404b8a6e2ab2001c4d9051208743b58361065601dc0738041016e096c17b804b0f0603dc10985a70b5216b42bc856d0bf202c405a8501012a23041da80c700060d2c00e839680970a2410e8aad04b602dc46380ad05ba029c0258499139e15741c187271221012e3668289043a1dac1b0870b0e760cac03b80e700821df40258289155a096c27183150d02094c15e82d7016e231c295849b0a5e060c148820b01b20c3c1438309048a0964262846710850a461448aad04b6138c18a868104a6)))) (q (q (q (ReplayFast.packedGroup 6 0x84c0d381b1018a058c02a89d70235067e03f81998e9a000c337418d8cde1dfc0f486fb0006159c3a6417b8c3a139a0bcc331063e0ccc3b3875b10ae1c6a041c4e1010505be1e985c682630d9409840f781ee19ba0b4c4d70d5d05660c584e70c4212ca0a9c9a904f90006000878a829f0bcc0a3c5eb04690506101855a826f0c041214133885e1caa098c45703ae13f207bc007020603dc18884d509ae19d4336837307a60ae408481230c2d042627289a081ef03dc33581030212045433a81e903ba195432d858f03ea19a44ae84e5066e09042d2860b0fa50426003883d020603dc28d810907a61094117888710aa11cc230854110b2274428a4109907e001a07bc1150cea042408180070a3602d441f8a71151224ec276819f12c603da05ac103000e066c0ce80b5107d04763788654821319ac084811589aa001a084c3590206198433a837f13a2195433a80ef07ae001c2f0867109ae291c3364103816e199a07bca2913a22214538847310b1033607780c783a2086205ac2d51192068c32b81dd0cb6031c17988d5045e0c4433080cd07be119c3388673083e02d2066c2d50346232432b80c705e608c442c822f0cc2235418881dd0cb607a432a865d0ce603341e9866f082e139c31485af0cb207c43c7895d0ce20fe433540cd85aa068c4648657018e2354339831103ba196c1f3840b016b139c31485af0169031e0f486550cba0d641b5837b06e609f433583d5145203bc11786610ce617845238670818711cc13e40b58cba19643c7898f0ce102c61b5827c815f08140d881690a3d029e26683d5028204fc0bc81be813b13bc28a409985f60be40448582812b10c4140408f85e627bc52684d2811b0b9c380869f039e1b4a03bc62b0ebe01dc339408389e226aa03cc4f306ad016608b81aa80a307e44b7404f89aa0002025c1f111b90086000800310b500762318abe802b08b413e4001802a000c3a8800103ce207a000c0150002000c02787508003007400a80590d9a1e2400187510216012c10985a50b4e1eec2cd85790f9201e43b58543032e008400187510e1619440a2807311e61b540d889c30d2a0d9403a84fd034e10ec08281670001008608580510daa06c409689c30d2a0d9405a84fd0042113c0ac40798006012c10985a50f761b3403c81a90d99016636680030ea20054085805880ef0c643b5401d80061d4400a801d09d2079c501889c803b005400e80030ea21e24025810b0d9a1d7c04385cf01ce016440740518216014202fc435021a08bc487405d958e024a027c0e70455007600a87890d9a000c00e878303b2000c3a8804b0216173c073804f0ed6017438f8337024501761b280e700061d4419788c10bfa16bc54d805983e20162027c4e3000601e41cf8a0b101d00763a8801d009e076202cc6d500a301f4479404f832e042c0ad846b08620fb425e88ad098a08bc24d811d00be0b32013c96308d1007617b875100ba01dc04e8244802b005400e86b50d2a013c0e880510ed61cd42d5858b0b5215b42d385890b4a176c3dd818b01ce1b3439d84e9004e1d7c0438319133e23943cd87b300e601d436a81dd0346041c087877508aa244c02c8153025a00940de87cf03de06b2013c6cd00a21dac04681d10e6a16ac2c585a70bfe16943df87bb00061d44385873b0ca20b4427180950eea1154489871f066e02643be840d0f3a2244013807300ea0bc410f83dd0212268c04740278e76020c0134099866e138c16882410c35009e0e887350b56162c48984550b5215b42d385790b4a1efc3dd818b081a12cc3ce8891004d020e001875103a21cd42d5858b12261c7c19b845505a2169c2bc85a50f7e1eec0c580e70e161cec32880810106200442282390efa103424083fb11220d74053409580061d44274810f012a0df411782c4812b138c001875105a20bdc0e8876b0e6a16b42fc85a90ada16ac07386cd0e161cec328851b0e3e0cbc460879906b20d7404a807311ee08c426985ed07a6152415e4095865e26d40c5809512960c8c00c839703ee179c2f285470b960454099848502dd02360e887350b5215b40c580e7011a1d7c4cf88e500e61b540ee88ba811b102c0e887350b5a17e42d5858b0b5215b42d385ff0af216943df87bb0316039c00187510e161cec32882d109c602643ba84551226086c25988910e3e10b419b877d09120234013807300ea0bc410f83dd0212023e45381a8804f039c0e8808f01220ebc05a80270f9e02a60fc81a8811b0b44205808101060a1c4008481070e08e41ae83b507f60234053c1a507ea02d204cc4e300061d44168840b09d210cc213871f048a0cbc15d89b5091e0e1c0f787af061d01460c580030ea213a429c83730a2a0774001875106e614e436684e90daa0a4c2c6875e809f13a400187510f0614dc04c869501520eb4366873b015e077405380b10daa1d7c027824700a10266507889c80a30c6404380e70b1a07c40c281a90b2e15c44cf809300ea01441c780990199013e29b84e9009e0dec1b58623112a229424b8064809f14441e4804e8163043c07184f90c45029e29b84e909c6029c1b58623112a125c34084bd074a1c9a057c3ad0a6e1a5407380030ea21b34385865109d2102c218842b086a1dd43be871f065e02bc3af8341010e272c11d8119026e02c4265804f06b2) (ReplayFast.packedGroup 6 0xe8c1b283410a09049639d82530e8613a41d781251442144c28a836b077609f2092c3b301621c3c12987430a6e1cdc20f8321065a1bbc092895712a61852129c25309ae1cea1dec2d1064a2352129c26d04d6099c01c8037006a193c058870f021e0b3c0628737089e1cec15282a70542107c2e441258316052435240b184a602c439284d90e7502c6377873b077a09b41358267007200dc01a866301620c9426b812481631bbc39d833103ee17c42ed873b04da09ac1338039006e00d415282a309ae0be4327841b03a60a341be82eb01610ef615282a306220cdc18e86630e52154c0fb43bb88c20ece26b8730875f136439243ad8a2a28841d4c36904f90e9e170836d864a1452092c1250c9d028e1b680a2804f09cc0134047863a011a08dc37f02350b8618e82e0861b10c418643a5864a1d021d0c3ad0a7d0d0e1d68342867b0eb419e40ff875a03fa1c2c3ad07090e0e1d6838286830eb41a0439f875a15021cec3ad0a850b361d682cc87370eb41d44399875a0e9a00bc3cd002d0e561e5801687230f1c00b438f87a2005a1c5c399002d0da61b4801686cf0d9c00b43898782005a19ac335002d0de61e2801686ef0efc00b43758786005a164c2c9002d0dce1de801686e30e8400b43658736005a1b0c39f002d0b1e163801686b70dc400b434986ee005a19dc53b002d0cbe1ba801681f303e400b432b86f2005a194c3bb002d0c961b98016864714f400b43218a72005a18ec33b002d0c6614d8996862b117c185c46d04f90c2613888a285d7118444342e5854a0a9c274851d0e850a36239828c816f02dc39242e1899e13ac276804683f307e433142918aca0932112c2a705460a84208822513610806302819483f3000c39241f7866203d44a8419585460a9c1fb419193d21d3a006c2030019061e0ca81908297096c12089b2802f1dac26a8016820f25dc4b14077845e261417082f2802f005c3b5407583d21d12032c467052101660eb852a802f29ec03284a50dee19ac00187490eda043c03b801713a20df438b8609083e0164356863d0d1a24c4011405983ce11d428c894d09d21502011c1d111a5005e37b866b00061d2403b82d1021e01943b684eb1452118411780c50e2e18240e6841309ce052c30e862906fe0bac17287bb0fda16bc34689310d8a008c0838059010217ec185838709c6005c3b7405989ce18a42aa861d0f7622cc0498075003601643264107830e07dc10b402383f2080401186df14721ab203bc10f0dee0194335875700ee041c20582570866139c38b861d0476176c362808705f9052e3b685170192079c0f486ad0d0a1a32083c66b00061d2408380770eda0fa441d885307ce08c438b83410d5a118413e841f031626a403f868d126207443fa41078eda13441ea807d13a22354179822f0681019637b866b00061d243b6876900ca135c3b2810f148e119c21884f909a20fb44e8822f06822352032c7690eda01942668a4714f50196362876d0296077436f86f70722066c0e281070d1a19ac001874905a21da403284d712721d942d28467086213e42cd87ed07da27440d98813127e258a032c76d0dee19ac00187490ed2019453d4281866e0a020a5c66b0dee000c3a4807d14fa068a083c6f70cd6000c3a4807d05a21b143b4876d06fe07a4477858105e626dc38b876f043e0a643b2841d115e07ec06086290c3e037c2d785ff0426085c3b681e90dee19ac00187490ace014c08386ad02960f72023c9d1008d075627581d504e21132182c46113fd0c060f187e480cb12944ac876f08ce10c4071890b13a2229424b89ff00c905ce0eb825901bb14b429584bd14a2037410481730415032e065852085ff01f42f542f1866e0c120b7c1dd013905461f78150818b05bc062410982120312041c08301890b9e1f7893285bf1fac062400d801a03120a4c14901890b662c380c485af29a406242cf909e0312165ca8d01890b1653180c48573211c06242b18ad603120adc15b018905d61f781748557245406242a9925e0312149c79f01890a4646180c4851b25040624289924a0312143c8ab0189040608080c48503211406242418482031213fc49d018909c624a80c484bb1384062425b89ca031212cc42b0189095e21380c484a710b40624245884a0312115c429018908a61f788fc84471014062421d8806031210dc4070189083e20080c4840b0fbc3c941d7893203120eac3d70189074e1e980c4839f0fbc25141cd87de09120e5c423018906662718294822304441ea8a5e82a30604251411b9276158c4a6896313b1031637d819900fa054408d877f03ba03140d140a384e6028c018415182a21df20d6c537109106961b5837b04fa06361ea8a4682f325740d685a482a31b8c0c68767034a13543bf84d70ee219bc0bc81cb09ce073419d890102a21dea0e6c37305720fe43bd81231201072e31485af0c3a1eec37d86c909aa1dfc0f888dd117e1d6c348833510c906360c683310cdd063637d86c90dc607c40c681c912ba13642d2874d035b1eec2cd81a9010206cc0cfc0971005063637181a509aa1a440c6877f03d20dfc0cf87810b0219bc3bd86fb01ea042c08786b10f2625c20cfc6fb09aa1dfc1bf81e9033e0eb428d8a8914f1069626c874c823713543be40c58efa043c53c405583e216bc2cc85a1055e)) (q (ReplayFast.packedGroup 6 0x19dc52086b901e61e34431866503ba261c19285130d320cc407a846108be1de43c384190045049646288d882031e34079c4d50f15036619285108083010417581910de603cc22782ad0e9e1aa422b87530186144c0e280d903ba07a4344819b0a221d44209866707521a141d3897d07aa22d2079c75110b603cc0e282ad018607a40ee86890cce010417581910de61d3c06c86db12561d543a884130d520ea434280e7063e08643a385ab06c2138c2c5892d0a5503ce3a8885b0ea201043a786f305d6036420982ad0d52030c28a8a210a2611841d3896701e61a2406ec82b0ccd0366156875101b2037442d80ad01860e9449b40dd855a03740e9812481bb1a2406c82ad03a61d4402082eb0d52091408780c50cce03743aa885b01861184379819102fe07440738515043207742d286db0fda07d428f847f05561b0c2c6874681bb0ab408780c503a609141f482970cce037401086f281bb097408780c503a6030c23084d305b6259a06cc751055a01043a782eb01b2037420f87130cce043c06281d304ae0fa414b86a90d861bcc0c884d50ea6030c230896701e61a2406685a50b521eec2b6812b0a2a077436d81f10096069c0d4874702260204080412b8d86199c287834f0346052c039899f0e8d03ce1b7893681bb1d3c35486670abe1bcc183882b01ca1b6a06cc2ad03a6036419e82410249036619e82ad021e03140e9825707d20a5c020825b041e1104154897712cd010636180410ea604cc33386f309aa0002020c1330eaa09543a384e3055a119c06180e30a2607a4113812b021e10c44c783ed06320374268838309360d341a8820b01b203cc02083428257138c1b483610255095633386f302661d54156804f0ea6119c0618513148a1b6c02587bb0b4a0e2a099c51b055a1bcc1d9828f085e0ebc36d82e50ea60a9409981e90d12043c4c784f907da210418c88ff02fe259c12a825f0b1e14cc3a343af87661bcc0038a4510b50a3e1d782ad0766146c087843107da13e4147817487671bcc00382ad08ce216a1d7c2ad059e0b9c3a943a98abe257a095c34902550e9e1b4834912cd0e2e0f481dd0d12235c36d43718692144218dc1d111790c1e0e38a4885d70bac3a842f183ce2022175c85b03ce0bac28980c315010bae173875308ea0ab2173c4d50ea10b9608a86f2855b1d2c26b8750854f068415642a5800e1d4c54082a381862592150c0c303c10a4636d80ad01cb1d4434480e5150104ae3408966803f007c095426d83ba032413d80e5070509ae16983670f29016612e805880d7030c035403984b60b4401c4267882620aa019c033021106562a38194845b11fc1074055807e073c2604035806a0152112c0351021080601a854a83f300d42e541f7806a154201dc0350075065601a854c830300d4470417b858e0e3a061c10f0f62030c0a6c0070dfd030e26c82ed08e613341f583e7081608b406187b109de1b6c389898f018a199c3a786f3156e22ba061c4eb09da258c266810f01860faa092c257021e23aa083c1d3021e095c1f34035806a1cea041c2d10106074c08340b7821e13e2058c10f050d018e12281d3110d00d601a84d50e7d00e612082f0806f0d6c46a40358e761bbc0a6812502f61cdc3968035064a060405b874309c60d843404035829a1bbc092803506c21d0c05b814d024a00d41c5817b0e5a1cdc0ca80b105a226b410f866300721c3c20b80368073011c170845f0a2100de15182a1115e0ccc1484035829a05ec3968737032a049405883950722018c16481cd060e034401a886501f500d60a6817b0e6e1cb40ca839105921c3c05886ef04da09ac1338039006e00d43928327044a193c05b8992832b1bbc0a68125066a07e20c0c14d02ff0d241d4417b81621bbc0a68125054e0a8c15084a5082605ec3a184e909c60c841b0852f0a560604173851303ce1a940c5860082f71bbc0a6812500121c94168832502e70cd446a414d8dde1cec0a686270bf207dc331414d82e60534058812504da09ac1338039006e00d427384d909ae105c392864f06fa1c3a0b9c14d016209b41358267007200dc01a835912f613642fa87250fe60dec1b584e709ae09f420584170c9e0f54175870e829b0cc433141258e7602c4136826b04ce00e401b803509b21c94092840b082e104c207870f0e6e21443274125824a1ca418b817a824b1ca409286ef0e760ebc05882a705420c940ca8201072a037c0a681c503ce05cc35287430342212422782530e6e104c0c5817f0955094e19283910592119c25b8505099614aa100c0b106220c74387841702f506560ca80b0824b1ca4058873b024a06563968413032a05ee129817a824b1cec09287430e521bbc0b9814d075d05ce136826b04ce00e401b8035054a0a9c0f481dd08e21b5c0fa85230c8a16bc49c8662829b0c9405882a5074e1454387814d05c9049639d836506e20c840588729054a0a8c092870f02e606541004253854a0a8c2454195863e198a0b9c0b10816104c20787370b7a1c9c16484c4824b02c420b81250bbe15f40ca412581621ca418d82a50e7102c6331826d006a00e401b826704d602c4387812503d211c437781e70d4a0714073873b066605cc39b841f11a505ce05881250dde000c39282530e860974274853703ae0b3c0b9852b0a1e11b422f827d05a6) (ReplayFast.packedGroup 6 0x6600c869e81af0d5406b839880331ad400c8166811f0b4419a82ee808f0c741354019906e1ad40b480190d3a1aa402386b303ba13bc0be836b06f606344ef40478d52006434e84ef033a0774023851704f6058a023c657008e1ad41ac836b064a0dec28480f513be17844ff86a2808f006434e84ef14861ad4023816302d1011e00c869d09de0dac50040198d6a135435b81af008e21e426c80190d51011e34d81f10d6a011c2d287bb035202042cd84d90366067c354404783e61a6c0238a3d0cf2060400cc37f03d201fc0ce893b00321a8c0878152808f1ad4023832509b21aa2023c105099e03b427584ed0d52023c02386a2820b0414359832305460672082c1730d721ad400486a902d6041428b86a3063a135c357826b02c505ce0b98181906e1aa20b9c32109d20db40b5c69b03e2255445f8656820b023c49d819c81c7133c17080c30b09023e35a801902d1020e16881728033006416a88b080331ad44b181670032020c35c808f0d3a077413d408f8cae038c30e87ed0c52131c34d8203011e1aac12d8105124207140be86b2820b195c34d8203011e1aac12d82d3048e16840d98097047e168c30e83030281006604186b905a6087c32b823503561adc06184d307be145c0ee869d0d36080c04786ab0d42038c30e86270f76166c3f685bf0352287428f8521010204940b5838706ae0c3c04b8239036e2234127810500320602071c6b5115e107c20b82cf0d65023e34d86b511ba1eec30e84d50d6e038c13c86b28107020c17483b88107195c4178083011e097411f820b0c3908fe35a8417115d023e34d8657105e0cd4355808709e60b4c1b28357046a02ac34e808f047e074c2cb823b123108fe34d804b0d3d020e27982470682138c14a81cd010508b622783e107be08b425540e38d361ad415180e30646003c35c42358d6a0ccc32b420b8d360cd435580450cad05b6061851482cb05b40b2821083f30c9418e80fc83e71adc0d5c4d50d6906760b486b482cf135435b416388c210520b0c4e70c5216bc15788cd0cf9054e219807681db0b7415088c6817702ec07d40158816258407683e707da105c1ea80150e390496089840b08fe0fc412d81248267005c1ca82c9067d02661d58016801f026400781fb013b13543804099801e080c36a851b03de07ec26c809909ae04cc25284ef0de60e7c02b809d0a26243439741338dfa0b3c37c40ed83a60f9a04cc099010e0e3418b82fb0bc6176c3ed85990c3a18fc0d584e707e215da04cc00f03f6197202bc1dd0da5003e1c6831703e6266c2f886130c3a135427384d70816218432286430b3217040d382f9022608e41f98675001e015c099835901da0b8c0f4809881db03b42a783b7047e0b042d981528133135c33a822308fe19b40618517033a113c16084ae801f07cc4cd861d09aa135c33a851b001e02641ac835d05c607a41054099801e09a40f9899b0c3a0c5c26a88610c8a16640d3811309ce0e3432185c105f208e41f986750816088c2d085f10a360ec41248099047e05840b385b70ba60b0c25284a109d611040b181c503622a4a0b1c39f0a25003e18b899b0c3a21843228599034e044c273840b071a190c2e082f907e608e4111847f05ee27c432084d70be2003c1d88249013208fc0b385b50b66181c21084a9056e10fc0fc400f83e6266c30e831709aa135c43086450b32069c273838d0c86170417c83f30cea06a404482f713e2184c28d835902c6003c105c66d006b030c0be839f0a29003e2cc800f038a16840f381dd0daa00d40d8869f026a04bc112416386b20c5c27382f907e608e4089840b09ae13541b1828b05060b8c0b1841f033a07a433a420183d21e120cec671107e074c10d84c70cea05f6233851682c7044c20583f30472088c23f8099047e058c2d984af02a7181c21040579392015c1d84133871a29fa095c2010bd104960e9821c823710cc41d410194a6129c1cf832481e70b4c063c07d11aa0bcc18e823480eb07c447a403381e61b4433b878d0e0600cc3b1807503d2237c08040758f1a01d40928959118a1d5419280330ec61e2c33b87030da2031c06f80e70d3205f4375804b0f7a046a063c78d00ea04944ac88c50eaa0c943c586770e061b44095811b0dd6218c2b98779021e25342e686b90d32062c063411b83e21e3c45f86b90d3201fc26b811b0ef104963c687030cee03d4368878b00661d8c08088d1021e04940d1412b8cee1b443c687030f1600cc3b18101010e0c7c2d4856d0122135c03988770ef104060ee81010dd616943dd804a80671e343c58677118a1d5438180750da204ac087803301ea0e7c218806508ce0fb403e822f03461c8c08084170b521fcc457403381860b4433b832512b20cd41be82ef0066219430c819d08261a644a680e700461ae2095c8d10f1504060e281dd11cd01d646286d10e0604ac03a86eb02de040203ac6770f161d540f884d50f1a01d40d085110a2a1a640ce8133041625742d285a909ae1eec3f987790096139c151847308c21d8c3c38153066e107c391420b83e222fc2d284d70f761de4025847308c21d8c19a815282670c4418f82ef05a21d8a095c7030da21e2c4628755024a04ac37581f1157219dc03a8987064a1a64198895d0b52135c3f9877909ce043c23083d50a0d04ae3c588c50eaa))) (q (q (ReplayFast.packedGroup 6 0x620f2c1eb003105760ae801883bf0acc00c41b9915a00620adc15b0031069651c80188343051413d4177828a05da0cbc633003105e6410801882ab055400c4171828a11f20b6c14508f500b60a2802c827f051409f414382860062014c0290031058623b801882af055c00c415f82be00620acc14503d904f62378018825f065c00c410b8216006208ec1df003101b60f2801880b713bc0de404f85aa00c619281a305de17ac08781f2802b19c43c1812f002a1bf4001874f0f06077403e81a3021e016a00ac78300b61bf408e86fd009e1b94036867100621a4c3658783147a16a43f985a50b3607c408780ef03920cc426a807509ce1e143ae801503660e8c04b85a280db1bf402786e50f0e1b2c0fa80310d2607240bc404f8f061bf401886930dca0724036804f0f0e07d4338800301ce22fc3a785a50d9601d426b875d0ee60cd409180ec809f04f43c2804f0ce104f6274832106da04763a780030ce101b603682650e9d01b63c1867100da079c097406d8dfa00c434980e70dca07240f683250d9604f43c3895900da04743b9406d864a212437286cb12c20d942d182d300da056403a875c82b30cd4413413d83e21e0c018869301ce072426b8773117e01d42d2875d06fa03b2018c783006204be26a8784806319c437e80030e9e1e0c097813d0062016a09ec6fd0ce2000c378874e82730b540a7412f8ce2080402781150f0d047626b8782822304e400c410383e221a2075c3d50646068424b844d044e0a9c09e81b902e214c41b98a1281c301c432e40798cb203ac32e81dd0cb607c407086710206006406f80eb0cba062c33981dd0cb6071404d81a10cee08442d2859b1036199c19280d909ae06cc336809708e6118413e836505a601e2075c67301be03aa081c0df0136068433b82f103ce11941d640eb81d620fa06fc32101bd03ae0b6806b02fd038605a80df8cee026e04d865c816b19cc06f84a5016a06b206fc673064a213205ac67108ce20fa051c22b055501c6081809b022a19d405180e10cb607d405a80eb00e2044430e86290caa1fb42d7837f00fe2184109866901be0b4447785850181044605a80e10cb607d404d895d0f6a01c2075c0b5022a19d404d81030a3605840d28034816b045405a867480e3045433a809b00e2001c081851b09ce102c26b866d02c200d405b89d081c3045433a81dd0206001c03e81a3021e20fa051c1150cea026c081851b038a03840a281c703a2196c32a84ef0cca01fc0518301062a0e7a070c1c502060064070865b03920472070c103019701f452080188137001c41e809b000e030c41f409b82060c9409d866d01ee19c403880070c8e197c04d844f08c211d4239801904fa062c1a280470cc2107c32c81fb09ce056449e861d056a0afc3dd87ed0906032c0d4409b82060c9409d866d01ee19c400386470cbe06dc06481c503ce07a432d80190caa07d40c5820b0c8a190408785af0b42162c062821501d606cc0d884870826038404d8135025e12c449e8285044903de191896480e3001c08180f70ce201c411a89d108be0c94196866113fe20fa080c111003103de03880f7094a040c080865b03ea248432285af027619b40b080c3064a19643c7801903ce2532080c007107e13bc00380f708261294081851b02c20404192801903160774478865903f627020b0c007107a001c28d839f020608cc0b083110f2e0cb416886610f2a274428789fe846705b403589d082c327b433880ef015a0714003810303ce077408780190cb6062c11982870cb2198420f81608473079c00c4235862203f4081420b8a3e030c081820b01b20c8c3388487020d082e29083870206218433482d1021e03144908671148e10c426483d507da258c11785a3039a1f02103c46b003107ce18e832513f506de1928516835f0dec0d641ab852609c412d82430445067e2b18018833b19a40018746821b043400c4181840606c2042c31f072602143ef852082d7030c16b4169840e06f2076c2d101d9050617680d8820b0cd43e940ed866a0502039c0c3065620e2022c045020a01cc1bf850d01d901ce02280c300e5041602280c300e627fc397407382e61442022c3db05ba11d4287846108e621bc0b4856f0cfe0b4c0ce8045045e0df4143804711521bd43cb84130cba01cc043896c808b143c03e846108e615bc16983db10de030c179882f07be011408281090dea003c0b541058dda107c32e83350dea021c02b84d304ba1c0c44487c71039011641786ed083e041419a86f50cba011430e881c820b107c15d882f06220b4c179821f038a015c26984e70c3a189c2cd87ed0b7e04141268703047606020cec07d07c60bca076c67f021e030c288872f07aa0d6406c83e701da10c437e418189c61bd2076c6ed01da19720b9c4d70df2142c281850d038a015c03e81730dfa253c19186bd001e1bd447682d10dda0bcc32e82d1148e13240e98a4b082e22bc30e859b0fda04120b9c10f0d7a054c06281cd02e61c0c30682d505de0d0417984e3052a292a0b9c4130406248431f87f3103a1f420b5c70304ba134a0b4c1e90de600c437f80a189ae1be2035c4eb13f900c6061837f1276088403f806b006202844b1416385e6058c17a406b86fe22a4035416789ae1bfa0b1c2d10681041610181b3127e204a076c0e90bc1) (ReplayFast.packedGroup 6 0xd6451e88db00921c4c219803480531d4400c80210082002401982e70ea614dc0f48239002a012420980dc803f1d4442d8041001200cc3a88019004214dc00a8413003e16a43f9855f09cd007e3a880090066010429b801503ba0ab427a80190042010c01e810d0052079c0248a3306b203bc2f0871301520ab4004803303de082410b81830866007a021c0090066010429b80150032062c06680e4807b04740cf822103bd00d6274819f03ca00744b3402f83b60122010c00900660ab40178035008200f401081d304ba134c12281ed03ba01bc4f581c10a4e08740bb8461020d00f601a802f055a002401986db007a0054173875303da010c3a380a30b4a1eec333804b0d85028e0e380090066010419087350ccd010e0e9825d13e900f601a82ad03a61d44004803303ae028c15c885a806b00d400cc751001200cc00c885a806b1d44389832d001200cc12e82ad04ae00d400a82bb083e139c3128289031604340f980a5018900d61568009006600d4010c0210ccd00d629b816a805f1d4415680c310b500a6088816880330c840204009822a1d4c0148017002a002436d84ef0a36077405c807102761d2c02180c9111e1b0c00c85a50f761fb449088dd034e1d1c08982de80331d4c01480710172005c00c8191042e00bc0da40198ea600a400486db0032026a017c009052100a604d875300121b6c277802903c6146c020839f13a6082c233814480531d4c00486db09de146c02081dd073e00d4097810b027a145c0af8157053a00bc088803d041a00a201ac51b00820e7c25280090db61d4c0ee809b006a029c0878431032613e418c813f0812259a053c10f03ba068c02084ef002a222c2338a47059e10c40be80b700f60c641f686c1070605442048353046e2b3411480a704c205e205cc1fb0d85010e087804102fe0d2428483d5142e28a200cc10f03ce082c0ae817e801300240e381c904020122004c00703ea00240388969066216942d487bb0fda1fcc28f886109ce067404d8125034e1b0a004c7530012037c02040098ea6026c020888b03ea002432285af12720844024818b0031002600b8041111607d44a3814904ae074c0c58009042216943dd800d1112096c0214055867600ca013c047063a08bc217889b04fa009c2688054816b059424940a186c200ca04dca83150902660608048811716f42ac878480d30dbc0244061802e1c8202cc7a1066225f430b8311077901561ad868280871d1c04386c2805b080c46e401780b2005c1918369054600cc01680b509be0102016c323002e0da4151827301e5005e191831501320c940a080d90a320b1c045801700c201a402181e900c2146407d80cf10320ba414f802d02a9010e1c8870701aa02ea00bc08b00b200cc18a83230132036427784cd064a050447c82c700aa010c1c78017066a0e1c09b809b0a3207140508259097502860c18033029a11fc25c821b0226028435d87fa81431b4c37a86bd02062622045c323062a02640a082c700860282034c0d100d2023c04540a184b2131204cc0590066028405a8059013200ca050c04306460a8c23381d303960d24192817f01421eaa021c04306460a8c0c6817e8133135c0a6405585c20362021c059017209f42368323018e0104163817502fe14640f481290982073c01f804301320cd402a409980b20c8c07d8098818f016401984d902990156163846d00b205fc191817b07220354393805501f502e602c8033029a0c8c13a845f0282135c05ac1e10df1028619182c904560c2202cc05901420d240d640a1814203ac13e40a180b20da40d64059814201642748323112a0d941b48253044a1d42050c4d708da119c02c80eb09d20c8c13e836506d2094c112874a80b303ac02c83650616016419481ac80b313a4191805901420b240e68377058e03ac13e819901420b1c075827d064613a41bb896506ea03cc09940a1864603ac06984e901720c8c29780a109960e244b288f9016a000c0638040817302e4050c6ff01ee028205cc0b9000601e2069c17f002d02e60758323017206bc02040b9817213a419180eb08da09f43d3804106da06ec2d140b981d613a4191822d00820db4192824f002e11b406980fb0172168c13e422d81d605fc112c4e90646259426f883281ef03ac274832301ee08cc11240eb89d20c8c22f824f0a26212428d822d01d62a12116c4e90646117c12784d90081002635e86c300121b2a03fc07f0091087e1688337140906fe1978048836b039c02441978cea061e46e8760814b087c312858b0c4e16fc491822c80931a540da857a805306f40df8111015602940248197030e00a40af41b58caa06d433d867f0d2a043c26a86970492068a0dac1b500fa1a22127c32101b1093603e80528493071434a82e30c5216bc30e87bb036a1a240ee867d03e2012c3458969074a023a120c2d1050102a62198319120e0e0a044c089015106be28d89b9035e09f211fc67500061d4a11ac43109f108ce23983491091089e28a8a2100d608961b4856e842b20cc3a540738d7e01d438a401980e60062105ca31003105160a2826c84031f8400c4191828a06420c3c187003107ce158801883db0b2c00c40a7828a029a04ac095003102360a2808c80a7014c00c401d803a00620f5c30d0031017e02f801883cf129c00c41498292)) (q (ReplayFast.packedGroup 6 0x3c40c0897f015e00ec09a860f01690036003810f03a6095c1f482310e0207ec007876104b60424128808d0dd225a400685a48133001c380878902b604340248785050e00a401084e70c5216bc03e81a50dd224e400e405389aa053404c800703a6095c087809707d20a1c121823100a6042204cc14d003b001c08680a903a6095c0dc801d04fa029c3e24097800e02a40e98257021e03141f4820f046202e406681708117036c084407b90ee001a036c00703a60cd419c810880c3018438e4057809e1b3a01ac07b0069013e37487bb040603b40cb402d805a01f419286d30192015c027402d8f7600b407686f480a7029c0294025804a02ca003c00702ce01b4000867281070134017809f10cd0206454827c80df08e4126406d89ae001a02dc513134a202a029c0a505790126036807f00a500ce07c809f0db100c603c8674802703cc28a400b89da25d2003c6f90eea026c069803103a219b407380130eb2020c069803103a219b4073800b031608642d287bb0102004c3ac8a77000e008c20980a900921b1c0ee806f11ba07bc019831300b501261c38049001729dc0098759006219b407380070016034c0e88773016e05bc041c6e100ea1b1a024c0130eb20204018866d01ce034c0e8818b043216942ed82fb010e1b1a009c0810cda001c005803101a6004c06384d50eee02c402482630045012603787730b7a02dc2884013800e028c04080310cda039c00580d303a201f447684d50eee01bc00984e711a618a43b985af016e0342009c06f002601244dd40818cda002c18f833101061d62005c00b064a29da005c35901a600c40e880ef0cda13541988777000e01bc1b5837b04fa1b1c04b800b0152020405b8a0e81031dcc10280228017001c3bb806f001607bc0f886e100b6219c224844b0066035c269400b8662084c00585a5070e1eec46e81a90eb20204168830f01160734162409780621354003877700de0cc4077835901a6074428681dd0dc2025c03a81f10eb2002c05180ea809302dc04c4031819e00c40d180f300921dd2018c2150cda033c06982d50336047c093877509aa1ddc003806f01ee145c28a82f3052e053c01880b702da279c3b98441088e110c11184d3040a030402581bd0dc1034e3ba84d5042a01f43bb823900a5033e03f821480731c840f7823f0d9e01340fd80950196033c06984d70eee10cc03e8077063200e405f8353069a070c1898032819f132406780d3821e29d2067c721023629da05dc0cb009902c619b80fc813302e406940978176033410286850029013612586e8809313543bb403982a6046c1ea81208053104c20f872108321ddc0588a6e800f0134003803901ba00a404b81e100fe03dc0248139019101260f0804900fe03cc07b80cf01c60db416a82f305de0a6404c40e3899e053a067c0f7036e146438380e301330de404c404983c201fc07980f70daa033c02480e0819f078400385a50b521fb43f9886109ce135c20580130eb2096c16886c7001a13340a78516809303d40f0807f01e603dc4b48217038e060c4fc82d50532026402480cf01fe00fc0a3851709d6050a014c0dd0072013407d8007022204142d487f30052005c4dd809709cd00a608881050b521fcc2d287ed0b36001c014809780420382014c007145e07440f084e709ae1b5413180131376147c29081b30e1206c40578387012e04b421e826f0b4600a42464111847209340f040fb809a078401c80dd0196078408285a90fe601f407d410583a22a7c10880170316005207dc00703c207740d180fb09ce102c00989bb023e06ac0d0827d06160dec06440fb8622245a06ec1fb155e001a01cc04d000e135c01c4071838a093201cc03901ba001c0f086c7001e1d6408286c703f607840038071066203d407d810312d20744126410581ee01fc476410383f61fbc00340fb83f61fc4003403981ba0784003813b0d8e003c01c875881bb07e40f0405580fe015205ec02f0345015618e81bf0fa1010606586e8806b027c05e4009802e129406e8009006a135406e400986ce037402080170206216a001c0030011010606e84d9053603ec22e827d00aa0d9c02040fb81f60372050c0a10146041206ec0170f1204441b380dd0ea1044652c81d8806b00d453b410792fa0c9c33040d194aa0342081c0e10006027207dc01714ed037633980030dfd007e26c801e81b7029c052827c80730cdc01c40d785a2035a01cc2d1048200e40a580db13520372075c38701a501a607580690add02b60568158817f02b41c24049817e012205ec0bd009101b6036804881f303e402440f786fe0122079c1e9009101ee03d804881d70e04024409f813e0122072c51b073d037e28d83a081bb146c1cd40d58a36073a019c5350065034e295803281a314bc01940cd84fe00ca063c3a30065030629280328177125c01940b983ae00ca05bc537006502a612e8032814f13cc01940a589e200ca051c4e30065025627a803281170cdc3f3406f89d200ca02cc0c3044d012e19883068047039c0114001800e0002021c431016d00f60978094806b0f6c045402988be0752010c33300b1007e00486f280330c8401940098ea2216c00c82ad0d861d44010801f0db600a433380f50abe043c02083db001200cc2748537002a104c27383070c52189c13b85af0bf2) (q (ReplayFast.packedGroup 6 0xbf408b81190bc615542cc80930122022400d8004802300242098022800b00140ca400f801201bc006801309aa1c8400181cd01421d8411d8067000e032c007400b8012001c006800300fe06fc02a800b0066023c03384d50e421d8411d800f8d9e0134035400d8012003426a8675000e00bc01481d10006003c33084171322062c338804313a2009a007c01d001e014c00880eb09a201f417f808080530034037883c801b00bc0038003006a00e400a801d0056010c00680b7005226e4032400d8012001c0178331006a00e400a84d5008600ac00681d10e42105c45789910c52189c0c18185031216bc2aa85f900fa001c54f81ef0ca600740e880ef0006068c36780ad00a202540fb85ef00760d6406780bf076a0d141a983970386021c0bb805c8077000c04a8163014e0b4c4178341018e02ac1ab403984ce0022006c247000e00bc01a84d5003a018c006801100fa01dc0d1850f00721d8436788e3153d00d60388009000e01bc01784d5006a1c8420b88af0c5216bc07780bb042500d6037802f000e135419880ef048e017c3c280710012001c20984e70c5216bc01c8212805f00bc26a80330ce900be004804900fe001c07a803309aa00d4390802f0f0a104c02586e9003a01ca01ac009082e22bc31485af006a071403d4035800e084c04186ce805f01fc007809701a204844fc4027816e027a008c00f001a013a003c6ff003e001c37f80110139009618e80ae8027042c0078047063a037403e87ff004d0046001860d0dfe011402c40078dfe007c32e80070022002437f83310826139c30f87c9002604c438080350dfd004e0378ab30e01004637f801100260272008c07f003a001c25286ff073a05cc0d140078dfe007c37f8003013a1bfc061894f008a016a001c009029a0384003802f000600ec07381d1002a121c209818b11a620ac10c8333063e1fec2d285a70b5607f40ff87bf0fda15e42c5818f00220fdc4a284b1095a08f414284510b7204ac0fb83470696009201dc14d003e00f4380814d006b007403e80450345000e00480e1006a05340018007002a104c01e803b09ce0c44057802080770024001806f0c3a1fb44a38040806b053400f806f007a1c02019c0f3018601fc07b81a30a2e0b5403a82f2805f0024017800701c2053400a801d0066000c0c5807f00e6068c0e280f309aa24ac3744033829a007c00e807f007a0234380402f809200ba003c007005f007c0a6400b80fe02cc01780330069001e004803f029a038400580070042005c252801d007a018420b84e70c3a18a42d7803b01c21b3c02b81fb063601ce03f80bc807700240a680e10016001c01084a5007a018420b84e70c3a005c06580568017038401e803f0012053419884a5003a00ac021803b00f200a4039804f00fa003c05381a30016077435d8a9f09fe16a420b895280f301f4004801d029a0cc40d186cf038a07ec0818968807701bc06f803a807f00f40a6803f0e0101ce06180f301ee035a01fc0c300861cbc06b8173013d00f626a814c80770024252802b007600f4058810b025e017c04280f1097a0b3401f80d480d7021c48d88dc806b06fc01a40698ec2005c3ae40678012073430b80a10042041c3334065814e013a031c07d01d9014e00e80d2802703cc0618053002500b6061808b06e1002603280a90012030c03180c1005a1f14052406580c60532004c00900ce018e004801e80a701ac034402d803a0312004c02d001202a406180c1003a031405a80990f8a029a016c14d003a0024029807900c6008400b80e3005a1afc36586bd083e02e2016c00900a6038c032807900c6008400b8325002a01cc20f88af0c3a00b405cc02300fe023607981a280e7030c38a86ed03f60d7c2d2810509fe004a031c063008e0334036c09904f9019606180c10211014e00e80e1001202d406480c100da0264053836b00ca005405c805301c6030c0728515002605bc0e280e900e6011602286bc80e70304342841f021201cc36a402b80560052029c3110f2e180c168814b01d9009e053827d011a014a003c027000d03c611a800680b3016400340ed843e001a075c305000d038e0a4800681bb0404003406380c6001a035c06b000d011602280068187030c00340d782fa001a023c047000d034e08d80068087010c00340d19136001a03bc077000d033e18c8006819b0a34003406580ca001a064c257000d031606280068183074c00340b9850e001a05ac2d9000d02ce5438006807b00f400340b183d6001a02fc05f000d02be0918006814f258c00340a58fb2001a04fc2a3000d026e2f68006813311840034097885e001a046c161000d022e2398006810b08c4003407587c6001a036c3e7000d014e1f58006809f0fb4003403b840e001a015c431000d00a62338006803b043c003400f845e001a006c433000d002600480e1001a038400e400980a60264004800d800e074c12b810f012e0fa414382430462022a004c0990f12001c367870103f6074c12b810f018a0fa41438231004200243c2817100521114273810900561872004c0070d9e00340878287018a1c040fd8009001e039c0e882130b4a1eec027806d030d003e003810f018a1b3c0068009094a0a1c38081fb0ca601fc03d808f038a00bc3b081970dd2015c2c9859500ea16942ce863f010a) (ReplayFast.packedGroup 2 0x619cc00080068007007c006800309aa00c2001c00d00061354002831100420c7c02380090ec2030c00c802d00da0362004c00301460b4401b827d01b6026a002c009000e002c007801109aa039c0068003004a0734050801500c201a400b823b0ca61c3436780871396))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459842 : (runProg 6 (evenMask 217) (s2459842,get4 s2459842 0) p2459842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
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
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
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
  intro h58 h64 h73 h84 h90 h92 h122
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u84 Z1422 84) 90) 92)
  have u96 := (R u92 (R u90 (R u84 Z1431 84) 90) 92)
  have u76 := (R u92 (R u90 (R u84 Z1434 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1435 84) 90) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u90 (R u73 Z1271 73) 90) 121)
  have good : Claims4 f s2459842 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z1565,Z2641,Z3784⟩,⟨Z493,(R u37 Z1906 37),Z2807,Z3966⟩,⟨(R (R Z810 u76 76) u96 96),Z2201,Z3187,(R Z4077 u96 96)⟩,⟨(R u71 Z1175 71),Z2375,Z3503,Z4161⟩⟩,⟨⟨Z247,Z1723,(R Z2670 u20 20),Z3860⟩,⟨(R u73 Z632 73),(R u37 (R u7 Z1962 7) 37),Z2856,Z4003⟩,⟨(R u84 Z999 84),Z2234,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4112⟩,⟨(R u90 Z1331 90),Z2418,Z3596,(R u90 Z1331 90)⟩⟩,⟨⟨(R u71 Z322 71),Z1799,(R u101 Z2729 101),Z3884⟩,⟨Z704,Z2031,Z2909,(R Z4040 u91 91)⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R Z2274 u76 76) u124 124),(R (R Z3315 u96 96) u124 124),Z4129⟩,⟨(R Z1498 u89 89),Z2474,Z3658,(R Z1498 u89 89)⟩⟩,⟨⟨(R u71 Z368 71),Z1857,Z2784,(R Z3948 u76 76)⟩,⟨Z761,Z2145,(R u121 Z3036 121),Z4059⟩,⟨Z1129,Z2342,Z3384,Z4145⟩,⟨Z1535,Z2579,Z3722,Z1535⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1595,Z2645,Z3806⟩,⟨Z512,(R u37 Z1912 37),Z2813,Z3971⟩,⟨Z871,Z2219,Z3198,Z4091⟩,⟨Z1196,Z2383,Z3528,(R Z4165 u124 124)⟩⟩,⟨⟨Z289,Z1729,Z2679,Z3864⟩,⟨Z641,(R u101 (R u71 Z1988 71) 101),Z2871,Z4008⟩,⟨(R u92 (R u84 Z1014 84) 92),Z2238,Z3247,Z4116⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z2432,Z3616,(R (R (R Z1364 u25 25) u28 28) u59 59)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1824,(R u101 Z2742 101),Z3897⟩,⟨(R u7 Z720 7),Z2054,(R u121 Z2936 121),(R Z4045 u91 91)⟩,⟨Z1090,(R u37 Z2285 37),Z3322,Z4133⟩,⟨Z1503,Z2483,Z3670,Z1503⟩⟩,⟨⟨(R u73 (R u65 Z415 65) 73),(R u37 Z1875 37),Z2791,(R Z3952 u76 76)⟩,⟨Z771,Z2158,(R u121 Z3132 121),Z4063⟩,⟨(R u7 Z1145 7),Z2358,Z3432,Z4149⟩,⟨(R u90 Z1545 90),(R Z2591 u122 122),Z3754,(R u90 Z1545 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1628 u28 28) u64 64),Z2650,Z3825⟩,⟨(R Z569 u28 28),(R u101 Z1933 101),Z2824,Z3975⟩,⟨(R u90 Z908 90),Z2223,(R Z3205 u122 122),Z4104⟩,⟨(R u84 Z1209 84),Z2392,Z3572,(R u84 Z1209 84)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1755,(R u84 Z2686 84),Z3874⟩,⟨Z675,Z2011,(R Z2884 u64 64),Z4012⟩,⟨Z1028,Z2242,Z3261,Z4120⟩,⟨(R (R Z1469 u25 25) u61 61),(R Z2456 u64 64),Z3620,(R (R Z1469 u25 25) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),Z1843,Z2757,(R Z3933 u124 124)⟩,⟨(R u71 Z736 71),(R u121 Z2093 121),(R u121 Z2942 121),(R Z4049 u91 91)⟩,⟨Z1101,(R u101 Z2310 101),Z3328,(R Z4137 u124 124)⟩,⟨Z1514,Z2487,Z3690,Z1514⟩⟩,⟨⟨(R (R u73 Z436 73) u89 89),(R u101 Z1889 101),Z2795,(R Z3956 u76 76)⟩,⟨Z775,(R Z2167 u122 122),(R u121 Z3142 121),(R Z4069 u96 96)⟩,⟨(R u71 Z1158 71),Z2366,Z3437,Z4153⟩,⟨Z1554,Z2601,Z3758,Z1554⟩⟩⟩,⟨⟨⟨Z156,(R (R Z1632 u28 28) u64 64),Z2658,Z3830⟩,⟨Z602,(R u101 Z1938 101),Z2837,Z3979⟩,⟨Z935,Z2230,(R Z3210 u122 122),Z4108⟩,⟨(R u84 Z1227 84),Z2409,Z3579,(R u84 Z1227 84)⟩⟩,⟨⟨(R u7 Z316 7),Z1765,(R u37 Z2703 37),Z3880⟩,⟨Z681,Z2026,Z2892,Z4016⟩,⟨Z1051,Z2254,Z3293,Z4125⟩,⟨Z1475,(R Z2461 u64 64),Z3651,Z1475⟩⟩,⟨⟨(R u7 Z344 7),Z1849,Z2771,(R (R Z3943 u76 76) u91 91)⟩,⟨(R u71 Z748 71),(R u121 (R u73 Z2106 73) 121),(R u58 (R u57 Z2949 57) 58),Z4055⟩,⟨Z1125,Z2329,Z3351,Z4141⟩,⟨(R u90 Z1531 90),(R (R Z2537 u81 81) u97 97),Z3710,(R u90 Z1531 90)⟩⟩,⟨⟨Z455,(R u101 Z1896 101),Z2799,Z3961⟩,⟨Z799,(R (R Z2191 u41 41) u59 59),(R u121 Z3150 121),(R Z4073 u96 96)⟩,⟨(R u71 Z1169 71),Z2371,Z3452,Z4157⟩,⟨Z1559,(R (R Z2616 u49 49) u59 59),Z3762,Z1559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z1566,Z2642,Z3789⟩,⟨Z499,(R u37 Z1907 37),Z2808,Z3968⟩,⟨(R u1 Z814 1),Z2202,Z3188,(R Z4078 u96 96)⟩,⟨Z1182,Z2377,Z3505,(R Z4162 u124 124)⟩⟩,⟨⟨Z259,Z1724,Z2674,Z3861⟩,⟨Z635,(R u37 (R u7 Z1971 7) 37),Z2858,Z4005⟩,⟨(R u92 (R u84 Z1007 84) 92),Z2235,(R (R Z3236 u59 59) u64 64),Z4113⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2420,Z3613,(R (R u90 (R Z1339 u89 89) 90) u122 122)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1813 u67 67) u97 97),(R u101 Z2732 101),Z3885⟩,⟨Z705,Z2034,Z2910,(R Z4041 u91 91)⟩,⟨(R (R Z1075 u69 69) u81 81),(R (R Z2275 u76 76) u124 124),(R (R Z3316 u96 96) u124 124),Z4130⟩,⟨(R Z1499 u89 89),Z2479,Z3663,(R Z1499 u89 89)⟩⟩,⟨⟨(R u71 Z369 71),Z1865,Z2786,(R Z3949 u76 76)⟩,⟨Z764,Z2148,(R u121 Z3037 121),Z4060⟩,⟨(R u7 Z1135 7),Z2344,Z3385,Z4146⟩,⟨Z1536,Z2586,Z3724,Z1536⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z1600 u91 91) u96 96),Z2647,Z3820⟩,⟨(R (R (R Z544 u67 67) u76 76) u91 91),(R u37 Z1913 37),Z2815,Z3972⟩,⟨(R u90 (R u84 Z901 84) 90),Z2220,Z3199,(R Z4097 u124 124)⟩,⟨Z1197,Z2385,Z3540,(R Z4166 u124 124)⟩⟩,⟨⟨Z293,Z1749,(R u84 Z2680 84),Z3866⟩,⟨(R u73 Z644 73),(R u101 (R u71 Z1997 71) 101),(R Z2880 u64 64),Z4009⟩,⟨(R u84 Z1019 84),Z2239,Z3258,Z4117⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z2434,Z3617,(R (R (R Z1365 u25 25) u28 28) u59 59)⟩⟩,⟨⟨(R u7 Z335 7),Z1831,(R u101 Z2745 101),Z3923⟩,⟨(R u7 Z723 7),Z2057,(R u121 Z2937 121),(R Z4046 u91 91)⟩,⟨Z1091,(R u37 Z2291 37),Z3324,Z4134⟩,⟨Z1504,Z2484,Z3672,Z1504⟩⟩,⟨⟨(R u73 (R u65 Z418 65) 73),(R u37 Z1879 37),Z2792,(R Z3953 u76 76)⟩,⟨Z772,Z2161,(R u121 Z3136 121),Z4064⟩,⟨(R u7 Z1148 7),Z2361,Z3433,(R Z4150 u124 124)⟩,⟨Z1546,(R Z2592 u122 122),Z3755,Z1546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1629 u28 28) u64 64),Z2652,Z3826⟩,⟨(R Z571 u28 28),(R u101 Z1934 101),Z2829,Z3976⟩,⟨Z917,Z2224,(R Z3206 u122 122),Z4105⟩,⟨(R u84 Z1215 84),Z2401,Z3574,(R u84 Z1215 84)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z1760 u66 66) u97 97),(R u84 Z2689 84),Z3875⟩,⟨Z676,Z2022,(R Z2885 u64 64),Z4013⟩,⟨Z1030,Z2243,Z3262,Z4121⟩,⟨(R (R Z1470 u25 25) u61 61),Z2457,Z3642,(R (R Z1470 u25 25) u61 61)⟩⟩,⟨⟨(R u7 Z341 7),Z1844,Z2762,Z3935⟩,⟨(R u71 Z739 71),(R u121 Z2096 121),(R (R u121 (R Z2945 u89 89) 121) u122 122),(R Z4050 u96 96)⟩,⟨Z1102,(R u101 Z2311 101),Z3333,Z4138⟩,⟨Z1515,(R u121 Z2516 121),Z3691,Z1515⟩⟩,⟨⟨Z440,(R u101 Z1891 101),Z2796,(R (R Z3957 u76 76) u124 124)⟩,⟨Z776,(R Z2168 u122 122),(R u121 Z3143 121),(R Z4070 u96 96)⟩,⟨(R u71 Z1163 71),Z2367,Z3439,Z4154⟩,⟨Z1556,Z2604,Z3759,Z1556⟩⟩⟩,⟨⟨⟨Z159,(R u37 (R u1 Z1666 1) 37),Z2659,Z3854⟩,⟨Z609,(R u101 Z1939 101),Z2841,(R Z4000 u91 91)⟩,⟨(R Z940 u20 20),Z2231,Z3211,Z4109⟩,⟨(R u92 (R u90 Z1325 90) 92),Z2411,Z3589,(R u92 (R u90 Z1325 90) 92)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1773,(R u37 Z2710 37),Z3881⟩,⟨Z690,Z2028,Z2906,(R Z4034 u91 91)⟩,⟨Z1058,Z2260,Z3298,(R Z4126 u124 124)⟩,⟨Z1476,Z2462,Z3652,Z1476⟩⟩,⟨⟨(R u71 Z362 71),Z1850,Z2773,(R Z3944 u76 76)⟩,⟨(R u71 Z749 71),(R u121 (R u73 Z2109 73) 121),(R u58 (R u57 Z2951 57) 58),Z4056⟩,⟨Z1126,Z2330,Z3353,Z4142⟩,⟨(R u90 Z1532 90),Z2541,Z3716,(R u90 Z1532 90)⟩⟩,⟨⟨(R u90 (R u73 Z472 73) 90),(R u101 Z1901 101),Z2802,(R Z3963 u91 91)⟩,⟨(R (R Z805 u76 76) u96 96),(R (R Z2193 u41 41) u59 59),Z3158,(R Z4074 u96 96)⟩,⟨(R u71 Z1171 71),Z2372,Z3454,Z4158⟩,⟨Z1560,(R (R Z2618 u49 49) u59 59),Z3763,Z1560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z1568,Z2643,Z3791⟩,⟨Z500,(R u37 Z1908 37),Z2810,Z3969⟩,⟨(R u1 Z823 1),Z2217,Z3192,Z4087⟩,⟨Z1184,Z2379,Z3506,Z4163⟩⟩,⟨⟨Z261,Z1726,Z2676,Z3862⟩,⟨(R u73 Z637 73),(R u37 (R u7 Z1973 7) 37),Z2859,Z4006⟩,⟨(R u92 (R u84 Z1010 84) 92),Z2236,Z3244,Z4114⟩,⟨Z1358,Z2427,Z3614,Z1358⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1814 u67 67) u97 97),(R u101 Z2734 101),Z3886⟩,⟨(R u7 Z707 7),Z2049,Z2911,(R Z4043 u91 91)⟩,⟨Z1076,Z2276,Z3319,Z4131⟩,⟨Z1500,Z2480,Z3665,Z1500⟩⟩,⟨⟨(R u71 Z370 71),Z1867,Z2788,(R Z3950 u76 76)⟩,⟨Z768,Z2154,(R u121 Z3039 121),Z4061⟩,⟨(R u7 Z1139 7),Z2345,Z3388,Z4147⟩,⟨(R u90 Z1543 90),(R Z2588 u122 122),Z3752,(R u90 Z1543 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1604 u91 91) u96 96),Z2648,Z3823⟩,⟨Z550,Z1931,Z2817,Z3973⟩,⟨(R u84 Z903 84),Z2221,Z3200,Z4099⟩,⟨Z1202,Z2388,Z3545,Z4167⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z1750,(R u84 Z2683 84),Z3868⟩,⟨Z652,(R u101 (R u71 Z1999 71) 101),(R Z2881 u64 64),Z4010⟩,⟨Z1023,Z2240,Z3259,Z4118⟩,⟨(R (R Z1366 u28 28) u59 59),Z2435,Z3618,(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨(R u7 Z338 7),Z1839,Z2748,Z3925⟩,⟨Z728,Z2059,(R u121 Z2939 121),(R (R Z4047 u91 91) u124 124)⟩,⟨Z1097,(R u101 Z2304 101),Z3325,Z4135⟩,⟨Z1508,Z2485,Z3675,Z1508⟩⟩,⟨⟨(R u73 (R u65 Z424 65) 73),(R u37 Z1880 37),Z2793,(R Z3954 u76 76)⟩,⟨Z773,(R Z2164 u122 122),(R u121 Z3137 121),(R Z4067 u96 96)⟩,⟨(R u7 Z1149 7),Z2362,Z3434,Z4151⟩,⟨(R Z1550 u96 96),(R Z2593 u122 122),Z3756,(R Z1550 u96 96)⟩⟩⟩,⟨⟨⟨Z141,(R Z1630 u64 64),Z2653,Z3828⟩,⟨(R Z572 u28 28),(R u101 Z1936 101),Z2833,(R Z3977 u124 124)⟩,⟨Z928,Z2227,(R Z3207 u122 122),Z4106⟩,⟨(R u84 Z1220 84),Z2404,Z3575,(R u84 Z1220 84)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z1761 u66 66) u97 97),(R u84 Z2692 84),Z3878⟩,⟨Z678,Z2023,Z2887,(R Z4014 u124 124)⟩,⟨Z1032,Z2250,Z3263,Z4123⟩,⟨(R Z1471 u61 61),(R Z2458 u64 64),Z3644,(R Z1471 u61 61)⟩⟩,⟨⟨(R u7 Z342 7),Z1845,Z2766,(R Z3939 u76 76)⟩,⟨(R u71 Z740 71),(R u121 (R u73 Z2100 73) 121),(R u58 (R u57 Z2947 57) 58),Z4053⟩,⟨Z1116,(R u101 Z2317 101),Z3339,Z4139⟩,⟨Z1516,(R u121 Z2519 121),Z3696,Z1516⟩⟩,⟨⟨Z451,(R u101 Z1892 101),Z2797,(R Z3958 u76 76)⟩,⟨Z777,(R Z2169 u122 122),(R u121 Z3144 121),(R Z4071 u96 96)⟩,⟨(R u71 Z1165 71),Z2368,Z3446,(R Z4155 u124 124)⟩,⟨Z1557,Z2613,Z3760,Z1557⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R u37 (R u1 Z1672 1) 37),Z2661,Z3858⟩,⟨(R (R Z621 u5 5) u9 9),(R u101 Z1940 101),Z2843,Z4001⟩,⟨(R (R (R Z969 u67 67) u81 81) u91 91),Z2232,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4110⟩,⟨(R u92 (R u90 Z1326 90) 92),Z2412,Z3591,(R u92 (R u90 Z1326 90) 92)⟩⟩,⟨⟨(R u71 Z320 71),Z1787,(R u37 Z2716 37),Z3882⟩,⟨Z701,Z2029,Z2907,(R (R Z4035 u91 91) u96 96)⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z2272 u76 76) u124 124),Z3304,(R Z4127 u124 124)⟩,⟨(R Z1495 u89 89),Z2463,Z3654,(R Z1495 u89 89)⟩⟩,⟨⟨(R u71 Z365 71),Z1852,Z2780,(R (R Z3945 u76 76) u96 96)⟩,⟨(R u71 Z751 71),Z2117,(R u58 (R u57 Z2952 57) 58),Z4057⟩,⟨Z1127,Z2333,Z3359,Z4143⟩,⟨(R u90 Z1533 90),(R Z2564 u49 49),Z3719,(R u90 Z1533 90)⟩⟩,⟨⟨(R u90 (R u73 Z476 73) 90),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2803,Z3964⟩,⟨(R (R Z807 u76 76) u96 96),(R (R Z2194 u41 41) u59 59),(R (R Z3182 u61 61) u64 64),(R Z4075 u96 96)⟩,⟨(R u71 Z1172 71),Z2373,Z3465,(R Z4159 u124 124)⟩,⟨Z1562,Z2621,Z3764,Z1562⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z1594,Z2644,Z3793⟩,⟨Z503,(R u37 Z1909 37),Z2811,Z3970⟩,⟨Z864,Z2218,Z3194,Z4089⟩,⟨Z1191,Z2382,Z3524,Z4164⟩⟩,⟨⟨Z264,Z1728,(R u84 Z2677 84),Z3863⟩,⟨(R u73 Z638 73),(R u37 (R u7 Z1974 7) 37),Z2869,Z4007⟩,⟨(R u92 (R u84 Z1011 84) 92),Z2237,Z3246,Z4115⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z2430,Z3615,(R (R (R Z1363 u25 25) u28 28) u59 59)⟩⟩,⟨⟨(R u71 Z332 71),Z1818,(R u101 Z2736 101),(R Z3895 u76 76)⟩,⟨(R u7 Z710 7),Z2051,(R u121 Z2935 121),(R Z4044 u91 91)⟩,⟨Z1080,(R u37 Z2278 37),Z3321,Z4132⟩,⟨Z1502,Z2482,Z3666,Z1502⟩⟩,⟨⟨Z386,(R u37 Z1873 37),Z2790,(R Z3951 u76 76)⟩,⟨Z770,Z2156,(R (R (R Z3077 u28 28) u59 59) u64 64),(R Z4062 u124 124)⟩,⟨(R u7 Z1141 7),Z2356,Z3390,Z4148⟩,⟨(R u90 Z1544 90),(R Z2589 u122 122),Z3753,(R u90 Z1544 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1627 u28 28),Z2649,Z3824⟩,⟨(R Z567 u28 28),(R u101 Z1932 101),Z2821,Z3974⟩,⟨(R u90 (R u84 Z905 84) 90),Z2222,Z3204,Z4103⟩,⟨(R Z1205 u20 20),Z2389,Z3550,(R Z1205 u20 20)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1752,Z2685,Z3873⟩,⟨Z670,(R u101 (R u71 Z2000 71) 101),(R Z2883 u64 64),Z4011⟩,⟨Z1025,Z2241,Z3260,Z4119⟩,⟨Z1447,Z2446,Z3619,Z1447⟩⟩,⟨⟨(R u7 Z339 7),Z1842,Z2753,Z3927⟩,⟨(R u71 Z733 71),Z2060,(R u121 Z2940 121),(R Z4048 u91 91)⟩,⟨Z1098,(R u101 Z2307 101),Z3327,Z4136⟩,⟨Z1509,Z2486,Z3689,Z1509⟩⟩,⟨⟨(R u73 (R u65 Z431 65) 73),(R u37 (R Z1888 u5 5) 37),Z2794,(R Z3955 u76 76)⟩,⟨Z774,(R Z2166 u122 122),(R u121 Z3138 121),(R Z4068 u96 96)⟩,⟨Z1151,Z2365,Z3436,Z4152⟩,⟨Z1553,Z2594,Z3757,Z1553⟩⟩⟩,⟨⟨⟨Z152,(R (R Z1631 u28 28) u64 64),Z2655,Z3829⟩,⟨Z599,(R u101 Z1937 101),Z2834,Z3978⟩,⟨Z932,Z2229,(R Z3209 u122 122),Z4107⟩,⟨(R u84 Z1221 84),Z2408,Z3578,(R u84 Z1221 84)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z1762 u66 66) u97 97),Z2700,Z3879⟩,⟨Z679,Z2025,Z2888,Z4015⟩,⟨(R Z1046 u5 5),Z2251,Z3292,Z4124⟩,⟨(R (R Z1473 u25 25) u61 61),(R Z2460 u64 64),Z3645,(R (R Z1473 u25 25) u61 61)⟩⟩,⟨⟨(R u7 Z343 7),Z1846,Z2768,(R Z3941 u76 76)⟩,⟨(R u71 Z746 71),(R u121 Z2102 121),(R u58 (R u57 Z2948 57) 58),Z4054⟩,⟨Z1124,Z2325,Z3341,Z4140⟩,⟨Z1520,(R u121 Z2525 121),Z3708,Z1520⟩⟩,⟨⟨Z453,(R u101 Z1895 101),Z2798,(R Z3959 u76 76)⟩,⟨Z778,Z2170,(R u121 Z3149 121),(R Z4072 u96 96)⟩,⟨(R u71 Z1167 71),Z2369,Z3449,Z4156⟩,⟨Z1558,(R (R Z2615 u49 49) u59 59),Z3761,Z1558⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z1712,Z2664,Z3859⟩,⟨(R u73 Z631 73),Z1957,Z2855,(R Z4002 u96 96)⟩,⟨(R u92 (R u84 Z998 84) 92),Z2233,(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4111 u124 124)⟩,⟨(R u92 (R u90 Z1328 90) 92),Z2414,Z3593,(R u92 (R u90 Z1328 90) 92)⟩⟩,⟨⟨(R u71 Z321 71),Z1788,(R (R Z2722 u49 49) u61 61),Z3883⟩,⟨Z703,Z2030,Z2908,(R Z4038 u91 91)⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2273 u76 76) u124 124),(R (R Z3313 u96 96) u124 124),Z4128⟩,⟨(R Z1496 u89 89),Z2472,Z3656,(R Z1496 u89 89)⟩⟩,⟨⟨(R u71 Z367 71),Z1855,Z2781,(R Z3946 u76 76)⟩,⟨Z758,(R Z2139 u41 41),(R u58 (R u57 Z2954 57) 58),Z4058⟩,⟨Z1128,Z2340,Z3382,(R Z4144 u124 124)⟩,⟨Z1534,Z2573,Z3721,Z1534⟩⟩,⟨⟨(R u90 Z485 90),Z1905,Z2806,(R Z3965 u96 96)⟩,⟨(R (R Z809 u76 76) u96 96),(R Z2195 u59 59),Z3186,(R (R Z4076 u96 96) u124 124)⟩,⟨(R u71 Z1174 71),Z2374,Z3501,Z4160⟩,⟨Z1563,Z2633,Z3776,Z1563⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459842 ok2459842)
