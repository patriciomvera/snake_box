import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2486684 : Store4 := (node (node (node (node (node (lf 155653) (lf 112713432342661) (lf 7315742819) (lf 3228009)) (node (lf 14295408787) (lf 123709085556881) (lf 974947) (lf 14295408787)) (node (lf 12819095703) (lf 123709622509769) (lf 17248936127) (lf 12819095703)) (node (lf 16040583343) (lf 123710025212121) (lf 3457325) (lf 16040583343))) (node (node (lf 11074183301) (lf 1646665) (lf 68727060930637) (lf 3449251)) (node (lf 963857191877664914) (lf 14698586323) (lf 1859795) (lf 963857191877664914)) (node (lf 1335331) (lf 14698569883) (lf 3162371) (lf 1335331)) (node (lf 169332575715348) (lf 15772459235) (lf 3506497) (lf 169332575715348))) (node (node (lf 13758505101) (lf 1925339) (lf 62129856929895) (lf 1835104)) (node (lf 1270064574955216914) (lf 8117540287063797563540) (lf 8389615723) (lf 1270064574955216914)) (node (lf 126455515504802) (lf 139103053766869) (lf 3195149) (lf 126455515504802)) (node (lf 11585104751532957909018) (lf 9003074083391570215076) (lf 3260747) (lf 11585104751532957909018))) (node (node (lf 11879587985) (lf 15906480325) (lf 13577380161132323242064) (lf 11879587985)) (node (lf 14832607381) (lf 972895731106496662) (lf 114852675792889672658419804) (lf 14832607381)) (node (lf 20133543948) (lf 1576312652513886238) (lf 3440927) (lf 20133543948)) (node (lf 1564831) (lf 7047274597) (lf 3244383) (lf 1564831)))) (node (node (node (lf 1335429) (lf 125908377247941) (lf 16040960235) (lf 3342703)) (node (lf 14295408773) (lf 132505178546321) (lf 1007699) (lf 14295408773)) (node (lf 2214846489) (lf 123709622493337) (lf 140753462083774) (lf 2214846489)) (node (lf 1466419) (lf 8302034753247350751392) (lf 3391797) (lf 1466419))) (node (node (lf 4899020805) (lf 99135754527527676485877768) (lf 7315693645) (lf 3416479)) (node (lf 10330320810210796666888) (lf 14698569875) (lf 8389566565) (lf 10330320810210796666888)) (node (lf 12013838499) (lf 53332555817045) (lf 3252619) (lf 12013838499)) (node (lf 12819308723) (lf 15772442787) (lf 3195205) (lf 12819308723))) (node (node (lf 1302673) (lf 7315529805) (lf 1648378493627318318) (lf 1966192)) (node (lf 14698373275) (lf 9003002018649834291348) (lf 8255135803) (lf 14698373275)) (node (lf 19865075720) (lf 139103322218709) (lf 3211535) (lf 19865075720)) (node (lf 9224227824150620029082) (lf 108203214782563847118798918) (lf 3375445) (lf 9224227824150620029082))) (node (node (lf 1543675923) (lf 62128917192781) (lf 141303419347153) (lf 1543675923)) (node (lf 2214846491) (lf 53332287348821) (lf 14020088513050675347548) (lf 2214846491)) (node (lf 4228243495) (lf 15101321375) (lf 3260711) (lf 4228243495)) (node (lf 175930450886688) (lf 62129454227529) (lf 3514795) (lf 175930450886688)))) (node (node (node (lf 872488965) (lf 1630279) (lf 1941613) (lf 3457393)) (node (lf 47830836387863) (lf 1080978823225868432) (lf 679987) (lf 47830836387863)) (node (lf 6509830161) (lf 1794139) (lf 8658067569) (lf 6509830161)) (node (lf 3959840803) (lf 9445746396616225063072) (lf 3522869) (lf 3959840803))) (node (node (lf 9740205143287027277828) (lf 8560262142083443769540) (lf 139104127639781) (lf 3383707)) (node (lf 119309428007063) (lf 102762089264516544363790356) (lf 958565) (lf 119309428007063)) (node (lf 15302172834) (lf 68725987057749) (lf 3449251) (lf 15302172834)) (node (lf 104465954128038) (lf 13134604255219359170628) (lf 3375433) (lf 104465954128038))) (node (node (lf 1187857) (lf 5167947789) (lf 16175194287) (lf 1187857)) (node (lf 12684894363) (lf 103367511432038939215151174) (lf 16980598971) (lf 12684894363)) (node (lf 7181131819) (lf 16980386013) (lf 3162391) (lf 7181131819)) (node (lf 4228341807) (lf 131407277777095) (lf 3490133) (lf 4228341807))) (node (node (lf 7748434236364146507923) (lf 62128917192721) (lf 9445818464106941382832) (lf 7748434236364146507923)) (node (lf 6375596055) (lf 48934106505241) (lf 139104664527037) (lf 6375596055)) (node (lf 11879702695) (lf 1843297) (lf 3457321) (lf 11879702695)) (node (lf 55531042054213) (lf 13282160193960349040712) (lf 3424613) (lf 55531042054213)))) (node (node (node (lf 4630683653) (lf 127008023060679) (lf 7315742821) (lf 3162487)) (node (lf 10671562903) (lf 6107603027) (lf 2007251) (lf 10671562903)) (node (lf 10805780625) (lf 16846135515) (lf 17249050849) (lf 10805780625)) (node (lf 12550824099) (lf 6778806307) (lf 3375425) (lf 12550824099))) (node (node (lf 110511187435657) (lf 8560262142083443753096) (lf 139104127590605) (lf 138551887888456)) (node (lf 7969714099905612644488) (lf 119311307530437) (lf 16443547861) (lf 7969714099905612644488)) (node (lf 6912598055) (lf 12839492374438441861196) (lf 3178761) (lf 6912598055)) (node (lf 104465551376534) (lf 9003074085041039229124) (lf 3490121) (lf 104465551376534))) (node (node (lf 5436088337) (lf 14027432133) (lf 1080995317913796782) (lf 5436088337)) (node (lf 14832328845) (lf 122610110882003) (lf 16846250171) (lf 14832328845)) (node (lf 102266259726498) (lf 1826911) (lf 3424537) (lf 102266259726498)) (node (lf 1564859) (lf 1071983720075411622) (lf 3539287) (lf 1564859))) (node (node (lf 1677893637) (lf 123709085556937) (lf 958563) (lf 1677893637)) (node (lf 12819112095) (lf 53332287234073) (lf 9445872513899808129212) (lf 12819112095)) (node (lf 12819226795) (lf 106390194929471084095537232) (lf 3309867) (lf 12819226795)) (node (lf 11953940561512800755716) (lf 132506789388489) (lf 3359079) (lf 11953940561512800755716))))) (node (node (node (node (lf 286725) (lf 125908377215173) (lf 7315742763) (lf 3441003)) (node (lf 10268876933) (lf 132505178579089) (lf 974931) (lf 10268876933)) (node (lf 14966841503) (lf 123709622509721) (lf 140754267521246) (lf 14966841503)) (node (lf 11879694480) (lf 123710025212113) (lf 3522861) (lf 11879694480))) (node (node (lf 13221798021) (lf 57729796874311) (lf 8389533805) (lf 3187075)) (node (lf 1253401) (lf 14295916691) (lf 1728691) (lf 1253401)) (node (lf 10699552943005631823907) (lf 16846119067) (lf 3187075) (lf 10699552943005631823907)) (node (lf 169332575715348) (lf 15369789603) (lf 3522881) (lf 169332575715348))) (node (node (lf 13758472325) (lf 15705260236) (lf 62129856929839) (lf 138553498501216)) (node (lf 12550660251) (lf 9003002018649834406036) (lf 8389615707) (lf 12550660251)) (node (lf 19864535048) (lf 14832853205) (lf 3244301) (lf 19864535048)) (node (lf 105016045559979) (lf 9003074085041038983332) (lf 3342667) (lf 105016045559979))) (node (node (lf 14027071633) (lf 15906611405) (lf 13577380161132323209296) (lf 14027071633)) (node (lf 990879889287708812) (lf 999917878962077846) (lf 14020102025499227619436) (lf 990879889287708812)) (node (lf 1433647) (lf 123710025195735) (lf 3178785) (lf 1433647)) (node (lf 8657559585) (lf 62129454243913) (lf 3277151) (lf 8657559585)))) (node (node (node (lf 1335443) (lf 117111747289221) (lf 15906726059) (lf 3375473)) (node (lf 954846693886673028) (lf 132506252353681) (lf 1007667) (lf 954846693886673028)) (node (lf 6509830175) (lf 119311307448473) (lf 137454927200446) (lf 6509830175)) (node (lf 483379) (lf 9445746397716005191840) (lf 3424565) (lf 483379))) (node (node (lf 1677860873) (lf 99135754527527676485861384) (lf 8389501005) (lf 3441021)) (node (lf 10330573015638421454868) (lf 981902380739747986) (lf 8389566549) (lf 10330573015638421454868)) (node (lf 11476983971) (lf 68725987057755) (lf 3285391) (lf 11476983971)) (node (lf 12819259559) (lf 1876069) (lf 3227973) (lf 12819259559))) (node (node (lf 1433745) (lf 5436448781) (lf 132507192090855) (lf 138554572243056)) (node (lf 102815008776339) (lf 1761367) (lf 2072827) (lf 102815008776339)) (node (lf 1400875) (lf 15101305045) (lf 3244303) (lf 1400875)) (node (lf 9224227823600260169882) (lf 108203214782563847118798886) (lf 3391829) (lf 9224227823600260169882))) (node (node (lf 10134659219) (lf 62128917192777) (lf 9445818464107210014928) (lf 10134659219)) (node (lf 2214846487) (lf 48934106603593) (lf 14020102025498824900700) (lf 2214846487)) (node (lf 7449468967) (lf 14967070935) (lf 3375401) (lf 7449468967)) (node (lf 21475885088) (lf 7584161893) (lf 3539297) (lf 21475885088)))) (node (node (node (lf 1409359877) (lf 56630687899719) (lf 68727060930667) (lf 3482023)) (node (lf 1252017190694215698) (lf 1080987069898621072) (lf 111830139851395718072385586) (lf 1252017190694215698)) (node (lf 10625756950164884619280) (lf 6376104027) (lf 8658067553) (lf 10625756950164884619280)) (node (lf 1532083) (lf 1859683) (lf 3359035) (lf 1532083))) (node (node (lf 84122371432581) (lf 7969930299079227113608) (lf 139104396091621) (lf 1245208)) (node (lf 88520954912905) (lf 102762974726248130400632852) (lf 958549) (lf 88520954912905)) (node (lf 15302172804) (lf 68725987057741) (lf 3482023) (lf 15302172804)) (node (lf 104465954128022) (lf 13134604257418382426180) (lf 3408201) (lf 104465954128022))) (node (node (lf 1140957193) (lf 7315628109) (lf 16040943847) (lf 1140957193)) (node (lf 14832378011) (lf 103366625961301253300994070) (lf 2056427) (lf 14832378011)) (node (lf 10994736881380318601250) (lf 139103053717709) (lf 3211543) (lf 10994736881380318601250)) (node (lf 4228341791) (lf 1071984270166999238) (lf 3539285) (lf 4228341791))) (node (node (lf 1220629) (lf 12396644407632368042000) (lf 9445818463007429755056) (lf 1220629)) (node (lf 6375858207) (lf 53332287332425) (lf 9445872513900345131228) (lf 6375858207)) (node (lf 12819243183) (lf 53332555735073) (lf 3506473) (lf 12819243183)) (node (lf 46734143692805) (lf 132506789404901) (lf 3457381) (lf 46734143692805)))) (node (node (node (lf 10000343173) (lf 14362935495) (lf 8389501035) (lf 3228023)) (node (lf 14429659287) (lf 5704933395) (lf 2007219) (lf 14429659287)) (node (lf 15100813465) (lf 14967070931) (lf 17248952545) (lf 15100813465)) (node (lf 12550824083) (lf 7181492323) (lf 3408193) (lf 12550824083))) (node (node (lf 83572548509828) (lf 181426532859980) (lf 1080994218402152652) (lf 1736788)) (node (lf 1269787) (lf 119311307530389) (lf 7986798679) (lf 1269787)) (node (lf 1324114368627269666) (lf 123709890978005) (lf 3211529) (lf 1324114368627269666)) (node (lf 1515672) (lf 9003074085041039229092) (lf 3162443) (lf 1515672))) (node (node (lf 11879456909) (lf 14832771277) (lf 1974385) (lf 11879456909)) (node (lf 14832607387) (lf 122610110881991) (lf 16846119099) (lf 14832607387)) (node (lf 128654538793122) (lf 53332690034775) (lf 3473689) (lf 128654538793122)) (node (lf 12819325103) (lf 1908841) (lf 3277149) (lf 12819325103))) (node (node (lf 5704458261) (lf 132505178579145) (lf 958547) (lf 5704458261)) (node (lf 14966595743) (lf 123709622509781) (lf 9335178535360133824700) (lf 14966595743)) (node (lf 16040452267) (lf 106390194929471084095537184) (lf 3375405) (lf 16040452267)) (node (lf 11953940565911115702276) (lf 128108541542600) (lf 3408231) (lf 11953940565911115702276))))) (node (node (node (node (lf 141839281831940) (lf 117111478853765) (lf 7449960491) (lf 3162479)) (node (lf 14295441557) (lf 132506252353737) (lf 974899) (lf 14295441557)) (node (lf 8191210140627843104918) (lf 119311441666201) (lf 140754267521214) (lf 8191210140627843104918)) (node (lf 16107577518) (lf 141302345474257) (lf 3359023) (lf 16107577518))) (node (node (lf 1122313) (lf 99135754527527676485877828) (lf 7584194637) (lf 3219847)) (node (lf 18143619768341) (lf 14698602707) (lf 1126034062429536434) (lf 18143619768341)) (node (lf 11208532131) (lf 9224371956933029675162) (lf 3195139) (lf 11208532131)) (node (lf 169332575715348) (lf 15772475619) (lf 3547567) (lf 169332575715348))) (node (node (lf 385041) (lf 1679437) (lf 62129856897071) (lf 1867876)) (node (lf 12550627475) (lf 9002984002601856041108) (lf 8389615675) (lf 12550627475)) (node (lf 19865075750) (lf 16980353243) (lf 3326221) (lf 19865075750)) (node (lf 105016045559963) (lf 1892455) (lf 3178833) (lf 105016045559963))) (node (node (lf 14027202705) (lf 8707854109071898083468) (lf 13577380161132188991568) (lf 14027202705)) (node (lf 990895282853200020) (lf 999917328870719638) (lf 14020102025499227619420) (lf 990895282853200020)) (node (lf 3154468903) (lf 15101321435) (lf 3359011) (lf 3154468903)) (node (lf 21475344416) (lf 7584161895) (lf 3318163) (lf 21475344416)))) (node (node (node (lf 10872832132) (lf 125908377182341) (lf 16040943787) (lf 3408241)) (node (lf 1237015) (lf 1080987069898653896) (lf 811091) (lf 1237015)) (node (lf 2214797329) (lf 123709622395033) (lf 2105473) (lf 2214797329)) (node (lf 417827) (lf 9445746397716005126304) (lf 3473717) (lf 417827))) (node (node (lf 4899086345) (lf 114912455614661) (lf 132507057873125) (lf 3473789)) (node (lf 10330573015638421454856) (lf 1744981) (lf 1024117) (lf 10330573015638421454856)) (node (lf 8338730055520019054755) (lf 68725718605909) (lf 3293443) (lf 8338730055520019054755)) (node (lf 12819259543) (lf 59930430971973) (lf 3162439) (lf 12819259543))) (node (node (lf 1433759) (lf 6241755205) (lf 16175194347) (lf 2064508)) (node (lf 120409073901723) (lf 65427317907527) (lf 16980599019) (lf 120409073901723)) (node (lf 3959808043) (lf 139103322218701) (lf 3260687) (lf 3959808043)) (node (lf 16980091067) (lf 108203214755541699262988326) (lf 3424597) (lf 16980091067))) (node (node (lf 10403111059) (lf 53331750363153) (lf 9445818464107210014896) (lf 10403111059)) (node (lf 4228128799) (lf 48934106603545) (lf 141304224653533) (lf 4228128799)) (node (lf 7449600047) (lf 14967038111) (lf 3408169) (lf 7449600047)) (node (lf 1613893) (lf 7047258185) (lf 3375461) (lf 1613893)))) (node (node (node (lf 4630585349) (lf 179226167279687) (lf 7584194667) (lf 3359091)) (node (lf 1252047977422446610) (lf 1728595) (lf 2056437) (lf 1252047977422446610)) (node (lf 15100813471) (lf 6241869851) (lf 8657969249) (lf 15100813471)) (node (lf 1466531) (lf 6913040483) (lf 3277119) (lf 1466531))) (node (node (lf 110510650499205) (lf 8560226109437932765320) (lf 132507057823949) (lf 1523770)) (node (lf 101715631349897) (lf 102762974708232082422267924) (lf 16980549861) (lf 101715631349897)) (node (lf 1368103) (lf 68725718556749) (lf 3514795) (lf 1368103)) (node (lf 101167016493206) (lf 13134604257418583777348) (lf 3424585) (lf 101167016493206))) (node (node (lf 2214731785) (lf 6241755149) (lf 16040943791) (lf 2214731785)) (node (lf 12684845205) (lf 103367511432038939215151126) (lf 2056411) (lf 12684845205)) (node (lf 129204361715875) (lf 16980353237) (lf 3375385) (lf 129204361715875)) (node (lf 1432179320012783646) (lf 1071984270166999206) (lf 3359063) (lf 1432179320012783646))) (node (node (lf 1677893651) (lf 12396716465226405969936) (lf 974965) (lf 1677893651)) (node (lf 86441664369572614550798358) (lf 53332287332377) (lf 9445872513900345131196) (lf 86441664369572614550798358)) (node (lf 16040468655) (lf 70925010313249) (lf 3522857) (lf 16040468655)) (node (lf 55531042021381) (lf 128108608659657) (lf 3506533) (lf 55531042021381)))) (node (node (node (lf 11074084997) (lf 15436677319) (lf 68727060930661) (lf 3252619)) (node (lf 14429642899) (lf 6107619411) (lf 2056403) (lf 14429642899)) (node (lf 15100813457) (lf 16846151899) (lf 141304224686305) (lf 15100813457)) (node (lf 20669939732) (lf 6913024035) (lf 3440961) (lf 20669939732))) (node (node (lf 1155085) (lf 1794253) (lf 1135039063399416012) (lf 138552693194836)) (node (lf 32437673615379) (lf 121510330785989) (lf 205616661184598) (lf 32437673615379)) (node (lf 15503515811) (lf 139103322218715) (lf 3227913) (lf 15503515811)) (node (lf 67624193450027) (lf 8707908163813707907236) (lf 3195211) (lf 67624193450027))) (node (node (lf 10805715081) (lf 15906513101) (lf 13577380161132323242088) (lf 10805715081)) (node (lf 14832607393) (lf 999917878962176198) (lf 2072701) (lf 14832607393)) (node (lf 20133003276) (lf 53332690001951) (lf 3490073) (lf 20133003276)) (node (lf 12819325087) (lf 62129454243941) (lf 3342685) (lf 12819325087))) (node (node (lf 5704425477) (lf 114912724066449) (lf 958515) (lf 5704425477)) (node (lf 10671579287) (lf 119311441764553) (lf 9445872510601273245884) (lf 10671579287)) (node (lf 12819226791) (lf 106390194929471083827036192) (lf 3391789) (lf 12819226791)) (node (lf 117111747322053) (lf 131957033582792) (lf 3424615) (lf 117111747322053))))) (node (node (node (node (lf 1204357) (lf 125907571875973) (lf 109412288176133265261609002) (lf 3285391)) (node (lf 117108257235077) (lf 123709085524113) (lf 1007715) (lf 117108257235077)) (node (lf 1318945) (lf 123709622493385) (lf 140754267390142) (lf 1318945)) (node (lf 16107577488) (lf 9445746397716005191888) (lf 3375413) (lf 16107577488))) (node (node (lf 1677795333) (lf 99135754527523827993837576) (lf 8389501029) (lf 3391869)) (node (lf 48930482233353) (lf 14430134419) (lf 2007157) (lf 48930482233353)) (node (lf 11476967587) (lf 1810525) (lf 3227907) (lf 11476967587)) (node (lf 20670480404) (lf 15504007331) (lf 3178821) (lf 20670480404))) (node (node (lf 148437157003280) (lf 5436448837) (lf 1648379043718709294) (lf 1884262)) (node (lf 14698111123) (lf 9003002017000365523092) (lf 8255266875) (lf 14698111123)) (node (lf 162734700544008) (lf 123709890928845) (lf 3162383) (lf 162734700544008)) (node (lf 9224227824150620029098) (lf 65428391780391) (lf 3244369) (lf 9224227824150620029098))) (node (node (lf 7674638256168252833928) (lf 1712209) (lf 132507192107217) (lf 7674638256168252833928)) (node (lf 990895282853150860) (lf 1777753) (lf 14020102025499227553884) (lf 990895282853150860)) (node (lf 4228243499) (lf 15101321431) (lf 3227943) (lf 4228243499)) (node (lf 21475885118) (lf 7047274569) (lf 3490145) (lf 21475885118)))) (node (node (node (lf 1089541) (lf 954875284611965060) (lf 9224444023324234498218) (lf 3441009)) (node (lf 47830433718291) (lf 1008921229187940496) (lf 811059) (lf 47830433718291)) (node (lf 6509830169) (lf 977398781112287384) (lf 70926889525345) (lf 6509830169)) (node (lf 417811) (lf 9445746397715736690848) (lf 3506485) (lf 417811))) (node (node (lf 4899151881) (lf 128107132035271) (lf 139104396091627) (lf 3539325)) (node (lf 10330573015638421438472) (lf 102762974726248130400632900) (lf 7852564565) (lf 10330573015638421438472)) (node (lf 11074289796) (lf 53332555767885) (lf 3350935) (lf 11074289796)) (node (lf 12819161239) (lf 13134604257418583777378) (lf 3227975) (lf 12819161239))) (node (node (lf 11678236816) (lf 7315497029) (lf 16175194343) (lf 11678236816)) (node (lf 981886983952621714) (lf 65427317907479) (lf 16980599003) (lf 981886983952621714)) (node (lf 3959775267) (lf 15101305037) (lf 3326223) (lf 3959775267)) (node (lf 1564735) (lf 108203214782563847118569510) (lf 3473749) (lf 1564735))) (node (node (lf 14161240211) (lf 62127843385361) (lf 9445818464107209818288) (lf 14161240211)) (node (lf 4228112407) (lf 53332287348809) (lf 141304224653501) (lf 4228112407)) (node (lf 11142328850567594852390) (lf 1008928926708973726) (lf 3424553) (lf 11142328850567594852390)) (node (lf 46734412161093) (lf 7584161865) (lf 3391845) (lf 46734412161093)))) (node (node (node (lf 4630618117) (lf 179227241021511) (lf 68726792478821) (lf 3539315)) (node (lf 10268893331) (lf 5839167571) (lf 2007267) (lf 10268893331)) (node (lf 123705863954585) (lf 14967087323) (lf 17249050865) (lf 123705863954585)) (node (lf 1466515) (lf 7181475939) (lf 3350935) (lf 1466515))) (node (node (lf 110511187370117) (lf 8560262142083443769480) (lf 139104396091597) (lf 1638472)) (node (lf 6789122479188201341064) (lf 102762974726248130400518164) (lf 16980549845) (lf 6789122479188201341064)) (node (lf 6912532515) (lf 12839366271999406669900) (lf 3547567) (lf 6912532515)) (node (lf 104465954029718) (lf 130307766132933) (lf 3457353) (lf 104465954029718))) (node (node (lf 5435957257) (lf 7315496973) (lf 16040911023) (lf 5435957257)) (node (lf 12684845197) (lf 103367511405016791359471638) (lf 2056379) (lf 12684845197)) (node (lf 129205167055019) (lf 16980353229) (lf 3408153) (lf 129205167055019)) (node (lf 12819325103) (lf 1044962122311188646) (lf 3408215) (lf 12819325103))) (node (node (lf 5704425491) (lf 12396716473473078755344) (lf 1007733) (lf 5704425491)) (node (lf 10805829783) (lf 48933972287513) (lf 9445872513900345000124) (lf 10805829783)) (node (lf 11745452199) (lf 70925010280481) (lf 3195179) (lf 11745452199)) (node (lf 11953868503918762827780) (lf 132506789404873) (lf 3539301) (lf 11953868503918762827780)))) (node (node (node (lf 11074117765) (lf 15436792007) (lf 7584194661) (lf 3277175)) (node (lf 14429708439) (lf 14430150867) (lf 2056371) (lf 14429708439)) (node (lf 123705863905425) (lf 14967070875) (lf 141304157569248) (lf 123705863905425)) (node (lf 20670480434) (lf 15504023779) (lf 3473729) (lf 20670480434))) (node (node (lf 1207006482650996740) (lf 1925325) (lf 1957999) (lf 1753174)) (node (lf 50031738740763) (lf 9003002018649834406084) (lf 2056315) (lf 50031738740763)) (node (lf 15503581351) (lf 15101305051) (lf 3178765) (lf 15503581351)) (node (lf 11585104751532957909034) (lf 9003056068993060733092) (lf 3244363) (lf 11585104751532957909034))) (node (node (lf 11879456905) (lf 14832738501) (lf 13577312605488510992464) (lf 11879456905)) (node (lf 12684796045) (lf 999917878962176150) (lf 70926889607261) (lf 12684796045)) (node (lf 20133543978) (lf 52232909938719) (lf 3326235) (lf 20133543978)) (node (lf 1564847) (lf 57731273498697) (lf 3211615) (lf 1564847))) (node (node (lf 117108257235091) (lf 132506252353741) (lf 1007735) (lf 117108257235091)) (node (lf 14966579355) (lf 119311441764505) (lf 17248936159) (lf 14966579355)) (node (lf 16040452263) (lf 106390194929469984315408416) (lf 3440941) (lf 16040452263)) (node (lf 125907840344261) (lf 1925227) (lf 3539303) (lf 125907840344261))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xada327c203057d 0x13a158c2b108f6 0x162215bc11d022a 0x131427146518c52) (w 0x14c6298858a8ca7 0x16fa32ac34909e5 0x1411d85270c3a 0xcf41a682428caf)) (q (w 0x172e31485ca8cb3 0x17ca2d1c5370b45 0x19762c6865b8c26 0x14a4293465f875e) (w 0x18942a44527800a 0x14a600280470a4a 0x17e2330c6210b39 0x19962f686638c62))) (q (q (w 0xe32333c2a90949 0x18a431346698516 0x682335c59b0c4f 0x14d42e8466d8316) (w 0x1746298862a8a6b 0x14be023852f0a9d 0x13a2a7c6150925 0xa8c1614615823e)) (q (w 0x14d42c7466f80fe 0x162431485568ce3 0x14de29b85908b13 0x7022c8c26708bd) (w 0x18842fe46738176 0x19d6313860c8bfb 0x179a33bc29f05c1 0xd5427b45e78bd2)))) (q (q (q (w 0x19ee1a582c28cf3 0x6c40da81010141 0x152431285bc8cfb 0x182a33fc0470476) (w 0xea4252460b8c62 0x169c31185508753 0x15a630385688aa3 0x322f8c6210be1)) (q (w 0xa141c8468180fe 0x1a16185863a8d07 0x166a2bbc6250aed 0x1a260ce86878ca2) (w 0xad22bec6290af9 0x1a04162468b852e 0x1a0625c84a10746 0x17ba346c2a10585))) (q (q (w 0x184c2c045ef8c52 0x1632314c62d0b03 0x3e4027468f8a66 0x19741d840f982e6) (w 0x80c1df46918346 0x184c31646938972 0x58431484e28d2b 0x1a5e26284e48c53)) (q (w 0x72a170c21905c1 0x113c282469989ae 0x1a7626584f28d37 0x1a7e130825f09e5) (w 0x7ac350c687034d 0x1a961cf83b88d47 0x18ea353c68703d5 0x12b431e46a98966))))) (q (q (q (q (w 0x19c415a463d8966 0x17e630585f88d57 0x182e142830d0721 0x5740b0840302a5) (w 0x1ab60ec81b28807 0x141a357c1cd09ed 0x1ace28c86b186ce 0x7760ed81dd009d)) (q (w 0x1a8c0f5847d0d11 0x16f62de823a8d13 0x1392351c2030771 0x125427e46b58916) (w 0x18842e644f989f2 0x173632e819e89fb 0x121c24586b78762 0x68424882b48d73))) (q (q (w 0xb5235dc07b05ee 0x188431546bd852e 0x1b062e884e28d7f 0x1492361c18b034a) (w 0x62c0cf46c58c4a 0x148c2dd823a8d8f 0x1840ba804e8b77 0x1b26144804e82eb)) (q (w 0xb1234dc4cb0d35 0xe841dc46cb810e 0xa8415f46cd885a 0xd8c15282dc8d9f) (w 0x1134217846a8da3 0x80c1fa83be8da7 0xa8416346d5873e 0x1b6610482be8daf)))) (q (q (q (w 0x1b6e07d8061009d 0x7542a686070b29 0xbc13941d5808e 0x148c2b185c50226) (w 0x5240b480470a8e 0x67a02cc059028a 0x240994523895a 0x18c42ea41318262)) (q (w 0x12cc03d81a68267 0x16561a086d68a9b 0x17561d7848709c5 0xe7c10c83f507ad) (w 0xfbc13582288c0f 0x185608b86148daf 0x17022aec5e90ab9 0x176c295c23b0a56))) (q (q (w 0x1b7603d82b48b83 0x1b7e17b802f015d 0xad2370c1f10d15 0x2aa371c3b1091a) (w 0x512372c2f5021e 0xfa41da46e7826a 0x16fc11d46e983e2 0x1bae33085b48b7f)) (q (w 0xeea330c6610add 0x18842b746ed87e6 0x198633081488adf 0x33a299c5330ae1) (w 0x162405746ef81fe 0x15262a480468de3 0x17ca2acc6210ab1 0x84c1e645f38d2a)))))) (q (q (q (q (q (w 0x1bce33a84648d2b 0xaca2b8c68f0ae1 0x1224159468f8922 0xe6c1ce86568deb) (w 0x17ce2f983ae8def 0xb0616084990591 0xb02136c26d0451 0xc92164c34b060e)) (q (w 0x12cc36e46f98682 0x2bc2c481a08dbb 0x1bf61f581488df7 0x8ea35ac47d0d69) (w 0x19c4159423b8b86 0x15aa37fc1a10b87 0x2cc01d47018cc6 0x16c200dc05d0036))) (q (q (w 0x17611282d10266 0x14f2059c44f07a5 0x23416b453d8c3a 0x16ae30e85aa8e07) (w 0x148631185210009 0x162e2c586bf09c9 0x68235fc39f0165 0x120c37f458b8b16)) (q (w 0x9ac2324705890a 0x1c2614b82d68e0f 0xef61e184970779 0x13a1e1c287071d) (w 0xaca385c1df03c2 0x86416e470d852e 0xfdc22784708e1f 0x1c4e10c82e28e23)))) (q (q (q (w 0x158a38ac4530a09 0xf622b1c5470c46 0x158c0234717887e 0x1c6622685048ac7) (w 0x68238dc3670a15 0xc5c283468f8d1e 0x127c28343198632 0x1c7e14383888e3b)) (q (w 0x153a390c4d9038d 0xc041c3454f8c62 0x1c9604e81b28e47 0x4b2393c48f075d) (w 0x18407c47298746 0x164e318859281f3 0x12395c1c10b0e 0x1b142a945258a4a))) (q (q (w 0x8641e94553800a 0x1cb6143804e8d8b 0x1b522cac4b70b29 0x145c36946d58972) (w 0x1cbe256866c8da7 0x1be2398c4ad0d2d 0x12bc37446f98542 0x1b0e25686c28dd3)) (q (w 0x1c1235cc4770d71 0x12cc35d470588ea 0x1b8e25786e28d77 0x11a002c52d0009) (w 0x151c023452d8a96 0x3d62b080f4808f 0x5ba091c5650245 0x180c203416f8b0a))))) (q (q (q (q (w 0x124e30b8492880f 0x12f22a3c61f0979 0x186c25e454b8c32 0x48e3188122897b) (w 0x16da0b7c63102dd 0x184c30845618c26 0x16162f485b88acb 0x160a2dac6210b69)) (q (w 0x16942ba45838b4a 0x169631185ac8aeb 0x11a2d6c6230c09 0x188c2a540478c46) (w 0x150631285408a97 0x14922d4c6250b51 0x18942de45258c4a 0x16be30e85ae8b6f))) (q (q (w 0x18022b3c61d0acd 0x187425e45b98c3a 0x162f28004897b 0x157a2a2c5970a89) (w 0x133c37c455f8b2e 0x165e26286c2899f 0xb1a02cc0ed00b1 0xf022dec49b0946)) (q (w 0x63c29345e58972 0x12e432745e9831a 0x64c0ec86988c03 0x18161d084a48c07) (w 0xe9420746118972 0x146c1c8461388a6 0x127416146178516 0x114c1e94619892a)))) (q (q (q (w 0x187620883ae8c37 0x187e01782f90dad 0x19fa310c03d02c1 0x15842ad462384d2) (w 0x1586375822a8ab7 0x1896259807b0341 0x18c62cd8651033d 0x48a224c44908c1)) (q (w 0x5221cec14f073a 0x1912327c02f07de 0x107c2798699896a 0x7c437146c38822) (w 0x16bc10b46d787da 0xcbc11d45af8a5a 0x7c41d846eb8652 0x155609985548df3))) (q (q (w 0xa5c17a86e505aa 0x1ae03580a08e67 0x89c1d885ef0b65 0x9d42dd85c48b67) (w 0xe541f083ae84eb 0x1cde21f83d28e6b 0xfa353c6a70cd9 0x1ce636e801704a2)) (q (w 0x6e239dc5710291 0x14fa39ec135011a 0x57c01f81510b76 0x124436e473f82c2) (w 0x17d429b85350346 0x14122fac3b10bee 0x13ea3a0c1cf087e 0x9923a1c4cd0862))))))) (q (q (q (q (q (q (w 0x1464320474583da 0x1d26353810f0e8f 0x1d2e14c83290565 0x18ec03d86a90e91) (w 0x145c32447498c66 0x1ce436181608e9b 0x150431f82ed052e 0x74426585490d62)) (q (w 0x166c32081e7039e 0x42408685350b02 0x163c2c68651021e 0x1ec354866d0d4e) (w 0x19b63a486330c76 0x9fc02087450db9 0x13c1768297086e 0x1134228863f0486))) (q (q (w 0x1414358836506d2 0x43c0e786410a0e 0x163c29a86a703ce 0x62c0d086510b36) (w 0x19b432484cb00f6 0x18cc31a86a90e92 0x159c09d466d8c76 0x19b6336864c8acf)) (q (w 0x252361c1350e2d 0xc4c15940958aa6 0x7440f347178532 0x4240e981e88e73) (w 0x14ac2ed83388e8b 0xacc12682b48673 0x9a41978378849b 0x176e013814886f3)))) (q (q (q (w 0x149c2a484430b7d 0x93419c44438a4a 0x149638b82b30673 0x2be015810d015d) (w 0x18923a4c5e90b7d 0x10e4121474f8316 0x1d4e13f838c8ea3 0x1d5625a843309e5)) (q (w 0x51a09dc13b0289 0xfe410747578e7a 0x1d6e1d183c08eb3 0xeea3aec2a50949) (w 0x13823afc39f07ea 0xcda270c3350842 0x4340f545c18b82 0x1d8e01781f88ec3))) (q (q (w 0xcd4084816d0cfd 0x7ac0f384c10986 0x1d963b084e309d6 0x1d9e1d3813d07a9) (w 0xe64293476987ee 0x134c281476b8b7e 0x3a40e0476d889a 0x5ae0b581448edf)) (q (w 0x1dbe0e9876f03d1 0x3ae07580f106f5 0xeba3b8c0210019 0xa6c15a4773872e) (w 0x1d963b2845c8eeb 0x1c323bbc4990771 0xbb4345470d85da 0x27415382e08d17))))) (q (q (q (q (w 0xa9e21383ae813b 0x1d3c170c5d10e61 0x1d2c0f7867e8ef3 0x67a0f7c2f30562) (w 0x1dee27185d18ba2 0xf223bec4ad083a 0x18ac3b2477f887e 0x194429885650b36)) (q (w 0x12ac20e854d0b1a 0x19d633a845c8ecb 0xb123c0c4550a09 0xefc3c1c4970942) (w 0x14a23c2c4b90406 0x14b2294c091011e 0x321afc5bf06be 0x19da3c3c195032e))) (q (q (w 0x10643b947898136 0xe441b4872c8ee7 0xa1411c472d8716 0x17d625785f48f17) (w 0x12343c6c6ab0345 0x17d625785f5091e 0x172e32885cb0d75 0x72235dc12b02b5)) (q (w 0x1e32062c19b018a 0x12c40d1478d802a 0x1e43c686fa8f1f 0x1aee0bb86ba8f1b) (w 0x9923c8c0790d11 0x5fc282479384f6 0x19ac271417d82fa 0x1e5608581e88cd7)))) (q (q (q (w 0x7aa3cbc4cb0ea9 0x1dfc28146618cc2 0x1e662ce81e48eff 0x155616a85550155) (w 0x1e6e10680210779 0x17d23cec54f0b0d 0x17bc1d845f580f6 0x17e41e445d78bae)) (q (w 0x1e7e20f845c8bf3 0x1e8613583ef08c5 0xf222fcc5f908c5 0xe542eb47a38426) (w 0x9c431145d787be 0x188e10286ca84e3 0xb423d2c3a50949 0x14fc01f47a7852e))) (q (q (w 0x168c0f547a9808e 0x9ac1be45eb8bd6 0x65409e81b886fb 0x1c7638e81b28f57) (w 0x1eb61f182130451 0x17e2034c0690125 0x1ebe1f18213088a 0x104e20984c109c5)) (q (w 0x1ec61f2844508c5 0xee40f686ab034d 0xfac0a247b3873e 0x14441f587648f6b) (w 0x17d60f885f48ecb 0x1bdc2f085e90a9d 0x189424485c28bc3 0x170e03d86b509ca)))))) (q (q (q (q (q (w 0x18ac29b84fd0d1d 0x13f603d85c30c5e 0x1c722e1c6f309d5 0x67a07bc0f701f6) (w 0x1e42f4468f8e4e 0x1dfa379c1a7033e 0xd6c33f46f786b2 0x4440f5435d86ba)) (q (w 0x94c19585be8e3b 0x13923bfc4e509c6 0x16da3dbc32b0986 0xd823dcc32b0666) (w 0x144c0f545df8bbe 0x106c27147bb821e 0x40c28247bd8982 0x1a8a3dfc44f0a06))) (q (q (w 0x146c28146a38972 0x8643c447c186ce 0x1afe1f986be8f87 0x1b223e2c01503f5) (w 0xf52364c7110f7e 0xee23e3c44b074a 0x1f2e1cf87c9896a 0x123c1d847cd87e6)) (q (w 0x145c34d47cf833e 0x195625b86548d37 0x148629085a703ed 0x148c3e8c48b09c5) (w 0xbfc33b47d3884e 0xe5c3b546778136 0x130420b84e28ed7 0x1a0e1838682882f)))) (q (q (q (w 0x1d7237fc4b30dfd 0x10bc121475d89aa 0x1d423ebc4370fab 0x1cac29147518862) (w 0x13a23ecc18b098a 0x1944313819f0916 0x145432547db895a 0xfb42fa47dd8a26)) (q (w 0x135428345f585ee 0x3f405047df86ca 0xe541ee83ae81fb 0x7e42a880928fc3) (w 0xabc075807d00ee 0x1182049c4b30566 0x1b407e40eb8822 0x13ac23b84e680db))) (q (q (w 0x139e109822481fb 0xc92275c06d0c05 0x5442034551867e 0x76428244078882) (w 0x19941e447e389ae 0xf7c1ca86948ccb 0x12c420f87e08d2b 0x1f9621884f48fc3)) (q (w 0x69a3f3c0890019 0x18ea0cec19d08fa 0xbcc319863f0f12 0x11f617382f905de) (w 0x1e2631d829f0c7d 0x874143811d071d 0x144c19884fc8fd3 0xb123f5c2f50966))))) (q (q (q (q (w 0x15c40cf47ed8406 0x1fbe1f281448ae3 0x7ac0e881110a59 0xe9430d47f183ce) (w 0x184e26986128c37 0x1f323a1c4b50e85 0xe7c37647cd8866 0x105e25484168ddb)) (q (w 0x13820c8c1910739 0x12a4153439d8956 0x3de0f080f6854f 0x1e320d2c4ad0349) (w 0x12ec3d744e18966 0x13f625584fc8f1b 0x61a3d7c3f50f65 0x1cd20c2c1850096))) (q (q (w 0x12cc3d741878962 0x12dc1a084f28f5f 0xc2c3c147b38996 0x1dda3c1c6a30406) (w 0xfb40a447778942 0x44e2b181128fe7 0x158e1b383030715 0x1bca3fac33301f9)) (q (w 0x102c39046f3895a 0x1c8621683ba8817 0xf041dd825f0eb1 0x1c6626987188777) (w 0x16f23acc42f09f1 0x1ec15947f7841a 0x189c35a81a08ff3 0x9b23fdc4ad0ca2)))) (q (q (q (w 0x146c324402d805a 0x98c27b426d8c82 0xf5410f47fd89ea 0x12dc33c422f845e) (w 0x154c034467989a2 0x18ca034c07d00ee 0x17c01d455380f6 0x1ffe02a867e80bf)) (q (w 0x17522c4c5890155 0x1634298865b0c56 0x20062ba81468bab 0x61a401c0ef0155) (w 0x197436348058b9a 0x189c2714807830e 0x202e088852e9013 0xdf608785eb06f9))) (q (q (w 0x1fd22f5c42101f9 0x84c16844218842 0x20360f886dc8feb 0x203e31d83550c99) (w 0x1912408c2030581 0x191c31f86370c0e 0x205631881ea9027 0x52240bc48508ea)) (q (w 0x15c624284750ae2 0x67a40cc1930c69 0x50a40dc48508ea 0x1f1e1f987c7026a) (w 0x207620f83eb075d 0x343a882070f95 0xfd409e86d1013a 0x18dc40982190602)))))))) (q (q (q (q (q (q (q (w 0x276322863f0c8e 0x207624084751039 0x1a4240fc2fd0c01 0xafc161807303da) (w 0xafe240848508ea 0x19e218ec31d0949 0x1cc33d4679839a 0x1a4603d86e48cf7)) (q (w 0x8e2105c20b0581 0xd601a820104fa 0x207a13ec65f033d 0x1b961a5865f853e) (w 0x208625082bd0781 0x1674231874103cd 0x118e2c685310aca 0x5a42d38763028d))) (q (q (w 0x1b7433f85db0b76 0x1fa438547418906 0x20323b1c3670d62 0x113c1ea47e985ee) (w 0x43c28a81ea901b 0x1214288877c9047 0x156c30f477d88fe 0xbc16782cd015a)) (q (w 0xc5c28140ad85f2 0xb3e33887e8859b 0x13a2adc5350fd1 0x14141b6861f88a2) (w 0x18021b6c70b0a0e 0x1a8c3a882a10682 0x205a412c3f5073e 0x1e62413c10f0a2a)))) (q (q (q (w 0x73c0cf87998a62 0x209e41386490d36 0x20a6087848508ea 0x43c25d88270c8d) (w 0x121423a86410c7e 0x6540cb8770904f 0x1d441d086110bca 0xb141a983410486)) (q (w 0xbf425b8203103e 0xd5415f4771853e 0x1914414864707c2 0x12dc26586410ee2) (w 0x209e413829f05fa 0x20a621b827b08d5 0x192428a80ad06f9 0x43c10d863f0d7e))) (q (q (w 0x208a056c63705f2 0xbc1f7826b0ac2 0x145c3aa437d85f2 0x7b41be86490ac3) (w 0x1bec039880f058e 0x121423a80ad053e 0x12dc26584dd055a 0x18dc17c802f021e)) (q (w 0xbe61f68570815b 0x18dc01780ad0c8a 0x15c2056c8270c82 0x18dc323802f07ce) (w 0x1dea056c0ad104e 0xfd41cf86a30822 0xdf623f848508ea 0xb1419380730b15))))) (q (q (q (q (w 0x18fc3c482fd103e 0x80c1be86470976 0x11fc24284750972 0x224160437d855a) (w 0x43c40b4089840a 0x8343c342058a26 0x1904102864c8b17 0xfdc05940ad815a)) (q (w 0x14543aa86488167 0xc9c2ce81eb0a1a 0x1ec31287050a62 0x132c24282f5021e) (w 0x1a6a102c7eb0c9a 0x208c0f28649039e 0x1b9c0db477b821e 0x79432381cf07c2))) (q (q (w 0x1674348808d0ef6 0x1634298855d0a66 0x81432281a30b1e 0x43c03d87eb0c9a) (w 0x121423a86410c76 0x2b605680a30376 0x7140cf872b0c69 0xd9426781cf0176)) (q (w 0x195427b87510fbe 0x11fc24284750692 0x2ee25a85190996 0x1cfc0e2c1cd0c69) (w 0x1d441888161002e 0x2bc36e824d0822 0x1c1419384f70d3a 0x1464265848308ea)))) (q (q (q (w 0x14d42ae807b096a 0x18942c685810b1e 0x81624280bb0c76 0x13ca04ec3c50139) (w 0x116c22c843106a2 0x1840c14691896a 0x10cc1fc838f08e6 0x2743488649050a)) (q (w 0xd9c35885030302 0xbb417b863f0c6e 0x2ec31d820505ce 0x2b428c84cb0756) (w 0xc1c36787d680c3 0xfac0f686370c92 0x196c1d783b307da 0x19540cf84110b1a))) (q (q (w 0x121423a84b70692 0x196c40e409d8902 0x1ec0d180bb8b1a 0x132c322809d0c76) (w 0x1464030848508ea 0xd943eb4181815a 0x191c227850308d6 0x146426583db07c2)) (q (w 0x113c1fb846a840b 0x18fc1b387228cab 0x1954348c6470976 0x814367c3af0822) (w 0xc9c0c08649050a 0x18dc24184810ff2 0x196c2c785350bea 0x18ec03d81a30b1a)))))) (q (q (q (q (q (w 0x132c28c8645013a 0x121423a8061015a 0x1bf405381e48303 0x14c42ce858d0a66) (w 0x29e24284750346 0xa142268659070d 0x140c0e780a70c92 0xbb431f83670d62)) (q (w 0x17d431b818105ce 0x191404e863b00f6 0x2b4265851900c2 0x3b40b4852c80c3) (w 0x51c0f3876103d6 0x163429885330b3a 0xbec33d40a78a22 0x60631d863f0f12))) (q (q (w 0x1e241b382fb05b9 0x191c10e84bb0c7e 0xfbc2b841a38c76 0x14441be8637005e) (w 0x6c341467b8c76 0x80c3c5834b0592 0x41c37d42c9860e 0xbec1a581810716)) (q (w 0x1afc10d82cb06ce 0x11d431b81a3005e 0x60631d84b9090a 0x9b40c083f90591) (w 0xdc431d867b0c92 0x606030864d015a 0x5a40fc80270285 0x1d042a485a707de)))) (q (q (q (w 0x7ac07685b70b76 0x11d428881e70826 0x1c1419683350756 0x18ac2ce858d0a66) (w 0x1ec2ae80af0a62 0x18942c785350dba 0x19a2013c483090a 0x90c0c182b706ca)) (q (w 0xf5421a842d02e2 0xe7c22786550e22 0x5c61428691050a 0xe3426a827f0485) (w 0x1f1c10d83670f82 0x191c083844f0d7e 0x18dc01783e70dbe 0x5c20c1c3db02e2))) (q (q (w 0xbc2b8417187f2 0x9b40c181710c6e 0x157429980270c92 0x1c142c7858d064e) (w 0x12140c0807b0c4a 0x18432680ad06e2 0xb0400d8238804f 0xecc19381ed0d06)) (q (w 0x191c32a841109d2 0x11fc23a83db07c2 0x5c614283070902 0x60631d8481054e) (w 0x60431b802f05f1 0x1df413686490303 0x196c05683710c8a 0x67c298862b0b1a))))) (q (q (q (q (w 0x193423a8485004e 0x1f8c31a418380c2 0xeb4323844f0e7e 0x7d414286cf07c2) (w 0x2bc31b8327065a 0x17d438286dd049a 0x160432d818300f6 0x163c2c6855d0a6a)) (q (w 0x1df40cf864904da 0x121423a80270c8a 0x2b41b884830902 0x29a013c0610c9a) (w 0xbc41e2881b097a 0x18dc0d1802f07de 0x14443be864506fa 0x7402f40a78c76))) (q (q (w 0x87a02fc6d50e22 0x8e4118805f0dca 0x17e101828507f2 0xd9c16f81af0a11) (w 0xfcc31f878907aa 0x68c178839f089e 0xb9c051805f0c6e 0x18ac0c0405f8c76)) (q (w 0x67c2c685310cb6 0x1924136805f0c8a 0xdc42428475014e 0x9c030864d015a) (w 0x99c3d884bc80bf 0x41c33f85bf0712 0x7ac0768327065a 0x79c209876109ca)))) (q (q (q (w 0x11fc23a8511073a 0x18ac2ce858d0aca 0x29e24286250a62 0x2be239817508d5) (w 0x2bc1fc84270c89 0xc9c274841101ee 0x9b41428387071e 0x18ac1b380a70c92)) (q (w 0xbdc298863f0c6e 0xb9c02f862505da 0x11d4030864d004e 0x28c0dd847f090a) (w 0x67a013c0ad06e2 0xc04387405f8baa 0x29e142865480c3 0x1f02056c1930d59))) (q (q (w 0xe8c25240af889e 0x5d621c869c81ef 0x90a0c0c4b906a6 0xd340ba41838412) (w 0xc041c74175896a 0x6be0c183be8347 0xeca104c1ed0b29 0x134c30842318cba)) (q (w 0x18fc25d86468593 0xeb621883c085f3 0x90a1dfc4270d81 0xf62239c34506ae) (w 0x1f9a1d2c453074a 0x114c12145d58102 0x19ee28886488beb 0x1a0e26585190a05))))))) (q (q (q (q (q (q (w 0x1a463c387250019 0x1be201ac0350485 0x21416146ad87da 0x11d435646c1864e) (w 0x3ac34e46ad8902 0x169a075c32706e6 0xb4c0fc82170b4a 0x1c14157809300fa)) (q (w 0x10fc1ac837901d6 0x79c0e785050a0e 0x14d42f385650b3a 0x163c2c685310266) (w 0x11d40cf88170b0e 0x132c0138483090a 0x19d427140938a2a 0x85e01c804e81d7))) (q (q (w 0x120424284750d6d 0x9ac1f7846285a7 0x18440c143798a2a 0x1846185882488c7) (w 0x5840ea80170e7d 0x10441b9846102da 0xad4159874b049a 0x3b424184750f5e)) (q (w 0x4d42028122802f 0x5b422183d50cfe 0x48e2408485087e 0x18d409085270fe1) (w 0x13ec10381cd025e 0x1182103c7cb0ebe 0xdcc10384110246 0xe7c1938329065e)))) (q (q (q (w 0x7ac0f380ed0e3a 0x13bc31080e68247 0x7b43e5841109da 0x1f403b8123055e) (w 0x7ac083801700e6 0x15942ce81e70e3a 0x163429885350b02 0x120c23a85870b1e)) (q (w 0x1cdc3d040178a1a 0x5c2b286370436 0x174427240178b1a 0x11d4103c3310247) (w 0x1934286847f090a 0x18ac21184e2856b 0x11fc23a83738a62 0xf5e09e83d6880b))) (q (q (w 0x121423a8405033d 0x110e1b28242880b 0x121423a80bb033d 0x145c32480bb8c8a) (w 0x188621384e289db 0x13b432683bf033d 0x11fc24284750c8a 0x1b0c3d043bf8a1a)) (q (w 0x16342998565028a 0x13b62428475033e 0x13b233ac4d50305 0x18dc10d86b787de) (w 0x18cc28b86110c92 0xbe41cf850d004e 0xdf410d86be8d87 0x143417c864d0a3e))))) (q (q (q (q (w 0x1b0e1b883bf0d86 0x12d440d80170c91 0xad417484cb0a2e 0x143431f86c30c76) (w 0x5e17c83bf073e 0x18dc10d84ed0c91 0x5c1ed83f507e6 0xbe41df839f0a1a)) (q (w 0xad61b9819e802f 0x9b428c84050c99 0x5e28680170c82 0x1afc32485150d6d) (w 0x18cc30886370436 0xdce17c839f004e 0x86c35f86b70c91 0x1934289837d0c6e))) (q (q (w 0xdce17c839f06e6 0x132c17483790125 0x24e23a8485033e 0x1f3410d822d0ca9) (w 0x1922116c6bf0866 0x18fc25a822d0126 0x24e1d582f9078a 0x24c3268513040d)) (q (w 0x121423a83730c76 0x17d4282409388fe 0x184c12142078fbe 0x18da1bcc75106e7) (w 0xa1c21f845f07de 0xe34341841104ce 0xde419e83650d3a 0x164c2b281bf0296)))) (q (q (q (w 0x11fc24285870b1a 0x5d410381cf096a 0x18d430a86c70996 0x81c0ec81df0e16) (w 0x132c0ba822d0c92 0xbe4013863308ea 0x10120bac0930c82 0x10b4221422d8a22)) (q (w 0x185432a838f086a 0x86c09f830d050a 0x113c1f986bf07aa 0x5d4326822d0c92) (w 0x18cc1cf80930c82 0x822049c2f9004e 0x1ecc20883b3010a 0x1bfa0bac48108ea))) (q (q (w 0x79c071837500e6 0x464364805b03ca 0x18ec17486ad0c6e 0xc7c32d859d02ea) (w 0xdbc2c68531062e 0x73c0ef870b033e 0x113c34d87bf0a06 0x11d41b880bb0c92)) (q (w 0x9c3198483090a 0x24c322863f05f2 0x1c2c10341758996 0xdca103c279050e) (w 0x1cb40df834d0296 0x7640ef86350c2a 0x1a0c2828365039e 0x81c119823907a2)))))) (q (q (q (q (q (w 0x18dc1d7830d0822 0x15c40f681f1004a 0x120423f83eb05a6 0x164c265809d0c76) (w 0x67c2c6865b0b0e 0x11d424280270c66 0x81430e8654840f 0x1ab43248637050a)) (q (w 0x67c2c6865b040e 0x5d4320809d0c76 0x120424284750996 0x276049864505f2) (w 0x18ac23f85130c41 0x11d4242819f0a62 0x5c430e80a682eb 0xa9a0b8c48108ea))) (q (q (w 0x12040b8863707da 0x14c4315858d0cb6 0x5c623a8485033e 0x13a4193811b0c15) (w 0x1ab431b80a70822 0x5d432081710c76 0x1634298865b0c56 0x19343be819f0c92)) (q (w 0x5c0498645013a 0x11fc242847505f2 0xc200bc0270c66 0x1eac0a1800d001e) (w 0x5a40e680c50f42 0x79c31a816d039e 0x15942ce87f10a5a 0x14c408581110a66)))) (q (q (q (w 0x11d40cf88170b1a 0x1924049c027090a 0x132c28c85170c82 0xf142a58539097a) (w 0xbfc360409d8a1a 0xcc431d87890972 0x121423a81230596 0x48e013863308fe)) (q (w 0x9b20b8c64d0a1a 0x2743268171045a 0x9c319809b077e 0x24a04ec0170596) (w 0x19423640938a2a 0xdb40b8c46b00cb 0x132c22783f30866 0x8140498648840b))) (q (q (w 0x152c29c84bd0136 0x18cc26582cb078a 0xf6c09d4093804e 0xa0c235814d029e) (w 0x6fc0a586130486 0x7641b586350fae 0x164c2998503039e 0x1634227869b06da)) (q (w 0x2ec0cf86490b0e 0x11fc24284750126 0xb2c1e285470ad2 0xd342b140938996) (w 0x114c15286150486 0x1ac434182df03be 0x24c32083670606 0x9c319809b0996))))) (q (q (q (q (w 0x48c0ba86448127 0xa041c740bb8a26 0x1c2c22986150486 0xa94358850303be) (w 0xd9c18182df093a 0x24c32680bb0c82 0x18cc00b809b013a 0x3c3c34093804e)) (q (w 0x1e840dc853d0062 0x4e41e381cf0a5a 0x16743f781e7026a 0x42c08885330aca) (w 0x205c2b8858d0a62 0x9c2428475033e 0x1dc410e409d87ca 0x27432441238cee))) (q (q (w 0x143428c85170c82 0x9c319809b0c8e 0x27628a809c8277 0xfe414486d308e5) (w 0x816093815882eb 0xe8422683c1081e 0xabc0f68473039a 0x12c0ba863705e6)) (q (w 0x10cc1b6832709ea 0x14d404e86490f2e 0x121423a819f0b1e 0x9c319809b0906) (w 0x48c31d84b50996 0x132c32380270c66 0x341d482428247 0x21c03f83530f0e)))) (q (q (q (w 0x12dc3d982c5057e 0x18cc31d878905fe 0x7920bac2cb004e 0x6e402381cf0216) (w 0xc409a81390a72 0x20c3c38571028a 0x163429981190172 0x12140cf85310b3a)) (q (w 0x18dc01c805108ea 0x18dc18280270c66 0xdb40ba86ad03ea 0x10442c686490cb6) (w 0x20140cf809d03da 0x48c32283e105a6 0x18cc04d848508ea 0x20e2658647004e))) (q (q (w 0x1c2c10e86150785 0xc0c35882e303be 0x4ec041864106ce 0x9c319809b0996) (w 0x20c05d864c8107 0x4e407687fe813b 0xe7419681eb0292 0x104c1f287ef03ce)) (q (w 0x11fc286826d09ca 0x18ac2ce858d0a66 0x11d4242819f0a62 0xb7c24e87628177) (w 0x26c181836705c6 0xc0c16f87890176 0x193404e864106ce 0x26c04986470106))))))))) (q (q (q (q (q (q (q (q (w 0x9c31980170596 0x10d42168242802f 0x20e133822a804f 0x24e26a836b0a15) (w 0x1c5204ec5f309c5 0x83436540bb89a6 0x5a40a341198972 0x7401182348247)) (q (w 0x51e1d383d68277 0x6720bac4cd0f49 0x75c0dc42078ce2 0x12b402f41d7827e) (w 0x83c01186ec80bf 0x82612f87cd0866 0x6e40e381770281 0x6e409581c682ef))) (q (q (w 0x154089417782ee 0x8ae0f885d680ab 0x8aa116c79d0d8d 0x64c0bb422b895e) (w 0xa0e25c87ec82ef 0x1e0a153c24f0a41 0xc8415542bf87f2 0xb4e25886c68557)) (q (w 0x12c4245848704f9 0x8b60c5822c84fb 0x1b82171c0870019 0xba431d42f9895e) (w 0xdce3dc854886db 0x18da1bac1f50761 0x18c40f3437987ce 0xe76085880a86fb)))) (q (q (q (w 0x1ff427a83450fa9 0x66c33343a989ee 0xefe256864c8337 0xed21e0c3410305) (w 0x1dc3ba43b58962 0x1f43c743c38966 0x7d603e81f50d56 0x54a1d6c3a10759)) (q (w 0x21c34041538af2 0xf462f4819e878f 0x1f321ebc2970a9d 0xea2104c7550412) (w 0x1d22202c4d1039a 0x19443fd81a1065a 0x11b626886ae8887 0x1bd223ac1690795))) (q (q (w 0x443d4447f88ee 0xce619c847e8903 0x139223fc10d0a91 0xbac3fa4483865a) (w 0x104c2214485852e 0x7cc221c4ab0c4e 0x13f419a807b0b96 0x9cc23044bd85ee)) (q (w 0x15bc3ab80a884e7 0x1d84015859d0ab2 0xcc03340a9821a 0x13b61a8846c8067) (w 0x11fa17cc2eb05f1 0x122419c447f8212 0x27e04f804e8673 0x68603b818f0341))))) (q (q (q (q (w 0xeb20ebc19303ad 0x146c05343ad896a 0x122624c8820814f 0x1a5229cc2fd0f85) (w 0xc2c31145478976 0x121625d84848a97 0x79a0d0c4b30341 0x8bc10d45638a22)) (q (w 0x15a628a871c845f 0x101a1bac4af06e9 0x12c44024407898e 0x120602984808ae3) (w 0x1f4a0fac4af03e9 0x5c11645798952 0xce623b8338845b 0x11de12d825d09f1))) (q (q (w 0x201a203c415080d 0x85c11945cb8962 0x1be03782aa8baf 0x1c4a155c3010439) (w 0xcfc12145f38602 0xf34247819e8beb 0x15ac2b686630ca2 0xf362568017028a)) (q (w 0x51c011c0230019 0xe7c1f986ed0772 0x83404382c0828f 0x182c337800c8c17) (w 0xf1c3c246118972 0x1fc17143c78d26 0xb8e1d0872080ff 0x129230ac39b0791)))) (q (q (q (w 0x10d41dc461d89b6 0x10ac20d823a8c43 0x10d41de46238656 0x199e378819c8c63) (w 0x19be1f6873b05a5 0xb3e14b82cf0e9d 0x18c21d9c48f0765 0x17a429141ff83fe)) (q (w 0x19c603e819c8c63 0x1e7439746958c62 0x130c24146ab8316 0x17ae19a85ea8907) (w 0x3f2241c4ab0905 0x1ac431f46ad8856 0x1c6c31f46b784da 0x5b413946c18c82))) (q (q (w 0x103435d4045808a 0x18bc2c1815e84e7 0x112361c1670846 0xb44230845d0446) (w 0x15ec2be81330c1a 0x17142f1815f06c2 0x59c0b685bb0a56 0x88e19a86ac808b)) (q (w 0xd3c230c04101c5 0x28c036806b056e 0x1d8433f452b809e 0x187a2bdc4130bd6) (w 0x146c283850506d2 0xadc1a786688afb 0xe3422882b68b8b 0xd9c13f834f0a12)))))) (q (q (q (q (q (w 0x91433f45e38a36 0x110c2cd461f8486 0x434221c79103d6 0x144427e833500f6) (w 0x3b407785548d5b 0xcd403d844281df 0x1902221c51109fa 0xdc435b46c98fd6)) (q (w 0x6dc0ca81408d6f 0x90c29581bb0366 0xda435887df0146 0x113422784510a0e) (w 0x73c0dbc51b0a0a 0xe6c355452b8c92 0x5c30f81d50982 0x200a30fc23f047a))) (q (q (w 0x108c22e46cb81da 0x183421f864707c6 0x19442a6445d897a 0x7ac36fc59b0d9f) (w 0x9e41a78389020e 0x1674315857a8dc3 0x1b96241857b8956 0x30c06d871f009d)) (q (w 0x64c0e3860301a2 0x36e0e781d10c6a 0x18d429881d30af5 0x6c40c481930c4a) (w 0x1164188816302fe 0x58e22d81cf0486 0x18d40ea81930151 0xcb42bd40a9839e)))) (q (q (q (w 0x2a43a787790a62 0x3b434440a980f6 0x115420680db0152 0x18dc18086e102c6) (w 0x1ec323845d07ca 0x28c0dd83670a56 0x110c08480a881b7 0x1a42054c2f707de)) (q (w 0x4f404f86d1006a 0xc042f983f50432 0x191431f86371026 0x15b40914035878a) (w 0x12f41f7802f0152 0x36c2298457006a 0x1b041b381bb0eca 0xdc429580a30c7e))) (q (q (w 0x14c43a74035839e 0x3ba04fc1d50af6 0x6ec05640a981e6 0x1b0c209804481b7) (w 0x12ac356809f0846 0xcd4196852b06e2 0xa5c17680a909fa 0xd600b807b006a)) (q (w 0x192431f85e30485 0x1a9a022c4d309aa 0x1ec255867f021a 0x1d3c298862b0906) (w 0x11414b86ab0802 0x139419a801700f6 0x1d3c298862b09c6 0x12ac25f84d70c6a))))) (q (q (q (q (w 0x27c31586e4813f 0x7440e9874f0a62 0x73c01a84d70c6a 0x62c19686fe806b) (w 0x27e25581d50c3e 0x27c0e880db0c69 0x113402886470486 0x28c324857d089e)) (q (w 0x23405485050fbe 0x1adc17682970aaa 0x5c03d81e30a22 0xd4286850706b2) (w 0x73c022409f839e 0x3be01a809f0a22 0x234079c1bb0365 0x3bc17680ab0247))) (q (q (w 0x18d43a7858f0aba 0x78c04f849f09ae 0x73c051807b006a 0xd3c32140358d92) (w 0x3be09b8190813f 0x1ff427a84090485 0x10340bd845882c7 0x13dc18c816282f7)) (q (w 0xd5c34e41638a0a 0x145c1d44191886e 0xc0601a864c8433 0x190204ac18d0129) (w 0xc0426583198d66 0x25431243a9839e 0x7ac2cd86510342 0x1ec36580ab0f22)))) (q (q (q (w 0x6863678556812b 0x126c0c84095812a 0x28c055808d01e6 0xdac282844d0486) (w 0x145432481a10a0e 0x1ec0e780950a1a 0x18fc1d483010996 0xbd418c863e812b)) (q (w 0x25408786408323 0x73c18084cb0322 0x254359863e812b 0x25618084cb039e) (w 0x23406dc0a301b5 0x254176807b0156 0x2ac35386348157 0x7aa055c07b0966))) (q (q (w 0x2ae05585590b3a 0x1a74208848102c1 0xc9c12680f30936 0x1bec37f85350b02) (w 0x1d3c0c5858f0b1a 0x23406d863503a2 0x143428383590aaa 0x12cc0e780a30156)) (q (w 0xa5c05483010996 0x25403d82ed002e 0x31405080da8153 0x19b416580a3039a) (w 0x14641a8850706d2 0x73c15680a30c82 0x25418084cb006a 0xd605481e3021e))))))) (q (q (q (q (q (q (w 0x25634f84390f95 0x1d4a050c18b0dfd 0x140c2268243069e 0x2ae15285508153) (w 0x2a2022c5110089 0x171419f824309a6 0x1ac2062c2b70cd2 0x1c2a022c50d008a)) (q (w 0xd9c02281df018a 0x144c320850d0c7e 0x19a206dc5110c92 0x11aa054c0a9067e) (w 0x6c20c8c43507f2 0xadc05441a183b2 0x140c283845103ba 0xd40f340a989ae))) (q (q (w 0x1d3c054863483bb 0x2a628d859b0ca2 0x18fc1b380db03ba 0x1c2c269857c83c7) (w 0x185c1b2827f0486 0xc9c083838b0722 0x146c01a84fd03d2 0x78c165830f05da)) (q (w 0x6da17ac2ad0146 0x18d40dbc4d703b2 0x137c2f043018e9e 0x1c5c1b0808f03e6) (w 0xb5c36e870d049a 0x163c099853505a2 0x18dc10983010b0e 0xdc425582f50c8e)))) (q (q (q (w 0x1ec0f182ed052e 0xd6424242f5802e 0x4cc05486470c6e 0xc02054c1e30b32) (w 0xbd408480910b12 0x1ec0f182ed0152 0x1b7c33d81dc8123 0x68a048c0910153)) (q (w 0x68e28d828506ce 0x7742cd86510601 0x68c08e870a83bb 0x302022c63f008a) (w 0x7e400084e10212 0x8ec2dd855f0b4e 0x1aac0e083950736 0x137c0db86350316))) (q (q (w 0x1c34345824d065a 0x161c2c785930a6a 0x11414b82ed0602 0x5c03d81dd0c8e) (w 0x24411084ab006a 0x156c32240018152 0x86c18086bf0b1e 0x36c14b82cb0c6e)) (q (w 0x2ca022c00103ba 0x1aac16883930422 0x6dc1c6863506b2 0x79419384df020e) (w 0x4cc29a859d0e1a 0xa142c3858f0a62 0xa5c02282ed0602 0x5c03d81dd01b6))))) (q (q (q (q (w 0x425580350a36 0x1934000c6c90152 0x2460a6816e808b 0x2ce087851503d1) (w 0x30626384c90671 0x90c06086730155 0xe3420482e70502 0xd9c38586830716)) (q (w 0xd441b884dd0d66 0x53418a867e8157 0x3040df81c102a2 0xa5c176870d049a) (w 0x42408680ab0c7e 0x137401a81e5020e 0x14d42ce83710996 0x161c2c785310b26))) (q (q (w 0x1a7431a874f0316 0x1ec022835109da 0x43c0f240ab8966 0x14c42ce80350c82) (w 0x8640e280db8e9e 0x11426580ab0c92 0x7340ec816282df 0x68e059864082c7)) (q (w 0x18d43a785310b3a 0x132c0b1816f006a 0x2ca055c0ab008a 0x14643a686410dbe) (w 0x11601a80450156 0x2ae17282ab05bd 0x1412059c70b0af9 0x58e027870b08ae)))) (q (q (q (w 0x19a2030c49900c1 0x2cc15b85c50bea 0x11428d876d092a 0x2ae24c80aa8167) (w 0xd9c3e084510165 0x2a43648045092a 0x1144062804e8153 0x146c35881010f82)) (q (w 0xd9c24a80af0156 0x43c3cc854c8157 0x11401a80ab0c82 0x2be34c864c8157) (w 0x1d3c2c6865b0fc1 0x76432486470c6a 0x2bc24a864d0d66 0x14d432d86e28167))) (q (q (w 0xfa43a7858f0b1a 0x18dc31a82f703e2 0x193435981d90c92 0x12541b380b300c2) (w 0x114057807b0156 0x68c32440618152 0x1ec03086a10153 0x2ac02284a7006a)) (q (w 0xb5439e83ca80c3 0x10fc24d81330cc6 0x1254283850506b2 0x18d4060822c8157) (w 0x163c29a80ab03b2 0xe541f081a70b0e 0x1ec00b84a70c8e 0x193428b8045015e)))))) (q (q (q (q (q (w 0x18fc17682970002 0x18da059c37100c2 0x18d43eb82cf014e 0x1a6c34181d906ca) (w 0x11405780b3089e 0x18431f80010c9a 0xd640918732814f 0x36a059c0a30a0e)) (q (w 0x76405940c5814e 0x29c32080c50c6a 0x126c326863f0a2e 0x403d8017092a) (w 0x1f82053c04500c2 0xe541ee80ab0bda 0x18fc1768297002e 0x155408384608157))) (q (q (w 0x28c046806d00d6 0x196412180f30c7e 0x2ac32380bb02c6 0x1f7c283835906d2) (w 0x5c24a849b0146 0x18fc176829700f6 0x149435e406b8a32 0xe5c18a8657011e)) (q (w 0x3042a781c10732 0x164c0998535049a 0x2842c3858f03ea 0x76431a874f0316) (w 0x5c253837100d6 0xd402280af00f6 0x29c32480010c9a 0x18431f82ed052e)))) (q (q (q (w 0x436f80a88003 0x1582000c0a7006a 0x130c3bf40358996 0x32c00640458b7e) (w 0x1ae131843c80c3 0x33a047c1830c41 0x1292050c2a30542 0x29e16382c90cea)) (q (w 0x10ea054c4d109ed 0x562055c23d0482 0x1852059c1c302f2 0xccc2df40bb8882) (w 0x61a060c7bd01fa 0x5c1ca83e10cca 0x32e16d821a818b 0x1f8a067c4b1033d))) (q (q (w 0x5e420740db889e 0x4e41e740f38a0a 0x1c0c0da4101888a 0x272091c4a3052a) (w 0x12a402f827d091e 0x276017866e80bf 0xd7c0e980bd01e9 0x854023847f0a52)) (q (w 0x16942d684470792 0x7dc2d385a90b56 0xac09c81370a42 0x1dcc2ed8145049e) (w 0x15c43f083b10292 0x62c00b839507c2 0x14cc2c386630a62 0x12c4363858d0cb6))))) (q (q (q (q (w 0xed2015c09d0002 0x11e214816104a2 0x90a04ec4d30f01 0xc7c37740bd83fa) (w 0x88c24185be81eb 0x5a402a41378f7a 0x79c0a2814901da 0x138a02ac5750b46)) (q (w 0xed20b7c4e50c46 0x11920bcc41103da 0xfe435141a38846 0x71628b869c836f) (w 0x776101830b078d 0x78e14f82ff0585 0x1cc20f4c4230b85 0x7d60e981d106e6))) (q (q (w 0x1c9a0fbc3310d2d 0x33e25880cf083e 0x11aa0fcc0870415 0xf141fe41fd885a) (w 0x8561f986468417 0x87a10cc3c50439 0xe7c323421d878a 0x88e2278646843f)) (q (w 0x191a116c3d30c8d 0xf64323423b87aa 0x5061e281408483 0x191a126c3f70c8d) (w 0xf141fd425187ea 0xa561d386468503 0x191a155c44b0c8d 0x115c32342b788a6)))) (q (q (q (w 0x4f609e86468597 0x191a09fc13f0c8d 0x1b5432342cf8c0e 0xb6e388864685a3) (w 0x191a172c61b0c8d 0x1d9c32342ed8c26 0xbde3b4864685eb 0x191a180c75f0c8d)) (q (w 0x1f34323430f8d7e 0xce637686468633 0x191a1afc7ab0c8d 0xe9432343618d8a) (w 0xe5e32a864686e7 0x191a1ccc6a50c8d 0x75c323417582ea 0xe7e29c864683af))) (q (q (w 0x191a0bbc3c502ed 0x51c32342098412 0x25604a8646828f 0x191a0b1c1630c8d) (w 0x36c32343a5901a 0x5ee1e2817a81b7 0x7e21d3c49b0cf9 0xa7c25241f984c6)) (q (w 0xf0c03e876a8753 0x168c02a81ea8787 0xfc2a0853a80ab 0x12d43f243c58062) (w 0x14140b8870a878f 0xa540ca84a48793 0xf3e11185028797 0x14121e9c21f0949)))))))) (q (q (q (q (q (q (q (w 0xe8c00643d58446 0x6860c981a087b3 0xf421eec3f90d25 0x17a0d3c1a700fa) (w 0x1a021e8c41d07d6 0xe5a1f4c2030616 0x136c31a439784f6 0xfce0c4818b094a)) (q (w 0x18d21e8c51107a1 0xc1c32043f58cf2 0xfde28e8640860f 0x19021a4c3490c81) (w 0xe0432043098612 0xd461a886408703 0x190208ec11d0c81 0xd2c320411b8236))) (q (q (w 0xfee28d86408697 0x190213cc2790c81 0xd3c320434d869a 0xd1e1a38640869f) (w 0x190213fc27f0c81 0xd94320436786ce 0xda61b4864086cb 0x19021c1c3830c81)) (q (w 0xa1c3204285850a 0xa2e1458640850f 0x19021c2c3850c81 0xc0c320430d861a) (w 0xbee17d86408607 0x190219dc33b0c81 0xcfc320433d867a 0xd8e1b18640867f)))) (q (q (q (w 0x190208bc1170c81 0x47c3204115822a 0xe461c88640823f 0x19021c3c3870c81) (w 0xe34320438b8716 0xe261c48640871b 0xdba1c7c38f0c81 0xdc4146436f86e2)) (q (w 0xa3e1b8828e851b 0x147a149c3710525 0x9ec0c8437186e2 0xff625686c68323) (w 0x402200c41f0dd1 0x12ec3fa410187ca 0x23e11e808e881b 0x7a211ec4b10f9d))) (q (q (w 0xd2427b41e9895a 0x110617487a6883b 0xe1a221c3670ed9 0x1a8a222c38b00c6) (w 0xe1a223c251043e 0x1292225c27f068e 0xc72190c3210646 0x2c097431b8636)) (q (w 0x9fc1c84007800e 0xc8e0928140863b 0xac2227c5530c75 0x81e3e481ed040e) (w 0xac614b82eb0565 0x1812159c5150e0d 0xaac0fe445389a6 0xa8419d860083fb))))) (q (q (q (q (w 0x12e417181ae88af 0x1c0938022835f 0x1b3421684d9081e 0xb8e10f82ab05c6) (w 0x74c39f80bf0381 0x540a6848100a6 0x57c0b083b5008e 0x14cc2c0865b0292)) (q (w 0x62c2c3858d0b26 0x141a05fc27d05a6 0xd9c16e427d86ce 0x11660e9879485bb) (w 0x11760a287010a8d 0xe3a230c34d09e5 0x27212dc38b04b6 0xd941e7409d82e6))) (q (q (w 0xee412c846a88ff 0x123e08e804e84b3 0x13c24f813f0361 0xd24279416382c6) (w 0x640ce449f896e 0x129e21380fc8033 0xa1408d830d0721 0x19442f7823c897b)) (q (w 0x17e213805e897f 0xe42263c30b0c01 0x136618384c9850a 0xc242638291070d) (w 0x5e60bc84f28523 0x131e08f8287071d 0x107226fc70b0a0d 0x1114385441d896e)))) (q (q (q (w 0x4da270c30304fa 0x13a09bc6270d2a 0x89208bc11f022e 0x29a124c24f0492) (w 0x12e404082a3032e 0xbec14f82dc8103 0x1fe03f863a814f 0xe42127c31706dd)) (q (w 0xc2416042dd8516 0x13962db85de862f 0x934276c21b0481 0xe3227ec3a50446) (w 0xc9228cc365067a 0xbf410e43218642 0x13ac056451b8472 0x13ae081824e815b))) (q (q (w 0xf521e9c4b507a5 0x64153451d87f6 0x8f4347818d031e 0xfec16d423d833e) (w 0xb6e26b851c854f 0xe3207bc19501ed 0x132c1e941958516 0xb7616e804e87a7)) (q (w 0x140c282810306dd 0x13fe27f83908207 0x6661d181990949 0x142a0c0c7470301) (w 0x70c282451d856e 0x115a0e1c44d081e 0xfec2214457860e 0x80c12883988a3f)))))) (q (q (q (q (q (w 0xc7c07f836e8733 0x9be137846481ff 0xf1a18fc2a30cf9 0xbdc27643c7899a) (w 0xa3a14ac295027a 0x454247406580ca 0xa3e11183c8822b 0xaba17bc16d08e9)) (q (w 0x4442a444758652 0x10a42db448f8216 0xba415744198832 0x5ce0b98504855f) (w 0x19fa174c45108e2 0x1bdc2424417882e 0x12ec10981330cc6 0x82626582088853))) (q (q (w 0xe1a238c117071d 0x101a266c28507f6 0xd3404f44078736 0x144c0fa409f8486) (w 0x4412b83c48a43 0x7d21e2c15d02be 0x160431584030f7a 0x440ce858d0a62)) (q (w 0x144c25680030026 0x1ef429081d48007 0x79c0f5810b095a 0x1b1c0ea41f58a26) (w 0x14c431581f48807 0x15dc00185e9033e 0x79c25685490a5a 0x144c0f5810b0e3a)))) (q (q (q (w 0x16ec261816e8007 0x14fc2a285e90ba2 0x95c20d803f0a86 0x16040ae815f0022) (w 0xccc32b4011895a 0x63c0c686b50656 0x1ef40ce819f0026 0x59c008862d0b1a)) (q (w 0x144c38e81e7095a 0x14dc20140038006 0x7ac085871d03ce 0xff2008c5a30a26) (w 0x98c121401385c2 0xfe14188110542 0x8220b7c2a10c01 0xc6425a87970782))) (q (q (w 0x27e19f809e83eb 0x82611487c50449 0x8a625b83530389 0x11c212bc36709c1) (w 0xe411c42e1850a 0x9341b040398512 0xfec1b383ce8513 0xfec1b385088633)) (q (w 0x96621a825886a7 0x7520fbc51303ed 0x107c232416982d2 0x5fc09581408783) (w 0x5fe0d087e3015a 0xfa21e7c41f017d 0xfa625c84a10a96 0xb7a201c5d905ad))))) (q (q (q (q (w 0xc0c1c5443585f6 0x4e417b809088e3 0x71a048c66302d6 0x12a41d8416b89a2) (w 0xa7c204810289a3 0x1e8a081c4a50486 0x29416b44e187ce 0x1b1c0ce81e508f6)) (q (w 0x15bc09986510b3a 0x5c0a4856b0ada 0x10442e58634814b 0x18bc29b86c68a43) (w 0x18f436341f783ee 0x1ecc11482428a4b 0x14a629380448453 0xe54169865d09a1))) (q (q (w 0x166c32886c689a3 0x167400181488a57 0x148c2c685310a66 0x196c1d981a48a73) (w 0x109c2e985cf0a6e 0x123411881a48767 0x1ec1d987e90922 0x1ee21381f10956)) (q (w 0x20a0d2c5ef0479 0x19440d2408383da 0x208c330859b005e 0xfac08785150002) (w 0x20042ff41a58962 0x7ea080c1010272 0x1eb411382470032 0x15b42b986510b0a)))) (q (q (q (w 0x42429685ab0c9e 0x4041788001021a 0x33a00cc017005e 0x1392067c6510bde) (w 0x69c2df410181e2 0x42624185eb0826 0x752086c747093d 0x189c08441a781da)) (q (w 0x104c21080448213 0x166c32886270de6 0xad2022c4ad0f76 0x7ee256818b098a) (w 0x58407e82550b81 0x130c26085810c56 0x148c15a858d0a62 0x1642118c423095a))) (q (q (w 0xa14153423d887e 0x7ac245866a848f 0x194409b4255902a 0x125c07941378966) (w 0xe0c14581c5009e 0xda421784cb07ee 0x38c25e808a81e7 0x2414a80f50502)) (q (w 0x14140e180b30016 0x1d640e28497081e 0x1b4c086851f0eaa 0x274027805b0db6) (w 0x3cc23783690996 0xd441fb844d085e 0x132c1fb844d0a06 0x90c08a85188017))))))) (q (q (q (q (q (q (w 0x12c1fb800b086e 0x8a431d404b8e16 0x12e00583f70096 0x18cc08f83510719) (w 0x1c2c1fb804b0002 0x12e26583f70a0e 0xfdc025828b09bd 0x8ac242404b8996)) (q (w 0x12c18683590c6e 0x2bc265810d0c76 0x12c1c081c509ba 0x16e02583670c7e) (w 0x7c40a284bf0ad9 0xc34086863b0c6e 0x125c27e8135015e 0x71402d828f07b6))) (q (q (w 0xd9c1fb84cb0702 0x18ea02dc4dd0096 0x16c045c6330002 0xd943eb84cb021a) (w 0x111426f404b8096 0x2761b2833d00b7 0x12c26583f70fae 0x132c1fb809c815f)) (q (w 0x5cc237409d8096 0x2c12140b388a2 0x45c045400b813a 0xd3413f831d0166) (w 0x12c057810d0016 0x1e9a005c4cb07ee 0x1ec326404b8b5e 0x135423f408b8016)))) (q (q (q (w 0xe541eb863e813b 0x62c26a809d04ae 0x2c32684a9098a 0x2be0458633002e) (w 0xf7c1ca84290c7d 0x18d426d809d04ae 0xcfc0458633015e 0x26c16f408b8c6e)) (q (w 0x2be15283630606 0x18fc057807b0c65 0x18dc005864d05f2 0xd8c238407b8b92) (w 0x2741ef84e6815f 0xbac1b2838d04ce 0x46c19f80af0c7e 0x22c2d8807b089e))) (q (q (w 0x1ee31b81f1055a 0xcec1b284d500b5 0x7b41d382c680b7 0x6ec2d98135018e) (w 0xc24319802f08ba 0x12a4039805b05ce 0xa8419283df072a 0x84c1b2833b09aa)) (q (w 0x65426f408b8c7e 0xbc40178667020e 0xcec1b284d50c66 0x864053808b0c7e) (w 0x27431b807b0c76 0x22e005864d07f6 0x18ec045830900b5 0x137a02dc3fb00f6))))) (q (q (q (q (w 0xd9426a830d098e 0xc1c266407b87f6 0x18cc000863b0676 0x16e1b2805b00f6) (w 0x134431a81570159 0x87411981ed017a 0x18cc000863b07c2 0x8e426980bc80f7)) (q (w 0xec03d824d05d2 0x431d804f0112 0x3ec08e81bb0c66 0xc1c26c838706ce) (w 0x2c32683fb050a 0x1ee31980010c76 0x2262c685330fe5 0x222045c5330291))) (q (q (w 0x1c6435d4089805e 0x18d405681d90342 0xd9c39d80ad85a6 0x18cc01781bb07f6) (w 0x16c03d863707da 0x18dc0448632815f 0x90a03dc05b00f6 0xfec28f82fb0896)) (q (w 0x22403d80ac8113 0x18ec02d83fb015e 0xd2c0dd86330002 0x1ee31980010c76) (w 0x7940a680e90225 0x14c42c9859d037e 0xb4c3ec80510b0e 0x73c38584c50316)))) (q (q (q (w 0xfec3f187190c6a 0x1ec051800b0c9a 0x109c2e54089889a 0x2c32687e30c6a) (w 0x97c2eb40ad87f6 0x45c170831d06d2 0xfec18680ad08a2 0x224121827f00f6)) (q (w 0x312056c21d00b6 0x11aa057c213084e 0x2bc21f87e30a42 0xfec05686370502) (w 0x18fc005864d0756 0x16c044824304fe 0x18ec03f8316815b 0x13a40f681f1064e))) (q (q (w 0x1fe1f684a9076a 0x2be1b481e10a11 0xe5c31b842700fd 0x2ce1fd800b0c9a) (w 0xe407c80b502c5 0x934123831d0472 0x98403f8637061a 0x2bc059841104c6)) (q (w 0x1634298865b0c56 0xa5431a84c505a6 0x9fc056822301b6 0x19341fd80890486) (w 0xe603d805b0016 0x114423780f906a5 0xe3c1c3811704c6 0xc0c1b3824304fe)))))) (q (q (q (q (w 0x16c03d80390a3e 0x4fc11d403987f6 0x12e41a386d880b7 0x8640d6851c80ff) (w 0x29c21a84d308a6 0x22625c829f06ce 0x1872056c751093d 0x25c03840af8326)) (q (w 0x18dc1f6864480e3 0x18dc1f78648812f 0x2d609485d48167 0xe6409284090475) (w 0xfac32284b905a2 0xd1c1fd82430c92 0xf6c1c4838f0676 0xd0401a40bd860e))) (q (q (w 0x36e28d8234818b 0xa84184833b0585 0x196032846a81d3 0x1fa079c3eb079d) (w 0x1b34121808f0942 0x115c183820307f2 0x5440af40f58972 0x42c38e87390cfe)) (q (w 0xc6410d40f983d6 0x73c1be40fb861e 0x1bac20a80f88227 0x7442978329065e) (w 0x3e622c856903ce 0x57c0ae84250f51 0xe84155823a822b 0xfa41bc411d842a)))) (q (q (q (w 0x8fc0474157843e 0x14401d408f8972 0xef409d823504ea 0x106c215826706b6) (w 0x3f41bf837b0822 0x166c2d086270bce 0xee08787bb0a26 0x24e3ae81ab0125)) (q (w 0x90c366858b0591 0x23c10d829f0126 0x87c1d28223061e 0x24e25c83db06f2) (w 0x144c298862b0181 0xfc42dc83f3033e 0x3f6188822108b6 0xb1c23384690599))) (q (q (w 0xa8400e802101b6 0x1294094812f09aa 0xefc07e84d50542 0x104421982a10c9a) (w 0x23c0db80fd8486 0x3d41d5815703ba 0xf6c04982030d9a 0x3f41ee413b8972)) (q (w 0x3d41d5808f036e 0xf6c04982030d9a 0x166c3dd40fd8972 0x3d40b783270fb6) (w 0x104409d86330126 0xabc0c50c9a 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,696345),(1,175930249846793),(2,222653386473476),(3,1351827),(5,16980516960),(8,1950127365913583662),(9,70377133539387),(11,119),(12,2292169807874339712747966025703449),(13,10805747849),(17,108312969625746),(19,132507057823962),(21,56631627309081),(22,99135754568064471178723345),(25,62870636594534725597626501),(26,139104396026076),(28,16174063712),(29,173623930472392699440021430904999156522496558952415257),(31,71637488919836350890975380),(34,576529479364255769),(35,1603446401068212301),(37,465525886129820184426455976691319852744720),(42,1950129014375710744),(44,89464348006639990064275489),(45,1071984269831037030),(46,19608222541185615862841066156418711620),(47,70377133637733),(48,842262201431711876),(50,633898146676459638310974324833),(52,3136099631412239589397),(53,1135039063399416029),(54,117658147291287),(55,117661972979867),(56,7748434236364347834515),(61,132501352521824),(63,8449581680390569566304),(64,1031448574247477395),(65,99139628834688710021292040),(68,8671001157169952915552),(69,28522119176),(71,8892375604550803562701),(72,1022627937314275622013731561519),(73,1085493418573496425),(74,633901773896676368766224408678),(75,15302459497),(78,1153054010455670880),(79,128657692524640),(80,959382731590189211),(82,257518127749439373909059379208),(83,118211795796064),(84,9445872510600199241915),(85,131957302001883),(86,77380587633863379769794656),(87,1099002568590901435),(89,16107765865),(90,117110002196629),(93,108203214796076295335501894),(94,37555194103281212374883915905295499360),(95,59380608049211),(96,980563363789814064093692960858),(98,1139543212245606613),(101,122610110759111),(103,229255758544997),(109,70125556787483128968052839),(116,9002997513396912554080),(117,316950433490448341207580770408),(119,227056063832099),(121,7584129083),(122,1085493418573504608),(123,1126034062630863011),(124,792372299301989916083636314171),(125,9224457530272476086368),(126,1085493419446018153),(127,122609909063777),(128,3911142141423495249943),(129,42540367071704597215515776818330615905),(132,126041880465703976112627797),(134,1139548160517644384),(137,105011951337522),(138,90673605642446521078251524),(139,95668317397088),(140,8449581680390569140357),(141,10805780576),(142,1085496718181843046),(143,88520954880096),(145,846814764497334261260317548614),(152,1867941),(153,3383639),(155,229256765349973),(157,1085493418573111401),(158,11208515686),(159,11745419366),(160,95668720124007),(163,73753367390111327090524262),(169,14905446625006743543842),(171,72846525419917071791857769),(180,283758664979038224),(181,9334908288592877338794),(184,9445818464107210014865),(186,9335151508812822102118),(187,9224227824150619799655),(188,7221171720673891347287388464152677),(189,131957435752551),(190,140754267005095),(191,9445696838876234186855),(192,1139536614101983328),(193,1053968221517553861),(194,1966257),(195,195720318345317),(200,9445818464106740031689),(204,9224471041072029982883),(205,9224471039423366520979),(206,2523156),(209,13577380167729594302544),(210,62129185759257),(211,283758665448824848),(215,72846340952480183121256612),(234,283758665448800272),(235,102816082477158),(241,9003002018100078125204),(244,4722929494952453570640),(247,462803294968590797753475126438383119925264),(250,77380587593333732640620646),(251,563013731605979195),(252,8744729585569586421893),(253,70377133711419),(254,77380144844453266335596646),(255,8892375604549394178212),(258,102266259726501),(259,5132034007548562481046757296480276),(260,54504919585414888494128214616442478662),(261,131957033336935),(266,132506789388390),(267,905319193217540233),(268,13423403111),(270,14362927207),(271,15369789542),(273,16175194214),(278,1071984269831225446),(279,8781668110263303856294),(280,4722929494951916634162),(285,1071984269830963302),(286,13577880113467720826984),(288,1071980969417031782),(292,99135939067030405934293062),(294,132506789159014),(295,1004424227301081185),(296,128108474212454),(298,576529479565672480),(300,633899053481513820926045339853),(301,9445732883617581105248),(310,17247895648),(311,111225898279994892218867729),(312,34156065550755547924774942),(313,16040419495),(316,114912724066400),(318,1153058957990281312),(319,132505178579040),(320,128108407095399),(321,8449581680390569533588),(322,132505178546272),(323,114912455172192),(324,8892402624498562048102),(326,1080978823225868385),(328,348489025212136045175137285796001895022688),(329,1080978822956974177),(341,132507192090726),(343,841834289141910140477302784068),(344,102762974726247580644745236),(345,13577312604388730871881),(347,16040943718),(351,72846488526425624830746772),(352,990910679573102740),(356,1058471820809355442),(357,16040452198),(359,1031442525658071142),(360,1031441426146426982),(361,20670357563),(365,1085471976351121504),(366,633898146012286747776092717152),(368,633898146086073738915277381728),(369,73753367385609378811306086),(370,129208187142246),(374,129758144053350),(378,130857454297190),(379,108203214755541699262930991),(381,119311441764448),(384,9003074083389892231270),(385,119311441272928),(387,119311307448416),(388,119311307055200),(390,119310501748832),(391,132506520698982),(397,1099002568859410610),(398,77380144776890474221011040),(399,64685390612718749507436696),(400,619043772456614871224190386354),(401,95668720148583),(412,9003096605238198829158),(413,121510733455456),(414,139103053766752),(415,14832853088),(419,121510330736736),(420,139103053717600),(421,14832803936),(423,14832738400),(424,16980353120),(430,32040113316027771239383056),(431,104464544612454),(432,8781695138458540515430),(434,14967070816),(435,14967038048),(436,14966579296),(438,116554742833239),(439,1004422578033639521),(440,141304157569121),(441,129205905178726),(442,13134550210374361849861),(444,13422633063),(446,70376529313842),(449,122610379268192),(450,141302076940384),(453,9445732885817342558304),(454,9445732885816805687392),(456,9445723876418527690848),(460,9003074083390697840742),(462,224856637816865),(463,968391031363149926),(468,9224471039423098298546),(470,1139539913710534820),(474,1603340847951945796),(477,4949504701725016120719537022992516),(478,1062977070777794724),(479,2064501),(480,13577380161131920531536),(481,6896269359053738436716436407222293),(482,11068370726490256572425),(483,1153060608600219836),(484,9445858998153258041576),(485,1126034061355409510),(486,563007134938742822),(488,8389533797),(489,1139536613900435558),(490,1153058959735111782),(492,125909316288644),(506,140754468642874),(509,17248952416),(510,20670554171),(512,1603343596529557577),(513,130568342346345947790360598),(514,1153060609204297915),(515,1891573973084069947),(517,8744815141316982169778),(518,103366958029716727928602697),(523,7707632599820350329076131695935504),(524,216061350551642),(526,9445872513898264363104),(544,103367511445553036632170566),(545,1153054011530338400),(547,1062975420436652134),(548,7464832944942367292649647299493934),(555,1031444725486919776),(556,1441222256012779551),(560,77380587633871627314896992),(561,75566313316601913243377842),(566,1153060609204125883),(569,16980459741),(570,841834289141905637427431227460),(571,1153060606855192764),(574,108858161438793),(575,9445858998151981875296),(576,342298862460968969),(578,12618036868861838139465),(580,8707894648615906992292),(583,215510788980769),(585,130568490055422470280331314),(591,9445872513899808071776),(595,1711438235534401628),(612,77380144776890473952575584),(615,1139532766214004890),(624,108203214782563297027350601),(629,1004424227301351521),(630,8781668110262699606118),(636,1153060608667254972),(639,72241545960741646885978208),(652,9445872496855498358880),(655,132506923491424),(658,169341703847995),(659,218255339962372),(660,63140926257732843958005628156332097540),(661,21542895675),(663,224853215133712),(664,3449141),(665,3481897),(666,3514709),(667,3547445),(668,68726456852530),(670,3252489),(679,124826092412252981700476978),(689,175930249977918),(690,3481969),(691,1787985130246430754),(692,175929444540433),(695,3449129),(698,3547433),(700,1711537191782424677),(704,3481901),(705,3547437),(706,3514697),(713,3383611),(714,1139531116543770772),(715,576529479028400148),(725,3252549),(730,3449161),(734,990909029164671124),(741,59380540940347),(742,23958814770),(746,14295515285),(754,8707894651364685938852),(756,26642636804),(760,3449189),(764,2596440617272898320250607317418054),(766,3449191),(773,8449599696438547390597),(776,8449599696438547464345),(780,1130524467246309524),(787,3416445),(788,4722929499901061333004),(792,218273728667652),(807,162735304810521),(808,3416373),(809,14020102025498824900667),(811,3911115109376611991556),(813,3481957),(815,1031445275377049801),(816,70375723761672),(817,3383655),(824,20670226437),(827,118211795796121),(828,140754468643003),(829,16107184253),(834,119310501748820),(835,2629941),(836,8590196756),(838,9003002020299303198868),(839,13135468952945353883749),(846,1153060609204256988),(852,1736821),(855,9445872513900345000123),(860,67626945257540),(867,20670480443),(870,9003096604688644874436),(875,107606942186584065624842260),(900,103367511405016791560798230),(908,140753663516862),(910,175930451173393),(916,8449410519962276364451),(920,1711438235534327867),(922,1603345246266908773),(924,175930450862127),(929,1139539913710731452),(930,1441222253462413337),(931,17249050720),(934,17249050736),(936,139104127590618),(941,9003074083389556687011),(944,175930450583569),(951,96725650700976450047459359),(953,1603345246199808101),(955,1062977070777917636),(959,980563363789814067392764788833),(963,1466500),(966,316946806011932143430136307759),(969,72846488485888830138253452),(973,8707908163812835106949),(975,13577380161132323209317),(986,162735305039910),(987,14020102025498824810587),(989,175930249846809),(1000,14020102025498824900659),(1003,139104396091610),(1006,138554572284001),(1009,17181819067),(1015,162735305056294),(1016,14611262528633977659422),(1019,8449599694786998206597),(1028,15385161086953734439020),(1031,14832074836),(1032,8449599696438547783828),(1033,747653619948109896),(1034,70376529215520),(1036,1466426),(1044,77380587593335931865243849)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2486684,get4 s2486684 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2486684 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x116c1ed83270075 0xb1a01dc6330442 0x3d425c803b0baa 0xe8c250813b0406) (w 0x18fc17380c50c9a 0x24c0ab82fd043a 0xb1a01dc0fd043e 0x4bc3cd80c58686)) (q (w 0x3f41d184a10972 0x80c1ed803b077a 0x1754062403b8126 0x36c00e812e818b) (w 0xec121827b03fe 0x1b3407e821f0746 0x12e41ed80930406 0xb240fd88188077))) (q (q (w 0xb1c183806b0a1e 0x80c32484b90506 0x72a049c7510c9a 0xdbc07f804d02b6) (w 0x3f6022863281b7 0x4ee32686490a1e 0x1a140fc83710205 0x1d4410f82ad0276)) (q (w 0x84049849d0946 0x12e41cc82d1025e 0xec059864907ca 0xe141c185028207) (w 0xfc11c8811056e 0x12e41cc8203060e 0x84049849d0206 0xb441ed812f003a)))) (q (q (q (w 0x12e432483e50732 0x3f200ec03b0166 0x143c15688110d0a 0x24e32487510c9a) (w 0x1edc06081650acd 0x1604315814302be 0x6742c685310a66 0x66415d8239004a)) (q (w 0x1cc2cb863509ae 0x1044101850f0126 0x1ac09083bf0c9a 0x8ec15b843d04ba) (w 0x87c168801d024a 0xf941cc875107b6 0xec05984b90c92 0x6c27f80bc8127))) (q (q (w 0x24c18382391022 0xadc21e806b04ba 0x1d4400e81250476 0xe6410f820307b6) (w 0x19241f282d10972 0x31200dc03b0166 0xa8426a84a50252 0x80c10f82d10036)) (q (w 0xec32480b307ca 0xae42f2401b8972 0x84c00c401d8942 0x58412580588033) (w 0x158c0f584230346 0x14cc2c085650b3a 0x6c0ce858d0a62 0xf442888645008a))))) (q (q (q (q (w 0xee03980010c76 0x3d431b802f0291 0x28c03d86450036 0x14cc32480010c76) (w 0x14c42ce87bb0b1a 0xee01d8073033a 0x116289810f0d11 0x135c16d827d02fd)) (q (w 0x19240ec83fb0146 0x22a02cc0a30376 0x67431b858d005e 0xd2c00d82c1060e) (w 0x11402c83d10c8a 0x18d401d80010c76 0x122c404856c808b 0x18dc21182310c9e))) (q (q (w 0x1641608511060e 0x12b4000863b0696 0x1dfa035c6350076 0x122c20d86270bd2) (w 0x1eec40a82550b36 0x1e40878513095a 0x2052022c06b008a 0x114256818b021e)) (q (w 0x73c0d9406b8a26 0xc5416a81c1011a 0x94c19b829d0626 0x4cc31587310ca6) (w 0x161c29885dd0b26 0x6ec31f86c70a5e 0xb042de82e705f6 0x18ec05180170696)))) (q (q (q (w 0x62c01d84ad0002 0x1d143b0806b098a 0x12b429580450e72 0xff4022408b808a) (w 0x5f4191801c808b 0x12741508123004e 0x12e418782c70426 0x86c31f807b0c8a)) (q (w 0xbec0dd867b0c6e 0x5c16082e7060e 0xec000863b0146 0x4cc045850d00d6) (w 0x1ac1a580450b0e 0x6d201dc0010c76 0x140c3c384510282 0x864053806d01ee))) (q (q (w 0xd9426a8325013a 0x12e405182a10676 0x292022c0f5041a 0xbc41098719039e) (w 0x134c28f80fb0c7e 0x18dc01780450306 0x1ec32280f50036 0x6ec02c867b0c6a)) (q (w 0x18ec051850d0a22 0x1c62035c03b0002 0x1140c581830226 0x6ec02c86450c6a) (w 0x28c22d807b07f6 0xec25680010c76 0x204006404580d6 0xb941db82ed0256)))))) (q (q (q (q (q (w 0x1661d0820d06e6 0x86c02c80190cc1 0x6c32480890c7e 0x80c31b802f0696) (w 0x66000863b0c8a 0xc9406380f70019 0x60c150836509aa 0x12e4106834b0032)) (q (w 0x18ec32483d10c8a 0x114035803b0002 0x189c29440198c9a 0x1d40c6842b0836) (w 0x205412a859b00f2 0x144c25687bb0d12 0x6600c810f0c9a 0x6412184370c91))) (q (q (w 0xf5401586448077 0x1414204803b0156 0xae00c84cb039e 0x166c32882d30c89) (w 0x1454087802b03ca 0x18d41aa84b70d3a 0x18ec00c850d0cf2 0xd4324402b8002)) (q (w 0x641aa85150056 0xc7a015c0010c76 0x80c32f82c70b7a 0x193c0a28637026a) (w 0xd40dd86490036 0x18ec1aa84b70146 0x15bc34480730002 0x6401581eb0b3a)))) (q (q (q (w 0x694322403b821e 0xb4c31a40458076 0x19243228517080a 0x166c328803b008a) (w 0x12dc087802b03d6 0xae00c80010c76 0x64015800b0c91 0xfac05f83f48077)) (q (w 0x10443a3803b0c8a 0x18ec265802b021a 0x20a01dc0190002 0xe2c28c82c705ce) (w 0x15cc06880d50b0a 0x6c31b802f0c9e 0x10741a484b70c92 0x115c15087470996))) (q (q (w 0x10c41218365099e 0x2c086803b0302 0x18ec00c84cb0056 0x194408440018002) (w 0xc0a14019895a 0xbe10a81fc8057 0x25201dc4db0335 0xa6423a4045896a)) (q (w 0x1ae18682e080b3 0xf02036c3eb0f3d 0x12ec270407587d6 0x1ee26580ac80f3) (w 0x1a3a040c21505c5 0x11643f840838962 0x15600080548113 0x8e2045c4510a09))))) (q (q (q (q (w 0x722049c2790402 0xa5c157406f80de 0x1be03784a4812b 0x27626b81d90a15) (w 0x76404e817b038d 0x2141a582c08147 0x2ae21f87e2814b 0x7a2056c3430d19)) (q (w 0x17341da40b384d6 0x2fe04281e2817b 0x12dc1a081790b29 0x11415580648183) (w 0x132c0fa8433042a 0x4fc0ac40458016 0x316269824280cb 0xfec28140c789aa))) (q (q (w 0x31c23f824281a3 0xe432240d587f6 0x140a07dc33f004e 0x77c28240fd86ce) (w 0x14c42f880828207 0x12dc1aa86ae8107 0x8b407e821a8213 0x436226840e81fb)) (q (w 0x102a087c22f0481 0xa1c21d804f03b6 0xe2c1c8836908ee 0x13e408d800b061a) (w 0x132c0e684f70936 0xd72089c3510e8e 0x3c40344121884a 0x1ae1b4806a80d3)))) (q (q (q (w 0x22a078c2cb022d 0x1922045c4d703b6 0x48e322803907a2 0x43a092c3510c99) (w 0x99c1b3845f087e 0xe4c09283910716 0xfac25883af030e 0x140b28152821f)) (q (w 0x63c0af86710f6a 0x15fc29b8575031a 0x7c404185f7017a 0xffc079841f0802) (w 0xd4404f864b0c72 0x7343264005895e 0x1b1c039863501ce 0x18da039c537033a))) (q (q (w 0xf403985f70802 0x107c041857f02c2 0x46c0028649095e 0x192420f810e800b) (w 0x196c2b28145026a 0x18d4169858d0a66 0xc3432687470226 0x16322811b000a)) (q (w 0x1ce32283eb0c91 0x104431a818b0179 0x19343a3849f0212 0xc24052861903da) (w 0x1431d834b010a 0x191401c84b100e6 0x431940058246 0x9da002c0050073))))))) (q (q (q (q (q (q (w 0xc3426440738b8e 0x29622a8102813f 0xb02026c04d00d5 0x7c405e406b868e) (w 0x2f63228637012e 0x1412073c3690209 0x57a079c4d3056e 0x160c00881e702ce)) (q (w 0x129c09b862f0b36 0x12bc1988513084e 0x18ec00286450c9a 0x13c10b8066820b) (w 0x14c4316857880cf 0x52c0af857f0b02 0x88c04e80ff0396 0x109c04b83e1073e))) (q (q (w 0x14289864500be 0x19240c981d909ae 0x105a02fc64507a2 0x18ac3b7871d0e72) (w 0xccc19585930b3a 0xb4c00985870a62 0x17c31a818b098a 0xe400285130c8a)) (q (w 0x284071405f820a 0xa7c27640a1858e 0x17c32640e38942 0x76406481c880bf) (w 0x41611182888193 0x12040a480cf0ad9 0x584085826902da 0x79c0f5807500da)))) (q (q (q (w 0x20c2ce860f0afe 0x1b628a83eb083e 0x5d203ac7d70c91 0x6a416c83050502) (w 0x52401280b70172 0x13c04d817107b6 0x141428181e1049e 0x132c00280a5089a)) (q (w 0x163429986490486 0x374070863505a6 0xd5c03a84f5039a 0x1d3431984cb068a) (w 0x17c322800500da 0x444085804a804b 0x79c0f2863f06ee 0x140c0e7835906d6))) (q (q (w 0x1f5c11182210a0a 0x57c0a68649017a 0x14c409985810b3a 0xb4c2e585870b1a) (w 0x10440e686350316 0x132c01284f309ee 0x1b43a684b1002e 0x18ec02f8645000a)) (q (w 0xd641088440804b 0x4cc281822d0c7e 0x161c111824d06c2 0x62c16985cb017a) (w 0x13c43eb80c90c6a 0x5c26580050822 0x126c24b86450962 0x1ae40f883c48097))))) (q (q (q (q (w 0x16041ed81bf0292 0x1440b885930a66 0xb4c02785870b1a 0x18d40e781e10316) (w 0x103c3f185050296 0xec203ac0a5089a 0x7c436b80590786 0x12c404b863705e6)) (q (w 0x93441440598c8a 0x1c400640838446 0x35c0ae814b025a 0x1e4c01e804301be) (w 0xec40a281ed026a 0x164041839507c2 0x19142588005048a 0x11c02c404389f2))) (q (q (w 0xf2202cc645012e 0x572038c223049a 0x7942498053037a 0x14ec247829b0062) (w 0x1dcc02384190cae 0x3bc04883750292 0x1c41ca83e10e6a 0x90c18880590442)) (q (w 0x160432d859d0086 0x14c429b85350a66 0xb4c2c3858f0b1a 0x13e40e686350316) (w 0x1924025807508e6 0x9424b849b0932 0x5c09884cb0c76 0x1b43a686330962)))) (q (q (q (w 0x9602f8645000a 0x3040568685012d 0x163432d86490fae 0x424279863505a6) (w 0xab425b8355010a 0x1b4319874d004a 0x191402f84cb000a 0xf542758502800b)) (q (w 0x400240258446 0x101c2fe80ba800b 0xa601482268087 0xc82023c3ab0009) (w 0x13541b2833b0542 0x2ba025c0050972 0x14e00284b90542 0x111c18586cd007d))) (q (q (w 0x1410a84b90406 0x17e25c800480b3 0x12036c2030009 0x10cc0024071896a) (w 0x20e1d0800480eb 0x12048c3b90009 0x10e40024097841a 0x2be1fc8004815b)) (q (w 0x1205bc42d0009 0x1d4400240b98e86 0x2f63bb80048177 0x204a060c3bb0009) (w 0x60c00240cf808e 0x376244800481af 0x1206fc1190009 0xafc00240e1875a)))))) (q (q (q (q (q (w 0x43e30580048213 0x12088c6110009 0x64400241138eb6 0x48e23180048233) (w 0x12092c1470009 0x1ca400241298672 0x4b610a80048257 0x12098c2cf0009)) (q (w 0xb44002413b9022 0x5061288004827f 0x120a3c3010009 0x204002414b843e) (w 0x53610380048103 0x120a9c2910009 0x6bc002402f805e 0x56e12c800482af))) (q (q (w 0x120aec3c70009 0xf4c0024161888e 0x5960cc800482c7 0x1207bc0f70009) (w 0xfc0024035806a 0x11e0238208807f 0x12013c0270009 0x474002401b8036)) (q (w 0x5b63fb8004823b 0x1200ec01d0009 0x1ec00240f581ea 0x1fe03f800480f7) (w 0x12047c08f0009 0x114002416f87b2 0x11602480a0800b 0x58a024c4db02c9)))) (q (q (q (w 0x2ec1508595016a 0x1b60368161027e 0x492040c0810485 0x472050c129000e) (w 0x55c121812f027a 0xb7c06f87870636 0xe402f809b053e 0x2d6096814b011e)) (q (w 0x52c096808f0101 0xcec1c5408180be 0x37c006408f86ca 0x17c150803b0092) (w 0xc2c065850a8077 0x8b4040803b03b2 0xe40a58223025a 0x84097403b89ae))) (q (q (w 0x36c04c835e8043 0xdc4079850706de 0x76426b803b0752 0x17c0a5819300a6) (w 0xbfc05a403b8072 0x8402c40498072 0x8b4024821b027e 0x52c111812d05ea)) (q (w 0x7ec31a40218072 0xec3ee864d0c92 0x18bc3e8403b8042 0x6c21180550462) (w 0x1934324867b0093 0xab41df80210076 0x1628b80048043 0x2fa01dc08f00f5))))) (q (q (q (q (w 0x5b2029c05f06aa 0x2b41214059810e 0x20626584fb0172 0x58c0cb80590019) (w 0x17c15083410796 0x202043c4cb0072 0x35c160408f80be 0x38c0d882b70162)) (q (w 0x2c601c813d06be 0xa7c1d480df0f0d 0xe402f814b05fe 0x103c0328240816b) (w 0x14041204065856e 0x2140a5813d0162 0x1b410d84f30072 0x21c05d84cb016a))) (q (q (w 0x2c6010816300be 0x17c14980630089 0x9940328242808b 0x25c00e801f008a) (w 0xa8c058800d0222 0xe4042814b02c6 0x1b410d80a1039a 0x2ec26584fb016a)) (q (w 0x76010805f010e 0xe400e80590f0d 0x8415684dd101e 0x743a3807a803b) (w 0x9200ec021010e 0x4b411d401f820a 0x382010c14b0446 0x2a2012c20f025e)))) (q (q (q (w 0x734038815d08e6 0x88c1fd80fc808b 0x56c06340598296 0x12540a5822307f6) (w 0x7cc014405980b2 0x46401780d48053 0x4b41fd8059050a 0x2b4230402f8446)) (q (w 0x11b202cc4cb00e2 0x140a031c07106a2 0xcf41b2838b01e2 0xe2a032c7470996) (w 0x16a036c365067e 0x2ea02dc14b0596 0x1c0b181470552 0x4c2003c071032e))) (q (q (w 0x1bc0b5836104e6 0x52c0c981d9039a 0x5042658071003a 0x25e04c80e6810f) (w 0x26404b835f00c1 0x42c0b4814280c3 0x79c38e81eb0006 0x4c09b859b0ada)) (q (w 0x7431d83310a26 0x122c298819e8007 0xf40af86290afe 0xa1c0ea806702ce) (w 0x4e08b804f00a2 0xdc04982b70485 0x25c030809d019a 0x764076801306d2)))))))) (q (q (q (q (q (q (w 0x166c31a81e703d6 0x45c09b81fb0846 0x16c32481850cf6 0xe4001830d005e) (w 0x74354863b0282 0xfbc05940038c9a 0x15b401540138a1e 0x4d409b802b8b36)) (q (w 0x4c32480210a26 0x193400e863b0662 0x5a2009c0030c6e 0x79c0a2826f01da) (w 0x166c2b6860d03d6 0x108c1f781fb026e 0x4c01786490cf6 0x18ec32680030c6e))) (q (q (w 0x145c00f4003803a 0x4e265814b006a 0x1f4293814f0229 0x145407c401f80ee) (w 0x54413884488043 0x104405d815f0622 0x16342b285810006 0x7ac1ce860908b2)) (q (w 0x14c42ce85150e72 0xbe00e86a90d8e 0x8c1b6813d019d 0xbc0a38091029a) (w 0x116439c801f0042 0x192428a85690112 0x14c42c0859d0026 0x21c31a86c70b1a)))) (q (q (q (w 0x52c1108141000e 0x1c400e86a90c76 0xa3401940078006 0xd7c0eb804f004a) (w 0x34c06c847306ae 0x724040809b0186 0x7640e680c900de 0x1c400e814b0326)) (q (w 0x140c280390996 0x7ba009c003000e 0x840448415003e 0x15942ce82b30ad2) (w 0x7440e985350b02 0xdf42c7858d0a62 0x4c31a818b0d8e 0x14324851507de))) (q (q (w 0x1aa431d80070c6e 0x2ea002c003003a 0x1d1c18684f300ca 0x132c03883510072) (w 0x8f2003c0050006 0x1634281838d0aca 0x104405d86c706ca 0x46c03184f30c6a)) (q (w 0x1c41a880390e8e 0x4e00586490996 0x1924003863707de 0x1aa400180050016) (w 0x84c0234003803a 0x10342468078800b 0x1e00181330cc6 0x121200ec3090075))))) (q (q (q (q (w 0x4cc077870900d2 0xc1758213002e 0x113426980d08047 0x131417b81d4804b) (w 0xb12017c003090e 0x23420140338246 0x4d409c81b90022 0x19dc31f8213079a)) (q (w 0x62400b82190c6e 0x62c31a81d90922 0xe4001801b0a72 0x6e05b803e8023) (w 0x192400881090d0a 0x4601c84ad055a 0xc10c847d0c6d 0xdc00d8108806f))) (q (q (w 0xe400882e70c92 0x12008c039010a 0x18d2002c00304d6 0x7ec24580eb0156) (w 0xdc428785390846 0xc1f284dd08b6 0x4ea008c011095a 0xd200dc0390616)) (q (w 0x19341568649101e 0x92415940378022 0x16ac2c28565000a 0x1b1c044858f0b1a) (w 0xf8c10982ef0a2a 0x32404740058006 0xee26581cd0326 0x1636386870009)))) (q (q (q (w 0x7b427780bd058d 0xd6407f805d01ca 0x73c08385050a16 0x132c02f81e703d6) (w 0x11ec22d820b05de 0x1423c85f9087e 0x18fc109803b0c6a 0xf8c135864d00a6)) (q (w 0x203c042801b0c6e 0x145400b8011055a 0xf601c8003006e 0x103401681210565) (w 0x167c09985b50aca 0x1e3401e85990b3a 0x10c002847908f6 0xf8c135803b0c6a))) (q (q (w 0x18fc31b82ef0426 0x203c04280530036 0x5c008864d055a 0xe400180370a2a) (w 0xd9408f8152800b 0x2c3a3807b003a 0x4601c80050692 0x17c02580c501ed)) (q (w 0xe4002830900fe 0x16415080108037 0xca008c74700f6 0xb7200ec07f018e) (w 0xaf4012811706d2 0x4ac00d80d702aa 0x1e1c006816f0226 0x9c002830900be)))))) (q (q (q (q (q (w 0x374087400d8072 0x14184800d01be 0x1aa006c039004e 0x3a4184824301ae) (w 0x6e01c800500be 0x1f8c20781030409 0x6c041844d09a6 0x3a4324802704da)) (q (w 0x6e01c800500be 0x3415181970039 0xf9c1e681350036 0x18dc053863f0426) (w 0x9b432480f50432 0x1402f80e90612 0x122006c0390006 0x14156800d0a22))) (q (q (w 0xe404283bf0c9a 0x340028010801b 0xa006c63b000b 0xf9400140118426) (w 0x7600080308037 0xe2012c2eb0019 0x4e4001402d8136 0xce14b800c8063)) (q (w 0x3201bc32d0019 0xe6c001403b866a 0xfe00286a8807b 0xa021c1ef0019) (w 0x1fbc0014047880e 0x12e00280c08093 0xe2029c1770005 0x12140064059842e)))) (q (q (q (w 0x874001405b8006 0x17e1bc800280bb 0xe2030c30d0071 0xac400640638606) (w 0x16002852480cb 0x3200cc0190019 0x46c01c4067826e 0x1ae04f803880d3)) (q (w 0x32001c0a30005 0x13401c406f812a 0xa6014800c8073 0x32026c1f70019) (w 0x84006401f803e 0x4011800c8043 0x36076802e8003 0x8e28980670055))) (q (q (w 0x110c036825b0485 0x1924136806306ce 0x1c740d3402b80d2 0xc42cd81e703d6) (w 0x134289802300ce 0x3fa011c03f0c9a 0x14c0e48003005a 0x132c02281cd0a2e)) (q (w 0xe0c981d90046 0x56400481270095 0x11cc04180a5021a 0x19243a6803500ea) (w 0xc01184cb00e2 0x6e4016863e8013 0x3c00a878700de 0x14f400f8043003a))))) (q (q (q (q (w 0x1ce40448135039e 0x11c010814908b2 0x1454024856903ce 0x163c29a80090036) (w 0x16742c685810a66 0x18d401f86c70a62 0xfc0cf40038006 0xb5c01e81008013)) (q (w 0x161c099854f00b6 0xfc01d80370012 0x940198003002e 0x18c403940098022) (w 0x161c2d882250052 0x17c00381ed0022 0x1ac17382650c6e 0xd3c18e80510082))) (q (q (w 0x9c027824504fe 0xd641b283690486 0x1f8c283843f089a 0x1a426b81d90116) (w 0x1934015863f04da 0x1e00186490016 0x3ec02c845108d5 0x1840358039046e)) (q (w 0x192007c0af050a 0x3c31b80010012 0x13142c3858f0a6a 0x1c31a818b000a) (w 0x2c02e863f0c9a 0xfc324826d0056 0x138a000c00300d2 0x7ac0a48057001a)))) (q (w 0x1834232862f0ac6 0x1542cd85fb0ada 0x193428880190846 0xfc000801b0026) (w 0x3002e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h20 h22 h32 h60 h63 h90 h91 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u84 := (R u20 Z970 20)
  have u86 := (R u22 Z1076 22)
  have u24 := (R u32 (R u22 (R u20 Z1193 20) 22) 32)
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u78 := (R (R (R Z3977 u14 14) u60 60) u124 124)
  have u26 := (R (R (R Z4031 u60 60) u90 90) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u127 := (R (R (R Z4166 u60 60) u63 63) u124 124)
  have u18 := (R u26 (R u22 (R u20 Z875 20) 22) 26)
  have u28 := (R u32 (R u26 (R u20 Z1405 20) 26) 32)
  have u30 := (R u32 (R u26 (R u22 Z1511 22) 26) 32)
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
  have good : Claims4 f s2486684 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1751,(R u37 Z2706 37),Z3795⟩,⟨(R u78 Z473 78),Z2052,(R u57 Z2920 57),(R u78 Z473 78)⟩,⟨(R u71 Z748 71),Z2254,(R u127 Z3246 127),(R u71 Z748 71)⟩,⟨(R u71 Z1175 71),Z2462,Z3531,(R u71 Z1175 71)⟩⟩,⟨⟨(R u65 Z69 65),Z1818,Z2767,Z3861⟩,⟨(R Z541 u67 67),(R u121 Z2096 121),(R u121 Z2942 121),(R Z541 u67 67)⟩,⟨Z811,(R u101 Z2320 101),Z3317,Z811⟩,⟨(R (R (R u26 Z1311 26) u28 28) u30 30),(R u121 Z2519 121),Z3618,(R (R (R u26 Z1311 26) u28 28) u30 30)⟩⟩,⟨⟨(R u78 Z288 78),(R u101 Z1901 101),Z2807,(R (R Z4150 u60 60) u124 124)⟩,⟨(R (R Z621 u5 5) u14 14),Z2165,(R u57 Z3110 57),(R (R Z621 u5 5) u14 14)⟩,⟨(R (R Z966 u67 67) u84 84),Z2361,Z3373,(R (R Z966 u67 67) u84 84)⟩,⟨(R Z1470 u30 30),Z2592,Z3666,(R Z1470 u30 30)⟩⟩,⟨⟨(R u71 Z368 71),(R u101 Z1937 101),(R Z2883 u24 24),(R u71 Z368 71)⟩,⟨(R u78 Z697 78),(R Z2220 u123 123),Z3179,(R u78 Z697 78)⟩,⟨(R (R (R u22 (R Z1102 u18 18) 22) u24 24) u30 30),(R (R Z2406 u39 39) u63 63),Z3463,(R (R (R u22 (R Z1102 u18 18) 22) u24 24) u30 30)⟩,⟨(R u127 (R u91 Z1598 91) 127),(R u20 Z2651 20),Z3753,(R u127 (R u91 Z1598 91) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1755,(R u101 Z2729 101),Z3825⟩,⟨(R u78 Z484 78),Z2056,(R u57 Z2924 57),(R u78 Z484 78)⟩,⟨(R u32 Z764 32),Z2262,(R u127 (R Z3262 u123 123) 127),(R u32 Z764 32)⟩,⟨Z1235,Z2483,Z3564,Z1235⟩⟩,⟨⟨(R u20 Z157 20),Z1843,(R u22 Z2772 22),Z3875⟩,⟨(R Z567 u28 28),(R u121 Z2109 121),(R u57 Z2951 57),(R Z567 u28 28)⟩,⟨(R u65 Z845 65),Z2330,Z3322,(R u65 Z845 65)⟩,⟨(R u91 Z1368 91),(R u121 Z2532 121),Z3633,(R u91 Z1368 91)⟩⟩,⟨⟨(R u71 Z320 71),(R u37 Z1908 37),(R (R Z2832 u39 39) u63 63),(R (R Z4162 u60 60) u124 124)⟩,⟨(R u78 Z635 78),Z2169,(R u57 Z3124 57),(R u78 Z635 78)⟩,⟨(R (R (R u20 (R Z996 u18 18) 20) u24 24) u28 28),Z2367,Z3384,(R (R (R u20 (R Z996 u18 18) 20) u24 24) u28 28)⟩,⟨Z1496,Z2615,Z3707,Z1496⟩⟩,⟨⟨(R u1 Z389 1),Z2025,Z2899,(R u1 Z389 1)⟩,⟨(R u7 Z707 7),Z2224,(R Z3183 u30 30),(R u7 Z707 7)⟩,⟨(R u7 Z1146 7),(R u127 Z2418 127),Z3503,(R u7 Z1146 7)⟩,⟨(R u32 (R (R Z1629 u28 28) u30 30) 32),Z2659,Z3763,(R u32 (R (R Z1629 u28 28) u30 30) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1765,Z2753,Z3829⟩,⟨Z500,(R Z2060 u103 103),(R u57 Z2928 57),Z500⟩,⟨(R u32 Z778 32),Z2276,(R u32 Z3279 32),(R u32 Z778 32)⟩,⟨(R u57 Z1253 57),Z2487,Z3570,(R u57 Z1253 57)⟩⟩,⟨⟨(R Z163 u3 3),Z1865,Z2784,Z3881⟩,⟨Z582,Z2139,(R u57 (R u26 Z2955 26) 57),Z582⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),Z2341,Z3333,(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z2565 u18 18),Z3652,(R (R u91 Z1389 91) u123 123)⟩⟩,⟨⟨Z334,(R u37 Z1912 37),(R u127 Z2841 127),Z334⟩,⟨(R u78 Z681 78),Z2191,(R u121 Z3138 121),(R u78 Z681 78)⟩,⟨(R u22 Z1032 22),(R u78 Z2371 78),Z3422,(R u22 Z1032 22)⟩,⟨(R u32 Z1555 32),Z2626,Z3713,(R u32 Z1555 32)⟩⟩,⟨⟨Z436,Z2031,Z2910,Z436⟩,⟨(R u7 Z723 7),Z2232,Z3202,(R u7 Z723 7)⟩,⟨(R u71 Z1161 71),Z2435,Z3512,(R u71 Z1161 71)⟩,⟨Z1726,(R Z2668 u60 60),Z3778,Z1726⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1799,(R u22 Z2760 22),Z3850⟩,⟨(R u91 Z525 91),(R u57 Z2070 57),(R u121 Z2933 121),(R u91 Z525 91)⟩,⟨(R u78 Z795 78),(R u101 Z2310 101),(R u127 Z3293 127),(R u78 Z795 78)⟩,⟨(R u121 Z1279 121),(R u57 Z2497 57),Z3614,(R u121 Z1279 121)⟩⟩,⟨⟨Z185,Z1870,Z2796,Z4112⟩,⟨Z594,Z2145,(R u121 Z2980 121),Z594⟩,⟨(R u20 Z924 20),(R Z2353 u14 14),Z3351,(R u20 Z924 20)⟩,⟨(R (R u91 Z1393 91) u123 123),Z2588,Z3658,(R (R u91 Z1393 91) u123 123)⟩⟩,⟨⟨(R u7 Z343 7),(R u101 Z1932 101),(R Z2855 u103 103),(R u7 Z343 7)⟩,⟨(R u78 Z687 78),Z2197,(R u121 Z3149 121),(R u78 Z687 78)⟩,⟨(R (R Z1070 u69 69) u86 86),Z2382,Z3434,(R (R Z1070 u69 69) u86 86)⟩,⟨(R u127 (R u91 Z1592 91) 127),(R Z2646 u123 123),Z3724,(R u127 (R u91 Z1592 91) 127)⟩⟩,⟨⟨(R u26 Z454 26),Z2048,(R u57 Z2916 57),(R u26 Z454 26)⟩,⟨(R u71 Z739 71),Z2241,Z3208,(R u71 Z739 71)⟩,⟨(R u71 Z1169 71),Z2456,Z3524,(R u71 Z1169 71)⟩,⟨(R Z1735 u33 33),Z2685,Z3784,(R Z1735 u33 33)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1752,(R u37 Z2710 37),Z3805⟩,⟨(R u78 Z477 78),Z2053,(R u57 Z2921 57),(R u78 Z477 78)⟩,⟨(R u71 Z751 71),Z2256,(R u127 (R Z3258 u123 123) 127),(R u71 Z751 71)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),Z2463,Z3534,(R (R (R Z1229 u84 84) u86 86) u96 96)⟩⟩,⟨⟨(R u65 Z71 65),Z1824,(R u22 Z2768 22),Z3866⟩,⟨Z546,(R u121 Z2100 121),(R u121 Z2944 121),Z546⟩,⟨(R Z833 u18 18),(R u101 Z2322 101),Z3318,(R Z833 u18 18)⟩,⟨(R (R u26 (R Z1312 u18 18) 26) u28 28),(R u121 Z2523 121),Z3619,(R (R u26 (R Z1312 u18 18) 26) u28 28)⟩⟩,⟨⟨(R u78 Z291 78),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2810,Z4151⟩,⟨(R u78 Z628 78),Z2166,(R u57 Z3111 57),(R u78 Z628 78)⟩,⟨(R (R (R u20 (R Z991 u18 18) 20) u24 24) u28 28),(R u78 Z2362 78),Z3375,(R (R (R u20 (R Z991 u18 18) 20) u24 24) u28 28)⟩,⟨Z1475,Z2593,Z3670,Z1475⟩⟩,⟨⟨(R u71 Z369 71),(R u101 Z1939 101),(R Z2884 u24 24),(R u71 Z369 71)⟩,⟨(R u78 Z700 78),(R Z2221 u123 123),(R Z3180 u30 30),(R u78 Z700 78)⟩,⟨Z1129,Z2409,Z3469,Z1129⟩,⟨(R u32 Z1616 32),Z2653,Z3754,(R u32 Z1616 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1756,(R u101 Z2736 101),Z3826⟩,⟨(R Z490 u90 90),Z2057,(R u57 Z2925 57),(R Z490 u90 90)⟩,⟨(R u32 Z768 32),Z2264,(R u127 (R Z3263 u123 123) 127),(R u32 Z768 32)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2484,Z3566,(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨(R u20 Z158 20),Z1844,(R u22 Z2773 22),Z3876⟩,⟨(R Z569 u28 28),(R Z2112 u97 97),(R u57 Z2952 57),(R Z569 u28 28)⟩,⟨(R u65 Z849 65),Z2332,Z3324,(R u65 Z849 65)⟩,⟨(R u91 Z1378 91),Z2541,Z3635,(R u91 Z1378 91)⟩⟩,⟨⟨(R u71 Z321 71),(R u37 Z1909 37),Z2833,Z4163⟩,⟨Z637,Z2170,(R u127 (R u121 Z3132 121) 127),Z637⟩,⟨Z1023,(R u78 Z2368 78),Z3385,Z1023⟩,⟨Z1499,Z2616,Z3708,Z1499⟩⟩,⟨⟨(R u65 Z415 65),Z2028,Z2906,(R u65 Z415 65)⟩,⟨(R u7 Z710 7),Z2225,(R Z3184 u30 30),(R u7 Z710 7)⟩,⟨(R u7 Z1148 7),(R u127 Z2420 127),Z3508,(R u7 Z1148 7)⟩,⟨(R u32 (R (R (R Z1632 u24 24) u28 28) u30 30) 32),(R u20 Z2660 20),Z3764,(R u32 (R (R (R Z1632 u24 24) u28 28) u30 30) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1773,Z2755,Z3830⟩,⟨(R (R Z514 u3 3) u27 27),(R Z2062 u103 103),(R u57 Z2929 57),(R (R Z514 u3 3) u27 27)⟩,⟨(R Z780 u14 14),(R u37 Z2278 37),(R u32 Z3280 32),(R Z780 u14 14)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2488,Z3589,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨Z178,Z1866,Z2790,(R (R Z3957 u60 60) u124 124)⟩,⟨Z583,Z2140,(R u57 (R u26 Z2956 26) 57),Z583⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),Z2343,Z3335,(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z2566 u18 18),Z3653,(R (R u91 Z1390 91) u123 123)⟩⟩,⟨⟨(R u7 Z335 7),(R u37 Z1913 37),(R u127 Z2843 127),(R u7 Z335 7)⟩,⟨(R u78 Z682 78),Z2192,(R u127 (R u121 Z3142 121) 127),(R u78 Z682 78)⟩,⟨(R Z1049 u5 5),Z2372,Z3424,(R Z1049 u5 5)⟩,⟨(R u32 Z1556 32),(R Z2641 u123 123),Z3715,(R u32 Z1556 32)⟩⟩,⟨⟨Z440,(R Z2033 u39 39),Z2911,Z440⟩,⟨(R u7 Z725 7),Z2234,Z3205,(R u7 Z725 7)⟩,⟨(R u71 Z1163 71),Z2450,Z3514,(R u71 Z1163 71)⟩,⟨Z1727,Z2674,Z3780,Z1727⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u22 Z2762 22),Z3853⟩,⟨(R u91 Z529 91),(R u57 Z2074 57),(R u121 Z2934 121),(R u91 Z529 91)⟩,⟨(R u78 Z797 78),(R u101 Z2313 101),(R u127 Z3298 127),(R u78 Z797 78)⟩,⟨(R u121 Z1280 121),(R u57 Z2499 57),Z3615,(R u121 Z1280 121)⟩⟩,⟨⟨(R (R Z188 u67 67) u84 84),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z2802 u86 86),(R (R Z4137 u60 60) u124 124)⟩,⟨Z599,Z2147,(R u57 Z3013 57),Z599⟩,⟨(R (R Z943 u3 3) u27 27),Z2356,Z3352,(R (R Z943 u3 3) u27 27)⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),Z2589,Z3661,(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩⟩,⟨⟨(R u71 Z363 71),(R u101 Z1933 101),Z2859,(R u71 Z363 71)⟩,⟨(R u78 Z688 78),Z2201,(R u121 Z3150 121),(R u78 Z688 78)⟩,⟨(R (R Z1072 u69 69) u86 86),Z2383,Z3436,(R (R Z1072 u69 69) u86 86)⟩,⟨(R u127 Z1594 127),Z2647,Z3746,(R u127 Z1594 127)⟩⟩,⟨⟨(R u26 Z456 26),Z2049,(R u57 Z2917 57),(R u26 Z456 26)⟩,⟨(R u71 Z740 71),Z2250,Z3209,(R u71 Z740 71)⟩,⟨(R u71 Z1171 71),Z2458,Z3527,(R u71 Z1171 71)⟩,⟨(R Z1737 u33 33),(R (R Z2697 u84 84) u124 124),Z3786,(R Z1737 u33 33)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1753,(R u37 Z2716 37),Z3818⟩,⟨(R u78 Z479 78),Z2054,(R u57 Z2922 57),(R u78 Z479 78)⟩,⟨Z754,Z2258,(R u127 (R Z3259 u123 123) 127),Z754⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),Z2475,Z3536,(R (R (R Z1230 u84 84) u86 86) u96 96)⟩⟩,⟨⟨Z141,Z1839,(R u22 Z2769 22),Z3868⟩,⟨Z547,(R u121 Z2102 121),(R (R u121 Z2945 121) u123 123),Z547⟩,⟨(R u65 Z840 65),Z2325,Z3319,(R u65 Z840 65)⟩,⟨(R (R u26 (R Z1313 u18 18) 26) u30 30),(R u121 Z2525 121),Z3620,(R (R u26 (R Z1313 u18 18) 26) u30 30)⟩⟩,⟨⟨(R u7 Z305 7),Z1905,Z2813,(R (R Z4155 u60 60) u124 124)⟩,⟨(R u78 Z631 78),Z2167,(R u57 Z3112 57),(R u78 Z631 78)⟩,⟨(R (R (R u20 (R Z992 u18 18) 20) u24 24) u28 28),(R u78 Z2365 78),Z3380,(R (R (R u20 (R Z992 u18 18) 20) u24 24) u28 28)⟩,⟨Z1476,Z2594,Z3689,Z1476⟩⟩,⟨⟨(R u71 Z370 71),Z1957,(R Z2885 u24 24),(R u71 Z370 71)⟩,⟨(R u78 Z701 78),(R Z2222 u123 123),(R Z3181 u30 30),(R u78 Z701 78)⟩,⟨(R u7 Z1141 7),(R u127 Z2411 127),Z3477,(R u7 Z1141 7)⟩,⟨(R u32 (R (R (R Z1627 u24 24) u28 28) u30 30) 32),(R u20 Z2654 20),Z3756,(R u32 (R (R (R Z1627 u24 24) u28 28) u30 30) 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1758,(R u101 Z2742 101),Z3827⟩,⟨Z493,(R Z2058 u103 103),(R u57 Z2926 57),Z493⟩,⟨(R u32 Z775 32),Z2267,Z3264,(R u32 Z775 32)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z2485,Z3568,(R u57 (R u26 Z1244 26) 57)⟩⟩,⟨⟨(R u20 Z160 20),Z1845,Z2780,Z3877⟩,⟨(R Z571 u28 28),Z2117,(R u57 (R u26 Z2953 26) 57),(R Z571 u28 28)⟩,⟨Z859,Z2335,Z3325,Z859⟩,⟨(R u91 Z1379 91),Z2553,Z3642,(R u91 Z1379 91)⟩⟩,⟨⟨(R u71 Z330 71),(R u37 Z1910 37),(R u127 Z2834 127),(R (R Z4165 u60 60) u124 124)⟩,⟨Z641,Z2187,(R u121 Z3136 121),Z641⟩,⟨(R u22 Z1025 22),Z2369,Z3386,(R u22 Z1025 22)⟩,⟨(R u78 Z1536 78),Z2618,Z3710,(R u78 Z1536 78)⟩⟩,⟨⟨(R u65 Z424 65),Z2029,Z2907,(R u65 Z424 65)⟩,⟨(R u7 Z713 7),Z2227,Z3198,(R u7 Z713 7)⟩,⟨(R u7 Z1149 7),(R u127 Z2427 127),Z3509,(R u7 Z1149 7)⟩,⟨Z1712,(R u20 Z2663 20),Z3775,Z1712⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u22 Z2757 22),Z3833⟩,⟨(R (R Z519 u3 3) u27 27),Z2064,(R u121 Z2931 121),(R (R Z519 u3 3) u27 27)⟩,⟨(R u78 Z788 78),(R u37 Z2285 37),(R u32 Z3284 32),(R u78 Z788 78)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R u57 Z2490 57),Z3610,(R u121 (R u91 Z1276 91) 121)⟩⟩,⟨⟨Z180,Z1867,Z2791,(R (R Z4062 u60 60) u124 124)⟩,⟨Z589,Z2141,(R u121 Z2977 121),Z589⟩,⟨Z917,Z2346,Z3337,Z917⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z2567 u18 18),Z3654,(R (R u91 Z1391 91) u123 123)⟩⟩,⟨⟨(R u7 Z339 7),(R u37 Z1914 37),(R u127 Z2847 127),(R u7 Z339 7)⟩,⟨(R u78 Z684 78),Z2193,(R u127 (R u121 Z3143 121) 127),(R u78 Z684 78)⟩,⟨Z1062,(R u78 Z2374 78),Z3432,Z1062⟩,⟨(R (R Z1579 u27 27) u63 63),(R Z2642 u123 123),Z3716,(R (R Z1579 u27 27) u63 63)⟩⟩,⟨⟨(R u26 Z443 26),(R Z2034 u39 39),(R u57 Z2914 57),(R u26 Z443 26)⟩,⟨Z728,Z2236,Z3206,Z728⟩,⟨(R u71 Z1165 71),Z2451,Z3515,(R u71 Z1165 71)⟩,⟨Z1732,Z2676,Z3782,Z1732⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2764,Z3854⟩,⟨(R u91 Z535 91),(R u57 Z2076 57),(R u121 Z2940 121),(R u91 Z535 91)⟩,⟨(R u78 Z799 78),(R u101 Z2316 101),Z3304,(R u78 Z799 78)⟩,⟨(R (R (R u26 (R Z1309 u18 18) 26) u28 28) u30 30),(R u57 Z2503 57),Z3616,(R (R (R u26 (R Z1309 u18 18) 26) u28 28) u30 30)⟩⟩,⟨⟨Z247,(R u101 Z1891 101),(R Z2803 u86 86),Z4138⟩,⟨Z611,Z2148,(R (R (R Z3024 u27 27) u60 60) u63 63),Z611⟩,⟨(R u91 Z958 91),Z2358,Z3353,(R u91 Z958 91)⟩,⟨Z1462,Z2590,Z3663,Z1462⟩⟩,⟨⟨(R u71 Z365 71),(R u101 Z1934 101),(R Z2881 u24 24),(R u71 Z365 71)⟩,⟨(R u78 Z694 78),(R Z2217 u123 123),Z3158,(R u78 Z694 78)⟩,⟨(R (R (R u22 (R Z1097 u18 18) 22) u24 24) u30 30),Z2389,Z3437,(R (R (R u22 (R Z1097 u18 18) 22) u24 24) u30 30)⟩,⟨(R u127 Z1595 127),Z2648,Z3749,(R u127 Z1595 127)⟩⟩,⟨⟨(R u26 Z460 26),Z2050,(R u57 Z2918 57),(R u26 Z460 26)⟩,⟨(R u71 Z742 71),Z2251,Z3210,(R u71 Z742 71)⟩,⟨(R u71 Z1172 71),Z2460,Z3528,(R u71 Z1172 71)⟩,⟨Z1749,(R (R Z2698 u84 84) u124 124),Z3787,Z1749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1754,Z2722,Z3823⟩,⟨Z481,Z2055,(R u57 Z2923 57),Z481⟩,⟨Z758,Z2260,(R u127 (R Z3260 u123 123) 127),Z758⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),Z2482,Z3563,(R (R (R Z1234 u84 84) u86 86) u96 96)⟩⟩,⟨⟨(R u20 Z155 20),Z1842,(R u22 Z2771 22),Z3874⟩,⟨Z564,(R u121 Z2106 121),Z2946,Z564⟩,⟨(R u65 Z843 65),Z2329,Z3321,(R u65 Z843 65)⟩,⟨(R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30),(R u121 Z2529 121),Z3632,(R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u37 Z1906 37),(R (R Z2830 u39 39) u63 63),(R (R Z4159 u60 60) u124 124)⟩,⟨(R u78 Z632 78),Z2168,(R u57 Z3123 57),(R u78 Z632 78)⟩,⟨(R (R (R u20 Z995 20) u24 24) u28 28),Z2366,Z3382,(R (R (R u20 Z995 20) u24 24) u28 28)⟩,⟨Z1495,Z2612,Z3691,Z1495⟩⟩,⟨⟨Z386,Z2011,Z2888,Z386⟩,⟨(R u78 Z704 78),Z2223,(R Z3182 u30 30),(R u78 Z704 78)⟩,⟨(R u7 Z1143 7),(R u127 Z2414 127),Z3501,(R u7 Z1143 7)⟩,⟨(R u32 (R (R (R Z1628 u24 24) u28 28) u30 30) 32),(R u20 Z2657 20),Z3762,(R u32 (R (R (R Z1628 u24 24) u28 28) u30 30) 32)⟩⟩⟩,⟨⟨⟨Z35,(R Z1760 u97 97),Z2748,Z3828⟩,⟨Z497,(R Z2059 u103 103),(R u57 Z2927 57),Z497⟩,⟨(R u32 Z777 32),(R Z2273 u124 124),Z3278,(R u32 Z777 32)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z2486,Z3569,(R u57 (R u26 Z1245 26) 57)⟩⟩,⟨⟨(R u20 Z161 20),Z1850,Z2781,Z3879⟩,⟨(R Z572 u28 28),Z2138,(R u57 Z2954 57),(R Z572 u28 28)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z2340,Z3328,(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R u91 Z1384 91),(R Z2563 u18 18),Z3645,(R u91 Z1384 91)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u37 Z1911 37),(R u127 Z2837 127),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z651 u69 69),Z2189,(R u121 Z3137 121),(R Z651 u69 69)⟩,⟨(R u22 Z1028 22),(R u78 Z2370 78),Z3390,(R u22 Z1028 22)⟩,⟨Z1553,Z2619,Z3712,Z1553⟩⟩,⟨⟨(R u65 Z431 65),Z2030,Z2909,(R u65 Z431 65)⟩,⟨(R u7 Z722 7),Z2228,Z3199,(R u7 Z722 7)⟩,⟨(R Z1151 u24 24),(R Z2430 u103 103),Z3510,(R Z1151 u24 24)⟩,⟨Z1723,(R u20 Z2666 20),Z3776,Z1723⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2758,Z3841⟩,⟨(R u91 Z522 91),(R u57 Z2067 57),(R u121 Z2932 121),(R u91 Z522 91)⟩,⟨Z791,(R u101 Z2304 101),(R u127 Z3292 127),Z791⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u57 Z2493 57),Z3613,(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨Z182,Z1869,Z2793,(R (R Z4111 u60 60) u124 124)⟩,⟨Z593,Z2143,(R u121 Z2978 121),Z593⟩,⟨(R u20 Z921 20),(R Z2351 u14 14),Z3339,(R u20 Z921 20)⟩,⟨(R (R u91 Z1392 91) u123 123),Z2579,Z3656,(R (R u91 Z1392 91) u123 123)⟩⟩,⟨⟨(R u7 Z341 7),(R u37 Z1915 37),(R u127 Z2850 127),(R u7 Z341 7)⟩,⟨(R u78 Z686 78),Z2194,(R u127 (R u121 Z3144 121) 127),(R u78 Z686 78)⟩,⟨Z1064,(R u78 Z2375 78),Z3433,Z1064⟩,⟨(R u91 Z1590 91),(R Z2644 u123 123),Z3718,(R u91 Z1590 91)⟩⟩,⟨⟨(R u26 Z450 26),(R Z2035 u39 39),(R u57 Z2915 57),(R u26 Z450 26)⟩,⟨(R u71 Z736 71),Z2238,Z3207,(R u71 Z736 71)⟩,⟨(R u71 Z1167 71),Z2454,Z3519,(R u71 Z1167 71)⟩,⟨(R Z1734 u33 33),Z2679,Z3783,(R Z1734 u33 33)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u22 Z2766 22),Z3855⟩,⟨(R u91 Z538 91),(R u121 Z2093 121),(R u121 Z2941 121),(R u91 Z538 91)⟩,⟨Z802,(R u101 Z2317 101),(R (R Z3316 u96 96) u124 124),Z802⟩,⟨(R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30),(R u121 Z2516 121),Z3617,(R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30)⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R u101 Z1892 101),Z2806,(R (R Z4144 u60 60) u124 124)⟩,⟨Z615,Z2164,Z3105,Z615⟩,⟨(R u91 Z961 91),(R u78 Z2359 78),Z3372,(R u91 Z961 91)⟩,⟨(R Z1469 u30 30),Z2591,Z3665,(R Z1469 u30 30)⟩⟩,⟨⟨(R u71 Z366 71),(R u101 Z1936 101),(R Z2882 u24 24),(R u71 Z366 71)⟩,⟨(R u78 Z695 78),(R Z2219 u123 123),Z3161,(R u78 Z695 78)⟩,⟨(R (R (R u22 (R Z1098 u18 18) 22) u24 24) u30 30),Z2395,Z3449,(R (R (R u22 (R Z1098 u18 18) 22) u24 24) u30 30)⟩,⟨(R u127 (R u91 Z1597 91) 127),Z2650,Z3752,(R u127 (R u91 Z1597 91) 127)⟩⟩,⟨⟨Z470,Z2051,(R u57 Z2919 57),Z470⟩,⟨(R u71 Z746 71),Z2253,(R u127 Z3245 127),(R u71 Z746 71)⟩,⟨(R u71 Z1174 71),Z2461,Z3530,(R u71 Z1174 71)⟩,⟨Z1750,Z2700,Z3792,Z1750⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
