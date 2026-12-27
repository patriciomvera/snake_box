import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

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
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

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
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s32757 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260743) (lf 9076734934150581715000) (lf 57349)) (node (lf 972878684850667656) (lf 918813493921382416) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564847) (lf 112162400469046) (lf 1564847) (lf 1564847)) (node (lf 1585320401457348696) (lf 7969822179145682452492) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 100617059360903) (lf 105563317338136) (lf 100617059360903) (lf 100617059360903)) (node (lf 15638143185) (lf 7527136373262611120182) (lf 15638143185) (lf 15638143185)) (node (lf 15638257863) (lf 108861718052886) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938911371) (lf 107212853379100) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308953267) (lf 6641611578635998052380) (lf 16308953267) (lf 16308953267)) (node (lf 6510223439) (lf 13154607172) (lf 6510223439) (lf 6510223439)) (node (lf 7852433461) (lf 118760544075846) (lf 7852433461) (lf 7852433461))) (node (node (lf 810733704834072708) (lf 100060793061411) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953542185) (lf 7527136360068471586846) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510288983) (lf 6125057697579801018376) (lf 6510288983) (lf 6510288983)) (node (lf 3326217) (lf 1153049058962374692) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597579) (lf 3178833) (lf 9002983993249698086980) (lf 1597579)) (node (lf 103914386137229) (lf 810727102998806544) (lf 103914386137229) (lf 103914386137229)) (node (lf 9445602264933595545776) (lf 15033172046) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1153045214430691536) (lf 101164599672846) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 1138699) (lf 878307490117713936) (lf 1138699) (lf 1138699)) (node (lf 57728185999369) (lf 7527082313574408159256) (lf 57728185999369) (lf 57728185999369)) (node (lf 1053954476615417994) (lf 105558754050112) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943819) (lf 11812503588) (lf 16040943819) (lf 16040943819))) (node (node (lf 79724190736521) (lf 107212987596830) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702859493557) (lf 864776895597117468) (lf 134702859493557) (lf 134702859493557)) (node (lf 102158438002440724053245970) (lf 882795697320525860) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986913369) (lf 134154915053656) (lf 7986913369) (lf 7986913369))) (node (node (lf 118207768879251) (lf 112155823800387) (lf 118207768879251) (lf 118207768879251)) (node (lf 864792845495992472) (lf 13690830888) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 761883) (lf 936845488643768328) (lf 761883) (lf 761883)) (node (lf 3424537) (lf 9002839861568947552294) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000343173) (lf 3391835) (lf 1153055659521900632) (lf 10000343173)) (node (lf 999886538786652302) (lf 1008885487811330064) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11953940565911115702338) (lf 8264961095818015064110) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 8929278100447367282850) (lf 9003074035555431710734) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 86321394720907) (lf 13087473688) (lf 86321394720907) (lf 86321394720907)) (node (lf 11142328850567594819598) (lf 963853888912998424) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 112713566560397) (lf 738675560167014408) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449960527) (lf 118758396592166) (lf 7449960527) (lf 7449960527))) (node (node (lf 1543675923) (lf 13087801408) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 864777994169024542) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400518164) (lf 1044936279022436408) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 208914457788476) (lf 6789149506826970382372) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 7896026205551489900690) (lf 123158389325908) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548443) (lf 864791188308672552) (lf 1548443) (lf 1548443)) (node (lf 1810525) (lf 1153052355618258952) (lf 1810525) (lf 1810525)) (node (lf 3162407) (lf 1071957878195994680) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617368583) (lf 3309923) (lf 2617368583) (lf 2617368583)) (node (lf 88255274414891845003001860) (lf 711652309242986520) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027382981) (lf 819754093865517108) (lf 14027382981) (lf 14027382981)) (node (lf 15906676901) (lf 7305649324896429572116) (lf 15906676901) (lf 15906676901))) (node (node (lf 43432789811215) (lf 711654507528044572) (lf 43432789811215) (lf 43432789811215)) (node (lf 8781505959783715651726) (lf 783712100156768284) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 61028331806791) (lf 1044920335231418382) (lf 61028331806791) (lf 61028331806791)) (node (lf 7852679251) (lf 107764488110136) (lf 7852679251) (lf 7852679251))) (node (node (lf 46731190542357) (lf 864786790262095907) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968320663) (lf 7084333437505344225310) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610110881943) (lf 8559955857719852957704) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195139) (lf 8560118002699601379364) (lf 3195139) (lf 3195139))) (node (node (lf 10330573028832560988168) (lf 7526974222785304559632) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953559197) (lf 98967723868206) (lf 12953559197) (lf 12953559197)) (node (lf 6510338135) (lf 6125057699778824273932) (lf 6510338135) (lf 6510338135)) (node (lf 3350935) (lf 1108004267401068632) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375437) (lf 9076770962947600744504) (lf 77978150488493595035746308)) (node (lf 221203) (lf 95667175669776) (lf 221203) (lf 221203)) (node (lf 1441187619047702584) (lf 123157516910646) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 123710025179345) (lf 1153022669072302092) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 9740061023700435124228) (lf 3441021) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1035923583015338118) (lf 117657945423896) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044953874766020804) (lf 918834384776822838) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 16040911015) (lf 130851950936086) (lf 16040911015) (lf 16040911015))) (node (node (lf 783705509597364358) (lf 10603749406) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339638464533) (lf 783712102304301084) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750395921) (lf 14496235547) (lf 53331750395921) (lf 53331750395921)) (node (lf 134706416615604) (lf 135253218738246) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 47830836387863) (lf 918841539252813888) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825639465) (lf 918821191039942686) (lf 3825639465) (lf 3825639465)) (node (lf 53332287332377) (lf 8707601867903835865096) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244303) (lf 882802295128490022) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1089541) (lf 3391829) (lf 9076770976141740277840) (lf 1089541)) (node (lf 990895282651873428) (lf 819734302253563920) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1153027620096901296) (lf 6715425586424339398702) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1990885) (lf 127552879132686) (lf 1990885) (lf 1990885))) (node (node (lf 11476770955) (lf 79170474893328) (lf 11476770955) (lf 11476770955)) (node (lf 10994736874783047434250) (lf 8264952076524132401176) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 42336231399437) (lf 112155823816780) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 114360215797796) (lf 1941613) (lf 1941613))) (node (node (lf 114908697059465) (lf 1335336) (lf 114908697059465) (lf 114908697059465)) (node (lf 103915996881045) (lf 918820091528314908) (lf 103915996881045) (lf 103915996881045)) (node (lf 1089988771729391762) (lf 1044925283906158628) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986683961) (lf 134155988795496) (lf 7986683961) (lf 7986683961))) (node (node (lf 100615582834823) (lf 1008918473160097859) (lf 100615582834823) (lf 100615582834823)) (node (lf 516157) (lf 15033172008) (lf 516157) (lf 516157)) (node (lf 12765570287955020955674) (lf 1071953477465128968) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3440925) (lf 9002983976757023670310) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074117765) (lf 3539291) (lf 1153056760107286632) (lf 11074117765)) (node (lf 303139) (lf 6420169582758764707864) (lf 303139) (lf 303139)) (node (lf 97926681115943859833552900) (lf 7896071250339426730030) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 90169885884436) (lf 7852630117) (lf 7852630117))) (node (node (lf 112709673787525) (lf 864774695835664408) (lf 112709673787525) (lf 112709673787525)) (node (lf 105015240155303) (lf 711654505716105244) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912724033677) (lf 936833943771676680) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911023) (lf 17181229094) (lf 16040911023) (lf 16040911023))) (node (node (lf 82814444134824463330082835) (lf 13691805772) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101717107957927) (lf 963857187447570462) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426915254343) (lf 1044949473161969744) (lf 65426915254343) (lf 65426915254343)) (node (lf 17249001663) (lf 8560036937906308562980) (lf 17249001663) (lf 17249001663))) (node (node (lf 1253401) (lf 684626310882066448) (lf 1253401) (lf 1253401)) (node (lf 1466539) (lf 918839882200645672) (lf 1466539) (lf 1466539)) (node (lf 6510321693) (lf 6051198665889813790732) (lf 6510321693) (lf 6510321693)) (node (lf 3375401) (lf 1071964475265761348) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4765048839) (lf 3408241) (lf 4765048839) (lf 4765048839)) (node (lf 125356406513826) (lf 10200875032) (lf 125356406513826) (lf 125356406513826)) (node (lf 14564335815) (lf 864790089736650804) (lf 14564335815) (lf 14564335815)) (node (lf 9003074085041038983332) (lf 1153022669609173012) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 43433863536651) (lf 10940022812) (lf 43433863536651) (lf 43433863536651)) (node (lf 105564995960976) (lf 85767141785628) (lf 105564995960976) (lf 105564995960976)) (node (lf 61028197556295) (lf 828747553519894548) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662547) (lf 127555697705016) (lf 16443662547) (lf 16443662547))) (node (node (lf 46732801187861) (lf 963865988708352046) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076626847213796245654) (lf 7895990176750040891422) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164759) (lf 91268592222216) (lf 135804116164759) (lf 135804116164759)) (node (lf 3293443) (lf 8707745998485074772004) (lf 3293443) (lf 3293443))) (node (node (lf 119307280507029) (lf 6420178585559972954128) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362592303) (lf 11677581358) (lf 4362592303) (lf 4362592303)) (node (lf 6376054815) (lf 7969732107153134878732) (lf 6376054815) (lf 6376054815)) (node (lf 3506497) (lf 1099005864239333480) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 9076843020541638803512) (lf 1335429)) (node (lf 1269899) (lf 112159850332176) (lf 1269899) (lf 1269899)) (node (lf 175926223011896) (lf 117660629778496) (lf 175926223011896) (lf 175926223011896)) (node (lf 141302345474265) (lf 1153040261258608652) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 84122371432583) (lf 3383707) (lf 84122371432583) (lf 84122371432583)) (node (lf 22542605918217) (lf 7084333434206809341976) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044953874766020744) (lf 100061195911222) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 1908841) (lf 792724803948953622) (lf 1908841) (lf 1908841))) (node (node (lf 1187857) (lf 878301993499017246) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593222676) (lf 7527082315773431414812) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 15101206733) (lf 15838961772) (lf 15101206733) (lf 15101206733)) (node (lf 13798700558169410289718) (lf 129756331606096) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 30238650327047) (lf 107215269298240) (lf 30238650327047) (lf 30238650327047)) (node (lf 4362543129) (lf 1008893184392675358) (lf 4362543129) (lf 4362543129)) (node (lf 15101272279) (lf 6789149491433807593480) (lf 15101272279) (lf 15101272279)) (node (lf 3457297) (lf 1062946280223637542) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630585349) (lf 3408215) (lf 9003074071839315427408) (lf 4630585349)) (node (lf 10551816850382935736334) (lf 864770298930003984) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 614467) (lf 810743596075876398) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 17181032462) (lf 1990887) (lf 1990887))) (node (node (lf 13624500363) (lf 1008885487811190800) (lf 13624500363) (lf 13624500363)) (node (lf 1053937981793255562) (lf 819738700702728216) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 59928820162573) (lf 1008918473160163404) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315693645) (lf 130852890460196) (lf 7315693645) (lf 7315693645))) (node (node (lf 114910844559501) (lf 13086916648) (lf 114910844559501) (lf 114910844559501)) (node (lf 9002857885867424759972) (lf 1008892084881047580) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327403610181) (lf 891803996086911014) (lf 64327403610181) (lf 64327403610181)) (node (lf 7047159865) (lf 135255768875116) (lf 7047159865) (lf 7047159865))) (node (node (lf 118208171532435) (lf 13086916686) (lf 118208171532435) (lf 118208171532435)) (node (lf 516147) (lf 918829986595848232) (lf 516147) (lf 516147)) (node (lf 1810587) (lf 8707691939896383438856) (lf 1810587) (lf 1810587)) (node (lf 3408159) (lf 1153049059096592422) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221798021) (lf 3440993) (lf 13221798021) (lf 13221798021)) (node (lf 1351843) (lf 8264843990133075312664) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 7896125293534955274286) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 114359142055956) (lf 7852564517) (lf 7852564517))) (node (node (lf 7526974222789667537028) (lf 83568118751256) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131403519221903) (lf 6715326497336932417564) (lf 131403519221903) (lf 131403519221903)) (node (lf 130305886822541) (lf 1098963530357309448) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449944145) (lf 13960085584) (lf 7449944145) (lf 7449944145))) (node (node (lf 12013723795) (lf 1335380) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 100066161770526) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426780905495) (lf 1108013062084804712) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753999085758) (lf 828759099465728036) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 31337759301641) (lf 7084234350616960499728) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548349) (lf 112155421147176) (lf 1548349) (lf 1548349)) (node (lf 761933) (lf 11812306956) (lf 761933) (lf 761933)) (node (lf 3277107) (lf 140750777352262) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355786375) (lf 3252619) (lf 13355786375) (lf 13355786375)) (node (lf 1368103) (lf 864774695634141208) (lf 1368103) (lf 1368103)) (node (lf 14564253833) (lf 918833285667848244) (lf 14564253833) (lf 14564253833)) (node (lf 7047274535) (lf 9003056024455457079316) (lf 7047274535) (lf 7047274535))) (node (node (lf 81605370651179753903570950) (lf 819740898585133084) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 105564995960976) (lf 98966515908636) (lf 105564995960976) (lf 105564995960976)) (node (lf 100949364581849158054887438) (lf 738675561106538518) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16309182643) (lf 17181376568) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516339626131) (lf 98961281417251) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953558581) (lf 810734799580200990) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061571222) (lf 114358336749576) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3449251) (lf 9002902910864219226148) (lf 3449251) (lf 3449251))) (node (node (lf 101715094446217) (lf 7526983229984559317008) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575607) (lf 100067638165556) (lf 12953575607) (lf 12953575607)) (node (lf 15101321375) (lf 9002749775282748817420) (lf 15101321375) (lf 15101321375)) (node (lf 3195205) (lf 140753327489132) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335431) (lf 3440975) (lf 9076897063737167347768) (lf 1335431)) (node (lf 10478020865789331144716) (lf 123154966773776) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 141300197728441) (lf 117661435084876) (lf 141300197728441) (lf 141300197728441)) (node (lf 1013431976714764496) (lf 82472901722126) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 9731907717) (lf 9663963152) (lf 9731907717) (lf 9731907717)) (node (lf 57727112241161) (lf 7895990173451506008088) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291179273090748661770) (lf 8265105215404137693238) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638249700) (lf 1071953478404653078) (lf 15638249700) (lf 15638249700))) (node (node (lf 44531361882121) (lf 918821190502998046) (lf 44531361882121) (lf 44531361882121)) (node (lf 99517816152213) (lf 8264952078723155656732) (lf 99517816152213) (lf 99517816152213)) (node (lf 123159329734800) (lf 16510050422) (lf 123159329734800) (lf 123159329734800)) (node (lf 16577781943) (lf 17181573200) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517546404981246148614) (lf 1008913531800387648) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288719513) (lf 11677319208) (lf 106115288719513) (lf 106115288719513)) (node (lf 123159866687640) (lf 1153012773199069192) (lf 123159866687640) (lf 123159866687640)) (node (lf 3326229) (lf 140749300875302) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483200005) (lf 3539287) (lf 1153049062452035672) (lf 2483200005)) (node (lf 86441664369572064459407374) (lf 8265060158517142978576) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1663171) (lf 7527091332868290822190) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 1044931880103510030) (lf 1925315) (lf 1925315))) (node (node (lf 42333143965709) (lf 878288798956634136) (lf 42333143965709) (lf 42333143965709)) (node (lf 61026049777679) (lf 8265006119719660945432) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947084) (lf 1008923970718318676) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307833233612) (lf 11812519974) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 936845489248256140) (lf 12215148598) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 9002857885867424645268) (lf 10603528222) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400632900) (lf 127555161251944) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1693417238545760312) (lf 135256305746036) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 118209782210711) (lf 123158389325902) (lf 118209782210711) (lf 118209782210711)) (node (lf 11584834534455200006170) (lf 819754091852234792) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1728715) (lf 8707908112678497615880) (lf 1728715) (lf 1728715)) (node (lf 3178789) (lf 891813893100847160) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1543577607) (lf 3539297) (lf 1543577607) (lf 1543577607)) (node (lf 1351717) (lf 6641539518842936737816) (lf 1351717) (lf 1351717)) (node (lf 12027736546106338197510) (lf 1008901980485697582) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638241477) (lf 134150351650836) (lf 15638241477) (lf 15638241477))) (node (node (lf 918820095555379332) (lf 963853888912908312) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 131403384938639) (lf 711654508668895260) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132620) (lf 1044920335097200652) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 202317522370640) (lf 15973351534) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 15944596496403) (lf 15033720928) (lf 15944596496403) (lf 15944596496403)) (node (lf 135802102669463) (lf 10603888670) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511405016791359471638) (lf 78074452492296) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17248821441) (lf 1098975077108449316) (lf 17248821441) (lf 17248821441))) (node (node (lf 48929945329673) (lf 8264825971336519286800) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094074909) (lf 117653516173352) (lf 4094074909) (lf 4094074909)) (node (lf 15101304989) (lf 118756651761676) (lf 15101304989) (lf 15101304989)) (node (lf 3522871) (lf 1098992670099800144) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11208417415) (lf 3449251) (lf 11208417415) (lf 11208417415)) (node (lf 88859811120685952419553314) (lf 1008889885857480728) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14027366537) (lf 1008905279020580916) (lf 14027366537) (lf 14027366537)) (node (lf 7986798631) (lf 90170020102166) (lf 7986798631) (lf 7986798631))) (node (node (lf 96216999387275) (lf 918841536836894748) (lf 96216999387275) (lf 96216999387275)) (node (lf 12282405043) (lf 10469621788) (lf 12282405043) (lf 12282405043)) (node (lf 1712209) (lf 1441819) (lf 1712209) (lf 1712209)) (node (lf 958565) (lf 134153572876356) (lf 958565) (lf 958565))) (node (node (lf 99516339626117) (lf 963869282075697204) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362543159) (lf 7084369466302363254814) (lf 4362543159) (lf 4362543159)) (node (lf 1777753) (lf 130851011411976) (lf 1777753) (lf 1777753)) (node (lf 3178761) (lf 9076770951952484466724) (lf 3178761) (lf 3178761))) (node (node (lf 828746454143238280) (lf 9664004112) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819292335) (lf 12080283700) (lf 12819292335) (lf 12819292335)) (node (lf 1843297) (lf 1044931879969292300) (lf 1843297) (lf 1843297)) (node (lf 3342661) (lf 7969930289725995352120) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90117) (lf 3293511) (lf 8560262128882793775160) (lf 90117)) (node (lf 972878684850651272) (lf 79170072018960) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564831) (lf 12214452278) (lf 1564831) (lf 1564831)) (node (lf 1585320401457348688) (lf 8560117989505461846028) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 13745036271623) (lf 3375485) (lf 13745036271623) (lf 13745036271623)) (node (lf 127005875364007) (lf 112160387203096) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564335753) (lf 864791189248278582) (lf 14564335753) (lf 14564335753)) (node (lf 15638257831) (lf 114359276273686) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938911367) (lf 963856087936163868) (lf 96217938911367) (lf 96217938911367)) (node (lf 8929043885775664726162) (lf 6715398554930970476572) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750412305) (lf 13288128539) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443654372) (lf 127556637229126) (lf 16443654372) (lf 16443654372))) (node (node (lf 810733705035423876) (lf 100061195821110) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 35737953542169) (lf 864777995108745246) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287348761) (lf 792723703497785352) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178765) (lf 1153051257985663012) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335443) (lf 3244369) (lf 8560262142076933308496) (lf 1335443)) (node (lf 121506572181645) (lf 810727103401459728) (lf 121506572181645) (lf 121506572181645)) (node (lf 1153027620231151800) (lf 14362001492) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 106994141370981130044981282) (lf 108861181181966) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1006739467) (lf 918813493921603600) (lf 1006739467) (lf 1006739467)) (node (lf 10920940896786378424328) (lf 810731501045317656) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1679437) (lf 963875879145553984) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 101166076067876) (lf 16040943787) (lf 16040943787))) (node (node (lf 97316511015053) (lf 963857187447791646) (lf 97316511015053) (lf 97316511015053)) (node (lf 101716973625493) (lf 864776895999770652) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309215443) (lf 891802890870751259) (lf 16309215443) (lf 16309215443)) (node (lf 7986913337) (lf 135254426697816) (lf 7986913337) (lf 7986913337))) (node (node (lf 87421443301511) (lf 112163272949836) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717040857240) (lf 639016) (lf 101717040857240) (lf 101717040857240)) (node (lf 778323) (lf 972874285662797832) (lf 778323) (lf 778323)) (node (lf 3490073) (lf 9076626837863919976486) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074084997) (lf 3440987) (lf 1153056759033544792) (lf 11074084997)) (node (lf 999903581552459926) (lf 5829873772398985314328) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11953868503918561476612) (lf 7527136368864564609070) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1876069) (lf 1153051256509267982) (lf 1876069) (lf 1876069))) (node (node (lf 112709673787531) (lf 783709901133471768) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318524510375) (lf 963853888913047576) (lf 97318524510375) (lf 97318524510375)) (node (lf 130305886871693) (lf 747682759421771784) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449927727) (lf 127554489745446) (lf 7449927727) (lf 7449927727))) (node (node (lf 3422724115) (lf 13690830883) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 918821190502776862) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 1071957876786708536) (lf 1761367) (lf 1761367)) (node (lf 1711431637323710524) (lf 7231871364596804927524) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 7896026202252887867526) (lf 1008923970718318659) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564851) (lf 918834384642424872) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 78074720927756) (lf 6510321749) (lf 6510321749)) (node (lf 3211559) (lf 1098979475960266808) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764852231) (lf 3342691) (lf 4764852231) (lf 4764852231)) (node (lf 10773348927598900822020) (lf 711652309645639704) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14564253893) (lf 7896026217641687826484) (lf 14564253893) (lf 14564253893)) (node (lf 16443547845) (lf 7969732111551181389844) (lf 16443547845) (lf 16443547845))) (node (node (lf 43433863553039) (lf 878288799225069596) (lf 43433863553039) (lf 43433863553039)) (node (lf 8781505959783715618958) (lf 810733698323644444) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535523106831) (lf 10403086356) (lf 44535523106831) (lf 44535523106831)) (node (lf 7986896979) (lf 108863999754296) (lf 7986896979) (lf 7986896979))) (node (node (lf 46732801155093) (lf 864786790463569966) (lf 46732801155093) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 7527055295275178770462) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415303) (lf 9002677715489687502856) (lf 135804250415303) (lf 135804250415303)) (node (lf 3219847) (lf 8707691955289546227748) (lf 3219847) (lf 3219847))) (node (node (lf 10330573028832560971784) (lf 702640711941718032) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12685058205) (lf 100067235512366) (lf 12685058205) (lf 12685058205)) (node (lf 6510338127) (lf 792723703766220812) (lf 6510338127) (lf 6510338127)) (node (lf 3375425) (lf 140751985311832) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 8707908139066776682552) (lf 1106053)) (node (lf 1286299) (lf 98965710602256) (lf 1286299) (lf 1286299)) (node (lf 1441187619047702584) (lf 112163071557696) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 141302345490649) (lf 8560262104693537964044) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 9740061028098481635332) (lf 3473789) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1035927981061849222) (lf 123155503644696) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 972891882010476680) (lf 918834385179476022) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 16577781959) (lf 134150485868566) (lf 16577781959) (lf 16577781959))) (node (node (lf 783713206245908618) (lf 13087522846) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 64325255864357) (lf 783712102706954268) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436448785) (lf 14496784472) (lf 5436448785) (lf 5436448785)) (node (lf 16443539636) (lf 17181491270) (lf 16443539636) (lf 16443539636))) (node (node (lf 47832447000599) (lf 105558351306816) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825639449) (lf 7896125284738862252062) (lf 3825639449) (lf 3825639449)) (node (lf 5973385241) (lf 9002749773083725561864) (lf 5973385241) (lf 5973385241)) (node (lf 3375377) (lf 936845490657034278) (lf 3375377) (lf 3375377)))) (node (node (node (lf 872488965) (lf 3424597) (lf 1153040265822011472) (lf 872488965)) (node (lf 990895282651873420) (lf 8264961079325340647440) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1597507) (lf 7084360467899201519662) (lf 1597507) (lf 1597507)) (node (lf 1876163) (lf 129751902421006) (lf 1876163) (lf 1876163))) (node (node (lf 13624254603) (lf 107212048072720) (lf 13624254603) (lf 13624254603)) (node (lf 11745452171) (lf 7084369463003828371480) (lf 11745452171) (lf 11745452171)) (node (lf 51132727140421) (lf 963882476215320652) (lf 51132727140421) (lf 51132727140421)) (node (lf 893035) (lf 118758262374436) (lf 893035) (lf 893035))) (node (node (lf 114910844559503) (lf 1597480) (lf 114910844559503) (lf 114910844559503)) (node (lf 134702859460757) (lf 7896125283639350624284) (lf 134702859460757) (lf 134702859460757)) (node (lf 48933972369477) (lf 1071946881670430756) (lf 48933972369477) (lf 48933972369477)) (node (lf 7852597337) (lf 135255500439656) (lf 7852597337) (lf 7852597337))) (node (node (lf 118207768879239) (lf 1008918479804039244) (lf 118207768879239) (lf 118207768879239)) (node (lf 499763) (lf 810743593928343592) (lf 499763) (lf 499763)) (node (lf 1827037) (lf 1098975075229401096) (lf 1827037) (lf 1827037)) (node (lf 3490077) (lf 1153040263003439142) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 1153052362329145452) (lf 13221601413)) (node (lf 319523) (lf 6641530511643681980440) (lf 319523) (lf 319523)) (node (lf 15369609413) (lf 8265006131814288850990) (lf 15369609413) (lf 15369609413)) (node (lf 7315693637) (lf 11812372500) (lf 7315693637) (lf 7315693637))) (node (node (lf 112710479126669) (lf 918817891968114712) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318524477583) (lf 86871887822876) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323533) (lf 972862740790706184) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407344877742) (lf 12349472824) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10134659219) (lf 1335374) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 1008893184392364062) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106488855) (lf 1062963868517138459) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248936159) (lf 8707610890496253411364) (lf 17248936159) (lf 17248936159))) (node (node (lf 13745439023113) (lf 83572547584016) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466523) (lf 105558351282216) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 8707538819708075819020) (lf 6241820749) (lf 6241820749)) (node (lf 3309867) (lf 140750643134532) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9597689991) (lf 3457393) (lf 9597689991) (lf 9597689991)) (node (lf 125355399856260) (lf 783709901133512728) (lf 125355399856260) (lf 125355399856260)) (node (lf 15638077639) (lf 864790090139303988) (lf 15638077639) (lf 15638077639)) (node (lf 1892455) (lf 7969930269934786052116) (lf 1892455) (lf 1892455))) (node (node (lf 43433863536647) (lf 10469531676) (lf 43433863536647) (lf 43433863536647)) (node (lf 12886352046) (lf 85767544438812) (lf 12886352046) (lf 12886352046)) (node (lf 61028197523471) (lf 1044920335634071572) (lf 61028197523471) (lf 61028197523471)) (node (lf 16443662515) (lf 129754720993336) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980840614172431630340) (lf 963865983540813870) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651826838) (lf 8264925058224903012382) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 11812274184) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326211) (lf 8781532974780047196196) (lf 3326211) (lf 3326211))) (node (node (lf 101715094462601) (lf 6641539514444890226704) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362592287) (lf 11677630510) (lf 4362592287) (lf 4362592287)) (node (lf 6375989279) (lf 8560027917512914272268) (lf 6375989279) (lf 6375989279)) (node (lf 3522881) (lf 140753059053672) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3539277) (lf 1153049060304551992) (lf 1597573)) (node (lf 1286173) (lf 9664315408) (lf 1286173) (lf 1286173)) (node (lf 106115691389105) (lf 123158187999296) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345474257) (lf 9003056020057410568204) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 9731907719) (lf 13086916643) (lf 9731907719) (lf 9731907719)) (node (lf 57727112241189) (lf 7527055291976643887128) (lf 57727112241189) (lf 57727112241189)) (node (lf 1044953874766004360) (lf 963870381587415094) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 860263) (lf 936845489583292438) (lf 860263) (lf 860263))) (node (node (lf 9346855575561) (lf 864777994370547742) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973740197) (lf 810733700068573212) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027432081) (lf 16375513115) (lf 14027432081) (lf 14027432081)) (node (lf 16577880279) (lf 130855843250256) (lf 16577880279) (lf 16577880279))) (node (node (lf 47830836371463) (lf 963875879145463872) (lf 47830836371463) (lf 47830836371463)) (node (lf 3825541145) (lf 963857187447930910) (lf 3825541145) (lf 3825541145)) (node (lf 123709622509721) (lf 8560036922513145774088) (lf 123709622509721) (lf 123709622509721)) (node (lf 3522833) (lf 1071953479478394918) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409392645) (lf 3424599) (lf 1153051260938453072) (lf 1409392645)) (node (lf 10551960965571011592206) (lf 8265006115321614434320) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 680003) (lf 7896017207143898185774) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 792723703900438542) (lf 1892547) (lf 1892547))) (node (node (lf 7453250302387237781643) (lf 1008913528579162128) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433647) (lf 8264961083723387158552) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 8265105227498765598796) (lf 59928551661581) (lf 59928551661581)) (node (lf 893005) (lf 134151425392676) (lf 893005) (lf 893005))) (node (node (lf 114910844559497) (lf 123151745310760) (lf 114910844559497) (lf 114910844559497)) (node (lf 9002857885867424759956) (lf 963856087936303132) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972254741) (lf 972868789379727398) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693418338862825528) (lf 17181802604) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 118209782145171) (lf 117653516173379) (lf 118209782145171) (lf 118209782145171)) (node (lf 516139) (lf 95663149137960) (lf 516139) (lf 516139)) (node (lf 1827027) (lf 1153022668803866632) (lf 1827027) (lf 1827027)) (node (lf 3440927) (lf 1153051258119880742) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7231862348606289805445) (lf 3473761) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1368227) (lf 711652306692849688) (lf 1368227) (lf 1368227)) (node (lf 56630687948871) (lf 8265060175009817395246) (lf 56630687948871) (lf 56630687948871)) (node (lf 6778560549) (lf 118757188632596) (lf 6778560549) (lf 6778560549))) (node (node (lf 918813498284261508) (lf 107212584894488) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 96218744414351) (lf 7084261378811794538524) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898132676) (lf 698136016963354636) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315726417) (lf 14496956504) (lf 7315726417) (lf 7315726417))) (node (node (lf 14161207443) (lf 688195) (lf 14161207443) (lf 14161207443)) (node (lf 135802505339063) (lf 105563719991326) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151174) (lf 76974940848136) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140753998954686) (lf 972874287541846052) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 48929945346057) (lf 684626313432203280) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362575925) (lf 112155823800360) (lf 4362575925) (lf 4362575925)) (node (lf 6241755165) (lf 101164465455116) (lf 6241755165) (lf 6241755165)) (node (lf 3424565) (lf 1044949474571255888) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10134610055) (lf 3277175) (lf 10134610055) (lf 10134610055)) (node (lf 30239724216359) (lf 83568118530072) (lf 30239724216359) (lf 30239724216359)) (node (lf 15637995657) (lf 7896125296833490157620) (lf 15637995657) (lf 15637995657)) (node (lf 7449927751) (lf 1153049057888632852) (lf 7449927751) (lf 7449927751))) (node (node (lf 81605370723237347941498886) (lf 864776894858919964) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12886352016) (lf 100066027552796) (lf 12886352016) (lf 12886352016)) (node (lf 100949364644900102929465358) (lf 1044920335768289302) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1108019665060905138) (lf 114362363281476) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 86321931657349) (lf 98966985932852) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772813337) (lf 810734799982854174) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076770979996205891734) (lf 118756383326216) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3482023) (lf 9076689887159191650340) (lf 3482023) (lf 3482023))) (node (node (lf 119307280490633) (lf 711647911196475408) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953575599) (lf 105565196386356) (lf 12953575599) (lf 12953575599)) (node (lf 1827031) (lf 792724803277864972) (lf 1827031) (lf 1827031)) (node (lf 3227973) (lf 1108019660563857524) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597575) (lf 3457359) (lf 9002902928456405270596) (lf 1597575)) (node (lf 10478164980977407000588) (lf 783705505637187600) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 141300197728433) (lf 123158993305676) (lf 141300197728433) (lf 141300197728433)) (node (lf 1153045214564942040) (lf 90169483231246) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 10268778629) (lf 10939924496) (lf 10268778629) (lf 10268778629)) (node (lf 31338833158153) (lf 8264925054926368129048) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772262603) (lf 918839882334961728) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 140749300744214) (lf 16040960235) (lf 16040960235))) (node (node (lf 1225023080250851340) (lf 86866653634590) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 134702322573461) (lf 819740899323330588) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728595) (lf 2097307) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 127557845188696) (lf 16577650871) (lf 16577650871))) (node (node (lf 84023517546408279848181766) (lf 112161125417036) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 106115288703129) (lf 12080021544) (lf 106115288703129) (lf 106115288703129)) (node (lf 778333) (lf 828759097586679816) (lf 778333) (lf 778333)) (node (lf 3162391) (lf 7231952430489609371686) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630683653) (lf 3211609) (lf 9003074076237361938520) (lf 4630683653)) (node (lf 105014031999119) (lf 79170474983440) (lf 105014031999119) (lf 105014031999119)) (node (lf 1728707) (lf 819750794927980590) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 1098975075632054286) (lf 1925283) (lf 1925283))) (node (node (lf 42333143932933) (lf 10200834072) (lf 42333143932933) (lf 42333143932933)) (node (lf 11142328850567594852390) (lf 918817892102406168) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130306155323595) (lf 698134917183275016) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906717900) (lf 101166210285606) (lf 15906717900) (lf 15906717900))) (node (node (lf 936845489248256136) (lf 13087719478) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1499191) (lf 783713199668396062) (lf 1499191) (lf 1499191)) (node (lf 102762089264516544363790356) (lf 882806692436803640) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 208914994790492) (lf 17181868148) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 118209782145159) (lf 117653516222531) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564861) (lf 864790088797028392) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 9003056017858387312648) (lf 1728667) (lf 1728667)) (node (lf 3195173) (lf 936849889374634040) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617319431) (lf 3162467) (lf 2617319431) (lf 2617319431)) (node (lf 29139809902597) (lf 6715326495137909162008) (lf 29139809902597) (lf 29139809902597)) (node (lf 12027736550504384708614) (lf 963865983540953134) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241445) (lf 135249863294996) (lf 15638241445) (lf 15638241445))) (node (node (lf 1171471) (lf 963877532842246168) (lf 1171471) (lf 1171471)) (node (lf 7010555477762724118670) (lf 7895918118056491204636) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854107422429315212) (lf 738675560569667598) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 202317522337872) (lf 16376004724) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 29139004465171) (lf 15033172035) (lf 29139004465171) (lf 29139004465171)) (node (lf 100617327796375) (lf 117658348077086) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215052822) (lf 792711608869699592) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17248813248) (lf 140749300858916) (lf 17248813248) (lf 17248813248))) (node (node (lf 48932092846101) (lf 85771570872336) (lf 48932092846101) (lf 48932092846101)) (node (lf 499765) (lf 123151745400872) (lf 499765) (lf 499765)) (node (lf 14832738461) (lf 129751768203276) (lf 14832738461) (lf 14832738461)) (node (lf 3359035) (lf 1107999869354557520) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355901063) (lf 3506553) (lf 13355901063) (lf 13355901063)) (node (lf 88859811084653856798556166) (lf 95667712540696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638143173) (lf 963869282075836468) (lf 15638143173) (lf 15638143173)) (node (lf 6912794663) (lf 91269531746326) (lf 6912794663) (lf 6912794663))) (node (node (lf 87420906365063) (lf 85767142006812) (lf 87420906365063) (lf 87420906365063)) (node (lf 12148170899) (lf 10469670940) (lf 12148170899) (lf 12148170899)) (node (lf 53331750412365) (lf 1441947) (lf 53331750412365) (lf 53331750412365)) (node (lf 958549) (lf 135253084520516) (lf 958549) (lf 958549))) (node (node (lf 702645114753925252) (lf 1008905279020490804) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 31339772715033) (lf 7527091324072197799966) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332287348821) (lf 134149546344456) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211529) (lf 1153040262869221412) (lf 3211529) (lf 3211529))) (node (node (lf 972861642219094152) (lf 810727101253877776) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819292319) (lf 117659824472116) (lf 12819292319) (lf 12819292319)) (node (lf 53332555800657) (lf 1062946278478807052) (lf 53332555800657) (lf 53332555800657)) (node (lf 3162439) (lf 8560226100085774745656) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 8707836081472738623544) (lf 155653)) (node (lf 237595) (lf 79170474672144) (lf 237595) (lf 237595)) (node (lf 1581121) (lf 12214501430) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315920) (lf 8707691942095406694412) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 22541666230281) (lf 3391869) (lf 22541666230281) (lf 22541666230281)) (node (lf 819750800901554310) (lf 10201186328) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15638077577) (lf 864791189650931766) (lf 15638077577) (lf 15638077577)) (node (lf 16577847527) (lf 118757322850326) (lf 16577847527) (lf 16577847527))) (node (node (lf 6420178585566483398790) (lf 1008892084880957468) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1482805) (lf 7084333436405832597532) (lf 1482805) (lf 1482805)) (node (lf 5436465169) (lf 13288824902) (lf 5436465169) (lf 5436465169)) (node (lf 134706416615604) (lf 129755660517446) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1237015) (lf 963870381587324982) (lf 1237015) (lf 1237015)) (node (lf 4362543157) (lf 864777995511398430) (lf 4362543157) (lf 4362543157)) (node (lf 5973401625) (lf 6789140484234552836104) (lf 5973401625) (lf 5973401625)) (node (lf 3244301) (lf 1153052357497307172) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3342675) (lf 8707836094666878156880) (lf 1597587)) (node (lf 846763051944411276) (lf 8264952072126085890064) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1153027620231151792) (lf 15033172052) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892581) (lf 114358739402766) (lf 1892581) (lf 1892581))) (node (node (lf 5033287691) (lf 79170072240144) (lf 5033287691) (lf 5033287691)) (node (lf 3154468875) (lf 810731501447970840) (lf 3154468875) (lf 3154468875)) (node (lf 44535388921925) (lf 963875879145603136) (lf 44535388921925) (lf 44535388921925)) (node (lf 15772246187) (lf 107763145932836) (lf 15772246187) (lf 15772246187))) (node (node (lf 114908697059469) (lf 963877533244899358) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702591025317) (lf 8265006121918684200988) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134419) (lf 891802896575283236) (lf 14430134419) (lf 14430134419)) (node (lf 7986815065) (lf 17181638744) (lf 7986815065) (lf 7986815065))) (node (node (lf 100615985504407) (lf 963882476215304259) (lf 100615985504407) (lf 100615985504407)) (node (lf 105565532897432) (lf 688168) (lf 105565532897432) (lf 105565532897432)) (node (lf 778315) (lf 1044931879700856840) (lf 778315) (lf 778315)) (node (lf 3375389) (lf 1153022670817132582) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221568645) (lf 3473755) (lf 9076897090125446414440) (lf 13221568645)) (node (lf 999903581552459918) (lf 702645107438092312) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11953940561512599404548) (lf 864786791201767470) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047258181) (lf 1153055654555844622) (lf 7047258181) (lf 7047258181))) (node (node (lf 112710479093899) (lf 783709902542848024) (lf 112710479093899) (lf 112710479093899)) (node (lf 97318524510351) (lf 1008889885857841176) (lf 97318524510351) (lf 97318524510351)) (node (lf 121510062301381) (lf 96767426232328) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449731119) (lf 134151559610406) (lf 7449731119) (lf 7449731119))) (node (node (lf 5570207763) (lf 13691543628) (lf 5570207763) (lf 5570207763)) (node (lf 93696104703966975552176150) (lf 86866653413406) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106587207) (lf 1044942876092203076) (lf 48934106587207) (lf 48934106587207)) (node (lf 17249001711) (lf 7305658340891777351716) (lf 17249001711) (lf 17249001711))) (node (node (lf 7896026205551489900678) (lf 5756068777307456864272) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564843) (lf 100060793061416) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 792711609138135052) (lf 6510321741) (lf 6510321741)) (node (lf 3309863) (lf 140749837828152) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617434119) (lf 3285391) (lf 2617434119) (lf 2617434119)) (node (lf 125906229436549) (lf 7895918115857467949080) (lf 125906229436549) (lf 125906229436549)) (node (lf 15637995717) (lf 8264961099116549947444) (lf 15637995717) (lf 15637995717)) (node (lf 16443547813) (lf 8560027921910960783380) (lf 16443547813) (lf 16443547813))) (node (node (lf 25840603750411) (lf 85766403588124) (lf 25840603750411) (lf 25840603750411)) (node (lf 8781505959233624260750) (lf 864776894657396764) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232238784527) (lf 738675560972320788) (lf 52232238784527) (lf 52232238784527)) (node (lf 7718199347) (lf 114361557975096) (lf 7718199347) (lf 7718199347))) (node (node (lf 29139004465157) (lf 95668451000366) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653869361651925158) (lf 783713201815928862) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441649815) (lf 82472499068936) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227907) (lf 7305793448880598712356) (lf 3227907) (lf 3227907))) (node (node (lf 84122774184073) (lf 711647908646338576) (lf 84122774184073) (lf 84122774184073)) (node (lf 105565801316508) (lf 105564793733166) (lf 105565801316508) (lf 105565801316508)) (node (lf 6510338079) (lf 7231862344203410636812) (lf 6510338079) (lf 6510338079)) (node (lf 3408193) (lf 1062977067220303976) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3440973) (lf 8781695115361749106744) (lf 1138821)) (node (lf 1302683) (lf 100065222246416) (lf 1302683) (lf 1302683)) (node (lf 175926223028284) (lf 12885540928) (lf 175926223028284) (lf 175926223028284)) (node (lf 141302345490641) (lf 8707836057283482812428) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 9740061028098951421958) (lf 3506557) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 8486322024707295297670) (lf 6641611576436974796824) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044949476048404616) (lf 7896125297933001785398) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16577781927) (lf 135249997512726) (lf 16577781927) (lf 16577781927))) (node (node (lf 783713206245908614) (lf 810734798842003486) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 64324987297813) (lf 7895990175650529263644) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510223377) (lf 15570526312) (lf 6510223377) (lf 6510223377)) (node (lf 2023543) (lf 118761215164496) (lf 2023543) (lf 2023543))) (node (node (lf 30238650327059) (lf 107215269249088) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953443865) (lf 86867056377886) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510288921) (lf 1153011673687425032) (lf 6510288921) (lf 6510288921)) (node (lf 3408145) (lf 972874287676063782) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1409359877) (lf 3539285) (lf 8707908152260916215888) (lf 1409359877)) (node (lf 8117414155484147122316) (lf 7527136352371890192400) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 565315) (lf 7527082325669036064814) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 134149948997646) (lf 1876131) (lf 1876131))) (node (node (lf 11476787339) (lf 963849490866397200) (lf 11476787339) (lf 11476787339)) (node (lf 15772016811) (lf 7527091320773662916632) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162629) (lf 1008918473160114252) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742797) (lf 127554355527716) (lf 7315742797) (lf 7315742797))) (node (node (lf 97316510998665) (lf 107214061027368) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702322458773) (lf 85767544750108) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135158341) (lf 828753601303609382) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852597305) (lf 17181769832) (lf 7852597305) (lf 7852597305))) (node (node (lf 118209782161559) (lf 5637783587) (lf 118209782161559) (lf 118209782161559)) (node (lf 499755) (lf 819750793317302312) (lf 499755) (lf 499755)) (node (lf 1810643) (lf 140749300629512) (lf 1810643) (lf 1810643)) (node (lf 3522845) (lf 8707908129171172032550) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074183301) (lf 3375457) (lf 1153055660864077932) (lf 11074183301)) (node (lf 352291) (lf 6715317487938654404632) (lf 352291) (lf 352291)) (node (lf 13758931077) (lf 918829986730311726) (lf 13758931077) (lf 13758931077)) (node (lf 7315693605) (lf 101165002326036) (lf 7315693605) (lf 7315693605))) (node (node (lf 112710479093893) (lf 918841536568459288) (lf 112710479093893) (lf 112710479093893)) (node (lf 131403519221927) (lf 6420178592157042720796) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306960629957) (lf 1044920334828765192) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976937) (lf 13154779204) (lf 7449976937) (lf 7449976937))) (node (node (lf 12013707411) (lf 1597518) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669491) (lf 95668115193886) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426915254295) (lf 1044953871208480856) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577847519) (lf 9002758795676143108132) (lf 16577847519) (lf 16577847519))) (node (node (lf 31337759301653) (lf 6420151563962208682000) (lf 31337759301653) (lf 31337759301653)) (node (lf 1400987) (lf 963875879145439272) (lf 1400987) (lf 1400987)) (node (lf 761941) (lf 90169349013516) (lf 761941) (lf 761941)) (node (lf 3359023) (lf 972886382975057990) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 10134560903) (lf 10134560903)) (node (lf 1026919682161262724) (lf 810731499300388888) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14027382921) (lf 8265006135112823734324) (lf 14027382921) (lf 14027382921)) (node (lf 7449944167) (lf 9002983966861419020308) (lf 7449944167) (lf 7449944167))) (node (node (lf 43433863667727) (lf 13087506460) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879694480) (lf 1008892084880736284) (lf 11879694480) (lf 11879694480)) (node (lf 100949364644900102929465414) (lf 10403102742) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577880275) (lf 134152767569976) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321931657363) (lf 864790088998453300) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653868811560468630) (lf 7084360459103108497438) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571270) (lf 101164197019656) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3350935) (lf 7969885242734605287460) (lf 3350935) (lf 3350935))) (node (node (lf 119307280507017) (lf 6715326490739862650896) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228309023) (lf 117659421818926) (lf 4228309023) (lf 4228309023)) (node (lf 15101321431) (lf 8707601870102859120652) (lf 15101321431) (lf 15101321431)) (node (lf 3547567) (lf 1071986465498316908) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3359055) (lf 8781713129760258621496) (lf 1138823)) (node (lf 33537050976269) (lf 9664364560) (lf 33537050976269) (lf 33537050976269)) (node (lf 141300197744817) (lf 13690847308) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345441489) (lf 1153049057351761932) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 10268778631) (lf 684626312694005776) (lf 10268778631) (lf 10268778631)) (node (lf 31338833174537) (lf 783709903281045528) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663051) (lf 1008906378532208694) (lf 1663051) (lf 1663051)) (node (lf 860261) (lf 972874286602321942) (lf 860261) (lf 860261))) (node (node (lf 44531361898509) (lf 878307491057238046) (lf 44531361898509) (lf 44531361898509)) (node (lf 101716973740181) (lf 810733700471226396) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085556881) (lf 16375832692) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577880247) (lf 134154378182736) (lf 16577880247) (lf 16577880247))) (node (node (lf 47832447049751) (lf 963877535526600768) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288719541) (lf 1008893184392724510) (lf 106115288719541) (lf 106115288719541)) (node (lf 14564384921) (lf 8707610875103090622472) (lf 14564384921) (lf 14564384921)) (node (lf 3522835) (lf 1098975077242667046) (lf 3522835) (lf 3522835)))) (node (node (node (lf 2483134469) (lf 3473751) (lf 9003056061838852423768) (lf 2483134469)) (node (lf 10551960982613777399830) (lf 918813494055895056) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1614019) (lf 8264952088618760306734) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 792724803412082702) (lf 1892515) (lf 1892515))) (node (node (lf 1155085) (lf 702645109250031640) (lf 1155085) (lf 1155085)) (node (lf 25841409253391) (lf 7527136356769936703512) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114947140) (lf 117653516222542) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307833233612) (lf 135250937036836) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 792713258540826760) (lf 12080930868) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 9002839869819446395028) (lf 1008892084881096732) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327403610133) (lf 1044926383417786406) (lf 64327403610133) (lf 64327403610133)) (node (lf 1693418338862694456) (lf 135255903092846) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 100615985488007) (lf 117660831105102) (lf 100615985488007) (lf 100615985488007)) (node (lf 516123) (lf 963865983540641832) (lf 516123) (lf 516123)) (node (lf 1827019) (lf 1153035862943596552) (lf 1827019) (lf 1827019)) (node (lf 3473695) (lf 1153052357631524902) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1105927) (lf 3490145) (lf 1105927) (lf 1105927)) (node (lf 1400995) (lf 86871619387416) (lf 1400995) (lf 1400995)) (node (lf 47834057990151) (lf 95663149400110) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906709733) (lf 127553281785876) (lf 15906709733) (lf 15906709733))) (node (node (lf 918820095555379338) (lf 83568521404440) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 131403384971431) (lf 7526983236581629083676) (lf 131403384971431) (lf 131403384971431)) (node (lf 8117504253868195217548) (lf 828747552983023628) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657385143260479568) (lf 15570698344) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 7748434236364146507923) (lf 1597524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 112160789856286) (lf 101717107859607) (lf 101717107859607)) (node (lf 103366625961301253300994070) (lf 792710509358055432) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140753462083774) (lf 1044931881579905060) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 48932092846103) (lf 684626313834856464) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362575901) (lf 963882476215304232) (lf 4362575901) (lf 4362575901)) (node (lf 761885) (lf 107761535320076) (lf 761885) (lf 761885)) (node (lf 3522869) (lf 1062963873080770640) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11208351879) (lf 3408249) (lf 11208351879) (lf 11208351879)) (node (lf 25841275035655) (lf 83568521183256) (lf 25841275035655) (lf 25841275035655)) (node (lf 14564335813) (lf 98961684283444) (lf 14564335813) (lf 14564335813)) (node (lf 7449927719) (lf 1153055654958497812) (lf 7449927719) (lf 7449927719))) (node (node (lf 81605370723245044590043142) (lf 878307490923020316) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 3691421747) (lf 105563585773596) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929432590) (lf 11007123492) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2007157) (lf 118760409858116) (lf 2007157) (lf 2007157))) (node (node (lf 99516339658901) (lf 98961684193332) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825655861) (lf 7896017198347805163550) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061472918) (lf 127552476479496) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3514795) (lf 8560262117887677497380) (lf 3514795) (lf 3514795))) (node (node (lf 119309428007061) (lf 711647911599128592) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953575583) (lf 112162266251316) (lf 12953575583) (lf 12953575583)) (node (lf 14967038111) (lf 828759097855115276) (lf 14967038111) (lf 14967038111)) (node (lf 3260741) (lf 140753864360052) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204363) (lf 3490127) (lf 1153030369411907652) (lf 1204363)) (node (lf 10478164998020038606868) (lf 8264925050528321617936) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 141300197695665) (lf 688206) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214564942032) (lf 91268994875406) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 10268844169) (lf 9664225296) (lf 10268844169) (lf 10268844169)) (node (lf 57728185999397) (lf 6715425574329711493144) (lf 57728185999397) (lf 57728185999397)) (node (lf 13758980235) (lf 918839882737614912) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 1153040261929697302) (lf 15906726091) (lf 15906726091))) (node (node (lf 1225023080250851336) (lf 107212987547678) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 103916265447589) (lf 7896026204447548293148) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839167571) (lf 747687708499165220) (lf 5839167571) (lf 5839167571)) (node (lf 1112522164304265398) (lf 129756868477016) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 87421443301523) (lf 112155421147203) (lf 87421443301523) (lf 87421443301523)) (node (lf 864792845495992472) (lf 12214255656) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 761939) (lf 882802293115224072) (lf 761939) (lf 761939)) (node (lf 3277079) (lf 8560118003799113007142) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630814725) (lf 3277145) (lf 1153051261475323992) (lf 4630814725)) (node (lf 122606218043535) (lf 963849490866487312) (lf 122606218043535) (lf 122606218043535)) (node (lf 1613893) (lf 819750795330633774) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 1153035863346249742) (lf 1990851) (lf 1990851))) (node (node (lf 81000833945388945089052676) (lf 10939990040) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11142328842320922066958) (lf 8265060162915189489688) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 114912724082829) (lf 698136016694919176) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906668748) (lf 108862791794726) (lf 15906668748) (lf 15906668748))) (node (node (lf 936845489248239752) (lf 12886237248) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 31339772796967) (lf 810734797835272222) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632852) (lf 936849887965347896) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 208914994790460) (lf 17181884534) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 6715326495144419672198) (lf 117660831105108) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548467) (lf 98961684070440) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 1153049057083326472) (lf 1663131) (lf 1663131)) (node (lf 3309861) (lf 1044936280431722552) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764803079) (lf 3195235) (lf 4764803079) (lf 4764803079)) (node (lf 55528894308389) (lf 7084261376612771282968) (lf 55528894308389) (lf 55528894308389)) (node (lf 14430036103) (lf 1008901980485746734) (lf 14430036103) (lf 14430036103)) (node (lf 16443613413) (lf 17181081620) (lf 16443613413) (lf 16443613413))) (node (node (lf 17043571204107) (lf 1008889885857701912) (lf 17043571204107) (lf 17043571204107)) (node (lf 8781505959783715651750) (lf 8264852999531353325596) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898083468) (lf 828747553117241358) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 202317388120144) (lf 16510222454) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 15944596496389) (lf 15033983072) (lf 15944596496389) (lf 15944596496389)) (node (lf 135801968418983) (lf 123155906297886) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415315) (lf 81372987424776) (lf 135804250415315) (lf 135804250415315)) (node (lf 3162371) (lf 7305739405685070168100) (lf 3162371) (lf 3162371))) (node (node (lf 48932092846089) (lf 6641530507245635469328) (lf 48932092846089) (lf 48932092846089)) (node (lf 499741) (lf 123151745450024) (lf 499741) (lf 499741)) (node (lf 123160135041180) (lf 135249326424076) (lf 123160135041180) (lf 123160135041180)) (node (lf 3391803) (lf 140751448440912) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13356032135) (lf 3539321) (lf 13356032135) (lf 13356032135)) (node (lf 88859811120682653817520134) (lf 98966247473176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564237449) (lf 1008905279020630068) (lf 14564237449) (lf 14564237449)) (node (lf 16040927463) (lf 11812388886) (lf 16040927463) (lf 16040927463))) (node (node (lf 96216999387271) (lf 107212853329948) (lf 96216999387271) (lf 96216999387271)) (node (lf 16308936883) (lf 117658213859356) (lf 16308936883) (lf 16308936883)) (node (lf 5436465229) (lf 12349300792) (lf 5436465229) (lf 5436465229)) (node (lf 958517) (lf 17181474884) (lf 958517) (lf 958517))) (node (node (lf 810733705035423890) (lf 1008913530995081268) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3825655849) (lf 819741998834958366) (lf 3825655849) (lf 3825655849)) (node (lf 5973401685) (lf 135249057988616) (lf 5973401685) (lf 5973401685)) (node (lf 3260681) (lf 8707908128071660404772) (lf 3260681) (lf 3260681))) (node (node (lf 972878684850667668) (lf 819734300642836496) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564855) (lf 123157382692916) (lf 1564855) (lf 1564855)) (node (lf 12986944728738600517712) (lf 1071953477733564428) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211591) (lf 8707800052675719594040) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155659) (lf 3244363) (lf 9002983986652628320312) (lf 155659)) (node (lf 253979) (lf 1008885487810969616) (lf 253979) (lf 253979)) (node (lf 1441187619047702584) (lf 117659958689846) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401323098192) (lf 9002839847275296391180) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 9739988966106397196292) (lf 3416479) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1035927981531652258) (lf 10201235480) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15638143113) (lf 8265006136212335362102) (lf 15638143113) (lf 15638143113)) (node (lf 16040911047) (lf 129752439291926) (lf 16040911047) (lf 16040911047))) (node (node (lf 711647915559436422) (lf 10940039198) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 64324987412501) (lf 7527055294175667142684) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510223437) (lf 13959913552) (lf 6510223437) (lf 6510223437)) (node (lf 16443654324) (lf 134153707094086) (lf 16443654324) (lf 16443654324))) (node (node (lf 30238650343447) (lf 918839882200670272) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339638497305) (lf 918821190637289502) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510288981) (lf 8560027915313891016712) (lf 6510288981) (lf 6510288981)) (node (lf 3162383) (lf 828759099599945766) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 9002983999846767853648) (lf 7158066364012550996100)) (node (lf 990878240020267148) (lf 7527091316375616405520) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1153027620231119024) (lf 123159664394326) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1925349) (lf 118756785979406) (lf 1925349) (lf 1925349))) (node (node (lf 9597722763) (lf 107212048023568) (lf 9597722763) (lf 9597722763)) (node (lf 7181033515) (lf 7896017195049270280216) (lf 7181033515) (lf 7181033515)) (node (lf 59928551710789) (lf 1008911876090396736) (lf 59928551710789) (lf 59928551710789)) (node (lf 1071986469458493610) (lf 108862657576996) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 97316511015049) (lf 1008893184392585246) (lf 97316511015049) (lf 97316511015049)) (node (lf 134702591025301) (lf 918820091125661724) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309182611) (lf 972867689868099620) (lf 16309182611) (lf 16309182611)) (node (lf 7986815033) (lf 129757942218856) (lf 7986815033) (lf 7986815033))) (node (node (lf 118208171548823) (lf 1008918477656555596) (lf 118208171548823) (lf 118208171548823)) (node (lf 105565532881048) (lf 14362001448) (lf 105565532881048) (lf 105565532881048)) (node (lf 680011) (lf 1062946278210371592) (lf 680011) (lf 680011)) (node (lf 3391773) (lf 1153035864956862502) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000375941) (lf 3490139) (lf 1153055660595642472) (lf 10000375941)) (node (lf 8191210140077751713934) (lf 85772107743256) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11953940565910645915652) (lf 864786791604420654) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258149) (lf 82473304375316) (lf 7047258149) (lf 7047258149))) (node (node (lf 86321394720901) (lf 819738699561877528) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403519221931) (lf 8265105198911463276568) (lf 131403519221931) (lf 131403519221931)) (node (lf 130306155323589) (lf 828747552714588168) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943791) (lf 135251071254566) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570224147) (lf 13690830915) (lf 5570224147) (lf 5570224147)) (node (lf 93696104730989123407757334) (lf 86867056066590) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 52232775721031) (lf 1044943975603830854) (lf 52232775721031) (lf 52232775721031)) (node (lf 17249001695) (lf 7969741127546529169444) (lf 17249001695) (lf 17249001695))) (node (node (lf 7896026205551422750854) (lf 5829855753602429288464) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564827) (lf 1008906378532012072) (lf 1564827) (lf 1564827)) (node (lf 794717) (lf 81373255860236) (lf 794717) (lf 794717)) (node (lf 3326247) (lf 1044942877501489220) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764917767) (lf 3375473) (lf 4764917767) (lf 4764917767)) (node (lf 98967120789636) (lf 8264852997332330070040) (lf 98967120789636) (lf 98967120789636)) (node (lf 13356277897) (lf 7527136372163099492404) (lf 13356277897) (lf 13356277897)) (node (lf 15369543845) (lf 9002839851673342902292) (lf 15369543845) (lf 15369543845))) (node (node (lf 43432789794827) (lf 107212853018652) (lf 43432789794827) (lf 43432789794827)) (node (lf 106114751783057) (lf 918820090991149084) (lf 106114751783057) (lf 106114751783057)) (node (lf 61028331806735) (lf 747682760227078164) (lf 61028331806735) (lf 61028331806735)) (node (lf 16577896691) (lf 118759604551736) (lf 16577896691) (lf 16577896691))) (node (node (lf 46731190509573) (lf 95662746656814) (lf 46731190509573) (lf 46731190509573)) (node (lf 9076653869361651925142) (lf 783713202218582046) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415255) (lf 90169080578056) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260675) (lf 7969876235535350530084) (lf 3260675) (lf 3260675))) (node (node (lf 101715094462613) (lf 86871082516496) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362592311) (lf 112161863598126) (lf 4362592311) (lf 4362592311)) (node (lf 6376054863) (lf 7305649320498383061004) (lf 6376054863) (lf 6376054863)) (node (lf 3440961) (lf 1071984266475061352) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 9003056044246666379320) (lf 1204357)) (node (lf 1269907) (lf 105562780467216) (lf 1269907) (lf 1269907)) (node (lf 175926223028280) (lf 12885590080) (lf 175926223028280) (lf 175926223028280)) (node (lf 123709890961617) (lf 9002983962463372509196) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 9740061028098951421956) (lf 3539325) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 31338833174565) (lf 6715398552731947221016) (lf 31338833174565) (lf 31338833174565)) (node (lf 1044953874094915720) (lf 8265060179407863906358) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 15503777959) (lf 17181098006) (lf 15503777959) (lf 15503777959))) (node (node (lf 783713206178758790) (lf 819741998096760862) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93091568025198314593337364) (lf 7084360458003596869660) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12396644407632502292496) (lf 15838576667) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7986667575) (lf 127557308317776) (lf 7986667575) (lf 7986667575))) (node (node (lf 47830836371475) (lf 105558753960000) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362543145) (lf 963857187447881758) (lf 4362543145) (lf 4362543145)) (node (lf 12691792317210438565912) (lf 792724803009429512) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3440913) (lf 1044931881714122790) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2483101701) (lf 3359063) (lf 9076843033735778336848) (lf 2483101701)) (node (lf 1302559) (lf 864770298527350800) (lf 1302559) (lf 1302559)) (node (lf 581699) (lf 810743595673223214) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 135249460641806) (lf 1925351) (lf 1925351))) (node (node (lf 13624270987) (lf 963877532305375248) (lf 13624270987) (lf 13624270987)) (node (lf 15771984011) (lf 819738700300075032) (lf 15771984011) (lf 15771984011)) (node (lf 44535388872717) (lf 963882476215369804) (lf 44535388872717) (lf 44535388872717)) (node (lf 893029) (lf 129753378816036) (lf 893029) (lf 893029))) (node (node (lf 114908697043081) (lf 112155286634531) (lf 114908697043081) (lf 114908697043081)) (node (lf 6936804533563976614036) (lf 963856087936253980) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 46734814781461) (lf 882796796832153638) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852466233) (lf 134156257230956) (lf 7852466233) (lf 7852466233))) (node (node (lf 100615985488019) (lf 5637783619) (lf 100615985488019) (lf 100615985488019)) (node (lf 499739) (lf 864786790262095912) (lf 499739) (lf 499739)) (node (lf 1810635) (lf 8560117987306438590472) (lf 1810635) (lf 1810635)) (node (lf 3359007) (lf 9003056034351061729318) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221666949) (lf 3408225) (lf 1153056760912593012) (lf 13221666949)) (node (lf 417827) (lf 702645109988229144) (lf 417827) (lf 417827)) (node (lf 1026932878448541828) (lf 918829987132964910) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852564549) (lf 107762072190996) (lf 7852564549) (lf 7852564549))) (node (node (lf 702640716170477700) (lf 83568118489112) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 105015240155279) (lf 6641539521041959993372) (lf 105015240155279) (lf 105015240155279)) (node (lf 121509793800333) (lf 1071941932593037320) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976913) (lf 13288996934) (lf 7449976913) (lf 7449976913))) (node (node (lf 14161191059) (lf 688163) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 98966650126366) (lf 105015777091751) (lf 105015777091751)) (node (lf 47834326425623) (lf 1071984265065775208) (lf 47834326425623) (lf 47834326425623)) (node (lf 140753999085790) (lf 1153012775078117412) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 48929945346069) (lf 6715299469142098378768) (lf 48929945346069) (lf 48929945346069)) (node (lf 855787295240175770) (lf 1008911876090232872) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6241820701) (lf 91268860657676) (lf 6241820701) (lf 6241820701)) (node (lf 3522863) (lf 1044943977013116998) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11208302727) (lf 3506545) (lf 11208302727) (lf 11208302727)) (node (lf 1026919682161262724) (lf 819738698689347608) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15638143175) (lf 918833285265195060) (lf 15638143175) (lf 15638143175)) (node (lf 7047274567) (lf 1153040261795479572) (lf 7047274567) (lf 7047274567))) (node (node (lf 81604190059559036492267526) (lf 810733699330375708) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105564995960976) (lf 95667980976156) (lf 105564995960976) (lf 105564995960976)) (node (lf 100948774286038799349235726) (lf 738672804676984854) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577880243) (lf 135252279214136) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516071190675) (lf 878307492533633076) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515577) (lf 7527082316872943042590) (lf 1515577) (lf 1515577)) (node (lf 8191327264458147414166) (lf 108860778528776) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3416479) (lf 8560181053094384680996) (lf 3416479) (lf 3416479))) (node (node (lf 119309428007063) (lf 7084261372214724771856) (lf 119309428007063) (lf 119309428007063)) (node (lf 4228243487) (lf 123156980039726) (lf 4228243487) (lf 4228243487)) (node (lf 1843423) (lf 8781388846397831544844) (lf 1843423) (lf 1843423)) (node (lf 3178821) (lf 1099008063262589036) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3408207) (lf 9003074058645175894072) (lf 1204359)) (node (lf 51129237020685) (lf 117657408552976) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115557171377) (lf 13690896460) (lf 106115557171377) (lf 106115557171377)) (node (lf 9445746397716005191888) (lf 9003074034455920082956) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 84122371432581) (lf 711647910458277904) (lf 84122371432581) (lf 84122371432581)) (node (lf 57728185999399) (lf 783709903683698712) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302231115) (lf 1008906378532257846) (lf 5302231115) (lf 5302231115)) (node (lf 860201) (lf 1062946279149895702) (lf 860201) (lf 860201))) (node (node (lf 44531361898505) (lf 918821190502735902) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702591025331) (lf 7896017197248293535772) (lf 134702591025331) (lf 134702591025331)) (node (lf 15101206673) (lf 16509747227) (lf 15101206673) (lf 15101206673)) (node (lf 16577781975) (lf 135253889826896) (lf 16577781975) (lf 16577781975))) (node (node (lf 84023517438318590189256710) (lf 1008911876090257472) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107974297) (lf 8265105202209998159902) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101272217) (lf 9002758780282980319240) (lf 15101272217) (lf 15101272217)) (node (lf 3277077) (lf 1107982276497424422) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630618117) (lf 3490135) (lf 9076843038133824847960) (lf 4630618117)) (node (lf 10551960982613777399822) (lf 918813494458548240) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630403) (lf 7084369475098456277038) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 828759097989333006) (lf 1990891) (lf 1990891))) (node (node (lf 15944059559947) (lf 711652308504789016) (lf 15944059559947) (lf 15944059559947)) (node (lf 34637770711055) (lf 864774696573861912) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344237589254090412032012) (lf 1008923970718318670) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906717924) (lf 17181212708) (lf 15906717924) (lf 15906717924))) (node (node (lf 936828446616682632) (lf 12080144436) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9002857884217955877012) (lf 8265105201110486532124) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 101166882185272) (lf 64327135043605) (lf 64327135043605)) (node (lf 1693418338057388088) (lf 17181818990) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 118208171532423) (lf 123151745400899) (lf 118208171532423) (lf 118208171532423)) (node (lf 417819) (lf 1008901980485435432) (lf 417819) (lf 417819)) (node (lf 1826971) (lf 1153040260990173192) (lf 1826971) (lf 1826971)) (node (lf 3522847) (lf 882806693846089784) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 1006706695) (lf 1006706695)) (node (lf 1466531) (lf 6420178589958019465240) (lf 1466531) (lf 1466531)) (node (lf 12027664488512300269574) (lf 963865983540903982) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16443580645) (lf 129752305074196) (lf 16443580645) (lf 16443580645))) (node (node (lf 918820095354028164) (lf 107212584943640) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 131403384971407) (lf 711654508266242076) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707800064226900869260) (lf 936833944040112140) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 202317522370664) (lf 15839133804) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 1220629) (lf 15033172003) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 10603839518) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 8707493781512778776584) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135255903944894) (lf 1062946280089419812) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 31337759285257) (lf 7895891089861657165840) (lf 31337759285257) (lf 31337759285257)) (node (lf 532541) (lf 5637783592) (lf 532541) (lf 532541)) (node (lf 15101305037) (lf 114358605185036) (lf 15101305037) (lf 15101305037)) (node (lf 3359031) (lf 1071971072335528016) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355835527) (lf 3424633) (lf 13355835527) (lf 13355835527)) (node (lf 56628003282983) (lf 963853888912687128) (lf 56628003282983) (lf 56628003282983)) (node (lf 15638077637) (lf 963869282075787316) (lf 15638077637) (lf 15638077637)) (node (lf 7986798663) (lf 1153056754470141972) (lf 7986798663) (lf 7986798663))) (node (node (lf 87420906365067) (lf 918820090991370268) (lf 87420906365067) (lf 87420906365067)) (node (lf 92487031301390908245950482) (lf 112160655638556) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100949364644899552838074382) (lf 11141341222) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 958579) (lf 129755526299716) (lf 958579) (lf 958579))) (node (node (lf 99516071190661) (lf 107214463991860) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953558553) (lf 8264952079822667284510) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798001593970114710) (lf 129751499767816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3547567) (lf 8781623046772594769956) (lf 3547567) (lf 3547567))) (node (node (lf 119309428007049) (lf 8264852992934283558928) (lf 119309428007049) (lf 119309428007049)) (node (lf 1581247) (lf 12080234548) (lf 1581247) (lf 1581247)) (node (lf 1826975) (lf 936845488912203788) (lf 1826975) (lf 1826975)) (node (lf 3293509) (lf 140753998577782) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335435) (lf 3539279) (lf 9002947964452679057476) (lf 1335435)) (node (lf 10478164998020038606860) (lf 6715425569931664982032) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 869299194305118384) (lf 14362001486) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1153045214564909264) (lf 11812323342) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 684626317392527492) (lf 13087408144) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 57727112224777) (lf 7084360455804573614104) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772246155) (lf 7896125303430559924288) (lf 15772246155) (lf 15772246155)) (node (lf 15906726059) (lf 91270471270436) (lf 15906726059) (lf 15906726059))) (node (node (lf 1225023080250834952) (lf 86867056287774) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 103916265447573) (lf 7527136358968959959068) (lf 103916265447573) (lf 103916265447573)) (node (lf 5704933395) (lf 828752501791981604) (lf 5704933395) (lf 5704933395)) (node (lf 7986913385) (lf 130856380121176) (lf 7986913385) (lf 7986913385))) (node (node (lf 100615582834835) (lf 112163272900684) (lf 100615582834835) (lf 100615582834835)) (node (lf 105565532897460) (lf 12885426216) (lf 105565532897460) (lf 105565532897460)) (node (lf 761931) (lf 891809492369981448) (lf 761931) (lf 761931)) (node (lf 3408153) (lf 8707691956389057855526) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9463472261) (lf 3359067) (lf 9076897081329353392216) (lf 9463472261)) (node (lf 855771350710796430) (lf 1008885487811280912) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 55531042086981) (lf 7896026214343152943150) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990819) (lf 1153049057485979662) (lf 1990819) (lf 1990819))) (node (node (lf 9887797105876965343236) (lf 10201096216) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11142328850567594852366) (lf 83568521494552) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130305886871749) (lf 10402988040) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 114360350015526) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 12885450816) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 819741997224230942) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974708232082422267924) (lf 972878684984377400) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 208914994659388) (lf 792724804888477732) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 7895918115861830975622) (lf 123151745450051) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548459) (lf 1008905279020367912) (lf 1548459) (lf 1548459)) (node (lf 999920077649821850) (lf 1153051256106614792) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3326245) (lf 1062950678941237304) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1543626759) (lf 3260771) (lf 1543626759) (lf 1543626759)) (node (lf 10773348921001831055364) (lf 7526983234382605828120) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1035945575395639430) (lf 7084369478396991160372) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676933) (lf 7231862348601457147924) (lf 15906676933) (lf 15906676933))) (node (node (lf 25840603766799) (lf 1008913529116033048) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781442908838841073806) (lf 10469310492) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523139599) (lf 936833944174329870) (lf 44535523139599) (lf 44535523139599)) (node (lf 7986913395) (lf 2097328) (lf 7986913395) (lf 7986913395))) (node (node (lf 29139004497941) (lf 819750800632234030) (lf 29139004497941) (lf 29139004497941)) (node (lf 135801968418967) (lf 6715398556030482104350) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441748119) (lf 792714907404632072) (lf 119311441748119) (lf 119311441748119)) (node (lf 3187075) (lf 7969822192339821985828) (lf 3187075) (lf 3187075))) (node (node (lf 10330573028832560988180) (lf 7084252365015470014480) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953559221) (lf 1008923970718318632) (lf 12953559221) (lf 12953559221)) (node (lf 1826911) (lf 17181016076) (lf 1826911) (lf 1826911)) (node (lf 3506491) (lf 1098997068146311256) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 88859811120685952352403462) (lf 100065759117336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15637979273) (lf 8265105214304626065460) (lf 15637979273) (lf 15637979273)) (node (lf 16577798375) (lf 101165136543766) (lf 16577798375) (lf 16577798375))) (node (node (lf 96217938927759) (lf 85767544659996) (lf 96217938927759) (lf 96217938927759)) (node (lf 12282388627) (lf 123155772080156) (lf 12282388627) (lf 12282388627)) (node (lf 44535523155985) (lf 13153894427) (lf 44535523155985) (lf 44535523155985)) (node (lf 7852433461) (lf 114362497499206) (lf 7852433461) (lf 7852433461))) (node (node (lf 810731505810817156) (lf 878307492667850806) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825655833) (lf 8264961087021922041886) (lf 3825655833) (lf 3825655833)) (node (lf 48934106603545) (lf 17180983304) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293449) (lf 9003056033251550101540) (lf 3293449) (lf 3293449))) (node (node (lf 7969822186296669536392) (lf 864770297587630096) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12819226783) (lf 105565330604086) (lf 12819226783) (lf 12819226783)) (node (lf 12986944728738600517712) (lf 1098975075497836556) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227975) (lf 8781587028970692018232) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p32757 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x381c7014ffb9ff63ffc3668ffc9c27202c4438816995b1414286850b1959383e32f90bc9c17384c707872d1c15384e398872f1c25381e3958e0684bf092401a825ea2d7052c0bf5169814e04128b3c0a701a5459685583cf0dde0c0a7ebcfd51fae1b347e95095841a42542df51638eb2187a872c4350bae113a310c3f70849090e87282428c3f18842d5861e8457082c11551618be218628afc0a701a1457605381069fb73f6c7e9514780ba451a8adc3f3083d456615986caa2af0064320503f8cf6116280cc6890d9511662178458a0134064396872b2011406680c8731207d4556217806908b5454e17c83cea0071c8c3909002a2a3094c3448640a29f1f043bc514d82a6157c294514b8dfa1bec51147bb8f764526440877a904344a44105147885e116404487fb8ff621fc3bc5145802e007408351438a02143450151418a7244fe444882b90f220aa89ec71f1db93f6e7ec871f1fb544ee76e91398e3e3b6a89bc65d0d6d44d633e86988dd71bac381513395d21404576513184921fdc131512f87d2102a442c3d5081521de44487350ee31dc443b476f910a1dbc43a86970e7144b62e3873aa2571ce443a876f110a1cea222c42d088944a643f87faa24f3a8476a82931d714496124825e938f275c4e78195138d448e68c8d0b0e4a3432890c42d0c8a111288fc65d0e051ba637485bea23b052c0bd511b8806436a06cc5f708061d5206ac0d5001a036283ac3fb20e944168828600a23317cc38d8752a22f081c1f681870469445610383ef01da08da889c3e920e544463019105881a440e42a88570fd1436e10682429e0717bc78150678ba21acc8334f038eb20fdc3aa47638bd2081c0c482330307155c0bed0c50f6502f610286010a6a0872003c17d001e060a002c007000a12bc05e442984a2010c332832504d9109e21483bb084d1d8600487630ec13af635084a09cf702ac25e80d288bf01ec22f47a190f21e8222fc4370ad61a2c22f4e2388021d5a086c05900b6017402b8055021a388c7408ecf1d7a0b2c129910b1e0639ec3468f090e4e3b8c1aa82849cf7442c7818253221e0a3477183610e4e3c2270cc64704bd0436088805900b6015c02a8437220633b470c8e7b1cfa0b2c347810d08be436c2fa83fb0485440e08c805b00ae01548818ed11c4a3afc165868f2216436c8878f0f06c23b943938f16a207044402d805700aa440c882868f08d2443c88991112216445471451138d1e443c23482cb2226445671387311c41443e129910ea20710dc75c868f2205444e165846b1c51444686d868f086e04340dc845ea21f0d54145510d87fa1d42885c2530d060a22817c0ad05a60412814c6570d310c0618083cea0470be41b25001809e05fa7fcd0231ff23fec3929000a04740a48118729205d40a639887272051442600e81bea20f052c0e1510588d23b0402a846b1d8610dc883845f0d164412883c46b1d8615ac882c7251d8d440e235845f1daa11a42b58ed30e4a3b72880c65f099a113a87fc8810f7543f6373871ca1f705341e747bf809a0cb40bf476d8eda1efa3ccc76d0f3102ce10880b285930b2416183ce907b219441e50c7815e041a3d7d0c70f5d43e6343868f05b91dde3db86030eee216287bc5e50bd6308287ac01d038d439e87387aea1e70a34344868d0ead43c6346828aa1df094c14650ed82a206f2875c14b037943a62888618902b2054873c891109943960a883cea1c71a2c870c43708bd437e8658602a1bb10dc347845ea187082c86150db84a61a3c14650d987c2109286bc5d70a2213523c2c8710f09430610590c0a1ab224440a479790ca1e5a869c6e70e0543462eb84d48fab1ddc3ea50cf91021fc2866c68f051520be448882e90371e9c42747738ee6206a865d065109d432641790c79122220a41bc857106d43163b88832a187176c860c3e104551fde3fb884b0f7920ee3f88881107542fe37e83db0e7d42f634d86b6a1771f4c43c8888a17342e4395872d1dcd42e6774872f1e3542de7768f210e623ca285ac775111942ce0428d6a90d71dcc43550b1a0ca427e1ec909ea15f0e6c3d550ad819a08aa855c25504ae0f3a854c49d0b7d429e34b86daa14b01cc08350a387ce4212850c38507aa103c3f2876f110a427e2ea86fd0e7d41e61f39078a13b1dcc3c8811aa1371f943d3c8870f4d42668408408a12f1c3435f8756a12b054c1215093887210ec2df50918afa147429e508f8a3a155a434c8690db94236205908ba1021d02844c0e120c1421e1f586fd210b102c840873ea10708142ea821c8e7b0e1437e84090e7a420683287e4a0ff0f8c0ba8228a0fb08ac11383e302fd41ee1398eb8a0f30bd41a150778baa1cfa83ac20d034a090a839c3d708191f0643f87c0a0e30bc470f506f81c217ac42dc3d720c1042e085801502191fae3bb87ea8f9f1ddc3e7475f8ebe216c311506d83520802433c2bf10ce1f3644887cca0d7052c0135069841a0912833c6d90e8221a64349065910e2212831c06b020d418610383eb081a08dc82fc7e320bb22443d7505b8b3e13ca3d5c3df083d1dd63ba87aaa0b31e9c443878ca0af140482ac5e30c05104631b862f041a090c0d381a50e3908a61058228881f10441d4840ea0a708142e483d50439414610385e507d608d2303c49b09a51816303859b0c09) (ReplayFast.packedGroup 6 0x41f60a58e03038641e61fd90038be241a270cc5d9044d224640287c704f5221e7aa82971e7d21fe16688798d120a22439c79700111e6e0e7879a817b172405e487180ce462a436c05b23012196105907c90c71a6c89b486184a643ca42fd0b9216d215e01f922890ab01ac910484b83ea466a1e0c123078121262179188908f01a48f348458e3e400a421c2491c310876102821c8463081c1184237840e08da420c5db2159098e124826284c30924130421f840a087a10cc2050431086e102821a888310b42204443885a110a224c42d08911fb61b890788473081c11c4235840e08d2119c207046509fe125827e88b710bc22d427b849609ea13cc24b04f1115e217845682931fb40a447d98fda1f623dbc7ed0f6d1eb63f687ac8f271fb43c9479590ae1e5240ec85710a9204642b881c8fc3215c40847a390ae1e8a3b5c7e10ed51e063f087808ed3212c3b448039096200a407c86d101d1e4643687908fa721e43e94767910e1d9a1dcc8870771202e443880a8f9722443e547d791221f5a17bc86505ed20fe4328872893321c424c482390e2208a3aec87f0eb9188e4318622904b2184311480790be188a2d4c8490b511f7642185a88fa321142d447cb907e16a23cac8470b511d9e42085a88a4320942904499900e12621dcc7dd07710bde3e882f685531f2c15441498f2a0522004c76700111d963b280088ebb1d7400447698ed200223b5c76b0011464632e9190a46b18dc35b52338cf601a42718458a3d7018c8f551ab8bb24582326c06923550a36129828c84df0944137425f8c9a097a8a6c43b229940fe034903e9d7b10e475e51158bd64452880c435220140be03a902e82ab083c0aa42b184aa0ac2144c25305110a1e1298286894310e4250422584160892113c20b044d08b6105822c84db0944136426984a209a2135c25104d50a161298284889f10d4227430384ae0c0a294c43b0a51099e1288266848308341204247841a091a11fc20d047d41de1ee9076a1e301e4878510f80f2443a34fc2550d3d472603a91c8a2330ff488c523187920f141b2522f87460f7c1d2522d804e18cc144522b833a009a914c12d013d489e07b802686370c6c1e752258296466a911c15703f94886093809ea43f01c487047df8b520ee43ef8846a43b00ec8c6521b803a033a90cd19d08b11f7e42b87dea42f0c140bf521580de46ea3e3c7e10f8d484e20e83a6a34b0a5c8d252118b5a15b2907c49d09b10d261a483cea41b106c1e7520b813e003408450f184a60d84878520986ae0e92903c25306ae1a34143428b84a60a2c144834905911af62ed86bca377094c8dd4829910e20a28c6c42d0c8a4632902d09b080d47ee21791faa39f01f486e4447885a111a13ec24b04f946961258671239d1a7e34f91a4a4070d541d25201822602228ffc65d21a5433612990cca3fb00b40ec808aa3f7152c22d48338b5220cc43c8842a19b0d5486651f980ee43828ddc68d237547de3f8808a833305040e78198a3eb08bc0df478790fe1e1a8f9c01d021d1f6e2f7861c8f3b22443ed83b88efb1e74432877ca3e3092c19d839504fe0acc17451ef883a0bc28dec67f237947b627591dd23d5023632a808ca3d719cc2758458a3d318dc365419b81be066a8f3c33f2355479612990cca3c7010404f51e18cae44d28efc45923bb03cc3c487fea3b71a648ecc6270d95475e1e482daa37b46f438e51d585660bb28e9c67f205147461df82da8f3700ec2998141088e06643f7887f0f35473e19f827ca39b0b141e7431f863e0c541e751cb882e0bca8e4c2cb2215471e3198635004d465e1598108899f465c40144c1899e13042df51c58ace070a8e1c5f30ea9469616280ad0561220602e91a490bb220442e8622a3831fc404351bf814e048c08451bd8c521a62047c6550d31023634d86b880030234000808ea3770d5c14551b9885a00c422351b78d361b2a883c1e7220d46d633f8698a31f463c35a51b38caa46b28d8c7a70f61452615683ce8fe345243f84679806215d21a0c24b0cf20d0413e51af8cae46b63418698a357092c33d827ca21f1a0c88751a984a60a2a8d3c4030bee1d4a8d2c42f0cee152422d51a3859a442a8d0c403233f17dc86d519da19e1ff28cdc32702fd466638e86851e05465e42587c4a32b16d4269519389a2034a2afc5610abe16fa1e0c2210781464635b918f8c6e1c0a2bac42d0c9e14c422345738ae616cc2ba518d8a66111a8c5c42f08b6065c19c8800a31319dc2a8845a8eff022c1b5c84b0efd0da61b483c306d5461e01f812122cd1e264388788a30b003c00581bca307002c0df518184960a5413d914f01150ce6432879c866b0ce41de8334a2ff17b430c50cd80fa43328bec3d717e545ee2d5917987fa1d4a8bbc03f013e005406941c5838a39340ec8ee6838b075c0ee8e528383071400b81c0a2eb45d48bb8ead05363ba28bbc29f05423a8a8bacd751ada0a746b3517384a201241334dfd87d617948824df787260e3c54f470b9bf237dc3688dfc8e0f1c2c31487068d7b0074062907c8d771af431386baa2e3186c241861ca2df14442eb84dc84df199c13743c1814e033a122c3c1077617c4122516da1ca382a1a9c353069b0d341e7428d87f60ffc1464fff8bb2382e2f786189c0f0fe41b14e03829606fa700ce0b1c02)) (q (ReplayFast.packedGroup 6 0xbca145cf5f1d620a2a7b7c68f05113d9e02b8f669edb0e6c1794f6b8cb646b27b3d1eb1ecb1fec0434f5f863a099a7aec75d0f071e0c05f430980760c241304f4780ca0cfc13e4f458cca09b27a1c5ab0ae13ac6312826a9d4f06840aa4ea58086397a2d9c5b30c3139e601e86531cca0c243b6c7f90eda0982732c533088d2246448845a9cc7194c89287f7088d397e32d826a9c9301b40f5809e9c37010c1334df1a1fe0dd41304def80de027a6f5c41d05e537a6035809e9bcf05d41f185db0451379616891be9bc300f490b82609b9319c414c827a99df1dec87f912489bb016c14c91fc89af135c2d784dc947f1f0451e864d003a4902221c03b088528f633d80690f82465c13d487185b21a24877484b8296489c70147c985b221e23c3c5270dde0552343c06723f5000e0018e1a8a8f0e6420f454587e21082272c60109571d9c42742ad85f20cba10bc68d0511066e15686408007000c75482170956485475a819b090e1a0c755872109c9066e2718063242a3ad433b84590ffa433c0378ead03363aac23e81f71d4a43cc6e688571d4112ae75480031d4612ac24386831d561cbc272d0291d6512ae7518ead0e4e3ac2252c32108320e9a220c6a3054702a41584217842e3a9a0cdc19b1d59085e001806f21b9066e92a8725242a3ad2079c3f50849037633e91b68007000c75040058caa44d2001ce1b1d3e000c2438eab1d52001491987fd219e000c23f80dd025a03cc2c38ea51b9a00dc85c40f3822248cc3ff878909c6494c25180f3095e12b46f6813f8caa1a6407ac62f0d7103ce0308de5014612c40798f690572195489a8f6a81bb03d4754800524661ff486784e3000611fc23984870546066c09f8ea51cf2085c06e8e49094a3ad433f8ea91582162c34c86430caa11042568eae894b1c847598eb7064e484a06ec67b085e01841258141039e037209fcea9054611fc3488081027e3a920cdcea9246620143e38801067219ec0308ea31cf2085c0cd42a380da28fc42b918a81eb000c2438eab013a0724754800524661ff433d84e3085e0184125800308fe11cc2438691010203d40f581f11d4a04fc7248e79042e050406ec03b0ec20374438413f86de495c7549253140612ac25282a30f9228f42a585470a8a33bc3e540f580063a8c39787291d66474c75a4005800611cc75340039d524964001800501ea3a7c7558ead1d5248cc40287c70cf6018c09f81111cf24694272413f88fa3aa491987fd219e3a94879813f025a373209fcea92466138c03188050f8e19ec09f84e59d463adc20e91f0842b12b4890413f852e46041bf89c881eb3a7c0319233100a1f1c75581f7249a3ab2002c00508e23a9a002d2591d55000e92c8ea900da3d7c42b918b000a138c031813f00063d242728de08007114421e848900c63aa4271842f00da215c8c5824b0cf648cc3fe87ff100a433c3c487c71bd6397c322878701e203d400182b92242111c6f784ad1bda166483e8dc90a6e218c6f8413f827e3d1c23e8f42827f018c2718451085e01b442b824b0cf648cc3fe87ff100a1e243e38deb027e11f46f28e5f24b504fe9238e63042900160028f4508e23d1a002cf65085a10f47af806d0496018434384711ede379c91d80a3006e1e1c732924324a204fc14b800503863d74020835910963dc2343c06104963dd46f48f6d0d0e1e1a7b2cf6708e23d927b3cf6d08ce3d9a7afc1ed03d63dd47bc8f5ea4b7028c07852599d523ab43928eb19d6a3adc3a286d11d61495e2c08a3ca4ab3ab43988ea2a4a740fc410850e888714cc22151f1874a47c41d3519b87fa0f3a72fd0cf00c2092c11781bf0382380c09f833b04fe03943b08e5f1bca00ec6e44e5fa1e600cc72f4e65885a0184125919a9cc701b40f588571bd2028c078822f037e380c09f92531cc5324e5c78187192537ae03688571bd6028c078822f037e380c09f8e6524a700cc3b5525180c2092c11780ed037e070409f833b0ed21f1413f49d7877e08aa0cdc1d5067e275c0cd827ea49f0d2c0e14f7780ca4692343c4e721c21a1c7bb4787885a028c87980370f0e1fba51fc09f001e06fc0e183fb20d228f44e985f10b0628fa8fac68721c11e1e3c3875d01e204fc8fa524d9d46469473c4f6588fa3d92925c403249317dc83452458bae134a7bcc7271ef23dec3a286d11eed490e1259245248610b47b252438146018491d92451eca00dc92152479eda3d1c6f4924580c2028c08a84e3246646043ff833b0f12070411780f0a48743cc3f787c10eba09f409f92418676070a8cdc0a3006e466a879c03721e548fe3278446a47b0eec1b65219a43203ca91dc6710cf63dba91cc3e1045148de1fa823ea4530bec0aa4887910e3d42910c5db044d466e8cd90f2a4331e243b251e7806e19bc8798e61a33a116a691c5f704811f7e2da861889cb00dc879866f2431137e037887e856f208c3f942b58be2090210bcea71d56152c73c42159ebe3dd414b8f468287127405940ef895e1112002c4e309be13947b78d231bce3d947308f45014610b4879824b00c21fbc3f9875d0f0e1e140a28143000a03bc10b8215056a0adc3ef519b8eba1fba8c5ce1b022a37328c4c7e308153dce33784589ee33dc438f8f72a30340fc89bc4cf0c9943ce2579120a17312bc22150b7912240fa856c0c1004d) (q (ReplayFast.packedGroup 6 0x6142b78d0519ce342a672c1850b7a16c4672932519f6215469788571a62349c26a86b91a67083c10893989a4f16dc2dd847f08fa4e5c233856f04a6349a698c20f042218e431d80269a5f024c67d885500de4c941e683c71a5e001417282ec9a5f349467a4d278006349667b82931a19348634286ca99cb33940998cfa99cf338c9d28d0099cb11e404f8483090a11b4037938b19ce4c942dd85b7030a15bc6728d211a4a4e9469382931a9934966a382931a49348669082931a893396675829319c9339e2dd85b7030a15bc6998d311a5e339c9d2c54b0a66073c56153a38fe247f2909c66524254e863f782b30f8209ea9cfc2d10215000615081d100013dbe1658f6ea73b0a44044539b8016043a7b7c211041a34ae03a810e99bf17541ee874099af417c2054cd380fa3dba65ecd2b053e353a65dccbd1976044c08a8cc8997732ec08b8cd6997b32f4669811919bd21ce439816aa4e3074c2a59270a73318ac3168026a3bf19bc03180a309c6477a3a1c1630e854e5e1078211086a011401353958b6e0f1c8dd8756a72719fc3ab53918ce6451a9c7c6610d6d454602e845a8d371a6c8a8538d886a10dc247538b841e082c0bd53899eca21229c3c53113454e0e02e829b27054e1614a938383ba022a8e3c20f0422471a9c0c25f0f7a0dac086537f888a1fc4044537d8bca4d42916c25324594dee1f5840aa6f306241195377864a09a29bac5c721194dce35085bea6e31724951536f836206dc013536d886a10e4269536b8b8a4c0a9b4c3fb0bea06e486d53678c62189438453658926122c34090e0a6c70fec0d2823ea6c317d40d38240a6bf13bc3b98834a6bb17d40d390daa6b70fec0da823ea6b30384281823726af439c30247938f2621629aac0cd04594d4e2dc85b50ae14d4611b934fa1ce18023a1c5cd0e021d0c89f934aa69b1a74250455d8aba16fa9a5c51d0afe14f285dc6eb065d0c466c48f7d05323d2a171d0bb06210b7e17183c505bd4c9e1f19326a69314743e552e5a5ca1d02996c71b26594d1e91882dc8a5714ac3e55345835608029a1c4010ea94d069469300a67f419494d533d8bb241fa99dc0cb044d4ce62f685930c314cde1fb875926614cd63468286a667171c85f430f8e020c3a96bc5d907c208a41fb87590bde4b5c211533187be0e6c211532f80ea0a1297dd2fb11114cb60d68366a65717bc30d532987e60b9c20f532782ea0892992c66104d54a3e15f928f09e54af60ab92bca6130fcc98453238ba21d02990c14f263f1bb4294531d86aa01e4875531b8dde053298cc87720ed4c5e35f8f028fb71d643ed5311816a4c4298ac07905094c4e3308268a623055c112530f8b86161c2fe530d8196430a985c58b0e694c2617390aea60f161c29e530588120ec41875303892e12e2980c57d0df61cd297fc51d0afa155a97ec5ef0ead4bee415853ca5f30a0470352f78d661d022a3c3f10a8d4bd6447929aa5ab1bf496a52f3867609cc1be8f9d25a64032978c81d10f54bbe28a85d70c314bb61c08408a5d70be419952e98ee613ca973c6971f794b963ca888c8fdb1c3c3f647d58faa20b2971c2f50e024b12970c5cd0e6a4a3439f52df8d66125c96ec7410fc31f8425a52db892e12d296cc6b309694b5e0fa861aa5ab0bd4962c3db25894b4e3448286a5a3176411452cf821638ea966c5d10e7d1cf61eb86b30e794b2e1488f8ea5931eb4416487d8fd621f2963c5eb01da08e2962c30f0fa6222439f46dd8d2e1b72961c50b0d664b06434873aa57f05d419952bd8dea0cca95dc5ed0b26186a95cc49709e54ade3ef84d8a56b01d401352838c524a0a959c50b20cd4ac6035810ea55f223440e85fca55b173485f52ab8df61cea954c3270e0d4a9e2f89074a5270ffc94952a58b021812951c15f04394a8683290bea53f0fdc3ac8424a53b173437d873ea5371bec83b51e9a3321a148f4529987ee108a94bc82b0a714a562ec9238a52703fc80152918d060a1a947c7cf103d4a363b888888fc31f84446528b8cca09a2944c889250f1dc439c5285894216fa3cfc7a70f3d4a0e31b86b48f570fc41ca87aaa5030134133527f8ee613ba93ec65b04d149ee2ec90c0a4f309a4133862500160a2293bc5d9045549d61f88399084549ce3c887b4a4e3016c33d808b0ff6116a937c1e51c0549b6021826aa4d7075c18487bb00011fde01e914f0fee15d2111c0470302082c11185bea0d701cc83552698cf609ea0a6c14d060521c603a8870a3e701cc8f981c6a4cf00bc3bd9265a1fe210a086c08b021a000292bc5050a16495a931c5ef0ea5498601881dd23ef47dc2ba518d805a47f43f8918ca47f14dc91f525f8ee61f423e4c0750f9145668ac827aa4bb18c48f4525b805a399292cc04904d5495e222919d207d469602691a49bc3194c6f052558bea41a2929c65b22694946333805104d549364188552a48f199c028844ea4870fc485752418d460ac291dc0310115489e20b83cea0fb0b2c83e52018056015c900521782960c8c0bf4f45809a0cb47a25213864a09b28fdc2cb237d47c60ee8000a3a7014472f51a58cb6465e191826ca29f0c2c8a751818ca611127bac6750056044c7ba514f8ca20982077c65301dd43be32d8698a1730be41b3507d82560bb27bcc67500b6045c7bac2b90112453c13d4f718262) (ReplayFast.packedGroup 6 0x14a29e8c49d26f1476603a8d2290c3218403a9248879b18948ec419b87920efc1e6819aa79f141408e53cd958e065453353cb87920efc19853c98202009a9e3c16f004d326686d909503852dfe5598c9903122dfa9e2cc2101c22d72379c2fd0de54f0e19883332783013413547a38f461fa29dfcf331e6e1b3479653bd85f6009a985c6fb26154eee37a8336a4df1c6493753b982e2009a89ed13d1da94ede90f800b008a438424853b585ba4e9c17053b38936127415853b185560b929d7c04b0925066e855819b079d4eb60248e5ea703036c9249380a7571f949d4d0651a3946ee03a91baa74f01d48d453a5845608a40239166a733426c20753979ba23b4408a8e1ea7230bf41e753858c52189438e5381a70231640708b6aa703037c0718b90a6f3436c834807302114dde04f848ca6eb012c227536b803a070a9afc06b1a454d663598f32a65b35ac9918eb8a43f124c90f8488a64701bc1424fdd8a3232b47ee531d8eb64c1e1798edea57f02b415852bd81c217ac11b52b5a34e348406c431386260f3a951c5f708061d5a939c6c90c8149be38a8640a4d70e3c5df52698fd6102a927c5e9046d48fe1f58236a43b0bc476f51fb8fd610328f6c3fb079d471e0ca91c18bd208d2434c6b30a1621a48c751938b72134a8c7c6b3264546062258668a2f30e342075159810a07828abc3e3045133d601c8cf499cb19ec672512587ae4dd286fc5e326b1437602d9384806b00d49c050b78b864c1a7bac06323d934b60308f748d7b003435e4cdb8bc234b2328c65119b541f602e8458a0130ff4996474387b61d0a803c4fb26d53dbe2f493789ebf0f8c95f4f4787b24a8a086c02b021903be01a80ee9cc700f47314e658076399271ac151249d08260259192829308240a445218866148217bc24f05ed0aa612682a8893310c424c4d0d87ba34326f0c07523f5372601e91809aa301a49344d4f807648fa6a6c1e726393526036926e9a8f01247af43c1808e0f026a2c3f520051c9e804871f0e4e1c94803484184162102675c66319d509be028826e9a870fd49ae4d418b8a141c3014d3f87ba17543d39065043a4af483b4d3d8b9a05841ee821c9a7717bc8bc44cd8ba6133269cc75b01b134de2f085c90c0134d61c8840e8307060c11a4d31846e49cc08e4873814600cc4394d2f8bd2062411a4d2d8af6423a694c4970b9616a2692c1a507f60d8a68fc2dd05c2029c95a4d1d87ae4a72686c5d5043d34162ed822a899b02e410f4347897e13342df4345868e0ec41a2428d851a436a67bc5e70a3a4d7c2aa4cf58a6a0c340b54cf380b63722678d0ff1bc133ae027844e99d301b40a581e50385339634384cf1e8d33867198e350522356a66ec65d231d336e186826099b301cc087476d8ca600f43b64cc980d233223b6d23f061a1db266ac67b00d21f048ac4cd1807a4604251918e999b00f432991248eff006c8ab43098612075c3bf87bc999713849c84cc98cf642da661c65324d50c263298308997b138c8a34cbb8e3615da440d0df0e810f1e1e38cfa8b7734e41508d368ae3012499243c79a2215c432a91b50b6e0f1c9cc45719a2234146728cbb0ae219849bb85bb11023334665872b19a12206686829919ed16ee688857119764c940058d1c8ae3339465f8ce51982330c2b8800b00ea336c2dd811102264e5c66c45bb9a0a32ec6728cc1199233c46618d4d0ae201f46a3807519b634a401781d31ece33cc65e45719a0a32ec6728cc1199233c46618d29005e35340e980590b6e16ec8dd8d510ae233544408779010d2206894888121ba351a66acce51982330c10581111a4a336c089811719b2352426580d49993083c2db85bb041a01e48788355219a15b40e34cc3853e33d265dcce51976330c6978d1e9987331c6988ccc997733946618d05264a0134024802900a232ec83e8cbf19ba015c6648d4d1a8233646a28ceb03ba044c04387810ff2110c25186ba9993015c1508ce919aa34ec69f81d9243a044c8e04cbb9986002c43f8f6f1975330e6968ccd19860a5c6634cbb9992338465d8d3d05423522670cd430542353a65dccdd09ce32ea66ecce10542337265dccbb026e284a682d1c719ca16dc1e38d05272a34d29ccc0050ead34162de85b1264a01240288d04a72f082c10880cea72b19540028ccfa36a1d5a664ccc9199a1b446674d1d90fe4e52660cd1d198233329c5c71b06d934d669a8cbea38f4e5c9c591c70cc212046868299054233dc67e91bb26ee346438f8d14a38f471c9c55397a716002c99291c699b7338414f8cda99e71a2416691b699e333cc14f8cf0a717339465f51238d1246da696d1231a59471e2408d3599ea0a7c6864d1f9a820a7c68f4d2f854234ba68ecd1d1a6a0a446944d1d85320a7c68e4d2d9a820a646964cc199860a4c660512385420a5469a4d31853a0a846604d2f999a0a6c6944d2584220834165810499cf079404f4ce59a4a33948d98cf699cb339467e828f19cd34966728cfd1a1a0a746734ce599ca07dc6978d25237646cc8914d259a5e3394692809b238e023a697c09519c934966928ce79a4e33d2672cd2719ca083c1068ced00da06fc0de835906aa33d46738d249a4f010c9924ce78b6e16ec23984870ad9339667285bd008a16c401f804119ce341626a86ba99cf120c23685b70b76)))) (q (q (ReplayFast.packedGroup 6 0x36c13854dd85fe0d9a138c271057952ce2ea94b2a9b7536476f4f6f81c23dbaa6cc0d905a2492aa11c3fd2845535e1bc8c649b270fec6c953b9a7721ea2a6ad0b10fca534e1c2840aa9a30b4417754cf879e490616b9240a99b03648d38d21882234821d9c6610765012602494cb8cb609b2918c2c32461532614f8fbc8767010c13642c187122ff215ec2c107660af2a63c78f17f9531632b86990c621c12a59d4b3213d0c3e0b4830ea97b1754a5e54c38d064e9aa60c3d90b9e05a410e54bf87ce102aa5ecf47151552eea0690b5231d471e1f691c6a9734cd49698756a96f054418154b58cae1c12a59c88d0eea3d1aa58c00f002e027aa33d4671dd152be0248047065d52b608b8d6aa4e71b1c9395437a1ee50dc06954ab801605eaa54c333009a0cc28e6c6cf1f8143de00a800b01a521860108013019d1e3e43090f724961e3c69c82d1284d1e3e87b88612496036c1ff85f721b647341b7839b0f1d41ee92583ff295210923c7c18518422a2c83d8505023a1e3c3d081e10b163092a54c2d101b147368e693f8a9030f8ca4051cd90c243dc1ff820d07be107ca5582f9239a492aa38d49500860cba87bd3f921ee0e54a388a8b17520e4ca54547187be43dc1ca82f916ba402461385e929022bfca388d3f292a0cbc3d8804303f2061411980e1184152060ba9481264d43de87b93f8a9431a5ca50929ca1ef52ac1cd907b21ed52ae6048ba906fa52a65d486971dd2309437d8eed294f195c38194a58c621a62a51c6bb1e65366614b8d98a943162c37d9288a93f196c32b8334a1ef2d7460490f7184203842828d30a93b062c0c38b96a93718dc317871ca933095412982dca92f17cc3ab5495865e199413554938caa1a64a48c62f0d6d523e0da81af004d52361f692bca8eb011c0248334a7030b8416d8bb78d1246a2430d475022221841ca931c90c3044490e83f7022251d41768bb7270221845f75381a70252326b3cd751ad20a4c6b3548d82222fbc0858c091c3a09cc5d4548b80160422a44c5f726f149060569240a0f72a2c0428ba890c30fd46048ba910c241eaa43c58b19714d562ed83e326a952163d993b98f42077a4d5c3e30416176c6f388410d7a4ee48ab49a7934e26ac01354838416424c2ed89aaa903199492c832ea8ff220c94e4665865e1994199547d8d763b5aa3dc3fb06c951e61f18179066a012411251ed85f247b29fec5e90afe4ff29e1c3310cc24f0aa3ad47527f151de03981bca8eb04441fb83df05da107aa39c5e721aa20bc27985a70aad51c60ab92f5184951be840840ca8db12b46e44e3787ea41a2719c16125e9364e2fa81b9048d364614e8f8e9ab7356c71b829b1c6536066c88d81053a364aa23d4471ada3aec14c8ee8a8d317dc84953938cfa4e4aa16c5670ead4f8638792cb8a3a060e2f481828f3f1e7c0f14f558b9e51a279fd455007e50b26c1cd831eaa4b2c6d24d839b060a6414f8f3e9a630fb46984ab3a7c22acc5e7546b8b9e0f54a34c1610439519e1498ebaa8cb06a497c4a7994f22f3c1c98ab8a8c736b47cc82911eb5360e6c182931b1d51860b0934aa8bf0fd42114ab386fa0e4c559540d87ba1332841c3dd21054ff628e8182a79f17cc3ad9342a65b1e44662c0e1279d16ee2dd8cc4976f09c41cd839526460a14997807910c22edc9968e1f281a037c0428a66a6bf01b49af53bb87ba4eea620c3dd0baa4ff25dbcbb718822a6c5b58085030e3592a2ec5f728b7436c0399068a8b3027ca2a80410449515e75c8e1f05723b62a2ac03f013d514e89f873aa8a301b40de4ccfa26a333aa27c27306fa3e1a6c6cd8d1b31513634c91350cfe1d4297ac3dd21061eb497a544b8a5216faa24d44905360a5474f54499ad20a3c6b35447a88e0a5c14a8d74a88f3b0c1508d68a88b3c7478f86cd1e3550be139942ea8870c641e7544185f60f3a905c06b241550fe14e8e9ea6e714a49b9543d80da070aa1dc791023950e696993350ea150de00781c2a86b01bc10b543385c20b6c344943180de46a2a17c37d1d7550b600a80d0a11f15fc847542b8ba212c43a04d8d9b1a0a4c6de542987ce0ddc20553bba10641dc0ab93baa84f1d6c76f542587ae1cfaa11c71b0ead4276282909c9967142c659509da57a038484e5421a7be1332a0fc5e920c1476602580ce8d1b0ff41cb82f9034a34941b3868d23b1507620086c905ba506e34692a29fbb04447ee54198d2e3b52a0bc40310c317dc43054158a0a046aa09c0df20c150461ea84cca81f1afc38692a2a81b2edc06f8b4aa81707bc86d540987d64af2a03c2ab079d50160d5845d0ae5500e2d685b909b550061c7840ea7ff095c9de53fd8e824fee85a8d0ca457068c91553ab87ae4eac20653f982224c729fbd3df2105492620180db2491427684e87b4a7eb0fbc11b53f18baa0f749f8821ca793040c9e453f38eb6469a970c6fb0b164b829aac17926a9493e06f83ef249d476669281a523b20a229f8d0b520ed4fbe9f69326a2d345a40059166a7db41a40539378a7d701e414453e98bee41d29f3d069015a4de29f2c70306654f8e0b88179004d44f689e8edaa7c30e441bc8ab2978f0e3c1bc8bc6a7bf426c20653dda0be10329edc3eb0722335c69753d9881a4f5e82f823694f30e3c1c88a78a7ab0fa41f58b6aa43b1d6c90e53d382e2) (ReplayFast.packedGroup 6 0x420c40d957cab0b17c41fa90daa29f00c432584468893194c2244ce5851e33923ddc7bb229d4e76017939cab07150c8aac67b22a956067518ebb052235b2abfd3df20a555f62bd8d36a26344c46c48db1051e3652898d13105360a547a551319ec60a447cf4f5785363d5a224d131089155ee0378288a957005ca5555798b1a1812abbc18707da3d82abac5d50bfa432c83b51b1a10646c411a44a790ee50921d7c5870df6174428e85e1261e2134427882920ca14e439f873b075e129c3e5557387fe17dc92590db033a4f22ab8c6d92adf21ac429487b8816440c3024837906e21ea1d5c34307561022ab6c50113c5534e1e994d2aad717842c08600a5f74ab438092faa93301d48855383805e4e0a35ec20b0d7942c61f690b08ca300e4328537187b24dc2677c03919dd499e14c9266947f01cc51f4d1fa932347a668c65d19a14b961eb92e4a5e70acc979484b80e6212a3cdc42d0f3522062e38880aacb0f54ab2509ba136444aab4c19f02a9559e00a800b01ad5596902821e8efb05bc3be55639b420a447c555618df62402a7dc0df29f5557e1f58d2eaabb01e4701488587d622129fac0df27e94f2e67593caaab7005400580ce9b87370c301537589a24dd2353d0f10ad90abe15786a6aab30f0c1dd8330aaaf1814aaad103081d554e00e800f01a555462598dd6aa9f053c0bd554d891a10d42258640a2b70f7c8ad554b815a0f3aaa4cd6b1daa0a6475c51ed841a47b2aa3d3e30451551669f884e9d4f0f5410f46eb8cc61baa3bec5251d4d065e3be8196aa872cfc2074f53a93e3d4a293c52727c9550632b865b066154ee2c0858717253e362e285c313453d4e135953a9b473d4c7c682911b4554fe17d82fd289554f62ed84d2aa7752543758334aa730f5c9bd5537830a3d82a9ac0b9159554ce06480269d4f0bec753534f8bca4d3c119553187d61032a33d4671d454f1e02393c6aa5f3474627552d87fa1d5a9bac65f26e953d60208336967f53d41c78379167d54ae0bb8052a95b0eec1974e219c423b9408a8dd29ab33564a56952b1bad0c762c6831caa57044c6b854ad822a045c6a94dc3a1ce08d26acce251b8604646ac519b9c3e52b47684f618bca4d3c11a4f4987d64f5a561d26f0ead0c762c0858715850c4e18e83129b5f0be48cd4d878bc218026c2ca6f06f229c26c0cd871b5e3614149829f1b0136be6c382a1052e36026c2cd8505323d026c3cd871b5e0a3c14d8d809b5f3e741488dae9b0f3d847a482951b0d54a62b390daaa4f0624742552587920efc19b5523aa463e1c7c782a11b1d548ea918da5052e366aa91c299052a3ef2a90c5810b0e3292a8fc3e304164ef685593bd079d5476840840eaa3718c43128702aa3316342c38a62aa2f0f5ca3794249a0b032c68255159a3a0f5c84c55138a122d52a88c58714e9543e2f283eb2a1b180c8738236aa170f8c1058637257e4e42a7dc3ef26f953d65a0837d16f1533e2d68154a6a317941f59350a93b0ccc37393e58cca4f92a3bc81d0c094f362c687368aa717842a9536b802a4daa9e2c63d0c661c7298dc01700160602858c5e9032a08e2384c63d0c561c227fad251262645cc26b49998732109a3bfc707260e3fd2160c2c121610d361c78fc485831e3c1fb82c107c210944cc93c505820f84088820b13320fdc1a6877f1c6145968b9928104491dfe085939f058a45148b28750869b0b041f083f7084a0444160820b13320f841fb877f26360d344cc93c51c610d369cf82c5069a443298dc3f705820f84212811105d90d761ae82c896ff4c6c1e74ab395662dfa310c3e10c414c1e37e94fa861300c4184477f85820f8494c46c38d861dfc320522f80e606fa7eec35f079d04160829476956752749e649998582469c06c85f708061a1491794ef2496266483a935d0e3a1bbc55983e3190e0e7c7e24999858248bca7784030bee436c8d3899914f20d647e24ab38416533a4ccd22f058253bc2fb80d90d7e2664201945b04162acc7e283a107c642ac4d58fdc9333520ca7a899886bf0d7c983522f822248baa84c70102d2358aa83cdd11ad6044c70f548b801a522aa82c1eb21b5540e006800b020d5406a58943ca9ff010c04f4105803a005c08254c7851e3aa23bfc77f00420412a5ec303079d4c1e0a8905885830b04858c111260d416637783028583531c82c811115fe3b7c9178b5d18420b041cc8c0921621ec4a4642c197521e3c160522fa9b20bb282cc11120b210149835059982648bc3c78bfd17522a2c0428aff16ba3084a5e9059198948be1fb85f721b6469ca7f907b29b248bc21354ff87ee17dc86d91a702220bb42138425245f0d6491754fd850a4c8c03c81f8a9ef176c0b994f6a4af0f5c1b892ad210244ba12ec39f1de1096e12d825d24ad2cd60af8b34a9f71bec63e42c185823bc2a7ccd2505964d8aa7bc0cd044d53d61eb92b2a9e70f5c3a054f18e0e3cea9e8c5b527a153be1f080f2a9db1acc60d54eb87064e647a354d587b25352a74c385081d1b0e00f801902091a4e36186930db51cd6387857d0e69535e00e8017021109c61388368a9770f74a5d46f18de214941814c87990e535c6364c87870a0dd464354e7803a003c06854e5803a0342a71c7010b9a058c962542187aa5082a70c7a729812cd60b18b34a9bf530485a92ac84e3)) (q (ReplayFast.packedGroup 6 0x17dc2df533b8bb64ceaa41c437086a520a842c3d72109563e1ed90992559558604e8202a9071a6424743318df60cc2a14c2f9072a0cca9c3c3d728510d8e17c839507e20d8a92ac81b0c0925de34b93cc86631bf44bb41f5866e07d41984fe18a1a180a185cf211dce0c2c7554fcda8925602793c6390c5610e421a86b709a53bde83292ac9cc304249254dc38b6e186a687c3f72b31341e1058d0693831d6499549b99c9e3a124d8cfe11f99269e2f6856e934717cc2b7499f87ea49524a4c5d90c3524c61ff935c912717cc2df4449807a11223afc5e507da370a2bac42b11be12c431c862b0aea270448085db0d6a268c35985071e2212047938697126115d631e862b0e0618e497a85db0d6a252435986fb1e5d10ae31c862b25ea176c35a88df085623343af8519112615d44e0850113612336315863d0e05224e21a88930d663bdc2988f2e9127009400d80130042161c4d3475f9e3a3c84360c6b32ba510ae31c862b25ea176c35a88df085626e44d8899f0d66161c78e442b8c5618cc21b843508561a642444575886a3c347798f111e2a1acc9c3442b8c7218ac97a85db0d6a170446f84f90856121404e81330aea415c42790651da618e431586b50d821acc4d1858911991b06793872b0e7515d62d58e61290510ae2ed85c10b56237c315863d086a4e34348842b290627043598ef71e3a14c43818f2e885710ac2748d76885710ac2748f1c885710ac274c6b3129110ae82b885310d6213c832884d0bc610dc21584351dee3c14687873b0daa00c4298864f0aea19cc27486c111261fbc3af86e10f954bd625888eca5bf50ec4294e618d663b5a728c3ff20d125f628088fc91bf12c431c862b11be25f42eb85d90d6a23e43598f111a2b13f447e497d896225f4ae048df896225f428888df1a0e23e246fc4b112fa144431c862b0d6a1acc46f4d078bb2570246fc8df1e6525f6105862b0c7a55843818d1491bf10e421d860d11a7184c2df48b3849a093c1dc48ab87de563a3f0c5d50fc2337a258c97d1156270446f84b111664bd44e0862b0c7a14dc3818f14916725f445589c129be22cc46f83dd0baa084c10286390c56009400d80130042144c4d385dd13721ad424b918f0d66220c4468d110eea424c84185df0a5e1f2a455c4b1115618263048d072b8a3c62455c4b11156145c78688d30426009400988ab086e10d428b848b013a05ec46f84b1003656fc46b861922c239442f681cf037e3a0a469c213004a004c4558437086a145c245809d02f6122446f84b111a656fc46b8633086e394477f81db039e3b94741808f221e3c4475f864b00d219ec2c28e611cc9234e78686131e4922ae96f88d31156268a96fc63d0c561c0c46f95bf0df63c82455d4bb1155407e17387aa92fb12c480f48df896225f446f901f8baa407c30286030b0e575a80fc3dd109e419494e89549a031b14853497d92fa56f421a860d0c26340484948df89624b7c80f88deab871dd49b6c15721054b7e45994df1381407e4dc83dd0baa009400d80130042144c96f89a692fb10d477948df8c5618f421a89c10e061bec80f48d38a224db2258c97d0962234caec95c291a7234c46f89c0ab8b184430590928963128c77c888d0eea343425886390c5610d435a8ef69df30f748c748df8c5618f438184350df63be2469d5d10af2175446f84fb2856213cae58595136238cc46948dfaba21754ae2884f10ea237caed442587be1092ae2c7a720ca13e421a95dc92fb574427c85d5086a57144be95c31382576c42787a720ca57766868cdf016a1aa426b95c6abb715e430095d78bc626c2ae1c4f926da268a4bed5c52b86213c43a88df8c5618f438195d92ba215e42ea8e3312fa165446f86010bc6234a4bed2f502ae1beca6f95d10af213e42ea8437002610d4ae595d712fa1234348873906de397c19a55cbab961802aecd5d109f2165c9b68e331199575ea6f8e331166027446f55cf886a10dcae7536d8bae4db2459c8b30f1e25f2aeac4b11ded574e37d89a2aba310dc27c84352b9f1224ae6c6330c561a62ae5c5e30bc226d2ae4c581137950ae1ee87a720ca50ac68655c78a02141c4cf55c5895e12b462055c38f4e4194841853720ed57062f790928c13185468d86090c1e424a9b6c439086a4db426a86a9016a3102adfc5310a664fc2adec4351df94ebe01f93ae9fc33f842a88e9486930d3c1a440f58c4a03d2addc16302be2baa571cbbd15c6058453655b980ae045c04455b780b200bc0e8829b01153dd605181131ee94e2602c93889d0317c430d44b38c9612ca727ce4f1d0215347844e4f8a96152474645358a6a393c2988e588a6b14d42998ef8ab6b3b5414e8ecaab67207430055b1807a111aad7c3dd2132337a673c06d19cd56b61598cf2ab57018c2718f72896700dc25955a98676150c67455a780ba00b40eb808aa32f01348cb55a580b2074491d421580620852ad1c7fb08ad485e02692168c8b19148dc55a1a26e4552acfc12322cd56760a581e9038500ae0158119011112ce2598444ab371eb4a06428d86aa0a32accc17b26620602acbc5070d662202acac3e10449564e20e82eaab23359c14f82991d3d4ee60b093b91ea9563e28680df2b1556361f585e52221562e2f285c72a192b0e1fc8ac2ab130384281950eab0f0de4a5f557d82c2) (q (ReplayFast.packedGroup 6 0x3cb414f82991d6e3b7c1458ec8915f04440948437086a3cdc77e8f0b1afe19cc0188ccb228e3c642758e3102563b7a44fc0d90c7b00943ad46398aa23b3a274c085023907d61f881f489630e5481144399d8e3cd415c8e2e862b223440e9578804b12c401288ec83eb0e5485c402583ea424c18a84390bb657944ae802500360084a3485f31182041c2cc81bf137a242a21cc3152126146421c4315862a082c0fa84390c7218cc31580250036004c010813305ce04c41358699056248b4aca817f12563604209831e862b424c4ae8315113e4c34274862b0c7a1c0c31c86b703ea230479788e70f560cc218ac89f261a0f841058439025218e4012863d00420fd421595fb0bee4a8c92582b122364bd41e783592b2a0c54181489f83ea04a444f83f5085617dc95190db238a22ba44fd09312ba171c21c84f911b62134427905d20ca227c4858955253a0ea495e894c91b7180c46d85e51241239e2e38025003606f44d1893b2aee242a466cfbf1eae369a457c6330c56006c009809f2905221e6c68291053e3ec2361c8871a2a0a3c6c846218b0e57220fac43903ea2334319862b0d32004c135885f090645d449541f583ea218436186330252006c01083992352188420e810705bd218609492a30bee5702361c6330c561a64009826b03ea04a431c8025003618f401082ed245a57a4361912728ae24b23a8d0bf0b024aba360c6fd2ae907d60fa86c1083a106c21c81332ba624aa360c01b004a004c01081f505ce48b421c8131026618ac135812907ee1d54a2685ab0d82430447346c1804a18f46c08cc107320e6c1818fda8c4304a41fb87552bce15d61fb875083eb10e4289809d0aea13a4849895d0b8e18ac009826b087213e431e95cd271a15e42fe8703109e07d483286c08aeb424c4ae85e30bc224746a189b483eb0f7c68381f48873188421a843708720274ae6848c887315d431c862b087210d449288608c4315d4849895d0c4223f445788a691fb424c4ae8621096225f2310c8fd0aea3e9c25181290c5610dc00984351de63bfc78986211b921fbc89491eb1c4a048c7684fa7886a182426b46b98b1a18022a3c3e10a8d18861358ea88aeb573431c862b0d7215d431e84e90c4240b47d3870320613e9e3968ffd083a3f52310c6390c561ae43104db59b6a0a447d34575a12615d297ac01300420494069509382523c0a7edc413082e0b9cafa4f27aac63aa2728c5cd0a3a058c97d48339066423a68acf8705263ef2683c3c3215d15161ef854491f303fc728474b895e12b46ed412989621d2c4ae8129114e1d2c4ae812909f223e44be88af887210d445748f98e962574ae381288e9704a427c8d070e9612c468a88f88e97175c7934575ab8e2572094c12925e9136e1f59072825304a426d86090c5610e431e84350aea176c26995e50e9a12043818f3d1e5a1c7c79d457589d23cca26dc6090aea04a43a584db0c221d6a26dd0931a2213a410584da8c1318e431586b68aeb15d4304462189d240ca26dc013087210d401084d309b6144c06745758c7218ac21c84350aea1884492c6b72a79188631089250c7218cc17386ca924b15d4319862b07ee1a6431e870321b21d147ed46218aea04a4009802101a60f84319862b086e10d434c88fd091a07cc1124575841618842ba90928d830cc489646218c7218cc3658d0707c2082c1fb8129004a18f42f9874b0c420b9c1638519079e16646f39275060518863a586208d6b18e431586b50c7a1c0c79986c11e75239e25888e691fb18cc31584370036004c21a89248c1312c447e81290c1204a42bc86bf0b8e178c2fe885310d6429c47346098c1225729bbcef32aa23c42685d5710c09249634c937691b7161c30248618c7218ac21a88610d6e135a457c5db2bb910ae1f0841e825304a4ae785130c7218cc36588db05a2492c46f895d085617cc3a58f251c62160445789b501c2249246dc12908561d2c76f442babca4bd2094c1291a163c943a5842b212504a631995cf0c56520c46f851912ba10dc012801b087657f409488db249617cc2b6856f0e3606f2448cebf0cf601a444855fd813a1462afdc0ff249557e61eb918eabef0f5c882505faabe417c9bd55f58c72008415883cea97b0ac4a5e558d83123a0a453c5010a1a229aa93c5c907aa5632965c5c707ae5632480c915132a26441f68195259517fe2e485c3120112ae25585fe937b26f42c19526937b26d445789bd01c21624713479f9eaa05843cf55f3a8e621342fe55f1901e214a40ac8150bf957be881840a997717cc21b843b197557b627d8602997706b465d55c1a0ea5702a34c20d28d1235e2c6858711ad238e25888e2a5434a8442755eb85223aa2af4c4030bee00849bc48f5896223d2af3c5f32789268e21b843b0af2268c18e491d8bc6179448e55e58416176c84955e387fa17dc86d91a706b2109aaf0c3950845439e8739578a5e34bc439c48db8b1a160446d55df8b9e1bfc84852c5a9824b2429e5269870a1bf41eb90bf258a223c1d89268abbb032c26a530389fa4c0aaedc6390c5610e421a85db01961adc26d55d98a323c42aebc5351ca5574e319862b0036004c99482890d3209ac6c055cb8bb6032c1164545872a1512a14c3df2851571636592a2a38b009400d835923895706319863d0e3a56f6201935cab33) (ReplayFast.packedGroup 6 0x24d6008801f019e034c494825300320944a24937f28aa24f46f383811269374e12982511b9a373c1478dd2a77b1bf41798edaa6ff082c9bf4f499e92103a692cd2512514e8e0ea8d729d3f004401185db10c925ce37d89729a4b3a7c692537f87e20f848554e21abd63afa692c111002200649c48d25120e38849ce809f117a021465f93a3127a4dfc1d353a387e2105c855539d872e0e6449a893d07d60f4c20387e320ba4af44a54d258222094c008801904ae09448e595811a4a027a8e5c3fb041a04448e590aaa71b35e42708d6ea713044419d8ecb2317094c75c82511d42094c893801100320a446b58e49090e027c239847f1cfa3b4c0f88ecf1d9a01942a58e4b0ca61e6a74fc11104a6004400c825704a20dbca24809f1a4a3876088801904a2094ca2480b5003e3a7c088801904a2094ca24801f051e0a7476184851d7e04540838e1c9d3f3a7c14b8ead090a3aa4083918a9c4302d408882530032094400f94672b0212140838e20a6ff10149c481110022006404f937ea713094c1288081010a5124ac0839711794dfe1798d6aa6df13f495c503b925a492a80bc68123f1401681d90050e42405a81dc7230e5240ea9b1c6b31421274e286850113a54d2e280850715754cae170869b05b54bee27e87e0a5eb04743c9860281a3005400580d0a5db15f49f04cd799ae08d28c1c0150016460a962c2f9072e0cca939c5d301725592937c5cd0ecd48b62f889b4a45706242c18f60a38b0ffc07f823e8463061411851838be2253407d8240a237160c300510d8d323602881c31f074542b607b8012a0bf0f842ec927720be08a284ac5e11585424e38b87130c81422e2c18d36a0d7440c300505fab0a347c6a2505587ae422c20647b3a6961ecc69750318bde1d641fb8752a05b055c3d390828f47078c3d1840a9ffb57c425a4fdb8be2400c00990da9fab0fac7d3d48504693e361c883d720bd3d5e82e91149e6f0f541c892051ea93c4e2ec932a9de7173c7794f018a2e187a779c169258937c60c493fc8f6720ac3d94d91813602540134d358062016c9bf4d1f814e011c0094d15a0d2341e1dd822a9983494469384d6997b0e9c7654cbb8ca614ccad84bbb9e2e38bc08b8d7c95c7562c1d488809587170c3004873a10621cc6864a7188064252536c3d7253a42049c349bd8a3a17842aa49b58bae145430e4125824a459a4d5cdaf0e39268e34e80ab0941004e009906a932b004c5614991802655ca4c6c0132a8d262600993fe92ff004c9de497d8026547a4b7c013278d257600993e292ab004ca47494d802648aa4a0c01324e524ee00989aa925b004c9e4419b8026066a495c01324dd24960098d1e8d37004c34d492180264dba425c013109519060098640804f004c01342618ce2016c14d802f04c209f4490837f011524863238df10ef5098602d8647053600bc3e187c521fe0dac130838b0115065e02c81cb0282065c471491d80624e2248ad26710c1244608b8cbc9217013472f4901a746496a47ac5cd25f5238e01780590115237e0a581e5008233c246bc6b317e922e6020916a914f195435b48a18d0650c23f8c0ef0fe200aa430c05b27391d3e02d8cf3273a0acc08882ee8e13140c82a463387d60f542e493df043d188628691108bff0fdca4b432f87920efc197443b8026030ca9944378026031c8564331866229c41c28a6c86630e2c1c88bba825356ec5714021801e460a00dc203069607ea009c0210036004c471401b91be2574310801b114e10ec302402587aa441200dc5ff0035004e00981290b5641fc46f8709004a1d6c1988f3a825310dc46f802502521d6c3a745ff91be25742f286210fd220743198600887721643f5801b89b6006a21bc0130b2a17cc0098cbb0c42237c4ae8021003610dc21d856d0ade1c340c285ff10c22444ae783e706f213e430283ab909a21643eb87eb0755218631088df12ba218400d45ff91be25747c695e50bfd21861f58f608c43237c4ae80210c42161c490462191be257431088df12ba17942bc801b086e10ec2f9856f030a414482e884d0b8e574430146b58aa23c02319c8df0c662572304c3d325d910d61ea958680432184009401b804a237c4ae801b004217cc2fb89950b0210d4480897e886b237c0128129086a1d6c8864435804a00842f988df12ba1d1c4ca8581131a14040948f190c123c9424093be80430094010401b804a263401288df12ba006c00985010e1a1ad44ca8129254624542f28207013a10dc21a89910c661474987884d2b9a12342898989092e1f2a35ac013086e10ec2f985950ad918ae07f9362804318ac47a401b917200944508013003600844c88861122a18ac2d5907f131a041c4b7870901c21bfc716462b91be0094af2875b0d69004e009862a9173009447a401391ae009400989408c7b1434aab40138bf2004c31e88a70c0a21643f58d35259622e247ec5c72bed23b61c895552af1239e42788c18a1a1812457c3d30706102a44fc3d71bf91d562fa88f88c673e34aed85fe8c57237c4ae401391be00943ad8013025218cc31586991e6e3cb43688f1902663b7a31ec129113d004e46f88c10c7a22bc319862b00261a64135917486130a6c184474f8eaa1d3c1fe93c491b70ff43aa48c1886e10d4319862b0d32123428b863d0036004c4578d1b1afe))))) (q (q (q (ReplayFast.packedGroup 6 0x396c23e84751afa3c5c150805d2b4e1de48948f730e5a138479c8f3510c6564226ec46303310ce676e807f1e560ce4337866d1e110ce619c92511d690ce60cc83391d8e3b7423e8d7d00fe3cac26e887f1e6a191e23a91a289bb01fc795829f1cb600e40cc807500fa38bc78489110c8d0ce603f8f2b1cb6494475a8293067235f402d84dd001a002c0258ddd19de3ce432887b90f7a1f041b5827b10c248041598111021238ba677c4dd009637749288eb500fe3cac14983391afa016c0cc8cef0ef643fc12f91efa3223cc226ed2511d6a01fc7958293067235f402d819909ba377423a8f1724ce00aa677c02b0c8f11d478b44dda4a23ad403f8f2b05260ce46be805b1dba396c26e8f390ca21ee43de87c106d609ec43082b3022247ba26ec07f1e560a4c72d80390332198c22784c908c63c5c784842984122444717433988fa0662131c6d31e2d066603f8f2b1e4610a4777833900fe3cac79181991afa396c323829f04c63b1c67784dc84c701fc7958edd04c63c2403e887f1e6a11848d1c6d11e2d19b6338866d1d8e3cd403e887e885301fcac08f2a84c73c8c03f8f2b2aea01fc7958e5b1e4606646be826306733ad402892132245098e02e81d9005a191c14f8cef011506667918edd00fe3cac72d84291d6a191c2338f090e623bbc79e91a3083a1ff4400880521fe0ce43e381991d1a07ac90183a51d8e0cec149864c833300e4033854b03320cec1cf830504c5468e03f8f2b0cde011476e86871d1a392423c81271e2e56ac717442980fe10a4795423b821208ecaa544299e4655d421491238e563ce27b3c2d9224501fe76e847b00fe245623f8d7c80ff3c8c48a8e5b005a076403f84771c5e020478b8bbb11be3d9602b80870ef244a49198f671d8e468c79a407f9cb63c8c0ec802d122a38bc02b808100fe3a3403d80791e123b1c23b8f1717763d94919407f9cb63c8c0ec802d122a06140408f2323a6119403f51d39c5e015c040807d08ee3c247278ccb9e2e2eec27195a3010d2456665800b00ea3b1c48a8e5f1d69332e66591d31d69332e72d8ccb1d8e555e8e48edca3fb46bc79c4ccb91be00e41e08a3d88ee3c5a1e0cedd08fe35f414883c10222048c4308ccb1bba1dec79a90ff05a2037412f8f30922b11fc6be8291005e01cc03b8e8d1e1249c423d8f2287833b741048f2b08fe35f4148805b08ca3c241e0854322aa20143e387811aa200ac15991bf1bb90f0676e82091e5611fc6be8291005e1194784847b1e4649c474689151cb6052c02d8d19147a1de4015808b1bba0724aab83c11c06070c1fd90aa947b0824795847f1afa0a4401784651e1211ec79192711d1a1f048948a3d147e354481f80a703920acc2708ddd1e6a00d406e8f30922b0824795847f1afa0a44791805b0cb247f43bc9129207e138489a8f3484133b7448a8ddd014e048c10495918da63cc248ad5911afa046448a55919dba049c3688f3505a211f47918edd0e623bbc8f7d1ef1e79237e2328f0884fb19ec03488df0f861ff413e95a922a956063988f22aaff049c6f5c7311e7a37ac77755758e623bbaab9c7f106123774ab8cd1f1cb5558e03980771c9d555e0ec81d31cb6347c7465555815612f475e48778b8e1bf443b90be9a0f090411f85ab1a0d47de01891f6aaa3003c00581c2a6e34ab456c508ba6e2206c84555478bc617845ec553f88021d4a9eec3d727b926f62bd89bc94e317dc53852ed87da4bb2a9ec1692bbd54ce15095a499cf010467344b187e212c290bc1e7242d066e1e2819a9347130c4d14c99a8b63262a1bd36b286d26361f1898c87970f2ca9f430f87ba0c3a661c29b1985547e2f990930ea5538e3ad9118a15b467c856924aa3f70fa42cd859f09e64a3c40f83ad23f5523eaf786009eaf3d5c4264e0785fe067c70354858ba253caa41c6cd20a934d63298d349ba718ec31a8dd2a7af0f541f585e52a4e103408a93d6a8f71794733850d0eed51a61ea957ea8931404a93541587aa174c10e49518d2e1b5a474d41511d222f47198950a05b17541ea840d205a545aa0ad41528920fac1f38939254e241aa24d51512a150561c789289b8716c46e1502d8dea1f9481683349fab14547ea53ff8bae45829fec70d10f9129e2e686fb0afa129a843c5c707ae0e1484353f58b8e4f149f1d0cb2ad54f862c8861ea7bf22bc1d894e2a7930bd4a71430d861a235a9e3c5e5222d4f162e39424a5db065497653bf8bc618029cec58715854e268329332a6ff17942c692b78b8e18026e6c5851b99472e2c593b8a31716245614f5984a606140c38369127121f6205887d0e6d399e2f293f4928b1acc4a249b19c9e26c26f9c38b1ccd378e6f98d550522378a4b9c6fd12e536ae7ac8f95052236aa7c3cf511b360a447c350818c6a18b412982510d32449a835c2530032008c12b81bf28f6070a7eac5d7256d359eac88d671d860a447564dd3abf61b2c06c4dcf81c25052457d2ad210222ba6e6c5e903123f526a9c5110c2d3496288861e92cb038c71242b98572259249ad06b081d0ba6692811104a6004400c8251003e24a449a836f05d2033c6e68dcf27120a448e58d53120e4e7404f42e98222349449a836f1252004412a8019003e0cec9bf918b23960ba448383f9273a25f41d349359252004400f8dd3019e24d4765937f05e5) (ReplayFast.packedGroup 6 0x2fc6be807f1cb6443c12f8481235e3a343fa8f231e7205043cb8cf4850b3b7414280bf1afa47249d68e2f02263772142c11501e202fc6be80011df601fc72d803b1dba47247178057010e1dec867825e822b02fc14281151dde35f403f8e5b00023bec6618f6b1d690a16aab8bba822b02fc6be910f1d1a01640008efb01e201fc72d803b010e1dec8678d4f23f903c605f8d7d00fe396c0eb81cb1dde443c74640bf80023bec03f8e5b00763a9475a80f11bba555c71780a3090a3c5c2578115017e1e143f980ee81e3000477d8ea51d6a194c037910b0d0650c41fc833b00fe396c01f80f123921f241698121124a11cc04f8f09090e067c7918e8d00ce0a12078ce2f01e20ce42398f0886733a3402f80011df63a9475a86530d0650c419d807f1cb61144142828b890e3c8a142ce4f0f3503c60008efb1d4a3ad4329806f00fe396c2398f09050a07b479180f11cc90a1642b8edc81e31fbc8948edd23d6137c79a407f8d06094c68c80f10a8601fc6be848700de50c402084731e46442c1fc8e4f029607946738d4906b6009c4259069055616d41e780b30442447203fc07f05090a1e25684af1e6215c46ee407f86723a341458f17050e3bbc76e807f2b263cf2143c0011df600c410495b7050e3ce219cc0f10a861a0c03c833921c23c2219cc90b1d6a443c77783390296000477d828b1e2e00c4040825308a201743f895731bba2eec023808909161dec0f48cf0851703c434180011df612146be848108d63c8c7848e4f00ba443c777833924c240a479c4209ab6e0a6c3dd40f1841203c414584851af90a2e0008efb221e3a3412f87f5107a12048d78f231e72074c298858f0bf23b7479e841d0eb5097e0008efb090246bc79186791e7103c60008efb0412469475a8f1704be52648858cd31c5e01540788f0884bf3c5c76e807f859a3cd4367807e841308246be8eef04be3c24237846b1e46242c19c8eb52aae000477d87f71e7235f478b8bbb23e20a1e3bd90cf28da47ba12fc0011df608246be80311dde1a0c228805d04be526488593eb050e38bc746935b03a2332c24082010ae62a6453280ed1581097eaab8eef041235f419c8e2f0516097a19cc29b05090a2e1048d7d00ba3bbc0008efb09023c8c14584570ffa201486787810cf24e0c79c8f451d690a2e2758f35059a3b7212fce2f1afa01740008efb00623c5c5dd84e32b460222104c25300de010488582b30412052c673848508e6009c08880f91e2e3c240508e2f00c6138c8ee845684133a9475a8e8d090a11cc78b8f0900ce0824aab8e2e8413000477d80f189c6115c3fe90cf28da01fe8d98f30800301fc7958001122901fe12f8f09000235f403f84791e2e0a2c75a83390ffe1e2476e82091c5e018c271842900da079467388570222377405180f1045e3524875854306760f0476382932b4110a621483c11d8d10a612f80011afa11f47918e4f1d1a0ce440287c705163ad4784807f05263ddcad0872b1dde0cec79c81f1064e0e8a1e0c0011afa11e478b83c11db908261458eb5000235f423c8f171dba082476383c189be137219cc0011afa11e478b847d1e46097c784866f00fe1a1cad58e8d1c5e339c0938edc851701fc25f80011afa11f4214425f8002119c6be400180fe0004795825f050b242c75a42618e5e3ce212fc0011e56237c01780011e5611ec791808104be0a4414d8edd1d8e3bbc8e4910f1c5e11dc7468f171776074c8e98f6484bf0004795847b1e460174228802f04be3b1c1308e8d1c9e074c04587792252115caab8e2f09c628f2130c25f1d8e0004795847b1e4600bc040910f00f23bbc0ee84771e2e555c7178bbb1eca3b7212fc0011e5628f401780011e5611ec79192710cf63a344888e2f00e60f020ccc659089d000603f800119d63ce40cc8475085106660008f1704c2491c75a400183323b1c1458f09010201fc225825f1e2e098475a8285232e01d403c8eef1c5e2eec74695ab0ff60002130c1991d8e0a2c784866f053e00bc4888e2f00ea0a1212fc07f08ea13242638f231bba3cc412f8eb5053e00d40e481d30cce3a3212fc4c5099211d422581991d8e020403f804f050a465c00b8079040221940bd419980fe19c414c826103321dec3bc90ff22520ce4323847508c213242638f231e123774798868704be3a3490b8eb48c8f0ce4225826100fe191c8cb8eb48c8f3c5c19c81990ef21f0467982b304c202041048edd0da63cf4798841d09a204dc1774339853201fc6758f390e563c8c2318475248e3c2478b83391d69066602d8299010201fc0cc8eb5005e218404581c90c8e11d479181d31d1a1944333c14b009e132426288652239191e78b820917750666130819900fd098603f8eef04c23ad439684bf9e8a3ce2145c07d097d0a1676e807f009e346414282a1053e3bbc1458eb4850b0a1443f8f34850b12fc784866f01021a4403f804f1a32191c79184910e623bbc1458eb50cce37741428e8d03a61a1c3fd88e2850b094c03f804f029635341aa8285056624b47ba8e2e8ccf191c791807f099219466759122897f118478b84bf09bb1b4479a44bf88c63c8c89184611e2e1a3c03f804f1a32198c67586d31e621a6c88084bf0dd217cc87044298e563c8a19cc671005e10a20ccc667232d01fe26e8f0906723bbc0cc807f1e56)) (q (ReplayFast.packedGroup 6 0x11a479180011df6021c6be803101de01fc79580570f861f14867836b0c8a1cc42c58eef01d2022a02bc4691e4601fc79580ef010e35f43958f391dba015c717812b00ee03c40828ddd021a07240ee81d303b23bbc7468e5b064e43340a58ec719e60acc089c109001a05fa082cedd010e35f403f8f2b1bc246fcad68ec681e33b740008efb010e35f4018807f1e561dec86791210946337479884b30d9a37746f28f3480af11a4791807f1e5603bc0008efb010e35f4018872b1e72015c8c68e5b01e2448425181050ef643fc3988eef19ba3cc42598ddd1086011c9098eb4820b021c6be80ef00fe3cac0008efb00ae463472d9201247637740e481dd03a6011c77792251d1903c60438d7d01de01fc79580011df6015c8c68e5b0e563ce476e87f90f02480491d8ddd03ba074c0238eef1d1a3cf490990cd083a3ad43a78ec6811b19bc83e405980b243842b28e8c810f3b7403f8f2b010e3cc4131807f011a3caa043c07f1e56021c78b808d890604cc6f58f22810f349c75a808d1e6a137c763808700fe3cac0008efb01de218c79c872b0eda3c8c72d84711e1256ac13e8e2f024e46849cf408d80fe3cac0008efb1a4e3ad43688f17090611b47918f090e5655fc79c8e2f23d602343fe40ef80fe1a5c79540e980b6016476390cd1d1902fe03f8f2b05660b346798ec68143185479e408da19e3342043c0011df600f403f8f2b052649943fe407f80fe3b1c0468eb51dba021c6be80bf1cb6010405081f110aa38bc0008efb090a11cc78b8f0924661ff48678dc901de128c6ee812d22ed028605f8e5b011a3ad40438d7d00fe3b1c0008efb1dde0a3c0508f2308e63c24672827d1d1902fe03f8ec7011a3ad40438d7d00023bec05f8eef051e39e414540bf80fe3b1c0468eb51dba021c6be80011df602847918cbb0fde44a424284731e2e3c249199155207e38bc2a18e4f09c201ac09381eb1e6a3924a589501037e0b440068351047a4de2050c087090e35f2046c0871afa0a2c0508e5b234a0232050c0871afa02842428f16814343bc33e8f35010e35f42398f0900fe3b1c0008efb09c240fc3fe90cf050e110a046ceef1e8a0982043c07f1d8e000477d80bf010e023472d80a124a63ad2050c05b0ca60a44480408d810e02fc0508eef00fe3b1c8d28eb523c20a4400080f11df5021e05f80a11dde01fc76380011df63b74043808d234a195c75a8f39052203a2046c0011df601fc76380bf01423bbc04391a51d6a0a4404680f19e7203a62988e62811b02847778087294a0c9ca5a408780fe3b1c05f80011df60234798864b1cb6496c3f7912900b624041488eb5275a377401881d90ff21e0404381131c5e046478b846b1e124554ab1811101d2532c00692a3020d03a603f8ec700b6000477d8031017e076404381110a6602840748eee811b02fc0508eef00fe3b1c02d80011df600c404682911d6a3b748d2927d1cb60c9429981d91e72353c3fc8781010e0444074cf6d150d023605f80a11dde01fc763805b00023bec0468eb5234a396c480864f1e720c9493e408d80fe3b1c79a8675017e0284777805b00023bec0188d190ca63b744808e5b011a3c5c0748ddd1a5a38bc235869f02563c249388e8d03ce01cc17682f305660b3c20b827b079e1f1471a88032b0503a60238f710262132c176812507e64ec4069408d817e01fc763805b00023bec32989011cb63b7433a80310fe23de46ee8e2f024602349d082ec817f01fc763805b00023bec0188f23017e3ad41488edd09023c5c3f88ddd01d23cd47bc8e2f024611bc78484e123aa3322074cf2300fe3b1c05f8eb509023c5c14880011df619f400291351e62189ca36846f0fde335478440bf9e4611bc78480a11dde469472d865b00fe3b1c0008efb09023c5c89a8f3509c240fc3fe86cf219e1a647988d4f0c62447c79c40a180fe3b1c02d80011df600c468b8295017e3ad405087c30f8a433c1b5880321ba022c79181c903ae074472d8e8d029611bc3df8f091e72455481f864f0bce11148dc84970b9614b441940a180fe3b1c14a805b00023bec01880a10fde1fe4894878121ba022c0448f230392074408880f11d1a11bc78491550a8628fa050c0bf1d6a000477d80a11e1211bc791846b0cf23c5c79c927d065a396c22193ad095e3772050c0bf1d6a01fc763829500b6000477d80311a32211c6a8864d1d1a0acc19d80a1100a1e0486e95a7011602247918e5b03920444026814b02fe0c6419480e901e302042408bba81d301cc11d8104814301fc76382950c9a0cf419d8d510566211c74680bf1d6a455481f854301423cc406e8439254647ca050c5e700b6000477d80310496345c325914f088a14742e5849701421f743bd90c521ba155a050c4970bce3a3412880011df610b468b851d087e172c3ee90c50aae399472d80f1009a1d8405080e9002638ba05fc07f1d8e0a540008efb017e1dec87f8ccc81e3147c0a48d28811b000477d8dc9094601fc7638edd00b600c43f8946d1bba3cc4023808d2b3e3cd47bc8e2e817f01fc763805b00023bec1848e5b052a0dbc018808121ba56dc04580891e463a340e4814b08de3c242408f17177655cc008906b19e2150c3fe915480ff000477d807f1cb602fc6be82851d6a3b748e48e2f00ae03c41848eee81e304541428eb501e2) (q (ReplayFast.packedGroup 6 0x1e161f583d7046e41741c891888f031beca8b46758bae354a2efc5df0c9619d42f7872c8e9f23642be88d48d0f175c70546758cea145c34386a78c96187c10385ef0eb218644c785d90e9e0f7433646878c96145c343861e8ceb1a9c33a878109fa14144514781933a142c45246a78bd623444ce88a513164b5ca5d88fa8ceb081c21984310ef2261c4ce86a70cea49bc40b4779840e10b421984310ba21f2c40492d88bbf0fac1eb864b0eda177c2f5872d133a51bc8c7476d87ae192c10385ef0e5a1d863a78433086226843aec5d10d664b923a7c433086217343a5c7cb28fd1cb62eb90e88e0b1c6c2b946cd8d9a17542e888f68d9b081c21984310b521f443d687730d4e2674452940d11f51a9e2178431262e13b2343c5eb0cf31d644c54675840e10cc2178431134226bc45485d10bd6038493f87d08cdb1d644794667a52e1ea2329c6b30fc1194621684330df617348a08d1c8c97081c2bc85910b2e192c46c88d50bd2191e2e686468c97164432588290ca215e42f4864110721edcaaf86530b8219b44c785d10cce2682336c207086610c493746678a221f6a329c5e9040e1622328c579085a10cc4dd864d8df6173429c464b8b2215e4418864b0b3619042e689ba8c97164432585eb0bd226ca325c8310af2081c32089bb0c8f10b421984310df6191694b87dc8c8310cc21781890aa915061ef91528a7f14fc2ce85408c7f1d14172424784f6091a31dd0131b7a0a547d84635870a4f7a316d371159d162621884330ecd086690282188a670f74440452d8b124ab447a888d0b4620748c5451f86f20dfc1ba8a9e89bb0f5c851425f867a275c059423d847a097a265c16d0679132602394e502f5131e2f884c58516436a25fc3050dfa1c1c77644b39a7a162492a444385220a6c7d1443f825a10ee15580b2809b0134a6544398242515221bc65d0d3a0942008c0112a3d10a600890ac882b004468f43c78022460a1e0c0111b210dae008909286b700447ed4351802240ea1a0c01120bd0cf600884368673004421d40138022004a196c01113290c9e0088990861300444c642e980225532167c01112dd0ae6008895c851700444aa428780222532142c011128109f6008893a84f700444964257802224aa12ac0111241094e008884a84a3004432040278022009a032c0650681092e75c82911ad508ee1128227077608562d590da802324a4008908082631d6c7f841258bb24ce2086c127249502860508fad052236e2050c29f05263652011c2911d81007e1f18d048023028431d86350c5a094c128801105ce1b2c00f80231252049435b8215128a1b3c2898db51d51008e00f863b0c6a028400882e70d9618b409981270d6e04340118928821b094c819904b1c863ecc27382b880470284316863b0d6e04b4099894509ae007c23f823a803f18ec05080110c5a107420d8415021a1adc4948023026604b400f90aa804718b431a825304a2443200fc5bd078e13644a240198d2e3eb46dc82911ef9004649e824b117a008c125827b11d20f5c48383eb081a1f8c3f2905d20ca557c09882530022095400c801f231e09f42f59115222e08d411b818504ae036c20082e512fa1d141d38f5884af094c12b895f12d20ff49c5427d8142266c0658e9e84c7140436280ed23f6543a011c0232bf60282130c5d529d5008e31d86350d960364125875b0142004401188e924961764130424b8496098c125827b92b2241c96585011295092e050863b0c5a18fc474933d0e0a1adc4b9824b128a3cba125c0cb1faa092c99d426381421d6c6e9426182462192098c5d90bde028400880230c3a04c4432425f8e963752125c0110046165c0bf423da6ee1d2caea423b84a6094475b8f2d05263b2210ac25304a23ecc7c182911b7d05267d58f7b052236da092c25304a23ed47c282911b8104564438d8d1e9e0a647c0410d8b6242aa082c5c70e1103c6070885a81df171c95792ac81d345342df40bf9112223c3e987eb260902861798019003e02fc73080bf0142106ca6c40bf8142004400f83e1019e106c20b889b1de2377c70e892881430fdc44d82e92156346c20e893919fa0df4494408d8eb63cca045c3852109021e2d883ce80ff479435340598b2245fa02bc721000100c60a0805f0eb900ae02f80a3243100060008efb00fe3cac0438d7d0062015c78b802b0ef6433c890821509461aec798402b80fe000404380570926123478b8efb1afa00c407795b91c5e01dc015805b1d8e1a3c02c402b80fe00040438057091a124c6be808d1dde3bec79595331d1a159401880ef1e2e56e4717808b005607240eb8ddd20d655c2046c0871afa01fc0008057091a3b740748f171e561b4479a8f3d083a02343bc87c1017e0baa046c07f0002021c02b848d1e2e3b7477d8d7d006203bc044802b1776377403b8de480af021c6be80571e12017407780011df600c4046808b039201fc795866f01e21fbc89491510a86123c05085110b3103c603f8f2b010e35f40008efb0062448425180a1810e35f402b8f0900ba03bc0008efb00620234044811100fe123c0508518811b01fc79580571e1219bc0008087091e13e476e8efb1afa00c468b877b0ef2433c8948645224202348a884a30b96125c28e85e70fa23cf443586150a3204ac0988e2f1bba47ac25986d880af) (ReplayFast.packedGroup 6 0x20f60e6883d1086249c10389bf0c8a379c4bd4843907a07346f3884312f5212e1ff827b047d211e2e6864a90870734219842f234206142aa88311dee26fa41ec1cd0bce26da322c42d086610c42e687010c8920ce0628641850e468227bc641039a23742e384f68f630e1431e44f7839a2374217843309ee1c342a990c510a217842fe850111a113de2a187b1118e20cc0c281c1080613da419c1cd11ba1784219842f107a15540ca88328f63073446e85e107fa13dc3d887ff116d20f6219843110621d9c1038833a34222da27bc1cd11ba1784219842f086215543668835040e1dcc45b85f7254641a435f80db09ee2342416c0fb26b51ffe2198431040e13923fac3d70ffd190632085e1086610c42e387f509c9204e2e393e3217d1ffe2198431291e0ed427247fb8fc2247a3fcc6012be212da320c641039a26fa3fbc5b504bd1fd6216842f0fe33424681846319fd1f861fa821524711eee0e6892709f6246a3b0c1572675190632081cd086610bc3b089050f7623823b0c1cd0fc21d8449347e18b9a150c0e684330862192c2cc87e11a12178427247e1839a25ec1f181cd085e10c43c788b12342341492589b7030a26a406d84fd19ed1d862f0876115851f760e68651132d1d863b0884e8f771784561884d105e15543d8c1852341191e219842f0c8d1e5e28a91608edb175c3ed47619052193621684330c991b36219842f0d991d3e328891e82fb06548e3817d0aa9192e2168433255a1c048a046478b124932278c40306b511a61eb84fd0fa10736323851708d20734278891f0ca215f42c589230e9e1ec2278c6470bde100c92591a128b6036c07b87970f76191c47c851708d246ac39684f1013a0a1c9b2804f2ac20dbc3b6820507aa192c4b3896b0bce1d82325c3d5225e1f94832929b0c951f4636290668f2f492c06d86470bde23e428b85912b7a46ac39684f188d210bc218864b0ca234742c58883118a232c46890d50d8a13f4278464b885a10c447f89a1135e1acc97d46478c8e144427c8469085a10c43cb88a307ae174432547978c8e14444a3879708d11efe20a82288f2f0f5c2e887968f7b1bfc77946478c8e1eee2bc84690ca2254a3cbc42d0862142c325c6b325b9191e23486470f2e192c8d5840326ba22d447f858b0ca1192e23483d7039a1ec41c8840f0fca41948c7864a8f2f11a432381cd0f2e1d3a3dcc2d906d91e5e201935d0ef3254c71988be8e9f247c68e94df1c66223c48688b70fd610d4487866d85f20e5c804464788d207343bc879708d2191c4dd8d1d0ca238cc447874f0fd64a9c21a89848c8f11a432393ff0cda50443d6888f1a3a254a336c66d13411ec64708125116d1e5e23481cd0eda46ac3bcc9230cda247a3b6c90311fe19b62be86508ccf0de4a8a464b839a238433689188c8f073444b8469115219442c5857d112a56f44564469927e191c23486670c9622a43b6857d0b1622b46a188948d9b162441885548ccf199c32585170baa191c49f9585030a0814219842f135e1d64818861f27c21c342bc89bb0ab2179c36646678a2e24fc333857922c5199e37d864b0b9e10b421985391056222494d46478c96081449f8469039a225c28b87590c3e4f8448f85791246191c2f3891a8c970734484893f068223aa234c4690ef2199c3cb88f30bde1cb432589868ccf11a43bc879711e610b421985790b2e263c46485cf0ccd1e5e0e684690ef2244c2ec91ab00b215e42cb924b2342264c4c788c91ca225b41f19157082a49da3bcc1cd085a10cc217875920621c343bc87db0c3e17042ec88ff0af2164447089032b0a06142ac882f0df6209c29c4789a5923d523bcd0310e1a1d640e687db0c3e175c2bc85910f1206148d0891f12321de4acd882c8f1310cc21787890ef226844dd855910621e9ca064789886610bc413882d105e1eb42ac940d13491de62ea842d08661bec29c46678df6199c69e476d8baa10b4219929b0ebb1bec8a046cd8b1220c2325c42d0862142c32944698a2213e40e6842d0862192c234899d12361acc1a087e111f511a678186bf0a2213e40e6842f086211a448c83411a8a23dc06d82050baa13c440b87a70b12179c4d28d43119634f44d0446989f210b421884690ba602e425b880f11160f7497b44699e061afc3ac84f9039a1b344708f13085a10bc23a846920391b36216842f0862351406d85d10d6613c470984b48c9717bc216842f0862261c4c589130ba21acc20184b51012204c40790d50f5a222ca0688f30bb2516c92580db09e21b144b18101217e0c244b641cd8eba145c28884f9039a192c3b6899d114617ac070885b130e3c4c366476d8eba145c27c81cd0c9610b421885d10ef217ac45286b3096a204c3d6940d1e2623ea3aec1cd0c96187a320c5e9040e10cc218857f24de190233cc5eb01c23d22336c5110bb201622efc3912a7107362ef8207086610c433685d507ba19e41f5875d0f961d9c3d287e30f62420c9bd81cd04691d762f58e33135d1a9e35989a48cf31d64719898e8c8320c4320466d8bbe19b42f5867907d61e22336c7590bbe192c353875d0eda3ffc336475d840e10cc21884f90a22145c451875d0f2d1a9e3ac85ef0c961cb435384f90f2e0fac3c280e1133a1e6e2e886b320a91e5e3bc89868d4f1a9c1f5878501c21e261c89515135d)))) (q (q (ReplayFast.packedGroup 6 0x3c823dfc7f10f7e2a22406c5e315811efe50b880d07c2492c8d0850d063a166478685192186176c3df480d942e143457e84b3184520262c6838b10ed1ffe9c889aa8ff742fc63b47f987b6565a3fbc5e3171d18ce9eb86328fe3309c50b8b5b0fe22a223fac31d0b323b4a3f8c5e50b8e14343018ba7183e214c042932c8fbb22ac5f647d98b1a4df23ddc5c725424dfa3d6c2f929f11e562c586fb25124a6a224cf9d27261a6432a86570cb2196c7cf8fa11f363d0435986fd0df611223bcc6fb2581022e37e808a8ee70e14ac7474fa52a49ec2ec820b0bde3c0c81887db2aaa4c842df46f383ea557425846518bb249dc1148047098f0fec26380a7200516a62cc8f2489ef0e44a4744dda53a432c9ce44bf87d24442219c3df05f20e54aa243b78f4e41941db442f87de1404076958a876f02f41ee85d52106087c8c7814100663d720bec44d26c902f6430817d085e21840be80bd08060eda218c68b0de505f60be88610b920814219843109ca13dc43085e3131619444d740bd89ba02f425f886089bb05f405e88610b920814219843109ba139227bc5a902fa21842e48205086610c43a784e50bc2178c27b8d43136513de430817d0b9210cc21882050e9e13dc272474f8b5202f4430874f1a8612fa3a7c42f10c116a63bc817c8b131c6c0fa40bd90c217940be85c9040a10cc21883dd0b521e542c487ad111a213c83b80bd12a50ede9ae83b68de7438422f86cd80ee348a353c85520d119361ea94be8c970f540ca85e919ad191e1fe87150ead15561f595648a47148c37945398bd603b47a441cd8156009a0bec555039a26fc2e686fb02fa15f44e1858b11ba24142bc853912f610b46f388b1135224cc34b92c28a7307342aa89bf0b9a05f42be89c30b162374ade8927040e10cc21885388c8b1d6c160427d87ea17d413e899e8c8303140668026876f16341db4429880610a22aac9530b0e05f227bc5e509bb178c48d44bf8b0e247a217c581085d08fe99d80cb0bb653dc0b6823e885f161c4dd437186e21372216c1750efa4c9c19e81ab012207ea0dbc1b726c205cc0b68854876f161c46a423ba186105491c41b7834e4d749b0823b07860eec07d8229299e0cf20bec3b702fa06da13ec41521b506de0e681b71386171c216899307ee13dc49185f728b626ec32686fb0c9620ac4bc888904fa1a9c896442d8ca226ea0dbc86109ee21842aa8641113a56f48d081b9036e06c4925833d10aa171c2169595044a0f8c1d0842f11aa25d41c584be885f1944325896c885b10b42178157009e05e438386450df640842b2901a8c8b23544c1897507164b52320c5c70c821d3c4894641912e10b4218930d12321eec35984b5101a20ac326891e8aab21842aa89088b4351dc44645558b8e155485f888d103a23022aad5bd080617cc2e3842d08621554a2d850d11aa25d413e89a12af21acc7fe45558c9a20a44734553a7da430a29cd0bf11061f2c2f589b6896f14940d8817124510ede25b81cd120a0edc47085e50ffd13de2f2883c876f23ec1db81cd0a0224121dbc1cd120a181442690d52496036c1db88fa89570f5cac343b7885e10c42f184ee868714042fe417d839a10cc21784f7095624142f0817d11c217dc8d09075030a23c42aa855310720ed41db87d90e1e0d0c1be88e482fb12ac0be88f307ee081c29c81cd120a178427b84330862154c0c2819511e20e6432387cb0e1a220c85c90bf11dd154e2558539039a24142f086cc82fb12ac0e689050bc219040be88f10a720ff41f58433085e3d8430087f5030a21341b7882f0aa61c342d04641895623840e684ab120a1784219842f0862468492588fb030a036c2aa88350ee6140427745a1a1720e144774539895612de0e685c7120912ae27b88330a7212ac25b85a1127e1784219842f256e1fd4426884f105e41942a98723278912de25581cd0fba26fa255c6450b42073421684312b2a02d425588b1135219043f884b68c83073442b89be89571914aca85a10fee12ac45183af09f62292255c5a10c8212ac281899c8957178421984310ff212ac48c47f9a47216ac21784310fc20fd4834818501b633dc4ce46418bc21904aca47f78bc202d42168433085e10c445489a10a1212dc404882f0f96155410381850ff51fc627f89b68c8b05d40e686450b4210b4219842f086217843f884e48c8b211c4df44ab840e12aa320c509085a10c405a87f88b4307342e385d1135114ee0cf81a9067914e627b87f70a7217042cd85a10b8e41fc32245398a7205b40b98157085a10cc43f853b104e20bc3208175039a210c423c84712f5210e0ba816d02e6055c21789bd030a210c440c8551a0d21fe48f8855249514e64a9853910c307344ad45398bc210cc2178641264e14e44188555030a08ec423890c8a7310b421988290a721c0449b4641818e0304320890890af2034415864c8fef13dc2f481cd0fee41fc2e087ff12b51fde2f48207107a19160e689bf0c8a25ea11fc22b0776215411f8d1503461fdc143485581f603dc01348438866247c47a890c906720cc27b483d840e210a419c83d0bc221542ed8857123e379ca7b897507b621844c78833218121862e38433086213941da910490af20f46f385c70c9624da42ac855107905f6219842f02f9215610385e1108710c421985c709c9) (ReplayFast.packedGroup 6 0x2442123c5f5034e091a4a6d18b103634f24a5cf5720ad251e2448045092125162d69192920324048d349418b464e7249fcd1d171924f6a008bac92770f9c1f48c3a92734ab48659056926f0dbc20745a1a536161c2d049338c0a24b62c38b2c92570f4c84449298b92170c5914927874e3bc2480c56723410e869b483a112023bc2492c045009e07ea491c04f0301248628085071469247e2f285e313e5246e2488199091524661f594d2922b189422749138bc64dba488c5e52a19243e06f80e118a924363508907815e1282480c9070a3f147c48048e38a12238a483c51f120d242e2f28b86921317e4a71490787220e1454e49058bc61372481c7c911dd2406555838b18bd23fe37e86fb18d523ee1bf8bc091ef16b47a148f393ea34744f748f18b0e16344ea48ef85f20db2463c8c70c7523ae23d848109ad1e4e96f86048a7b1bec29e424787fe091a296c1630a59047e3028793023d044e0bf94d7022523a62d780b291cf21643f594d2918306ac46048e58b1a161c55f48e38b0e32a2470c5f507fe41a486d81b104f5237e2818509193523762ca940491b34b4c99a85fe8b4b171c2f186c50bfa55bc853452b8b0e169225ac4970a5612d2460c1a1004d169628385c50df61acc896888911162234415880f103a17f42d285a309724c4485b48bf87121a5c94348b7834205b40fe48a58b2a22923b7c3890edd229601383c12689221e2f184fb261d21fe27d8a2e86e70dcc9e4485786fa09cc34b88c882ff005c005817e90730c74a438ac68e7b0e44376d39928d5198e1c888388b530c742d444d38a06181225dc5871845102637681530a510cce42c87eb29d10bc62f180e30d8a4dba08dc4bb05e2102439e811b110e0ccc46a87070eb23cea1e5c62924690cce1f9887f07be0e6c9988333016a0f2c37a93fb20ed0f2e2eb821328ea033c00e8211055612749c885290796198c2699251066a055c84190b51149198e2eb860d0b7d0f2e354857119be0cd4ae1888c86670ccc37a919120ee22343ba908302ae0f2c30a84d724a2198c85d43cb840651c417c82fb10ad0cce1e588a5111a1dd4841815725d60cd4199925105f6215c30a84d690af07f4101806d038d0f2e2eb86a92786337c44687750796420c0ab833524a24e3c34e84d48797175c30683ca897721fc178811b081212ec2eb85f107e61d64a6c8e812816109a25dc4090e7a084c08d887f05e2285c3ac933729b2235438380d5117e37fa204c2f10236102443f8a170eb24cdc085885711aa12ea452d29b1845225e2cb872c910f1cf4178811b10fe285c78193370d7e0f749598c7329be32ba204c2f10236102443f473d95fa046c17892d710fd12ee3838e4488130fd42f88f031a4240c2178c11b10fe0bc450b8409114a3042204d2a7182223649538327081212eca6d84010bde1cb41eb840d0fca1e9c68680b50baa415435492a70c2a502c44b84d700a240b225dc213110e0f9c45b440987ae0c9c95384bb29ee2c741f383791182102225dd2a70e7a2cac646933d07ce12ea39ed2a70e7a23661f38c068e7b0f5c953873d163a463c1bc90988e7b4cf439e8bfa916f1754a1095170df632ba44bc8d5210a022c1bc8c62897722dc2e685d1195d0f2e25d83ca85e30bc408d887f1822285c44b810b10ae41c244bca170bde225c46c85d50bae4a9c201924b106a415435493ed26f202bc28884d891b32c3488988c18fca419468e8b328e7b1cf460c42f1823621fc99e870711aa0bc476d411b9182101408d48d58dfa1bec63d48c1984e235408d88c1142d235690e875b29b523065ad850d2595221e4438b1c916f022c639484b889a135a41ac3e910691feea7b83268fbb1904861411b8fba304408d8c268fef1c1c76d411b9182285c286884b10fe285c45b90c31bce02d408d85e50fed046e2e38b5b0c06213c42990650f221fec070811a909721fc50b884b0a1a22da468c7691049212e2ed90c329ee48e4062816d050e212a462d2a10e1122b62f18ca28fbb22b460888c50fba309a3d7c7af2229232e34b83890e711f7650b87dd16b5232675d92911dd1215e42b8b6901c62e3a463c2a11b31231650b83f5118a1e3c63f85f727da430c59b94df197123161fa85f727da430c460cc1f0bc62bf41ee84dd184522f67e688bd288d22fe60c80b915f91dde2f287771ccd1de634b86b30ef122b650b88ad116f146445b48bd8cb6333a45bc6bb11563c4245ad059116318c431b95c4915b143465948ab8d66306243fc87f151122a61f5879a914b0f5c5ad83eb081a1f8c82e92bd183d21fe43f83d70722103c451c7e520ca4a746114897912e2bf2403c155004d02f641f8806806302f4018402b817a00aa439c0bd10e51d9605e8764801302f4004476b817a1daa412c0bd1049217605e885c8c4702f43114807817a201a3b4c0bd0ed122761f583e916d1225607186c510cd21fe544887f1129226e90d81be8edb14443b6423d847a4dda44bd4bb1831225657e8e331845221ea5d8c8c90cf1acc28590670db20eb41d4886690ff1efc3a78c1090c3074c747485781be038462b48478b161bec421d02519ba409a41ec3e30ca120ce2ea8f468f7f20cc3df8645142d20ce4198a8890732a9c1c08a76906b0f9c61f4833942e143447687bf1821209e2f18b2e8f7f1efc61347f18e0e)) (q (ReplayFast.packedGroup 6 0x1b1442690d5122502ee2a1858d148602ec5bc41bb861605fc05e85f90be60fdc0dd820d133e03dc86d85dd1da611462b3855f1d7a17fa0ddc605109e419457188d903750c2e0bf85c5017a4da44bd95190c0a213442787ab21aa202c8328b690d7e244c06d8ed11da6120c09a80b50d66401a0bfcb6102fe06ce2c688de82ff2d842e2817f17c655dc53d417f817a05fc35d8b610b8a1794301884f20ca29ec4bd871b22322cec20d841d12d245940d98f1d11ae1c1c18541b38d7625540d98ee51e220e1c46b41b3826612048ba417f96c217142f28603109a417411780bd02fe23640d981bb9da6264c76841b3931629aa0bfc0bd16c225ec35f871b0be617142f28603109e419442690d5040e2e3c24b891309da036c228817f037606cc272851b0ada267419e8135090604e24cec71b12f602f459d896882ff446438d897b03ea26744b485ad0a4a0f84115923902fe0cf25c7c7f90f5630ba5b0cb610b8a1794301884d20ba44544724b61817a2d842e285e50c06213482e9115180655dc5424b618bca1714301884d20ba0fbc11a81850e3607d488a884f20ca2d825bcc58d14c11e663cc8a9496d342fc5b84b61a6662fda352c6a509412cee1fb8395132242e458ec68927d52b8e77c8ac8958f35ac55ace4b039639f254ecef9148d25a62e28ef912d11a9635283ce94ef178c522495da65e3b4420e895c94eb54a479248df8b0e2a5a24fc8df093d192e1f6864a94b70a4469a4a458b8a57b251ec50d14792486286892086530ca4a2145418af64252104c3f10a8100be0178208947f15fc728443980d610e251ec5e515c522e61f58cd690ff079445c4129839204a2358c3e907d62d8a2cfc58d07220fac2e38960817b1ac405e887f170e167c55d83910bca103c3f4881d273a32a24b0c3d7291d24de0598026817b1ac42cf80bd0bf221fc6268abb0b1a0e441f4912507ae1d6c8d386d327f9221e1eb85c709ef163427b487f8a0202f23ecc5c907aa523a358c507017919361bb864c8d5b057c8d845df81da1f622cfc0bd0a02141c64d42bb8d6653ca0b5c5c90b8a2c1a0a2c7eb0bbd02f605e814502d60aec1f58886857717942e3860310b21faca9c838f14d505ae05e814502d6098c43f416b817a23b40b580bd028a0fac2f285c50c06213482e8235030a171430188590fd6534c54685c50c0621643f582bb0e360ff449b90b88577180c42c87eb09562a3a0b5c0bd028a1714a8780ed0bca180c42c87eb280229ca0a2c0bd028a05ac4768a5e82d702f40a2816b05751486acb85e316c90aee4768a5682d702f42f981450a8605aca1185210d7e0cec47685c50c0621643f5884d21aa1f341f48a61092e13b425f9401075a568415d416b82d614862f188ed14c105ae2e288ed0c0621643f584ab14b502f60a2816b188631145b085e50b8a180c42690d50be62a4482e9117186e508c35f849709da163438d88510ee2214c43585430d7e2a444b080010cee2ebc1c986970e721b5436f86b10d5a02f4388416b828a14840b58c9b1702439c88a416b8be605142cf94230b8a26ac301885310d6213482e86bf147e44540b586da8b3f05144d58521147a326c5c08c81030e445407686c50ebe1ed42cf92e8947b05144d585c50c06213482e8521147a26ac2e28603109a417488b8b830d8a214c4358a3f8db61a5c5a04a3d96f2445464149ab8bc617945c14521956a2adc52e85c507de254a0a2c521028a26ac2e38c4d0bc6180c42790652a5d26ae290814511da2aec2e385e307ae12fa290c145147a29ec5f485c50bc657b4426885921aa1fac29089aa947b05141f48887150a17142f195ed10b21fac88949aba70e2f8a443c3d710f716341c8887a8f3302ec5244145981a171c2f181451886180c429886b1a022f220a2c5c7028914862fa94231b261afc51e41458bc617e43ad80d92bda1afc0a2416b8d2e2f2a0a2c84d21aa49244d540bb840a125c2f185c50b4257b4426884f0f961e9c8328d0d210642fc83b80bb028a05ac37b87990a41220634b92f2896f34748658886878b17d425b83c5018e030442a825504810f162fa84b702f2220412a8855078928f606d89aa82f30f8c0bc822491d30de4547487f91da2aea24fc87f14590f1683483c511d23452157c49f055d0da62f994230e360da2378c6f11125275e393903492bf257c20e8ed093870f742f284dc937f0fc4af049bd8a0216924ddc29f1eb526964d28ea8936f011422749b3889a12324d7ce211ae126ae2f192b8935315a444949a59f160a4c7e9430187e20c024d0c1eb03ce014c460499d8be61d142bb436985b20da24cdd0bf225a265e37d8b72932b432c999499389061204aa449918e3612c24c7c1ad0e092636522929b14e9262e59d93c71759261e2c69510930b16ac8ca49838b5a16ac2b7497b8be6508a4bcc4910916196489a49759d7e531c77249738cb246d24b7d247279525b61fa8d4326d20e8c20f496b854236824b4d0bf160106f685f8c7081a3461406894e50379259e7cc8feb05263d6a4b1c20319d6123a463d467118e0a5ca1f48c79d5a0a3c761463b8c76231c6d982991f49257e7878ee5052e3afa0e2c1c51aba35b40ed8d7292bb3b946b882951d7d256e14d8ea88a6f575c79085371de9256610790fa92ab2ecc9568baa8de31bc41e7495381da) (q (ReplayFast.packedGroup 6 0x6f405d845502f2046c2c185f90b3d1e4e042879282f34684416924b035e0cf40bc88548f33171ca79459f8eb61e6222ac45101d6082c92583e1037a0be41ca8209015a1a4ca578178837b02ec2fc85990db216342e387071e422354400884f20ca1bec0de445188aa1b64228859f17020f5c26e8b888b3f1b6422880bb08aa167c2e3922b07520fac26e8c9c8b3f167c64f44558db22d5436c8455104a219c2c180bb0bf2166428c8f0d0a1a2842433c583072a03ac1f186d9017617e499485c70b3214b477383931761209605d85f90b1a166445586bb1e39115605d86d9104a171c400884f20ca115491583a90e82204c46b482597161eec639445590262dba075c5c701761b640758c190bc22094605445388a6115446848258b1a0e4449a443385f20e5469f40eb8b8e02ec36c843301d62bdc17c839507be551440040eb8b8e02ec36c84331002213c3d380ea8867171c5958cab0b1a52cc2f18601086631ca0c1c3ed0e1e060a3d2c8250f4920fe1558026904b20bc84748018bc2446a3fcc3e9110d1e6649085190b3240aa3aac5f708064f9a388c39505591b8e92086d48dbf189c86946db831606244f645a98bf216a236cc0bb0bf21aec18e85990d663c7236ad49b25451ae683287a727751a5642a8d228bbf0e4c2ef4693851646822efc8510ee2214c4358697214e425c9e644b9855612e21bdc18b06f5155e0fa84b1004201e470194948a67062c38785568a5b0fbc91540bb817a02ec54144518bc6242a05dc5330176248447640bb81761d5405e85330a5a171447684510bbb179444345c587ce0fac5bd4533822602f4605452d82262422290c5c72aee320228dc3d515ed1426280887a822702f40898a8286f702141bd81e0822702ec08987550bea0fcc05e82b30a8617e471b89210a32284486d858d01b6181478688530ace15943c88e231dfe13a416c8890822702f45aa80bd02262844490957910a61e4460a80e109d22e82089c0bd0226140460a4113817602f45aa85e50a121634302884d20ba044a284c58d0c0a213c83285c705ce1eac85f8bf482272d5488b8c0081d7044c57b40bd81d602f4490417f87ce1e6a075c17f017b02f42fa88f9017502f605e80eb14a90aee283817f8bf21aec35995d8817b03ac05e934b0b8a1794301884f20ca0aec54040bda69617942e28603109e419454e83e1017903ae0bf80eb0a1255e4429886b0d661b7459c417f81d617942e285090c06214c435884f20ca05fc2f285c50a12180c426905d222e1acc51e80e1180505fe28485c50e3625ec35f86bb0d661b54798871f0e7503ae0bf892102fe03aa27ad3631e2112e61fc915282ff05fc28388ec82ff05fc25c8b5289db03e407e8026897317142f286b90972213c83285c5057512e625c817f0bca213482e911717fd1396a008b38897305fc48442bf86620e1c6fb417f82fe0afc05d84e52a320fcc173842b07c2082c2e285070d6613b42f184970bfa213c40584b9016a565418f82ab057203f4049813489cb05fc15f83e12a32171428386b309da178c27285fc89db14ac5c644e5909e41944cd42bf817605fc1f085c5057e1394178957689cb14ac60242bf85ce1eac35d82bf11ae3b5a15fc5e50ff105fe05d82e702fe2134427905d20ca4ccc77c8acb15e2179488b87ab15e505fe2c685070c0902f62958a86817702ec5f385c70179044e7a38bf4817b02ec54180bd017605fc15f89210bf2146427285f507ea08342768e3727da4de49b49595015a044c18f8ee506fe3002276c9210a86305450880e30bc6180c429886b109e419442690d512862bdc36286db0d2614cc83b92f509ea1a548a886ab0dee200c41244e582162e1c4b289f0857f05fc05d83ef124224443bb80ed146905fe05d8be70b8e02ec54180bd017605fc27284ed0b1a14042f1899f01b61b142d28601109a1f345e984dd075a0ea415f44ed88a216342d28b4289cb2e1c654852d1c6631bc1e28b2682ff0fbc0bf934b12a62aea0bfc3ef0bbe16349bf95771ec2213c644818520ca1c6c0bf44518a022e1a0bfc1f5266631ba05dc507017629ec359957910a621ac36e8b98817702f405d80eb0d7605fc178c58d0377161c543417f82fe0fd42fa8e3701b6436c35988671e3a1afca16417f8c0a213486a85c50eee0bc45ab40eba6c6272cabc884f20ca44b437d8a14817702f405d83e101d605fc0dd83f50bea267c07b90db078a09540d880c72b2a4004228812b0d7608f2228c0bd017605fc07583e10a3606ee2958b66817702f40bf80eb03760fd42fa90db133e03dc10685430bf202ec3cc85dd08a2163476941bb959a0f7429040eb82fe02f40dd86bb017603ac1fa85f5133e516c07b90db025646fc12a823d009e5652075d5190c0a214c43586b30db23c4479986c5026610741fb85f301d6236445e8b4481d718144279065109a43542e28543067625ec38d86bf00022cec3838b690bc6125c48984ed01d619dc22d8801107e1c4436f86e31a26139205dc0bd02fe17e405d820d07ea17d44cf936901ee436c09581271e3225742ee898708a23c3205dc8df0176181246fc84f10a641944358ae306171acc36e41bb817a06ec1f0830b0a370f144b6430b82fe546405e81bb02fe0f84359852b171a1b1468541bb82fe02f40dd80bb133e036c47285e3148a) (ReplayFast.packedGroup 6 0x1a5c1c4888311121f343b882bd0e721ccc13985790e1a3024951827123ea25e23d7c24f05ce02849868bef15fe2d7461087af213d1a8e8db86252179093e1278c1284bb067ca6e424f97fa099c12e86a30eb6193c88c8b5d07a610343f387710fc6417437082351752309c37e8697049d1a8e1f58b5c81cf039c02f83b684bb321c3ad825c898b0fec26242998b9a1b8a124c2491b163dfc14c8f4c86a70ef491e4311801e002c0e340a18d46028408691a12bf61aeca76924b17520c4493e91c922610c461a9831127d6189413446a3814212bc43d45758256492a257d1a10806083420e84172496469c06c92411fb9099e2fb88f905d509261248293053e365a124cfaf052236ea050c87b05ce1aeca7680a11752099c70d812d024e04cc2ba829708fe0924a7686bb1bda3aa47b484af183515d670d84df264625ec1248002852f15d414b829d051e3eb214bcf7d052e3d2a2bad00b1ec60a4c7cf426790f6099c93e80a10d7653b417391310d064fac8d68657005d099e050887b29da1aec1738ba9062209a4133862500160a241a9c95306a60a5c1508d9486a73eb414a8db886230c441a9829b053a36e21a9cdb1053e402a188cf631efa0a846c440a190f653b435d82e70492028493e8eae814321ec173841d04922ea420b94ed0d76028470d81270266000c88c831084932ea41248b5d18362fbc497803718410c4604e83a2814334441fb80a10622006413482670c4a189c00686cb05620d4c2ba4311a40e0d242ba86a320310286688943901420c4413482670c52189c006800f2979257678e8d7703b2395a4aac073221233624a9d00b1b620a647cf49499ca6391c0e98d5c805f3bac6bb8e871e5e00bc7574943801a4e6a49ac0990126009a497cb5d17de03b461049178246492a485c0011ca61c9472a47d583921f521e1c2931f250b3e04e81f8848301e41004155850e16b42d590db04820f0c07d8855059e0552484d47103f123461ca82f92a821a648d6867f096121d643a873691930bac09c48739f7a49f47a8481f883a2322405c18706fe472a3eac58510711f3ea9e87d5061d191e92e86468f6f4f7411b46e18bd217ac65b464f870a49aa1d6c3911b990db68eb836c854f0f0c1e482fd26550a9624b8c5884ef125c32442758f3a07e211cc39710e5051e0b98226806f1b1427e84970d66174410385eb07de4dbc9478817103e0eb415282a7101641943b387b70f9e4c0c96d92cd04720af401b864f0dc2051c13a827711a123a63ad887691bf174484648918122009a443c2f9290121eea7686bb011921de2fb8403299921ce17c907f02ea0f8ca4e917a90cf0ff481190b9163a1d5a118c0db046207ea42ec385225d1e760b78177004d148e1b585228a9b14742be87bc849f1ce42a68732849b0934127879c8ef70e8c213476b94860654526474f87ba291a3a5c3db07ba292a37cc0a7021d14f628e853c8dc714743a546718bce347486492fe8ca3243495146498bce4d22322c3e322ae05c419e822a8c474a6c43942719b2606e413845c584ae1d5a2aec4930d02122a198c331071237da228caaf06f22ada1bdc8e9152102260448a8a868b1c1c79741df8d66528a044ca8301121aec3ac935882ff1d6481885ef1e06082c2ec927b0e9e25243ed95550ab90226540817f157a022444787eb22262a6c32289d909b657ec533417f82fe2a0a0a0c14110e505fe540817f1152077c1eb918f111e1fac889940114d5077e1eb9293231e223c3f5940114a505fe54188a902fe272c1eb918f111e1fac44687752822291c52a840f0ca20e141f18a7c82ff05fc53f40eb87d64152044d5f91571020e36c802d010617e405d87bf01d6171c400885110b21e843f580890b064e1c516837b1791022664091791785020e05d802d01d60224041924b23424dacaa88013286e5652041c5f9017600b43df86d901d630042e3880110a21e842c1808313c20dec57340838db203ac01685f901761efc600837f0b06171c40088510f42062c0f0884f20ca41dc66f86490f4e420c0ac8d0d00661dc442687d703be0dec05b8083125e1dac355870f0dee4f3431186710689077e500870f12ed02262fc80bb005a1efc07586d903be171c2c185e12aee02220efc4550b06219a044c45516f62e24387837f211e20dc985402d837a03ac36c80bb005a077c2288089080617dc8d0924b2bf6516c9b5955112fa167e37182b08113171c0444451991a327c5368cae83bf00b407586d9017617e42e3858d0b3221dc600818b1d0a07049b595510bee492c47c842910aa05442cf40898b06178422883d70b8a13da016c5c7022203ac36c80bb10ee160c04485f711f2492c8d080db030a1be41bf86d901d6160c37c85c7100221443b887a1109a20bc3eb85e103c2077c016870f068a156c9e6867b0532451c5d885010d8a51ca37ccc39191226f45e140898b8e02ec36c80eb10ee200442887710f42213c83287a7109a20bc3eb85830bc2044422a8c012aee245c56a83dd21061cfc66f870f06fe057437b86f9068a156c9e681e10cf601a414c80890ef61aac42e4877991a1634abb8b8b0bee23e46288cab0a0216945ea486796f6289c2e3934f01c23222412c70f10ed167e201820d07c256541e785218562110436a4455831606245bd44518a422e02075c0eb08a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12fe22080830aea4c342c685e50b8e1804427957707be12fa2bad30d159a38cc5b34441900e11041ef8b4d14f616342e3937f2aee213c25fcbe305f20e5469f8aee888329ec2c68b4d0bca17e42e395770c022f8c426905d08821efc69783a90bca21ea220c20b041225ec22090c288d300b42fc875b08d212fc52b8a970bca154e1eb84dc897f12fc5b383d7072229b426e951516be44642f0889c88d3311c37d8468897f0fac2ee446983662a446238baf13562b0c1c9869725e106f62808b0881f714045b240e38b8e227a028d51911e20384472402d81c606f48d0802d00a203ec6158d4318664fa4614870f030a160461785e30a02171c2fe884d105e4bfc618410d88d2223207dc4f707ea42bc07d81a3033a0e6c6a183df0d1a08349258969122e04342ba84310eaa03dc42a83cf0f3a1bac928848c837b00b402880e317c225345f240e380a2038c25f81bd00a200b407184bf151a30ac9868b011c6630c225fc80714f6007c5778e3317d506f636c8c2c81c701445f080e300a206f44e6850d097e29242d08a96837b020c1ef81bd097e17e43df8aef2afa2faa0dec27d1412143457784b317d5038e028802d17c9014602881bd01c6492c06d95bd17ee14042f185c717ea154c5fd40e3837a038c2fb840328b656f421891a1033a492c07b8287012e17dc201924b0a260e86425844d272a12320dec0512496036c1d080bb0b8e06f4551880d154e2a849a585538d8a244c2c0881487430144071897d2496036c53e930d0741038e0288a0b0aa6014401688b517e6350c9f491a1023606142f0850d15e217243018bf717e2213436285810e1e038a45ac5f70806154c028802d041a41d48d0819d17e60f844b483cf116a0c0a4c3c0b917e9154e0288a7d0aa601445788e3317f1154e0288a7d0bee100c02881bd0aa625f6028802d17e525de37d8b148fcf1b0c70d952288530fd42154051841a100c2fb84290fce4d7492591a128b603dc143879d012e13dc1ef839b215e245c2ba8969079e10c402886eb866a1baca95405184ca0144667848c886310c48fa92a292d3492c2fb8403257e490420892a28fcf10a43f3894d8806241617690ae90df168460e47e7885200b42fb840327de2bd43c9c3dd181e24146064429805a10a43c947558bee100c8de8755254512be2fc87f4885310a4542850105e216945344429a49603dc8d085f7041a1f9c43783df08520be41ca8209051652a443386df056110a692580f7080617dca2d91a12aa212bc2148989292921be3f38977249603dc20185f728b625a23f3c3c52496036c1d0c3a10fce14042f1894d05e216945d243a18b1a2be42f186c50a0211a443783a092ef2bd44bb85e3129a303a4bbce33194114ce28e8532927b291c54389038a1a16823c9c4b7097e1e4c3d789ca8f271e4c4e989028f27492c06d850d05e21cce3c987329207291c2d08a86902338cc51d47e79c6630723d7c9db1c6628523aad39323b51cce4c3850d0c0a213c8328adf25362e9225fc3df0bee100c106924b02264684a2d875529ae08240e140e381c651ca25bc5f9243909d672f8fcc81f70fd4857839b246e03dc07d812704e911a640e881120b617f21d0cadf0a02429a089c11304fb176c91c827d045505ae94d8ab0805b00b45f084050bf223a401683a1037a05ac55043a188d217dc0168733080a08342fc84b7097e4cec2ed91a10eb60e840a580d9234e1a1492e93730d9512fe3d78a4a896f00b45fb43a1880a17e43ad83a088d300b41bd83e915463cdc63a43ab86f21f9a1d0c40507410dee2f183d50b9212fa0b5c469154500b6399802d06f6240c25b88730d1a05ac5838b0307ce0de4ade91a1161a2c240c285e10b021c3c27d83ab0bf912de1bd808315262a5c25b8a9492070dec2e488070d1a56f448188590fd610d449e4903aad6314453b8c56900f020c53d437b86f6101427bc5f911d10dee00f837b14920f5c27b8b0d0bc2137458544f787ae171c0dc8b0307ce13dc2f18b0886f70dec18e880712050dee0dc84050bf21d6c8d3870d17d638cc2c386fb06f64c624a9d25d121a512a481c5c90c0234dc2f18c56805b1ccc20285f911d2254c05d8903005925962808b2c92a710142fc875b234e1c3400f890307ae291c1c892e115f5240e20285f90eb60fa44a9911912060c74012495387d2254c4b29515183900b692580f70bee100ca2d802d148e25a60bc82b90bee100ca2d91a12aa2262492583e32a1612bc9f24965880a0e44228495387aa17241f485e309ee06ec012492f8b02161c59949038bc2178c60f484b8a2603ec42a8339109520362f0880c8373100c6c9897b0e3606e44814873a0fe4c9c06380c102a91cce4398733141121ce399887290f713745f5487397d20414403c8590fd650045cc47e78e1e129a3e6c5010d8a1c3caf944bf8a0212fa3d7c50111d91e062c0811a8e73522c8b347338e66171c1f4878114291cce1f483d7081a1fa440e85c7020a1e0460e459f8bc20f542e483e90b024412012c5c9004912be1068e350b3e0f3a1a5c3f5041a0d2c1ac8419079e490495142e387de4b1a15ec09703e2201a138c8731ea21a4470d92792a45093e956870102d20b8a050cbfd049e0fdc17380a1261a1ebc2fb810d0aea12bc925945b1752036c5f78aff1842175436290bf0dfa) (ReplayFast.packedGroup 6 0xb344c841e39dce3b942418d6c83670bc42fc81e307c6176c9aa9157045602d43ad83e3060a05ac200841f0646082c18f87ab03763a8446781b31bd240bc12541b38f56233c1f1830502d6100420f83231d4206ec0d985338b8e23644f341b39da6215c040829f0366466a0f1c90306de11d43028575109e214483287a10aca177c299808503c606140ab8ed31da2120c5634903860a05ac2fc915b0eb523f64f38189138d215e286811e907f17842e391430c02213482e883f1672471c42b818914dd23ce7dc8d9f05423f3a467c1bb22861814426905d1672179441f88cf046e0fb45ce48cf81c22e8a42bc5e50ebe2f1407082328613176c35e8308907f27244fe911713c9206e87c91f89023066c9da48019fd626ec6d647af8b8e2b7c5d2954707ba087c40d8ac28ed7010ca7a43c987920efca54474f9a7e291a3a3c83f27011cce17c83df05920d8a257c3ff041a1ccc06c41bb895e06ec2a185a88e67469c16b86c90ffd15963d785648bf7259430244af8bf21d6c8d081bb0a860c140b583ff041a12bc925810102060b141ef897f041255422fac70d263112be0dd8543095d141e2fb8e3683770c140b595fb023606ec28380db07be044c17884750c0a213c83285df0e661eba23ac47513a5177e49e85648b3b0b64a0d93a68aeb0bc4302884f20ca1e9c4c68ba51a7a2b7a2b2c9d50e9e4a72299d1591279141e4cf81ba842f01ec21841f58556050a0ddc1bb060a57ec0b541bb83ea0c140b5811b0bf202ec470802907fe128c4e9875b1e3206ec2fa90db14ea3c9400085651e1619dc10b41f5860a05ac08d85f90eb607d223ac5010a1a08b640889e2842f120423a84831e5a3bf46bf9121233a45420fac5f507fe469c2c68a7482d712dc05e8575045a05ac01685070a6616741f7839505f20f7c2a1831d0b8e3d840c2836303ea5274a5582168b3b1d1c1d745338a0e0f7c2a185f9261a171c1d78599063a16a446886bb07de3d840c281f50e8a5112283c39505f20f7c2f08543063a177c426884f20ba20a452a83ef249e08d42e389d5030a14f40fa8157293905ae299822d0aea0f7c05e84b7005a16741d783ef0b8e150c18e816b1ec20654558852b15590ebe52f8507075e298a2cec22d0aea02f425b802d261a1d1c1f7816a8307471c0ca905d109a4a94ab5859d0bf6060a0b5c543063a177c2e38f61109e1dac0ca906502d51d1e98685e114860f7426e8a628a6708b405e84b7005a2954299905d109a177e2f08543063a4ada299d1c71cce273a296c3df137d08b605e8575096e00b429680830b060f7c2e38801109e20a429982f9072a34fc17c8b59159614f410585db02ae08b46d745338bc2160c2e38801109a20bc5ac853316a108b611693e50c6e0a8a2d2c20b05f21c543a3949d27a616fa2bac0bd096e00b42d2857515022a1c2bd80e28b4b15d4296c5c70a5915d652a85c7100221643f584f5a2262d4a05ec02d096e02f45ad85c71296307a05ec4f5017a16942f285071a82213c429906510d63be41858ade817b15d427a802d0b4a177c25180bd07360fdc2f9866d215e52e435d86b30a0e3c4409988bd1671177e56594bb13cd16962ba84f5094602f41cd85df0577128c15d45898d2e112227ac5750b12169425b84f50736177c33685c712960e6c57c89c31922215c5eb4777a67e213a2efc77d02ea4c9c06080c7067a230404881f889eb12dc2d2858909ea12dc2e385df138651ec4a58a3a8bbf51ec4ed44f5a0fe379c2e086bb0bf2248428c877709e916262ba85a50bbe12dc05d930d022223cc07688e50b8e0fbc7b081850b1223f4abb8a4f119e039247ec98101ca2c6a479c3ef0b8e4df44a588e491e3140447245df8bbe12da46cc9cb2aee28322efc5c728f610bc50945a58aea12dc01685df0b49230e04b88908bbf177c1cd866d16f62d0c46c942e903f105410045df9bce0fdc3369331215e177c5be8b450d2e0df4139881e916b2b2c4818b588bbf178c565887b16b116962ba84b7005a177c2e385a514c21b14280905710a621ac8538a528b4b22d4a8c8e33171a14042d28b46916b02ec9868a430b1a2b5c28085a51591177e1fb85f314aa279c286858d0c0a177c59c489d8b0e3072443c81b028121ee1ee84dc902b161c50a480787de179447e47bf8b0e2d62269c7e50fd2419440e88f309a624fa375c139256204f236cc5c90b862b62346d36328f900de07680368c47161c59140e58b920fbc2f28f6126fa180402f80e5076e213a2eed1150a024d5a2bac5f90eb60bac76f453b8a022e0a25fc49112e6122a25bc0fb17c106461f685e50b8e18047b0937d109e06443d383b7014634320c6c2f907c605d4993853b121103ee0c680fb005a2d3425b85e5097e2bbc1ee887a897f10cc5cc44b7831a03ec5f58a090a1a12dc2d08aee896f0f7c6f3852b17cd050602f8141043903ee01680fb031911a605183b681f703ec2f28be507ae21ea07dc4b708d22b345b380fb0b4111a61f181752b962d9c2958b6288831e74101443387360f7c1fb841f20fe05d4aca88870b5653f409688bc8367120476a418d97c200b423484bf088215d40d98a490b9200b452b85e508d20f7c300884f031a10cc547418d8b9200b452b85e50c02213c83287a711860fb47b0937d031a0644311457587be4c3454b852b1525)) (q (ReplayFast.packedGroup 6 0x1e72017c011005e080c0ba817702de0804014814907be06941238401020217cc02881ab235222f2080c1c7020201e413a41a591a2004433682f928ca040c3ce82ad24a24b14017951b21c2123a017c1a5005200440178de702ea4c9c87b955303f216540e3402f82920f7c1f98011215e069401482470b2a0044132817703d207fc23d84811cbe3f3416682cb235a46cc3418657270a46a40178e232ab626146ac936283ff45d4a2393c106320b349c281fe84cb07e408083111ea5091e8a18adf0b422e920d2c01105f251941fc814907be42bc081879d034907fe16485b71c45069617c83df0cca0fe4a4e93e5204648c431b8301059a16dc19641498bf24c72081c211097104068ba944700f2071c8d4800f1d6100d68e281a3033a23e42da862b01fe0ffc04b8287087e1d1a014d5fb2496004401a935f0bee0ffca8281010f3a00a40d381ff048d00a6014803526be0044080879d0bf24fcc2fb83ff2a0a040c9c2926d066a0cbc37382c282074fa40084035805200442fc803507c656f4925875b095d00d69258103002204043ce82c70bf200a49f991bb04ca06941ff822f041a1d6c69c82f305ae0c4c01a91bd0a86069c0a494630b0e2e9201ac0290bf234e400882f30eb64fcc13281a5039220044988ba50bf21d6c08d93850af642f46db903d0f5e00d47bd42c780220994163924a85d3035405942c78202040c22041a585f206941cb94651a46080c080879c84cb00449f485f900524fcc008924b020604043ce85f707fe502c1328335065e1b9c2ca82c38e3a0bcca0e42658bf200a49f985f707fe09949c28ccf0bf200a4132811b0bc20044925859d0bee0ffca0585790eb618ec2e38b9f0c022e949d4884e84cb00442fc802927e6091c3898265050a34e20cbc32b063505266db8e9d1cde3dec0a4819685030aac3ce42478efa091a0a4cfe3059605220ffc595013607fa125c96b1fa5086e2c38c0e80530ffc008839b215e1eb400893091a860ffc08d83df073642bc10682b30bee0c9c92591a101b60b4416282cb030a085c951870d0ffe4e14a4d867f0cd61adc01490d328f100a601485e100220e6c0e485f90436248428c85c71dca3c4475f936310da4bd210dc00f001a00441cd824b04362b7c1e088bc849713e404d89b28437172400881770bc2180c426884f07ba20bc832873f19b61bd419a8ba5008622f20ddc0011d06154477f41b387f20a04477408d8bc62d5a030d057171900460dd80110106171c030956b10b21fac52a808d09b62a02046c0110106171c0dd80612ad6213482e8a55238e29fc1ca808d07c6082c17c80bb060a05ac2fc8daf055623440d98599293a25bc15c92f91a9201ec247408d8022020c35d85f915061acc04680110106171c0dd80612ad6213c52a884d20ba471c53f82f907be0e543a74061810602ec544401180c2086c008851311e23c6210dc24b00c200442898f1902220c140b582b31e4a086c0968127090e11c46ef8e311e5a477c785421b80c20044182816b049616a417385131e3244642d48d7f074a086c77881d10a021142125c0611dbd086e7928e8f0ace1584a9f40f9855603e424e80c30165078e2898935027604f407e833880c30184182816b002217e43ad82e70022239428985011da10186008830502d601842fc875b05ce1fd20f0c401050a0b1c9c841b385f20f7c2ab406180220c140b585f90eb60b9c289806108960784348865b0cae195426b80b50366121c76941b3860a05ac00882e722b60dbc02887ab07be007c2e38401027606cc9d385ff276a1c34a92815710ea1e9c10d8adf15f214044d741e180c2112c0dd8011003e0c140b585f90eb60b9c8ad87ab00a2144c313862906de171c20081e10bfe4ed412580db05a6078c04081211982449c5d28adf16724df41d483ed0f3e29ba0f1c2e90ac6124a0f0c0610376004400f830502d617e43ad82e722b61eac289836f07be17cc200874503c606cc04c80931a66078407c924112fd07860498099010217e43ad82e70b8e04e47698747016a11c42928577030a0b0c2f28f610c020ea41f6884f10a21e9c3d0821f03c22932161c5f90eb62ce44af82c31a1a0bc62808af885871ea43d081e114a906ce09d813d01f203f492080c91a6625fa030c30502d617e43ad805100220b9c3d5915b07be007c2e385f3080206ec66780610bfe1b1c14282fd0a460c9428981e303662b7c59c85e50c021ae4427424b827650c416f41e385b20b54a19813a8367449c936954880c310043a287131021014636487170bfd00ee8a2922e8023128c0dd830502d60acc20081b303c616a48e185f3273e0b1c16686c70ea638c4764801100c2190c2258efd00760144792403b8a86346c2b185671e163a3c8aa867b0ffa201486787c71b92111413f8eb700760cfc18983291cd1078e76f81b385e217e40dd81b3060a05ac20082f307be10740f1820b0bb6455c1158309016a092c2cc811b1dce0b0c17c88d10e661bcc8a4806d00f61c5438c85a5097a0ba2161c5f90b3202d40e0883f1d0a0b0c42b88fc85870a6c1508eab275a3c6a125c2f303c606ec182816b0be6092c467853304160c140b5840110ae020404288bd13a60b0c1949175083e1204773829b1d55107e4ad8ee483c711d43028575109e41942b285df010a0e4c0f1424b92f6) (q (ReplayFast.packedGroup 6 0x316c1bd8ca482eb06442e48183249646840c280db2bf600b4ade93e903fe05d462341ffabf6167c5f54191830657ec01695bd10262cca0c1d5fb005a537c92580db2bf600b4ade8191030507d62f08a2d03d228ba0d2c02d03ea4fa42c085e103fe069464841ff89f61b020fad3e9195e322c2c081a483d315ec27d84970bfa213486a882f09e6503c66d41e38a0228820dec1bd0bc200a40778af083c30dd439a41bd8a1a55b201ac581037a4fa401a802d034a30120ded1a1249603dc1438097033a4fa401a802d02d2161c1fa85f728b60ce4925802d041a00a438092ad11ea22242d1882b01de14fc27c843d027a135c1e5869f0d460c0c90680d8834b0dd4412419586ea4b8a0c8c16f15f22bf495686c50a0215ec0864035806a471407f82e70346067419c8134830705bc58581bd161a15ec077417582ea17844564175aa4230440ba8ca10f9a32120bac1752a7a20ac4288343190505d617a83750f9d05be2f0882682930c44ab390f501ad04060bb809b040503ee07c81e2817b14342808a1280872d642958b5480530c1401480bd0bc2150c01680fb020254ec2e3860110b21fac27a8305005200b40218101159600440a48433167105261828029005a004402181011596379c15d8b5482030c1401480bd0b8e16040808149060a00a407d83ef008602f42f080110c023d84427819520ca05bc0c681a517fd05be57d8d1d15e904061828029017a150c2e38781060a004401480fb017a0524080839705f2010ca7d89db141e3d7c37a93f482930c1401480bd0b02052418280110b8e00a407d83ef008602f42f086011ec2213c0c2882903d2055c0ba853d15f5052618285c7005202f40a485430f0105261828011073600a407d83ef008602f49be94fb1ec203b44ed819502ea07841238a28820306442e181831809010e1828029017a150c01680432a76084c2f0810080870c1401480fb07de172405e854302de4df40768043100e3032021c213060a00a405e854302de010c42787a701f60fbc2e48f61030a0524008936d03d30e6c1674149842607a41828029005a05220f4c305005202f407d85c90426150c0b7804329f607d4427419187de150c0b794fb1ec2065450641418d2e2b22071c7a720ba081c11b824d0281017e50785c71fc100be67d83468053004402f802f031a064420280e30052550c00887e9103a07a42ca842c83d3171ca9d8d8716b5078610181f90af254da071c01100be0f8c10585f90802038c2bc81e9080a1d6c017907f085a08e42d5875326864e140f08ede83d3038c2bc805f002200bc984842d2a41038e0718190834b347460241918022017c0ba83e3005e4c2499d8c0f0a56302a0c6c397031905be2c084ba811b50045a1405f8052017c5ac8029011a00a443d8aca80bf17940b7801100be276c57d93090aa62bd202fc16f0b8e064402f83eb07ba17941828011039222744e1894f27ba415c8288887046d017e1f583dd0bca081c30093511ec2213c02f87a7116611a410f419182de00440c888152612086a0c8c3dd0bca05bc2e380110c02213c3d39065043a1cfc0ab86f503224c240f441919132283c0c89429141904062e38601219604020b7c111005d05265ac811f95960f7404684dc80a3161c57d40439a6e150457d402f805e205408f402f823e0524021802f0b8e01441f681a5113901462c38c04805f0044028802e808705242e3811f008607fc0b783ed04e907fea90866d002105260ff811f805e047c0a480111bce1aec9b18f1d090624847884149823e171c0a485e50c02213c4ed81f5a0ca4a6c50a41498052279c08fc02f03ea047c00881750102565405a8856823f047c2f285c70c02213c832884d20ba004401781f5048e010c0a48c0c848f05d41f182f9072e51c2028c39b07be01420fac11f0bca171c300884f20ca010c01781e903ea171c2f28601109a4174a468af90a1a21ba0fac01107360f7c2f285c70c02213c832801100a2301494d8af283d3303c94d8af4823f010c017808103d200440ba802916a6379caca80b52a26047a0f4c0291169014617c805128e104065ac929b1595010e02188150201010e0f481010086171c1f581a500224b2c6f388e283d307fc080c0e30022010c0ba83e3080a00bc01481e9080a04020f4c36f167e0be4a3840438086205402183d703d20fac319840d0fc64174a04892c83d307fc021c3d70086171c6fe802913ca0e3c20787e9123e56ca021c0e3080a00a4021811b002207a43368b3e808717840718405005e00a42e38601109e216483287eb081e0dbc59f8799278a1aa437a850d00220be4a3280810052047c97a80b501b6040c0fa879d066a010c9288027280655a2081d53516a900be008802f072e0e6c1b78029020615e4123817520fe379c0fd85c1030a1efc132816f093e1d7a132c5e507ae22e2123c24702060044017839707360dbc2e3826502de0fb45078275834a3032132c5c70bca15e41eb953911721f940c287a703f6055c82989db2b1224b2123c10303ff00a43df410383fe0044017839707360dbc08141ff802200bc1cd836f005204045a941e9805204020d2c50301c224420b7c5871909040e2e385e50c022134427905d20ca040c6068a0f0293437ca4683a9253a3212081c5e507d62582080c4d3081d014617c94650206) (ReplayFast.packedGroup 6 0x440ff8025002203bc2f280831026565c1e881830e9507fe4098aa0830714ac55240ef804a03bc04180bb075e2992077d5fb004a020c05d81f91512020c0c180bb101a03bc2bd8a8681df03bc54341f9817a00b452c40e381c61f920fad0652bf107be1ec824e83d30fe49a341e387be23420dec5cd0a79069e2e7946082270f8408941a587a621720c1d34b011105d61f0932882d70f8413e411f8bca1b8205fc4b7186902f6182816a81070724041405187a602fa021c3c120da009a01ad0051e610096014802517f2171c85f888d103a415c60e40258b0e009401a85e5008602f40774043806a179401280291416060c26e884d109e0ea482e9065257a069a012c04300a2161c012930d07c21bfc956852b111222fc5d040518086009498683e1005214ac5fa4043806a010ca6f80350bca014417880ee80871794014887b15e100d601a8029169e009408f83e1034a279c28687bf02ea010a0d2c025006a047c1f0930d0085047e01a811e834753dc86180c5114905d607785db0b4605d41144195903e080a0a1c16903290186899875080bf14045b84025804a00a40a14025804a421c01483d70bca13745fc4025804a00d40148b55169e4ccc446881d00c1009601281a3006a2d4c2f2802917e6265402f41a3806a068c0d281bd03c50696014884d10b241743f581e307d650240d241e380522d3c3df87b0837b17940de87e320ba50249ce8c1c837b179448c8182834f2fdc9568c1c834b534c5fb41a3804a00d44f38a150bca0fac0d188151585068e01488e71415056e249855d0d31009601480250287171c5f98c0d1272303a012c0251a0a0efc1e8933b02da53dc065815b0bca0fac2e3814301b64f620a1c14309f244420adc0252676055c01a80290b8e49a45a741438286224409b4025804a1e4c0128af4805706040fc4025804a056c015418380524e745fc41658a022fda0adc3eb0bca036c3db402b8056056c2f2802501b6216a0adc03500522b3c2e381bc804b00a40ad80250b922fcc6069057109e1e9c0f4402582b600d401289df15a62c8407082f31c3d056e0128165005600a40ad402b8b9200aa0b2c02902ca17944ed8af112562be20b2c0351595056e31983eb20e651243f28a3b29c228820a6c9950c05018653b8b56805700d40f188590fd600d42724025804a303c2c38025181e00944948029006a05342f28601109e1e9c0d18af5004b00940308183034a07841ea85c907d61794a2484db0fc61f94a93946920ba1e9c27c816502b6414411b821f016a232408882b3135a00aa0d2c1a50052161ca248c74834b0f542e483eb0bca1f647b0860106de061442787a7244608720c1c06100a2069a030c183006a069436c81bd0666078403041e3a0ae2d5a0d2c0290b0e2dca0c1c035030600d436c81bd066606920dec035037a2b5a0c1c6d900522dc40c19056834753045f940258af200944948029006a05342f28601109e1e9c0d181e303d3530460741e380522fca0d1c02515e905364948b6d029a1e9c42789ab0a7617f2012c579004a068c1f585e5034e0e143ec41a787d6227c2e190730fd220742fd41a3834600920d2c6010bc607845c641a3806a15e40d183331a6e07842ca8b92834700d456c83330a82165456d40258af2068c1f585e5004a086a0d1c03500522dcc0c185410b2a2dd20c1c8590fd6103c1c78b3c829b2b4ca608b84828f14340f14035829a00d4ade8147023617842fc81830b8e24843a8414d829a00a45fc4147806a46840ce924b10aa05cc20185f728b60cf4aca814709ed05362fc803503064fa4ade81a312d207a408d91a1030a492c06d84030bee083401493ed034a0f84aca83cf029a0d7c45841a5834e06920f4c5f9034600d48d0819d249621540b984030bee516c19e959511d1069e2bd85e1005a170c0d38c0d07ae24ec88241a78af6178428180ee834b178401685c303ea28240d281e924ae28a20d2d257144d068e2e185f9006a060c8d08185249656f401495fb064e046c0b985e10af61c1c0d183e10d76146449091650bfa3aa4426882f19b61c3495182d1085207bc7359025061a409a0d1c5f927e61c3466d90c510a215020c1d1a1033a100c2fb945b2b7a083411f85db0ff64f4432085bf21824c7c9f9417582ae23d20a3c8f9238a03fc2d585b50346067419e825f028e009a01ac175006a00a40c18c0f17f2350c409811a830705d401a8183034a172460e870910b21faca008ba4834b05d40148b15070a103c9c487e4830700a42e38a23037a28ea0bac1a502ea069c0f08182834f05d40d3802d03c353043d3884f0b0e08e20d3c175034a069c01a924b0b8607840ff94c10f4e213c384889d047325043de41ff87aa170c0148bf70bc6161c310863d07ce0dbc1b48bf083c30f540d381e129821ea43d387d30fca0e1420583b1061d07862e180291442178c2c3860110b21facac381ff143d05d60d28d4300520784587803513be170c31186ff02e9078601a85c303c2086c2868385081e1fa440e87091265086e0148af083ff103c1b7836883c300a44ee89e3037b0ccc82b41a5806a069408d87770a81069601a892f037a046a0c8c6ff03c1060e0148d4317e505d6590870910a21dc44658b9e806b56f40c1819102ea308cade95fb006a06920bad5fb0322060cade8175196a)))) (q (q (ReplayFast.packedGroup 6 0x6b41cf885e81a7018402f811b0b2608ec0fd820102e6034c93b83bf04720e7a14cd507054908e638d823926a624da069c05f023601842c9820103f605cc11080d301520a641cf42a58e0e1aec8a593631fdd0a66105805f023601842c985ed0bb2186c0fd82750e0e08041a4818305e6360c1238f291fe61c947ef427d93ae1c9c8078729208909de37a88450e4e40dc397901084eb1d2438d8b7e84cb00445fe958f1849098e6cd8fbb023237d212fc01116b9093e008864f18da0e245e742478df61bf45de423b82da06840fd42398e362372030c23927f2004451286fd00be046ca718a2b1466018451c85d106e108e69fc8011144a28745198a4107d21dca113c0110efd087e00882c080bf004402f933d0f1e037e0088a1880bf037c0bf821f00be089a0fcc5971a49017e02f87fb03f208e45a785e901e22fda11cc1f91415089e0fc8bf2843f037c2cb81f911ae1aec78e857d17f107e60fc817f01bd07e638393bc82cb17a4103829881bf0784008930700220f6c5d48c250afa1dbc94e406180221d6c16087fb13ee0fac06f402d8eb600b202fc06100be059499e8be082cb017c0bf805f0a86059402f933d00c207e410f83d7017a2d3a05fc57d017e347210fc05f267a01845f941f980be4cf403089eb05de1c1c8a5810b043e38ea0dec57d017f44fc0de405f8022018402f80bf029a287202fc06100be100c0fc890503c107e602f924b03f2379c39c932683f3004402f806127d231946438c6d0e1e129c63e414d80221e3a02fc011184a01840a6816f00be06420f0c01117f906460088c1282df0fa49d5414d829a00443c789f725da28aa0a6c01118ca4bb45bb41138d66305a082c3bb274901862a1806102ca00445f7810507d20532082c01100c20c1410593e92342100c0ce810527f2044c1f0816f12d253b435d83cf20b21c3c798416f8022323c44a8c94820b00449f48a3314561c3c0898375020a4d045204165a3420674201924b0bb217c41059379015e16fc98f88b10a5101860c8816f02ca17bc030889703c22d9c5c68895171107862e687731a3a0ed41f486b1110609dc5b2419182de01841f585e907b61dcca098bea82df05bc03089e907d21dcc4fa416f80c20fac0b285ef0bb20f6c2cb88971c1613e43b98a1b14761f4451b4165802201849ea814d802210143ad82c101bf0e14ac78a4080c301840bf8be500c205fc5a9806102fe037a0a3c6b31815037e0a380df060a23fc38382ef259d051e030817f141d0186008806118962dac10385e918ba147495685cd02ca220c3e581572472176c1528c5280c3004437e8061028e2e54956857d11121dc44658b4a828f0044160875b01be05340a385db2472055c61281658a3a15f447a414d80220b0402f875a828f0044182875b0e0e0f8437e94ed020a1aec44188891c82417441593a522d242c42e09595192e055c848410d8afa06f2082c011217e4ab42e88cb080c3004437e8a41255a15f40308888817b17a4a0940618ee2232c503405f85da151a016c011058228ca014c3bb21b500460148010804b2e0456994bb13dd00460168011017a0094afd8b4e804b0044030802522fa053402f83eb0a122fda05ec0250022017c0a6814711d9017e008806117e500b60088105004a02f4016810d03f2017c476410d802212dc0828025017a04342f287f8821b00941318aa2820b004425b802d00c2009405e8b6d153e16342ee8c6881cb1c3c97f88370321020e2a784ee8023004403085f910121c349f985c700221634999888d103a18042f1838b111e1fac3dd8061081e2e0a008c0830022171c12780e50ec249a2072c02500c22a02041d333111e1faca749333111a2074012806113a2041455b4061805201840b28083004a0044030814d00524c3411c406181060044030930d2bf60094072810d0a0252cc163410d8a02293c0f08abe81cb099404180612bf60432041c227005203940b780830226051c11ccaf109662fe2113c0e502de089c2868029169e2fdc9bf80e110a61e442748b9a844f00a4505416f804a05360148a7c8227492c2ed823b23410396089827d01c9044e0a680251026046c08985c7044e009484f888d103a415c54240e5829a0aec072414d84ea0394286810d821a179411c410d8b8e0532072c0251395018612381c9010602f4156930d00c200b425b80e5159e10bc58940e58b8e04442c6810d16e225c4072410d929626f459e406184be01841238083055a4c3416191a12496036c08681b110121c3495186a3109504365868b2f02de163499985010d8a0432161c25f048e020c156930d05860b1e3dd8ad685871404132425fa966091a030c2ad048e020c98685c72116160c2f085f904be0182156c247055a00b413e82ad048e00b415dc0831026046c0b594b313b50ab615684b7048e072405e85c714162d3c2c694fa855b091c13ac27504fb143413242758b8e1634999888d103a4dfc9df89f284cb0c54999425fa6661bf43b74247848e00b401280290bf2097c08985990e0e0c7437e8f2084bf091c016824f804a291ca6f8a86848f08e41238025085e2a12123c02514f508e60128a54844f171c4e288c5149d087e07680df1441086e03681be83ff0f4c1c0912e830745cc940822681df0c4449240bb94e214a2008c025010602ec5448083004a) (ReplayFast.packedGroup 6 0x96c4ed85ef136a077c57b425b8bd203c612d8af501e22be213dc7e320ba502457c425b8482291c192825b15ee4cdc35d8af10d661bf4383904c84b7090452381f906490906120825b0b162bea12dc25b15ea0c943ac8f248483096c57a832520621c343ac859115fa2bec2f48189211e20c4832929d0752090212dc39107d6545457d42598bd62be2120c3251be24bb43868d3b15e507be77694c51dd1068e37e86fb17f103fea1882412351034e21682e704b209ec19680ff085e07bc0f083db04b6017c19f80d302361c0444487710d2e232c4348579068622dc0d1425b864a0784a6f833e83df053413d40ff84b207bc1738341010a072410f841b07261a5c7518d6d1dd20534a2c80ff1bde01c4242847f03c23aec771897504b63b821a0c14d03c252cc192425d841e381c1ae825c85730df41a4427b857210b212cc2e7083a087c06f41ef84f60ae410f841b22ca4a2c1968e1b250249f412c832503c20cfc0f787012a1205a41508e7085730b9c06f427b85ce090e0a680de84570834162944104f5085690f820b8c4a52420b8c6b317cd05ae3598b548257338c65f81cb19d9004e009816b0682110c35d812b078a028422287071fdd04ae095834101bd04ae009834102d6110c35d81110a3232b478840ff808200fcaca401387ea004c08d805f01fe04ac8d0936b291104ae09580ff0026046c02f924b234201cc162820b038504ae07f83f507c210a40958170836b15f41da4171845608542d5945a825706d4023812b02e20d42095c12b036b03fc009811b00be48e43f085db286d04ae009811b00be011c8b591a081ff468492580130236017c0d781b50fba02241a080ff2b2a461c09542259dd635dc0eb8e56825716640e28395048503fe0da80130236017c0d787dd01120d041f0824309060ae2009c3f507c2004c24f84a7045616ac71b90db025610a41a594ee8027492c00980ff018e030442a85210415004e1fa83e1044a08ac2d58e3721b603dc00981732aa1129e1fa834107c220b424f8225045616ac83a8e3721b603dc12982b90082028409e449f818e03043494215844a08ac8838214848716643ea84450fe1082e1fa83e10416090c1fa83e10b56256491c440b829a102a241c0ad23d911e6271841e857b07ac15e447587ae42321f6c83b07d911a638690308023004459a40a180220282044c011011111460088ab2888b00449834443802253b2220c01114f110fe0088bc6886700444ab442f80222a2a216c01117dd107e008850e8817004451943ed8022163a1dac01115890ec60088ca6875f004461343a180222b721c0c01116ed0dee0088aa886e3004463e436b802231b21b4c01114a10d260088c08868f004461043438022306a19fc01118490cf60088bde866700445df432d80222ea2195c01116950ca60088bce864b004457f431d80222c9218dc01116310c660088bdc862b0044576430f80222cc2186c01119290c260088bda860300445c842fd802231e217ac07b00da1232178c48d0c2a123a177cd7f03963972170cd7f10c23c9216bc5d920fe0182166c5910bda1cb2163c0f7042e100c0d7828b126a0e82161c19b05c10b062f481890afe37c43d987231f4d0aee94992b4852b3e446d382951f7d0abe56f80b917410ab624b925f26dd0a962ec915681cf039c11a42758bae1e5a045c07723e901460088275070a022c0288b37213e09dc4478b970fd62212028c2750116014494992a7106a53541524051870a1bf4156909f111e1fac4428b93070a05a402842ad95b60fac152c3852b1e2cca113ce4f0d6a0002045c08b012f1d6c00880a1044d022e13a808b213e220c444888f0fae20ac3f5953d034a025c9539293234206143f68c3c812f0e1484f888f0fd622145ac408b84ea022c28b91a1033a0f1c9258855012e10c494992a70533165c3aa849084fb2bec1d58af2811709f428b808a84fb1bf43168ad9111215f43b888cb1591022e2f783eb0b2e18642e0808a84ef57ec4744275802209d458b8c7f0baa09dc5ba92a72526318c41a837911aa421213bc3eb275631ea13ac01117fa2bc42ea827525264a9c3aa839f04ee1bec1d58c2917720fa41c7908484ef318463a8c31177a1b144404275969e2fe41f593aa81c70fac2ea83d5110a22e407187e28477145c705410580be046c9b0810526b9034e0088bfd255a3092030c05f023656f4069806100be046c2c985ed0bb2186c99c809b090a225c23684791c361aec3838669131e0e7c45b88a5047208863a282af06d5079e37e899681a70184069950300be046c2f6889722ce38642ec810b08021c1c1058221047606ac0d681e7218e224c2b48757273e21c476d88bd048d088603080d32a06017c08d85ed112e459c70c85930bb21c1c10582210356079c86389a90471088603080d300be046c2f688970bb24e941de859302160804110839e84e33b4c3958ed4844310044bd871b0f71034e02f811b00c2034c2f6889681a7017c08d80d3047606b41cf805f0236034c11d81ad00c2164c2f685d92672186c101817311820884179829884431c1c10582211cf602a413a86f108020bbc769931504ee091c397872104e2110c6cd42779f861ca47f9423b80c2176402f811b267211ac2c982010ae61c6c1cf423984ee09f2069c70700be046c030859301a6)) (q (ReplayFast.packedGroup 6 0xac617384270eb207be80f82b1065a1a5c37e838903dd0ac617384270eb2407c0f042ad8d662e8214ac3f906d909de3678ed884cb484430d426182c20dc20bcc0b901e100b601680e581ca06440bc84a701ca0cfc13b842f213651aa0bcc261094e0fa40bc83d701e20d24439801f04ca110c1a1837711bd05e6130817901e10996156836884c30394afd8261085e10b40c881e107d20992130d5bd052a0394afd842d032207841f48261047e10bc132c38304c909860f0819100a203c4130842e852b039422186bb014204c213dc51308850396196924b234217dc1fa80e521e21f243ab40e581ca112415880a1249603dc8d0827b035e212c49a8443052909ee07282b10142129ca27834881cb09ec15880a1234206149258419069625b41d781e106920d1c2f380e5067d09ee15880a12bc609ec3bd4449abf6112435180d888930ac405091a12bf617dc1fa83cb04161a8c98993eb254611249ca86c28893492c8d08419069625b438e42b1894e0fd42fb95fb00260ac4a0b8349057203c413983dd0d2e11241cd842f0793528419f42b187be492c07b91a12bf617dc14591ed072a0ac41e486df10cd129eafd842c840b1744afc888b101e1acc27e92db092e22343ba8205282a14bc972449f813a125628b813c89073fec24190150da64032241cffb09061b4480544838d9e3fea1b2c6a109b1095e12b8364887b0f3489a44299e3e35e40e98e88884716b42d9441b872223ea1f0c33705f20e921e2c3fd0b890dd628a868683973a1c6bb81cb1cad0dce22a818717150d761f5823083bb0774742435192920d440e581d91d090d466b981cf1ac90d066699499092108c61eb93f6843b0fac753821d016a055c1188136864b16bc3ef431791ee4ce2163d33d055b007c04442998eb2446213ec3e324ee0a949258415234109eeafd8876848346840ce924b080608341208953254509061068411263e4a12112c3c70be21764265817310aa34520fac4250ef5077e0098d452b0a4a4c10685170eb23c0c81892b5245a4f8443b81df24ba1a8c92087c90c4e526c0448127226a0824381826906b2360400382250252091c6f988d683bf4a4caf1825a81d34a4c5f581f501d2077c91686bb252605c413d80892b0a090413e829918a109f627e827c853340c42c58567207909f628b903284834a4c5f441f5a526077c91680e902e209ec04485430e8609040fa8c2e84834a4c0ef922d01d205c413d80890e86351406d80130bce14742a185cd04823c0c12d86bf0a5a0ab41028b0084b73c0c8f49030848330b40facf03206214b48f441df8eb203a6074929303be07d462341df81d209ec0ef41f581d209049498c5b0b0a0e4462a827d189e13f42f3924b01ee036c8d082170ba257e4359825b03ea22244458c3d0d7e1dc440781af25464b6c386843d0e6e1a4428b8935091909f607482412526316c62a91a1030a492c06d85f10806516c28a82750af20b1c1eb83912b3a30f499d83e70e1e2c2c32685d510fa56bc3f194830da651ca120c0e904f64a4c9b481df048230f412d8c4f0bae145402c425b87ae0f9c1bb85d10d664232120d29301d2311a0efd293152d03a6074825b04f64a4c28b81df00b216442eb85d9011238cc5848b0709fa1acc42341df84f64a4c54c839107ae52845da40e984b609ec94980e9152a28fc1208d1d0df630bc444883d1056069c58440e984b646840c280e90d7e09f2074c25b0a2e468492585f10806516c2f3854304f64a4c07485d704ea0b1c64c959d092a4cec0ef83ab1605077e1eb85cd040a1b8a074c0db0bce0224074936f03be28fc68e86fb185a222441e882b034e2c1a074c1850bce205c40c87a720ca4314a35908f0e1a4a8c92e890d01d257e458340e98be208342ec80e9235507d69b781f5102d09f6951870d0ce1096e949827d188a4da462485e704b617042eb85d918862c1424b820507ba1b8a12dc27d0be20fec86d81af26d24a4c6248c450c8e14a480180f7041a16fc18b8c430942243434e80d90532185412d431787f6400c2f890db26d21454163427da3424a4c13e91a7256a3c042b3949a84fb09f49498c3704f62a442f88403188a516c1bf858b0df60a643088645160a4c64387859118910a6694986fb04f62a442c5827518861acc27e8517108509f69498c37185609ec9498373152109ee95392932b7a492c8d0821701ee067446185170531096e35985cd0a3a096c44192aa84b7179c27e84971a961f2a12cc3e70ccd090662283ab1875077e61c8c430756313a078c32501e22b2c106840303be56143ac8f0320623514342924115f6090437d8af1266e14b41ef8a4715e621c483d83cf0ffe108c56f858b15de0c5c2b382731f51090619280f11596077c57d90310e1a0f6c12082591a864b84523425995fa090419281df20621c3457d85cd26024a3485f424181e22b2c192838b06ea291c9538af283bf2bd40ef8a470722103c3f290651a3a2bea0efc0f11596100c192935d15fa4a9c13e40f1864a03c40ef89db0eb2090457a83eb04f61032120c3250eb20f5c57a41df8482291c19280f1040e17bc3ac8af50b2e225c28b861915ee1aec57d85c12bf21acc441888b101e2be42f584fd096a40920cac121032903c61208a47064a077c2c9825b13b60964078425b9e020c920efc32515fa) (q (ReplayFast.packedGroup 6 0xdc3ac803705ce0fcc0b894a2837b0f5410c41679ada3b9c0e98e7e82cb0084aad889a81a74ecc15184d8814b4944922857121a102862ec805f2576046a041c0331d9500c62f485d507d6081c1eb929b02de059428e857d110622340b3808320ba09343ba91c1046e3434052803109521e0a01bc03701420cfc1a185cd01ca1acc075825e806f0284072843303220d0c12f80d3065a00dc1a3416f837a4a72050c16f03220cfc0fb821f014203c411a839b065a0acc08e83f7253a220c444905d105609b40ab810d075e19b42f982b9069252e4139426d81ca097c1a382e3030a0b3a11ace33085d08ce31b92be82df087c0b7833e843f087c072825e843f07dc08e8111043e54c421984db01e1087e069819083ef007c05041f183220d241d7825f0c9603c20f5c36d03220ebc21793db04bd04761ee80f0812b3f34948917481071d7468e4033843e020c08e809501360e6c1cc81eb03ee07c401983f71e0640c43ac8205176e46649c291bd0f0e1bbc92e826d07820aac1e7841712cd00ce10f8083013a0e6c1cc81eb03ee3c0c8189163040a1a14236811b21fa091c0194205a2c6270423685ad134d024629a8536810707ac8d0809d0012024410f81f70bde1cb4041411d8422083c1e0408381aa08d2019cf2100663a2a004c09d040a046c048821f03ee17bc3968083057a0dbc004872d040e28b45178ef91106174c24b86491461020e10f81f70bde1cb404e8205023617a4048836f0102020c11994bb193603842828d31023a32043c6839720ca427c633423386de07dc10f8091013a081408d808300130f541f584070fc641748e38008810717bc396808101060fac33c879b164d020e2f7872d163e1744590850b0bd2081c0708497198a1e2c82e90d50f96020c11942058122087c1b782cd040a0bf41848ae5163e2c8459184ff0b961de2184c3eb0cf2545459642fd859a020417e94bb193a326c94d80e10a0a50ec44542fd859a0fac1ea888524e61f8c3f2905d20ca502494e8ca8840b087c04e82cd05fa0c245008a0513fe280c2f5820486130bf404e821f059a0dbc18483eb1152545451b4309945a28c451785d3092e13f432986b30d2e1becadf912a85fb027410f82cd01220af64f088a913bd063e285830a825f16bc0c74091843e0b5c0f885d904520ef470c81f7025e03042118090843f07ac8d0836f043e0e5c1cc809d00c20cf406f82bd06d60e041f582fd080d0af610f83970732027403082bd063a0c2408d854d07610c261cb8399013a018418e81f703e2263c38d83b108e605a448542bd843e0e5c1cc809d00c2037c0f582bd21420e8418783eb20ba0c6a15ec0df06660ca48d0832b057a0c2210fc21f0817027406f421f843e044423c840b043e0e7a205c1110815087e1cd821f09cb1c1c2228eda843f107410f430f861e0e8223cc40501be05341cf441b88363ef216dd0f905b50c5e2c9831684af0ff412b42bf80264fe208bc11708f108960e482be82db05b41124051880a014226ec11105ad10260888060870715a420441df83be0392074c0e901c905f6005817c86ef0e0c1bb8bb889b7039c1a344d39f763efc3698fbc897b35d478781171c51089e11389b889771a942df42658bda09921b8c6bb055a0abc6ed42358d7608d40b58dda85533f5c15483708973439402c42a99fae1b443698fec80fb1a3c03e85ed21c1098613082a8837f01b4a1e9079037d12de10181c50111064e0fd8192870f0e1c76a44b5815e04e2259c68f0d061232257c01d002e043a20dc41b1f75129e34b8393202512666d482911f25115676b8ed508931b4c768441b8da23f0216dd1cf23f20b6a17ec7e320ba502417e415f82be05845fc441988fe113c065813c87730fac3d1437d87720e4c1c7837d15550ee620d8d84876f156c2d18558876b1e947aa43879da21b4476c437ba3aa034a1b4c3932941039e3f187e520ba17ac1f580e7247d0c6e3f186088483492c07b85f111f256f42ec823f04810c1e18d9047060e413a18dc31b0e3e1cac821431ba0921c8481c43078e4a410217bce751cee1c7c73942a993ba05e45884261930e282a11ac10313cd08c60bc8c1683270d44044418f8b6a186a05ec0bd071a0e1c1b540bd86520e0c199401180220da41bd81690769004600882610635028e11582c523da5542019c54b1e0d00262ea85e907d6081c1eb941f0f36103411890552a2e1f8c3f286ab20ba09343d382351a1a064c0c780a3006600241db87690eca02f407082a909320ee43b386e5060e0bda1f9c5d70a2a1f6a1ecc5ed084601fa1e9c40125f90f260c081fa87130f7c388427384e616220cac51703290dce2c981fa861f5024187436d87ae06421a5d1a100e6492a19ec33d06d60f5418d433d87a60f6418e43098656502418440b181620f3a15ed05d0fc62462048c09105790c6659e816915910c560c4818b16f90ac61b98455191907be17381ef0eb23b7a0cac597093e02740ca813a83df0ac480f81ef07320db41a542b1a03e078417383f306de10ac1588389062a427c444882b0e360cf4a9e831886e33f943678fe686db10bca5981e085630ac41cc9031085e407c158836f06da40c42229077111a1dd41e4879510660dc21e4c21327e21a5c094436da0620ac41cc836f203e0d2e078930d0112078419683db0791) (ReplayFast.packedGroup 6 0x37a086c0e5001238642ec85f11a2a03dc93b83bb06b6010424a40fd8872091415a887f045103b626b84d50936229c9e8848d05e6206a075c0eb00da339ca2a8e1881d717c415a90db00d60eeca2c402d802600b2074c5d7241d02a6004813c810f05c460540518b2e405c24540378916124432c8418803300640bf85ef001200dc28a8d0501964cec00f92ef07a204f40ab857903e60204608866316b60ee454440198482006201bc8ab0d7600d60048ed6803309f40bf8c110cc603a41eb88a3225d002600c803501da30440048267003200d45ad4009806e002400f83eb006a00643cd8c18801301441f58009006a00644578bfa806f03c401b803500320024133808716b22d241c686ec810f00dc0788009003200d41ae81611845014600c8035184500de01a801901da304201ac037015200d42e085d70bb2184c35d8051006e175c0768f11010e303427e8c0a810f00dc2ec85d70b82002413383d7010e2d643a0888d0eea3d5456a84fd15ad021e2e080ea80a30024133816b01e2051c0288086806b00dc2f68035024a1862073c3e1074d02a601a8037024a187a043c26716b2044c075405182c20d7201ac591006d006e2ec864480330064004826701da006c01a8ad3023a05bc5ac4035803600641eb800904ce00d45ac8369159100d600d800904ce1cf45ac401b80123e3400c80ed023a002400d8b2306d22b9200dc01901da0474004854303920c6a00cc0190036002407680351f1a2fca01ac019001203b47c68a3f181d006600d801904ce00241eb8035167a0da45ac40358012099c51f8b588037099c01b801b16b20a940ab80bf0031006e00d8037054a055c00483ad006a1bec08685cd28a500d60768c0e8037007c133816b006e0a940ab801f00120eb40a3401984ce03b45a94009801200dc2cb80ed15020f5c00c81111176006c078953101ce2a1200dc01907d600dc1638a7d070a563c543401984ce2952004c03706ea00dc0448009006a065c28b801b0266006409684930096035c00e8051035a0f22028c0190266006c09684930096035c05484912ace048c18e83f923ea473c172401981da0bac01b8325026603b400c813700660f940434019803604cc09382cb05a2124c2488019124a113c4bd82228033006c249826f092204cc07681ad00a207dc5cf80f5028e0062043c3f9026e10ec12e88c2803704cc092801b2ace04b409180ed006e187c17583f9010e4d940d6897b0e8a0c5a043c4650cb2012c4bc91ad2762035a00dc0ed024a0bac04e813705a203f44bd9365033203b409282eb0266027409b80fd058a0fe49b2804f003603b41f28087047600da01ac089013a02240048397032e080425b81ad035200d409291cf02ee12440cc9364824b145c01b4035806e145c1cb8037040206a425b879d02ee067c076861f05d60fe427682ab0c7e408a004c089024a00d401b8009058e03b41cf4009806a00dc04480ed02b617b428b809d267216c400482eb073e100471184bf043b117422f81fb05020c7a004c0370a2e4ce400485c106de099c07686bf043a04743a0888b10d625445cf421d88ea0f9c1f58b50801300dc99c85c106de099c076814702d603c41eb840f0fc61f9482e87a70012087203fc5ed23ca01fc4d3415b806a00dc0448517013a056c312831103ee122a188c15b0c4a00dc28b809d0cb207dc248415b81da099c01b8517013a0c440ad90e51c1600da188c00d00160c440fd879d073d088e31281f7a1c247e40fb41ab8d663052058c0b10b7d00d6044809d0069065e04481258b2e00da01ac0370112165c0448035024a04ce01b85d90475049601b820104ce12dc0a581c700e6052428b8136806b00dc04480350a2e03b417580370b2617b40928423064a100404e8201096e0ca40d08223199e196409b848b05a215ac711403581da022417580370b261df401a8127025a04cc4618325087500d601b851701da0bac01b8593096e08040d5879d055608443be817709da17b430f83d908020b940cb8745117a1aec15680348653080425b84930296248a18ec0ed05d50c6e6078a8102de3042133c0ed04cd051e0768146861f05840b18ace8617057c078430981da490a17ed31d03220bf401b94e300a20e5c3ad834d06590bf622082fd0eb6249a17ec243006e509a173c49d0dd500463838011000e111472c4217842e1b3421842e381ca037a15ec2bd085d0b3e28a895502750af63b68088857311c42378d8085470eec8e842739da6152476740bd817a32f20a6c14d081109b6a8d8238849b017c08d4237a26e116a11ac06309c6081c22b421f814e457447081088433042c08480732b09081e410841e834b1d6c7ad4171834a1f948328170834b0d0c0d28a11080a103c1c883790112300426e92a70a3654c45aa41a5840e06945f34207abf62d541f582072a2a305a103c38f174106961038089034a2d549f4840326ba300460c83ab182d06960d287e320ba445460a41a587d2081c1a181a517ea0b1c28d840c840f0e44a8e817187ae4a7460b40ed843e081c0ef817105ce00dc34b821916aa305407687591e0610f41e68e3f024e250c3e4826b0229086601b817f0d66087c34b8037023a463c445886b0431087e01b8759040e0ab4a5142199e061afc36b420787e600da0b7c16102dd07deab3813682e3))))) (q (q (q (ReplayFast.packedGroup 6 0x145c00841eb8a2200420f0c61f0021077630e801083a7186c00841cb8c3200420dcc617002106de30a8010836b184c00841a98c2200420d2c60f002106463068010831b176400841878bae004208fc1fd006607ea00ac0091dbe061c00880090112145408f83870e8a00044319139023e00520c3c0110112047c28a800908a905fe0048471011604ea0bac331074e106a0b7c5ef0021059e1e98010828f004434485d70d360d94128411f802202241ba8011023e022428a84a300123b640a38ed0823f0044044851508f6121c004813b0112047c25182d902ce05b600481111d423b346b58a5b1d71047e008811f02da022428a847b024505b600880890a2a128c0048ed11db20dd40a3c0090222121c2378d6b1d9e01740a1c4e10ce6041209ac0110a2a048c2f7847b25dd04ce36883c28263367c6c7812d80d219ec13f41238022175c33e80dd0c0e1b2a08fc01106ea022207dd14b06890396968801081bf1acc5c040c580e247d2058c4fd1405025e091812c80f3498c008402b82fe004200ac0091da90046196801101ca037c0049418802300443418097235201e40058017002a530c94888a1028603941fb808f0056037c00480b105aa03ec09a80890886035c67d81cb220605d2058c0e501be00443418097252246a403c801723ca530c450808f0056002407d813b0112110c2408f051c5610a427581471d2d025e07280110d061a640a1802b0266037c00481ef293255ec9f5825f085e0f344bd83af023e120409d402b81ca037c058802b03de03141cb80e5012e037a062c0b10056039406f81ef018a039406f80b1005607bc3ad8009049e3f12015c18d0162004434180e501be002409883090a8e0e6414493eb002e002c015413181ca037c3ad80111ed6063405881c90d06002466993eb0d323a6c32c81a51b5a3f447e5832d053624747e283571fed02c605880e501be00241fb90af0022228434194c3292640a409d85130886111479740b18022228407280df00124a44a6191e5026202c49e794930eb616544bc827b1fe104c607280df001204d406584430d7604c2058c191087e04cc0f84011816205bc0c68ea50266039406f8009012605b40e090ed21d6061c1fb85f3199e195c0cc83a3085600420ccc3df066d065e267845a82db05bc243847f08e61214a4980b1031a039406f800902da061c09980e501be00244c289450ade114415e87d51d29061e07280df00121d6c22083a51f8902c60b7818d016211cc243818682871d6c0a141878266039406f800904be10bc08f8705075d047e0c485851d2902c607280df023e1d6c0f7816f031a00240f18487298a061c22280b11fbd061e21e897a823f06140b7818d023e538c0c3418d81ca102a08fc13301ca037c00481ef07e215144cc90d9085a03c488c825f057a047c1f786ad03c1061e09981ea82df05bc19641799d423e1c147829b1b1d05be07280df00123ae46b582911d42196c34c816701ea05b62218ed682cf002428993ad0279056e004813a829b1b0c1d99522828f04cc18681870601050e07280df026f002476f405f9f120a446ce40458012011402f413385c6039607293f8825b35949d18166824f05fc072c11104860392092ced303a639f2091c08102ce07440ee40e581ca1392086c00905d90416103845881fb02bc05390d681db197c4db40eb8422083c01340e580120dea071d14b03ce1bec487405f809604f2018c0df0062285c02f8a0f01c6272c16b80f107ae285494e94df111e282c3f5866d086a2832071c05f141e00c450b83d70722285494e888f0fd629b431a937b141a282c0dc89e680bf00c450b8a1500be279c06f80e305322832071c5cd01be05fc078811d1016272c99b81431415017e06f801326d2350c08e8a0d13960dfc23492e0806300c45078a1500be282c06f817f266e03c44e5811d02dd00c606f840501ca03ac4f385e91f1a272c16b80f10062038c1c789f881d7039450580eb07ae037c13e80f1139605bc50a40eb81be4a9c50683ab1429039602f80df01d60b5c4e58a3f1429017e07289cb00be03ae078909f111220aca9e8a1481cb0e2c2c286fd01be05fc81885f501e103360bc8c14818f3a846e28de3053e530c6fc40c5831a0bf201bc009027a031c09d81fb099601dc01b40bd80ee1232058c7d5036a20e204ac759253100b605884ba805300a40728123005300a4009802d012a379c03040958052176c04a8229108249dc06284f0812b00a4016801307c6025406684c7017a0e74060c37d1d950256014851107c600a491083bb0be2436c0a59001048a0efc01680eb0bb6004c16680ec805b002428a80cb1a0a08fc99d813d07761af4020835a8053025401685f10bb204140b68e190452031c0608287005100b604a8013029a037c00495fb005a21cc0db8cf9065a0d0c1a3833f03c210b41d7851d03fe179c3f58d28812b025407e80e5048503f613e8094817b004c17940958112025405e811101d6049a05ec2bf012b04340448013024a002405e9173018e57ec004801301fa131c040839d012a3b2a092c013025903f68b980c72bf6004c2ec84c701fa0e746b68095812a0ddc28f410d824a043404480130d764d8c1d382251dd504b6179868c824b049408680eb0112049e00982f30d7635ac76b8085055904960868123857e) (ReplayFast.packedGroup 6 0xbb2063c095050e011c1cd8399020203fc166813f298a088c063824701c608a41fb825f199e0a8c1e640e3a2be0ab409340c7812a0a1c023839b0732040407f94cb298a0b346a180e31b56036c8af914b0462031c6aa41018d06443c8d4931b067d03fe04a80470736003493e81f301430b3410380a103c20c6c06a84771341038ea6280e30546097a071cce101c636aa023c095056e00ac0238095040e0a1c100820303420a040c04047812a1a6432d8207050e08040d680ff059a04fca538203020205cc023809b043b44c41238127845a385a04dcfcd05590256093803302ee049c114809505a2026a093c2650736049c3fb8127040e09c2093c2650736049c1378399040e107418085ad00fe08746b38246843b09941cd841d29e1049e093838b070a0cfc1328207091e0e6410e839b2552124c0f891e506de28442e8824902ae4a046d589fb25aa27f2124c38b070a0cfc1328207043a4aa424981f1083a1aec9b1904c824f0e2c1c2833f04ca081c2478399043a0e6c954849303e2479409380d5250209241b8438b84ca0e6c1c58246871b1bf44bb438b870a0cfc1328399040e123c8f2839b2502359a1c2c20707090996103820104ca0e16247856b057d099610382010406052c02781f30056343a0fec1e108d609920c9c193006607f21c0ced30e623b520cac00903290c5618a8c928033006408d437f80d6087a1bdc16f05ad0de624382d686ef1f2409d40fb8b361552065c1f1031a032c02c80fa86eb4edc880921e858f0c7c003415580120c240fd809d068a0b1c0aa8349808a4d9213ec375000108b615789f8835703540238009028b0d1406b40fb922a47e2058c4f906f20dec1bc84fd045a02c41bc84fd0a1627cc07d802b069103eeafc8145111d02c61bc84fd016209f435d850b035603ea058c37f06920ddc044837909fa142c4f1942b0fca45e4058437f86ee02241bc84fd002608b6285822c86ef0de427c837686f702241bbc1fb05fa0dda1bcca110a0a30521bbc4fd0692142c3599485111e1fac1bb837914510dde1a493e906ed0de6255834886ef284427e88a913e50dd631c8e7c86e7058456741af87f606bc86d412b8a521302083c20f03520dac0ff81fb295604aca25407580ea041a1b6c6512495077e5e58b451f1a2f62043c4d7010d00d60fd80350306121c0f880090e0e077c1b686d31fb10db60048fe883bf091c00a839303be094e00481f31dbd077e0f88009074e134a0c1c1fb002a00d40ff81f1001202a409d836d03be001c0238253031a0064065802903063a84156816b052206247488e930f921b3c74c41df801207ec0ef83a703df0cc476541df86da07c405480090276029c0fd801503fe077c55a81c103de33621b6c1fb06da00240f98dac86db00241d383311b350dae0fd801486cb055c4ae435d830e099a1adc3d5117107b60f685bf0abe054c1a6c1bf10aa086a1a3cd4919d201040d7c3fb035e1a9a18ec009134612d49a642e98da23f2205dc5b9250602ea15bc67f057d026e6a1809d02160256111820705ae00cc04d809d067a081404a802b0b5e23041df82e8850f081c24282fc843b061c103833c8373173439d417783e6109a058c1770a1602c20bbca110a0a2f42055c2230b5e4d4c3a281b880b7033c06a80ab0659015e7088e090e62385201ec2ad055e37ea011c1770d0243bc336817708ba1a048d48207050e16c40bb847308ca1a0402d86992052190c01e82eb1f9a100410e80231d6635ec1488ec48047015c6b980231d5500f610385430392368c6d58ea100be00f429883ed088d016e103817708e6119434082f3039240a47668d6b1d723b4c76d805b23ed05b60b68ecd095a3b5a11ecf910522369a110c2b71b91021e11e808683cb14145c14177840e088c18b856d12e6081c0bb81e5293e00cc24541e58446081c18b856d03c21df41a382210782122a0bbc207044605dc18b856f03ca122c32c831c8423061c10890a886930d24508850519350d2628584fd145d08c611886ff04c10d1e14381870d750d1618480a702750c6e18d830108d6260a179c00905e509b60b7875681fb1a2c136401181fa0042074c0e90021025604a80108687234c00840198032004200dc01b00210cfe1b9801080ff01fc008405180a20042050c0a1002102960528010840b081400842cf859e004219ec9c10021086610c8010866f0dd4008407d80fa0042166c2cd002106fe0df801086674344008432da48a0042097c12f00210cae6e18010865319d4008426584ca0042192c3f3002106560ca8010863b12e4008431ba7c2004218bc42300210c468b68010861b0c940084309893e0042180d2bb0021096e12d801084fb09f400841f983f20042152c2a500210bc6178801085fb458c00842bb85760042172d2ef002109d613a801085c7225c00842d78e5a004202cc05900210b1e1e38010857f40c400842b59a4a0042155d22d00210a7e94a801085335614008428f9a760042144d33d00210a1e99c801085034cdc008427b8fb60042133ce0b0021097e94f801084bb3864008424fa3320042122d0e50021090e1228010848345bc008423fa2c2004211dd171002108a67818010844b435c00842238bda0042107c60b0021081e2c9801083ff164400841fb8b2e00420fbc5f1002107ce3ac801083e3)) (q (ReplayFast.packedGroup 6 0x37243f98823083e04cc71c84e71fcd01d60f5800d08fa01bc004801108aa02940498339041e002467d800d030e447c2b884c3041655ec2df807d0d8501be00482e706650046243837a801b031c17981eb001a11f41ae400d83d6061c13d807900e202940f580ab030e00344c284d7007e10e4a2a8def05be0bd400882950e8a08ea008c3a506fa134a006c07900e2029405582b3001a01bc03a806b002253fc1ff86c3074a0cec04f83bf06420b742518ea1019637243f787c101ce0a4c7ca89670e8a1c7c7cb40e781de3f3a04fc071014a02ac006807900ea01aca7f86c323c6447c0734075814a01c4055800d00de01e41518075074a0be407c809f223e1daa07cc0a503d601c4055800d00ea0e9416f806f030e0bd40d987450e9a08ea03ac00d05be01c405280ab0d861984142406f874e0532006c071014a07ac055848903fe01e408d800d00ea029403881eb0156122403c806f074e07fca7f95b5000501d603791e329fe01d419a832f0cba4cac15394ac80eb48541d2835504f9003605281eb00f201bca2a83330b6a37bc00691e329fe01c405580750f920b4c07c80fd074a0a0c14640fd866a507421b40f9814a05d203cc325014a01e403880ab06fa0e949734079814a07ac04c8071015601e4992845480f3029403880ab00f2449a077c12d1f1d032e07f8fc680f301c405281eb015612241b5818700f248540b781dd0e8a032a03cc071014a07ac055848901de07fc21c800301f224d417f83f919f602640c384a302ce0b541e7816f050a01e407e84c303da044473e80011da23b3c0338677020a138c70f40fda3021294ada40ef80e202940f580ab01de059c16c813881df005490a80cb0e8a129a065c393083502ae0f5847f01560a1406582df11421a0c1fc82c2819710e419985b506f102ae32a898509ae10e4065806f05be01b432a832d130a121c194809301561d144d8811a819700fc04f848705c902ce0b78cce814b029405980368023004483140b380660bca052c071014a07ac0fd848b0cb2113418840a583f601c40f58489128e07ac22581fb062101c60f5807108c60d72038c071044a16d406580a503d6061c08080fd08e20ae407780b31b05040616691ce81ff0a4c7c440fd83d60c3411240d985d23f1a065c68108ca023c120407d874a054c0a7835301cd01c603880cb014a0bcc06c807d03fe473c6c1407d81960294038807c81df0bcc6c140d988e201f617982d700fa449a038c0cb03d600cc06c807108ce11c4a2a82e5059a08544c240d98196029406c81f303fe473c08a40d98196029415a82d700fa360420e8d8281971a0434c846f08ca07ac32a898505ad0296052846306f50296052862501b207ac065938e81c70f141d240d9a4b20902052c18703d6036405280cb04a219841208985039607fc8fc90e108e2351c7fa832302b60394aad40cb830e032a06cc1eb030e1a04232865b04a2032e24d86070ae20cca052c1eb01960c3405240cb818e11c40ff91cf05e6548a063c1eb007902ce20e81dc815f10740e940ad815a3a8414d829d1b4902b675094c91b3502762f480e11ede1d8c3da85a725d102566d580952166452a04ac1f12a92524c0c182fc8107001c03dc2470252396202bc1f1142a52ec60b4037806e07ec1c0808280a34a8c92580d9070602bc0da9598806f12147688023009a02c2013c2730001008e0fd81f104ce061c0fd8009061202740f8813b0046124424993af01960512011c1fb0046047c0f8809d006e002418483370355008e0f881950066009c0d68023073d009e0fd8195004e0e5c1448009061207c4133818702aa0522013c09d03e2002409d8073032a0d14019839f033e009c0228050809b05bc1714047830e010e0b781dc807b061c13d403383f60bf40268043008e00f404e824d006607cc114833d0502137c2428187013a035435d8e1b00f60a5c157805680f7231c156404d807a02740184043807a00cc0bb403d808e0134021807b012a0a040158229057e0cf417e8e0f270a061c0f8826f01aa09140058bb70062360c01e409b83e2011442a40958732010c0bb407b83e6011c026848f0086109c1cc83f704be096c1df82da809f061c19e404383e6013403d849103d6123c021839b2662491c4b1955880870cac004804327d20a6428383f5033a028402794d92915013e026807b092207ac24780470012093422781810c52080ca5b9226808704bc026807b092207ac24780470012093404a839924ea258c101820101aa09bc1df804f033e010c059810b059636041168e00812b013403d848f008e0afc9c2833d01de091203dc0470012093404a81f9013601ec0c982bf0736011c98d90e280f70e6c023804d00f6117c8709367060d028600480ad058a086204dc047009a080403d80fd21c1025602391cf0012093420e82030402052c03d845f012a061c0f5823f02fa071c2588180812b011c20e820100f64384317863108be080c0a591cf009a02542498191036a026c0e3820d0a0e241ca25409b809a12c49b38238812b107410080090162117c02684611ff1013615f809505fa07c40f5839904020d841018047049a078ca53813f009a026c06a821c812b46f4023c207008e07c417e4047812a081c023839b01fe532c01580c7083a105c209832b063607f4050835f280e) (q (ReplayFast.packedGroup 6 0x44354807d03e2001401183a7074a0cec00b801b0012013c09c80b500aa017c903945680ab3104570404f801e01141b7807d000a008c1d2833b002e013c03c805523ea438c02f4055801e008c022895503e207840048075044e1d1476784e100a901e60ef8a7280ab3a242a58f1e809f2ed45e68bd90a722d22010c00f03e2002409d86f90279005e038801103e2002402a8093027635cc010834100ee35946b48d6f0a9601e2002c07d008a01c4008800f03e200241b5807503be005c09d813d014e4dd4087804f00ee00149c640178022121c351801680fb004403e80811a4e020424380110012449c039957a810301c40048d6a80fb011400881f102de0cdc0e58073027e0dd2039c631000603d2022c045002101c60089493001207c4040813d002201c49ba849280e300240f880810276003c09e80a700224dd4027810f03fe12340bf90e302cd00860108045859a1aea010c1f1001204ec0078073004600840379364802307c4008830d03c200247688ed7008a3b54038847f08e63b3419684ad00fa387c09081f3010d01f6011808900123b3c76981f11da204442c2823480e300240088ed303e204ec09e8d6b00e204940ec84151c9501160048ed703e21122008c1f10012004422a40359ba2048470f4011801201d40088ed7001209da008c48700ea11ec00481f1027604f4053800f0022494c0b6401783e200241c3400f801e00d400b82cd042e01d415595fb282e128c00481111d723b3c03481431db249741e68745026a1c0c89e403583e2002404c80c90279003e0f88009001e07cc15f82fd12020aecaf1949a801f003c01a81a9026d00d68d08035004657ec0f8924b01ee011404c837d074a095410b87550912113c07683cd0905011692584032bf607c40048045027a085c2b584150362525c04d83cd24ba1c0c35d8023011225740488112806b07c4416801726d202641a4400f83e208fc007807d0069003e04f800f003a00a400481f1014a035c09e40a5813e003c00b801d03e2016405284a10d421b52052c00f03e208fc01481f7041a07b4007801705f607dc1068023233e0a641dd83a50b7e553c293409f83e201640118009013e0d2c8d0924b06da070c07b8855120e0d6438a89350c4e1c0ca3a813c813f07c402c823f2bf607dc106802306964684acc914d0c8e070a03ec1f100b20c7410680bb2b3101160f8848b04ea011448d40798cf608da03ac1f100123b42038c023002901be32f8310805f002401780f480d70bbc747406380660af202ec16f11b501260318048809f01ac05e404989c60412021c22303fe0ca201ec789034d007e373824e80230b64695400d82c605a4521400b83f60d72001c003001a01c40f584910916196400880a502de25e434c800b0c5e038a008c04f001b000c038800d002207ac246401183d600f4006800305e6552417980a500160e940ff8011023601c41aa920904f9005e0fb81ae802300340019251001202a409d800909a2360c3e482a8801b012400180a508f607ac0ff80c700160bcc1d383a519f6004400a801f00ba005c0218655236a01bc47783fb001a07ac0c3813d0276077406184c3021e12bc083406fa29a01bc0fb82ce80df061c2df89a30151017e0b7952c80bb0294063800b00220e9417981eb08f6000c1ab84b3069e023c4c283770ead004602e81eb08f6031c17980a500160e94024800307fa02cc32a805f1e4e005c0918ea1047a1b3c008405f86ae000202ec1ff018e046c052800b074a07ac23d82f300e21c340b783fd0eae048c00b910f04f9012632d8699275a082c475404383d6061c303898500e2000c24682f319f6005c09180a500160e9c1d280d307fa1d5c18f8359158d005e0f582f30006029400583a500e2123400b84d7275a0acc19d84a31d42017c6e487ef0f8204c41488eb8802f029400583a507f2000c0f58071091a1954059401189323a82006c20f28c5002e1798043001a07ac00180710016004400b828300920172008c1eb000601c4251805d00221f244bc8f6b08f63a846ad829b1f763ee47db8221022d01762469251015901267b5808f119a3a8414d91cd1f75005e1fc952302f207a416e865b0cfe066a005c043001a07ac00180a500e2128c037800b2a4605e432d86990c5e005c17c8256802f05e4a9183310092098c7dc805d00f9002e00680a500ea46b48858017001601e40f7407d9f723eec0a18fc080f30be4a4f954107c605ea03ac06f0086000c03881eb0946123403a88f300ba106c38582a1049604640a18fe680eb1344154406f800601c40f5897900220f340b781ff10f244d40a38017091a16ec095404380060bcc6b54011aa46494c0bc400d85e602940604003830e02940f58003002252c4006920b00b206fc6914011800607dc00680a503d6061c11f81ff0132004400e84c526464684021827b0749010e0f58187047e07fc04c801102a207dc1a3847d090e002436180430872090ca3887e680874c941204011869a1a52001c1eb06ba07ac0c3804300220034001874503e60bac03a4003801a01bc001407583d60e1a001c2cd0006046c05294b1043601c413e406f83e60baa001c0a5059a11f4008800d03d6128c088800900ea50d4023874500de10e41548571000601e44d2407580ea011e0f5804680eb0c9403a407981b2) (ReplayFast.packedGroup 6 0x4e15f80088023002400986bb11ae03246ed400f80120afc0f983f50532141c0e480c329b2109c1ac8034801300140088b59001e0014004801116b22e0406f86fb0372222c43580d316810026002801116b2002400a8019159e18d45694019800a00445ac800f000a004400a81e70e0e2d642c58b6d147e00640f581ff01ae409a00ac00901e20a940ab8015059a006200ac00500222d6405f8b52802300a400480f0801f0e44a8e8d1c801300247198c0e80130f740028391081e1f943d3808502e2175483294250dee337c35586af0d52343403a80b5210605640ae87e3105e1bb45ac894f183a46840c281eb04821134074828b04aa301405985850e1e114c1db40058012018400781c900e608bc00281eb059a3894059803b2b19001600281f3001e004400a8c0a800b005400780051c66305c0048061001e0724039822f00363a3c0f58043007638f200dc00f0312010c059400f800a002403985eb01c60054007806315010056002800900e202a4047878d075200c2007c04d00910016078803d000a006400a8585031200cc01f800f001201cc117801b0076007201fc061001100ce0028019001200540c48585007a08bc0e08e8f00c2006a00ac03d00560054540401d9c4e06dc712401b9d0a06dc741401581c20022002c009005600f403985eb000a216c5404005831a0164008802b001201cc0028e31036e389c2c58c0e800b00ac00d803d045e024c060801501aa001403b81ff082a00ac01e80970ae61c6c1d2401b8012018401e80730bd608bc072825d054a0f44383906111fe3c547168f3b036e2a0406080a7000a03641a84011801201cc2f58784801f002488c828f00ba006438686bf0b0a0272004c009001e0044019802b149d00460048011023a2cb41b48ae8802300ac007cc0d07d64eac60e4009801200cc60e8e3315090026004804d001e0fac0568c14801f002402680e68013084c008801b03d60334044800f016607fc6ec80ed07d60e440de81cf0011003e00d81eb0112003c02b401b8022084c00d80cd0162375a00dc011059a006c1798086803702cc2f480db01c63032008c213045e01bc051807d030e0dec0f582cd0166034401f844d08fa11ec23184d10036004407580cb003a037498f8529000206ec03c871f0da63cba01fc21300de07ac11782cd014601f404c803f00b6019c00e80dd079614a204cc06f03d60bcc04c40ef9da63b440db8ede81db024464d40e781220122071c3d520c100c63d380848047008c01840e1a0de00c2008c16f00210016002837e813b027401840af82de02ba06ec16f0421036600290a480b7001402d40d783ca00c2058c00501610336066803081ab001410f40d3831e00c2012c0050049034600281648077001401d40cf855e00c2016c16f0059032e25e80308193001413040c5820600c2061c005241503060029502817b001479f40bb800a034205cc00529cd02de002948a8167001408d40ada84200c2055c005099102a66e78030814b0014a6840a3800a556a04fc0052961026e00294fe8133466c0184093800a4512048d4bb0061023e84e8030810f4e5c0184085899a00c2040c869006101f6002915c80f305bc3744075816e00c2039c0e1006101c605c803080df001406a4069810a00c2033c005019d0196002810880c31414018405f864e0baa02ac16f03f6251c1c1834280a305bc925840306da1044483404b800a07cc1fb83df084a012c1764031800a00c2010c5430041013e02891a0809707cc83d40498066302a022c1fb047d00f600282890066018201cc3ff014500d601981f4805f0ffc1154023a966008c59486b30a160c141c683db259a222c43586dd15d5008e3808163060a1c1c019800703e639d2010c0051d1e0ac40c586db031252ec568401b800a4762006c00d06e5005e00294b1043500560c68864802300142de85b90982554c02581cc801f17a40c4858502c2173c16083a9007a4ee439183b4801303ec1ad4005808a01c40f880091ad6024c002847323ea0e1a002c00900223b3c00a8e7d00ce001476a8655236a00044248805011e46b43e3800e800b002400280711ad602640f880110d2201bc244400f80e6019475c400580123b3c00a8e7d00ce01c46b581f11da20114007836b08fa121c7668ed5000a0cec0c5831523ce138c01a400580123b3c00b80711ad6121c76a866f026e005473e806703e23b4400282b30022044413f8eb90036387c024838709461d1466e913a803700240388d6b090e07c400282d9070d005e00480711ad6121c76a847d1d9a07c476887c30f8a433c40190f32b5600d200ac0091d9e01c46b58099026e07c400282b3008a004467d800f004635240e08e4b06764c947508039002a083c0d4847d090e07b47668ed5063a268c33784a3027244841c387ef1ece1f0475c912704f1005600780450046070419d80091d9e00141598ed3002a3b2c1aa83591d72009c034867b032e09fa00ac009001e011401180711ad6352472581db002900160228011001e008c0048081000a1a8c00b848708e6005476c8ecb1da6006c0ed8d491c95006e03a8045004600247658ed31d9e39f427081d50a962b0200bc1f1001200443518386800b094c0f88005062e01f4022801100460e9419d80170042006c06280dd236e12240b7802e8037)))) (q (q (ReplayFast.packedGroup 5 0x123404582288033002400a8299001e072400981ff2aa2005c1229385057d005e13d8008802b004c0ff800f000e003400481c9038207cc0354013800a003c0048007053e00340e4835100260dec05d8b590b1603146ec401386f60024003829f0046004c1ef806f0021004e00483f50a0e0834006800706a2003c00b80a1079e0544009928300960c0a009c00d000e07140078017002616b41a8800907ea51740e48015041a141c05083cf1c6a01fc14f802300de0044189810d005e014c23b8d67019e0ab41b28dc6802f097c004401585fa0022009c007001a002405781c4801f004c00780170031003e00a8009001e004c383936907e2517414c8007053e00340e4835506b2006c3838009000e0a7c006826f04d249f4312801d06160bda00ed0e105e1006e04a8082802f0e4c00b4015801e004c3838007001a005400c81a31af6075c72c40198e0e0024003829f1dda0e340af8e4c802f1c1c0048007053e01ea00ac00907e251749b482990a0e08340e484171c6a0f3c162810c8027002400793690532141c106800703920f7c1ca82f90f56082401c823327c9003e004800f0f5600140078b59002600540028009000e0a7c0068ac900d2357a007c00516b20024003829f001a003c0098015159e2b2434b86ff00d2358ca628d60802b0014009858b000e00347298d5d00d207fc59e854d1691004e0028009000e0a7c187400f802600241f88007001a0f7ca14839505f2546ca4e83670962003c9f58069198e0b22009c393001f0014004800716b20a7c7198ac8800f00240f9800f0392001c0158008801f0024015800f002602cc0048395039252ac88382990042031c0044013808e003c0e480ab00120f7ca2f94ab1c06001400680c502d61aec6e58d5703a23812007c00907be0724a55800f0026517c29690ea80270724a55800907be0e54875820d0a0e0fd407980a1058d003e0ff82e1001b002415f80050012003c0098b59002a0a7c00c81c9002e0034243801b03ce07cc0028e75208e1a5c18c401b802a0064009800907be50a412793850dde1dac1358198801b004c0598009053e003c006942903e60ad4010400d800a002414f800f16b2162c00981c9001900660028009002a0a7c0078b590b16004c0e481ff003200360f3800d1cd900660ff800f0012004c00a81c9013e50a4a288204802b072404f80150011004e00481c9013e004c00ac041005605ea009c005001e072400a81ff16b2162c0098009053e47fc0f98043017a05ac0628e0c802b0024009801f07e21c1c1ef801506c60e540f9822909be108200ac00900261c1c00f800f039201b46a4809b0711) (ReplayFast.packedGroup 3 0x1c540800f04b229fa007c007150d00360c382670012001400680610af2100c136924b014a03ba006c005000e061c0228a8480170834002c009000e0014005800d009a2972006c007001200140058a5d007a0092005c007000a002c01e8a548017001400683d700160504040400b800a003456a81eb000e0014006800b148500360028b592536223c3f58005012202340268005000e2952004c063000f001c006801303fe002400a83f5001e005c0d482bf270a5132003c009002a0a6400781c907ea517400981ff038605440a9820d000e0a7c0d281eb004602e401683df002100360048015002607fc283800d0032)) (q (ReplayFast.packedGroup 2 0x17a009c0070022004c01b8745001a000c00580050696492c10b80b700ca013c48d4013801e0014003800b00064e148d08327042e01448da80548023003c00291a72936536c95a400f800e4fa4002400d83f6001e00180070111000e0f58005030e0114006800f0e2a000c0038a68801f00140c380450012) (q (ReplayFast.packedGroup 1 0x56f40034001800a003400480b30806492c1a580010e1a09b48fa80a5004d0006000800f270a46d400280090016001c00191a10026004410b805100aa) (ReplayFast.packedGroup 0 0x1000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32757 : (runProg 6 (evenMask 217) (s32757,get4 s32757 0) p32757).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [12] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h22 h24 h56 h60 h62 h64 h80 h84 h86 h100 h103 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s32757 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3647,Z7710,(R u1 Z3 1)⟩,⟨(R Z616 u80 80),(R Z4790 u84 84),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5445 u22 22) u86 86),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6985,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z141,Z3868,Z141,Z141⟩,⟨Z979,(R (R Z4955 u22 22) u86 86),Z979,Z979⟩,⟨(R u100 Z1861 100),Z5654,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u113 Z2604 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z340,(R Z4164 u106 106),Z340,Z340⟩,⟨(R u93 Z1293 93),Z5102,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2038 56),(R (R Z6310 u16 16) u80 80),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u62 Z2965 62),(R (R Z7454 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4481 u103 103),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1424,Z5259,Z1424,Z1424⟩,⟨(R u60 Z2248 60),Z6793,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3359,(R Z7556 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3689,Z7751,(R u65 Z30 65)⟩,⟨Z714,(R Z4830 u103 103),Z714,Z714⟩,⟨Z1654,(R (R (R Z5483 u22 22) u86 86) u103 103),Z1654,Z1654⟩,⟨(R Z2487 u80 80),(R (R Z7071 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z194,Z4008,Z194,Z194⟩,⟨Z1009,Z4982,Z1009,Z1009⟩,⟨(R Z1920 u103 103),(R (R Z5725 u103 103) u106 106),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2719 113),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z380,(R Z4228 u106 106),Z380,Z380⟩,⟨Z1346,(R Z5140 u103 103),Z1346,Z1346⟩,⟨Z2107,Z6362,Z2107,Z2107⟩,⟨(R u60 Z3055 60),(R (R Z7471 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z542,(R Z4595 u106 106),Z542,Z542⟩,⟨(R Z1462 u124 124),(R (R (R Z5318 u22 22) u84 84) u86 86),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2301 45),(R Z6821 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3434,Z7585,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R Z7831 u64 64),(R u65 Z63 65)⟩,⟨(R Z772 u80 80),(R Z4884 u106 106),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1733 u36 36),Z5527,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2521 113),Z7164,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z275,(R (R Z4064 u22 22) u86 86),Z275,Z275⟩,⟨(R Z1173 u24 24),(R Z5030 u103 103),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1957,Z5974,Z1957,Z1957⟩,⟨(R u56 Z2790 56),(R (R Z7416 u16 16) u80 80),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4328 u22 22) u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1380,(R Z5197 u84 84),Z1380,Z1380⟩,⟨Z2162,Z6510,Z2162,Z2162⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7490,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z561,(R Z4656 u106 106),Z561,Z561⟩,⟨(R u93 Z1487 93),(R Z5352 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2329,(R Z6880 u64 64),Z2329,Z2329⟩,⟨Z3498,(R Z7639 u24 24),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3773,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z907,(R Z4929 u103 103),Z907,Z907⟩,⟨(R u100 Z1845 100),(R Z5591 u106 106),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2555 113),Z7206,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z309,Z4123,Z309,Z309⟩,⟨Z1198,(R Z5074 u84 84),Z1198,Z1198⟩,⟨Z1983,Z6146,Z1983,Z1983⟩,⟨(R u49 Z2901 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z472,Z4377,Z472,Z472⟩,⟨Z1406,Z5224,Z1406,Z1406⟩,⟨Z2222,Z6758,Z2222,Z2222⟩,⟨Z3319,Z7516,Z3319,Z3319⟩⟩,⟨⟨(R Z590 u16 16),Z4759,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1529 93),(R (R Z5418 u22 22) u86 86),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2383 45),Z6946,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3613,(R Z7671 u24 24),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3671,Z7716,(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R Z4799 u22 22) u86 86),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5449 u22 22) u86 86),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2466,(R Z6991 u64 64),Z2466,Z2466⟩⟩,⟨⟨(R Z164 u36 36),Z3876,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z985 u84 84),(R (R Z4960 u22 22) u86 86),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u100 Z1865 100),(R Z5672 u103 103),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u113 Z2614 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4195 u22 22) u86 86),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1321,(R Z5107 u103 103),Z1321,Z1321⟩,⟨Z2045,(R (R Z6321 u16 16) u80 80),Z2045,Z2045⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7459 u16 16) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z519,Z4520,Z519,Z519⟩,⟨(R u60 Z1428 60),(R Z5278 u106 106),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2255,Z6801,Z2255,Z2255⟩,⟨Z3385,(R Z7568 u24 24),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z35,Z3708,Z7801,Z35⟩,⟨(R Z720 u80 80),(R Z4841 u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1658 u80 80),Z5509,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2508 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4023 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1065 u22 22),Z4986,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1931,(R (R Z5789 u103 103) u106 106),Z1931,Z1931⟩,⟨Z2734,(R (R Z7403 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z386,(R (R (R Z4254 u22 22) u84 84) u86 86),Z386,Z386⟩,⟨Z1350,(R Z5158 u106 106),Z1350,Z1350⟩,⟨(R Z2133 u106 106),Z6378,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u60 Z3062 60),(R (R Z7476 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z546,Z4603,Z546,Z546⟩,⟨(R u29 Z1468 29),(R (R (R Z5322 u22 22) u84 84) u86 86),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6825 u24 24),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3454,Z7615,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3741,(R Z7842 u64 64),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4907,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1737,Z5536,Z1737,Z1737⟩,⟨(R u49 Z2527 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z286,Z4079,Z286,Z286⟩,⟨Z1179,(R Z5057 u84 84),Z1179,Z1179⟩,⟨Z1963,Z5998,Z1963,Z1963⟩,⟨(R u127 Z2831 127),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z429,(R (R Z4336 u22 22) u86 86),Z429,Z429⟩,⟨Z1388,(R Z5202 u84 84),Z1388,Z1388⟩,⟨Z2197,Z6606,Z2197,Z2197⟩,⟨(R u127 Z3244 127),Z7495,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z565,(R Z4735 u84 84),Z565,Z565⟩,⟨(R u93 Z1493 93),(R Z5364 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2333 45),Z6903,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3508,(R Z7648 u24 24),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3827,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z931 u84 84) u86 86),(R (R (R Z4937 u22 22) u84 84) u86 86),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨(R u100 Z1849 100),(R Z5600 u103 103),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2574,(R Z7247 u64 64),Z2574,Z2574⟩⟩,⟨⟨Z316,(R (R Z4130 u22 22) u86 86),Z316,Z316⟩,⟨(R (R Z1248 u84 84) u86 86),(R (R Z5080 u84 84) u103 103),(R (R Z1248 u84 84) u86 86),(R (R Z1248 u84 84) u86 86)⟩,⟨Z1989,Z6190,Z1989,Z1989⟩,⟨(R u113 Z2927 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z478,Z4398,Z478,Z478⟩,⟨Z1410,Z5229,Z1410,Z1410⟩,⟨Z2231,(R (R Z6780 u16 16) u80 80),Z2231,Z2231⟩,⟨Z3325,Z7526,Z3325,Z3325⟩⟩,⟨⟨Z595,Z4770,Z595,Z595⟩,⟨(R u29 Z1555 29),(R (R (R Z5423 u22 22) u86 86) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2395 45),Z6952,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3618,(R Z7675 u24 24),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,Z7721,(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4804 u22 22) u86 86),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5458 u22 22) u86 86),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2473,(R Z7021 u64 64),Z2473,Z2473⟩⟩,⟨⟨Z172,Z3881,Z172,Z172⟩,⟨Z992,Z4968,Z992,Z992⟩,⟨(R u100 Z1869 100),(R (R Z5680 u103 103) u106 106),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2628,(R Z7320 u24 24),Z2628,Z2628⟩⟩,⟨⟨Z353,Z4208,Z353,Z353⟩,⟨Z1333,Z5118,Z1333,Z1333⟩,⟨(R u100 Z2067 100),(R (R Z6330 u16 16) u80 80),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R Z3025 u63 63),(R (R Z7463 u16 16) u80 80),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z529,(R Z4528 u106 106),Z529,Z529⟩,⟨(R u60 Z1432 60),(R Z5287 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u100 Z2273 100),Z6807,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3395,(R Z7573 u24 24),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3718,Z7809,(R u1 Z39 1)⟩,⟨(R Z745 u16 16),(R Z4852 u106 106),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5514 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2512 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4031,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1091 u86 86),(R Z4995 u106 106),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1940,(R Z5797 u106 106),Z1940,Z1940⟩,⟨(R u56 Z2746 56),(R (R Z7407 u16 16) u80 80),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z395,(R (R Z4288 u84 84) u106 106),Z395,Z395⟩,⟨Z1355,(R Z5167 u103 103),Z1355,Z1355⟩,⟨Z2150,Z6414,Z2150,Z2150⟩,⟨(R u60 Z3072 60),(R (R Z7481 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z551,(R (R Z4624 u103 103) u106 106),Z551,Z551⟩,⟨(R u29 Z1473 29),(R Z5331 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2317 109),Z6834,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3462,(R Z7622 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4916,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1765,Z5553,Z1765,Z1765⟩,⟨(R u49 Z2531 49),(R (R Z7194 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z295,(R Z4091 u103 103),Z295,Z295⟩,⟨Z1184,Z5061,Z1184,Z1184⟩,⟨Z1969,Z6018,Z1969,Z1969⟩,⟨(R u56 Z2846 56),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4342 u22 22) u86 86) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1392,(R (R Z5210 u22 22) u86 86),Z1392,Z1392⟩,⟨Z2209,Z6666,Z2209,Z2209⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7501 u24 24),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z573,Z4740,Z573,Z573⟩,⟨Z1500,(R (R Z5382 u84 84) u103 103),Z1500,Z1500⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3559,(R (R Z7659 u24 24) u64 64),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z936,(R Z4941 u84 84),Z936,Z936⟩,⟨(R u100 Z1853 100),(R Z5618 u106 106),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2579 49),Z7280,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z322,Z4143,Z322,Z322⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R Z5089 u22 22) u86 86),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2000,Z6238,Z2000,Z2000⟩,⟨(R u113 Z2939 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z491,(R Z4437 u103 103),Z491,Z491⟩,⟨Z1414,(R Z5239 u103 103),Z1414,Z1414⟩,⟨Z2238,(R (R Z6785 u16 16) u80 80),Z2238,Z2238⟩,⟨Z3333,Z7536,Z3333,Z3333⟩⟩,⟨⟨Z605,Z4775,Z605,Z605⟩,⟨(R u93 Z1580 93),(R (R Z5431 u22 22) u86 86),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2412 109),Z6956,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3633,(R (R Z7681 u24 24) u64 64),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3683,Z7730,(R u65 Z26 65)⟩,⟨(R Z692 u16 16),(R (R Z4808 u22 22) u86 86),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1645,(R (R Z5475 u22 22) u86 86),Z1645,Z1645⟩,⟨(R Z2483 u80 80),(R (R Z7053 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z3989 u22 22) u86 86),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z999,Z4973,Z999,Z999⟩,⟨Z1894,Z5693,Z1894,Z1894⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z7339 u24 24),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z366,Z4219,Z366,Z366⟩,⟨Z1341,Z5122,Z1341,Z1341⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z6342 u16 16) u80 80),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u127 Z3043 127),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z536,Z4536,Z536,Z536⟩,⟨Z1445,(R (R (R Z5313 u22 22) u84 84) u86 86),Z1445,Z1445⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6817 u64 64),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3420,(R (R Z7577 u24 24) u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3724,(R Z7822 u64 64),(R u1 Z43 1)⟩,⟨Z750,Z4871,Z750,Z750⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5523,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),(R Z7112 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z262,Z4056,Z262,Z262⟩,⟨Z1167,Z5007,Z1167,Z1167⟩,⟨Z1948,(R Z5838 u106 106),Z1948,Z1948⟩,⟨(R (R Z2783 u86 86) u120 120),(R (R (R Z7411 u16 16) u24 24) u80 80),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z4322 u22 22) u86 86),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1359,(R (R (R Z5193 u22 22) u84 84) u86 86),Z1359,Z1359⟩,⟨Z2157,(R Z6470 u24 24),Z2157,Z2157⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7486 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z557,(R Z4632 u103 103),Z557,Z557⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5340 u84 84),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2322 109),Z6869,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3488,(R Z7634 u24 24),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3764,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z883,Z4924,Z883,Z883⟩,⟨(R Z1788 u36 36),(R Z5561 u103 103),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2551 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z299 u86 86),Z4099,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1193,(R Z5066 u106 106),Z1193,Z1193⟩,⟨Z1974,Z6078,Z1974,Z1974⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R (R Z7430 u16 16) u24 24) u80 80),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z460,(R (R Z4350 u22 22) u86 86),Z460,Z460⟩,⟨Z1396,(R (R (R Z5215 u22 22) u86 86) u106 106),Z1396,Z1396⟩,⟨Z2213,(R (R Z6733 u16 16) u80 80),Z2213,Z2213⟩,⟨(R u127 Z3300 127),(R Z7509 u24 24),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z580,Z4746,Z580,Z580⟩,⟨(R u29 Z1506 29),(R (R Z5391 u84 84) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2359 109),(R (R Z6939 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3579,(R Z7664 u24 24),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z958,(R Z4947 u84 84),Z958,Z958⟩,⟨(R u100 Z1857 100),(R Z5627 u103 103),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u49 Z2590 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z329,Z4156,Z329,Z329⟩,⟨(R u93 Z1281 93),(R (R (R Z5094 u22 22) u86 86) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2030,(R (R (R Z6301 u16 16) u24 24) u80 80),Z2030,Z2030⟩,⟨(R u62 (R u60 Z2957 60) 62),(R (R Z7450 u16 16) u80 80),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z502,Z4447,Z502,Z502⟩,⟨(R u60 Z1420 60),Z5247,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2242,(R (R Z6789 u16 16) u80 80),Z2242,Z2242⟩,⟨Z3351,Z7550,Z3351,Z3351⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R Z4784 u22 22) u84 84) u86 86),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1590 93),(R (R (R Z5436 u22 22) u86 86) u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2435,(R Z6976 u24 24),Z2435,Z2435⟩,⟨Z3641,Z7705,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,Z7712,(R u1 Z4 1)⟩,⟨(R Z617 u80 80),(R (R Z4791 u84 84) u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R (R Z5446 u22 22) u86 86) u103 103),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6986,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z146,Z3873,Z146,Z146⟩,⟨Z980,(R (R Z4957 u22 22) u86 86),Z980,Z980⟩,⟨(R u100 Z1862 100),(R Z5655 u103 103),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u113 Z2605 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z343,Z4167,Z343,Z343⟩,⟨Z1304,Z5103,Z1304,Z1304⟩,⟨Z2039,(R (R Z6313 u16 16) u80 80),Z2039,Z2039⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z7455 u16 16) u80 80),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z511 u106 106),(R Z4487 u106 106),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1425,(R Z5260 u103 103),Z1425,Z1425⟩,⟨Z2249,(R Z6794 u24 24),Z2249,Z2249⟩,⟨Z3372,(R Z7560 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3691,Z7797,(R u65 Z31 65)⟩,⟨Z715,(R Z4831 u106 106),Z715,Z715⟩,⟨(R Z1655 u80 80),(R (R (R Z5488 u22 22) u86 86) u106 106),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2505 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4015,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1015 u24 24),(R Z4983 u103 103),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1924,(R Z5726 u103 103),Z1924,Z1924⟩,⟨(R u113 Z2720 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z382,Z4231,Z382,Z382⟩,⟨Z1347,(R Z5141 u106 106),Z1347,Z1347⟩,⟨(R u109 Z2121 109),Z6365,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3056 60),(R (R Z7472 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z543,(R Z4596 u106 106),Z543,Z543⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R (R (R Z5319 u22 22) u84 84) u86 86) u103 103),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2302 45),(R Z6822 u24 24),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3437,Z7586,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3737,(R Z7832 u64 64),(R u65 Z64 65)⟩,⟨(R Z773 u80 80),Z4904,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1734 u36 36),Z5533,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2522,(R Z7166 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z277,Z4065,Z277,Z277⟩,⟨Z1175,(R Z5036 u106 106),Z1175,Z1175⟩,⟨Z1960,Z5978,Z1960,Z1960⟩,⟨(R u56 Z2794 56),(R (R Z7417 u16 16) u80 80),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4333 u22 22) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1383,(R Z5199 u84 84),Z1383,Z1383⟩,⟨Z2189,Z6518,Z2189,Z2189⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7491,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z562,Z4675,Z562,Z562⟩,⟨(R u93 Z1489 93),(R Z5354 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),(R (R Z6886 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3500,(R Z7640 u24 24),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3774,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z908 u22 22),(R Z4930 u106 106),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u100 Z1846 100),Z5592,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2556 113),Z7208,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z310,Z4124,Z310,Z310⟩,⟨Z1199,(R Z5075 u84 84),Z1199,Z1199⟩,⟨Z1984,(R (R Z6174 u16 16) u80 80),Z1984,Z1984⟩,⟨(R u49 Z2907 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z475,Z4379,Z475,Z475⟩,⟨Z1407,Z5226,Z1407,Z1407⟩,⟨Z2223,Z6761,Z2223,Z2223⟩,⟨Z3320,Z7517,Z3320,Z3320⟩⟩,⟨⟨(R Z591 u16 16),(R Z4760 u103 103),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1532 93),(R (R Z5419 u22 22) u86 86),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2384 45),(R Z6947 u24 24),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3614,(R (R Z7672 u24 24) u64 64),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,Z7718,(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4800 u22 22) u86 86),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5455 u22 22) u86 86),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2467,Z7016,Z2467,Z2467⟩⟩,⟨⟨(R Z165 u36 36),Z3877,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z986 u84 84),(R (R Z4961 u22 22) u86 86),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u100 Z1866 100),(R Z5673 u106 106),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u113 Z2615 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4196 u22 22) u86 86),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1322,(R Z5108 u106 106),Z1322,Z1322⟩,⟨(R u56 Z2046 56),(R (R Z6322 u16 16) u80 80),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z522,(R Z4523 u103 103),Z522,Z522⟩,⟨(R u60 Z1429 60),Z5279,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2258 60),Z6803,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3392,(R Z7570 u24 24),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,(R Z7802 u64 64),(R u1 Z36 1)⟩,⟨(R Z721 u80 80),Z4844,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1659,Z5510,Z1659,Z1659⟩,⟨(R u113 Z2509 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4024 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1082 93),Z4991,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1935,(R Z5790 u103 103),Z1935,Z1935⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R Z7404 u16 16) u80 80),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z389,(R (R (R Z4256 u22 22) u84 84) u86 86),Z389,Z389⟩,⟨Z1352,Z5159,Z1352,Z1352⟩,⟨Z2138,Z6386,Z2138,Z2138⟩,⟨(R u60 Z3066 60),(R (R Z7477 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z547,Z4604,Z547,Z547⟩,⟨(R u29 Z1469 29),(R Z5327 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2313 109),(R Z6826 u24 24),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3456,(R Z7617 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R Z7845 u64 64),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4908,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u100 Z1750 100),Z5537,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2528 49),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z288,Z4087,Z288,Z288⟩,⟨Z1180,(R (R Z5058 u22 22) u86 86),Z1180,Z1180⟩,⟨Z1966,Z6002,Z1966,Z1966⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R (R Z7423 u16 16) u24 24) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4338 u22 22) u86 86) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1389,(R Z5203 u84 84),Z1389,Z1389⟩,⟨Z2198,Z6609,Z2198,Z2198⟩,⟨(R u127 Z3245 127),Z7496,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z567,(R (R Z4736 u22 22) u86 86),Z567,Z567⟩,⟨(R u93 Z1494 93),(R (R Z5365 u84 84) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),Z6927,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3524,(R (R Z7651 u24 24) u64 64),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z932 u84 84) u86 86),(R Z4938 u84 84),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R u100 Z1850 100),(R Z5601 u106 106),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2575,Z7265,Z2575,Z2575⟩⟩,⟨⟨Z319,(R (R Z4131 u22 22) u86 86),Z319,Z319⟩,⟨(R (R (R Z1249 u84 84) u86 86) u120 120),(R (R Z5081 u84 84) u106 106),(R (R (R Z1249 u84 84) u86 86) u120 120),(R (R (R Z1249 u84 84) u86 86) u120 120)⟩,⟨Z1996,Z6210,Z1996,Z1996⟩,⟨(R u113 Z2928 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z483,Z4399,Z483,Z483⟩,⟨Z1411,Z5230,Z1411,Z1411⟩,⟨Z2235,(R (R (R Z6781 u16 16) u24 24) u80 80),Z2235,Z2235⟩,⟨Z3327,Z7527,Z3327,Z3327⟩⟩,⟨⟨Z599,Z4771,Z599,Z599⟩,⟨(R u29 Z1556 29),(R (R (R Z5424 u22 22) u86 86) u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2397 45),Z6953,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3619,(R (R Z7677 u24 24) u64 64),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3679,(R Z7722 u64 64),(R u65 Z23 65)⟩,⟨Z671,(R (R (R Z4805 u22 22) u86 86) u103 103),Z671,Z671⟩,⟨Z1637,(R (R Z5459 u22 22) u86 86),Z1637,Z1637⟩,⟨Z2475,Z7024,Z2475,Z2475⟩⟩,⟨⟨(R u100 Z174 100),(R Z3946 u106 106),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z993,Z4970,Z993,Z993⟩,⟨(R u100 Z1870 100),(R Z5681 u103 103),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z7335 u24 24),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z354,Z4211,Z354,Z354⟩,⟨Z1335,(R Z5119 u103 103),Z1335,Z1335⟩,⟨(R u100 Z2069 100),(R (R Z6337 u16 16) u80 80),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u127 Z3037 127),(R (R Z7464 u16 16) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z530,Z4531,Z530,Z530⟩,⟨(R u60 Z1433 60),(R Z5292 u106 106),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2275,Z6812,Z2275,Z2275⟩,⟨Z3399,(R Z7574 u24 24),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3719,(R Z7811 u64 64),(R u1 Z40 1)⟩,⟨(R Z746 u16 16),Z4854,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5515,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2513 113),(R Z7083 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z244,Z4032,Z244,Z244⟩,⟨Z1148,Z4997,Z1148,Z1148⟩,⟨Z1943,Z5802,Z1943,Z1943⟩,⟨(R u62 (R u56 Z2748 56) 62),(R (R Z7408 u16 16) u80 80),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z398,(R Z4295 u84 84),Z398,Z398⟩,⟨Z1356,(R Z5172 u106 106),Z1356,Z1356⟩,⟨Z2151,Z6422,Z2151,Z2151⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z554,(R Z4627 u103 103),Z554,Z554⟩,⟨(R u29 Z1474 29),(R (R Z5333 u84 84) u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2318 109),(R Z6838 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3463,(R Z7626 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z87,Z3761,Z87,Z87⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4921 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1782,Z5554,Z1782,Z1782⟩,⟨(R u49 Z2532 49),(R (R Z7195 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4092 u103 103),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1186,Z5062,Z1186,Z1186⟩,⟨Z1971,Z6030,Z1971,Z1971⟩,⟨(R u56 Z2852 56),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4343 u22 22) u86 86) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1393,(R (R Z5211 u22 22) u86 86),Z1393,Z1393⟩,⟨Z2210,(R (R Z6716 u16 16) u80 80),Z2210,Z2210⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7505 u24 24),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨Z574,(R Z4743 u103 103),Z574,Z574⟩,⟨(R u29 Z1501 29),(R (R Z5383 u84 84) u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2338 45),(R (R Z6935 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3566,(R Z7661 u24 24),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3855,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z941,(R (R Z4944 u84 84) u103 103),Z941,Z941⟩,⟨(R u100 Z1854 100),Z5619,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2587 49),(R Z7282 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z323,Z4147,Z323,Z323⟩,⟨(R (R (R Z1253 u84 84) u86 86) u120 120),(R (R Z5090 u22 22) u86 86),(R (R (R Z1253 u84 84) u86 86) u120 120),(R (R (R Z1253 u84 84) u86 86) u120 120)⟩,⟨Z2001,Z6270,Z2001,Z2001⟩,⟨(R Z2942 u125 125),(R (R Z7445 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z496,(R Z4442 u106 106),Z496,Z496⟩,⟨Z1416,(R Z5240 u106 106),Z1416,Z1416⟩,⟨Z2239,(R (R Z6786 u16 16) u80 80),Z2239,Z2239⟩,⟨Z3335,Z7537,Z3335,Z3335⟩⟩,⟨⟨Z606,(R Z4776 u103 103),Z606,Z606⟩,⟨(R u93 Z1581 93),(R (R Z5432 u22 22) u86 86),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z6959 u24 24),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨Z3635,(R Z7685 u24 24),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3684,Z7738,(R u65 Z27 65)⟩,⟨(R Z693 u16 16),(R Z4819 u106 106),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1647,(R (R Z5476 u22 22) u86 86),Z1647,Z1647⟩,⟨(R Z2484 u80 80),(R (R Z7068 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u100 Z182 100),(R (R Z3990 u22 22) u86 86),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1003,Z4974,Z1003,Z1003⟩,⟨(R u109 Z1905 109),(R Z5717 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2708 113),(R (R Z7342 u24 24) u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4223 u103 103),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1343,(R Z5130 u103 103),Z1343,Z1343⟩,⟨Z2083,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2083,Z2083⟩,⟨(R u127 Z3044 127),(R (R Z7468 u16 16) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z537,(R Z4590 u103 103),Z537,Z537⟩,⟨Z1451,(R (R (R Z5314 u22 22) u84 84) u86 86),Z1451,Z1451⟩,⟨(R u45 Z2297 45),(R Z6818 u24 24),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3422,Z7578,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3726,Z7824,(R u1 Z44 1)⟩,⟨Z767,(R (R Z4876 u103 103) u106 106),Z767,Z767⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5524 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2517 113),(R Z7115 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z265,(R (R Z4061 u22 22) u86 86),Z265,Z265⟩,⟨(R Z1170 u24 24),(R Z5021 u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1953,Z5954,Z1953,Z1953⟩,⟨(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R Z7412 u16 16) u80 80),(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R (R Z2784 u86 86) u120 120) u126 126)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4324 u22 22) u86 86),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1360,(R Z5194 u84 84),Z1360,Z1360⟩,⟨Z2158,Z6494,Z2158,Z2158⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R (R Z7487 u16 16) u64 64) u80 80),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z558,(R Z4651 u106 106),Z558,Z558⟩,⟨(R u93 Z1484 93),(R Z5341 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),Z6871,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3489,(R Z7635 u24 24),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z897,Z4925,Z897,Z897⟩,⟨(R Z1789 u36 36),(R Z5566 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2552 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z300,Z4100,Z300,Z300⟩,⟨Z1195,Z5067,Z1195,Z1195⟩,⟨Z1975,Z6114,Z1975,Z1975⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R (R Z7431 u16 16) u24 24) u80 80),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z465,(R (R Z4351 u22 22) u86 86),Z465,Z465⟩,⟨Z1400,(R (R Z5216 u22 22) u86 86),Z1400,Z1400⟩,⟨Z2214,(R Z6736 u24 24),Z2214,Z2214⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R Z7511 u24 24) u64 64),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z581,(R (R Z4753 u22 22) u86 86),Z581,Z581⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5392 u84 84) u103 103),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2364 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3589,(R Z7665 u24 24),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3863,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z959,(R (R Z4952 u22 22) u86 86),Z959,Z959⟩,⟨(R u100 Z1858 100),(R Z5632 u106 106),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u49 Z2591 49),(R (R Z7294 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z331,(R Z4159 u103 103),Z331,Z331⟩,⟨(R u93 Z1286 93),(R (R (R Z5095 u22 22) u86 86) u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2032,(R (R (R Z6302 u16 16) u24 24) u80 80),Z2032,Z2032⟩,⟨(R u62 (R u60 Z2958 60) 62),(R (R Z7451 u16 16) u80 80),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨(R Z507 u106 106),Z4451,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1421,Z5249,Z1421,Z1421⟩,⟨Z2243,(R (R Z6790 u16 16) u80 80),Z2243,Z2243⟩,⟨Z3352,(R Z7551 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R Z613 u80 80),(R Z4786 u84 84),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z5437 u22 22) u86 86),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2446,(R Z6977 u24 24),Z2446,Z2446⟩,⟨Z3642,Z7706,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,Z7713,(R u1 Z5 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z4792 u84 84) u106 106),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1606,(R (R (R Z5447 u22 22) u86 86) u106 106),Z1606,Z1606⟩,⟨(R (R Z2460 u16 16) u64 64),Z6987,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z158,Z3874,Z158,Z158⟩,⟨(R Z983 u84 84),(R (R (R Z4958 u22 22) u86 86) u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u100 Z1863 100),(R Z5656 u106 106),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u113 Z2612 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z347,Z4171,Z347,Z347⟩,⟨Z1307,Z5104,Z1307,Z1307⟩,⟨(R u56 Z2040 56),(R (R Z6314 u16 16) u80 80),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7456 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z512,Z4491,Z512,Z512⟩,⟨(R u60 Z1426 60),(R Z5261 u106 106),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2252 60),Z6795,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3375,(R Z7563 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3706,Z7798,(R u65 Z32 65)⟩,⟨(R Z718 u80 80),Z4833,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1656 u80 80),(R (R (R Z5489 u22 22) u86 86) u106 106),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2506 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4019 u103 103),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u29 Z1056 29),(R Z4984 u106 106),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1925,(R Z5732 u106 106),Z1925,Z1925⟩,⟨(R u113 Z2726 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z383,Z4232,Z383,Z383⟩,⟨Z1348,Z5143,Z1348,Z1348⟩,⟨(R u109 Z2122 109),Z6366,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3060 60),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z544,Z4599,Z544,Z544⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R (R (R Z5320 u22 22) u84 84) u86 86) u106 106),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2303 45),(R Z6823 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3451,(R Z7587 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3738,Z7840,(R u65 Z65 65)⟩,⟨(R Z774 u80 80),(R Z4905 u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1735 u36 36),(R Z5534 u103 103),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2525 49),(R Z7171 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z282,Z4067,Z282,Z282⟩,⟨Z1177,(R Z5037 u106 106),Z1177,Z1177⟩,⟨Z1961,(R Z5982 u24 24),Z1961,Z1961⟩,⟨(R u56 Z2797 56),(R (R Z7420 u16 16) u80 80),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4334 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1384,(R (R Z5200 u84 84) u103 103),Z1384,Z1384⟩,⟨Z2191,Z6546,Z2191,Z2191⟩,⟨(R u127 Z3242 127),Z7492,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z563,Z4733,Z563,Z563⟩,⟨(R u93 Z1490 93),(R (R Z5355 u84 84) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),(R Z6889 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3505,(R (R Z7642 u24 24) u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3823,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z929,Z4931,Z929,Z929⟩,⟨(R u100 Z1847 100),Z5593,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2557 113),Z7209,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z314,(R Z4127 u84 84),Z314,Z314⟩,⟨Z1200,(R Z5077 u84 84),Z1200,Z1200⟩,⟨Z1986,Z6178,Z1986,Z1986⟩,⟨(R u49 Z2913 49),(R (R Z7436 u16 16) u80 80),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z476,(R Z4390 u103 103),Z476,Z476⟩,⟨Z1408,(R Z5227 u103 103),Z1408,Z1408⟩,⟨Z2224,(R (R Z6764 u16 16) u80 80),Z2224,Z2224⟩,⟨Z3321,Z7522,Z3321,Z3321⟩⟩,⟨⟨Z593,(R Z4768 u84 84),Z593,Z593⟩,⟨(R (R Z1552 u86 86) u126 126),(R (R Z5420 u22 22) u86 86),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u45 Z2386 45),Z6949,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3615,(R Z7673 u24 24),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3674,Z7719,(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4801 u22 22) u86 86),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z5456 u22 22) u86 86) u103 103),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2469,Z7017,Z2469,Z2469⟩⟩,⟨⟨(R Z166 u36 36),Z3878,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z988,Z4966,Z988,Z988⟩,⟨(R u100 Z1867 100),Z5674,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u113 Z2616 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z351 u103 103),Z4203,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1327,Z5109,Z1327,Z1327⟩,⟨(R u56 Z2050 56),(R (R Z6326 u16 16) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2999,(R (R Z7461 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z524,(R Z4524 u103 103),Z524,Z524⟩,⟨Z1430,(R (R Z5285 u103 103) u106 106),Z1430,Z1430⟩,⟨(R u60 Z2261 60),(R Z6805 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3393,(R Z7571 u24 24),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3715,Z7803,(R u1 Z37 1)⟩,⟨Z722,Z4850,Z722,Z722⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5512,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2510 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4027,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1083 93),Z4993,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1936,(R Z5791 u103 103),Z1936,Z1936⟩,⟨(R u56 Z2737 56),(R (R Z7405 u16 16) u80 80),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z391,(R Z4260 u84 84),Z391,Z391⟩,⟨Z1353,(R (R Z5165 u103 103) u106 106),Z1353,Z1353⟩,⟨Z2144,Z6406,Z2144,Z2144⟩,⟨(R u60 Z3067 60),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z548,(R (R Z4621 u103 103) u106 106),Z548,Z548⟩,⟨(R u29 Z1470 29),(R Z5328 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2314 109),(R (R Z6828 u24 24) u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3458,Z7618,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,(R Z7847 u64 64),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4909,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u100 Z1751 100),(R Z5551 u103 103),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2529 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z291,Z4088,Z291,Z291⟩,⟨Z1181,Z5059,Z1181,Z1181⟩,⟨Z1967,Z6006,Z1967,Z1967⟩,⟨(R u56 Z2841 56),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4340 u22 22) u86 86) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1390,(R (R Z5208 u22 22) u86 86),Z1390,Z1390⟩,⟨Z2199,Z6630,Z2199,Z2199⟩,⟨(R u127 Z3254 127),Z7498,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z568,Z4737,Z568,Z568⟩,⟨(R u93 Z1496 93),(R Z5367 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6932 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3536,(R Z7653 u24 24),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z933 u84 84),(R Z4939 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u100 Z1851 100),Z5603,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2576 49),Z7275,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z320,(R (R Z4132 u22 22) u86 86),Z320,Z320⟩,⟨(R (R (R Z1250 u84 84) u86 86) u120 120),(R Z5083 u84 84),(R (R (R Z1250 u84 84) u86 86) u120 120),(R (R (R Z1250 u84 84) u86 86) u120 120)⟩,⟨Z1998,(R (R Z6234 u16 16) u80 80),Z1998,Z1998⟩,⟨(R u113 Z2933 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z486,Z4427,Z486,Z486⟩,⟨Z1412,Z5236,Z1412,Z1412⟩,⟨Z2236,(R (R Z6782 u16 16) u80 80),Z2236,Z2236⟩,⟨Z3328,Z7532,Z3328,Z3328⟩⟩,⟨⟨Z600,Z4772,Z600,Z600⟩,⟨(R u29 Z1565 29),(R (R Z5425 u22 22) u86 86),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2409 109),Z6954,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3620,(R Z7678 u24 24),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3680,Z7723,(R u65 Z24 65)⟩,⟨Z688,(R (R (R Z4806 u22 22) u86 86) u106 106),Z688,Z688⟩,⟨Z1641,(R (R (R Z5473 u22 22) u86 86) u103 103),Z1641,Z1641⟩,⟨Z2478,(R Z7026 u64 64),Z2478,Z2478⟩⟩,⟨⟨(R u100 Z176 100),Z3975,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z997,(R Z4971 u103 103),Z997,Z997⟩,⟨Z1871,(R Z5682 u103 103),Z1871,Z1871⟩,⟨(R u60 (R u56 Z2639 56) 60),(R Z7336 u24 24),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z357,Z4212,Z357,Z357⟩,⟨Z1336,(R Z5120 u106 106),Z1336,Z1336⟩,⟨Z2071,(R (R Z6338 u16 16) u80 80),Z2071,Z2071⟩,⟨(R u127 Z3038 127),(R (R Z7465 u16 16) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z531,Z4532,Z531,Z531⟩,⟨Z1440,(R Z5293 u106 106),Z1440,Z1440⟩,⟨(R u100 Z2277 100),Z6813,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3410,(R Z7575 u24 24),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3721,Z7820,(R u1 Z41 1)⟩,⟨(R Z747 u16 16),(R Z4868 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5516,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2514 113),(R Z7095 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z247,Z4051,Z247,Z247⟩,⟨Z1160,Z5003,Z1160,Z1160⟩,⟨Z1945,(R (R Z5817 u103 103) u106 106),Z1945,Z1945⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7409 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4318 u22 22) u86 86),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1357,(R Z5173 u106 106),Z1357,Z1357⟩,⟨Z2152,Z6426,Z2152,Z2152⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7484 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z555,(R Z4628 u103 103),Z555,Z555⟩,⟨(R u29 Z1475 29),(R Z5334 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2319 109),(R Z6862 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3464,(R Z7629 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z88,Z3762,Z88,Z88⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4922 u22 22) u86 86),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1783,(R (R Z5559 u103 103) u106 106),Z1783,Z1783⟩,⟨(R u113 Z2549 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4095 u106 106),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1187,Z5064,Z1187,Z1187⟩,⟨Z1972,Z6058,Z1972,Z1972⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R (R Z7428 u16 16) u24 24) u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z455,(R (R (R Z4344 u22 22) u86 86) u106 106),Z455,Z455⟩,⟨Z1394,(R (R Z5213 u22 22) u86 86),Z1394,Z1394⟩,⟨Z2211,(R Z6719 u24 24),Z2211,Z2211⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7506 u24 24),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z575,(R Z4744 u106 106),Z575,Z575⟩,⟨(R u29 Z1503 29),(R Z5384 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6936 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3570,(R Z7662 u24 24),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3859,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z942,(R (R Z4945 u84 84) u106 106),Z942,Z942⟩,⟨(R u100 Z1855 100),(R (R Z5625 u103 103) u106 106),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u49 Z2588 49),(R Z7291 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z325,Z4148,Z325,Z325⟩,⟨(R u29 Z1255 29),(R (R Z5091 u22 22) u86 86),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2002,(R (R Z6294 u16 16) u80 80),Z2002,Z2002⟩,⟨Z2946,(R (R Z7446 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z497,(R Z4443 u106 106),Z497,Z497⟩,⟨(R u60 Z1417 60),Z5241,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2240,(R (R Z6787 u16 16) u80 80),Z2240,Z2240⟩,⟨Z3337,Z7546,Z3337,Z3337⟩⟩,⟨⟨Z607,(R Z4777 u106 106),Z607,Z607⟩,⟨(R u93 Z1582 93),(R (R Z5434 u22 22) u86 86),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2421 109),(R Z6971 u24 24),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3637,(R (R Z7686 u24 24) u64 64),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3686,(R Z7740 u64 64),(R u65 Z28 65)⟩,⟨(R Z694 u16 16),Z4821,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1650,(R (R (R (R Z5481 u22 22) u86 86) u103 103) u106 106),Z1650,Z1650⟩,⟨(R Z2485 u80 80),(R (R Z7069 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u100 Z185 100),(R (R Z3991 u22 22) u86 86),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1004,Z4979,Z1004,Z1004⟩,⟨(R u109 Z1906 109),(R Z5718 u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2713 113),(R Z7382 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4224 u103 103),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1344,Z5132,Z1344,Z1344⟩,⟨(R u45 Z2084 45),Z6350,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3049 u124 124),(R (R Z7469 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z539,(R Z4591 u103 103),Z539,Z539⟩,⟨(R Z1460 u84 84),(R (R (R Z5315 u22 22) u84 84) u86 86),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2298 45),(R Z6819 u24 24),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3427,Z7582,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3729,(R Z7826 u64 64),(R u1 Z45 1)⟩,⟨Z768,(R Z4877 u103 103),Z768,Z768⟩,⟨Z1712,(R Z5525 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2518 113),(R Z7151 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z269,(R (R Z4062 u22 22) u86 86),Z269,Z269⟩,⟨(R Z1171 u24 24),Z5024,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1954,Z5958,Z1954,Z1954⟩,⟨(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R Z7414 u16 16) u80 80),(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R (R Z2786 u86 86) u120 120) u126 126)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4326 u22 22) u86 86),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1362,(R Z5195 u84 84),Z1362,Z1362⟩,⟨Z2159,Z6502,Z2159,Z2159⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z559,(R Z4652 u106 106),Z559,Z559⟩,⟨(R u93 Z1485 93),(R (R Z5345 u84 84) u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),(R Z6873 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3495,(R Z7637 u24 24),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3767,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z898,Z4926,Z898,Z898⟩,⟨(R u100 Z1800 100),(R Z5567 u106 106),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2553 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z302,Z4103,Z302,Z302⟩,⟨Z1196,Z5068,Z1196,Z1196⟩,⟨Z1976,Z6126,Z1976,Z1976⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R (R Z7432 u16 16) u24 24) u80 80),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z470,(R (R Z4352 u22 22) u86 86),Z470,Z470⟩,⟨Z1401,(R (R Z5217 u22 22) u86 86),Z1401,Z1401⟩,⟨Z2218,(R (R Z6749 u16 16) u80 80),Z2218,Z2218⟩,⟨Z3317,Z7513,Z3317,Z3317⟩⟩,⟨⟨Z585,Z4755,Z585,Z585⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5398 u84 84) u106 106),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R Z2381 u106 106) u126 126),(R (R Z6944 u16 16) u80 80),(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,⟨Z3591,(R (R Z7666 u24 24) u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3864,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z960,(R (R Z4953 u22 22) u86 86),Z960,Z960⟩,⟨(R u100 Z1859 100),(R Z5633 u106 106),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2602 113),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z332,(R Z4160 u103 103),Z332,Z332⟩,⟨(R u93 Z1287 93),(R (R Z5096 u22 22) u86 86),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 Z2033 56),(R (R Z6306 u16 16) u80 80),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u62 (R u60 Z2959 60) 62),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨(R Z508 u106 106),Z4452,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u60 Z1422 60),(R Z5250 u103 103),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u60 Z2245 60),(R (R Z6791 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3355,Z7552,Z3355,Z3355⟩⟩,⟨⟨(R Z614 u80 80),(R Z4787 u84 84),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5438 u22 22) u86 86),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R Z2456 u64 64),(R Z6978 u24 24),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3644,Z7707,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3665,Z7715,(R u1 Z12 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4794 u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5448 u22 22) u86 86),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6989,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R Z163 u36 36),Z3875,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z984 u84 84),(R (R (R Z4959 u22 22) u86 86) u106 106),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u100 Z1864 100),Z5658,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2613 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4194 u22 22) u86 86),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1317,Z5106,Z1317,Z1317⟩,⟨(R u56 Z2044 56),(R (R Z6318 u16 16) u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z7458 u16 16) u80 80),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z518,Z4519,Z518,Z518⟩,⟨Z1427,(R Z5277 u103 103),Z1427,Z1427⟩,⟨(R u60 Z2254 60),Z6800,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3382,(R Z7567 u24 24),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,Z7800,(R u65 Z34 65)⟩,⟨(R Z719 u80 80),Z4840,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1657 u80 80),(R (R Z5494 u22 22) u86 86),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2507 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4020 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1057 29),Z4985,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1930,(R Z5733 u106 106),Z1930,Z1930⟩,⟨(R Z2731 u125 125),(R (R Z7402 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z385,Z4235,Z385,Z385⟩,⟨Z1349,(R Z5157 u103 103),Z1349,Z1349⟩,⟨(R u109 Z2128 109),Z6374,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3061 60),(R (R Z7474 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z545,Z4602,Z545,Z545⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R (R Z5321 u22 22) u84 84) u86 86),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2306 45),(R Z6824 u24 24),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3452,(R Z7611 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,(R Z7841 u64 64),(R u65 Z66 65)⟩,⟨Z776,(R (R Z4906 u22 22) u86 86),Z776,Z776⟩,⟨(R Z1736 u36 36),(R Z5535 u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2526 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z284,Z4075,Z284,Z284⟩,⟨Z1178,Z5042,Z1178,Z1178⟩,⟨Z1962,Z5986,Z1962,Z1962⟩,⟨(R u127 Z2828 127),(R (R Z7421 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4335 u22 22) u86 86),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1385,(R (R Z5201 u84 84) u106 106),Z1385,Z1385⟩,⟨Z2194,Z6578,Z2194,Z2194⟩,⟨(R u127 Z3243 127),Z7494,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨Z564,Z4734,Z564,Z564⟩,⟨(R u93 Z1491 93),(R Z5358 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6902 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3506,(R Z7646 u24 24),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3826,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z930 u84 84) u86 86),Z4932,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨(R u100 Z1848 100),Z5599,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2558 113),Z7245,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z315,(R Z4128 u84 84),Z315,Z315⟩,⟨Z1235,(R Z5079 u84 84),Z1235,Z1235⟩,⟨Z1987,Z6182,Z1987,Z1987⟩,⟨(R u113 Z2921 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z477,(R Z4391 u103 103),Z477,Z477⟩,⟨Z1409,(R Z5228 u106 106),Z1409,Z1409⟩,⟨Z2225,(R (R Z6779 u16 16) u80 80),Z2225,Z2225⟩,⟨Z3323,Z7524,Z3323,Z3323⟩⟩,⟨⟨Z594,(R (R Z4769 u22 22) u86 86),Z594,Z594⟩,⟨(R u29 Z1554 29),(R (R Z5422 u22 22) u86 86),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2393 45),Z6950,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3616,(R Z7674 u24 24),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,Z7720,(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4802 u22 22) u86 86),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z5457 u22 22) u86 86) u106 106),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2472,Z7019,Z2472,Z2472⟩⟩,⟨⟨(R Z167 u36 36),Z3879,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z991,Z4967,Z991,Z991⟩,⟨(R u100 Z1868 100),Z5675,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2617 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4207,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1330,Z5116,Z1330,Z1330⟩,⟨(R Z2052 u36 36),(R (R Z6329 u16 16) u80 80),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u60 Z3009 60),(R (R Z7462 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z525,(R Z4527 u106 106),Z525,Z525⟩,⟨(R u60 Z1431 60),(R Z5286 u103 103),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R Z2264 u36 36),(R Z6806 u24 24),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3394,(R Z7572 u24 24),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,Z7806,(R u1 Z38 1)⟩,⟨Z724,(R Z4851 u103 103),Z724,Z724⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5513 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4028,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1088 93),(R Z4994 u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1937,(R Z5796 u106 106),Z1937,Z1937⟩,⟨(R u62 (R u56 Z2745 56) 62),(R (R Z7406 u16 16) u80 80),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z392,(R Z4277 u84 84),Z392,Z392⟩,⟨Z1354,(R Z5166 u103 103),Z1354,Z1354⟩,⟨Z2145,Z6410,Z2145,Z2145⟩,⟨(R u60 Z3068 60),(R (R Z7480 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z550,(R (R Z4623 u103 103) u106 106),Z550,Z550⟩,⟨(R u29 Z1471 29),(R Z5329 u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2315 109),Z6833,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3460,Z7620,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R Z7852 u64 64),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4913 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1763 u106 106),(R Z5552 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2530 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4089 u103 103),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1182,Z5060,Z1182,Z1182⟩,⟨Z1968,Z6014,Z1968,Z1968⟩,⟨(R u56 Z2843 56),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4341 u22 22) u86 86) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1391,(R (R Z5209 u22 22) u86 86),Z1391,Z1391⟩,⟨Z2204,Z6658,Z2204,Z2204⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7500 u64 64),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z569,Z4739,Z569,Z569⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5368 u84 84),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2336 45),(R (R Z6933 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3543,(R Z7654 u24 24),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3831,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z934 u86 86),(R Z4940 u84 84),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u100 Z1852 100),(R Z5617 u103 103),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u49 Z2578 49),(R Z7277 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z321,Z4139,Z321,Z321⟩,⟨(R (R Z1251 u86 86) u120 120),(R (R Z5088 u22 22) u86 86),(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨Z1999,Z6237,Z1999,Z1999⟩,⟨(R u113 Z2934 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z488,Z4428,Z488,Z488⟩,⟨Z1413,Z5238,Z1413,Z1413⟩,⟨Z2237,(R (R Z6784 u16 16) u80 80),Z2237,Z2237⟩,⟨Z3331,Z7533,Z3331,Z3331⟩⟩,⟨⟨Z601,Z4773,Z601,Z601⟩,⟨(R u29 Z1567 29),(R (R Z5426 u22 22) u86 86),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6955,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3632,(R Z7679 u24 24),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3682,Z7724,(R u65 Z25 65)⟩,⟨Z689,(R (R Z4807 u22 22) u86 86),Z689,Z689⟩,⟨Z1643,(R (R (R Z5474 u22 22) u86 86) u106 106),Z1643,Z1643⟩,⟨Z2482,Z7028,Z2482,Z2482⟩⟩,⟨⟨Z178,Z3983,Z178,Z178⟩,⟨Z998,(R Z4972 u106 106),Z998,Z998⟩,⟨(R u45 Z1873 45),(R Z5688 u106 106),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u60 (R u56 Z2646 56) 60),(R Z7338 u24 24),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z360,Z4217,Z360,Z360⟩,⟨Z1337,Z5121,Z1337,Z1337⟩,⟨(R u100 Z2074 100),(R (R Z6341 u16 16) u80 80),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u127 Z3042 127),(R (R Z7466 u16 16) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z534,Z4535,Z534,Z534⟩,⟨Z1442,Z5298,Z1442,Z1442⟩,⟨(R u100 Z2286 100),Z6815,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3417,(R Z7576 u24 24),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3722,Z7821,(R u1 Z42 1)⟩,⟨(R Z748 u16 16),(R Z4869 u106 106),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5521,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2515 113),(R Z7107 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z249,Z4055,Z249,Z249⟩,⟨Z1165,(R Z5004 u103 103),Z1165,Z1165⟩,⟨Z1946,(R Z5823 u103 103),Z1946,Z1946⟩,⟨(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (R Z2782 u86 86) u120 120) u126 126)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4319 u22 22) u86 86),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1358,Z5178,Z1358,Z1358⟩,⟨Z2156,(R Z6450 u24 24),Z2156,Z2156⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z556,(R Z4631 u103 103),Z556,Z556⟩,⟨(R u29 Z1478 29),(R Z5335 u84 84),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2321 109),(R Z6868 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3467,(R Z7633 u24 24),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4923,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1787 u36 36),(R Z5560 u103 103),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2550 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4096 u106 106),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1190,(R Z5065 u103 103),Z1190,Z1190⟩,⟨Z1973,Z6070,Z1973,Z1973⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R (R Z7429 u16 16) u24 24) u80 80),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z459,(R (R Z4349 u22 22) u86 86),Z459,Z459⟩,⟨Z1395,(R (R (R Z5214 u22 22) u86 86) u103 103),Z1395,Z1395⟩,⟨Z2212,Z6726,Z2212,Z2212⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7507 u24 24),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z579,Z4745,Z579,Z579⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R (R Z5390 u84 84) u103 103) u106 106),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2357 109),(R (R Z6938 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3572,(R Z7663 u24 24),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3860,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z943,(R Z4946 u84 84),Z943,Z943⟩,⟨(R u100 Z1856 100),(R Z5626 u103 103),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u49 Z2589 49),(R Z7292 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z328,Z4155,Z328,Z328⟩,⟨Z1278,(R (R Z5093 u22 22) u86 86),Z1278,Z1278⟩,⟨Z2003,(R (R Z6298 u16 16) u80 80),Z2003,Z2003⟩,⟨(R u62 (R u60 Z2947 60) 62),(R (R Z7448 u16 16) u80 80),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z499,(R Z4444 u106 106),Z499,Z499⟩,⟨Z1419,Z5242,Z1419,Z1419⟩,⟨Z2241,(R (R Z6788 u16 16) u80 80),Z2241,Z2241⟩,⟨Z3339,Z7548,Z3339,Z3339⟩⟩,⟨⟨Z611,Z4779,Z611,Z611⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R (R Z5435 u22 22) u86 86) u103 103),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z6974 u24 24),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,⟨Z3639,(R (R Z7687 u24 24) u64 64),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3688,Z7745,(R u65 Z29 65)⟩,⟨(R Z695 u16 16),Z4826,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1653 u80 80),(R (R (R Z5482 u22 22) u86 86) u103 103),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2486 u80 80),(R (R (R Z7070 u16 16) u24 24) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z3992 u22 22) u86 86),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1005,Z4980,Z1005,Z1005⟩,⟨(R u109 Z1917 109),Z5719,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2714 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4227 u106 106),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1345,Z5139,Z1345,Z1345⟩,⟨(R u45 Z2090 45),Z6358,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u60 Z3054 60),(R (R Z7470 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z541,(R Z4592 u103 103),Z541,Z541⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R (R Z5316 u22 22) u84 84) u86 86),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2299 45),(R Z6820 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3433,Z7583,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,Z7830,(R u65 Z62 65)⟩,⟨(R Z771 u80 80),(R Z4878 u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1729,Z5526,Z1729,Z1729⟩,⟨(R u113 Z2519 113),(R Z7162 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4063 u22 22) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1172 u24 24),(R (R Z5029 u103 103) u106 106),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1956,(R (R Z5970 u16 16) u80 80),Z1956,Z1956⟩,⟨Z2787,(R (R Z7415 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z406,(R (R Z4327 u22 22) u86 86),Z406,Z406⟩,⟨Z1368,(R Z5196 u84 84),Z1368,Z1368⟩,⟨Z2160,Z6506,Z2160,Z2160⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7489 u24 24),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z560,(R Z4655 u106 106),Z560,Z560⟩,⟨(R u93 Z1486 93),(R Z5347 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6877 u64 64),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3496,(R Z7638 u24 24),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3771,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z906 u22 22),Z4928,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R Z1817 u103 103),Z5587,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2554 113),Z7205,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z308,Z4104,Z308,Z308⟩,⟨Z1197,(R (R (R Z5073 u22 22) u84 84) u86 86),Z1197,Z1197⟩,⟨Z1981,Z6138,Z1981,Z1981⟩,⟨(R u49 Z2895 49),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z471,Z4374,Z471,Z471⟩,⟨Z1402,Z5223,Z1402,Z1402⟩,⟨Z2219,(R Z6752 u24 24),Z2219,Z2219⟩,⟨Z3318,Z7515,Z3318,Z3318⟩⟩,⟨⟨(R Z588 u16 16),Z4757,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1527 93),(R Z5403 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2382,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2382,Z2382⟩,⟨Z3595,(R Z7670 u24 24),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z139,Z3866,Z139,Z139⟩,⟨Z962,(R (R Z4954 u22 22) u86 86),Z962,Z962⟩,⟨(R u100 Z1860 100),Z5638,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2603 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z334,(R Z4163 u106 106),Z334,Z334⟩,⟨(R u93 Z1292 93),(R (R Z5097 u22 22) u86 86),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2034,(R (R Z6309 u16 16) u80 80),Z2034,Z2034⟩,⟨(R u60 Z2962 60),(R (R Z7453 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z509 u106 106),Z4472,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u60 Z1423 60),Z5253,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2246,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2246,Z2246⟩,⟨Z3357,Z7554,Z3357,Z3357⟩⟩,⟨⟨Z615,(R Z4788 u84 84),Z615,Z615⟩,⟨(R u93 Z1593 93),(R (R Z5443 u22 22) u86 86),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2457 u16 16),(R Z6979 u24 24),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3645,Z7708,Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32757 ok32757)
