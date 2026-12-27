import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s23613 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107215269134364) (lf 57349) (lf 57349)) (node (lf 3825508361) (lf 7527172407557188288576) (lf 3825508361) (lf 3825508361)) (node (lf 57730333745161) (lf 8707610875103090622472) (lf 57730333745161) (lf 57730333745161)) (node (lf 1958119) (lf 882806687403638840) (lf 1958119) (lf 1958119))) (node (node (lf 110511187370119) (lf 9371630615761105649680) (lf 110511187370119) (lf 110511187370119)) (node (lf 1482805) (lf 1107970729880502284) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 8707610877302113878028) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056435) (lf 9002983994349209714758) (lf 2056435) (lf 2056435))) (node (node (lf 10134659219) (lf 864774695634042904) (lf 10134659219) (lf 10134659219)) (node (lf 3825639449) (lf 1130531060959739942) (lf 3825639449) (lf 3825639449)) (node (lf 1827019) (lf 1153003977911222292) (lf 1827019) (lf 1827019)) (lf 3457321)) (node (node (lf 972861642219094152) (lf 112155823800348) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1441187619047702584) (lf 1130534362850115672) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315726437) (lf 8560118002699601379364) (lf 7315726437) (lf 7315726437)) (lf 3162467))) (node (node (node (lf 1597579) (lf 918841537910636588) (lf 1597579) (lf 1597579)) (node (lf 11068316684945203691532) (lf 1008918473160163404) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1044953874296242312) (lf 891787498379329544) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7986913395) (lf 140749837041720) (lf 7986913395) (lf 7986913395))) (node (node (lf 1155085) (lf 7527046280379342618640) (lf 1155085) (lf 1155085)) (node (lf 101716973625493) (lf 1130534357884059662) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748167) (lf 1153029266142167052) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445881521099197104318) (lf 1108015258624950352) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 83572884127876) (lf 8265006119719660945432) (lf 83572884127876) (lf 83572884127876)) (node (lf 417835) (lf 1044936279022436408) (lf 417835) (lf 417835)) (node (lf 6241820701) (lf 891794095449096212) (lf 6241820701) (lf 6241820701)) (lf 3424567)) (node (node (lf 204817) (lf 7084369473998944649260) (lf 204817) (lf 204817)) (node (lf 1728707) (lf 1099008061853302892) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 9002902910864219226148) (lf 15369543845) (lf 15369543845)) (lf 3391869))) (node (node (node (lf 11074117765) (lf 1008913531800387648) (lf 11074117765) (lf 11074117765)) (node (lf 11142112669538808283150) (lf 85221278613512) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130305886871749) (lf 8707908112678497615880) (lf 130305886871749) (lf 130305886871749)) (node (lf 134706416615604) (lf 8560181070686570725444) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 7527046280383705464964) (lf 7896017190651223769104) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93694038668630720082395158) (lf 1044920335768289302) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973401685) (lf 6051207674188580175886) (lf 5973401685) (lf 5973401685)) (node (lf 3178761) (lf 1153055660595642472) (lf 3178761) (lf 3178761))) (node (node (lf 963870386017198226) (lf 810743593928343580) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1548349) (lf 1130533261996294212) (lf 1548349) (lf 1548349)) (node (lf 1827031) (lf 8781388851895389683734) (lf 1827031) (lf 1827031)) (lf 3227973)) (node (node (lf 303139) (lf 7527136368864564609070) (lf 303139) (lf 303139)) (node (lf 12027736550504451858498) (lf 630578719991365640) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577847527) (lf 9003056033251550101540) (lf 16577847527) (lf 16577847527)) (lf 107212047613968))) (node (node (node (lf 10134560903) (lf 123156241842260) (lf 10134560903) (lf 10134560903)) (node (lf 1581231) (lf 1130484879725854732) (lf 1581231) (lf 1581231)) (node (lf 1071978770662473870) (lf 6789077436038792790028) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1144050110474928310) (lf 8707908145663846449220) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 44531361898509) (lf 900799095949033488) (lf 44531361898509) (lf 44531361898509)) (node (lf 135801968320663) (lf 1130531060825522212) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622395033) (lf 7969876223440722624526) (lf 123709622395033) (lf 123709622395033)) (lf 3277079)) (node (node (lf 48929945329673) (lf 900819985864507420) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362592303) (lf 1130538759688732742) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 9076861016248450646038) (lf 1892581) (lf 1892581)) (lf 3424597)) (node (node (lf 8412526040113556504708) (lf 918833285667848244) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 1153002877594271752) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234301610) (lf 7969885243834116915238) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 107212584484888)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10939432988) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333096278577676296) (lf 9371846814931498893376) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 128107668906183) (lf 7969822176946659196936) (lf 128107668906183) (lf 128107668906183)) (node (lf 17114718439) (lf 9002893914660080746552) (lf 17114718439) (lf 17114718439))) (node (node (lf 110511187435657) (lf 819734300642738192) (lf 110511187435657) (lf 110511187435657)) (node (lf 64324987412517) (lf 698139315632504846) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632852) (lf 7305739392490930634764) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 208914994659388) (lf 9076843028238220197958) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 46730922074131) (lf 963853888912588824) (lf 46730922074131) (lf 46730922074131)) (node (lf 466969) (lf 1098969578946330662) (lf 466969) (lf 466969)) (node (lf 2056403) (lf 7305649324896429572116) (lf 2056403) (lf 2056403)) (lf 3457325)) (node (node (lf 1269907) (lf 117653516222492) (lf 1269907) (lf 1269907)) (node (lf 12953559225) (lf 140754334449752) (lf 12953559225) (lf 12953559225)) (node (lf 7315693637) (lf 1153022670682914852) (lf 7315693637) (lf 7315693637)) (lf 3342691))) (node (node (node (lf 872488965) (lf 864790095440904244) (lf 872488965) (lf 872488965)) (node (lf 11611234445) (lf 698136016694919176) (lf 11611234445) (lf 11611234445)) (node (lf 1925323) (lf 9002902895471056437256) (lf 1925323) (lf 1925323)) (node (lf 16443662515) (lf 9076770962947600744504) (lf 16443662515) (lf 16443662515))) (node (node (lf 42334217707533) (lf 9371720687753653223440) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002857885867424759972) (lf 747682760227078164) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441649815) (lf 1062926485121794060) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304358772929) (lf 8707908156658962727000) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 98966248267908) (lf 1008889885857841176) (lf 98966248267908) (lf 98966248267908)) (node (lf 1548459) (lf 1130534360702631992) (lf 1548459) (lf 1548459)) (node (lf 15101305037) (lf 9076770943156391444500) (lf 15101305037) (lf 15101305037)) (lf 3440955)) (node (node (lf 794641) (lf 7896071249239915102252) (lf 794641) (lf 794641)) (node (lf 97926090784102505085681668) (lf 140754334613612) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274567) (lf 1044925280483409956) (lf 7047274567) (lf 7047274567)) (lf 3506557))) (node (node (node (lf 13221798021) (lf 918844280247222307) (lf 13221798021) (lf 13221798021)) (node (lf 11745452199) (lf 1044920334828765192) (lf 11745452199) (lf 11745452199)) (node (lf 1062962225558880396) (lf 9076861008551869251592) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023543) (lf 1153030369411907652) (lf 2023543) (lf 2023543))) (node (node (lf 1171471) (lf 7379517363785671557136) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 140754333909014) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288981) (lf 7305649321597894688782) (lf 6510288981) (lf 6510288981)) (node (lf 3178765) (lf 1153055660864077932) (lf 3178765) (lf 3178765))) (node (node (lf 1253401) (lf 918829986595848220) (lf 1253401) (lf 1253401)) (node (lf 4094074925) (lf 1107993270875504708) (lf 4094074925) (lf 4094074925)) (node (lf 6510321745) (lf 9076626829067826954262) (lf 6510321745) (lf 6510321745)) (lf 3211591)) (node (node (lf 1351843) (lf 918829987132964910) (lf 1351843) (lf 1351843)) (node (lf 14430052551) (lf 1152998479547695112) (lf 14430052551) (lf 14430052551)) (node (lf 16577781927) (lf 1153051257985663012) (lf 16577781927) (lf 16577781927)) (lf 810737552788455440))) (node (node (node (lf 11208351879) (lf 1144037459110920259) (lf 11208351879) (lf 11208351879)) (node (lf 1417361) (lf 828747552983023628) (lf 1417361) (lf 1417361)) (node (lf 1513262256791060552) (lf 6789140486433576091660) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 7986815065) (lf 9076861041537218084932) (lf 7986815065) (lf 7986815065))) (node (node (lf 1140957193) (lf 918813494458548240) (lf 1140957193) (lf 1140957193)) (node (lf 9076626847213796245654) (lf 140748495478820) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008925627905540248) (lf 7969885230639977381902) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3522845)) (node (node (lf 48932092846089) (lf 1144014369366392860) (lf 48932092846089) (lf 48932092846089)) (node (lf 516151) (lf 138004279394384) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 7305658340891777351716) (lf 1876131) (lf 1876131)) (lf 3424599)) (node (node (lf 88859811120685952352403462) (lf 1144013269855010868) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745223) (lf 6125057697579801018376) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315497005) (lf 140748629082150) (lf 7315497005) (lf 7315497005)) (lf 918841536568459288)))) (node (node (node (node (lf 1335429) (lf 117658683621404) (lf 1335429) (lf 1335429)) (node (lf 3154485291) (lf 963875879145603136) (lf 3154485291) (lf 3154485291)) (node (lf 119310502109321) (lf 7305793433487435923464) (lf 119310502109321) (lf 119310502109321)) (node (lf 17248936169) (lf 8560181064089500958776) (lf 17248936169) (lf 17248936169))) (node (node (lf 900803498022609030) (lf 79170474573840) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 93091568025198314593337380) (lf 882790748645785614) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 8707691942095406694412) (lf 1761367) (lf 1761367)) (node (lf 1720444884563509310) (lf 1044953867785797712) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 46732801187861) (lf 774702704428941336) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115288703129) (lf 140754334040102) (lf 106115288703129) (lf 106115288703129)) (node (lf 9224371956932425629850) (lf 7231871355800711905300) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3440943)) (node (node (lf 188431) (lf 1144031961552699420) (lf 188431) (lf 188431)) (node (lf 1153027620231151800) (lf 1130534363923857512) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 8560172045895129923620) (lf 16443580645) (lf 16443580645)) (lf 3482023))) (node (node (node (lf 1409392645) (lf 918841539252813888) (lf 1409392645) (lf 1409392645)) (node (lf 15906218149) (lf 738675560167014408) (lf 15906218149) (lf 15906218149)) (node (lf 59928820162635) (lf 1044909887320621064) (lf 59928820162635) (lf 59928820162635)) (node (lf 958579) (lf 9003074058645175894072) (lf 958579) (lf 958579))) (node (node (lf 81000834017453136398098436) (lf 783705505637187600) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 9002857885867424645268) (lf 1044920335634071572) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8191327264458147414166) (lf 1153040261258608652) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3187075) (lf 9003074076237361938520) (lf 3187075) (lf 3187075))) (node (node (lf 84023517546404981246148614) (lf 819749693805658140) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564843) (lf 1130512371275055172) (lf 1564843) (lf 1564843)) (node (lf 8523620447) (lf 6125057705276382412822) (lf 8523620447) (lf 8523620447)) (lf 3375425)) (node (node (lf 4362313745) (lf 8265060173910305767468) (lf 4362313745) (lf 4362313745)) (node (lf 112713432342661) (lf 140754334695542) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927719) (lf 1107975676206120996) (lf 7449927719) (lf 7449927719)) (lf 3408255))) (node (node (node (lf 4764803079) (lf 963880282359513160) (lf 4764803079) (lf 4764803079)) (node (lf 11745419407) (lf 1130534357481406472) (lf 11745419407) (lf 11745419407)) (node (lf 14966907023) (lf 7231763265011608305676) (lf 14966907023) (lf 14966907023)) (node (lf 140204310421687) (lf 1098986069003206724) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 9731956875) (lf 8264961079325340647440) (lf 9731956875) (lf 9731956875)) (node (lf 105015777091751) (lf 1130504672546062372) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288969) (lf 8707601871202370748430) (lf 6510288969) (lf 6510288969)) (lf 3326221)) (node (node (lf 48929945346069) (lf 864790088797028380) (lf 48929945346069) (lf 48929945346069)) (node (lf 499757) (lf 972886381565771846) (lf 499757) (lf 499757)) (node (lf 141302345474265) (lf 1153029266813255702) (lf 141302345474265) (lf 141302345474265)) (lf 3342663)) (node (node (lf 1351717) (lf 7084369478396991160372) (lf 1351717) (lf 1351717)) (node (lf 15503909063) (lf 8707502788712033533960) (lf 15503909063) (lf 15503909063)) (node (lf 860233) (lf 7969822193439333613606) (lf 860233) (lf 860233)) (lf 918841536031588368))) (node (node (node (lf 13356032135) (lf 6641512492847125954576) (lf 13356032135) (lf 13356032135)) (node (lf 3691421747) (lf 1130512367516958732) (lf 3691421747) (lf 3691421747)) (node (lf 1513262256791027728) (lf 7969732107153134878732) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 7852597305) (lf 1153056757691367492) (lf 7852597305) (lf 7852597305))) (node (node (lf 79724190736521) (lf 963849490866536464) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655861) (lf 882796796832153638) (lf 3825655861) (lf 3825655861)) (node (lf 680011) (lf 8560262105793049591822) (lf 680011) (lf 680011)) (lf 3490079)) (node (node (lf 101715094462601) (lf 963875879145439260) (lf 101715094462601) (lf 101715094462601)) (node (lf 1040447) (lf 138005084799056) (lf 1040447) (lf 1040447)) (node (lf 1892515) (lf 8707610890496253411364) (lf 1892515) (lf 1892515)) (lf 3391835)) (node (node (lf 1035927981061849222) (lf 7896071254737473241142) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874309) (lf 8560027915313891016712) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676941) (lf 9003056034351061729318) (lf 15906676941) (lf 15906676941)) (lf 1143997876692082712)))) (node (node (node (node (lf 1335431) (lf 123158389325852) (lf 1335431) (lf 1335431)) (node (lf 15771984011) (lf 9371954901322555981888) (lf 15771984011) (lf 15771984011)) (node (lf 972888033719779464) (lf 8707745983091911983112) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1941737) (lf 1044936275599687736) (lf 1941737) (lf 1941737))) (node (node (lf 9597722763) (lf 6420241635954756255760) (lf 9597722763) (lf 9597722763)) (node (lf 99517816152213) (lf 972862741193359374) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426780905495) (lf 882782498147827724) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310388927) (lf 1062977062656868432) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 83418980840616371656237060) (lf 7379562404179991855128) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105565532881048) (lf 1130512370469748792) (lf 105565532881048) (lf 105565532881048)) (node (lf 794717) (lf 7969876226739257507860) (lf 794717) (lf 794717)) (lf 3326259)) (node (node (lf 237593) (lf 8264925065921484406828) (lf 237593) (lf 237593)) (node (lf 680003) (lf 1130538761970434152) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 1153029267752779812) (lf 15906676933) (lf 15906676933)) (lf 3449251))) (node (node (node (lf 10000343173) (lf 963877535526600768) (lf 10000343173) (lf 10000343173)) (node (lf 130303739076749) (lf 1130504670667014152) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 140746615816200) (lf 44535388872717) (lf 44535388872717)) (node (lf 7852433461) (lf 1153055657374416952) (lf 7852433461) (lf 7852433461))) (node (node (lf 112709673787525) (lf 7084360451406527102992) (lf 112709673787525) (lf 112709673787525)) (node (lf 65424767508503) (lf 140754333892628) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798001593970114710) (lf 9076861010750892507148) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326211) (lf 1153056759033544792) (lf 3326211) (lf 3326211))) (node (node (lf 118207768879239) (lf 94563637493788) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056371) (lf 1130522266879852612) (lf 2056371) (lf 2056371)) (node (lf 1040479) (lf 738672807629848598) (lf 1040479) (lf 1040479)) (lf 3522881)) (node (node (lf 6510092313) (lf 7084369475098456277038) (lf 6510092313) (lf 6510092313)) (node (lf 8412634141899923931268) (lf 6051162634893771505672) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040927463) (lf 9076770951952484466724) (lf 16040927463) (lf 16040927463)) (lf 3539327))) (node (node (node (lf 2617434119) (lf 112163272949836) (lf 2617434119) (lf 2617434119)) (node (lf 96218744414351) (lf 1130538755527983112) (lf 96218744414351) (lf 96218744414351)) (node (lf 122059348295822) (lf 6051198665889813790732) (lf 122059348295822) (lf 122059348295822)) (node (lf 1144050111280365782) (lf 8707836088069808390212) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 783705509597364358) (lf 864770298930003984) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 135802102669479) (lf 90170356006948) (lf 135802102669479) (lf 135802102669479)) (node (lf 103971162662587912732344344) (lf 6789149494732342476814) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3178773)) (node (node (lf 48929945346057) (lf 963869282075574300) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685058221) (lf 1062958374113345606) (lf 12685058221) (lf 12685058221)) (node (lf 140752589668568) (lf 9002983967960930648086) (lf 140752589668568) (lf 140752589668568)) (lf 3244369)) (node (node (lf 810742502000967812) (lf 7379562419573154644020) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1646665) (lf 6789068426640514777096) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 7305793449980110340134) (lf 7449976939) (lf 7449976939)) (lf 1008913528579162128))) (node (node (node (lf 4899086345) (lf 7526956208386795044880) (lf 4899086345) (lf 4899086345)) (node (lf 12148170899) (lf 1044920335097200652) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 1153011673955860492) (lf 14430134419) (lf 14430134419)) (node (lf 1693418338862825528) (lf 1098987168514834502) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 79724123619464) (lf 9371909838938003128336) (lf 79724123619464) (lf 79724123619464)) (node (lf 3825655833) (lf 137999850012710) (lf 3825655833) (lf 3825655833)) (node (lf 1810635) (lf 7969669061156398088212) (lf 1810635) (lf 1810635)) (lf 3309863)) (node (node (lf 119307280490633) (lf 109956800512028) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819292335) (lf 1044953871208480856) (lf 12819292335) (lf 12819292335)) (node (lf 1990851) (lf 7231952429390097743908) (lf 1990851) (lf 1990851)) (lf 3375457)) (node (node (lf 7046750245) (lf 8265042165009354391606) (lf 7046750245) (lf 7046750245)) (node (lf 57729259970569) (lf 6789149491433807593480) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 1153051258119880742) (lf 1957999) (lf 1957999)) (lf 98966985670684))))) (node (node (node (node (node (lf 90117) (lf 112161125400604) (lf 90117) (lf 90117)) (node (lf 7046897701) (lf 900825484228100160) (lf 7046897701) (lf 7046897701)) (node (lf 119310502125765) (lf 9002758780282980319240) (lf 119310502125765) (lf 119310502125765)) (node (lf 2089199) (lf 7969876246530466807864) (lf 2089199) (lf 2089199))) (node (node (lf 84122371432581) (lf 774698303697944592) (lf 84122371432581) (lf 84122371432581)) (node (lf 31339638579237) (lf 1130538755796418572) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327403610133) (lf 9076545758776975998988) (lf 64327403610133) (lf 64327403610133)) (node (lf 2056427) (lf 1153040265150922822) (lf 2056427) (lf 2056427))) (node (node (lf 14161191059) (lf 900803493189877784) (lf 14161191059) (lf 14161191059)) (node (lf 466997) (lf 1062940781927301158) (lf 466997) (lf 466997)) (node (lf 2056415) (lf 6125057704176870785044) (lf 2056415) (lf 2056415)) (lf 3375405)) (node (node (lf 972878684850667668) (lf 963882476215304220) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953575609) (lf 1098997066737025112) (lf 12953575609) (lf 12953575609)) (node (lf 7852597349) (lf 8707691955289546227748) (lf 7852597349) (lf 7852597349)) (lf 3228003))) (node (node (node (lf 1597587) (lf 963864884028997667) (lf 1597587) (lf 1597587)) (node (lf 11068532865973856059428) (lf 1144026463994544204) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1663051) (lf 7969885227341442498568) (lf 1663051) (lf 1663051)) (node (lf 7986896947) (lf 8560262128882793775160) (lf 7986896947) (lf 7986896947))) (node (node (lf 42333143932939) (lf 774698306382430224) (lf 42333143932939) (lf 42333143932939)) (node (lf 134702591025317) (lf 1098963530759962638) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415315) (lf 8560181039900245147660) (lf 135804250415315) (lf 135804250415315)) (node (lf 9408965512754617893054) (lf 140753326932048) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 98966248267922) (lf 9371810764144247308312) (lf 98966248267922) (lf 98966248267922)) (node (lf 1414164371881738282) (lf 1130531062167699512) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 761933) (lf 8560181044298291658772) (lf 761933) (lf 761933)) (lf 3506487)) (node (node (lf 532505) (lf 7527091331768779194412) (lf 532505) (lf 532505)) (node (lf 1613893) (lf 1130537662727225452) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 9076689887159191650340) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3416479))) (node (node (node (lf 13221601413) (lf 1144019869408149568) (lf 13221601413) (lf 13221601413)) (node (lf 11142328850567594852390) (lf 137997836746760) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130306960629957) (lf 9003056017858387312648) (lf 130306960629957) (lf 130306960629957)) (node (lf 16443654324) (lf 8707755023276515573828) (lf 16443654324) (lf 16443654324))) (node (node (lf 918828891648401546) (lf 8264952072126085890064) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 93696104730989123407855654) (lf 1130531059885998102) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288983) (lf 6125057700878335901710) (lf 6510288983) (lf 6510288983)) (node (lf 3211529) (lf 1153056760107286632) (lf 3211529) (lf 3211529))) (node (node (lf 7896026202252887867526) (lf 819750793317302300) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362575925) (lf 1130534361507938372) (lf 4362575925) (lf 4362575925)) (node (lf 17114587351) (lf 9076536757075279380502) (lf 17114587351) (lf 17114587351)) (lf 3260741)) (node (node (lf 319523) (lf 864786791604420654) (lf 319523) (lf 319523)) (node (lf 12027664485213765386246) (lf 8559919828922833928200) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040911047) (lf 9076843009546522525732) (lf 16040911047) (lf 16040911047)) (lf 774708755769425936))) (node (node (node (lf 11208302727) (lf 123151745450051) (lf 11208302727) (lf 11208302727)) (node (lf 1433745) (lf 738675560435449868) (lf 1433745) (lf 1433745)) (node (lf 53331750395977) (lf 7231799293808627335180) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986913385) (lf 9003056050843736145988) (lf 7986913385) (lf 7986913385))) (node (node (lf 1140973577) (lf 7896107262643771342864) (lf 1140973577) (lf 1140973577)) (node (lf 7010591510958326464662) (lf 1062939682415673380) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123159866687688) (lf 8560172033800502018062) (lf 123159866687688) (lf 123159866687688)) (lf 3375389)) (node (node (lf 3825410057) (lf 918834384642424860) (lf 3825410057) (lf 3825410057)) (node (lf 532543) (lf 140754334302278) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 9076897045045469675542) (lf 1925349) (lf 1925349)) (lf 3539285)) (node (node (lf 1368103) (lf 8265060178308352278580) (lf 1368103) (lf 1368103)) (node (lf 48933703852103) (lf 7969669054559328321544) (lf 48933703852103) (lf 48933703852103)) (node (lf 1941613) (lf 8560181054193896308774) (lf 1941613) (lf 1941613)) (lf 864780748853870616)))) (node (node (node (node (lf 1106053) (lf 5637693468) (lf 1106053) (lf 1106053)) (node (lf 1333122668064718884) (lf 918839882737614912) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 119310502125705) (lf 8560117987306438590472) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040960233) (lf 1153029269094957112) (lf 16040960233) (lf 16040960233))) (node (node (lf 684626317392527492) (lf 864770297587531792) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 31339638464533) (lf 738675560569667598) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974708232082422267924) (lf 828739302619283468) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 208914457788476) (lf 1153049061244076102) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 29139004497941) (lf 1008889885857382424) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115288719541) (lf 1130537658029604902) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728667) (lf 738671708118220820) (lf 1728667) (lf 1728667)) (lf 3506477)) (node (node (lf 1269899) (lf 123151745450012) (lf 1269899) (lf 1269899)) (node (lf 141300197728441) (lf 1062977065811017832) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852564549) (lf 7305793448880598712356) (lf 7852564549) (lf 7852564549)) (lf 3244397))) (node (node (node (lf 1409359877) (lf 98966985932852) (lf 1409359877) (lf 1409359877)) (node (lf 15906218155) (lf 1130481580922486792) (lf 15906218155) (lf 15906218155)) (node (lf 1663115) (lf 9076689871766028861448) (lf 1663115) (lf 1663115)) (node (lf 16577880275) (lf 9003056044246666379320) (lf 16577880275) (lf 16577880275))) (node (node (lf 42334217805837) (lf 7084333429808762830864) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857885867424759956) (lf 137998642053140) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415255) (lf 1098955282677628940) (lf 135804250415255) (lf 135804250415255)) (node (lf 17248821441) (lf 9003056061838852423768) (lf 17248821441) (lf 17248821441))) (node (node (lf 1237015) (lf 8265105198911463276568) (lf 1237015) (lf 1237015)) (node (lf 1548443) (lf 1130537659237564472) (lf 1548443) (lf 1548443)) (node (lf 15034196172) (lf 8707908119275567382548) (lf 15034196172) (lf 15034196172)) (lf 3473723)) (node (node (lf 794689) (lf 8265006130714777223212) (lf 794689) (lf 794689)) (node (lf 97926681079912863791333380) (lf 1108019659154571380) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 1062939679261327396) (lf 7047274535) (lf 7047274535)) (lf 3539325))) (node (node (node (lf 1006706695) (lf 918844286085726280) (lf 1006706695) (lf 1006706695)) (node (lf 11745452175) (lf 1130531058946473992) (lf 11745452175) (lf 11745452175)) (node (lf 1062970472097464460) (lf 1153051256106614792) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8523800663) (lf 972885277557784644) (lf 8523800663) (lf 8523800663))) (node (node (lf 3154255887) (lf 7527091316375616405520) (lf 3154255887) (lf 3154255887)) (node (lf 101717107957927) (lf 747687708499165220) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973385289) (lf 738668409583337486) (lf 5973385289) (lf 5973385289)) (node (lf 3195149) (lf 1153056760375722092) (lf 3195149) (lf 3195149))) (node (node (lf 1677910037) (lf 95663149137948) (lf 1677910037) (lf 1677910037)) (node (lf 4094074909) (lf 1130538759554515012) (lf 4094074909) (lf 4094074909)) (node (lf 6510288977) (lf 7969876227838769135638) (lf 6510288977) (lf 6510288977)) (lf 3227975)) (node (node (lf 1368227) (lf 8265060175009817395246) (lf 1368227) (lf 1368227)) (node (lf 15503794375) (lf 6051171642093026263048) (lf 15503794375) (lf 15503794375)) (node (lf 15503777959) (lf 1153052357497307172) (lf 15503777959) (lf 15503777959)) (lf 819744752043212816))) (node (node (node (lf 13355835527) (lf 684626310076760080) (lf 13355835527) (lf 13355835527)) (node (lf 1581201) (lf 1130504670935449612) (lf 1581201) (lf 1581201)) (node (lf 12396644407632368042000) (lf 7231862344203410636812) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7986815033) (lf 1153051260133146692) (lf 7986815033) (lf 7986815033))) (node (node (lf 44531361882121) (lf 7896125277042280857616) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651826838) (lf 140754334023716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123159866572952) (lf 8560181040999756775438) (lf 123159866572952) (lf 123159866572952)) (lf 3359007)) (node (node (lf 84122774184073) (lf 900825483422728220) (lf 84122774184073) (lf 84122774184073)) (node (lf 8523341879) (lf 129752774836304) (lf 8523341879) (lf 8523341879)) (node (lf 1925351) (lf 747687703466000420) (lf 1925351) (lf 1925351)) (lf 3490135)) (node (node (lf 819750800901554310) (lf 7379562420672666271798) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964745) (lf 6789140484234552836104) (lf 48933166964745) (lf 48933166964745)) (node (lf 13429720636300764741676) (lf 8560262118987189125158) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 83568521404440)))) (node (node (node (node (lf 1597573) (lf 117653516083228) (lf 1597573) (lf 1597573)) (node (lf 11745468587) (lf 1008911876090396736) (lf 11745468587) (lf 11745468587)) (node (lf 128106595131529) (lf 882780299124572168) (lf 128106595131529) (lf 128106595131529)) (node (lf 1958121) (lf 9002902921859335503928) (lf 1958121) (lf 1958121))) (node (node (lf 900803498022609028) (lf 963849490866077712) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 93091568025198314593337364) (lf 1130511268139532302) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254343) (lf 9002839847275296391180) (lf 65426915254343) (lf 65426915254343)) (node (lf 1720444884026638398) (lf 1062968266563715152) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 83417800140907063963435012) (lf 8264916047727113371672) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105565532897460) (lf 882806692436803640) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810525) (lf 7969822183543728963604) (lf 1810525) (lf 1810525)) (lf 3457327)) (node (node (lf 778263) (lf 1144037459110920220) (lf 778263) (lf 778263)) (node (lf 565315) (lf 1099005862830047336) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 8707745998485074772004) (lf 15638241477) (lf 15638241477)) (lf 3252619))) (node (node (node (lf 4630618117) (lf 105558753960000) (lf 4630618117) (lf 4630618117)) (node (lf 12684992653) (lf 747682759421771784) (lf 12684992653) (lf 12684992653)) (node (lf 44535388921869) (lf 1062924286098538504) (lf 44535388921869) (lf 44535388921869)) (node (lf 7852679221) (lf 9076861034940148318264) (lf 7852679221) (lf 7852679221))) (node (node (lf 95117487743115) (lf 7895990169053459496976) (lf 95117487743115) (lf 95117487743115)) (node (lf 1499191) (lf 1130531059751780372) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 8707908114877520871436) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195139) (lf 9076861052532334362712) (lf 3195139) (lf 3195139))) (node (node (lf 100615582834835) (lf 864785690750451740) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564827) (lf 107762542051396) (lf 1564827) (lf 1564827)) (node (lf 794719) (lf 6789140491931134230550) (lf 794719) (lf 794719)) (lf 3408193)) (node (node (lf 6509797393) (lf 9371864818334892130348) (lf 6509797393) (lf 6509797393)) (node (lf 125907571875973) (lf 5239505895649074839560) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986798663) (lf 140748494864420) (lf 7986798663) (lf 7986798663)) (lf 3441023))) (node (node (node (lf 1543626759) (lf 963880277192015939) (lf 1543626759) (lf 1543626759)) (node (lf 16040452263) (lf 1098963530357309448) (lf 16040452263) (lf 16040452263)) (node (lf 16040648847) (lf 639588118269378572) (lf 16040648847) (lf 16040648847)) (node (lf 135805995245751) (lf 1107993268392165444) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 9731956871) (lf 9371765723749927010320) (lf 9731956871) (lf 9731956871)) (node (lf 105015777091735) (lf 882795697320525860) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287234073) (lf 9002749776382260445198) (lf 53332287234073) (lf 53332287234073)) (lf 3162383)) (node (node (lf 1677910025) (lf 900818886352863260) (lf 1677910025) (lf 1677910025)) (node (lf 499741) (lf 1130522267014070342) (lf 499741) (lf 499741)) (node (lf 1153045214564942040) (lf 8560181045397803286550) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3457357)) (node (node (lf 3557138469) (lf 7527091336166825705524) (lf 3557138469) (lf 3557138469)) (node (lf 14430036103) (lf 5534689829625983565832) (lf 14430036103) (lf 14430036103)) (node (lf 15638257865) (lf 8560118003799113007142) (lf 15638257865) (lf 15638257865)) (lf 107212048072720))) (node (node (node (lf 1122313) (lf 6715299469142098378768) (lf 1122313) (lf 1122313)) (node (lf 7717953587) (lf 85221547048972) (lf 7717953587) (lf 7717953587)) (node (lf 12396644407632368042000) (lf 8560027917512914272268) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7852466233) (lf 972886377069412422) (lf 7852466233) (lf 7852466233))) (node (node (lf 9731956877) (lf 1008885487811330064) (lf 9731956877) (lf 9731956877)) (node (lf 3825655861) (lf 1130511269750145062) (lf 3825655861) (lf 3825655861)) (node (lf 1558297154291384394) (lf 9003056021156922195982) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3277089)) (node (node (lf 119307280507017) (lf 1008911876090232860) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953575607) (lf 135250333057104) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 9002758795676143108132) (lf 1990891) (lf 1990891)) (lf 3440987)) (node (node (lf 8486322024707295297670) (lf 8265006136212335362102) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 8707601867903835865096) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676909) (lf 1153049059096592422) (lf 15906676909) (lf 15906676909)) (lf 94568939094044)))) (node (node (node (node (lf 1597575) (lf 139646432993308) (lf 1597575) (lf 1597575)) (node (lf 8633859947400709554314) (lf 918844280784126024) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044945627757707400) (lf 9002893888271801679880) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2105581) (lf 1062950674377605176) (lf 2105581) (lf 2105581))) (node (node (lf 11476787339) (lf 6641602564839673528336) (lf 11476787339) (lf 11476787339)) (node (lf 103916265447589) (lf 1044920335231418382) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215151174) (lf 7969876222341210996748) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445881521099734106334) (lf 1099005860212703312) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 99516071190675) (lf 7527136356769936703512) (lf 99516071190675) (lf 99516071190675)) (node (lf 516157) (lf 101165472284728) (lf 516157) (lf 516157)) (node (lf 6510321693) (lf 8560172037099036901396) (lf 6510321693) (lf 6510321693)) (lf 3375413)) (node (node (lf 237585) (lf 7084360466799689891884) (lf 237585) (lf 237585)) (node (lf 1614019) (lf 140753058881640) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 891802891542118436) (lf 15906676901) (lf 15906676901)) (lf 3187075))) (node (node (node (lf 11074084997) (lf 1008911876090232867) (lf 11074084997) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 882790748243132424) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162573) (lf 8560262102494514708488) (lf 59928820162573) (lf 59928820162573)) (node (lf 7852564533) (lf 1153056756886061112) (lf 7852564533) (lf 7852564533))) (node (node (lf 112711552868493) (lf 7379508356586416799760) (lf 112711552868493) (lf 112711552868493)) (node (lf 30239992635415) (lf 738675561106538518) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 1153051256375050252) (lf 1777753) (lf 1777753)) (node (lf 3449251) (lf 9076861061328427384936) (lf 3449251) (lf 3449251))) (node (node (lf 118209782161559) (lf 963864884028997660) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056363) (lf 1044942876092203076) (lf 2056363) (lf 2056363)) (node (lf 15101321431) (lf 7969732112650693017622) (lf 15101321431) (lf 15101321431)) (lf 3547567)) (node (node (lf 6510092305) (lf 8264961095818015064110) (lf 6510092305) (lf 6510092305)) (node (lf 1026930679425286276) (lf 6124949611188743929864) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577798375) (lf 1153040262869221412) (lf 16577798375) (lf 16577798375)) (lf 105564055560256))) (node (node (node (lf 4764917767) (lf 1144026468625399884) (lf 4764917767) (lf 4764917767)) (node (lf 131403384938639) (lf 140747891343368) (lf 131403384938639) (lf 131403384938639)) (node (lf 130855441318030) (lf 666609716033650700) (lf 130855441318030) (lf 130855441318030)) (node (lf 1144050111280365750) (lf 9002983993249698086980) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1187857) (lf 7896071233846752313360) (lf 1187857) (lf 1187857)) (node (lf 135802102669463) (lf 137999715794980) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622509769) (lf 1153012773601722382) (lf 123709622509769) (lf 123709622509769)) (lf 3195157)) (node (node (lf 1677893641) (lf 1008905279020367900) (lf 1677893641) (lf 1677893641)) (node (lf 105565801316524) (lf 1130533262130511942) (lf 105565801316524) (lf 105565801316524)) (node (lf 140752589652184) (lf 9076770944255903072278) (lf 140752589652184) (lf 140752589652184)) (lf 3342673)) (node (node (lf 1026919682631049378) (lf 864790090139303988) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535120453701) (lf 7969660047360073564168) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040960235) (lf 882796791798988838) (lf 16040960235) (lf 16040960235)) (lf 1144021517400522768))) (node (node (node (lf 4899151881) (lf 684626313834856464) (lf 4899151881) (lf 4899151881)) (node (lf 16308936883) (lf 1130531059214909452) (lf 16308936883) (lf 16308936883)) (node (lf 1089988771729391762) (lf 6789149493632830849036) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1693418338862694456) (lf 1107994367903793222) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1204243) (lf 9371954874934276915216) (lf 1204243) (lf 1204243)) (node (lf 466999) (lf 972868789379727398) (lf 466999) (lf 466999)) (node (lf 2056413) (lf 8559964871516177481748) (lf 2056413) (lf 2056413)) (lf 3326247)) (node (node (lf 119309428007061) (lf 963880277192015900) (lf 119309428007061) (lf 119309428007061)) (node (lf 17114325175) (lf 1130531064315183192) (lf 17114325175) (lf 17114325175)) (node (lf 1990819) (lf 7305739405685070168100) (lf 1990819) (lf 1990819)) (lf 3408225)) (node (node (lf 3825524745) (lf 918834385179476022) (lf 3825524745) (lf 3825524745)) (node (lf 57730333810761) (lf 747672310303211528) (lf 57730333810761) (lf 57730333810761)) (node (lf 69826438324271) (lf 9076897053841562697766) (lf 69826438324271) (lf 69826438324271)) (lf 100066497314844))))) (node (node (node (node (node (lf 155653) (lf 112155286855708) (lf 155653) (lf 155653)) (node (lf 7046733833) (lf 7896107289032050409536) (lf 7046733833) (lf 7046733833)) (node (lf 128106595147973) (lf 1153012773199069192) (lf 128106595147973) (lf 128106595147973)) (node (lf 17114718383) (lf 8560172056890246201400) (lf 17114718383) (lf 17114718383))) (node (node (lf 110510650499205) (lf 783705503086903312) (lf 110510650499205) (lf 110510650499205)) (node (lf 31339638579221) (lf 140747891376140) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 1153012773467504652) (lf 64327135043605) (lf 64327135043605)) (node (lf 208914994790492) (lf 8707908146763358076998) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 7748434236364146507923) (lf 918817891967795224) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543129) (lf 1130533259983028262) (lf 4362543129) (lf 4362543129)) (node (lf 1826971) (lf 6789140490831622602772) (lf 1826971) (lf 1826971)) (lf 3391789)) (node (node (lf 972878684850667656) (lf 1008918473160097820) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 141300197744825) (lf 1130537661385048152) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047258181) (lf 9002839860469435924516) (lf 7047258181) (lf 7047258181)) (lf 3260771))) (node (node (node (lf 7158066364012550996100) (lf 1144021519279570988) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532865973856059404) (lf 698134917183275016) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1679563) (lf 8560181037701221892104) (lf 1679563) (lf 1679563)) (node (lf 16577896691) (lf 8707836081472738623544) (lf 16577896691) (lf 16577896691))) (node (node (lf 24740957921293) (lf 7895981161854204739600) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702591025301) (lf 140754333843470) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110881991) (lf 972854491232206860) (lf 122610110881991) (lf 122610110881991)) (node (lf 17249067233) (lf 1108019656671526992) (lf 17249067233) (lf 17249067233))) (node (node (lf 810731505810817156) (lf 7896107267041817853976) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1564861) (lf 1062950677531951160) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 1044916484390387732) (lf 6241755165) (lf 6241755165)) (lf 3359035)) (node (node (lf 794649) (lf 7379562415175108132908) (lf 794649) (lf 794649)) (node (lf 46734412161093) (lf 1108015261108060268) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 1153030367264423972) (lf 1892455) (lf 1892455)) (lf 3441021))) (node (node (node (lf 11074183301) (lf 1144019866924638272) (lf 11074183301) (lf 11074183301)) (node (lf 11142328850567594852366) (lf 972862740790706184) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1062970472097464516) (lf 9076842994153359736840) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 134706416615604) (lf 9002902928456405270596) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 918828891447050372) (lf 9371756716550672252944) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93696104730989123407855638) (lf 1062934734277804054) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973401673) (lf 6789140487533087719438) (lf 5973401673) (lf 5973401673)) (node (lf 3227913) (lf 9076870070726705397868) (lf 3227913) (lf 3227913))) (node (node (lf 963870386017198214) (lf 864786790262095900) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4362575917) (lf 1098986071620747332) (lf 4362575917) (lf 4362575917)) (node (lf 2089183) (lf 9076545764274534137878) (lf 2089183) (lf 2089183)) (lf 3293509)) (node (node (lf 352291) (lf 8265006131814288850990) (lf 352291) (lf 352291)) (node (lf 12027736542807803314182) (lf 8707493781512778776584) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040911015) (lf 1153049058962374692) (lf 16040911015) (lf 16040911015)) (lf 878296495001272336))) (node (node (node (lf 13355786375) (lf 139646433132611) (lf 13355786375) (lf 13355786375)) (node (lf 12953428113) (lf 747682759690207244) (lf 12953428113) (lf 12953428113)) (node (lf 44535388905489) (lf 7969669056758351577100) (lf 44535388905489) (lf 44535388905489)) (node (lf 7986913369) (lf 9076843027138708570180) (lf 7986913369) (lf 7986913369))) (node (node (lf 44531361898505) (lf 8265042144118633463824) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076653869361651925158) (lf 1071946881670430756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159866687640) (lf 8707745986390446866446) (lf 123159866687640) (lf 123159866687640)) (lf 3473693)) (node (node (lf 5972893705) (lf 963870381587218460) (lf 5972893705) (lf 5972893705)) (node (lf 8523358271) (lf 138003205521488) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 6789149506826970382372) (lf 1990885) (lf 1990885)) (lf 3359063)) (node (node (lf 3691372583) (lf 9371864822732938641460) (lf 3691372583) (lf 3691372583)) (node (lf 57729796874311) (lf 8707538817509052563464) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315742765) (lf 1153030367398641702) (lf 7315742765) (lf 7315742765)) (lf 864774695835664408)))) (node (node (node (node (lf 1138821) (lf 13086916636) (lf 1138821) (lf 1138821)) (node (lf 1333122668064718856) (lf 7896125303430559924288) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 128106595147913) (lf 8707691939896383438856) (lf 128106595147913) (lf 128106595147913)) (node (lf 17248936173) (lf 891813886658396216) (lf 17248936173) (lf 17248936173))) (node (node (lf 900799099506311300) (lf 900799095143366672) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64325255864341) (lf 747682759824424974) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726246480931749908) (lf 7969822179145682452492) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1711431637323710524) (lf 9076861042636729712710) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 46731190542357) (lf 1143997876691763224) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107974297) (lf 1130538757541249062) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056395) (lf 7969732111551181389844) (lf 2056395) (lf 2056395)) (lf 3359023)) (node (node (lf 1946329101) (lf 139646433132572) (lf 1946329101) (lf 1946329101)) (node (lf 17248559293) (lf 1130533264412213352) (lf 17248559293) (lf 17248559293)) (node (lf 6778560549) (lf 882795692287361060) (lf 6778560549) (lf 6778560549)) (lf 3309933))) (node (node (node (lf 2483101701) (lf 900825483422752832) (lf 2483101701) (lf 2483101701)) (node (lf 12684992677) (lf 698139315229851656) (lf 12684992677) (lf 12684992677)) (node (lf 1679437) (lf 1153030365385375752) (lf 1679437) (lf 1679437)) (node (lf 9224480056519836713138) (lf 9076843020541638803512) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 81000833945388945089052676) (lf 7379481334988652527632) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9002839869819446395028) (lf 972862741596012564) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 140746884251660) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304291655872) (lf 9076843038133824847960) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 5838675991) (lf 783720896249823260) (lf 5838675991) (lf 5838675991)) (node (lf 2056381) (lf 140754334187576) (lf 2056381) (lf 2056381)) (node (lf 1826911) (lf 9003074038853966594068) (lf 1826911) (lf 1826911)) (lf 3522875)) (node (node (lf 1946361873) (lf 7527172396562072010796) (lf 1946361873) (lf 1946361873)) (node (lf 97926681115941660810297348) (lf 1130538762775740532) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986864231) (lf 1071946878650286116) (lf 7986864231) (lf 7986864231)) (lf 3359103))) (node (node (node (lf 1543577607) (lf 918844288233209928) (lf 1543577607) (lf 1543577607)) (node (lf 16040452267) (lf 1062934733338279944) (lf 16040452267) (lf 16040452267)) (node (lf 1062970472097415308) (lf 1153055654153191432) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8523800631) (lf 1044942872669454404) (lf 8523800631) (lf 8523800631))) (node (node (lf 3154239499) (lf 819734302656217104) (lf 3154239499) (lf 3154239499)) (node (lf 101717107957911) (lf 1130494776941264932) (lf 101717107957911) (lf 101717107957911)) (node (lf 48933972287513) (lf 7969732108252646506510) (lf 48933972287513) (lf 48933972287513)) (node (lf 3244301) (lf 1153056760912593012) (lf 3244301) (lf 3244301))) (node (node (lf 13745439023113) (lf 963865983540641820) (lf 13745439023113) (lf 13745439023113)) (node (lf 499765) (lf 140754334285892) (lf 499765) (lf 499765)) (node (lf 12986944728738600517712) (lf 8560172038198548529174) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3260743)) (node (node (lf 1400995) (lf 1008901980485746734) (lf 1400995) (lf 1400995)) (node (lf 13490512007) (lf 6789041405042750504968) (lf 13490512007) (lf 13490512007)) (node (lf 1908841) (lf 1153055656032239652) (lf 1908841) (lf 1908841)) (lf 864780748316999696))) (node (node (node (lf 11208417415) (lf 6346364587667236257808) (lf 11208417415) (lf 11208417415)) (node (lf 105564794618000) (lf 882790748511567884) (lf 105564794618000) (lf 105564794618000)) (node (lf 1513254010118275088) (lf 7305649320498383061004) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 7986683961) (lf 9076897070334237114436) (lf 7986683961) (lf 7986683961))) (node (node (lf 5435957261) (lf 8265060158517142978576) (lf 5435957261) (lf 5435957261)) (node (lf 9076653868811560468630) (lf 828753601303609382) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778333) (lf 9002902898769591320590) (lf 778333) (lf 778333)) (lf 3408159)) (node (node (lf 101715094462613) (lf 918839882200645660) (lf 101715094462613) (lf 101715094462613)) (node (lf 516143) (lf 138004547862608) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 7969741127546529169444) (lf 1990887) (lf 1990887)) (lf 3277145)) (node (node (lf 1035927981531652258) (lf 7527136373262611120182) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729259986953) (lf 738665111048454152) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726093) (lf 8707836071577133973542) (lf 15906726093) (lf 15906726093)) (lf 963853888912908312)))) (node (node (node (node (lf 1138823) (lf 123156241842204) (lf 1138823) (lf 1138823)) (node (lf 11611234443) (lf 8265105220901695832128) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906121) (lf 7969876220142187741192) (lf 128107668906121) (lf 128107668906121)) (node (lf 2105583) (lf 1153030368606601272) (lf 2105583) (lf 2105583))) (node (node (lf 1006739467) (lf 1008885487810871312) (lf 1006739467) (lf 1006739467)) (node (lf 101716973740197) (lf 85221681266702) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 9076626823570268815372) (lf 48934106488855) (lf 48934106488855)) (node (lf 141304358953199) (lf 1098997064119550032) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 83418980732527781374738436) (lf 8264925054926368129048) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717040857240) (lf 1130511270958104632) (lf 101717040857240) (lf 101717040857240)) (node (lf 6510321749) (lf 7305793440084505690132) (lf 6510321749) (lf 6510321749)) (lf 3506479)) (node (node (lf 4228046863) (lf 7084333445201925619756) (lf 4228046863) (lf 4228046863)) (node (lf 581699) (lf 1130537662458789992) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 9002893903664964468772) (lf 15638241445) (lf 15638241445)) (lf 3408249))) (node (node (node (lf 4630683653) (lf 107215269298240) (lf 4630683653) (lf 4630683653)) (node (lf 15906218125) (lf 1130494775062216712) (lf 15906218125) (lf 15906218125)) (node (lf 42336231399437) (lf 1098953083654373384) (lf 42336231399437) (lf 42336231399437)) (node (lf 958549) (lf 1153051259327840312) (lf 958549) (lf 958549))) (node (node (lf 112709673787531) (lf 8264925050528321617936) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339772698647) (lf 1062934734143586324) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076770979996205891734) (lf 9003056020057410568204) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3219847) (lf 9076897081329353392216) (lf 3219847) (lf 3219847))) (node (node (lf 118207768879251) (lf 900814488306286620) (lf 118207768879251) (lf 118207768879251)) (node (lf 2056383) (lf 138001863278660) (lf 2056383) (lf 2056383)) (node (lf 8523604055) (lf 7231862349700968775702) (lf 8523604055) (lf 8523604055)) (lf 3440961)) (node (node (lf 4362280977) (lf 1008900880974118956) (lf 4362280977) (lf 4362280977)) (node (lf 1026932878649893058) (lf 5460866824533992112136) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7986798631) (lf 8560262117887677497380) (lf 7986798631) (lf 7986798631)) (lf 3473791))) (node (node (node (lf 2617368583) (lf 1144024264971190339) (lf 2617368583) (lf 2617368583)) (node (lf 12819226767) (lf 1130537656016338952) (lf 12819226767) (lf 12819226767)) (node (lf 16040845455) (lf 1152999579327774732) (lf 16040845455) (lf 16040845455)) (node (lf 140204310323383) (lf 140750642348100) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 11745239183) (lf 7379562399781945344016) (lf 11745239183) (lf 11745239183)) (node (lf 135802505339063) (lf 891802896575283236) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288921) (lf 9076536752677232869390) (lf 6510288921) (lf 6510288921)) (lf 3244303)) (node (node (lf 5972893719) (lf 918833285130780700) (lf 5972893719) (lf 5972893719)) (node (lf 12953559221) (lf 1044943975603830854) (lf 12953559221) (lf 12953559221)) (node (lf 123709958095064) (lf 9002902903167637831702) (lf 123709958095064) (lf 123709958095064)) (lf 3178833)) (node (node (lf 6778363941) (lf 819754093865517108) (lf 6778363941) (lf 6778363941)) (node (lf 15503777927) (lf 6051198663690790535176) (lf 15503777927) (lf 15503777927)) (node (lf 15638241481) (lf 9076626837863919976486) (lf 15638241481) (lf 15638241481)) (lf 963877532305375248))) (node (node (node (lf 1140924421) (lf 7084234350616960499728) (lf 1140924421) (lf 1140924421)) (node (lf 92487031301390908245950482) (lf 137998105182220) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5839167571) (lf 8707601870102859120652) (lf 5839167571) (lf 5839167571)) (node (lf 7047159865) (lf 1044943972181082182) (lf 7047159865) (lf 7047159865))) (node (node (lf 9731956873) (lf 1143993478645710864) (lf 9731956873) (lf 9731956873)) (node (lf 4362543159) (lf 1130512369261789222) (lf 4362543159) (lf 4362543159)) (node (lf 1827037) (lf 9076861011850404134926) (lf 1827037) (lf 1827037)) (lf 3162407)) (node (node (lf 119309428007063) (lf 1144019866924613660) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953575599) (lf 138005219033168) (lf 12953575599) (lf 12953575599)) (node (lf 1925315) (lf 9076545771971115532324) (lf 1925315) (lf 1925315)) (lf 3490139)) (node (node (lf 3825524773) (lf 9371810780636921724982) (lf 3825524773) (lf 3825524773)) (node (lf 57730333745221) (lf 9002749773083725561864) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906480301) (lf 9003074048749571244070) (lf 15906480301) (lf 15906480301)) (lf 107213926793244)))) (node (node (node (node (lf 1204363) (lf 139651063988252) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 963880277192114248) (lf 1417261) (lf 1417261)) (node (lf 8560262138234951729288) (lf 9076680864566774104072) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 2105577) (lf 1098979471933440056) (lf 2105577) (lf 2105577))) (node (node (lf 13624270987) (lf 6715389541134645952528) (lf 13624270987) (lf 13624270987)) (node (lf 103916265447573) (lf 1130531059349127182) (lf 103916265447573) (lf 103916265447573)) (node (lf 103366625961301253300994070) (lf 8560172032700990390284) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9445881521099734106302) (lf 1108013059601662032) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 99516071190661) (lf 864774696976515096) (lf 99516071190661) (lf 99516071190661)) (node (lf 499763) (lf 138001057972280) (lf 499763) (lf 499763)) (node (lf 6241820749) (lf 9002893894868871446548) (lf 6241820749) (lf 6241820749)) (lf 3424565)) (node (node (lf 532509) (lf 7527082324569524437036) (lf 532509) (lf 532509)) (node (lf 1630403) (lf 140754334580840) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 7969885242734605287460) (lf 16443547845) (lf 16443547845)) (lf 3219847))) (node (node (node (lf 13221568645) (lf 1008911880586788928) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 1130511267736879112) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 8707836055084459556872) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852433461) (lf 891820483728162884) (lf 7852433461) (lf 7852433461))) (node (node (lf 774698310208405636) (lf 7527082309176361648144) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34638307581975) (lf 747682760361295894) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348821) (lf 1153055654421626892) (lf 53332287348821) (lf 53332287348821)) (node (lf 3514795) (lf 1153051262549065832) (lf 3514795) (lf 3514795))) (node (node (lf 819738705199775878) (lf 1008900880973791260) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 2056347) (lf 1130531062973005892) (lf 2056347) (lf 2056347)) (node (lf 1843423) (lf 8560027923010472411158) (lf 1843423) (lf 1843423)) (lf 3178821)) (node (node (lf 10625756967207180632080) (lf 9371765740242601426990) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 1026932878448541828) (lf 7231754255613330292744) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638257863) (lf 8707908128071660404772) (lf 15638257863) (lf 15638257863)) (lf 89619861569552))) (node (node (node (lf 4765048839) (lf 117653516222499) (lf 4765048839) (lf 4765048839)) (node (lf 12953444525) (lf 140754333794312) (lf 12953444525) (lf 12953444525)) (node (lf 130856783528078) (lf 9002677717688710758412) (lf 130856783528078) (lf 130856783528078)) (node (lf 1144050111280234678) (lf 9076770969544670511172) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 9346855575561) (lf 8265006115321614434320) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968418967) (lf 972867689868099620) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709622509721) (lf 8560117990604973473806) (lf 123709622509721) (lf 123709622509721)) (lf 3277077)) (node (node (lf 3825410069) (lf 1144013269854748700) (lf 3825410069) (lf 3825410069)) (node (lf 1564735) (lf 1130534361642156102) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 8707908120375079010326) (lf 843877) (lf 843877)) (lf 3375445)) (node (node (lf 1026915284114751620) (lf 8265006135112823734324) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964805) (lf 8559955857719852957704) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726059) (lf 8707745999584586399782) (lf 15906726059) (lf 15906726059)) (lf 89620398440472))) (node (node (node (lf 79791760533807327459983364) (lf 7895891089861657165840) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12282388627) (lf 1062934733606715404) (lf 12282388627) (lf 12282388627)) (node (lf 48933972369477) (lf 7231871351402665394188) (lf 48933972369477) (lf 48933972369477)) (node (lf 1693417238545760312) (lf 140750776565830) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1543675923) (lf 774702701744455704) (lf 1543675923) (lf 1543675923)) (node (lf 4362543157) (lf 1130522264866586662) (lf 4362543157) (lf 4362543157)) (node (lf 1810587) (lf 8707538824106122330132) (lf 1810587) (lf 1810587)) (lf 3375401)) (node (node (lf 119309428007049) (lf 1008916274136809500) (lf 119309428007049) (lf 119309428007049)) (node (lf 17114325167) (lf 1062968269717995608) (lf 17114325167) (lf 17114325167)) (node (lf 8929278100447367282850) (lf 828752496758816804) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490145)) (node (node (lf 7046897703) (lf 1008906378532257846) (lf 7046897703) (lf 7046897703)) (node (lf 48933703852041) (lf 7969741112153366380552) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438291503) (lf 1153055656166457382) (lf 69826438291503) (lf 69826438291503)) (lf 105564055535644))))) (node (node (node (node (node (lf 155659) (lf 112163272884252) (lf 155659) (lf 155659)) (node (lf 7046897673) (lf 8265042170506912530496) (lf 7046897673) (lf 7046897673)) (node (lf 110514274869385) (lf 7231952413996934955016) (lf 110514274869385) (lf 110514274869385)) (node (lf 1958063) (lf 8707746009480191049784) (lf 1958063) (lf 1958063))) (node (node (lf 110511187370117) (lf 810727101253779472) (lf 110511187370117) (lf 110511187370117)) (node (lf 64325255864371) (lf 140754333827084) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400632900) (lf 7231952416195958210572) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 208914994790460) (lf 9003056051943247773766) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 1220629) (lf 83568521084952) (lf 1220629) (lf 1220629)) (node (lf 532537) (lf 1130534359494672422) (lf 532537) (lf 532537)) (node (lf 1728715) (lf 7231862348601457147924) (lf 1728715) (lf 1728715)) (lf 3440941)) (node (node (lf 972878684850651272) (lf 1144026463994478620) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 17248559295) (lf 1130538760896692312) (lf 17248559295) (lf 17248559295)) (node (lf 7852630117) (lf 9076626836764408348708) (lf 7852630117) (lf 7852630117)) (lf 3309923))) (node (node (node (lf 1089541) (lf 864786796906020910) (lf 1089541) (lf 1089541)) (node (lf 11611234469) (lf 1130480481410842632) (lf 11611234469) (lf 11611234469)) (node (lf 13758980235) (lf 8707754990291166740488) (lf 13758980235) (lf 13758980235)) (node (lf 16443662547) (lf 9002983986652628320312) (lf 16443662547) (lf 16443662547))) (node (node (lf 42333143965709) (lf 8264916043329066860560) (lf 42333143965709) (lf 42333143965709)) (node (lf 6936804533563976614036) (lf 738675560972320788) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415303) (lf 1044912086343876620) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249067201) (lf 140753863868496) (lf 17249067201) (lf 17249067201))) (node (node (lf 98966046916740) (lf 8265060162915189489688) (lf 98966046916740) (lf 98966046916740)) (node (lf 1548467) (lf 1130533261190987832) (lf 1548467) (lf 1548467)) (node (lf 761885) (lf 9002983966861419020308) (lf 761885) (lf 761885)) (lf 3391803)) (node (node (lf 532497) (lf 864785692092792876) (lf 532497) (lf 532497)) (node (lf 97926681115943860034904130) (lf 1130538762238869612) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449944167) (lf 972867685371740196) (lf 7449944167) (lf 7449944167)) (lf 3473789))) (node (node (node (lf 13221666949) (lf 1144021520621748288) (lf 13221666949) (lf 13221666949)) (node (lf 11142328850567594819598) (lf 1130522262853320712) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 990904631520952460) (lf 1153049057083326472) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16443539636) (lf 9076689904751377694788) (lf 16443539636) (lf 16443539636))) (node (node (lf 918828891648401540) (lf 7084369458605781860368) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 93696104703966975552176150) (lf 1107970730551590934) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287332425) (lf 7231862345302922264590) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326217) (lf 9076897092324469669996) (lf 3326217) (lf 3326217))) (node (node (lf 963870385950048390) (lf 900815587817930780) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 532541) (lf 1130537660042870852) (lf 532541) (lf 532541)) (node (lf 1843297) (lf 1153012774138593302) (lf 1843297) (lf 1843297)) (lf 3162439)) (node (node (lf 417827) (lf 9371810776238875213870) (lf 417827) (lf 417827)) (node (lf 98531217821732469624815622) (lf 9076428662987640897544) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 9076861023945032040484) (lf 16577781959) (lf 16577781959)) (lf 783715955024183312))) (node (node (node (lf 10134610055) (lf 1144031961552699459) (lf 10134610055) (lf 10134610055)) (node (lf 1581229) (lf 1130494775330652172) (lf 1581229) (lf 1581229)) (node (lf 53331750395921) (lf 6125057699778824273932) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986913337) (lf 1153049061109858372) (lf 7986913337) (lf 7986913337))) (node (node (lf 5435957263) (lf 9371846788543219826704) (lf 5435957263) (lf 5435957263)) (node (lf 9076653869361651925142) (lf 1107975678689460260) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311374549144) (lf 9002893891570336563214) (lf 119311374549144) (lf 119311374549144)) (lf 3490077)) (node (node (lf 5973155865) (lf 1008906378532012060) (lf 5973155865) (lf 5973155865)) (node (lf 4228309039) (lf 127553751547984) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 7231871364596804927524) (lf 1876163) (lf 1876163)) (lf 3408215)) (node (node (lf 6912598055) (lf 1008905279020630068) (lf 6912598055) (lf 6912598055)) (node (lf 44535120453641) (lf 1153003977105915912) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693613) (lf 1044926379995037734) (lf 7315693613) (lf 7315693613)) (lf 878307490654584856)))) (node (node (node (node (lf 1204357) (lf 117653515821084) (lf 1204357) (lf 1204357)) (node (lf 1333122668064702472) (lf 8265060184905422045248) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 128107668906181) (lf 1153022668803866632) (lf 128107668906181) (lf 128107668906181)) (node (lf 1958125) (lf 7969885253729721565240) (lf 1958125) (lf 1958125))) (node (node (lf 900803497552822404) (lf 918813493921284112) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 64324987297813) (lf 1130494775464869902) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400518164) (lf 8560117989505461846028) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2089087) (lf 1153055658313941062) (lf 2089087) (lf 2089087))) (node (node (lf 46732801155093) (lf 7084324427007554584600) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115288719513) (lf 140748629696550) (lf 106115288719513) (lf 106115288719513)) (node (lf 1663131) (lf 8560027921910960783380) (lf 1663131) (lf 1663131)) (lf 3408175)) (node (node (lf 10478164998020038557708) (lf 1008923970718318620) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 17248559289) (lf 1071984265065775208) (lf 17248559289) (lf 17248559289)) (node (lf 15906709733) (lf 7969876235535350530084) (lf 15906709733) (lf 15906709733)) (lf 3285391))) (node (node (node (lf 4630585349) (lf 918839888039215168) (lf 4630585349) (lf 4630585349)) (node (lf 11611185293) (lf 698140414741495816) (lf 11611185293) (lf 11611185293)) (node (lf 44535388921925) (lf 972852292208951304) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007157) (lf 1153049060304551992) (lf 2007157) (lf 2007157))) (node (node (lf 81000834017446539126980612) (lf 7527055287578597376016) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9002857884217955877012) (lf 1130522263658627092) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571270) (lf 8707836057283482812428) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162371) (lf 1153049062452035672) (lf 3162371) (lf 3162371))) (node (node (lf 5838921751) (lf 810742494416699420) (lf 5838921751) (lf 5838921751)) (node (lf 1564851) (lf 891820488761327684) (lf 1564851) (lf 1564851)) (node (lf 6510338135) (lf 9076861015148939018260) (lf 6510338135) (lf 6510338135)) (lf 3350935)) (node (node (lf 4362313753) (lf 918828887621337132) (lf 4362313753) (lf 4362313753)) (node (lf 125907840344261) (lf 140754334679156) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927751) (lf 1098968476817162276) (lf 7449927751) (lf 7449927751)) (lf 3383707))) (node (node (node (lf 2617319431) (lf 109956800512067) (lf 2617319431) (lf 2617319431)) (node (lf 12819226791) (lf 1130533257969762312) (lf 12819226791) (lf 12819226791)) (node (lf 13624729743) (lf 6051171644292049518604) (lf 13624729743) (lf 13624729743)) (node (lf 7986667575) (lf 1062957271447371844) (lf 7986667575) (lf 7986667575))) (node (node (lf 9961448974183116652550) (lf 7896026197850478526480) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 135802102669491) (lf 828752501791981604) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973385241) (lf 8560027918612425900046) (lf 5973385241) (lf 5973385241)) (lf 3260685)) (node (node (lf 31337759301653) (lf 1008901980485435420) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094009373) (lf 138001997496390) (lf 4094009373) (lf 4094009373)) (node (lf 141302345490649) (lf 8707745990788493377558) (lf 141302345490649) (lf 141302345490649)) (lf 3293511)) (node (node (lf 1466531) (lf 9371954891426951331886) (lf 1466531) (lf 1466531)) (node (lf 127008023060679) (lf 8559928836122088685576) (lf 127008023060679) (lf 127008023060679)) (node (lf 860261) (lf 828753596270444582) (lf 860261) (lf 860261)) (lf 878307490117713936))) (node (node (node (lf 13355901063) (lf 6420151563962208682000) (lf 13355901063) (lf 13355901063)) (node (lf 1466419) (lf 1130511268005314572) (lf 1466419) (lf 1466419)) (node (lf 1513262256791060496) (lf 738667310071709708) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 7852597337) (lf 1153055658179723332) (lf 7852597337) (lf 7852597337))) (node (node (lf 5435957257) (lf 9371864802941729341456) (lf 5435957257) (lf 5435957257)) (node (lf 1515577) (lf 1130504672680280102) (lf 1515577) (lf 1515577)) (node (lf 761939) (lf 1062927584633421838) (lf 761939) (lf 761939)) (lf 3440927)) (node (node (lf 119307280507029) (lf 105558753935388) (lf 119307280507029) (lf 119307280507029)) (node (lf 8523341871) (lf 138004682096720) (lf 8523341871) (lf 8523341871)) (node (lf 1892547) (lf 8560036937906308562980) (lf 1892547) (lf 1892547)) (lf 3359067)) (node (node (lf 1035923583015338118) (lf 864791189650931766) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852101) (lf 7969732104954111623176) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726061) (lf 8707908129171172032550) (lf 15906726061) (lf 15906726061)) (lf 1008895936929988632)))) (node (node (node (node (lf 1204359) (lf 123151745310748) (lf 1204359) (lf 1204359)) (node (lf 11745452171) (lf 9371909865326282195008) (lf 11745452171) (lf 11745452171)) (node (lf 1044953874296258756) (lf 8560172030501967134728) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 17248919785) (lf 972878680488017976) (lf 17248919785) (lf 17248919785))) (node (node (lf 2885804043) (lf 1143993478645252112) (lf 2885804043) (lf 2885804043)) (node (lf 134702591025331) (lf 137998239399950) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426915254295) (lf 1153022669072302092) (lf 65426915254295) (lf 65426915254295)) (node (lf 141304358953151) (lf 140751984590928) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 83418980840614172431630340) (lf 8264961083723387158552) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105565532897432) (lf 891813891691561016) (lf 105565532897432) (lf 105565532897432)) (node (lf 6510321741) (lf 882786896194338836) (lf 6510321741) (lf 6510321741)) (lf 3277107)) (node (node (lf 1288081174635397134) (lf 7527055302971760164908) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 614467) (lf 1108013062084804712) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 9076680879959936892964) (lf 16443613413) (lf 16443613413)) (lf 3424633))) (node (node (node (lf 9463472261) (lf 963875879145463872) (lf 9463472261) (lf 9463472261)) (node (lf 103915460010125) (lf 828747552714588168) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162629) (lf 1107960283043332104) (lf 59928820162629) (lf 59928820162629)) (node (lf 958517) (lf 9076897063737167347768) (lf 958517) (lf 958517))) (node (node (lf 95117487743109) (lf 6715425569931664982032) (lf 95117487743109) (lf 95117487743109)) (node (lf 65424767508519) (lf 1107970730417373204) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061472918) (lf 1153049057351761932) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260675) (lf 1153055659521900632) (lf 3260675) (lf 3260675))) (node (node (lf 100615582834823) (lf 918828887084204060) (lf 100615582834823) (lf 100615582834823)) (node (lf 1466539) (lf 972885282054144068) (lf 1466539) (lf 1466539)) (node (lf 778327) (lf 7305649325995941199894) (lf 778327) (lf 778327)) (lf 3473729)) (node (node (lf 6509764625) (lf 8264952088618760306734) (lf 6509764625) (lf 6509764625)) (node (lf 918844288368394372) (lf 5534653800828964536328) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6912794663) (lf 8707836070477622345764) (lf 6912794663) (lf 6912794663)) (lf 3506559))) (node (node (node (lf 4764852231) (lf 112155823800355) (lf 4764852231) (lf 4764852231)) (node (lf 16040452239) (lf 1107970729612066824) (lf 16040452239) (lf 16040452239)) (node (lf 130856783528134) (lf 5534689831825006821388) (lf 130856783528134) (lf 130856783528134)) (node (lf 140204310192311) (lf 8560262135479863541828) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 11745222795) (lf 7527136352371890192400) (lf 11745222795) (lf 11745222795)) (node (lf 101717107859607) (lf 1130512369127571492) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973286937) (lf 1153011674090078222) (lf 5973286937) (lf 5973286937)) (lf 3260687)) (node (node (lf 31337759301641) (lf 98961684070428) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559213) (lf 1130531063107223622) (lf 12953559213) (lf 12953559213)) (node (lf 140752589668572) (lf 1062931982679932950) (lf 140752589668572) (lf 140752589668572)) (lf 3211601)) (node (node (lf 125906229502117) (lf 8264961099116549947444) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 6124985639985762959368) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108541542600) (lf 1153022670817132582) (lf 128108541542600) (lf 128108541542600)) (lf 1008895936393117712))) (node (node (node (lf 1677860873) (lf 7379382255796850196496) (lf 1677860873) (lf 1677860873)) (node (lf 12282405043) (lf 972862741059141644) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 9076536751577721241612) (lf 16309215443) (lf 16309215443)) (node (lf 1693418338862825560) (lf 1062958370958999622) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 9731940489) (lf 8265105194513416765456) (lf 9731940489) (lf 9731940489)) (node (lf 4362543159) (lf 91269867634726) (lf 4362543159) (lf 4362543159)) (node (lf 1810643) (lf 6051207677487115059220) (lf 1810643) (lf 1810643)) (lf 3227943)) (node (node (lf 101715094446217) (lf 918844280247222300) (lf 101715094446217) (lf 101715094446217)) (node (lf 17114341567) (lf 17181925456) (lf 17114341567) (lf 17114341567)) (node (lf 1925283) (lf 1153012775078117412) (lf 1925283) (lf 1925283)) (lf 3318163)) (node (node (lf 2617548809) (lf 7896107283534492270646) (lf 2617548809) (lf 2617548809)) (node (lf 48933166948361) (lf 1153011673687425032) (lf 48933166948361) (lf 48933166948361)) (node (lf 1067481769849749676) (lf 9076861025044543668262) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 95668450738204)))) (node (node (node (node (lf 1335435) (lf 864785697394393132) (lf 1335435) (lf 1335435)) (node (lf 59926403915789) (lf 8265105225299742343240) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044953874296258696) (lf 1153029265873731592) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 140753462198504) (lf 1107986671322398776) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 7453250302387237781643) (lf 7084324422609508073488) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702859493557) (lf 1062934733740933134) (lf 134702859493557) (lf 134702859493557)) (node (lf 103367511432038939215151126) (lf 9002893890470824935436) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445881521099733975230) (lf 140753058463824) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 810731505810817156) (lf 7896071238244798824472) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 516147) (lf 1130522266074546232) (lf 516147) (lf 516147)) (node (lf 761941) (lf 1153029266679037972) (lf 761941) (lf 761941)) (lf 3359031)) (node (node (lf 794653) (lf 8264952087519248678956) (lf 794653) (lf 794653)) (node (lf 1663171) (lf 1071986464089030764) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 8560181053094384680996) (lf 16443547813) (lf 16443547813)) (lf 3375485))) (node (node (node (lf 10000375941) (lf 1008911876090257472) (lf 10000375941) (lf 10000375941)) (node (lf 61026049777679) (lf 1130512367248523272) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939107644646129676) (lf 1153040260990173192) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16443654372) (lf 7969885260326791331908) (lf 16443654372) (lf 16443654372))) (node (node (lf 918813498284261508) (lf 810727103401459728) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 65424633159703) (lf 972862741730230294) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106603593) (lf 6051198666989325418510) (lf 48934106603593) (lf 48934106603593)) (node (lf 3547567) (lf 9076897090125446414440) (lf 3547567) (lf 3547567))) (node (node (lf 963853893275631750) (lf 1144008871808172060) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224227824150015983770) (lf 1062957274601717828) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114603743) (lf 8707601875600417259542) (lf 17114603743) (lf 17114603743)) (lf 3195205)) (node (node (lf 1335331) (lf 7379562416274619760686) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 7305541231908302716936) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 8781695104366632828964) (lf 15638257831) (lf 15638257831)) (lf 79169333723152))) (node (node (node (lf 9597689991) (lf 117653516222531) (lf 9597689991) (lf 9597689991)) (node (lf 1433773) (lf 1130481581190922252) (lf 1433773) (lf 1433773)) (node (lf 130856783495310) (lf 6051207673089068548108) (lf 130856783495310) (lf 130856783495310)) (node (lf 1112522164304265398) (lf 1153040265016705092) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1140973581) (lf 9371810759746200797200) (lf 1140973581) (lf 1140973581)) (node (lf 105015642742935) (lf 1044925283906158628) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441666201) (lf 7305793436785970806798) (lf 119311441666201) (lf 119311441666201)) (lf 3162391)) (node (node (lf 5972893717) (lf 864791188308672540) (lf 5972893717) (lf 5972893717)) (node (lf 4362592311) (lf 1130537660177088582) (lf 4362592311) (lf 4362592311)) (node (lf 106994141370981130044981282) (lf 9003056025554968707094) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391829)) (node (node (lf 1026919682161262724) (lf 900818887158333492) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729259987013) (lf 8707529810309797806088) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943787) (lf 1153029267886997542) (lf 16040943787) (lf 16040943787)) (lf 83567380234264))) (node (node (node (lf 84122371432583) (lf 8264825971336519286800) (lf 84122371432583) (lf 84122371432583)) (node (lf 16308953267) (lf 1130534357749841932) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610181) (lf 747674509326467084) (lf 64327403610181) (lf 64327403610181)) (node (lf 2089211) (lf 8560262136579375169606) (lf 2089211) (lf 2089211))) (node (node (lf 3422740499) (lf 783709901133414424) (lf 3422740499) (lf 3422740499)) (node (lf 4362543157) (lf 1044926383417786406) (lf 4362543157) (lf 4362543157)) (node (lf 1827027) (lf 9002686729286012026900) (lf 1827027) (lf 1827027)) (lf 3424553)) (node (node (lf 828746454143238280) (lf 1144024264971190300) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1144019871287656622) (lf 1130533263338471512) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1876069) (lf 7969822192339821985828) (lf 1876069) (lf 1876069)) (lf 3514795)) (node (node (lf 7046750217) (lf 9371954895824997842998) (lf 7046750217) (lf 7046750217)) (node (lf 57729796874249) (lf 8560036922513145774088) (lf 57729796874249) (lf 57729796874249)) (node (lf 1958123) (lf 7305793459875714990136) (lf 1958123) (lf 1958123)) (lf 105557613084700))))))
set_option maxRecDepth 524288 in
private def p23613 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27280fc6a5203b14fc2ab501b83de406606a8090a02f1ebc3928322822f03f40a88481006a045a80acf4b1b19038e071807ca0270e541e3874d0f1e1b843a4879d0db603f4098819b0566044c1408314a023189432c4ff99ff23f72807c02b201b403403e455d8aba3ad2806c6c70e5e1d441e1c39507853eb624c82b91f59402e0348fc4a0133bf4801500783963bd237bc6f7019d40160a58d0aa00700cc07e8481031a0452800cd0b18de3ffe0c689029ffb0e6c1dd4ffb80ba03dc07a8c6f1996025411f8eb51ff3033c7cc874a9fef141c28084ae9feb164477c4fd38e7e1e7402e8fd29fe700d424080fd075a04c439e86df8f361b7a7f8c4ab05b605027f7c24b067d3fb6212845c9fd717642f54fe99dfa0eb27f3c1e9047a3de214ec281053a0a7c6858daf090a03f408b4f978b7a0e742048f969fcb094478e4fe38ade15c40124fe181c6332a78fc39d0b76102478f4fdf9b5a3f762d78eb48457092c115809b04353f6e2b6863e9fab01447e34da99faa36a27ecc5bd080a3f427abcf5700f93f5e15286449fab18746d94fbb9f760c5a7e9c7491ecd3c4e16c81f082db05b47894fc987363f227e8c5930bad3d5e7ab873e9f9f00bc7a44fc9808e3f227e6c5bf1e413f2e0e581f09f93103c1dd4fc7872a16cc24983c69f8b06446654fbd82fa0242119cfbd17da038c665806903fe35aa114c23304520cfa7e1c24f1b5d3f0677b87489f7f0a940924fbd80be332c03081911a713eee1c78db29f73197432f85c10ddd3ede1d586b18d621cf27dac5730c7d3d261c9858b08fe0eb225bc39d080e3d2225ac4b509fe12da7d9c6250b3a15f27d8c48107593ebe1c9805b07be12647d6cfa31f4a04c27d5c4eb079213927d4c59d1e953b4e1cd8ed29f4f19d43378d7d054a36ba7d2cf930e993e8e2d98499078d3e860b98061011d0bae2e3806507ad0ba6174832f05d53e7e01b80f11eed3e762c885d69f37014c04a80088def1bdc7ccc7930da93e5e25483d69f2b15ec2b6825100d207ba7c9c78f0dc10ac620a8090855b0ac419382ac9f2315041e484ae9deb01c477a4f8f8a7a155a7c6c5450c061a6a4cdc34706a2266a0a2c037011600540604141828a005c0a04f8b839201040ec4647884a1162321c6470aca190a7c4c52301523ca42f482251f0f1e9c384c7910e11027622f8457013a03620f0c5a103c13e1604c80bc9f0718942ce86409f03156c7964f7f85aa0b3c19f4f7d86f20b8a768c101027d091676882449ef73dec74d8e910ce638627bdcf7b1d2a19c470b4f7b8cea19bc70e4f79813203627bbc09901813dd633f86ac8cc31894322465d8cba15b43304f738a523cb23dcc4f50f713dc629e85550f7313e422b455b873614a41de41b7835206da2acc55b09ea1562396c7b906461cec39647218f321c820ddc39b0b3a0ef20dbc1a10336242a094c129037606dc0d989009edf069c0d0819b12013db60c580be9ed721ac0cf887e8d631ac43a38eb49ed300642be4f678b6e3ad61ca83c4876b0e6c1da4e299d6a19c43378e289d6b38dc33a8eb49ecb0e5402e83c69ec70e6c01e83bc9ec309dc19f4f5f81de03a46534f5d8cce19947114f5b8a7a11627acc6370c6a22fa7abc79d0d853d5679d87549ea71d1c3cd86c08f5b1eb43d7875c9ea30ffc1f28a3e9e9f121c7a6c7a50ec31e643b04f4b873610447a4c03d07753d1e2be86810c561442314c6290c7d3d163cd86ae9e870d841c047978f4a19ec35dc6bb0f2d3d061a386869e7f14643424f3d87260eaa1e0c39507813cee3cd87469e7325ac0d189029e6f067443a4f3580be019422c4f3380e21162313c63f0d02189a798c3930b0a0fc41d54f2f82be12044944f2d8a7a1552313c6270a21031e08081208187030c00680c69e5719fc2a186570d3d3ca61a885e90d151bbe29f867f0d520ddc35041b59de21bba094c129121606c44904129835a06d44b941238246003c0944093839200ec2cf82a303bd0246049800b01213c9e03080909e4b011c1db46b580121ad435947798dce1de2791c59307693c860e582d703e11a761bd869c9e3f129c1eb4f1d839616fc0f74f1b85c2093a78cc09b04b2036278bc5c70c4a0b6c32f4f1584ee0b92789c10102851a8e33f86a29e230e6c0e4804900493c3e2cc844307793c363ce86da9e17168402483b89e131ddc3a2424f8c4a197a04fc18b013d09261278249067d1db63c7876c9e0f14a4782c425088d3c0e00e81469e0317240f8413d820204f20f9c1cb0b9607ca77fc7410d9b1e4c3664efd8e863bee3c786dc8f171e4c3c54ef98c4a18fa77bc79d0e7d3bd62e581f09de71e2c3c987408ecb1ebc3b247058f461c123b5c77f0ed53bc635d87688e471dac3bf87228d3b19fc34e4eef8c6e0d343444eed8ac2196a775c6e70f3d3ba63d887a11dc9239e0cd88e69dcb0d2c7724ee7839a073c19f4ee58a4e18dc3444ee39db20e02770c39f0742144276fc4c108ea122276ec475093d084e13b821306b20cfa76dc2ff0c6e0e043438ed98f421cca76bced7035e06d44464ed790ee06c44814ed58a4e1a22769c59d07751bd63cd86f48e731ee41c086bf8d7e1ce23c0c6b10f02157a768c6930f6a1c4e3c887128e1b1ebc38647a18f461e82375c7af0dd51bc63bf86f08dcf1ebc3d646bd8d7a1b9a767c42908ad) (q (ReplayFast.packedGroup 6 0x96669c8003049b03d47e2424b8e5e1bea0b6c38f063104960018179007236a403081011f7e36bc3318db105b612ac0b64005800601d40bc80391b3636a4031824b1a7200146be8f13204636c420886631b1a36bc1528315024a0acc07d8fae800b092c69c800300c636a433580051b61092e6d487471afa08a63358db10b9212ac1708fc28147000c6d4857f0b0a405203acda91b36000c56d8ad91a1601d405186690cde36c46d78db30452412c0b88d3903220e3c665831300be03d414f8297049609547f7424b81b209b47bc809b0c3608ea114cda907d216a41ca82b305b634e424a902d1f4a0f1a0a1c18d0159028e6d485d10145044e212844a814701d46d382591ad6342c6d48d9b072a050c69c80a31b5e198c6d88db31b5e000c0be8d0b071e0c5c18c82cf055e044c6c68411012203dc80041139b52160c01a84851fd20a72051c00302fa36a42d48adb15b23ea46c6803501460acc15f81e5062a0c5c6d8829f052e0e0c19f81131b5a04bc80981911ff6332c125886e82270c5c2e0824d049e1244135901310dd028e0018fa91b1a00d407e817d1b523ebc6d88917059e0b540e18da900063ea46c680fd1f5e36c401a858502fa16a41ca80a31d6a1d243ce873f0756198478085971b55028e6d480fd006a16142d4839500062b6c56c82811d6a1d243ce873f0d661b6c1d58009022610b405182289e03000c56d8ad9085a10f4114c22918dd2fb62e09046922f18946d485a9062e09ac439901309223ee40d48916878b03d466541439a16000c6d383751b1a00d46d485a9072a050c1e387490f3a000c1ba8d8d072a05f41e282d3059a2fb46d943c5800605f47dd41438922000c6d383751b1a00d40be8da90b520e540a182d3059a36cc5f6879d0e920f125f6cda90b0a000c56d8ad90e7e0eac216822918de10f430d8daa8287000c03083170286003c135808a86eb00f42088fa084b301d46d4800300c63c4c6d89057000601d40be80631e2636c40e58d0b1b52366c56d8ad90cc636bc7d48d8d0e8e34e407e8faf056607ac18a831706aa0a5c1ba833f04b23f123a3cda90006018c7898db10cc636bc0be81cb15b62b6416b81eb03e20c5418b85c506aa0a5c1ba86d5867e096422d407580ea4142119c6751b4d01d66be8da91b36000c03a83df1b1a3ea481c40759afa36a403a81fd1ad501d600180751a7236a40308d7d027a40c2114c0f70452051209ec1cb05c23c0203acd7d1a16366c00180fd00ea36c40718d6b00c60012071c1fd1b5100162e4800480eb0e547d6400583960012001cda917da081c6be800300a240d46cd400397da36a41038d7d03fe35ac00190331a72072c03885cb000b07bc1288fc480072fb40028da702ca00146d48d9b0b520e545f683ed01c612441e3874b0f261b543a3879b0d8207fc6b582071afa01d40368069046612d4665807d20b2000c04ec23d019d01d66d48bed03fe35ac0e582071afa3c4c25a82d71e4100167d18d0b1b522fb40ff8d6b040e35f40bd80051a720b5c036813c800b2fb40a98da917da07fc6b5900b1b52366c2d4839517da0fb40718491078e1d343c786e10e961e4c36a81ff1ad6072c04e8003000a01d409882b303d608f412880cf199502765f68da91b3616a41ca83ed01c612441e387470f361b040ff8d6b00fa036c7f081cb04a207bc2e2809c9f472fb40158da903fe35ac0e582071afa403c69c82d700da07ac1288ccb02b6366c6d485a9072a2fb41f680e3092241541e340e39b522fb46cd83ed03fe35ac0e582071afa3e8c16b806d02da07ac68582511fbe00ac66587470f361b0482d814901c5416e6d48bed03fe35ac1038d7d05ae05027d1cda917da07fc6b58d3920163e8a82cc1cb05b217240f64fa39a7236a45f681ff1ad6081c6be8f131b623e8c82bc6691b4d3e8e5f681531f4541362128456a093072c0f881ef059609227d1cbed1b52081c6be900f1a1605ec6cd839507da07fc6b58f131b623e8c3a6878f0dc212640e585cd124a106c023904903d60acc09880fb024141266d48bed03fe41246b5500f9b522fb46cd81ff1ad600ac0a6904d00d2332c80790571b61403e6d48bed029a0fb424c8233201d415e6d48bed07da07fc6b581cb040e35f416c85c903da3f7c82ac7470f361b04071504d97da053407e8da91b360fb41ca81ff1ad6072c1038d7d1e2636c47d184990e9a1e3c3708131056641340f84f1383963c4a829c4a909cd1d7e3d1875e9f630e4c2c28fb0a07b0e5481e5051a076369a081c1030a2141261289048a09f12142eec393075908ae2ee822a9e433c84826c1eb0b8a094422d504b871e0c5a824c25308b5411e34a86589fbf094c7ef4233846636a27e1cda90ce23f0a822c5971df1410e6d490418b523ad281fd03f1b5140ee81d8da8a067072c819503f8cd236c281ec495078d40ee33a8d7ca07319c46d75035809e40d40e58d6aa06f126c3b4c4f30ed21e643b95035809e01346b58d3920670b5c77a50318cd636c27ebc6250b3a3f5a789c5c91e2540be0bd84e6a05b03f40a88130a04305dc8104f9780de3e5a815c4510a2140a61ce806f095a0f5a003c007019d409e309845a88bf1094288445b88b6140422f5025819e1b4e3cd86d29fe305d47f8502382f2408601c808e9f93164c7e443bb8736010c1dd409d8a82) (ReplayFast.packedGroup 6 0xfbc1f18d8a8e3f1c7c3a2cd6d03fa36d238fc54b0e5625f438f81fd1a1e0634639471f9a06063463346f781b60efc1c287270b4a170c37b867503fa35b237bcccf1ade31cc38f8dbf00aa025411f86f703d11cfe2a384e88e7714f432340099df60022397c921033a242a395c3fb07c6367a394c5cb07091c9e2de83848e4b039c464471f9ade367c15b82bd1b85084e796853d04251c763358db882a305447f9471b82be400a38cc3511f1107c601b81f0822b017c08a471787363eca380c6631eb90e9e1c983a687530e4c1d441e9838607a21e3c395078d04961fa81248dd31cec37446af8efe1aba37fc77f0ef909d639782748bc31cbc2f046d18e5e1b42363c72f0d8d1bee3c887528df31e4438046f38f321c72370c7990dfd1a863d186a08d371e8c34d46b38f5e1aca36ec7af0e3d19863c786608db71e3c37946d78f261d62365c79d0d9518b63cd862c8abf1e242af46d58f0e157a35cc7850abd1ade3c1855e89e71dcc27946b38ede13ca357c77509e51a863b884f286471ca4191469f8e560c8a34dc727064509d638c82748cc31c5c13a40098d6e0022316c6af0011178635c80088b07015c7ee42b182fa0ac2175c39d05d512ae1f58fd483c307240f044a38cfe3e3223dc05d1ecd117e1cd8f2487af0e6c78743c587363c8a1dec0691e3104160c4810484371a0431641cd839a086a1dcc67f0d350ede33f869e875b19fc35041ef839607ba0f6c1cb03d9077e0e481de83b707240ed41dd839207720f5c1cb03d50eae1cd83b687430e6c1de438b8d0617821c2c39d07ad0c561d0847a83b307240ec42e186a63b52166c39b077104f6036813c857b171c81442bb80da3f32152c0691fc908a61bd8f2a83e701c40f9416d87363c2a02cc05700ba330a002c33706620b92001c00302da366c0028057199603d40b68d9b000a01746b5800300b2018411480571996022c006829d84a20362114c16d1b36001402e8d6b00b2000c0b882291af907c607b808a82db000c02c81f102da369c0b9905284db05c479341f18006102c6d3816d80b236a433a86690cde35f46d88daf095a3c5a02cc0591afa000c69c8da903e2016c0b68d9a8467018c0e5825103dd08ae27c845c83e3001400180591afa36a40b6c16d0456369a0b6d03b00b3000c02c80631a7207c46d38233000a05b4205829c8467000c0f88da702fa016403181cb1a72016c0298d9b1996172c205901a82db000c0f88da702fa016403181cb1a7200141ce85cb1dea102c0f782b32042023c04883d7047a4064685803701b6124466580fd18de04c404a86e102da033a0f8c00300b2038c81f416d8f1e1b5a02ccd391ad608cc1368da702aa34e46b5823300b2342c166826d02da369a08ac0f50115016602c8005000607c42038d8d07260f641368da705de36a42d581c301fa120409280350e8a1cf43a187770f361e3c37c86af0dba002408b8115054a332c04b82bb019a07a215dc34b05760af419187250f5e1c6c337829085ab03d406c42a580b20014001826d1b4e0b34032800301ea0a9404542cd9b520164002800303e2101c6c683d904da369c03285ab02ee022468581250e8a1d0c3bb878f0df21b748018c6f0322332c1e482cd00b2070c7f342cd84da369c02c800505660afc6d885c71b52093c3378dae83e309b46d3800303e205dc68582a500b200140328191078a0232152c003007a00dc1528d8d201231ba152c0031b52009c01e8d8d07ea3ec20f8c26d1b4e000c02c800500ca070c0018da9011e024401e80f51b1a332c1fa81f0853b000c810900484db000c02c800508160644665824d81ea3ef2119cda91afa08cc69c8d6b1afa36a402c8005000608ae051903083e30e4c0018da9004e00e401b8d0b18de03f47d88f9b1e8a1cf2092c0351f61028e205839d094e0baa002c0031b52366c126800507d20f7c6d383751b1900161268005029236a414e8d7d0146369c3348db11b66042616d904a81470a746be824d1b52366c2d480031fe236c40f88db31ad609b414e8d7d1b5200140a4824d1fe236c43318daf000636cc1c78319053e0c5c16682d303e235ac0e181251a160dd46c68035014601846cd8395011608ac01b8615199631bc6d68fdd012a1d243ce810883e3093414e8d7d000636a43318daf1b660184002814915b62b640e582d7062e0c540f581f1070a0e2c14b85c50da90a761848004845336a433a82291b4d09360028d39049a4012115c005029236a46cd85a9072a2b6c56c833f1dce08ac6d58f011f6d093600281491b36000c6d4803902da369c12683d907be36347d48daf0ce235f48108017024105b66d486751f4e35f40b68db2849b000c01c8005029236a46cd85a9049a35ac6d9829d04db036c7fd826c853b000c045805f0c2a116a126c003007234e4002814900c60934045425989ea084e27c8458821300d439f86b3075a0424004407586f2084a002c0031b52173403a80051b4e19d4334866f1afa36c46d78db302ee3f5c20b904b05b60964048400580ea366c0018da915b62b640bc800507b20f7c6c6839b1f523c946d784e709d614a4331853b1b62128c22f40e380c63c4a002c075000605e401c8da91b3616a40028d6b0386038c6be81251b660e3c18b82b304b2022c02f8ccb20861d3c3bb86f903d208fc136c6151b59))) (q (ReplayFast.packedGroup 6 0x8fc2038d9f0cd219bc3d78da28eff04ac3bf84071b2219d4334866f0f0e35e23bfcd9f0cea19a46bd8da31b4a05c4084446b88f63d5423546b589020ea20a1c61d1b75050601a80e7012a10e40a1413f80c22b6207dc77f189d033677b8055038604fc0a08ed101f60acc0f480cd0d6a341c635803518b1341e37b80311a0d343650f8c6c8bc301840b881f118e2025409f8ed101f6178468649f980c207c46398095027e3b4407d8d0f0bc300c42f0490b83e2319c070854b1ace319c48589f89a171bdc21c8bed8e821b5c2a5846a818f031c6394a1f8726025437b8033143e1cf256ccad901151b4623580ad0da21d6a063c03317da12046878039018d2fb61c980950872287c5f64ccb81b603dc2a5886f98d221bc4fc4bed8e7a0ea250fc62d01f604fa492c4111b151ebe6d08da50d92116a3c3cd351b2e3c5c6ca477f9fa61bda3acc52908891cfe7e086f6847f08fc03187588def00cc3c346c98c4a2fb215bc58b0bb908fe6d8823f1986333c37b8cc10d920adc001877f1992024406d81fd198a11ec3a586d70e7e052c0aa8cbf205e333239fc925092a333439f84708eff01941758cd50cd633140f89021189e32fc0a58ffe847f064415b809101ee036c3bf86c90dee000c69b8d3118be015c23d80950e963e6436b80cf047e3504236843b0c1e34fa3bfc2b70dee000c0328091011e036c013803d006e00e40c88d3d1a6a317c6d7809508721dfa3c8c03d0b260b32364c2b709ce1b223a3c5010aad1b2600186c90f2233346c383e319911c962dd85d68d930adc00186f70d9206446b546c98e8e00f4032808e856f0adc07b86c90f5e1c9415b803712ee330c0be8cc503fa409c66747af8d921c9415b86f7204e00dc3c280f712ed1e160be8db28d931c943c28cc90dee330466684950d92287a3cdc1911a6d1e1639286c9056e1bdc07b80030426039c6d347258d920adc37b800300ca0bac39387290f0a05f468580f705d22b6c637879b0e491e8e464812f11c51e1637b878500ca1c9c17581911a7634f43348d428f0b36ac66646c980061b2437b874702fa1e8c3c2845b04b2138c29e86110aad1e8e03287270e521e8c3d7497780c60232395c5bb20211b2639586c9056e00dc1d586470a7a138a3c4c27d02091cae36482b7006e000c6be872a8d930adc01b8788856f1bdc0018d9b056e05e40be8ccb1b721b246278cc7197e10e40c682591e0a25da364c0031b360adc3bb86f702f205f46658db903221b223bfc77f0f0d1b2662f8d371a6a36bc04a80330872015c05686c90d9a3cec3a0855c9b73019439387291b66331466781fd198536ce56d8d3903fa31ba665cdb30f5e361c6654db39b66064469b83db1a6936ce03287270e521e8e3d18db307e234e26d9cd9103fa35e215bcd9b0dee000c3a382b7189e331c6608ccd1b56332402d84951b66333c00187471b7136ce01985a90f0e3f041e34dab80ca1c9c6d98cce9437120450d4da98a02155215bcdb1056d1ac601987870b521ac2699c0630e9d0ade6df817700061ddc15b8d9b0e8e1bdc22d82131b4e34cc03f874f1b5236aa6dfcd9b00061ddc37b8dbe9b8710e44fcc0330f0e11ac3c7c6d70e810ade0018d9b0e8e1bdc03282eb0e521e6400187770ede36fc0bb82e90f1e064469d8d431a62152c15b89f89b7f064462f8d3b1a7a33dc6d78d35012a049401884390eff3bfc05647478e8e0194393877f1b1e0fc46da4db9999a1bdc6608d871992125450fc0030a96084c50f4db385d619a466a4db19b0e409a6d7cc5f031a33da6d6c1911a75369e47281910a9634ea6cdc79d1b3534ce6998d7b1b4e35fa6d5cd311ad2369c6b64da98e8a07f469e8d9f1b4f152c24a8a1e9b3700f412c8ffd075616640894d8d8a9636723cec03d0f1301943ce47838f061e226c3c0650e4d35f62c98ffc9ad734ec1f18d36884f109c04f4ad795aa2b5c2884d39832234f2685ccd5199e19ac6624c6f832234c256dc1911a651e6e15a82b71a8515762ae8f3c8def31bc68580610f361c9c37b8039006e2b6c0014d0b80c21e6c39386f7007a003c001874702e604fa665ccc907b6331a3cdc79b18df018437b8ad9801e04fa3cdc79b00061bdc007803d006e2b6401c8adb82e6020c3bb88e30426239444688e1097a31c40c68d0c8f371bdc0078061027e01843cc872900061bdc007803d006e2b640b98083122e1dbc3bb879a95b301843bf87850e5204fc48bc17102e61d163a28d7e9217319c21c8d6690df35e421c8c688f0b1e146cf83f11b151dfe1fd83ef1b211bde37b806100061dfc393808d011e3e8406d8171042635fc6bd854b07c6287c2498d87027a1dd46b247998b860e123bfc77f0f311ebe66783f1198d1e8e6b783f11acd1e761c285611ff91e6e2a588e48f331e6410980030e561bdc030808d011e03dc0b8816b18d235fc682818d0a9625f23ccc6f700c20af43c7879382e2023a3c8cccd07f6333a3c7cd7f0f13361c3348d808f0f10e4798478587ca0f6c6c847838cda19d46e1477f82e6139a3bec4ff0a0e11623bbc0e701da313a395c72b1b3a0f946da477588f61dce3a587718dae11c23b7cf2d0a7a08aa37bc0610dee1d66394875388b61d3e129871f8b8a07ba37bc061011a03dc047816b1f42000c37b845b0426184c38f47478e8e36741ed8d8e8e8f) (q (ReplayFast.packedGroup 6 0x3a842088eb3011605c471984ff01da152c0c68dc70b423e0444a412581ea017c26c83d905be38cc0a88df70aba022c0bb817d02e234bc7598d61089a1d2409287431df61c6c65c838d1d76103474685b70411049616f8e3300be03d42ae808b02ee34bc0be8eb3090200d426c83d9024a177475d858d0496371a226c2df1c66017c07a855d011605c46b0817d1d6605dc69784d907b23bdc786844d0e3632e22aec1511bee13641ec8027007600e46e38d2f0b1a07e475d8415081a3acc74684811fa617720a8c2df1c6613641ec80f500be0a9411982511d76172c0f585851d1a0acc16b8d6102a213960458449801a03620a8c05b072605dc0be8d2f1d6612540a842df89b20f6402f8ba7174a13fc6e3803b04963aec1c6844903fa32e46fb823304a215842e581eb03ba077c7468277045a089c19f82df1ac2016c75a873f1d41092e02f80f50076022c26c83d90746105420685951d663a3475081dd03be08bc1408cb904b610e41258d2f02d6358425a80ed092a23aa125c03302921204125811982321d0a26cc0f500be02440468027007600e401b8dc71a5e32e42c684d909ca38cc27fc20303ea3aec1528df689cb05f41368eb31ac2120438d8efd0bb9136602f80f5011a00ec6e3809109b23aec1528df703ea38cc0be8eb307de3a8226cc20307ea38cc0be8eb282333bec0c6811888d700f4209808c889b00d424083a90bba10b42c68f9f045e371a224c5a50b5608cc6fb438d813200dc07a838d1b8e08bc05e438d80be03d40fc8df704a23de216ec67502ee38ca167ceb303f207f46e38e33012619bc763425b889213e4226424b806a1ad211fc5cb01aa07ba0a1cf05084a13d422b405584b61c7a000c23f00020154664840b02863332104c05b207904fe2e48f1a81f700cc21c80fa82131c2434f40fb88da1d5c3aa8ef71e761572067c5c903dd031e27f850708b9025e282850f08b100060008055877e015402cc0630ea5000611f80030002025c0738058812f025c6cf84151b39025e205840d1b69016611f8001027e015403183d90006016406381f1012e31b2063c06307b2102c0f8809718e10166000805500c61d4c11f8055081636b40b8813d0e3a35fa000c00301ce000c11f80550976018c00081f1018e152c0678d9f082601643cd40cf80c60f64206840718e6364404a803308721b440c68d0f1da234e2063c05500c607c43a7845b000608fc02a854b0b9a0f6420384710eae3bdc33a86690efe21bc37b80e318ed025e37b84390199000602a80630e9e000422d823f011210342038d3902d605c416e4001800608fc02a80630e9e025c2a580010b9a022425d83d90ede11c447b87571dee13043bf85cf0bb9025e001805500c61d3c2a5845b047e022402a80630e9e12ec0f183d900e6000c2e581ef047a1dbc238875504c2097c36988dd114e033c1a28097012a088438386e10cea082202cced11b1636740018d8d1a12084c797405580aa330c11f83d9000601646668415081610446678cc9198e042407d824b018e11ea125c0f7085a10dc0a2823519a104260be81fd1989016602a8cc3047e000c25d854b0286332402c824b198a0b3c0848cc1092a05544958559071e247c0ce89088213152c1ec806103e2313c3bb8109199e104c663843908d504261258cc50cd233540848cd6859f16dc1ec8149010e05c40bb8cc1197e12541e3874b0e9a1b5c3b684d90902120c6638cd30b3a0e842168468849719d4667861d19ad050e001854b097608fc1ce840d00ca101c66786750cd219bc6628cd519a6335c1c785c70c4a1b2412786590ede0b6c1678545198211740aa850708561cbc663808702ee32fc082848110c2009202ac055028618746bb4143847e015420a8143047e0f64001824b08f61d2c36b80e70f5d092e02a823f081a18746d240c78e961b5c234854709c90156063805504960e346378dad0006039c11f83d9000611ec3a586d709ca151c23845e1886e3cc21c6c7851b59092e02a80c7047e36b4205879a819b1e3c2364055818e08fc1ec800300c2245c0f8805500ae0e340668d6f0d62319a066c23f0746015c001839500c207c41ec81c30b6e11ec3a48751049603344fc438d871a35b42088d66871b015c1ca806103e20f640e185b708f61d243a8824b13f20e3420880cc871b17843a2405580aa35a42058d6c80ab04fc48b8061038601541c6840b1a1a367a1c6c055038636d450f8c70827f04fc2058924827f36742038d8e818f1e1c3bf80c7027e34e4001823f09760e8c20b806503e21ddc1ec8d0b0322317a09fc23f07b234e400180e70cea000c2a584710eae3bdc092813f02ee2b6a09fc19119ed031e11f84bb0f0e1dfc1d1841700ca0f64001838d018e242c6b740c780aa070c0f883a3027e031c33a8669143e332c63b810918f10e3611f87870efe0e8c1ec8003011205c40b580e70a961dc416ec0030a9612ec20b87830b8e36043398303060e37046e286250d92197c3b782dd11ba230c1c682a68ee319d468281250ee21d023c3c78718de08fc1ec800308f61d2c36b80e7000611c42a580028f0f1e1c56c8d6f0cea19a46b28d75021235da56cc00300c207c43bb823f07b211ec3a586d70f5f152c2384787800608fc1ec817101ce152c3ba8d6f0cea35923bfc23f0efe1e1c0c88d348f0f) (ReplayFast.packedGroup 6 0x89c2ef81cc852b16840248ffc84931294250851082d3011c7694157889e40aa0a2c5950542077a08fc27705cd02762c9840f0bad01d67628031189201d4013811f1d7602740a28cb90086010401f8e691b8e34bc0fb82010b1a37dc71985bf054a0aec67a8d610096113475080e500fa0ea43618e8d1dee17740a884851d663b1c2048f9c828b047c75d8027001600c462481451bee07dc6e38049008a39a469781571d1a3a840ad838c82af00c4624815701d63a820abc16900623124027815700f908b62de84090bad05a60188c49029a05846b08f971d65055e36286d71d4210e42364145806231241528f1d19ea08f4025809501ba3fe4746814500fa40943604145806231240ab803118920aec7cb8e3302d23aca08fc027001600c462481ff040e08146fb8e331b8e012402280411cd234bc65c83f9023e3a3402881451ac20b5c0f5823d04a233d404a80dd1ff105160188c49029a11ea08fc585006231241fc82051b8e081c71981ff1bee2e9c5d285832066172c67a8d612092012c06e814d045a0a6c03e81db0d86167c77b904f1d8d01d6762803118922e9c5d28145197201d408f8dc7013a3aec0ff820707da37dc71985af1d19047e0188c49040a3aec04ec46b1d1a00c46248fd91cd20fcc75040758062312404e811f1d7601d46e381f7040237dc71982bb02af054c6b04075806231245d38ba50b2a077c0ee835902ae358403a8df703f638cc113824880eb01b403a424982ae35840a48ba7174a0a5419f838305a60c5a0abc0311892055c0a68e33054234ba08fc031189202740a48ba7174a07fc10382051bee38cc6e38249002e01b46b0814d1a5e0a8408f4249880a41242b081df03ba0a541138249067e0b440f5409d806231240148ba7174a157474685ab19ea012c06e807d0d861b0436586d3013a3aec0ff8207040a37dc7198dc70b5f01c42e59049080b08b414d81d8813b00c462480dd012a012c2028dc703ee37dc038809d1e3910160188c49005216540ee821d015e10b42028e6908723a82202c405059916ae0188c490052160c75d8ea1054a03ac6fb81f7009e07ec6e3807d1c66165436181df1dee0a8c76385bd0bae3f642048e691e923aca2c1c06b006231240ff8df704a215fe2e581ee8abb00c4624847b9d420e362d78051005203ac1c68eb488d700c462483e71d410ea602583a8828b00c462481451b8e07dc6fb82051d76080471982a519ea0aec2ae444d8062054c6244145806231242358e33028a37dc0ff844c88d700c46248207089b3aec11781bc828b2e9c5d28145045e07747c585610ac60a548248249002a07b40e682d1067d0ea62c1838d9ea601f20a2c29b02890b7e27a84b284db02ec12d4135826a041211bc0610f2506f62ca81dc82a312042ee4145846e07620a0ced3055901d62df85951f9607bc0ef807503b904962d081de8063113401840ad8b420772018c031024a02b402c8df6806302b46fb8063024a33d48038031197200dc07b808d081610347598ebb0cea38cc16b855c8063049467a8ea1015a37dc03180310a963acc205872909521572018c38d1a5e06340928cf51d42038401880950da210b421c8e69007a101c1d540ad824a33d42ae844d02a2036c75080f719720514759838d1a5e057c0c6854b0eea3a3416f80ad0d9e1b6c0de890302e20c1c71940ad871a34bc0a880f7197200c40928cf5012a063475080db028202b4734842d049700f41d54151828a3acc226838d1a5e054475d824b00c211ac7348035090209b42068ea11d1a11ec3a48ef70bba0ea42bf858d0872371c65c803b059f08bc0ee426d84960184046826d007638cc0fa8dc68497092c6b04151859e0516226838d1a5e16ac208840b082a39a47468ea11d7600d423d87491dee3cc437b842d197203dc2e7814502fa05422e7c22f0d9116ae226838d1a5e16ac07b85cf1c6605f426c8ebb0d6a052c6b08fa100761b260fc8dc68d6b34bc7ff8cb88d6300ec0ec45cf89b207f475d45ab824a33d404881730abb06446b0444d889a3a82004c035072603f40048116889b0f64092844d1d660fec1f183ef1d763a3473480650e4e1e4430984ff8a823fb2226c44d1d76136630e8eca889b0f641f283f11d1a39a4032803d1f52023c763817d0ce238ca1c6c039071a3acc0bc844d1d1a0194205808e889b0e347598039024a33d422680f71d4232e427f855d1bee34cc26c85831d8915761c68eb3089a3a8427f812519ea03dc65c803909b211ea27fc3e507b63aec7e48e6889b31d2477b81911ac23e841ba84151cd21bdc75d444d871a3acc0bc803909b237dc226809089b3018c045444d871a3acc2088e69082a3aec750812519ea015c2d483d91d6a1d2477b86f7197200e40fe8e3303f2371c11782a103b10e3601c824b1ac201840b5808b024a33d401c824b1ac205ac1c68e8d01b63a842a583e3089a37dc6998ec50ee6160a226c3e30ee90e36030808b01b603dc7508cb90a96023c16fcea107b2101c2068e691b863aea16ec40d0119092e092819119e905460fe8e32824b017c07a81251cd200f4235808d01163aec2088eb302a20b74697415180be03d40928e6908d63aec1c68cb9007a02342038e8d1d42104475981511ac212d424a80ed031a224a0a8c05f01ea0494734846b1d760e3465c803d011a)))) (q (q (ReplayFast.packedGroup 6 0x27661ed8264937f15ac2fb49a587fa0992066c0cd1e7925e61c6800292d725ac024803d146125ae51d803b15a5258625382e6924b143c282839d08b123960c4818b03ba07242b3802491c7238c21d843714d9238e539843d1665235615181da8c8b0e6c1cf84448ba715b42b08644879f174c1e78416919306a445dc19f11151fbe7268c3107c239d23a9c1ab0fdd1d261f983f1188d0da672a8c1f07fe399a132c3690ea60da413287488c5318a41534877868a313a430cbf31b7a07fc6b8479380d60e123bac5170ee23ca2132c36904ca21840ce8775134a1e4c2948a010bd202ac27c84f5069e21dc3d38709189e2b6c4df4793833a1e4a43bc527069e0674492868890c30da443046058d4a181443b48ad8cae33323cdc12b0192065a23ec47d0d651b8634886e105fe1e6a446c64b13b121de1be83ac90c325ac1b1830712d60d1c1c089790e651e8e3d0871c8f27407c3c18a09140a287c501477f8a7223923bac19b033a23521b4c36907120da41aa877f06061dd23bfc953033622ea3bac36906aa190c430877f0d5638e21b4c88d033622b411e836910c21e4c4bd888d03360c444b084dd18da232432e81e504d621dc3d188e30c960bec6a487751ba931b643086ab0919232613588c892f70ddc3548cf492c321844a3c6ab0ab122361b4879304ca218449a86ab04c2123467a894704d625841ae8377042222340f288770196090429c87150de2065c097897b09ba15623c9c26b18da21dc1b488610d5612342ac84dd0cba190c3c94c6d98da2182456c26b04c222b245dc26b1175218613588609a1717240f64d098a323bba38cc2110e31341e2a083d30c8d341601c808c99ef1c343814cf586aa0c441c84cd780d207aa66ac21103ca090a172c2bd0e520b92668c92b0f49333609d82e699970dc429c8692999314f47f642918de60a42663c42b013d33062cd81dc8e5b1934138872d0d2125e63d0871f12f10da61358368997f19ec370869099771aa480e4cb9a02e1c0c111477580da07aa3abc59b03b50da63ab8774858307941b483230d3e1c8438982c098e307941204c6f8a523e3a636c6030ddd317e294901e98b30c8414842f384e20bcc1484c4f84220892624c5e90a461a325d3c5231e512e96212844495b7181c06a845c95b3130431a867a93b311d4260849e92fb14ec2ab48e587021cc437388e492571d8424448e7885625f22f7c5f30bde15f23b2c53511c90b1629886d084cb099413382c512561d9448c47ad81ea027a3c3c4750982192c24487ad0d211d963a4896b0f0e280c29084dd140a11d425d8635143e1c74504879f0f4a14fc3b2876111ce12244f5810702220dec4ec835904ee0aac153859f0c7e189435182e505ce04dc3a74a1f8a6e0dc432586c98d921c723c3c96b0e9224944858a0906e214e41a985270d121e7c37386910da2192432589eb140a04ec29d878693ef14a42aa40b7816e27da495ca1f033a24aa50fc19d06c625e41a3851f0d121eac35f89f9860e0e024fbc0b3004925f6068809e8a03140422549178d661d84217c42f090d1d8e2cc8ffc8a5b1abc3d4431d868e25f2162c267058a1d22149c2710c7a0a4a162c2670ea6245c0ce876305de0b1418e852d0a2625e41b4863512fb3b8c34447398a721b42296c2ef063a14b425d84dd12f625e432786350a3e19ec35a86888a5b0da439c852c858b245c3b182ef033a0b144be497f87023b64345497d86d2242c4bf83470a721ce4368492b8c6a25e2162c369097613744bd89790a6e04bc32784750589245e1338917124b18d4501491784ce099448c87630e92245c170896a922f1e7c3b288e7124a14e448b49258f3e1b9c36889179412242e352855891cf12ec26e8a05140614dc097864f1db90a4e1a682928c1307b40f9860908b517162e281ec8ec7099c3b1826911aa066c4b5476384d20bbc76b8363034e2324470830d11760d0e1a188e68dd31ba43b148e79dc61daa296c5590aaa1a94296853b12fe25ec472c64b0d211d263a4896b035625f2160c2c103220902149c2930de61e94344487791ce25fa430c86111ca21be0cf888c90c3066c0d4897c8f5f07946fe479b8c7219ea161c1e505851e4e3bf8ecd0c9619344fb478789661e1627b8f2c8f071374796424785820644123477f8c6a18dc4ef477590ee066c48147718f521bfc2a6476d8da218d43d887a11e7d09960a4875704ca1d4a3b5c51f1ddd1d5e0cc81a111191d4e79c819d033224623a4c19f033a281a3a2cf8704451d0e2e086588e7f1ec43d08eee8e3f147c31a86888e3b18d4170471b9dd61a22383c67b0dc31aec3d946db8ec2121a368c36b0c9a1a42367c111031d1b2677586908d8b16fc0f646b58d761e922efc76b0f6d17762cf81da8b9f1e9435d867c8b5f063468c45ab808a07622c1c64905cd15762f48cba89b316540ed44a583b607642b0800b03dd12361b9830f072111ee2ca846b80760772226c40d1b0d1016359875d09190ade24282b680ab01a402a43a980560fdc0a842d38b4201240ee407580820772018c031189201d46fb84d903fe3aea162c2c50e46127a0a2c04502890b462978475206d0b2e3b3849a8537010c1d542278b4201241d0407580ea17140188c49174e2e9412981ef03da005400586131d76081c1028e331b8e0b441658405067e) (q (ReplayFast.packedGroup 6 0x6bc699850f0a0a08cc20684608aff15fc1018d37000515fe5628b66881b018c2bf43338276060a0d7c32b153e06bc36186190f9d02161958a9f035e062428284fd0316021436187cf081a10542aa8ad3119207d456e80030a96059c3eb89250102021c12b802506662a2a464c4fd0a0a155457d8af70a96059c57b818903161f5c4928081010e095c0128a8d0667039c3ec40858656141427e8333073a102c16e855500720214043892502ce0574556429d83160a72199cd3314110cae0d7850f0a0a2af46998b030666099419584570a0a13f41ce840b05ba155458d8037010a2324534433380c6072c697857f14350cae199832b0c360e42581cd330a1e1414571c2a508b92af654f81af0d8618645904a7d82d6022a526c2350179286e5908b1707be2c4a11cc59b04720772425c84b117b06740d58818909720040cf88408f9f2b7c0fa8afe8d871b0c10181fd15951b0e56781f915d906be282850b035e05f40b888bd0d86072c7898d2f0966212c3e78729165d1f3e0e58189031602240438a01004a3f2c18787cf0336069c400484b82fa14140b8850b1e2612cc287844d18d91b0e0d7817102fa14142858a7d0d86163c2068bf308991b0e45e8a7d073a212c0d7817d157a1b0c4258a4d1606062428284fd031615545718265010e00943eb854b14351f5e3eb819b10292c0e044826515c70fbc1fa8b66957b22f40d78171007a101c046826501ea17445608191153529f645e809701ea095a526ca4d15b91b0e3618af083e30fa413241af953e06bc30d8ae8835f143c282818b035e07c453e41af835e143c282805f00c601940308abd03f22b04305846095a7143c28280f508b12b166878b548aff34cc28785050afe2ad6128845c953f00ec1c64a959ede2a7a0dcc0f508b906be0dc81ae94fb183c472826b04c2036422e41b98372141427e861b0aad06e601e8a7d0122099407a86190372064454a41b9832206e253ec00b0072143c2828085124a29f4205825708b12a7e79b886a94fb05540a58aac924b06dc7b541af822a29f4045826b0316062404784fd124a00942828097081606ba50dca1b00052a160c4818b1a7506be2aa81ae94fb019408a8096949b2de40fc8afa94372bdc0fc8b66917b143c2828f348d970f7413246c395a607e459d438d84623302074c0e900f90b5644d80ab1179097e1fc8264815b02b45b540b187c20992056c50f0a0a097c22c80ad016229f416a8043073606240c58065080e00942b48ffc815b2934056825f012d0b760c4818b039601c401242d584be025c0588a7d05aa03dc52680ad84be02b4571850f0a0a07dc5818071056d0b5627e850f088a097c0568ae3016229f42828f6d001600dc52681f716060ade3a7845c84bf097c0588a7d01e602b4571825700be293403482dc84af143c282818b01b2095c22b425f816229f40798253031601ac12f80d884a7143c27e818b018602f40218444828b032422c40ad816229f411780410a1e13f40c580c5015a1112058c253153e05140588a411605051650d82d5149a143c27e80a108960f641f9816d167d02c616a8a4d009e078c50d8253153e07ec5428b25028a2ad4058806b00ce2d64562814d071a2c3a058ca1b028a2ad42ca82d5149a00a4075818903163c4459f8439031a056c03e86c31dee1b2c15b80b11742087446a4a1b85aa29345718a1b040a2e2a520c25100d21d3c5204a1b84a62a7c50d82a51605286e57182d503ee293216ec1f716050b561298a9f0a1e13f4050844b0a0a017c16a825704a203d45818457073a2e7c59f843910962b8c0fc8b8b03ea2c941588b7d07de0b745be8b9f167e00e455a8a1b081a07e45c5484b8312062c68642539096143c27e80a10896094c5268505019211645cf8b3f087203841ec840d08162e2c5be8bed0ded212e28784fd0142112c1298a4d0a0a032422c8b9f167e10e4032839d08ba2e6c58181890316212c012803b15c607e43098b8a9097212c30983f117152e7e032803d1a5e101c2b482cc9737094c52680c90a1e1414699845c84a72e6c064850f0a0a1174064850f0a0a094c6a08458973703242878505150a184c22e4b0f8c262e7a542cb0303fe2e2a464c0ed11910b560c5805f05a929ce1f382648f1f1e3c79e4a5b87fe0992520c50f0a0a2902472c50f0a0a183c69f88e504a229066a0845691cb186c69f861911ca03d45878a5a91cb186c30c8d3f14e613f42828557119223940768a8491cb062c5b38af71482017c06c825f11ca07e40014a7389fa14142ab88c901de03a453948c99a7a2322587cb9b03fe2c3a3f1c3f908022cda0dcca9b07e22a420d7c1af0ffa1f740dc8814835f06bc3a9c1990fc506be0d787529a8301c42bf4b8f8e121cda572cae5040a2e3a69fc60f1a7134f60ce81ab112934e6287850508b91f3e3e0819d0f9d232646488dc96a30fd41324b2f84ca2cbc69c83df07ea2d42597cb2f16760fa459b4d399a722d5269dc5670ad2009269cc3dd16f134de1f283f1165d34d601c81269a630e7422b48e580762392697c18903160e6c01e80249a1f0f6c59d4d0d839200ec0124ccd8a1e1414636c60b08ad2fce39284b2966726ac0cf89328fab0adc7e78aac883b107413247d38faa12f43e94a3b81562262504c50f0a0a115a502c19d107928060c4818b1fc5) (ReplayFast.packedGroup 6 0xa9c2cf82aa84eb09d42af44f189e2121a540c351044a3e1c3464a7986a21c7a520c377148129de108822094d3010c7c24a6386ee1a9c67a4a579ef2002c7c24a539a82116a4ffc36706de27fa24fc64f08ea1304097849e949b165c2c8861e94932fe45f4820317fd291651780cf05cd290635383ac946f0c1c18489208047004c011812094670f2c22d4a3187be3082517c27705c528b67a6868494530f24512c54108ad22b64568c048a0f15042834a1b97962f341018bce94132cb45ce820315d5139602f84e48893017c224808c94070c5428849bb86de1d924bccdd7180a08046bb496b86ee0e42492c063019d239603c8a5c8caf15041bd8657104523262e288c88efb1df4258406d9a1607cc0f5806d096923566eb8d0b1c7523260f98cd708b522b65fb81f9188d21de19b82ae90e30d1c344485d8cae1a8a411c6030d45141e28384b0901f0f2420c47e383a20aa23ebc37b075b180c1d647d58a8a3fb215bc7a7056d1f3e21e8e008a0313d4280479180be02323b6c79308b90eb62a283ac8ea3137c0c2460999ae1822394c321048117ce31f82a883af0d642f981d70475143e0c5850f08ae11741e680d88dbf18fc15545eb9de617aa214c59f0c7d011615482ab008a07721c5c42907151b6613c80248da71e8434644978caa125a283c50708ad1b062e3865e84a713f42878253089518b61b0862c8cc301a47e5462d86be26ea2ffc27b067d163e2b285610cbd107620e82ae8b170e7c698450b80860e82282c62b0af913a603181ea839b026c0e644978ca215f224ac7330f421c7c4f344438e1221da167c041059d107619b823a881b17fc300857c8753150422e40fb87b603ea0acc53d02b10e36298876c812f068404b432b86f622b211fc071047d054601a815084eb071c13a42dd838e19820d7c539035d0b262948112858f167c46a42b786a2312214ec3471db508e671486630cd619a471340dd8b3a037211ac4130f2108b6038872883c301240f0420998b208820d7c3710d21065629f837b076d0586294855282b3117427c855282630d1c38f4117822e117208cc4c91405045e7bc806b08ad043e22084430a2103f6164831f058d037602383a0812f06640d28894810b0fc413240538972155c274404d80363da2025c19f120100b60168871021a221a016c111021e21aa015c0410471001e0568619000d0026024838c800f02b41168085035e001c2cd838d0462011402088d5004e01240ed8281001200ac5248a450cde294a015c02b005a2ac453c8b9316760584240858b02320ea2016c1ff0fc629945548b0915e23f3c0b0840c80572de40ff8afa801302b4003859b0462076c14081af11aa08b41c68049008a009c005804103a20214282850b0412290478984b30056012c0048a9b15322a245518a910fc600b47e7404b95822afc3348ac68013012c0048b79166e29dc5568b830fc603740a68f570fa900260048497172e2d2455b8585075200b677e8116801300240e281c71046203c1a78195197100260168ab700122a02016c02d0cd22ac2016c0090cd229e2004c04b012a002459d866f168900ae282850b0966009c4b58a45145a28945178a2914ae0e4c08b848101fa025402984970db221743164007835e08b4042857f000e2924016802b148900b6042857f148201c404b402b9e2619a452b4007845a06bc042857f041223240158007001601a4492802d01b6037411a8a78805b08b40d780850afe0824464802b16f2001c0388b55092a0fac56f802d02b201348064007845a06bc042857f041223240158adf005a2de40ac804d0a0a142c7898b9709660a7400386c100fa0f641f5872916a9001e24b8159009a3cec36986df09562d546a09007047a09441598925000e04c214ec22d035e02142bf8209119200ac06d829d124a03945b3420983121414285806d027a0b5c81984af028d00ae116820515ba02142bf81af056e0cac55381610802143c282802b0016010c3a78a6315ca25e456a8ab51a8100ae026822d040a2b74042857f035e0adc1958aa702c200ac1cd84010396143c0c4850509fa142c0c582dd004a2b5c03485a9124a08243a886c700fa036c06e823514c50cae1cd804705ba107c3b142b7840a2b74200857f083a01c4789866915cd06be04282b7065606bc3eb432b946e0cac52442b7810a0adc1c6440d8902046215bc2b70016282215bc40d149228cc0fe8a36845b02142878505045a1f3c15b858f14611f3e0c5838d0082002c30788e504c2036469c42b78a1e14142bf8a41056e14142878f330afd08d60c58a4c845b08b453482350f9e002c1c68085143615fa534c7cf00160e34042850514d208b42bf807100d2191a116c58f045a3332534c7cf00160e34042818b018a286c30c857e943701a407c47cf8f9e0e34020826b11c91f3e3e7850f0a0a286c518c22d18d9286e042857f14131d3c282850f148211723e7c0850ac2163c2cd857f04c607ba2bfc7cf0afe2922492ca9b040a2a2a464cac1040a2aea361c5d104c9103620686c28faf2c841028ace835f081c0d747cf8f9e2bfc0fb8ade8f9f07fc1028aca8d872c840ff8aec8aff28cc0fc8a3088c316641da440d840e07ec57f432b8406081c51841af9492080456f4085953e0cac0428265035e072c0318d2f0c3210342e5857e881b))) (q (ReplayFast.packedGroup 6 0xebc02241358b3617da094c5e3000d048623c8134808b151c13c8121025206d4356831106aa186c30e8261008a295c12d8295149104a60908279036a151c3568355062218741308387008a21d42a3831106aa04a4271838d036704ec5174129830a061c168806701b2062c04d8b0305320cfc523820716f50486090861d0c3604a413c81b50a8e1ab41aa8261008a0e2c0d984d0808b3e54022438b8a8e13ac1c58f8500822c0a1c5c25b052a2c0a090c129036a151c356835504c2151c2638aa902422a4413b838a812f151c04b452b82da0ed422f859d0559011603481ef19ae158413b863f0089143e2cb8fb50bed11467ed804483e716442ca82a882530e3c09441b3836607ca1c5c1b7071510760da86ac8797193c6ad40498092107213cc279075f099c1d74097836e025c0cf886a876719344b243af836a151c356427b8a2e145442c42798c36151c0da82790f7209ec7c2861d08361ab41aa82d302260e3c1d085610b3a0aa413b8661149109ee13c861d08360ecc023804911760d541c7862884f3187430d83c908a2113c0da854711760e3c130826706aa0e1c6a084c71f0a09e4210825b1f5614ac554850f04f6189c0b782e3071b06a41c5c38b033e22444478883071a22221c5c19f112d09e61e483cb00d6114422782d301b2143c04d838b0bfe01341d7859d0a5609e415446278c4e09e613c827a819b10dc2c480cc84f70ce413d8a028c5318a4156438d8bd20e3205cc0b9004918262cd846a826b09e409a44d58ac226fa269c0690c11131e006800b01b107ce0f984d3098e241a0f9c4d5120506d632a85450c0606d47f680d3084a115c5728afb15b607cc353861b0c3a09a407980f504b60b4c524854705de0c5c13288751606138c253817b0d460cbc19282af0c5e06ac0cf893312de0d442e8867d0d6a1c7a57bc1ab033e1ff2572c6030caa15140da842508ae0f247f686a7047e186c30e826901e603d412d82d308062b923e7c187030a046c0a346978f9e386a0dac65504d206d4353869685a3388c60481ff1ba106d63018655036a116c1e483cd077e151422e842b08461464353804b011203e430e826304d2031430481ab0082292418682d1033e257c327897085a32bdc0cf897105a225ba0f9cafb03e506d632a86a704d206d434bc6c104ca118c43a85330356067c3ba89328ca339cc74883ed185d18262a28609019e0dec35141b58caa03d4134861d0c36034c06a85450c06162c353804b0d8206d4767841b083e089c26f86510d460dec0d58609033e257c4b8894514920794327812f02ea3512328c04b0d2e033c328858f1df206ac0cf896f12be251458b8932836b1a9c32a86c1009603cc30d80d50192151c29586030a8a19fc2278d4107922c6c20181b51643238c0564b1b8792195406a8d410d4e03d430e8421044e2b960d58af716051b060d5819f12d919461868650836b055c36086a306ba0dec0d58533033e25bc4af897115ca06d424f4b178c6a07942f48df4809706ac0d2804a962709242714b0f86b218a2360c6030a8a1a5c31586c1062a0c340998a2e961318d446c4af180ca00ec04646558d4e22ea328c6550ca228bc0b78af094932c245898b0f03f208145244b139612081c0fe8a48961f2fac0ff8d6496132c2458781f504022922587cdd303ee302a584cd811ade07ec5f84b0396062c240fc820517f92c265f781ff1ad92c0e6da8c3b03ee37aa578c2ad0b3a2bc257fc59d0c7d10761ac8043008e107238bc71705512bee30185450cae0dec1c286550d452bde26184c9142115b61c2856d0629238613c88e095e315f431f81c90559238608d8104917706a40d588ba8db33b9c36c833e89a3132426888e095db15b42b0863e8be707240e7857b0ad217ca43ac4d104c91b7e26a88748233134408c46c194521b0422b42c386ce0b0a094c5470252069436f48758992247236fc1ab10e9189615586250abe1b7a573c0170016049a572c537025e065a3bfc3650efd1ebe31b87ae848f1c3436e824695bf0b4c3ab8add9f16096a56bc5dd1c712b5644a819910fd1a2e775868a9517167c32049e78c6e279a026ca8b009a15f24c7c19b131d2b4e01d808a9553007400b80d88a0b3b842828510809b013401080d89437286c1038aa8959f331466e820514352b2e66c8cc503f233724c9c453082d25ae1ab896a8d9f066c4c9434b869614843674ac7834e066c4b94ac59db23d0a141c19b129d04e609c805f030904261418109031d2b060fc8c30957f171c7a34abd84220d2434d42898e0a1a6c14482229517007c00c80d88cf7193c260867a86430c841378a8b0481279e31a89e695773bac39c422b89ea08aa55bc3c9083d2ad601b80be864709f4173429185220c8a42ec7b10ec91b961bd885c850b16f42be410985160a14084822085070d2414146e384e227ca141c6e30dca405c384832105060882558cee5155b3bac3b24aa98402333a4ebc5270e7e1ce2092c04902490bd617a89d705fa27ca17ac2f105ea2772553c64d0e0d2a8e01b89768efb2a4401d82a68cbf16542c882ac8ae70f242a0877c8ad715cc2b5865e9537085c6634a998a861a8a548c2a70abe07722ffc6810bfd2a3631887808bbf177c24d4a8b83c60b8a313c2ab0abe189a03ac55f00ea0a9a3f1c62f0fc52a263cf871e8abf) (q (ReplayFast.packedGroup 6 0x16141f08f09087a2dc45558485135e215c2f286310da9025610e847100ae03ec5b48585003a2db404a8b6f0bb208bc53a843d015f17ac1f0409580ae02541178a74812b015c5b6821d08e203ec5b48585077e00742868503006610f41f08741096e1b3457c81ff03fa290c58e8115152e025406f80ae8127161400e850d0a06167c11882cf16da29d421e83e10e821e2c0a2821d1fd62dbc25b8af903fe07f404941458b3e0774163803b163a081c52140939486024c58e40fb877e0b4402b861116ed015e3a5861300ae1d2c01583bf0a1a140c25b80fb028a05b45898a6703fe07f4513811514d505b65478a5f03fe08bc4df8a2a828b0efc2868503028903ee1df850d0a0629ec020c041045e2b9c22c40578e9611c41df801d0a1a140c0708615096e015c5c68b010b123f4c1f040578a0614341df874b096e11c402b86f70e7a3cec00e86810cfe2c442db849101f61d0c50140fb877e2a9408a816c81c300ac118405780ae038407d4a91845e26fe07b80c288e311c43a5c3bf05a111c62388613167911c659a802b003a26fc54987ad0e961b5c1188b410abe2d2c4e98a6f059e167c5a38671162a11c40db8a3d03fe2bca4e9c43b01c211b2118c6830b3608c42fb4471803a024c58d8b4d02fa0e3c7ba85471ede11c24dfc3bf13a62c540fe89be93a717341df8115147a07fc4dfcaf300aa0b4208ac03b00be03d408a808d02fa105a3d6c057208112de02a845882470a840bb812287c300cc551428d8cde19d459541df8ce22c7a0dbc6810cfe172416c865a82db29740ff8b10824b198c5548b84816f2a3439e401d87b2007405b816d024a06dc1f383e1166906de52183db1479049600e83d9016e05b41468a3f16620fcc5a740b787b20a54015c50d09f6111c0158444812f06dc04b8ad480eb3d4452183ed169d007600e805f0a060a342868458803b00ec14683d9011e00741cd85670ade077c1ec832d067212dc4df89d31f3a2d5c59e83db16d100761ec803b011e0cb419c801d15222b0c092401d87b200ec0468a9b003a023c146832d0672072425b902302fa1eb405b807503b11eb601d83d90a1a0cec04687ad153700ec1ec83390a12072401283d515230f6401d808d051a12dc50dc26905a526e61fd83e316ad12de25b89b916a60f6c5b249b987de0f745a744b796622cd41f18b3887ab3e848118104851b0f641468a9b07aa26e401d8065011e12dc548817d0146286a25bca9b096e0f52561cfa913a526e659b84b71679002628684fb001226e42254a9b95862cdc1468a9b16792b0e14683d908020a54340867f1672157c5928b4a8abf19ac3318b1515162d1a1eac28d153628f2146c39d0d061a040e4855f0afa0f542af828d07e20fd41fc83d9148607241ce833b0672142401d8af103ba2d947d09023020a009405b88e693a7408c0be82aa8abf0a341f883f907460f642cf8a4315222dc401d8065011e05f415cc67116390a3659b8b0d149600ec59f859b0b3e2e545c683d900ca023c1d1850d065a0cd427d833916d211141f7843716f63e84811817d01462b0c1738ab30abe2c8c5cc82b9051a274a59fcb37161a292c1ec806500762bc41ce833b0a1a0ce428481c903ba2da41f78b7b1f42408c0828025016e1eb259bc1c90b2a0a12586c3f316d12586803896104592c2e01785e088531a042144afd966e2bf45458b0b1676198c5864b3b8d0219fc5924b37873a1a0c286833d0a0613ec0e48669161a2afc2cf866f16152cbe5458a54964b171c253865896372d1c3378b38962f0fe459a4a8b8d020a8c54542858d061a041ce8284962701041178ae781e63dda572c6830a1a0cf428184fb16962cc4567c39d157d2aa6340863e954710f479e4a9b87b20a52548ca9116720fc45b24a9187ea0fec59a44b78b4212da519cb750cd62c7250dcb4b0cd62c5246ec8bb158e23740ce88948e5f012c39781a3033225ca501cb2d0cd62ec24dfc9bf07ca0fc459849bf969e0f7c59a49bd8aaa3dd22c3c58708fe10dc1d3478f886e16243c7847292f325e40fd81f517ed26e611782d281d300a407445b78b6e3d924b2cae71a09240e71a8dc903ea37e243ac35507160e423e7c79710e11e1e0e980028e5b0dc43b247178ed618f466846e186e2065a2c8c59108b51ad650d8ace893f14dc24f466181ee2a8a06bc0d7153508261a4820886d714d43c342e586d61cb2037c06f05c919561b286e08c53159c2eb45ff86d626e220ec4a90bfd00162a3800504d61072313c36506c20d7c4de42a9982a0fc461d41f383e6175a0b4c2a902d20a9a312c3510d1113ae22e842b01890ebe5d38932871b005400580c48243046c09040458c6a2032002c8bb008a185410c822b08b6186c00281b50a8e0d54133838f04c20e1c7d58d410a8e0ebc1c68425174a094c2018b12875f09dc78a8a2f02de1892002c3af00090866281850d08b9062e2a084b0800b185430e809709d6061c08d811d030a011422d839d00de22ec1aa85f3004a062c215845d0752140c3e7827706e6098419f82e51a8208645198421000a0b4c38b45ff80de0e122c8c3a9070904f609e84ae89d706d42a3838f0d59138e10281f71bcd012602483aa89a315841c244798bd232a21c5c32f064a0aa2022c61500890b46281850d08ad0a66692818d194d09e61fc8e4a808b) (ReplayFast.packedGroup 6 0x7e46c9843918e9048e7308439196503666ee843919010306009856703ba000c1cd80c1043e208421e8ddb03f23932060cc7f03f2329a04ac7c10042004c05f87d10aea159c3e285f7015611e2020c60704da09ec2fc80c1008202541ce801b073e008406c84590a82048a04ac26b034a09b413d80c1008214c42fc8ccb0f6e1bfc2a68145097602520a2c54d028a0992060c33d018209ac0d240c18182118c132833d073a0e6c04486130835030619e826d04d60b3a020c0410356211c136885b0026008430a826b04ce1f6c41280c108ce02a4656426d873e0e6c2368445067a09b40cf87f506a2010440e85130bf2332c3d887a1008a1a22236c19f0bea178c02085f9103a1fd428c835108531a2c66543e187c210a476186671c5d10a633186711c750f8671c8ecd0cd63b021eac74906d1048e29881a919961f4c09143a7838e0cf60cf81a90f8106960d281ab0fcd0b3e0d5883085730fb460942a3836a0eb2150c13110190a36185839080830e741cf85450081071e45e8841038e2062118c5210c723b7a0e3c26b038d08be0ee8a48840f18d418e41fb8c9a0bec0f28dd483bf192c77481ae838f066c3ec41c590b204343f441238ef2153204ac39d07360252019c033024615620e1c1c30fce066440041c3834606743f0416d9dd604c2019c16d073a0e6c01941bd8a7612c20d9c6391a4d05161ce814503660f741fa83ef1ce905b60b681bd028a06ca0dec16d07de0fd41ee83d90ade159c1ce85d71ce906ce1ce839b036639041fd8e3c83670fa41f18e4c82db0f642b78567073a05b40d985d71cfd06ce1ce816d073638fc1f88e7282db0f642b785670bae0e6c0b68e4b07be3a420b6c3e507b6395a0a2c3d90ade18a2092caa70da1048e30880fa822b14a432240fb8a7a162a075c53d0a2103961fc8a3081c30c340d940b7838a071c34d409581121062049c63510b101063018456806b098c78e4033882e0992015c4630d81007628184fb1379002600e8009044d0076020801d1a8201c407d401d806a010459b8033012a00740498b3d005e162421b8f3d0e821b5c2368041166e00cc04a802b01ca03ac54e8b1314f5024e020803303fe081c57e8aee806b010459b802b006a00cc0398041166e024c2108041006600ac1038231164e2a2c08a409380822cdc019802b0a1a08c45c681ff160a35042e580710e9e09442c8404180560104049823116b5024e0208b3101262d5c2c28095006601cc20d8393005600742868503086e2c2c424873d040e07fc58c8af5151612dc5af8b5d0bb2169c546409380660104598802f012a007405b8b5b0b1210dc79e87410f16038410e809281c301045988095016e2d6c21b8033005e00742c48f3d0e7a16541c986830d02072426c81bd002615f42df814515ea2d7c0fd82a3163102de0208b370c2e2d8a019c03300822cdc51f847b043a2cc42ca80950056007411882cf16b629c42c4843707c21d043c580939fd6184c5ae4033812a010400e8033166228fc5ab80e116b610dc0498a710dee1d0436b80ed08d9024e0158a90806700ac01980b7012608c4527409382460e740158681039210a4092866f0cd22e8c5d680930b8e17ba092c39d0d06143419e850309f607245bf8b850b36198c55f8b868247007409140b7806600ac01ac231171900ce1ce8095005600743418681039200d405b8033167a2e4421b85c30afa167c5ca812316f611fc5bd850309f615542a58a20806700740198b43024607243408683073a170c2be859f163500ce03280331a8203ee3a7808f84a20862019c095086e00ec00e80fb160e023c5c0803317020254015850309f615542a588ed01ce03b45508b1314fd00ce06d80f714fe00cc2a5878e811f0194205808f03fa05f459440fb83921a04341839d0b8615f42cf801d01f6048e205826481f703ec30a8b8881f719bc30a8bae816f00d41ce86830d0207245258a510b8615f42cf80af94aa198c3378a591676291a01ac095003a176401a8a4b147a16042d380af144e1bdc39e87410dae274c51580b7146a09446a040b7947a0e4c0e181fd0f0228e43188b2e815f17e40158b13043100d605785f9006a15842cf80fb081602dc58d40fb80ca1434578838501ea0ea205bc0350b3e02bc2fc85e30a0613ec33f840b0c3e02dc146838f0aaa1ab205bc095086e0e4c2d385810bb200ac00e8b8501f60e9c42b80b681f71214557812303bd00d6057803b03ba08bc02081c901f600ec0ee821d0a060e740e484fb0d06143419e8abf0b02019404a84371fd61e3478486f70bc22a0c01a8669024a29842059022815f00ec04a85d9003a2cf42c4843702da0774167821d015e29ea0b6c06500760e7419d83390a1207242cf816d08160f54578802501ee239a0b6cb95012a2cf421b858907261764015801d16f611fc2c388570e7a18c43c085b10b5a19cc5808b9901c62c8a0a2c5a50b7216ec2df8b5d16c22bd42ec862103861e0209ac06114f904565d18663167600c207dc55f15c902560208b4f166e2da402b8041169e2cdc5b4839d0d06143419e850309f607242cf8abf151628ca049c6830269015e5b886630cde2dd459d8b64808300ac02b809314ea0efc28685030081024e015847100ae03ec5b483bf01262dc4118809516da16a41ca801d022a16ac15082b8822b))))) (q (q (q (ReplayFast.packedGroup 6 0x1b82004c00915d5091e1b6824685130d241444109869e042218fc31f064101262308048867b06a4563433b84fe086a196c32d0f990cd61458334867313842ac43358ea61ff2196c19d0f790bb626d8f2c85a302241c242cf81561572145c19d0516068c3ee42bb8a7e1812145c2bb0ff60bdc14588110c9e202415fc51f0c6a13043e7428b851606ac40a428b89ba0afc291828a857f0aec3fd82f706be081c40442bb8576204409d8363057e072c1868a2f064a17ca15dc36305760bbc18687f90c6e0c7428f880885770d8c15d82bf8ff2202417f8342857715a42bd81c9101218fc28f8475026218d426082ad0f4a041c49542b189b61562157c5310d250a8618885f2851f1aac63741678c6e1f220b1caf7140a20520aec15d02be05940b38bd882bb058c604815d17b5058e0b1815b1a2505560aa828f02a6056c67c428f82aa2f6c0a58be282ab057c0b2815517a50a2e7b9880284f709ec0ce81a70f7909ee3fe819b0f99093630d83ac811f023c34e423b8152029c49f40bf91f619344684015802a002c05f42378a820f2432342338a3e1a8210cc51d074a10fa100c3c9031507ae29f86a906ee0eda0e3c63705fe1f3a0e1c087010200920dbc3e508d23d54820415185a6182412d411584b6078400140e3826604dc05a401380261b62067c0130819023e009849680a7004c2f740258026009201ac3e50ee61eb200ec01d006a023c02940af955a04c204ec4750a3e1c5a03ac0cf05ce07aa038ceeb035d014e004807100a62b42038c009040607f45664053840607e4577403580a60024570801d164600d41008a4a806b00d400e8b6900122b84591850d065a13ec19c861b0c2a2e3410c8071007200f401b82a715662cf42228a7b0516063421b895480e303d43c840578802099200ec265006a014c0478615001200745708b0100ae038c0fb8a4a80af2da428684fb16f60fbc1fe89b9167a292c032803d00e1007601a8057071e007202bc61501c6015c04e807507fe0fc451e4075962e290a02bc075015e0ffc02b40e38a1a140c126845c80e3023430d80f700e102763408afe811f00d430a82d1011e3502038c44b0755014e30e803580122bac0388b6304662e7401a8ab900a62d342c6809d17120f740a8873d1e76038c588805d0b6e3f1c24882a11761038e0e1807116c608cc5ce809d171200d455c800915d6014c5a6858d07ba054439e8f3b036e297424082bb04f6038c5648115143906de0048aeb03ee12ac58881b717610276029823b038e2972029c233173a01c40e1800915d6140c27d85090b261c9411b809d0b7e2c440fb8a5d06ea05f40294237802601c45b18233173a070c2c98725176216cc01a8ab900122bac34186810a0614245c484af09260abc14788510e9a15f47c985bf162207dc02e8a5d007a08dc56482bf20590abe5c4807116c60f8c5bb42a18d0219fc2dd865884f7140c284827a851f16dc1e38b1100b60aec564427b857606dc25c426d87da099211dc1c300e21434281824d08b108ce0388b6316ee07761f2826480e30024575850d00e22e740fc820516222974699822d0b9608cc1d44071806a2ae40ee8bb103860024575850d065a140c19a867f067216f47ce8baf055e0a3c11d8b4d090a27a44ef866517123e5c32689d505da01c478e8adb0562239445f423b80262ae40048aeb175e0a3c19c832d055e1a0c3408593013a15f45c4848310550776132823b173a2cec5c48fd903b908ee0e1800915d608ec52e80e303f22c4211dc009040a2baa0e1cb2d00122bac0e1820114b907162b086588387002450481c5165a0024575823b0cc218640e141c5965a002457581c5047707d458841c596ee0cd419c8d33038a2e741f283fb07e22d8c5c48b4d06ea25820e2c50d0a062b8a01ac00915d607145968a09040207d452e8b1100c600e401a897683bb2d341f78b76838b004c0048aeb0d061a040e28a5d040a07dc5ce8b11039616fc2be8593038f2d340108b76838b14342818f352041070e5d48b7700122bac19d850d065a13ec2258a87047610ec10f89ac834b0ddc54c40b981f62ccc0ce893c816b004c05a80b8828b05140d28ca5086e326a0d2c43b087a392a0a2ce93195e10e472c40fb833e06ac49940418c961952009c013008203ec0e340418a8e0104425411f8c6a147c1b5411589322ec206cc53f0771030627d85030aad02561b9809481770c2c78a40958616047a049c8ad03ee08146f940459dde130c3b8404184d60e9c00980fa80670f941ff8c10804702ec223402187e6099200dceeb174d004e02081c7002614a408a860d1f1d004e02081c7034a0114403861304d6099c3e88821014a008400980bf0066159c2bc801b09c218fc049884d0ba232d200dc7d10042004c05f880700361fa40e28023011601dc5da4045808a099c0d24045808a06942b3801b00260e6c01080c504d6184c3a781dd012a029c06c80c1086e051206cc0130ace07742ba85f7004203141cd80d919510256009856703ba15d42fb8021018a0e6c04a87c50bd20362022c60f0082071c0d286ab0ace15e41cd863f008a3b2473784371d4d069630181a5100201040e38033108e070c26e8839143e20d20d2c6030bf206943cf86e7033a332c40e41a5833a0a820a2cc9d18fa07e4635412381ea000206cc0d90246) (q (ReplayFast.packedGroup 6 0x21a438e83930f3d0e561098a41107e0674165c2cb0426205a1c9c399072e10fa165c2cb0992202a1c1ca1b149108ce34886930c9217e4119437589be0992196cac5174d0b2e10988170a660eda07ec1e501f9084e1ca851f07360e54196837504260b2c354838310ce215425f83930c6a0ee21c1c395065a0dd4109838310a6132c1d34383872a13041ce42cb865a084c2ac84bb0706214c165839d10a90b2e19682130706214c2ac84bb05950e0e1ca832d07060f1c40943838ab212ec1ce839f0ab212ec1c1839485970e6c0f586490a6e0b2a1cfc39b065a2904433439b872a0cb41ba8837042620b425f83838a6e0e0a1cac375073620ca165c399072a0b2a1cdc39b10ca07ac324880b0a4e084c427832d10be0e641ca84c50a6e0b2a1cdc32d10be084c427837107350e761cc8395072e14d43259036865b0e7c19684dd073a06643f5439f873e0f5413587be873f0cb41ce84dd03421faa1cec32d09760e7c202439387260e641ce4405865a0f5425d8a41103614e41c143d586ea0cb426e87e503321ffa196c32d128e0dd44858844878f132c1cf432d9ee60f1c29c832d0f621bb41b885390a763cb427b8691199619242fc84b30f361dba1bac3750896242a1cdc4c508090dd61cd83d508ce084c42784c510be135c3f585390f06144c1ba446784261156265826487372194109885509960e6a225c4bb07a90b2e19682ca863b18dc17f852306390e6e1cd8864888b293477c443f8a721aca20ac3ab076a002c268440587320e54202440d8c96177c3b244058c961d9429a85de865709dc186832a87f31a8442e43f189ee08021f6cf4f0d190e7e293839307321c7431a8f4e8427084c1cf423387923fdc5144213842608cc1f685390332206a1f6c21307e206641f6880a87e306640af83b78706202a119c21303321a3c10981a3076d084e11982130ab21aac35288450a7220cc1cc83970a3e1acc3cf871d0ffd0fb61c98399072e147c31a8404842708cc109855887131acc544437587320e5c35986a10f3e1ec44388665035d084e1f6837504663cb428984f909ee14f41f883c914523e4410984b10c2218044c9841f007a156c2b2865b02760e221f8c399072e217c43381310a7214b21f6c37504663cb427c84f707ba067440943dd94521a547c8437584663cb42898399072e14dc359879f10e218d41ba43d587360dd21e3c5270a4620121dcc7610f4a0b841dbc7ff0d52206a1d3c83710be1aa41c1853910cd0e7e119855887370e4c1cc86350a3e3d3c0984389833a1f7a1bac19d101508ce25d84db09c208cc1ba43838a3e0e22119c4db07361d7c1cf84bb0a6e0e0c0d18ef10f660e9c2898233106632ec3968864874f14dc196439f89760e4c1cc885f073b18d428f84868737136c25d8767073613b41c1885f0a42204a1cdc4db09760e4c1cc839b0a6e217c31a84870ec21e9438e881287371d9c25d838310be0e261c98399072e18d436d84f287070e641ca812d09390dd61cc8395072e1fb43f5853704661d9c24d86490c961fc40f587e50262147c296423387320e5c119436b86aa3d821b4c48b09de123a1afc54510450cd61b38c70865b0e5c1cc86a0861701ac393402b80560992168c03d082635f2150c5190e7e0b1210bc217013d0a4e1788292811f14f48264007800e023a0e1c0070385038e00380e2816b001c05a4285800e0a12145c007159d033e00380ce80a7001c0294025800e009213dc0070bb6170422a8504848b235c0ce888e83971aec27941c986de09120dfc861037e37bc0fb8c40837f08140fc8c0082c710542ac4093992e388421d8e3480730da41ea8e9f07f230e200fc9791bae36240fb8c0e803307d46f940119c5e375c0fc8d88800f0044049800704d631bc0b14011800e09ac1348011003e031400c828b037d00660498039039607246428c7903f207dc65b8bc90c2600620dfc81f0ffa02ac4174093812600e430a801988b608ac003826b0ae2006419a81630f060b42049c0070072185413580f9012633240b14093800e09a4008801f018900e6145800701e603d4064826b04d2098c413881f0422024c01c882f04f606fc13ac351174e17a43a241bf86da08443dd81bf03a607544148005107a1a944218351174e14e43cf86eb0dce1c3480b8197035e1a4c36882410c4603fc2da85fb04e909ee0e581c904f60a840fb8df9043e3212150cbc9043e312a13dc00318f210ec6e440938396072430d8619009b024c4568d7703fe371201cc2c902c5002630187d4800f001c13d8261001215ec2b485770ae2013413381a10336032c3ee87f3007215a42bd81c90ff2074c31b864119a5073e28c87710ed5059e1838206817b1c6c396408b9c1238ac1f88e1c80730d54150400983361fda003c32d04ce1f0c00380090f92074c3e485690af60724320816706063612004c007065a072c008801903920d54004861d0542022c5244009865a0d5400381cf03920a9c13087c70aee15c42b481cb0af60e441b987cb009a079466d8dd7032225e401c8d46800f0cb41338011003e02f43e182610f8e072c1c18389071e00240e987c906161f2c0f2800716223b9a003c007043e2992004c1c900122ba4773413da00e04f2118c5190c6e1e5c7774135822208c2072c3f101c900e601c813481770dcc05d43218a72) (ReplayFast.packedGroup 6 0x127400f43059492180c24e424d86260dec1af802704d2098c07b824d0c060284177857906b63e2c24e83050bd202e21adc9b1141e0d1c4e581d309862e3c53b430590c2074c4d889ab0a460d341b1897e85530aa41e7850c85530fbc1fd83fd182d0766618865107d23082049c2a9185d022e02382cc804f0c14134826306b6009c30e84d90af20c0c6c4809303a626c2013c35b04c609a418280db0af20c0c1d681e10bba076401389e71c623874045878f1c110eb61818429075a0ee224ecd41093a116a2bcc9dd060e0cb201ac03500050eb618181d3090231a21adc31306f60d6c1afc61d07590d6e189837b05de098c13483050cfe0d7c16c8319065a15f407c857903c2076c2b181cd08522c841ad8f7e8b0b27142c0c21104e915f6301808900fe03d457d845a865b267c4f189b7065a27722bcc4290af2074c1dcc3b9135510a65078363085115e600188610876319c63981ff17710c162bc824d86260dec126430186020c144ee457b9b1238bc008820503de018c60740359b0200d46bd45798c36190c126837b05ea279c71c407580ea0b8a2bbc4750ed2127a202c1e115b9048e3588122844b0844055834f044a101438145758422405a2b8c19d12b515be2658a06880b1c3436e84048ad718e427e45698efa05fa2afc26f0b0515761c08f4306ca273a284c0890ea113f632587071375129e06882068903000c21d8d8288530d0c51043bd88a603e207ec64f01f90e5e079822a81fb0bec097849f0e4603f21a5c34b0dd204d21b5c3470a4625fa10cc07f0049085626f8480840f046c08e80248183085447340bb935602ac4b9402d840e08642a18569072e1aac2af8a41128e3e3c060855d0976136c13283a50c6a00b42328ea70852395432180490a1100b631a84fd10d61c743cf87a50dce1d8466581af0e720da42fc864910e600b4115836b077a02ea1cbc5690ad60e5c13384a68ad729042ae456990f2066c482411f86e2047a2b3c637069a02f22afc87b0336241a2aec881033624322a1c26b043114b61e487b905d913c61b7801a894f0dc4396801b0f6224443d188fc88e311d4238421984322a52214ccad053639521c4c47507110866296891b040e24042a184a712460864134890e843317a4055891d06a6149431a8ba70f4a1e9c3b086fb0432246417684f9145217e42144219874a132c27882188a8714b42a182068037006c3b24543923e24042538923143e2472253c269094d14b62968a94815f0d94057453f89763cb2298c22b0f320962296c52d0a62148629081308a63067448344438bd2110c5d3452d84c614b2221c4430f4d129e352901f12160e6430184a304560dec3dc80d3094e3c7c2b5858f0bee187a1eec2ed09b613dc27c83dd0ab110be29b84c108ea10ba296c19d11fd14863d583470d7e0c1c7a14207840e249c290887f0a5a099c489452d84c21c6448a440585f6079407e840503221ca2290c26b040d05b60b68738840f24a44908363124e148c4908a37040d146e185845c87f311d41fc450d9c9a3a441fb8c308a13142405480a711f9142643580ab10d90be6388872105f10d6646580a51345075e1ac81d68a0f1e7c48b87a4885f10bc35742a386f60a8a1cec37b06bd0b7616e839c8a0b26ec4a24503911202a449844f386ce3352025c04b09df151c276c26b012d0be617c80fc89af135c05380a91259135e51d8884847708ec44b80ab115112e625c806c86d70dcc1b544d3880e1e72268c63512dd130e1a28f42865b0d1c19644bf84723aaa146c373051912e66a0905905ae12d210dc64304350f8657683e088ef11dc25a44b38cd619c475244ab8a861b9224ec05509a5125e2b28eec88ef11dc32d433b88ee0cea247c3c904b10cee329833a837700f40dd40118022006600c81fd040635da1fac3f5040607d46f343f59c3207e46e74019803237121e7c40107ea304a029c3cf00a5122e4f789ed074a27aa244c5410946180c253904c80930ed42ce804889030f2428341d790ee075a23fc51b0a2a25ba23dc03d008e0602085c1851a6a060a016c02d112221ec08588be88f318dc31a89da85bf13dc16f44718c6a122215cc7ef01ca0ae471e446d86ca0dbc2ff421b88ee086a233c2a11111112e2a3843f84ce2372202c2fb05850f560018de703ea38621e3ca6917490ede6558c99090a316a00bc01707090ece50b864d13e10d5e1ab819b03d50d5e1d9826106ae0ecc14783b303d625344c1871904ce24ea1d9c3b7076607aa1dcc36306390ede0d381ea8767066c4b8435783d60d5c4c7437d86fa0a8a1d3c70f06690e7e1d98990820b0414012421384261ada1cec2130d710e5e1cb81eb033624221cdc37b07331a941d64397834207aa1cac7a105123d021abc1a903d50b3e26786350b9e1c7212ec6431b9907ae1cc82cf072e23e41ca835704ba07ac47b819f112507ae459897b0dde07ac35488c10b82123446781ed049e1eba167c2cf0733236c0ce8892859f22941cb88f91126067c47b86ef0d52317c30782ce872f0e54449819d11b6067c47b86ab0ab212ec27088f104ca18d438e85d10f3e1e9437386bb0e7219f4467830306e633d446042cf91d6030c167439590fa0664449412585f60492162c71f1dd60b121c9c30b0c3d0b2e2ce83b484270b2c0cf821310c60b2c2908213072a))) (q (ReplayFast.packedGroup 6 0x3e2c3ab84d90d6206242e88265083610841e484bb042615ac4b741899d32393421e8ca6824f06ac0048127126603544a28211000a25441a481890606152c11880b90c920e744af4127835625d4499800512a2151c0c48adf03a615242a583030d5a3bbc31b8dbb0f42085205cc27105e20b02004c009117500960998024801306ac131819f128a151c05c821100121b04002812703a609d2004c005024e151c05c80090312152c56f81d31b76098c30a861d09fe116c0008d41160500260d580090a3212ec002854701721b04299819f04c62514108823312ea08dc2a6802b0c06022422d849d0c8611e413a8409049908de0cf877b0f420eba119c945000a049c2a380b906921b0425d81d304661c0c38586e70dfe153401584df0a0a084a119c21114ee088c050843b01f21ac40014009801206ac0028127033e25d44b78639060608cc10ac4bb0f621e54396821484671e843b542158cfa084c2e883748313049c2a380b915be1e1a093c1ab033e2542081c1270312040a109c19f035625c2107c23b11dd082e187825105d10316325864f12d1027625e809c800b146400240b786b60e3478180c4800b06ac0cf820f0416084c05b800512de03f4151895e84270df4105420f8096298c105c20b0356067c4ba854701720d44107800509a202f2107c2631175082e0cf81a904c20014135889711060d4405e8635112107fe1b8823283cf401c0f38fca83d3029c1ac41e78b9212d20f1c3e71cfd048e72e84991a95046623b84b081f704bc1e540e19df23562028c355051900160288005035209ac0f5400580a203ec0d4819f04d6298c225889711060d444488005058a2222002c35506e604ec24680e1012a249400240fb89de0142074c083043101460d58119035614cc07d8547033e23744b784c900a209a405c40518d82151c46e87750056012c0a483d909be02241e480051d06048c61f805107863d4c07441b582760852091c3c909be022420f8cb1101e175428540fb835603ec08c4105842231c207dc0b706da14cc2a3819f035622ec397854108fe09a44b7810501f618d41a886250f3e1b9c0918975058a0abc348895f0bf2192409d830d209a35041744123836a180c2518489088a3ada08cc19f12e104560688458820b12ec36f811902420f2404482370832034c06883b1004902de082826b016d04160d5819f128902de0cf81a9110901f605380a5133901a632583b2809f193c469403985ee193c15f4035806e3e12013c08302ee0412003c26b000d007e0998322800f009c0038263003e09a421680db006a26ac41d89c51432074c01c84050d5a18dc12e403984220d242f1860f0c361d5c1118dcb0e1217ec2fe87a7007100d617e826906c60d0c01a89b48073178c3ab8687000618cc31d8038806b0bf4003836304c609a41a3855d0e6e1be439987050e621c3400f842d01b6074c03e821114ee0e5405085e30bca179c08a8035016e2af4139803988de1b5c109403583ce090c2d3820a800f001c013c9dd04c626dc1b08269133612544fc400784c6007c1348039135627140e9821106da001c202804f0c3a185418181e30c6e12ac09180350a8a0dec35182d90c86009a027c7d705ea013a003c3490bc6183c30d85f10bda32e400386e28073007c1348039080a0bf413180690c3a18540f181e913320d841a189b483d312ac1bd801f04d2101417e834703a6048c01a807d09861ccc39a87050d7629dc050850104b61a8c7c1864905b2279c33c8d7303fe2fd20f1c61d04c6007c189830501ea0022034c7d700d101f617e826306c60d0c4e6406980720bf413482630c5a0d0c02781d31369013e00f8269080a0c4c6c4403984c6007c2f8861b0c1e17b4003862d0bc60a72014c24d004f2fd46e081ff1ae5007e134802909b2184c30c861d004e098c1358039060201f42a181f5003e03dc11a807f1e3a240c6f48ddf190a10dc10f89b0803f007c1528a5280730cb46c4804f00d100a61358269007200a44cf82fd135500a6135803904d2098c0148578807300e407b82690d62009c131826b065a01a40278d8918d2186c240842880fb0d7c17e899f13c616044db404f86c6074c027403584c629246a080db1b1236045f58003006a35ec30d86b500a203cc6348481036d00a60e9834905fa283c4e2836d042217a465c8223050e1c2415b402785de098c1358269065a01a41b1804f004e09a4135826300520bbc196806906c60d1c1c087370df21ac403981d30006083c3568319011205f413283fb1b7500a6177826304d609a401c85cd0c3a186430984d9065a01a41b1834707021ccc39b87050df20c4c15983190292013c0e9800317ee082c0f1802907ce0fcc6d28fd91b31013e18e89b08053036c0e98dc917ee372c6bb83ad009e16c43aa875b0dea1b1c0f4807d005229da01cc26304d609a40138039094a1ab432189e71d8237341028c4c80d326ac0e9835e807301a41358269004e0ee40f08f8b00710d7e4d58585141d00e6356803881270aa404940398072187c1af8264877309ac01386ad00990eb606d81d3000617a4239435f877a106a034c26304d2183c26a835f1a8207bc034845a86bf09a43ab861b00990d6e007800b028d093612681f9040a300a126cdf103ee310a013c26b004e03dc13482631f160934182861d0c26) (q (ReplayFast.packedGroup 6 0x87417a820e86eb056c0a98d0086bf2f840a58be681531ee47c740a7814e02a401142f985f203521acc2df07ca30ea176c00309c62b045fd42df83b2078c1fd83e31849078e1ff83fd03c507660ec865108020fac73a415f82be2c0a15cc2ed1ff9039620d826500670b7c15c80e500650c1e7038e1b08723242173c2490ad905960d1819912d900262128613075200220afc15f02ca2f5c5ee81f917a9059e28f816685bf0ae416f83f307b6309216fcc1707ce3902141c4f90e8d08a60208478841713e46d441a185be1e0a0b6c56108a1049655d871c80d3130423a840c80a31aa4114403980d2082c50b402392720a0c01186a5127e0144499812511fa05b409880af12621e7c49d813b0dce13743c181af0c920b7a011c0511266049447e82830072068449d8023034e220a01cc03903430a0c09288fd09ba1564141403980a224cc09288fd127600e41418339126a15641868277060e17447108e2f0342303c0b981790ad2197c192872505cd06861f383f31c2a3f647054125834624cc028c1a111fa24e414186ab067224d42658635148224fc29c835900a204944984359927218d428f8283125e190c2b38eb709ba24ea0d0c1a104d6220a1a2c0e700050d0e0cd8272865b066c14181d304e50c8e0cd82a2832b09840ca41a58c92193c2fc81a503d50c760d08004860b066c1414275833609d20cac26b032a0aa2180c529078e0b2217fc4d7014a252217ec19b12910bde2948ba485eb08ec05289868127108404942f38b9e1a12178cbc501da30ca172c30705f60a8216cc23903ca0a820cfc25d033a067a162c3ef04c9009e0b8802685833a4473f89d91cad0afe1a3897e819b149c28f825c805b0fcc0664005800a00b205dc005017506de00281b6817f001405f42b7800a27fa157c00511a10aa600288b4854700144b342a1800a27ca14ec00513f90a4e00289cc8523001450a428d800a283a144c00511850a1e00288a68507001449e4279800a25ca13ac005130909ce002895a84bb00144c54251800a2252126c00508d1090e002894e847300144e24237800a2862118c00511f5026604c80f1156908261d5829b007a2f020c4c0db031107260328384838f00143674195800a0a0a038c44f049101060388041046d01c60118239033a001417f82311315008e01181c9033a01c417f82bb0d4a242c80f84bb0a263bbc0e387ab0c92193c35f81950986250a0e4c19d004601c41a2836303920bfc1a1898c839314dc1b1863705fe192c05e8cbf0a2614fa038c071033a0d1415d86a5203e317c29b89410a26255432189570712110c31a84331d4d01c60ce834512ba192c0384041833a0d8c17f8343131100e649c80391261008e011819d04d224ea011c023008206740e48007800a001a0e4c6430c6e09a449f89390d4a317c29b851f08ea130475381c9126d008e11b80050ae2067449783470c86255c31a851f0e3e08243d287a908461d8423a84c1090e0e8c0118955085e0e9474a84e112a5008e2948022847300142b84041808208dc347864b033a0d1c038404184d201040ce893a808314d4020819d127108de0ce89588127024c1324233846612fc11c8e2b0cda3afa119c62f0e0208e475686731c5908c61b18342816700142b78a128127024c05982310a1a0fcc72b423187fe09e210cc303197d082629b851f071106ae3258371197d04162608f4d020906a600288f2833f0014509404f8c96013a025c4c1020900160d5819f009606a4133800483931dac31e8506835307240d4888a818b03141cf418983120822015c08301ea00aa10ac2710422074c178829081730d2405c420b8c96193c4fa41ff874a09920f4c9a103a62742099c1330f11073e23689c706ce27d20e4c2690009010626080408313036c0f440698d1e01a2082c51f08e103561b38104818314d444640b389760aa204ec0d31a0d011605980c08013113422d4005800a06240d4819f110500160d48009008a062400288bf013a1464777879f0dce0d241b88567054206bc1ab88cd0c9204ec187837305ce098413785751161027652088f4808b06a4004820b008a137c00286430312072431e876b0f3e1e9437386f30a66132475b86a703fe027406a88d28393190c2648f5914f20d4475b879f0d4e1b9c46282c5035e22dc324830f0c3a12fa04ec30f0606389a022c18906ae12f4297809d042a18f43b581cf0f4a1e9c07686f30e12011204ec515001200140e4809d0222159c5208896842b00140e4420b899206a40c4886f033e002400288870a6634240e7879f08c62904373888f112e119c1b88765035e332c18781eb0c9217e42a084ff02760ba4826820b1a81084e0e983031b1108262818962839306a40cf8886836b0d6c0bf418984d60022038c95712ba01c438f412782220a4a071c0e302fd02e610880b881ab0d240e982f2808b074c18182088057109c10c80f88013067c45d802b0356049c4b685170a6600144a88933069200241d786370f3e1e943d4876101aa25141b68211202e09c44af865704260114217896e805706ac4ba81ab1266002406a8945042214cc002895106920b944af8371024e25b406481d3060607242fc81890a9600ac0da82130eca13f43d882890e0a10ec53b4189800a06ac4a883031266074c00480d5128a049c4b6800303c2) (ReplayFast.packedGroup 6 0x9340f1804505721494039802702e205f40bb809b03360674029812503da0c3410688b90c8604443b58c5d19fe349c3cf8435032611f2092c17d0a4a05c409283dd06ad0496260812f047610d46324053833601140c48053061a04940f641c38a720dc43644053833a01140cd88b90222062404d81e3057201cc0be8177062618e402983570982192c0ec8d2680a706740cd88b90c7204440be8177038602ac21e8053113d070e0ce819b117218e4088864318b9014e321821b00a634b20b4c7850961026e0bb817d049e0114039808102e2066c0ce84c106ae05a4088818d090622e45378c6314da327c186829f0242064414b81ed03ce070c6288c7d0136079419f8255115505a6022817702fa093c0b8807309820d5c0cd819d010205a4186812103da079c0e18d1103ca035c4554169808a05dc45c86390c863472039c04503c605f40bb807300ca023401e80370582011403981e3004e05f415582c305460194046803d034e05a415381ff1c950b0e1518065011a00dc01e824503fe1b0c72b85590c2e0512160c2b9049a07fc16084551a310b060c68455193509360cd824c857309140d88168855f069c0b442ab88aa0a8e12681a712dd093e2d78c9a80e7078c125817d02e2009c0f180450f0a06f410682a906ae2bb4321830d049e0a8c07d80730916069c0f6420d841a066c0ce8b08841b08340d384d0841b18d412641238d860b02067c479034e3d62022c1e3004e05c40be8177011201fc10680450f0a048c07480cf0452092c32182a985520aac72886cb1d290aae14489d91cb50aa67408e45058a39e2149c1dd050e394208ac53d0229033e3cc8292808b078c044802702ee020c1d5820d02e205f43c185590f0a048c321831301d20cec068804504561ac430880cf0c1a168a149c0d10edd0836013817d041a0484123c0e91e5a15640688246841b01fc044802702e205f4796878511c203a4068853083c7009c0be8f72824723843c4831280e7048c71f4027804e0c3c03988dc818f0714392407383c6009e15480b9004e0c440034027855202e413482a90172098c15480b901120bbc039829305422ccc11c82d905be0844361820d0dfa1c3406a84f30bf2032437383670e72405c11b826f0a8a031c22e842b004d0a4e15480b901120bbc039836305260d1c14e81e505550a4e0b3829285570e0439b86f90d86083214ec16705390aa619e80db0622099c35882ab055205dc130819509d2079468182af18ce037c0c68196855f036c01b8f85068a330a155c31104ce0cb2154c323017109961fb826480f301e413242a788ca0992151c4c504c90a261f18264850f0f7c132427387f6099211dc5370aed083e11d820e84e30dd41af41a189ba0682034c36500d100be20783c4805b00bc016403581e200d20e7c627039d08961b3822484bb14d41fc40d98d4a0362045c593011509462668264849b22440ce88d883db231c0ce88888313225c0ce88de82d3066c4b6403381b6090406183110d560d541308339091a0994019816905fa119464582fb0336250a0b4c2ff014e265a019c24106aa0c443558391065e123413080db03da00cc065818880671aac19c835506220e44197816904ca0984224894709ba05b40f987930065062606d80c318aa06240f2824c83db05b40f6424d85f63362123c6150455090e1a882ab054e18bc0e886891f0e0882120c33d060a09d438c8194847b156c15c420f841e26ca038c5bd00e20e12118cf6f034608760cc888a82bb061c0ae8004836f172c2df80e4827f10ec34b405d8b323d2a02dcc8b07b210b42098411080e323c6468c890b5209340db875500b6017479d8c6118f60f0433784910926324c09f8c9483b3174c8088d28809f013c0f5416985a605a203dc07b04c9075620f81d904c907061838c87086e322a0d5c537035503fe0fa81950336099c011821106da032c12087130f6a1c54378870f03aa0c0c0e086a706a2071c34d8321035e332c17d80ff0c4616b42fd82dc832f099c35880b9004609cc0e98197071e000c18180ed198a00d4634419784ce008c13981d30692065410886b1017208741b9830f06da000c0768a770e061bac3869017063e04ac09d81970a6e0d5a10ec27303a61ac411e84e9048635da109c21d1d82084c766421d843a198c3378eb8843b3b0c3328eae842719a475b407d80fa0b520efc8b10336252a0d4cbb502a6315a0d2c19912e102fe31a825c817306a4157809711ba09440ef80b906220a240ca89d7046209c477281a50f3d02e615782fb032a09840f280b9051233d41bb80bf11a902e60ca89d7017208c44b5828683bf09440d482af11ba1a9c11882a30e7106960f282fb0dba091c0d282c2835323740d4823d032906a646e8097061e094421f828703520c9c1aa82890c6e084c1b9830f0d4e3b94118879f03be1b9c0f581af0276160a0d4c8dd012e0c3c1b98251087e0aa41438211069e0db41c886a7046206a450f871f03d61e7c09d86e7202e157c0d74213843a0a241818ad704250a8e3d887a10e3a06a213fc6ab067102ee05d828c8437194c13f821a84870a8c0f2824285bf0d1c1a88b3284471e8438283510d1a1f8c11141e3861a001a013c07f004d07660ec82df03c60d6461142f582a62f7a0e2c56503890bce25d82f281d714a421280ea841f)))) (q (q (ReplayFast.packedGroup 6 0x184c135801101721aac7c78559015208ac26e830a80570244002807b17890066135801101721aac00c861f04ce00ac04882611f1e02a41158d41098e3304026402b84d6004405c86ab04ce3e3c2ac80a90456135426e879280331b0c1358267002202e4355802b148223bc01988a10c1e030c00c8ebd196e311c016821f1cce0b4c6e24033911e149c07080b90122156447484dd0c6a02f40f5402b84d6004405c86ab04ce00cc015824b11461b0c0ff8e668057099c1358011017200cc130860f00562904454836f01861aac3618ebd0a4602e4025807b000a156445184dd003207ac218825c809730c421d8bc28067183c135801101721aac36185e91d7900ae0618899110a22bc2f480ab0d8632ca00cc6c31d3d0046008828f003100460ca8011042200aa008c26b04c2099c00c8011050213b40258adf061e00cc0ca805b0196065c00180ed01de2f2c52b8bb880b70db41828527014a04246348a57068a3312025c267032a00441828637069a0c8c1b38214806700440e9802b84ce0c12008c26b012e0d0c0ca802b06e60c8c0f28267060a0e1c0708261002200cc00182d3032637a2019c21101da039c1108cf7066900460ca826700560c141088a63038e0dcc1918387065e0c441aa826103a221d431780cd006600442f18a810446037c1d3403386461b147fa81fa8023074430f85c5002100ae531831106aa099c0ca801904c209ac67a86150c3a186c182802b03a200cc03b80e701fe012c6a08a491596112452b805b04b501de1338019032a0d541888a6319ea186c182802b19ea186c30e861506220064133826104d60fd46a0804ba09a116c52b8500806703b410f8e990406386a015c02b014203b412d82d3000500ae070821104421c2401580cd04220384121826f04ee0adc34f402b8e121e9c38586bd020e03340c780bf0d11006601582670032029c13580c304c2012c03b82d300662ef45e080e7086e2ecc17884c7198100ce133807700561ac403e807904ce00ca03cc6ab04d62b4c03280b480ef00ac025807704ce0064053826b01862ee403c807d8d56098413584e50672112203cc07704ce09ac0618777000501de1338019014e09ac061802b009601e403b801904d6098413380c3014e00ac355804b00f201f404e80b309ca02ec205855881771aac05ac2831eb502ce29e8bc303f22eec1418d41096d0276355826104d602745e181f917763504054409d89ca116c205815880fb012c35582670032029c13580c30c3201dc0b18bc1178a10dc5de840f0ab101e603c802b00961aac1338019014e09ac061826106720a9c03e8559178205e4017803303be190c1db407d803200ac355833904ce029c13580c30d8632da03cc02b00961aac1338019014e09ac0618261063a0ce41538bc10892032c629407781220a9c5e0404b8d5601dc03c8339000900ae1338240803309d400c826105f90066133826b01861aac5208947003206b400284dd00660d5c321802b06de01f40258ab113c101f6558807c809718d465e402b841e288c1a589e48033251c520898713020dbc18e89870976099c13584dd00660d5c325863512aa14d410c400982ce2622003c009000e09a41358263051a2ccc16f85e9174e1e9c38480ba80130d8c004400784d61cbc1358263025e001c07d8238800f001c1b0800982ce04ba003c02b04d6012c0598291000e046c13182691192027410380b501a203e427f8151004e00243008615003215ea059c26b025e09a416f802b020e020a025c12f04d209ac16f80070056041c02582910107041438f404b86da0c3408d8107065604ec11b85090c6a1c7c29c80b30f3e1e943738761013a1a4c1b480b50bf20e8c0a1402b800e09a4135812f01aa05c413b830d06da059c0258291024204ec0bf856901ee0ca4015404b825e09a413582df000e050428f80d502e20c341b681670e3e1e9c38487a50ec218d413c847500961304243818d0746313c2f1808301c6096a0b8c2a106c20a7206ac14104d209ac16f812f056605c417286350e3e1e7c3d2870d0d7613cc06a867b0bf2032427f82908327350436284e901c905c61b38166828309a4135812f0a422cca041c00704d203dc0a880890106050412d4143884a111c0a1822b00d6129a0b4c17f03020bbc179412f84d6067a05dc2390176313a092c19d004504465398fd90bae36942df81f71bc903861a98351004501164b781ff09a2147c25d849108ea139c243875d0ec21b9c3d280e112ea01144b7851f09a211d4243875d0dce1d843d280e112ea1a9413c40e18eca0c6c344404584f2011425d84dd12de25c40ff851d08ea03842f18f8f0c061ee41c9822a81c325bc2688a2d090d01162ac8278804f0114013817d128d01ce50f88d8808b009c0b8817d00e601141f88f2c80a71a9419c4045808a014c07082a3111603ee1b1816681c301141ab8053004e05f417781a70ab20a8c10684c103561a944ba40538336014a04cc48f1e59014e0ce81e300a60264050804500e6021c0b8817d02ee09342b9835709820d2c45c830d03da044409780fb1a9633e42c7848501c1026e29d840702d1014e0f1804500e6021c013817102fa05dc02984070f0a06f41ab819b033a026c45c830d0223066c0f68357049a0e84260858f01f5026e0dd824d098204440d94053808a) (q (ReplayFast.packedGroup 6 0x2940c88d5e80b3190c1148293014a06446aa402d81ee0cdc13e88e701d100ae07b802b04fa035c074402b800e138426e80f502e6009c01680591ef90096000800504d2009403f802b02e605e413180be805701fc07b80f5000e09a43c2820b005603a4103813280570c3413b809f042e0cc4194877d02d62912012c00500020c34003802b030a04dc012874f00d608fc3b7406b800e02dc2ac4025861a001c0c2813702ba081c1058115061a001c0c2815d023a04ec012806b044e0e8406e838b1e2a014c0e2406b800e156430e842080570014000830d04ee001c13484e109ba14ac131802b00d6039403383850b8e01b2035c4e1061a09dc03585bb00db038c0b6406b861a09dc0f985d7064a197c0b782e2805709a411681b701ca07bc152802a805b0de4116806f1ef90096116800704d2019c1c2853d005a171c068802505d1019e035802a809709a400387270a7a019a01cccef032203c2009ce9900423102004c08504be30ca000c0050002002400384dd04d2004c01c804b0bd20492025c269000a001c00484dd0002004c01c8125068e0bbc1b183810e661e8453c819d130100e6135826904c600e42f480d8807326a44d389a101fa2652018c0230bd225b2009c17b02fa001c26e817509c212ec1358031002625c4022896c802709a401880e104d6149c009803913da282c24f86350da61d9a01cc26b0a4e09a40258039134d012e1358527007227bc327822504c6270a01cc47503fe18d41f640138a4e09ac0098a1080630bbc0ce836300620dac4c0403186c6147c15f40138c6a1b0c0b440098012004c003820b056218545144013801200040028013000e15641348263004e187430d806d01260b4c0df4013800e15641348263004e1874036809305a6117c14d83b50b3a0bb4581802904e626945ee804b17fe120c086400d8a76401c09e81bc80130004002800904d6001c0138559001a0eac06940098002001c00280890ab2034c06a856304d6001c0448559001a082c177826905a6164c2cc81d5200e14f41e68f2d150a13ec189858f04c6014c30a81cf06fe11741cb80d1039a004c1a08031033a0022018c26b007200c408480d9938228344f680fd141503561358007011215640068f8101a71874049400d801a002c1ad8181040e0c4a033c00b01a600b201fc021134a3962000c005022e00fc07a80070002010606a8558800303d400380010a7a096422d86150aad0006003817902e6098c274807f011203d4135826905d60e143cc80d90ac22bb42358001055a0104114803903d238dc6b182b51bf500b607c802d09d500fe0028007022e019c270812104d2098c080819301ca046c3528551003a00fc081817f083a15841174103800a045c003806709c2040409080e502361a942a8801d007e18542a78269020613ac07c410380d603442278207020500fe32e826b001e002c1ad856d070a05fc576803f023a03e4020822902ae00e45d541218756117c0da411b800e09a47c7802d0c3e08ac26a87928203001c002806709c2045c30e861302020c2c00c4101800e184c30e80a8812302447228a73183502460108090816f18740ea4067800a045c0c2815d0202051c0338269016e03e208bc005000e13742ac86150c3a045c0ae80930a5a117a08bc00709ba082c29d81b8821b27240f289fa82130bb421d8c77190607dc5e3400980120e0439987a102621dfc4c64105860e04fc0e040ff8352056c0a58bb681f703ec0ad814b17c903ee17a8cfc81e33a4c73b841d1aad039e0258c4081b7036c72f8e97004230fa06dc0db1caa269460f40db858a099461c40cd818614a406680050346036a071c3251e29036e02680c30a52033400280111ede0872026c0c30a520334002804d01b60f141da85a108be092c295815505ae057a06dc00504d6059406f81ff04a201ec60a80f70ab2186c0a2404d818615441358529019a00140b280df03fe013406d84a91aa2052c0a983d31a3e408c60f404d800a089c1e2845f049614ac13882d70099037e0cc81a312dd036e002816509f239547248a7303ba307c7338a2504b2182c0788e6b08763282066c0c309ba0c34090813b019a091c0c240d58c2a1dba066c0c309ba04ec27b84f5061a12c40c2833300ca3412065c19b033a09340e188de818b3e4416d82008187004400388dc817f0c3413b8569064a01d205ece191c020a1c70640bb987202c473e407180d601c205ac12904a502ce6528bc100ae329a055c0ab19c233a41438cf0815702ac66f8b5119d502ae36581f119c502966768cf3050e339a050caed0465027660e89d91855025e7298e7b016230da048cc2913b230d2041c0db03360a8a03ec0a300ed01e601c81b1018901de11682e880b71d943d887a101c21c7a019c10d010500b62e18453070a00ae1c680f8803308ac7c7401184d6004405c801904fe00ac0028a4104ce098401684db03d60664011888f110a13c444b402d84d600444a380b8805700641358011017214f4355826704c20584212802b0c1e023c08b84031e0d00ae2948301174a100c39d401984d6004405c86ab18de09ac0088267018600642e68619005a0014019802b111e0c2416788e88057001403d80910056016c609843b1831016e21c843d186500ae002807b012200ac5e08437177900ce1e28018805b) (ReplayFast.packedGroup 6 0x4402640618082009c05f80c500c204e4032808100c6062c02584f7012a026c06780ab0322354a04dc09b01aa2d440fe8dd881ab07f46f0409b9bfe2d447074041807a01042d080fc8083031405f800101aa0b440208d9f1b3a03840dd866f1b41010606280bf000203541d180270136383c02080e1037619bc709409b85a2000406a803d01fe026c0468063020d026e07f82d1018a02fc00080d5013603dc09d813d020f07d46f140ff8cea031405f800101aa0b4473f80e1037619c474040d5807a0194203808c819f12d42dd80c50162046202dc0cf04e6016a067c0cf05120b1472040cf9c9a1b2c73a405b824607c45a88e3c80a302fc30e809e8067164c07e401b817e027c30b80d500b6041c05f809302ee05ac07f9045002202fc06a80330036022402882ae806702fc00080d5011200c4012820d00fe00ac019407f817e006a02dc05b0b2e033c085802701aa022403f8b0f0a1d01fe54f810a80b7042c01380bf03060354044805b013e185c0868417055201fc3398122819f02fc04f861700220354321810b004e02fc0c1808900b600040678417021b12b411940cf8c86033c11982bd0551042e05f80d50112042c2308ab7017e185c04f410b817e027c30b8092820f011c1eb407f820e042c144807e821738043658e0c8143171c05041099d5239841628e98820f383c70b89d91c05030e17b80c2801b0034061409b8136030a029c0530185041613f80c282071d6406141019ee2030a075c0eb018502a605480c281ff068406140fd847a030a07cc283018503de3c280c281eb082c06140f38736030a078c52d018503a61cc80c2811f023c06140e38e76030a070c9f70185037e15d80c281bb31bc06140d99992030a06bc159018503563c180c281a7317c06140d18ede030a066c55b0185032679680c2818b14ec06140bf89ba030a05dc53d018502e627080c281631a9406140a58d56030a04fc559018502662aa80c2812b154c06140918aa2030a044c529018501fe1628dfe80f70bbc0958107029e060c0024077934a3aa203acf73018501be0378075186e0214622407584be008474e406f9cca307452d8e5280db07741368c3680d70b24061401b8036030a033cd4d1cca1264720405b8b323d8a028c2a71ef5013615780308097030c02580cd0f05012e06184dd000204ec025818512ca0cca025c0c309ba3dcc09d80270302117c0698558808338441688dfe8053019c014403383fe396a018c011048900b66168e7d00ce0a5452d8e8b0b26044200fc01f024a227a00fc02d03d6228c05c8031113a014445483710a7218d4020879f0dce1a443248023003e02540cc813b10d9007e01180b9114600c444e805111520dc429c863500821e7c37386910c9200cc0cc886d09ba04ec187801f0215010617080228063010445487391dd600c2020c51f0172008c0cc886d12f6049c44d403386ba0ddc1b988a9113a14e432686910f621e8445180318e3a008a016c125113e228c01688a906e2016a016c02d113602e44bd802310da0384019402d80463b943d28761026a228a00dc099132614b2003c007003500ae22a8024805302ec72a401b8036393a012c24d0545006e73b80b1186500666ab81531865001e00389d914e63062003ce430042309a000c0070036000413581a30349001e003853b003227dc012800104d609a401481990061009600c800704c60004135826901be1564184861b0c3a133c31a8ea91c4a3ac425c82c71bda07e46db4019804a0004184802d0032001c26d8001029209ac30d802a805b01040168019000e136c29d8001029209ac13483170632037c02681ff0aae18740d186c3059e00c4730402d800209ac0b2800709b60ed4230829508be15841d5800b0536092c1e2800104d2012c016807b052a000c230824b041230cc10f818d004500b600384db000200b452d81dd00aa12a4035843b01f501ae25480fe80ab2efc21d8c26805b001c26d8001005a039a025c00709b6000413181ef00f606fc176843b1769006600384db00320f1412583ab076a002c2b0826303de0e0a00cc00709b6000413580191c0201040ff80de80330004135804b02ca03dc07a8007020a186c307801880970004020807b180e021421b8c0b0c323032020c00104d60592016c15b02a6349467d8a730952348a015c317063201344be401b803600a60d18000803700040cc826304d625141348023025a001c00d89750d4a180c1cd84a30032257c32480c905f1006e1358001004a05940cc8263128a0db4134801b004500060008025884a001c29e8c6f0c36185416480f308b900060028001004a00a4015800704d2098c02080f5012607540f08d410096190c135802c80971e1409d818508f603141d540418082001a015c0070c3a1562014c00500020094015800709ba1384135804b00aa1874072822707560ed400585610b3a08a413181ef005101560028001004a012c02a406780ce27645398c1e80cf30b40108e4880b3024473c8c350162394202ac007050600ac26e826b0a7a3d6c22b86430452015430980e5044e00a2025c00709c21374116802b04d609a4033804b070a15842e981db005b08a4014402b800e1374270826b01ea009c03f8173049600ac016807506f601ac02c82eb00ed01ae78e80c705d10166114864300b2))) (q (ReplayFast.packedGroup 6 0x18440804005818a02fc070800d00160b2c05f83c5000a02c400083ab01be131c10980e90d32035a002c00b001a0ed416583c5009602fc24b821304660294002804906250016006800b05960f1405f804b076a125c10980a504961184002829b0002003c02682a7014e02ca007c0310bd2007a006c00b017e0144049800f00b5002e05c800b001a061c1e481d50832011c019400d817203dc04f8053010e00341df818b0276006c01d400f877e0032005c0270172014455b4007838a03cc2c74003817e02e4001800701f2004c0058011001d004e05d84a30c06171c3b6400f81720efc05f800106ae01840268025005614d403480cb0089001e00181490172002c06783bf017e00041ab801d0176001c25d80a50162024430d8061000a003c03785c70cb20e143158015009a009401588e308ea147429a85110936108c3b4400f816202941ab80bb097617341858611041a11740268025005619dc21184750a3a14d40e5400b800602fc00083570172007400380d301ba02940308017084a022405d800b018601bc2f685f10bea02d4145400b845a02ec14a857f0015000e05f800106ae001c05c80030112034c06e800f011e0294072860d022601840218057038a3ff2001c0bf00020d5c00380b9000600bc00980a50162018404b872b041a0162009c0070172000c01780288007001c00080b901ca0ed423082cb08be0a6c00280030026077452d802100aa00c2009c0050026039c04d8bc2802703bc53980310876328a001c0b9000e039414a80010006004c6188e9b0532329c7af821f1eb2075c0114013800e02e405f802d04da30d43318013003100b600380b9017e39e4331802d0027004c02b40178c2201c2003c0bf0172007400b80910072001c0e4806509a600d478280371401001e01c801701220004003805d01c6044c047805f0c0e3de2003c001002e00e4003803f016202fc00881730172003c1ab8061009d00fe04880b10172007405f80a3038a3d2c0718425174a023c02f825704f5001e01c8017016205f40088179017e000405c803f014607147a58ef9001e001a01fc039002e02c405f800102fa00441ab80611c3e00fc7d482d100d900fe05c80bf00220d5c0588061003a02445b98035001e01fa01ac0650f32134c0558f0501b217d401a4039802e02c405f800102fa00441ab80b9007e00e403381c9089a2bb40308e1f00db12cc74e4067813a02fc1ab80b900c2187403f4039807e027400b80b1017e00040be801102f202e405181c51df2019c003c039000e02040128671090a393201fc09d002e02c400880bf000202e401f80a3038a3be40368067817e02c405c80c6807f02e405f8017000202c40be801106ae05cc01f8061013a1874027c04f03ba2764033404f9c8e0214744403f813a072403e844d15da0834027401782fa02e405f80170146072422683e0802f005c0008011007e02e405f80dd013a0d5c0308025009a07fc738403f802e000401f406d841a023201fc0b9017e071477c8f4b002208340364017802e028c25140178c0602a2007c0dd0c22023a005c089002e043c3b1803f001e002c1734071884a02ec28d808e80db39bc74789d91d4d01ae000835680af01b474e8c4514e63a2201fc44108c100e604c8078804307740768bbe8033008404a801914e6311a010ce9f1cfa09b461c401983ba0252003c0bd000e27640428e10802702c40e240079c0a07746ff40058026001402b8006802700140098c271866077462040138026296c5398e8480273a641368e768013022c0ae40058032001400480128033001401c8019004230cc1628c3d0122312a010c0050072006413280211d2602447514039949e00845b6401981923e5c056807100322f940c88bd0803302b40648071000a008425d85bd077e00e2002c0ad0032033401f800500d6030c02180ab1afa01da055c0c3084a02241248016807f2e345a085930509001606a80cd1c9e00fc00c8e611f2e00140668e4f003239841858ce5007e3e5c0c88d4e800b02fc055800481ab1054066801907a2035420e845f019e0f14695814d1ab903561e2807780ee3a62066c0191832310402bc593076a164c1dd806a8033006460c8057187a09cc619405780ae12a4066845f01f6033a066c0570942293c05680ea80af293c05680170829006652d80cd00ae006420a80ad01a900660788a5b0952006202bca5b00ae3a4a078c05701e20a541028db681e3296c05680cf16da03c425080ea81e302b406780d596da005e03580eb00863ff42b28561002e0c52067c005017e1052066ca5b1c9d02ae6a7815318310276208824a813703b40184099813207740428d148133348c4ec8d1a80db01b46158a5b1cf5025e04b809d004229cc72340959d16296c616404f809e39b475f80851d490206040808d811a02144ec8e86811b39140ee8e6280f301e469240819d360a4c73c407f9cf63a741438e5280f334841438d1680b7016c091406384622a52030c64b0055013e03c804e808316e4047403b818a026407b8417019a125c257402b8312069c0cd8974801b0034020802b0b9a01fa015c6c3001b02fc0208001001a014472b807f002200aa006c0bf0082027c006807f00371844078400d817e018407a80410036040c07b80270002012c046800d0076014408483d5086e) (q (ReplayFast.packedGroup 3 0x240058003020a001400380b912ea192c0d787b31de21aec041811f018201ec56c400b800a069c0034005800a01aa003c001000e002c0ce80af1121002e001810500a60622003c003020a001c02988de800f000c08280731115000e0038003013e002c01380b68017000c0038005001a009c005400d813e0c2c30880d080170014001809300ea1052004c00300e9001e0018007000a0024005809301420722005c44d0c3a036a004c00b000f00340078003000a001c11a8008800f075401e82cd0b3a001c119400f801a003c000803d0f22038a007c003001a07540208fd0801b000c03a80050829002e001809f00b6) (ReplayFast.packedGroup 0 0x110002018c0018053001200140cd80068013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23613 : (runProg 6 (evenMask 217) (s23613,get4 s23613 0) p23613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h60 h62 h64 h78 h79 h80 h84 h88 h103 h104 h106 h120 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s23613 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4148 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z1003 20),Z5708,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1838,Z6813,Z1838,Z1838⟩,⟨(R u120 (R u103 Z2819 103) 120),(R Z7689 u104 104),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z176,Z4750,Z176,Z176⟩,⟨Z1307,Z6094,Z1307,Z1307⟩,⟨Z2151,Z6966,Z2151,Z2151⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7779,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4910 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1427 20),Z6428,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2319 109),(R Z7187 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3512⟩,⟨⟨(R Z613 u80 80),(R (R Z5158 u78 78) u106 106),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z6640,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2523 49),Z7516,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4336,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1116 u24 24),(R Z5797 u106 106),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1870 u104 104),(R Z6848 u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2895 49),(R (R Z7711 u64 64) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z247,Z4804,Z247,Z247⟩,⟨Z1347,Z6156,Z1347,Z1347⟩,⟨Z2217,(R Z7000 u64 64),Z2217,Z2217⟩,⟨Z3261,(R Z7810 u104 104),Z3261,Z3261⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z5007,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R u29 Z1477 29),Z6510,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2336 45),(R Z7257 u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3575⟩,⟨⟨(R u16 (R u15 Z782 15) 16),Z5443,(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6678,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2558 113),Z7536,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4536,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1169 u24 24),(R Z5998 u104 104),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1956,Z6869,Z1956,Z1956⟩,⟨(R (R Z2994 u124 124) u126 126),Z7735,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z296,Z4832,Z296,Z296⟩,⟨Z1381,Z6270,Z1381,Z1381⟩,⟨(R u60 Z2245 60),Z7054,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3351,(R Z7841 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R Z561 u79 79),(R Z5102 u78 78),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1500,Z6552,Z1500,Z1500⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7316,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3635⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5533,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1786 u39 39),(R Z6723 u104 104),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2612 113),Z7554,(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4654 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z6036,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨(R u103 Z2029 103),Z6921,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z3050 u124 124),Z7754,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z357,(R Z4861 u106 106),Z357,Z357⟩,⟨Z1406,Z6380,Z1406,Z1406⟩,⟨Z2286,Z7130,Z2286,Z2286⟩,Z3427⟩,⟨⟨Z580,(R Z5128 u78 78),Z580,Z580⟩,⟨(R u29 Z1555 29),Z6596,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),Z7390,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3710⟩,⟨⟨Z934,(R Z5618 u106 106),Z934,Z934⟩,⟨Z1822,(R Z6763 u64 64),Z1822,Z1822⟩,⟨Z2731,Z7598,Z2731,Z2731⟩,(R Z4052 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4162 u78 78) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u20 Z1010 20) u24 24),Z5716,(R (R u20 Z1010 20) u24 24),(R (R u20 Z1010 20) u24 24)⟩,⟨Z1852,Z6832,Z1852,Z1852⟩,⟨(R u103 Z2830 103),Z7694,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z185,(R Z4756 u78 78),Z185,Z185⟩,⟨Z1316,Z6102,Z1316,Z1316⟩,⟨Z2159,Z6983,Z2159,Z2159⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7785,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z463,(R Z4915 u78 78),Z463,Z463⟩,⟨(R u60 (R u20 Z1433 20) 60),Z6438,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u109 Z2323 109),Z7206,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3531⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5172 u78 78) u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u88 Z1643 88),(R Z6652 u64 64),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2528 49),(R Z7521 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4426,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1124 88),Z5958,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6853,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2928 113),Z7716,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z263,Z4812,Z263,Z263⟩,⟨Z1355,Z6182,Z1355,Z1355⟩,⟨Z2224,(R Z7011 u104 104),Z2224,Z2224⟩,⟨Z3300,Z7818,Z3300,Z3300⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),(R Z5037 u106 106),(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨(R u93 Z1486 93),Z6520,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2357 109),Z7276,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3593⟩,⟨⟨(R u16 (R u15 Z786 15) 16),Z5458,(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨Z1734,(R Z6688 u64 64),Z1734,Z1734⟩,⟨(R u49 Z2578 49),(R Z7540 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4553,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1175 88),Z6006,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R Z1973 u104 104),Z6876,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2999,(R Z7740 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z300,Z4839,Z300,Z300⟩,⟨Z1385,(R Z6292 u64 64),Z1385,Z1385⟩,⟨(R u60 Z2254 60),Z7086,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3372,(R Z7847 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z565,(R Z5106 u78 78),Z565,Z565⟩,⟨(R u29 Z1505 29),Z6562,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u16 Z2450 16),Z7351,(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3644⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5552 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z1796 103),(R Z6730 u64 64),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2616 113),(R Z7560 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4707,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u120 (R u88 Z1243 88) 120),Z6058,(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨(R (R Z2051 u39 39) u56 56),Z6948,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R u60 Z3060 60),Z7761,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4869 u106 106),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1410,(R Z6398 u64 64),Z1410,Z1410⟩,⟨(R Z2293 u124 124),Z7138,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3458⟩,⟨⟨Z585,(R Z5137 u78 78),Z585,Z585⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z6608 u104 104),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2510 113),Z7492,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3719⟩,⟨⟨Z962,(R Z5637 u106 106),Z962,Z962⟩,⟨Z1826,Z6793,Z1826,Z1826⟩,⟨(R u62 Z2754 62),(R (R Z7611 u64 64) u104 104),(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4166 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1044 29),(R Z5732 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1859,Z6839,Z1859,Z1859⟩,⟨(R u120 Z2871 120),Z7699,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4761 u78 78) u106 106),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1329,Z6130,Z1329,Z1329⟩,⟨Z2189,Z6987,Z2189,Z2189⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7797 u104 104),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z478,(R Z4959 u106 106),Z478,Z478⟩,⟨Z1451,(R Z6448 u64 64),Z1451,Z1451⟩,⟨(R u109 Z2328 109),Z7217,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3539⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R Z5182 u78 78),(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R Z1655 u80 80),Z6660,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2550 113),Z7525,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4520,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1134 88),Z5974,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1927,(R Z6857 u104 104),Z1927,Z1927⟩,⟨(R u62 (R u60 Z2947 60) 62),Z7724,(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z273,(R Z4819 u106 106),Z273,Z273⟩,⟨Z1359,Z6210,Z1359,Z1359⟩,⟨Z2237,(R Z7021 u64 64),Z2237,Z2237⟩,⟨Z3318,Z7824,Z3318,Z3318⟩⟩,⟨⟨Z536,(R Z5090 u78 78),Z536,Z536⟩,⟨(R u93 Z1490 93),Z6536,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2385 45),Z7307,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3614⟩,⟨⟨(R u16 Z791 16),Z5476,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1751,(R Z6712 u64 64),Z1751,Z1751⟩,⟨(R u49 Z2588 49),(R Z7544 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4566,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1180 88),Z6016,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u103 Z2021 103),Z6891,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z3038,(R Z7745 u104 104),Z3038,Z3038⟩⟩,⟨⟨(R u103 Z330 103),Z4844,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1391,Z6360,Z1391,Z1391⟩,⟨(R u60 Z2259 60),Z7090,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3380⟩,⟨⟨Z569,(R Z5116 u78 78),Z569,Z569⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6574,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2473,(R Z7361 u64 64),Z2473,Z2473⟩,Z3651⟩,⟨⟨Z883,Z5587,Z883,Z883⟩,⟨(R u103 Z1808 103),Z6743,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u60 (R u20 Z2648 20) 60),Z7581,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩,Z4016⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4738,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1255 29),Z6068,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2055 u39 39) u56 56),Z6952,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u60 Z3067 60),(R Z7768 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z380,(R Z4883 u106 106),Z380,Z380⟩,⟨(R u20 Z1415 20),Z6410,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2306 45),Z7152,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3465⟩,⟨⟨Z599,(R Z5142 u78 78),Z599,Z599⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z6620 u104 104),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2514 113),Z7496,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3735⟩,⟨⟨(R Z986 u84 84),Z5657,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1830,Z6800,Z1830,Z1830⟩,⟨(R u120 Z2772 120),Z7620,(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4172 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1088 93),Z5746,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1866 u104 104),Z6843,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u120 (R u88 Z2879 88) 120),(R Z7706 u104 104),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4799,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1341,Z6142,Z1341,Z1341⟩,⟨Z2209,(R Z6993 u104 104),Z2209,Z2209⟩,⟨Z3255,(R Z7803 u104 104),Z3255,Z3255⟩⟩,⟨⟨Z485,Z5002,Z485,Z485⟩,⟨(R (R Z1465 u84 84) u124 124),Z6500,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7250,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3561⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z5426,(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6668,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2554 113),(R Z7530 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4532,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1140,Z5988,Z1140,Z1140⟩,⟨Z1937,(R (R Z6862 u64 64) u104 104),Z1937,Z1937⟩,⟨(R u60 Z2962 60),(R Z7731 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z286,Z4827,Z286,Z286⟩,⟨Z1370,(R Z6232 u64 64),Z1370,Z1370⟩,⟨Z2241,Z7029,Z2241,Z2241⟩,⟨Z3327,(R Z7832 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z547,(R (R Z5095 u78 78) u106 106),Z547,Z547⟩,⟨(R u93 Z1495 93),Z6544,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z7312 u104 104),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,Z3619⟩,⟨⟨(R u16 Z796 16),Z5521,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1761,Z6717,Z1761,Z1761⟩,⟨(R u113 Z2602 113),Z7550,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4596 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1186,Z6024,Z1186,Z1186⟩,⟨(R (R u103 Z2025 103) u104 104),Z6903,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R Z3046 u124 124),Z7749,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z347 u79 79),(R Z4852 u106 106),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1395,(R Z6370 u104 104),Z1395,Z1395⟩,⟨Z2264,Z7096,Z2264,Z2264⟩,Z3412⟩,⟨⟨Z574,(R Z5121 u78 78),Z574,Z574⟩,⟨(R u93 Z1531 93),Z6582,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z7380,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3691⟩,⟨⟨(R Z930 u84 84),Z5598,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1818,Z6753,Z1818,Z1818⟩,⟨(R u49 Z2682 49),Z7588,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4032⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4742,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u93 Z1286 93),Z6078,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),(R Z6958 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7773 u104 104),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4893,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u20 Z1421 20),(R Z6420 u104 104),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2315 109),Z7181,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3505⟩,⟨⟨Z606,(R (R Z5150 u78 78) u106 106),Z606,Z606⟩,⟨(R u93 Z1590 93),Z6630,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2518 113),Z7512,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3758⟩,⟨⟨(R u20 Z993 20),Z5667,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1834,Z6807,Z1834,Z1834⟩,⟨Z2787,(R Z7626 u64 64),Z2787,Z2787⟩,(R Z4138 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4154 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z1004 20),(R Z5710 u106 106),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1846,Z6815,Z1846,Z1846⟩,⟨(R u120 (R u103 Z2821 103) 120),Z7690,(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨Z178,(R Z4753 u78 78),Z178,Z178⟩,⟨Z1309,Z6096,Z1309,Z1309⟩,⟨Z2152,Z6969,Z2152,Z2152⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7781 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4911 u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z6430,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u109 Z2320 109),Z7202,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3527⟩,⟨⟨(R Z614 u80 80),(R Z5159 u78 78),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u88 Z1637 88),Z6642,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2524 49),Z7517,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4345,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1117 u24 24),(R Z5801 u106 106),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1871,Z6849,Z1871,Z1871⟩,⟨(R u49 Z2908 49),Z7712,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z256,(R Z4806 u106 106),Z256,Z256⟩,⟨Z1348,Z6158,Z1348,Z1348⟩,⟨Z2218,Z7003,Z2218,Z2218⟩,⟨Z3263,(R (R Z7811 u64 64) u104 104),Z3263,Z3263⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z5011,(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z6512,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7259,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3578⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z5445,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨Z1712,Z6680,Z1712,Z1712⟩,⟨Z2574,Z7537,Z2574,Z2574⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4550,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1170 u24 24),(R Z6000 u104 104),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1967,Z6871,Z1967,Z1967⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z7736,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z297 u78 78),Z4833,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1382,Z6272,Z1382,Z1382⟩,⟨(R u60 Z2248 60),Z7082,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3352,(R Z7842 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z562,(R Z5103 u78 78),Z562,Z562⟩,⟨(R u29 Z1501 29),Z6556,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2420 109),Z7318,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3637⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5535 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1787 u39 39),Z6725,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2613 113),Z7555,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4655 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u120 (R u88 Z1237 88) 120),Z6046,(R u120 (R u88 Z1237 88) 120),(R u120 (R u88 Z1237 88) 120)⟩,⟨Z2041,Z6922,Z2041,Z2041⟩,⟨(R u60 Z3054 60),Z7756,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 Z358 16),Z4862,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1407,Z6382,Z1407,Z1407⟩,⟨(R (R Z2289 u106 106) u124 124),Z7131,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3451⟩,⟨⟨(R u16 Z582 16),(R Z5129 u78 78),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z6600 u64 64),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2507 113),Z7395,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3715⟩,⟨⟨Z936,Z5620,Z936,Z936⟩,⟨Z1823,Z6772,Z1823,Z1823⟩,⟨Z2734,Z7599,Z2734,Z2734⟩,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4163 u78 78) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u20 Z1011 20) u24 24),(R Z5718 u106 106),(R (R u20 Z1011 20) u24 24),(R (R u20 Z1011 20) u24 24)⟩,⟨Z1853,Z6833,Z1853,Z1853⟩,⟨(R u120 Z2867 120),(R Z7696 u64 64),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4757 u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1321,Z6114,Z1321,Z1321⟩,⟨Z2160,(R Z6984 u104 104),Z2160,Z2160⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7786 u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z471,(R Z4916 u78 78),Z471,Z471⟩,⟨Z1440,Z6440,Z1440,Z1440⟩,⟨(R u109 Z2324 109),(R Z7207 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3533⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5173 u78 78) u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1645,Z6654,Z1645,Z1645⟩,⟨(R u49 Z2530 49),Z7522,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4442 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1125 88),Z5960,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6854,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2933 113),Z7720,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z267,Z4815,Z267,Z267⟩,⟨Z1356,(R Z6204 u104 104),Z1356,Z1356⟩,⟨Z2225,(R Z7013 u104 104),Z2225,Z2225⟩,⟨(R u120 Z3310 120),Z7820,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z512,Z5042,Z512,Z512⟩,⟨(R u93 Z1487 93),Z6524,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R Z2381 u78 78) u106 106) u126 126),Z7278,(R (R (R Z2381 u78 78) u106 106) u126 126),(R (R (R Z2381 u78 78) u106 106) u126 126)⟩,Z3594⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z5459,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨Z1735,Z6702,Z1735,Z1735⟩,⟨(R u49 Z2579 49),(R Z7541 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4554,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1177 88),Z6008,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z1974 u104 104),(R Z6877 u64 64),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u60 Z3005 60),(R Z7741 u104 104),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u15 Z308 15),Z4840,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1388,Z6350,Z1388,Z1388⟩,⟨(R u60 Z2256 60),(R Z7087 u104 104),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3373,(R Z7848 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z5108 u78 78) u106 106),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1506 29),Z6564,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u16 Z2453 16),Z7355,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3645⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5554,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z1797 103),Z6734,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2617 113),(R Z7563 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4733 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u120 (R u88 Z1247 88) 120),Z6060,(R u120 (R u88 Z1247 88) 120),(R u120 (R u88 Z1247 88) 120)⟩,⟨(R Z2052 u39 39),Z6949,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u60 Z3061 60),(R Z7762 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z366,Z4870,Z366,Z366⟩,⟨Z1411,(R Z6400 u64 64),Z1411,Z1411⟩,⟨(R (R Z2294 u106 106) u124 124),Z7139,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3460⟩,⟨⟨Z593,(R Z5138 u78 78),Z593,Z593⟩,⟨(R u29 Z1566 29),(R Z6610 u104 104),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2511 113),(R Z7493 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3722⟩,⟨⟨(R Z983 u84 84),Z5653,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1827,Z6795,Z1827,Z1827⟩,⟨(R Z2757 u56 56),Z7612,(R Z2757 u56 56),(R Z2757 u56 56)⟩,(R Z4095 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4167 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1070 93),(R Z5733 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1860,(R Z6840 u104 104),Z1860,Z1860⟩,⟨(R u120 (R u88 Z2873 88) 120),Z7702,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R Z193 u84 84),(R Z4762 u78 78),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1330,Z6132,Z1330,Z1330⟩,⟨Z2197,Z6989,Z2197,Z2197⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7798 u104 104),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z480,Z4961,Z480,Z480⟩,⟨(R (R Z1461 u84 84) u124 124),Z6494,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2329,Z7241,Z2329,Z2329⟩,Z3540⟩,⟨⟨(R u16 (R u15 Z731 15) 16),(R Z5186 u78 78),(R u16 (R u15 Z731 15) 16),(R u16 (R u15 Z731 15) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6662,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2551 113),Z7526,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4527 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1135 88),Z5978,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1928,(R Z6858 u104 104),Z1928,Z1928⟩,⟨(R u62 Z2953 62),Z7725,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z276,Z4820,Z276,Z276⟩,⟨Z1360,Z6212,Z1360,Z1360⟩,⟨Z2238,Z7022,Z2238,Z2238⟩,⟨Z3319,Z7825,Z3319,Z3319⟩⟩,⟨⟨Z541,(R Z5091 u78 78),Z541,Z541⟩,⟨(R u93 Z1491 93),(R Z6538 u104 104),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z7309,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,Z3615⟩,⟨⟨(R u16 Z792 16),Z5480,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1754,Z6713,Z1754,Z1754⟩,⟨(R u49 Z2589 49),(R (R Z7545 u64 64) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4567,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1181 88),Z6018,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u103 Z2022 103),(R Z6893 u104 104),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z3041,(R Z7746 u104 104),Z3041,Z3041⟩⟩,⟨⟨(R u103 Z333 103),Z4848,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1392,Z6362,Z1392,Z1392⟩,⟨Z2260,Z7092,Z2260,Z2260⟩,Z3382⟩,⟨⟨(R u16 Z570 16),(R Z5117 u78 78),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6576,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R Z2482 u104 104),Z7364,(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3675⟩,⟨⟨(R u20 Z894 20),Z5589,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u103 Z1809 103),Z6748,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u120 Z2660 120),Z7582,(R u120 Z2660 120),(R u120 Z2660 120)⟩,(R Z4024 u106 106)⟩⟩,⟨⟨⟨Z141,Z4739,Z141,Z141⟩,⟨(R u29 Z1261 29),(R Z6070 u104 104),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2056 u56 56),Z6953,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u60 Z3068 60),(R Z7769 u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4884 u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u60 Z1417 60),Z6412,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z7160,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3472⟩,⟨⟨Z600,(R Z5143 u78 78),Z600,Z600⟩,⟨(R u93 Z1580 93),(R Z6622 u104 104),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2515 113),Z7498,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3737⟩,⟨⟨Z988,Z5658,Z988,Z988⟩,⟨Z1831,Z6801,Z1831,Z1831⟩,⟨(R u120 Z2773 120),(R Z7622 u64 64),(R u120 Z2773 120),(R u120 Z2773 120)⟩,(R Z4130 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4187 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1091,(R Z5754 u106 106),Z1091,Z1091⟩,⟨(R Z1867 u104 104),Z6845,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u120 (R u88 Z2881 88) 120),(R Z7707 u104 104),(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4800,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1344,Z6146,Z1344,Z1344⟩,⟨Z2210,Z6994,Z2210,Z2210⟩,⟨Z3258,(R Z7805 u104 104),Z3258,Z3258⟩⟩,⟨⟨Z488,Z5003,Z488,Z488⟩,⟨(R u29 Z1468 29),(R Z6502 u104 104),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2333 45),Z7251,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3563⟩,⟨⟨(R u16 (R u15 Z779 15) 16),Z5432,(R u16 (R u15 Z779 15) 16),(R u16 (R u15 Z779 15) 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6670 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2555 113),(R Z7531 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4533,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1146,Z5990,Z1146,Z1146⟩,⟨Z1940,Z6863,Z1940,Z1940⟩,⟨(R u62 Z2964 62),(R Z7732 u64 64),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z289,Z4828,Z289,Z289⟩,⟨Z1374,Z6238,Z1374,Z1374⟩,⟨Z2242,(R Z7030 u64 64),Z2242,Z2242⟩,⟨Z3333,Z7835,Z3333,Z3333⟩⟩,⟨⟨Z548,(R Z5096 u78 78),Z548,Z548⟩,⟨(R u93 Z1497 93),Z6546,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2409 109),Z7313,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3620⟩,⟨⟨(R u16 Z797 16),Z5527,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R Z1762 u106 106),Z6718,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2603 113),(R Z7551 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3931⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4620,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1193,(R Z6026 u64 64),Z1193,Z1193⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6909 u104 104),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R Z3047 u124 124),Z7751,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z353,Z4853,Z353,Z353⟩,⟨Z1396,(R Z6372 u104 104),Z1396,Z1396⟩,⟨Z2273,(R Z7106 u64 64),Z2273,Z2273⟩,Z3413⟩,⟨⟨(R u16 Z576 16),(R Z5122 u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R (R Z1552 u78 78) u126 126),Z6584,(R (R Z1552 u78 78) u126 126),(R (R Z1552 u78 78) u126 126)⟩,⟨(R (R Z2487 u80 80) u104 104),Z7381,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3696⟩,⟨⟨(R Z931 u84 84),(R Z5601 u106 106),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1819,Z6757,Z1819,Z1819⟩,⟨(R u113 Z2708 113),(R Z7589 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4048⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4744 u106 106),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u93 Z1287 93),Z6080,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2133 u106 106),Z6960,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7774 u104 104),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z406,Z4897,Z406,Z406⟩,⟨(R u60 (R u20 Z1422 20) 60),Z6422,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u109 Z2316 109),Z7182,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3506⟩,⟨⟨Z607,(R Z5151 u78 78),Z607,Z607⟩,⟨(R u93 Z1592 93),Z6632,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2519 113),Z7513,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3759⟩,⟨⟨(R u20 Z997 20),(R Z5673 u106 106),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1835,(R Z6810 u104 104),Z1835,Z1835⟩,⟨Z2802,Z7630,Z2802,Z2802⟩,(R Z4142 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4155 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z1005 20),Z5711,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1847,(R Z6817 u64 64),Z1847,Z1847⟩,⟨(R u120 Z2822 120),Z7691,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z180,(R Z4754 u78 78),Z180,Z180⟩,⟨Z1310,(R Z6098 u64 64),Z1310,Z1310⟩,⟨Z2156,(R Z6970 u64 64),Z2156,Z2156⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7782,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z455,(R Z4912 u78 78),Z455,Z455⟩,⟨(R u20 Z1430 20),Z6432,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2321 109),Z7204,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3528⟩,⟨⟨(R Z616 u80 80),(R Z5160 u78 78),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1639,Z6644,Z1639,Z1639⟩,⟨(R u49 Z2525 49),Z7519,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4368,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1119 u24 24),Z5954,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6850,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2921 113),Z7713,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z261,Z4807,Z261,Z261⟩,⟨Z1349,(R Z6168 u64 64),Z1349,Z1349⟩,⟨Z2220,(R Z7009 u104 104),Z2220,Z2220⟩,⟨(R u120 Z3298 120),(R Z7815 u104 104),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R Z509 u106 106),Z5015,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u93 Z1484 93),Z6514,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2338 45),(R Z7266 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3589⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z5454,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨Z1723,Z6682,Z1723,Z1723⟩,⟨Z2575,(R Z7538 u64 64),Z2575,Z2575⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4551,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1172 u24 24),Z6002,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1971 u104 104),Z6872,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2996 u106 106) u124 124),Z7738,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R Z298 u78 78),Z4837,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1383,Z6274,Z1383,Z1383⟩,⟨(R u60 Z2250 60),Z7084,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3353,Z7844,Z3353,Z3353⟩⟩,⟨⟨(R Z563 u79 79),(R Z5104 u78 78),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1502 29),Z6558,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7330,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3639⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5537,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1788 u39 39),Z6726,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2614 113),(R Z7556 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3992⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4671 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1241 88),Z6050,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2043,Z6925,Z2043,Z2043⟩,⟨(R u60 Z3055 60),Z7757,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z360,Z4863,Z360,Z360⟩,⟨Z1408,Z6386,Z1408,Z1408⟩,⟨(R (R Z2291 u106 106) u124 124),Z7132,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3455⟩,⟨⟨(R u16 Z583 16),(R Z5132 u78 78),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 Z1557 29),(R Z6604 u104 104),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2508 113),Z7490,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3716⟩,⟨⟨(R u20 Z941 20),Z5624,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1824,Z6774,Z1824,Z1824⟩,⟨(R u62 Z2743 62),(R Z7604 u64 64),(R u62 Z2743 62),(R u62 Z2743 62)⟩,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4164 u78 78) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u20 Z1014 20) u24 24),Z5719,(R (R u20 Z1014 20) u24 24),(R (R u20 Z1014 20) u24 24)⟩,⟨Z1854,Z6834,Z1854,Z1854⟩,⟨(R u120 Z2868 120),(R Z7697 u104 104),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4758 u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1323,Z6118,Z1323,Z1323⟩,⟨Z2161,Z6985,Z2161,Z2161⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7789,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z472,(R Z4920 u78 78),Z472,Z472⟩,⟨Z1442,Z6444,Z1442,Z1442⟩,⟨(R u109 Z2325 109),Z7208,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3536⟩,⟨⟨(R u16 Z682 16),(R (R Z5177 u78 78) u106 106),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u88 Z1647 88),Z6656,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2532 49),(R Z7523 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4515,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1132 88),Z5962,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1924,(R Z6855 u64 64),Z1924,Z1924⟩,⟨Z2942,Z7721,Z2942,Z2942⟩⟩,⟨⟨Z269,Z4816,Z269,Z269⟩,⟨Z1357,Z6206,Z1357,Z1357⟩,⟨Z2235,(R (R Z7015 u64 64) u104 104),Z2235,Z2235⟩,⟨(R (R Z3313 u124 124) u126 126),Z7821,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u15 Z519 15),(R Z5088 u78 78),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u93 Z1488 93),(R Z6532 u64 64),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2382,Z7284,Z2382,Z2382⟩,Z3596⟩,⟨⟨(R u16 Z788 16),Z5464,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1736,Z6704,Z1736,Z1736⟩,⟨(R u49 Z2586 49),(R Z7542 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4556,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1178 88),Z6010,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R Z1976 u104 104),(R Z6882 u64 64),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u60 Z3006 60),(R Z7742 u104 104),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4842 u106 106),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1389,Z6352,Z1389,Z1389⟩,⟨Z2257,Z7088,Z2257,Z2257⟩,⟨Z3375,(R Z7852 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z567,(R Z5109 u78 78),Z567,Z567⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z6568 u64 64),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R Z2456 u64 64),Z7356,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3647⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5567 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z1798 103),Z6737,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2628,(R Z7565 u64 64),Z2628,Z2628⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4736,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R Z1248 u84 84) 88),Z6062,(R u88 (R Z1248 u84 84) 88),(R u88 (R Z1248 u84 84) 88)⟩,⟨(R (R Z2053 u39 39) u56 56),Z6950,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u60 Z3062 60),Z7766,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u16 Z368 16),Z4871,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1412,Z6406,Z1412,Z1412⟩,⟨(R u45 Z2297 45),Z7142,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3462⟩,⟨⟨Z594,(R Z5139 u78 78),Z594,Z594⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z6612 u104 104),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2512 113),Z7494,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3729⟩,⟨⟨(R Z984 u84 84),Z5654,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1828,(R Z6798 u104 104),Z1828,Z1828⟩,⟨(R u120 Z2763 120),Z7613,(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4170 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1076 93),Z5738,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1864,Z6841,Z1864,Z1864⟩,⟨(R u120 (R u88 Z2875 88) 120),(R Z7704 u64 64),(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4763 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1335,(R Z6138 u104 104),Z1335,Z1335⟩,⟨Z2198,Z6990,Z2198,Z2198⟩,⟨Z3242,(R Z7800 u104 104),Z3242,Z3242⟩⟩,⟨⟨Z481,Z4974,Z481,Z481⟩,⟨(R (R Z1463 u84 84) u124 124),Z6496,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2330 45),Z7248,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3542⟩,⟨⟨(R u15 Z741 15),Z5420,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6664,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2552 113),Z7528,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4528 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1137 88),Z5980,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1931,(R Z6860 u104 104),Z1931,Z1931⟩,⟨(R u62 (R u60 Z2958 60) 62),(R Z7726 u64 64),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z277,Z4821,Z277,Z277⟩,⟨Z1368,Z6214,Z1368,Z1368⟩,⟨Z2239,Z7024,Z2239,Z2239⟩,⟨Z3320,Z7830,Z3320,Z3320⟩⟩,⟨⟨Z542,(R Z5092 u78 78),Z542,Z542⟩,⟨(R u93 Z1492 93),(R Z6540 u104 104),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2394 45),Z7310,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3616⟩,⟨⟨(R u16 Z794 16),(R Z5489 u106 106),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R Z1759 u106 106),Z6714,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2590 49),Z7546,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4587,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1182 88),Z6020,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u103 Z2023 103),(R Z6900 u64 64),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z3043,(R (R Z7747 u64 64) u104 104),Z3043,Z3043⟩⟩,⟨⟨(R u103 Z336 103),Z4849,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1393,Z6366,Z1393,Z1393⟩,⟨(R u60 Z2261 60),Z7093,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3385⟩,⟨⟨(R u16 Z572 16),(R Z5118 u78 78),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1527 93),Z6578,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z7367,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3689⟩,⟨⟨(R u20 Z896 20),(R Z5591 u106 106),(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u103 Z1810 103),Z6750,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u120 Z2666 120),Z7586,(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z4028⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4740,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1278,(R Z6072 u104 104),Z1278,Z1278⟩,⟨(R u45 Z2084 45),Z6954,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z3072 60),(R Z7770 u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4888 u106 106),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u20 Z1418 20),Z6416,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2313 109),Z7165,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3498⟩,⟨⟨Z601,(R Z5147 u78 78),Z601,Z601⟩,⟨(R u93 Z1581 93),(R Z6624 u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2516 113),Z7499,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3739⟩,⟨⟨(R u20 Z991 20),Z5662,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1832,Z6803,Z1832,Z1832⟩,⟨(R u120 Z2776 120),Z7624,(R u120 Z2776 120),(R u120 Z2776 120)⟩,(R Z4132 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4188 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,(R Z5768 u106 106),Z1095,Z1095⟩,⟨Z1868,Z6846,Z1868,Z1868⟩,⟨(R u120 (R u88 Z2884 88) 120),(R Z7709 u104 104),(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4801,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1345,Z6148,Z1345,Z1345⟩,⟨Z2211,Z6995,Z2211,Z2211⟩,⟨Z3259,(R Z7806 u104 104),Z3259,Z3259⟩⟩,⟨⟨Z499,(R Z5005 u106 106),Z499,Z499⟩,⟨(R u29 Z1469 29),(R Z6504 u104 104),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2334 45),Z7254,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3566⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z5434,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6672 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2556 113),Z7532,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4534,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1148,Z5992,Z1148,Z1148⟩,⟨Z1943,Z6864,Z1943,Z1943⟩,⟨(R u62 Z2965 62),(R Z7733 u104 104),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R Z294 u78 78),Z4829,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1377,Z6242,Z1377,Z1377⟩,⟨Z2243,(R Z7035 u64 64),Z2243,Z2243⟩,⟨Z3337,(R Z7836 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R Z559 u79 79),(R Z5097 u78 78),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1498 93),Z6548,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7314,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3632⟩,⟨⟨(R u16 Z803 16),Z5531,(R u16 Z803 16),(R u16 Z803 16)⟩,⟨(R Z1763 u106 106),Z6721,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2604 113),Z7552,(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4649 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1229 88),(R Z6028 u64 64),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6914,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z3048 u124 124),Z7752,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z354,Z4854,Z354,Z354⟩,⟨Z1402,Z6374,Z1402,Z1402⟩,⟨Z2275,Z7122,Z2275,Z2275⟩,Z3417⟩,⟨⟨(R u16 Z577 16),(R Z5126 u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1553,Z6588,Z1553,Z1553⟩,⟨(R u49 Z2490 49),Z7383,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3707⟩,⟨⟨(R Z932 u84 84),Z5603,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1820,Z6758,Z1820,Z1820⟩,⟨(R u113 Z2714 113),Z7592,(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z4050 u78 78)⟩⟩,⟨⟨⟨Z163,Z4745,Z163,Z163⟩,⟨(R u93 Z1292 93),Z6082,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2138,Z6961,Z2138,Z2138⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7775 u64 64) u104 104),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4906 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u20 Z1424 20),Z6424,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2317 109),Z7183,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3508⟩,⟨⟨Z611,(R Z5152 u78 78),Z611,Z611⟩,⟨(R u93 Z1594 93),Z6634,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2521 113),(R Z7514 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3762⟩,⟨⟨(R u20 Z998 20),(R Z5688 u106 106),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1836,Z6811,Z1836,Z1836⟩,⟨Z2805,(R Z7631 u64 64),Z2805,Z2805⟩,(R Z4146 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4156 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z1009 20),Z5712,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1848,Z6829,Z1848,Z1848⟩,⟨(R u120 (R u103 Z2823 103) 120),Z7692,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z182,(R Z4755 u78 78),Z182,Z182⟩,⟨Z1311,(R Z6100 u64 64),Z1311,Z1311⟩,⟨Z2157,Z6982,Z2157,Z2157⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7784,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z459,(R (R Z4914 u78 78) u106 106),Z459,Z459⟩,⟨(R u60 (R u20 Z1431 20) 60),Z6436,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u109 Z2322 109),Z7205,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3530⟩,⟨⟨(R Z617 u80 80),(R Z5164 u78 78),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u88 Z1641 88),Z6648,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2527 49),Z7520,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3773⟩⟩,⟨⟨⟨Z35,Z4378,Z35,Z35⟩,⟨(R u88 Z1122 88),Z5956,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 Z1906 109),Z6851,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2927 113),Z7715,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z262,Z4808,Z262,Z262⟩,⟨Z1354,Z6178,Z1354,Z1354⟩,⟨Z2223,(R Z7010 u104 104),Z2223,Z2223⟩,⟨(R u120 Z3299 120),(R (R Z7816 u64 64) u104 104),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z5024,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u93 Z1485 93),Z6516,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z7275,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3591⟩,⟨⟨(R u16 (R u15 Z785 15) 16),(R Z5457 u106 106),(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨Z1733,Z6684,Z1733,Z1733⟩,⟨(R u49 Z2576 49),(R Z7539 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4552,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1173 u24 24),Z6004,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1972 u104 104),(R Z6873 u64 64),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7739,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z299 u78 78),Z4838,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1384,Z6286,Z1384,Z1384⟩,⟨Z2253,Z7085,Z2253,Z2253⟩,⟨Z3359,Z7846,Z3359,Z3359⟩⟩,⟨⟨(R Z564 u79 79),(R Z5105 u78 78),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6560,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2435,(R Z7331 u64 64),Z2435,Z2435⟩,Z3642⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5541,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1789,Z6729,Z1789,Z1789⟩,⟨(R u113 Z2615 113),Z7559,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3994⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4691,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z6052,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z2045,Z6946,Z2045,Z2045⟩,⟨(R u60 Z3056 60),(R Z7758 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 Z362 16),Z4867,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1409,Z6394,Z1409,Z1409⟩,⟨(R (R Z2292 u106 106) u124 124),Z7134,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3456⟩,⟨⟨(R u16 Z584 16),(R Z5133 u78 78),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1564 29),(R Z6606 u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),Z7491,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3718⟩,⟨⟨(R u20 Z943 20),(R Z5633 u106 106),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1825,(R Z6778 u64 64),Z1825,Z1825⟩,⟨(R u62 Z2752 62),(R Z7606 u104 104),(R u62 Z2752 62),(R u62 Z2752 62)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4165 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u20 Z1015 20) u24 24),Z5720,(R (R u20 Z1015 20) u24 24),(R (R u20 Z1015 20) u24 24)⟩,⟨Z1858,(R Z6838 u64 64),Z1858,Z1858⟩,⟨(R u120 (R u88 Z2870 88) 120),Z7698,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4759 u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1327,Z6120,Z1327,Z1327⟩,⟨Z2162,Z6986,Z2162,Z2162⟩,⟨Z3211,(R Z7795 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z475,Z4955,Z475,Z475⟩,⟨Z1445,(R Z6446 u64 64),Z1445,Z1445⟩,⟨(R u109 Z2326 109),Z7209,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3538⟩,⟨⟨(R Z696 u13 13),(R Z5178 u78 78),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u88 Z1650 88),Z6658,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2549 113),Z7524,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4518,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1133 88),Z5966,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1925,(R Z6856 u104 104),Z1925,Z1925⟩,⟨Z2946,(R Z7722 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z270,Z4817,Z270,Z270⟩,⟨Z1358,Z6208,Z1358,Z1358⟩,⟨Z2236,Z7017,Z2236,Z2236⟩,⟨Z3317,(R Z7822 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z531 15),(R Z5089 u78 78),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1489 93),Z6534,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2383 45),Z7285,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3613⟩,⟨⟨(R u16 Z789 16),(R Z5474 u106 106),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1750,(R Z6708 u64 64),Z1750,Z1750⟩,⟨(R u49 Z2587 49),(R Z7543 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4563 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1179 88),Z6012,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u103 Z2016 103),Z6887,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u60 Z3009 60),(R Z7743 u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z323 u39 39),Z4843,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1390,Z6358,Z1390,Z1390⟩,⟨(R u60 Z2258 60),Z7089,(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3376⟩,⟨⟨Z568,(R Z5110 u78 78),Z568,Z568⟩,⟨(R u29 Z1508 29),(R Z6572 u104 104),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2467,Z7357,Z2467,Z2467⟩,Z3649⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5580,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1799,Z6742,Z1799,Z1799⟩,⟨(R u60 (R u20 Z2643 20) 60),(R Z7580 u104 104),(R u60 (R u20 Z2643 20) 60),(R u60 (R u20 Z2643 20) 60)⟩,Z4008⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4737,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1254,Z6064,Z1254,Z1254⟩,⟨(R (R Z2054 u39 39) u56 56),(R Z6951 u104 104),(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨(R u60 Z3066 60),(R Z7767 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u16 Z371 16),Z4875,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1413,Z6408,Z1413,Z1413⟩,⟨(R u45 Z2298 45),(R Z7147 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3463⟩,⟨⟨Z595,(R (R Z5141 u78 78) u106 106),Z595,Z595⟩,⟨(R u29 Z1568 29),(R Z6616 u104 104),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2513 113),Z7495,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3733⟩,⟨⟨(R Z985 u84 84),(R Z5656 u106 106),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1829,Z6799,Z1829,Z1829⟩,⟨(R u120 Z2764 120),Z7618,(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4171 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1082 93),Z5742,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1865 u104 104),Z6842,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u120 Z2877 120),(R Z7705 u104 104),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4767 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1337,(R Z6140 u104 104),Z1337,Z1337⟩,⟨Z2199,(R Z6991 u64 64),Z2199,Z2199⟩,⟨Z3244,(R (R Z7802 u64 64) u104 104),Z3244,Z3244⟩⟩,⟨⟨Z483,Z4997,Z483,Z483⟩,⟨(R (R Z1464 u84 84) u124 124),Z6498,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2331 45),(R Z7249 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3559⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z5422,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6666,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2553 113),Z7529,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4531,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1138,Z5986,Z1138,Z1138⟩,⟨Z1936,(R Z6861 u104 104),Z1936,Z1936⟩,⟨(R u62 (R u60 Z2959 60) 62),Z7730,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z285,Z4826,Z285,Z285⟩,⟨Z1369,Z6226,Z1369,Z1369⟩,⟨Z2240,(R Z7026 u64 64),Z2240,Z2240⟩,⟨Z3323,(R Z7831 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z546,(R Z5093 u78 78),Z546,Z546⟩,⟨(R u93 Z1493 93),Z6542,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z7311,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,Z3617⟩,⟨⟨(R u16 Z795 16),Z5516,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R Z1760 u106 106),Z6715,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2591 49),Z7547,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4593 u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1184 88),Z6022,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6901,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z3044,Z7748,Z3044,Z3044⟩⟩,⟨⟨(R u103 Z342 103),Z4850,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1394,Z6368,Z1394,Z1394⟩,⟨(R u60 Z2262 60),(R Z7094 u64 64),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3386⟩,⟨⟨Z573,(R (R Z5120 u78 78) u106 106),Z573,Z573⟩,⟨(R u93 Z1528 93),Z6580,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7372 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3690⟩,⟨⟨Z927,Z5593,Z927,Z927⟩,⟨Z1815,Z6751,Z1815,Z1815⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7587 u64 64),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z4030⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4741,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u93 Z1281 93),Z6074,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),Z6957,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7771 u104 104),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u88 Z391 88),Z4889,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u60 Z1420 60),(R Z6418 u104 104),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2314 109),Z7174,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3501⟩,⟨⟨Z605,(R Z5148 u78 78),Z605,Z605⟩,⟨(R u93 Z1583 93),(R (R Z6628 u64 64) u104 104),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2517 113),(R Z7500 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3756⟩,⟨⟨(R u20 Z992 20),Z5666,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1833,(R Z6805 u64 64),Z1833,Z1833⟩,⟨(R Z2785 u126 126),Z7625,(R Z2785 u126 126),(R Z2785 u126 126)⟩,(R Z4134 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4326,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,Z5774,Z1114,Z1114⟩,⟨(R Z1869 u104 104),(R Z6847 u64 64),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u120 (R Z2887 u104 104) 120),(R Z7710 u104 104),(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩,⟨⟨Z244,Z4802,Z244,Z244⟩,⟨Z1346,Z6150,Z1346,Z1346⟩,⟨Z2212,Z6998,Z2212,Z2212⟩,⟨Z3260,(R (R Z7807 u64 64) u104 104),Z3260,Z3260⟩⟩,⟨⟨(R Z506 u78 78),Z5006,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u29 Z1473 29),Z6508,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7256 u64 64),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3572⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z5438,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6674,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2557 113),Z7533,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4535,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1167,Z5996,Z1167,Z1167⟩,⟨Z1949,(R Z6868 u64 64),Z1949,Z1949⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z7734,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4831 u106 106),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1380,Z6266,Z1380,Z1380⟩,⟨Z2244,Z7039,Z2244,Z2244⟩,⟨Z3339,Z7840,Z3339,Z3339⟩⟩,⟨⟨(R Z560 u79 79),(R Z5101 u78 78),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1499 93),Z6550,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2411 109),Z7315,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3633⟩,⟨⟨Z830,Z5532,Z830,Z830⟩,⟨Z1765,Z6722,Z1765,Z1765⟩,⟨(R u113 Z2605 113),Z7553,(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R Z3979 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4651 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z6032,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6918,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R Z3049 u124 124),(R Z7753 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u16 Z355 16),Z4858,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1403,Z6378,Z1403,Z1403⟩,⟨Z2277,Z7128,Z2277,Z2277⟩,Z3422⟩,⟨⟨(R u16 Z578 16),(R Z5127 u78 78),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1554 29),Z6592,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2505 49),Z7385,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3708⟩,⟨⟨(R Z933 u84 84),(R Z5610 u106 106),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1821,Z6759,Z1821,Z1821⟩,⟨(R u113 Z2720 113),(R Z7596 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z4051 u78 78)⟩⟩,⟨⟨⟨Z172,Z4746,Z172,Z172⟩,⟨(R u93 Z1293 93),Z6088,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2150,(R Z6963 u104 104),Z2150,Z2150⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7776,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4907 u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u60 Z1426 60),Z6426,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2318 109),Z7185,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3510⟩,⟨⟨(R Z612 u80 80),(R Z5156 u78 78),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1604 u79 79),Z6636,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2522,Z7515,Z2522,Z2522⟩,Z3763⟩,⟨⟨(R u20 Z999 20),Z5701,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1837,Z6812,Z1837,Z1837⟩,⟨(R u120 (R u103 Z2816 103) 120),Z7688,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩,(R Z4147 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23613 ok23613)
