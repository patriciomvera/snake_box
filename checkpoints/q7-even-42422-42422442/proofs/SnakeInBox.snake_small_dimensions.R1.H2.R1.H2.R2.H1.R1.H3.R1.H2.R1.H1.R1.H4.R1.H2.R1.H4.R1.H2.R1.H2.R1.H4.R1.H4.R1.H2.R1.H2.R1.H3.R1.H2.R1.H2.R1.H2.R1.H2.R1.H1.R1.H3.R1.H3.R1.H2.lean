import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s21878 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7527091331768779194412) (lf 155653) (lf 155653)) (node (lf 1499191) (lf 8560036925811680657422) (lf 1499191) (lf 1499191)) (lf 1827031) (lf 3391803)) (node (node (lf 1543675923) (lf 9298167918430513791028) (lf 1543675923) (lf 1543675923)) (node (lf 12953575607) (lf 747687701855387684) (lf 12953575607) (lf 12953575607)) (lf 7047028777) (lf 3309943)) (node (node (lf 125355869667493) (lf 1062934733338279944) (lf 125355869667493) (lf 125355869667493)) (node (lf 1044945627757707400) (lf 114362364067908) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 139104664576213) (lf 819749693805658128)) (node (node (lf 130304007577741) (lf 1062958374113345606) (lf 130304007577741) (lf 130304007577741)) (node (lf 48934106587207) (lf 1108019656671527000) (lf 48934106587207) (lf 48934106587207)) (lf 3260675) (lf 6641611579735509680158))) (node (node (node (lf 1237135) (lf 1117004869317263404) (lf 1237135) (lf 1237135)) (node (lf 1107989974220062870) (lf 792723704303091732) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 843843) (lf 3162439)) (node (node (lf 1252047979033116695) (lf 1117015865104793654) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1581247) (lf 882795691481956388) (lf 1581247) (lf 1581247)) (lf 15906726059) (lf 123151745310736)) (node (node (lf 12282355879) (lf 85222083723284) (lf 12282355879) (lf 12282355879)) (node (lf 130306155323533) (lf 108857557303352) (lf 130306155323533) (lf 130306155323533)) (lf 1684411689229533238) (lf 864790088797028368)) (node (node (lf 97318524510351) (lf 738665109437841416) (lf 97318524510351) (lf 97318524510351)) (lf 9076798001593970114710) (lf 3375377) (lf 9298023791147809767454))) (node (node (node (lf 1646729) (lf 1116992774823395374) (lf 1646729) (lf 1646729)) (node (lf 1548459) (lf 7305649325995941199894) (lf 1548459) (lf 1548459)) (lf 7852564517) (lf 3359063)) (node (node (lf 1302683) (lf 9298122889031309770816) (lf 1302683) (lf 1302683)) (node (lf 125358554316997) (lf 9003056033251550101540) (lf 125358554316997) (lf 125358554316997)) (lf 139104127393965) (lf 1135012667535679552)) (node (node (lf 128104447402121) (lf 96768164585510) (lf 128104447402121) (lf 128104447402121)) (node (lf 1504262754990112782) (lf 114362363347012) (lf 1504262754990112782) (lf 1504262754990112782)) (lf 9150697582724241866934) (lf 1008911876090232848)) (node (node (lf 106114751783085) (lf 1044931879700856840) (lf 106114751783085) (lf 106114751783085)) (lf 1810587) (lf 3359007) (lf 1116987276862521384))) (node (node (node (lf 13691617421) (lf 1117010367009701934) (lf 13691617421) (lf 13691617421)) (node (lf 499757) (lf 7305793441184017317910) (lf 499757) (lf 499757)) (lf 7449927751) (lf 3539297)) (node (node (lf 1843359) (lf 1117015867118059604) (lf 1843359) (lf 1843359)) (node (lf 57730333745221) (lf 891803991590617126) (lf 57730333745221) (lf 57730333745221)) (lf 24696946792) (lf 900806791724777488)) (node (node (lf 15772000427) (lf 135251742646390) (lf 15772000427) (lf 15772000427)) (node (lf 48933972254741) (lf 1107999870830952518) (lf 48933972254741) (lf 48933972254741)) (lf 2023663) (lf 136353803845648)) (node (node (lf 64325255864357) (lf 1098953083654438920) (lf 64325255864357) (lf 64325255864357)) (lf 8389369933) (lf 3391789) (lf 1117010366607048744)))) (node (node (node (node (lf 2483101701) (lf 1116992774689177644) (lf 2483101701) (lf 2483101701)) (node (lf 65424767508503) (lf 1107982274886811662) (lf 65424767508503) (lf 65424767508503)) (lf 1585320401457348696) (lf 3350935)) (node (node (lf 5704425491) (lf 8265006136212335362102) (lf 5704425491) (lf 5704425491)) (node (lf 12819292319) (lf 747687704002871332) (lf 12819292319) (lf 12819292319)) (lf 136904835899593) (lf 3219847)) (node (node (lf 30239724216359) (lf 96767426265100) (lf 30239724216359) (lf 30239724216359)) (node (lf 630859) (lf 13960085592) (lf 630859) (lf 630859)) (lf 136905641205941) (lf 963864884028997648)) (node (node (lf 8707655931444491223180) (lf 127553751547992) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 65426780905495) (lf 3482023) (lf 7527082316872943042590))) (node (node (node (lf 1630359) (lf 8265105209906579554348) (lf 1630359) (lf 1630359)) (node (lf 35737953542185) (lf 747678907909849108) (lf 35737953542185) (lf 35737953542185)) (lf 1990885) (lf 3342663)) (node (node (lf 1499287) (lf 1117002671636152384) (lf 1499287) (lf 1499287)) (node (lf 614467) (lf 1044925280483213348) (lf 614467) (lf 614467)) (lf 1941613) (lf 136350045331486)) (node (node (lf 22542605918217) (lf 96767426347030) (lf 22542605918217) (lf 22542605918217)) (node (lf 8117504253868195217548) (lf 13959364664) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 136905775538391) (lf 136351521865744)) (node (node (lf 96218744414351) (lf 8560027915313891016712) (lf 96218744414351) (lf 96218744414351)) (lf 1549287205854937160) (lf 3522833) (lf 8265060166213724373022))) (node (node (node (lf 1155085) (lf 7896071250339426730030) (lf 1155085) (lf 1155085)) (node (lf 1564827) (lf 7305658333195195957270) (lf 1564827) (lf 1564827)) (lf 15638241477) (lf 3342681)) (node (node (lf 156136825323532) (lf 8265060189303468556360) (lf 156136825323532) (lf 156136825323532)) (node (lf 12027736550504451858498) (lf 96768164036646) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 1135037413527748780) (lf 136353669611587)) (node (node (lf 792726454291169416) (lf 1062940781927301158) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15034097868) (lf 1098992671441977412) (lf 15034097868) (lf 15034097868)) (lf 16712114409) (lf 963880277192015888)) (node (node (lf 105564995961000) (lf 1044909887320424456) (lf 105564995961000) (lf 105564995961000)) (lf 1728715) (lf 3490079) (lf 8264952085320225423400))) (node (node (node (lf 2080514063) (lf 7822239241346715402292) (lf 2080514063) (lf 2080514063)) (node (lf 12953559213) (lf 891795195497594902) (lf 12953559213) (lf 12953559213)) (lf 6912794663) (lf 3211625)) (node (node (lf 319523) (lf 1135043459901522006) (lf 319523) (lf 319523)) (node (lf 12101532535098123517960) (lf 1044949473900167206) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 16443662515) (lf 136350045290512)) (node (node (lf 59926403915789) (lf 10402594872) (lf 59926403915789) (lf 59926403915789)) (node (lf 134704470319301) (lf 9076861042636729712710) (lf 134704470319301) (lf 134704470319301)) (lf 135255903944894) (lf 138555109113872)) (node (node (lf 93091568025198314593337364) (lf 1098992667683880972) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 15101305037) (lf 3408175) (lf 6715398563727063498796)))) (node (node (node (node (lf 4630618117) (lf 7822284272944942678060) (lf 4630618117) (lf 4630618117)) (node (lf 93696104730989123407855654) (lf 114358739468302) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 193520556818520) (lf 3506497)) (node (node (lf 14295670933) (lf 8265042165009354391606) (lf 14295670933) (lf 14295670933)) (node (lf 1564831) (lf 882802294994272292) (lf 1564831) (lf 1564831)) (lf 1117020816129425608) (lf 3473789)) (node (node (lf 10847144907794660253730) (lf 85221547114508) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 12249124504285601153092) (lf 134154378674292) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 139104664330421) (lf 810743593928343568)) (node (node (lf 1433647) (lf 1062977065811017832) (lf 1433647) (lf 1433647)) (lf 118211661586583) (lf 3178761) (lf 7527091324072197799966))) (node (node (node (lf 40133315338245) (lf 1135043457082949676) (lf 40133315338245) (lf 40133315338245)) (node (lf 499763) (lf 936856484565254164) (lf 499763) (lf 499763)) (lf 133056612319460) (lf 3490125)) (node (node (lf 14429708439) (lf 1117004870659440704) (lf 14429708439) (lf 14429708439)) (node (lf 97926681079912863791333380) (lf 8560181053094384680996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8389500973) (lf 954857684640038947)) (node (node (lf 57727112241161) (lf 747687708499165220) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854109071898083468) (lf 135253889826872) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16712130743) (lf 954863182198259728)) (node (node (lf 131404458745999) (lf 7231871349203642138632) (lf 131404458745999) (lf 131404458745999)) (lf 761931) (lf 3277079) (lf 1117009266424315934))) (node (node (node (lf 5167521805) (lf 7896107279136445759534) (lf 5167521805) (lf 5167521805)) (node (lf 855787295240175770) (lf 891809493309505558) (lf 855787295240175770) (lf 855787295240175770)) (lf 15906676901) (lf 3490139)) (node (node (lf 1288063580368977934) (lf 9298167929425630068808) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 126458200129735) (lf 882796790993584166) (lf 126458200129735) (lf 126458200129735)) (lf 16040943791) (lf 136354475016259)) (node (node (lf 1044931881915957384) (lf 107763951951940) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5839167571) (lf 1098986069003272260) (lf 5839167571) (lf 5839167571)) (lf 14020088513050675347516) (lf 1008918473160097808)) (node (node (lf 3691405331) (lf 936857583271591944) (lf 3691405331) (lf 3691405331)) (lf 1810525) (lf 3309861) (lf 8265006128515753967656))) (node (node (node (lf 9961448981879765196810) (lf 8265006135112823734324) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1135012671898681516) (lf 114359276339222) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 15638257831) (lf 3285391)) (node (node (lf 88253503491431971867082756) (lf 698140414741495816) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128107132035271) (lf 1044926379995103270) (lf 128107132035271) (lf 128107132035271)) (lf 1108019665060905138) (lf 819747494782369808)) (node (node (lf 11068532865973856059404) (lf 891820488761327684) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 134704470204565) (lf 130855843250264) (lf 134704470204565) (lf 134704470204565)) (lf 2040033) (lf 8264898036627138740254)) (node (node (lf 103915996881045) (lf 666610816082149390) (lf 103915996881045) (lf 103915996881045)) (lf 6510338135) (lf 3391797) (lf 9297942734051098345516)))) (node (node (node (node (lf 1171593) (lf 9298023798844391161900) (lf 1171593) (lf 1171593)) (node (lf 855784546461073558) (lf 1098992667818098702) (lf 855784546461073558) (lf 855784546461073558)) (lf 1843409) (lf 3195205)) (node (node (lf 47830836371475) (lf 8265096208204882935862) (lf 47830836371475) (lf 47830836371475)) (node (lf 1441187619047702584) (lf 1044931881579905060) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1117020816129196200) (lf 92361661374480)) (node (node (lf 11745435815) (lf 96767426281486) (lf 11745435815) (lf 11745435815)) (node (lf 130305886871749) (lf 1108015262517346412) (lf 130305886871749) (lf 130305886871749)) (lf 9150688575524852891828) (lf 963865983540641808)) (node (node (lf 11142112669538808283150) (lf 1108015258960576620) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 999917328870719638) (lf 3326217) (lf 7527136360068471586846))) (node (node (node (lf 9740205152083120300036) (lf 1116991675311751214) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 417835) (lf 1098992668220751892) (lf 417835) (lf 417835)) (lf 7047258181) (lf 3457359)) (node (node (lf 10134659209) (lf 1117009268706017344) (lf 10134659209) (lf 10134659209)) (node (lf 125908377247941) (lf 1071971071530221604) (lf 125908377247941) (lf 125908377247941)) (lf 130307900154029) (lf 963875879145439267)) (node (node (lf 57728185999369) (lf 114360216412196) (lf 57728185999369) (lf 57728185999369)) (node (lf 7449665551) (lf 936857587298123844) (lf 7449665551) (lf 7449665551)) (lf 16577880247) (lf 1135007169977434128)) (node (node (lf 8781505959783715651726) (lf 9002758780282980319240) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 12765696389844770111562) (lf 3440925) (lf 1117015863494180894))) (node (node (node (lf 1409165) (lf 1117004869451481134) (lf 1409165) (lf 1409165)) (node (lf 8389140541) (lf 891795194289520662) (lf 8389140541) (lf 8389140541)) (lf 1892455) (lf 3408225)) (node (node (lf 10671546511) (lf 1117010369022967884) (lf 10671546511) (lf 10671546511)) (node (lf 40136939708425) (lf 1044926379994841126) (lf 40136939708425) (lf 40136939708425)) (lf 202317522370664) (lf 783713199668314128)) (node (node (lf 3154468875) (lf 127555161251944) (lf 3154468875) (lf 3154468875)) (node (lf 133055269994707) (lf 1044949476047650886) (lf 133055269994707) (lf 133055269994707)) (lf 16980549869) (lf 1008922871206674448)) (node (node (lf 133053122248883) (lf 1062963870396416008) (lf 133053122248883) (lf 133053122248883)) (lf 794717) (lf 3309863) (lf 8265060171711282511912))) (node (node (node (lf 1224988445433233416) (lf 8265060178308352278580) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 4362592287) (lf 9003056025554968707094) (lf 4362592287) (lf 4362592287)) (lf 16577781959) (lf 3506545)) (node (node (lf 99517413531813) (lf 85221278416904) (lf 99517413531813) (lf 99517413531813)) (node (lf 128106595131529) (lf 13960085560) (lf 128106595131529) (lf 128106595131529)) (lf 68727329300533) (lf 1008898681950502928)) (node (node (lf 103915728511141) (lf 1062957274601717828) (lf 103915728511141) (lf 103915728511141)) (node (lf 1098995421161226388) (lf 1071984268622545000) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 138555109933248) (lf 7527046288075924013086)) (node (node (lf 1098981675319574676) (lf 936838891976294414) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 6376054815) (lf 3178809) (lf 8264952087519248678956))))) (node (node (node (node (node (lf 9518817198302440800260) (lf 7822239236948668891180) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 31339772796967) (lf 96766553161742) (lf 31339772796967) (lf 31339772796967)) (lf 14967038111) (lf 3440955)) (node (node (lf 10109185075051545919507) (lf 7379562420672666271798) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 12953575599) (lf 7231871364596804927524) (lf 12953575599) (lf 12953575599)) (lf 13282128667113555558440) (lf 3342711)) (node (node (lf 125356406538405) (lf 1071941932593037320) (lf 125356406538405) (lf 125356406538405)) (node (lf 1044949476249747592) (lf 114362498285638) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 139104664576181) (lf 864785690750451728)) (node (node (lf 130303739076749) (lf 13959913560) (lf 130303739076749) (lf 130303739076749)) (node (lf 65426915254343) (lf 9076861061328427384936) (lf 65426915254343) (lf 65426915254343)) (lf 3285391) (lf 8264925058224903012382))) (node (node (node (lf 1368207) (lf 8265096202707324796972) (lf 1368207) (lf 1368207)) (node (lf 35737953558581) (lf 936838892378947604) (lf 35737953558581) (lf 35737953558581)) (lf 106994141370981130044981282) (lf 3211591)) (node (node (lf 1302679) (lf 9298167919530025418806) (lf 1302679) (lf 1302679)) (node (lf 1581233) (lf 891802890870915108) (lf 1581233) (lf 1581233)) (lf 16040943819) (lf 16643547152)) (node (node (lf 1035927981531660455) (lf 1062934734143586324) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 130306960629957) (lf 1044943972181000248) (lf 130306960629957) (lf 130306960629957)) (lf 13798700558169410289718) (lf 954862082686615568)) (node (node (lf 131403519221927) (lf 7231862342004387381256) (lf 131403519221927) (lf 131403519221927)) (lf 53332287348821) (lf 3408145) (lf 7896107270340352737310))) (node (node (node (lf 13490266249) (lf 9297978763947629002798) (lf 13490266249) (lf 13490266249)) (node (lf 1548443) (lf 936838892513165334) (lf 1548443) (lf 1548443)) (lf 6778560549) (lf 3178841)) (node (node (lf 4093812749) (lf 1117015865775882304) (lf 4093812749) (lf 4093812749)) (node (lf 1630279) (lf 9076861023945032040484) (lf 1630279) (lf 1630279)) (lf 1135037413930598604) (lf 136352864206915)) (node (node (lf 128104984289445) (lf 91269867438118) (lf 128104984289445) (lf 128104984289445)) (node (lf 1504262754990080014) (lf 1044949475913433156) (lf 1504262754990080014) (lf 1504262754990080014)) (lf 16712130805) (lf 136352327270416)) (node (node (lf 106114751783081) (lf 882780298319167496) (lf 106114751783081) (lf 106114751783081)) (lf 1827027) (lf 3408159) (lf 8264925063722461151272))) (node (node (node (lf 1171471) (lf 1117015864567922734) (lf 1171471) (lf 1171471)) (node (lf 8389107757) (lf 882787996242837526) (lf 8389107757) (lf 8389107757)) (lf 7449927719) (lf 3309923)) (node (node (lf 1843393) (lf 9298167936022699835476) (lf 1843393) (lf 1843393)) (node (lf 48933166948361) (lf 8560181054193896308774) (lf 48933166948361) (lf 48933166948361)) (lf 7986913395) (lf 918821190502694928)) (node (node (lf 15772016811) (lf 107762541953080) (lf 15772016811) (lf 15772016811)) (node (lf 64327403610133) (lf 1044943972181147718) (lf 64327403610133) (lf 64327403610133)) (lf 2023615) (lf 1135024762163740688)) (node (node (lf 64325255864341) (lf 9076861008551869251592) (lf 64325255864341) (lf 64325255864341)) (lf 761933) (lf 3457325) (lf 1117015864165269544)))) (node (node (node (node (lf 4630585349) (lf 9297978762848117375020) (lf 4630585349) (lf 4630585349)) (node (lf 30239992635415) (lf 114358739206158) (lf 30239992635415) (lf 30239992635415)) (lf 1585320401457348696) (lf 3375425)) (node (node (lf 3556941829) (lf 1116998272918487094) (lf 3556941829) (lf 3556941829)) (node (lf 1564855) (lf 8560036937906308562980) (lf 1564855) (lf 1564855)) (lf 136904835899561) (lf 3375485)) (node (node (lf 56628540203047) (lf 96766419492876) (lf 56628540203047) (lf 56628540203047)) (node (lf 15772262603) (lf 127557308907624) (lf 15772262603) (lf 15772262603)) (lf 136905641074869) (lf 1008900880973791248)) (node (node (lf 8707709976289488486540) (lf 129752774836312) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 103367511432038939215151174) (lf 3514795) (lf 8264952079822667284510))) (node (node (node (lf 1630375) (lf 1117010366875484204) (lf 1630375) (lf 1630375)) (node (lf 1405154423445291048) (lf 8560036929110215540756) (lf 1405154423445291048) (lf 1405154423445291048)) (lf 1925351) (lf 3457353)) (node (node (lf 1761431) (lf 9298059838636526469184) (lf 1761431) (lf 1761431)) (node (lf 680003) (lf 1098968476816965668) (lf 680003) (lf 680003)) (lf 8389501035) (lf 136350045593630)) (node (node (lf 57727112241189) (lf 85222217941014) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707800064226900869260) (lf 127557308317752) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 136905775538359) (lf 1135006070465789968)) (node (node (lf 131403384971431) (lf 9002749773083725561864) (lf 131403384971431) (lf 131403384971431)) (lf 1549291054346977352) (lf 3424531) (lf 1117004868377739294))) (node (node (node (lf 1140957195) (lf 8265006131814288850990) (lf 1140957195) (lf 1140957195)) (node (lf 1466539) (lf 936839992024809494) (lf 1466539) (lf 1466539)) (lf 15638241445) (lf 3359067)) (node (node (lf 156136825651220) (lf 7896161336625625464904) (lf 156136825651220) (lf 156136825651220)) (node (lf 127008023060679) (lf 1044931881714122790) (lf 127008023060679) (lf 127008023060679)) (lf 1957999) (lf 1008923970718318659)) (node (node (lf 1044931881915957412) (lf 1071947981182058534) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15034097864) (lf 1107999870696734788) (lf 15034097864) (lf 15034097864)) (lf 136905708437736) (lf 1008916274136809488)) (node (node (lf 105564995944616) (lf 1098953083654176776) (lf 105564995944616) (lf 105564995944616)) (lf 1728667) (lf 3178789) (lf 7379517376979811090472))) (node (node (node (lf 3154255887) (lf 7896026217641687826484) (lf 3154255887) (lf 3154255887)) (node (lf 12685058221) (lf 8560181045397803286550) (lf 12685058221) (lf 12685058221)) (lf 16040927463) (lf 3260777)) (node (node (lf 352291) (lf 1135043460572610656) (lf 352291) (lf 352291)) (node (lf 114912455614661) (lf 1062963872409681958) (lf 114912455614661) (lf 114912455614661)) (lf 16577880275) (lf 1134993975837704208)) (node (node (lf 11068316684945203691532) (lf 127553751547960) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 117112149942421) (lf 9076897071433748742214) (lf 117112149942421) (lf 117112149942421)) (lf 2072825) (lf 6420223629252828135454)) (node (node (lf 99517816152213) (lf 9076861010750892507148) (lf 99517816152213) (lf 99517816152213)) (lf 14832804045) (lf 3457327) (lf 7084333445201925619756)))) (node (node (node (node (lf 2483200005) (lf 7896071249239915102252) (lf 2483200005) (lf 2483200005)) (node (lf 135801968418983) (lf 1044949472289554446) (lf 135801968418983) (lf 135801968418983)) (lf 193520556802136) (lf 3522881)) (node (node (lf 14228553877) (lf 7896125297933001785398) (lf 14228553877) (lf 14228553877)) (node (lf 1581121) (lf 891809494249029668) (lf 1581121) (lf 1581121)) (lf 1117020816129425576) (lf 3506557)) (node (node (lf 10847144912192706764834) (lf 1062934733606715404) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 12249052438445024641036) (lf 135253890302070) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 134705544077493) (lf 819750793317302288)) (node (node (lf 25841409253391) (lf 1071986464089030764) (lf 25841409253391) (lf 25841409253391)) (lf 135804653068487) (lf 3211529) (lf 7896026205547059920926))) (node (node (node (lf 40134926016521) (lf 6715425586424339398702) (lf 40134926016521) (lf 40134926016521)) (node (lf 499755) (lf 891794095985967124) (lf 499755) (lf 499755)) (lf 1876069) (lf 3539277)) (node (node (lf 118209782210711) (lf 9298077853035035983936) (lf 118209782210711) (lf 118209782210711)) (node (lf 97926681115941660810297348) (lf 114360215863332) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7315497005) (lf 1008905279020367907)) (node (node (lf 31338833158153) (lf 96768030367780) (lf 31338833158153) (lf 31338833158153)) (node (lf 7449698375) (lf 135247849783352) (lf 7449698375) (lf 7449698375)) (lf 136905775440055) (lf 963870381587218448)) (node (node (lf 7010555477762724118670) (lf 936839991085285384) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1007709) (lf 3326231) (lf 8265105202209998159902))) (node (node (node (lf 42334217707533) (lf 8265042160611307880494) (lf 42334217707533) (lf 42334217707533)) (node (lf 4362575925) (lf 114361021677590) (lf 4362575925) (lf 4362575925)) (lf 16443547845) (lf 3539291)) (node (node (lf 1288081172555022350) (lf 1135043458961997896) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1646665) (lf 891803990382542886) (lf 1646665) (lf 1646665)) (lf 16040911023) (lf 1135030259721961539)) (node (node (lf 1044931881915941000) (lf 108863463579718) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 14430150867) (lf 1107993268392230980) (lf 14430150867) (lf 14430150867)) (lf 14020088513050675216444) (lf 136353132675088)) (node (node (lf 12282405043) (lf 9002902895471056437256) (lf 12282405043) (lf 12282405043)) (lf 6510321749) (lf 3162407) (lf 1116998271978962984))) (node (node (node (lf 11745353871) (lf 1116998272784269364) (lf 11745353871) (lf 11745353871)) (node (lf 1564735) (lf 1044949472826425366) (lf 1564735) (lf 1564735)) (lf 16577847527) (lf 3408241)) (node (node (lf 88255274378863047984037892) (lf 738675560167014408) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912455614601) (lf 9003056034351061729318) (lf 114912455614601) (lf 114912455614601)) (lf 2007157) (lf 864783491727163408)) (node (node (lf 11068532865973856010252) (lf 891820486613844036) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1098999269653364932) (lf 134154378182744) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2040001) (lf 1116985077168144414)) (node (node (lf 134702322458773) (lf 8559955861018387841038) (lf 134702322458773) (lf 134702322458773)) (lf 794719) (lf 3424565) (lf 6715425585324827770924)))) (node (node (node (node (lf 1237129) (lf 8265042159511796252716) (lf 1237129) (lf 1237129)) (node (lf 1107989974220161190) (lf 9076861011850404134926) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 843877) (lf 3260741)) (node (node (lf 47832447049751) (lf 1117009268034928694) (lf 47832447049751) (lf 47832447049751)) (node (lf 175926223028284) (lf 1071953479344177188) (lf 175926223028284) (lf 175926223028284)) (lf 1117020815994978472) (lf 105557613084688)) (node (node (lf 127005338443943) (lf 85221681070094) (lf 127005338443943) (lf 127005338443943)) (node (lf 112713566560397) (lf 891820483057057848) (lf 112713566560397) (lf 112713566560397)) (lf 2023543) (lf 136351119163408)) (node (node (lf 11142328842320922066958) (lf 792711608869699592) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 1108007568553951382) (lf 3178765) (lf 7896071241543333707806))) (node (node (node (lf 1188989886728839172) (lf 9297969756748374245422) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 11585104751533025017898) (lf 1044916484390453268) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 7047258149) (lf 3490127)) (node (node (lf 1237129) (lf 9298113881832055013440) (lf 1237129) (lf 1237129)) (node (lf 1026937276964864197) (lf 1098992669294493732) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 139104127590605) (lf 963875879145463872)) (node (node (lf 97318121824421) (lf 1044925283906158628) (lf 97318121824421) (lf 97318121824421)) (node (lf 1504262754990112838) (lf 891820484265033796) (lf 1504262754990112838) (lf 1504262754990112838)) (lf 16577781975) (lf 918839882200645648)) (node (node (lf 8781505959783715618958) (lf 96766150508552) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1827037) (lf 3473693) (lf 9298167906335885885470))) (node (node (node (lf 1671309) (lf 8265096203806836424750) (lf 1671309) (lf 1671309)) (node (lf 4094074925) (lf 114359276077078) (lf 4094074925) (lf 4094074925)) (lf 7449944167) (lf 3473761)) (node (node (lf 12819095695) (lf 1117015866581188684) (lf 12819095695) (lf 12819095695)) (node (lf 57730333745223) (lf 1098969576328593446) (lf 57730333745223) (lf 57730333745223)) (lf 202317522370664) (lf 810734797835190288)) (node (node (lf 7181033515) (lf 129754184507500) (lf 7181033515) (lf 7181033515)) (node (lf 1744981) (lf 1062963874557165638) (lf 1744981) (lf 1744981)) (lf 16980549821) (lf 136353669611536)) (node (node (lf 1482805) (lf 1071971069651173384) (lf 1482805) (lf 1482805)) (lf 6241820749) (lf 3326247) (lf 8265096200508301541416))) (node (node (node (lf 149534722342924) (lf 8265096207105371308084) (lf 149534722342924) (lf 149534722342924)) (node (lf 4228309039) (lf 9076861016248450646038) (lf 4228309039) (lf 4228309039)) (lf 16577781927) (lf 3539313)) (node (node (lf 125905692598437) (lf 891797947497889800) (lf 125905692598437) (lf 125905692598437)) (node (lf 128107132035209) (lf 11811881016) (lf 128107132035209) (lf 128107132035209)) (lf 68727329169461) (lf 136350716461072)) (node (node (lf 97318390243469) (lf 114362497851462) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002017000365523092) (lf 1099008065410072684) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162371) (lf 8264916051025648255006)) (node (node (lf 1098977826827436180) (lf 792724803412082702) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 778271) (lf 3211577) (lf 1116991675177533484))))) (node (node (node (node (node (lf 872488965) (lf 7896026213243641315372) (lf 872488965) (lf 872488965)) (node (lf 31339772698647) (lf 114361021612046) (lf 31339772698647) (lf 31339772698647)) (lf 1826975) (lf 3473723)) (node (node (lf 1220629) (lf 7527136373262611120182) (lf 1220629) (lf 1220629)) (node (lf 1581247) (lf 7305658340891777351716) (lf 1581247) (lf 1581247)) (lf 136904835915977) (lf 3449251)) (node (node (lf 125356406571173) (lf 698140415009931276) (lf 125356406571173) (lf 125356406571173)) (node (lf 1044949476249731208) (lf 108863463030854) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 134706483601589) (lf 918828887084204048)) (node (node (lf 6936768500368374268044) (lf 127557308735592) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48934106488855) (lf 9076870070726705397868) (lf 48934106488855) (lf 48934106488855)) (lf 3293443) (lf 1116988375703076894))) (node (node (node (lf 1630351) (lf 1117009267363840044) (lf 1630351) (lf 1630351)) (node (lf 31339772813353) (lf 8560027921910960783380) (lf 31339772813353) (lf 31339772813353)) (lf 1892581) (lf 3260743)) (node (node (lf 12282224791) (lf 1135043457754038326) (lf 12282224791) (lf 12282224791)) (node (lf 565315) (lf 114360215601188) (lf 565315) (lf 565315)) (lf 16040943787) (lf 138546787147792)) (node (node (lf 1384489) (lf 738675561106538518) (lf 1384489) (lf 1384489)) (node (lf 130305886822541) (lf 1098987168514752568) (lf 130305886822541) (lf 130305886822541)) (lf 13798700558169410289718) (lf 963869282075574288)) (node (node (lf 105015240155279) (lf 936838891573641224) (lf 105015240155279) (lf 105015240155279)) (lf 53332287348809) (lf 3457297) (lf 8265042151815214858270))) (node (node (node (lf 13490266249) (lf 7527136368864564609070) (lf 13490266249) (lf 13490266249)) (node (lf 1564851) (lf 8560027923010472411158) (lf 1564851) (lf 1564851)) (lf 15906709733) (lf 3211609)) (node (node (lf 6241296397) (lf 9298167925027583557696) (lf 6241296397) (lf 6241296397)) (node (lf 5839069255) (lf 96768163774502) (lf 5839069255) (lf 5839069255)) (lf 1135037413930598572) (lf 136353132675139)) (node (node (lf 128104447385737) (lf 891803996086911014) (lf 128104447385737) (lf 128104447385737)) (node (lf 12322920488879004368910) (lf 1062963874422947908) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 136905775554793) (lf 1135012667535654928)) (node (node (lf 106114751766697) (lf 114358336552968) (lf 106114751766697) (lf 106114751766697)) (lf 1827019) (lf 3440927) (lf 1116988376374165544))) (node (node (node (lf 17043571204107) (lf 9298167915131978907694) (lf 17043571204107) (lf 17043571204107)) (node (lf 1024061) (lf 9076680872263355498518) (lf 1024061) (lf 1024061)) (lf 7986798663) (lf 3342691)) (node (node (lf 15033958558) (lf 1117015867252277334) (lf 15033958558) (lf 15033958558)) (node (lf 57729259970569) (lf 9002902911963730853926) (lf 57729259970569) (lf 57729259970569)) (lf 16577896691) (lf 954849988058529808)) (node (node (lf 128654538801323) (lf 108862053597240) (lf 128654538801323) (lf 128654538801323)) (node (lf 64327135043605) (lf 1098987168514900038) (lf 64327135043605) (lf 64327135043605)) (lf 1958111) (lf 136354475016208)) (node (node (lf 64324987297813) (lf 936838891842076684) (lf 64324987297813) (lf 64324987297813)) (lf 1024093) (lf 3506477) (lf 9298167911833444024360)))) (node (node (node (node (lf 1409392645) (lf 7379562415175108132908) (lf 1409392645) (lf 1409392645)) (node (lf 65424633159703) (lf 936856484162600974) (lf 65424633159703) (lf 65424633159703)) (lf 1585320401457348696) (lf 3408193)) (node (node (lf 5704687637) (lf 9298023804341949300790) (lf 5704687637) (lf 5704687637)) (node (lf 12819226783) (lf 9002758795676143108132) (lf 12819226783) (lf 12819226783)) (lf 128108474212521) (lf 3391869)) (node (node (lf 10846928735012546469922) (lf 85221546852364) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 15705145547) (lf 129756332163180) (lf 15705145547) (lf 15705145547)) (lf 139104664461525) (lf 136350984929296)) (node (node (lf 8707709974640019669132) (lf 130852286480472) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 103366625961301253300994070) (lf 3547567) (lf 1116991674238009374))) (node (node (node (lf 891803995751956616) (lf 1117015864433705004) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 1405158271937331240) (lf 114361021661204) (lf 1405158271937331240) (lf 1405158271937331240)) (lf 1990887) (lf 3375437)) (node (node (lf 14429905047) (lf 7896125303430559924288) (lf 14429905047) (lf 14429905047)) (node (lf 1613893) (lf 936856485638996004) (lf 1613893) (lf 1613893)) (lf 8389501029) (lf 1134993975838007326)) (node (node (lf 31338833174537) (lf 1062934734277804054) (lf 31338833174537) (lf 31338833174537)) (node (lf 8707854109071898132620) (lf 129756331606072) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16712130791) (lf 864791188308672528)) (node (node (lf 131403384971407) (lf 792724803009429512) (lf 131403384971407) (lf 131403384971407)) (lf 1549291054346960968) (lf 3277077) (lf 9298077834343338311710))) (node (node (node (lf 1140957189) (lf 1116998272381616174) (lf 1140957189) (lf 1140957189)) (node (lf 1466523) (lf 747680007421476886) (lf 1466523) (lf 1466523)) (lf 16443613413) (lf 3391835)) (node (node (lf 156136825651212) (lf 8265096218100487585864) (lf 156136825651212) (lf 156136825651212)) (node (lf 14430052551) (lf 1071953479478394918) (lf 14430052551) (lf 14430052551)) (lf 7449927727) (lf 136353803845699)) (node (node (lf 8560081976655523119240) (lf 11812429880) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 123159329734856) (lf 1044942872669519940) (lf 123159329734856) (lf 123159329734856)) (lf 1024123) (lf 136352864206864)) (node (node (lf 1466419) (lf 936856483759947784) (lf 1466419) (lf 1466419)) (lf 1663131) (lf 3195173) (lf 8264961092519480180776))) (node (node (node (lf 2080497675) (lf 8264961099116549947444) (lf 2080497675) (lf 2080497675)) (node (lf 16980091061) (lf 8707754997987748134934) (lf 16980091061) (lf 16980091061)) (lf 16577798375) (lf 3309929)) (node (node (lf 417827) (lf 129752774959212) (lf 417827) (lf 417827)) (node (lf 128106595147973) (lf 1098992669428711462) (lf 128106595147973) (lf 128106595147973)) (lf 16577880243) (lf 783718697226534928)) (node (node (lf 11068532865973856059428) (lf 129752774836280) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 134705007206597) (lf 127557308317784) (lf 134705007206597) (lf 134705007206597)) (lf 2072801) (lf 6641584558137745408030)) (node (node (lf 134702322573477) (lf 7305577264003856629774) (lf 134702322573477) (lf 134702322573477)) (lf 16980353237) (lf 3506479) (lf 8264925065921484406828)))) (node (node (node (node (lf 4630683653) (lf 8265006130714777223212) (lf 4630683653) (lf 4630683653)) (node (lf 135802505322663) (lf 1062963870799069198) (lf 135802505322663) (lf 135802505322663)) (lf 15101321425) (lf 3547567)) (node (node (lf 1237015) (lf 8265060179407863906358) (lf 1237015) (lf 1237015)) (node (lf 1441187619047702584) (lf 114361021792292) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1049465172316979368) (lf 3539325)) (node (node (lf 10847144912193109418018) (lf 738675560569667598) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12249124504285601153036) (lf 130853695766616) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 9298276040563618513108) (lf 864786790262095888)) (node (node (lf 34637770711055) (lf 1099008061853302892) (lf 34637770711055) (lf 34637770711055)) (lf 135804116066455) (lf 3260681) (lf 8264961087021922041886))) (node (node (node (lf 1188972292932182020) (lf 7084360467899201519662) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 516139) (lf 8560181044298291658772) (lf 516139) (lf 516139)) (lf 7315726437) (lf 3359055)) (node (node (lf 14429905047) (lf 7896161332227578953792) (lf 14429905047) (lf 14429905047)) (node (lf 117111747322053) (lf 1044949473765949476) (lf 117111747322053) (lf 117111747322053)) (lf 139104127639757) (lf 1008905279020490804)) (node (node (lf 57728185999397) (lf 90170355810340) (lf 57728185999397) (lf 57728185999397)) (node (lf 5033746447) (lf 1099005860212703288) (lf 5033746447) (lf 5033746447)) (lf 136905775308983) (lf 1008906378532012048)) (node (node (lf 8781505959783715651750) (lf 747672310840082440) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 778315) (lf 3375389) (lf 1117010365935960094))) (node (node (node (lf 5167751181) (lf 1117002670428192814) (lf 5167751181) (lf 5167751181)) (node (lf 4362575917) (lf 96767090294806) (lf 4362575917) (lf 4362575917)) (lf 16443547813) (lf 3318163)) (node (node (lf 1288081174635470870) (lf 8265096220299510841420) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 48933166964805) (lf 114360349818918) (lf 48933166964805) (lf 48933166964805)) (lf 131407344877742) (lf 756691601501437968)) (node (node (lf 1400875) (lf 13960085659) (lf 1400875) (lf 1400875)) (node (lf 16309199059) (lf 9076861041537218084932) (lf 16309199059) (lf 16309199059)) (lf 14020088513050138345532) (lf 1135019264605519888)) (node (node (lf 16308936883) (lf 114358336815112) (lf 16308936883) (lf 16308936883)) (lf 6510321741) (lf 3211559) (lf 9298023796645367906344))) (node (node (node (lf 11678236815) (lf 9298023803242437673012) (lf 11678236815) (lf 11678236815)) (node (lf 4362592311) (lf 1107999867609726998) (lf 4362592311) (lf 4362592311)) (lf 16040911047) (lf 3457393)) (node (node (lf 88255274414891845003001860) (lf 747682759421771784) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107132035269) (lf 9076861025044543668262) (lf 128107132035269) (lf 128107132035269)) (lf 68727329415253) (lf 900812289282998288)) (node (node (lf 97318390292645) (lf 107762542116932) (lf 97318390292645) (lf 97318390292645)) (node (lf 990909030104334484) (lf 135253889826904) (lf 990909030104334484) (lf 990909030104334484)) (lf 1843393) (lf 6641602572536254922782)) (node (node (lf 846776247694688404) (lf 792716007318929422) (lf 846776247694688404) (lf 846776247694688404)) (lf 6510338079) (lf 3359031) (lf 7084360466799689891884)))) (node (node (node (node (lf 1368201) (lf 1117002670293975084) (lf 1368201) (lf 1368201)) (node (lf 1107989974220161174) (lf 7305586274501646270484) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 827459) (lf 3293509)) (node (node (lf 1252047977422446610) (lf 8265105215404137693238) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 175926223028280) (lf 1098975077108449316) (lf 175926223028280) (lf 175926223028280)) (lf 16040960235) (lf 109955994902544)) (node (node (lf 12282306727) (lf 114359612325902) (lf 12282306727) (lf 12282306727)) (node (lf 130306155323589) (lf 114362363183160) (lf 130306155323589) (lf 130306155323589)) (lf 65427854778423) (lf 1135002771930857488)) (node (node (lf 11142328850567594852366) (lf 6125057697579801018376) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1108003719927611542) (lf 3195149) (lf 8265006123018195828766))) (node (node (node (lf 1188989886728896521) (lf 7896026214343152943150) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1564861) (lf 9076861015148939018260) (lf 1564861) (lf 1564861)) (lf 7315693605) (lf 3539279)) (node (node (lf 1220745) (lf 8265105220901695832128) (lf 1220745) (lf 1220745)) (node (lf 125358017413317) (lf 1107999868549251108) (lf 125358017413317) (lf 125358017413317)) (lf 139104127590573) (lf 1008911876090257472)) (node (node (lf 128104447402149) (lf 1062939682415673380) (lf 128104447402149) (lf 128104447402149)) (node (lf 1504253957554880526) (lf 9002902928456405270596) (lf 1504253957554880526) (lf 1504253957554880526)) (lf 16577781943) (lf 954868679756480528)) (node (node (lf 8781505959233624260750) (lf 114361021562888) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1810643) (lf 3490077) (lf 1135043456143425566))) (node (node (node (lf 13691617421) (lf 1117009267498057774) (lf 13691617421) (lf 13691617421)) (node (lf 499765) (lf 82469278122006) (lf 499765) (lf 499765)) (lf 7047274567) (lf 3490145)) (node (node (lf 8191210140077751713934) (lf 9298167931624653324364) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 48933166964745) (lf 936856485773213734) (lf 48933166964745) (lf 48933166964745)) (lf 24696963180) (lf 819741997224149008)) (node (node (lf 90068884478223274941366282) (lf 130853696135278) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 46734814781461) (lf 1071971073811923014) (lf 46734814781461) (lf 46734814781461)) (lf 16980484285) (lf 1135023662652096528)) (node (node (lf 29140480991253) (lf 1098992667415445512) (lf 29140480991253) (lf 29140480991253)) (lf 8389369941) (lf 3309867) (lf 1117009267095404584))) (node (node (node (lf 149534722342920) (lf 8265105214304626065460) (lf 149534722342920) (lf 149534722342920)) (node (lf 4228309023) (lf 9076897045045469675542) (lf 4228309023) (lf 4228309023)) (lf 1908841) (lf 3195253)) (node (node (lf 125906229469349) (lf 114359612276744) (lf 125906229469349) (lf 125906229469349)) (node (lf 1044949476249747652) (lf 127555160834104) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 13724904574675183108148) (lf 1134999473395925008)) (node (node (lf 130304007577765) (lf 108862053744710) (lf 130304007577765) (lf 130304007577765)) (node (lf 1098999269653250196) (lf 1108015264664830060) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3195139) (lf 1116987276191432734)) (node (node (lf 9002857884217955877012) (lf 936839991487938574) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 15101321431) (lf 3277113) (lf 9297969755648862617644))))) (node (node (node (node (node (lf 1409359877) (lf 8264961094718503436332) (lf 1409359877) (lf 1409359877)) (node (lf 65424767508519) (lf 1044931880103510030) (lf 65424767508519) (lf 65424767508519)) (lf 1843297) (lf 3506491)) (node (node (lf 3556941843) (lf 7896071254737473241142) (lf 3556941843) (lf 3556941843)) (node (lf 12819292335) (lf 936839992964333604) (lf 12819292335) (lf 12819292335)) (lf 128108608430249) (lf 3187075)) (node (node (lf 1368103) (lf 738675560435449868) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 1107994371796418630) (lf 1663051) (lf 1663051)) (lf 139104933028021) (lf 954857684640038928)) (node (node (lf 8707709976289488486564) (lf 129756331991148) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 65426915254295) (lf 9076897092324469669996) (lf 65426915254295) (lf 65426915254295)) (lf 3326211) (lf 9297942726354516951070))) (node (node (node (lf 1368215) (lf 9298113870836938735660) (lf 1368215) (lf 1368215)) (node (lf 35737953558569) (lf 7305658332095684329492) (lf 35737953558569) (lf 35737953558569)) (lf 1925349) (lf 3293511)) (node (node (lf 14429708439) (lf 8265042170506912530496) (lf 14429708439) (lf 14429708439)) (node (lf 581699) (lf 90165859516452) (lf 581699) (lf 581699)) (lf 1071986469458493610) (lf 1008893184392585246)) (node (node (lf 31338833174565) (lf 747682760361295894) (lf 31338833174565) (lf 31338833174565)) (node (lf 8707854109071898132676) (lf 1107994367903711288) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16712130803) (lf 1008905279020367888)) (node (node (lf 131403519221903) (lf 738665111585325064) (lf 131403519221903) (lf 131403519221903)) (lf 53332287332425) (lf 3490065) (lf 1117002669354450974))) (node (node (node (lf 1006739467) (lf 7822284274044454305838) (lf 1006739467) (lf 1006739467)) (node (lf 1564843) (lf 792724803948953622) (lf 1564843) (lf 1564843)) (lf 16443580645) (lf 3277145)) (node (node (lf 156134677839884) (lf 1135043458425126976) (lf 156134677839884) (lf 156134677839884)) (node (lf 6912925767) (lf 114361021808678) (lf 6912925767) (lf 6912925767)) (lf 1135037413930401964) (lf 1008922871206674499)) (node (node (lf 128104984289417) (lf 1044926383417786406) (lf 128104984289417) (lf 128104984289417)) (node (lf 123709085556937) (lf 1071971073677705284) (lf 123709085556937) (lf 123709085556937)) (lf 16712130793) (lf 918844280247222288)) (node (node (lf 105564995961004) (lf 74772696727560) (lf 105564995961004) (lf 105564995961004)) (lf 1826971) (lf 3473695) (lf 7822230227550390878248))) (node (node (node (lf 25840603766799) (lf 1135043457217167406) (lf 25840603766799) (lf 25840603766799)) (node (lf 12953559221) (lf 936857584211116054) (lf 12953559221) (lf 12953559221)) (lf 7986798631) (lf 3178857)) (node (node (lf 303139) (lf 9298167937122211463254) (lf 303139) (lf 303139)) (node (lf 57730333745161) (lf 114360350081062) (lf 57730333745161) (lf 57730333745161)) (lf 16443662547) (lf 963857187447488528)) (node (node (lf 1417261) (lf 13959913528) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400632900) (lf 9003056051943247773766) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1958079) (lf 1135030259721961488)) (node (node (lf 93091568025198314593337380) (lf 114361021595660) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 15101305045) (lf 3359023) (lf 6641611587432091074604)))) (node (node (node (node (lf 2483134469) (lf 7527136367765052981292) (lf 2483134469) (lf 2483134469)) (node (lf 93694038668630720082395158) (lf 936857583674245134) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 193520556818524) (lf 3473729)) (node (node (lf 10182981059645083369476) (lf 7896107283534492270646) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564847) (lf 96768029556772) (lf 1564847) (lf 1564847)) (lf 136904835670185) (lf 3416479)) (node (node (lf 88859811120685952419553314) (lf 114359612309516) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1679437) (lf 130855843790958) (lf 1679437) (lf 1679437)) (lf 139104664461493) (lf 1135001672419213328)) (node (node (lf 8707709976289488437388) (lf 135250333057112) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 135804116164807) (lf 3383707) (lf 7379517371482252951582))) (node (node (node (lf 1122313) (lf 9298167914032467279916) (lf 1122313) (lf 1122313)) (node (lf 516157) (lf 891794094777892884) (lf 516157) (lf 516157)) (lf 1990891) (lf 3457357)) (node (node (lf 12282224791) (lf 8265060184905422045248) (lf 12282224791) (lf 12282224791)) (node (lf 46734412161093) (lf 936857585150640164) (lf 46734412161093) (lf 46734412161093)) (lf 8389501005) (lf 819747494782369827)) (node (node (lf 57728185999399) (lf 1071941933532561430) (lf 57728185999399) (lf 57728185999399)) (node (lf 8707854107422429315212) (lf 134154378182712) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16712130775) (lf 900819985864507408)) (node (node (lf 131403384938639) (lf 747672308692598792) (lf 131403384938639) (lf 131403384938639)) (lf 778333) (lf 3162391) (lf 8265096195010743402526))) (node (node (node (lf 3020038157) (lf 9298023799943902789678) (lf 3020038157) (lf 3020038157)) (node (lf 1400987) (lf 96767090032662) (lf 1400987) (lf 1400987)) (lf 15906676933) (lf 3473755)) (node (node (lf 1302559) (lf 1117015866312753224) (lf 1302559) (lf 1302559)) (node (lf 15503909063) (lf 1107982276497424422) (lf 15503909063) (lf 15503909063)) (lf 909359) (lf 1135024762163740739)) (node (node (lf 1044928033423917192) (lf 11812167736) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1728595) (lf 1071964470836396100) (lf 1728595) (lf 1728595)) (lf 2072701) (lf 963882476215304208)) (node (node (lf 3691421747) (lf 9002893888271801679880) (lf 3691421747) (lf 3691421747)) (lf 999920077649821850) (lf 3260709) (lf 1116992774420742184))) (node (node (node (lf 3154370575) (lf 7896071253637961613364) (lf 3154370575) (lf 3154370575)) (node (lf 16980091053) (lf 9002902903167637831702) (lf 16980091053) (lf 16980091053)) (lf 15638257863) (lf 3342697)) (node (node (lf 1351717) (lf 698136016694919176) (lf 1351717) (lf 1351717)) (node (lf 110514274869385) (lf 1107999868683468838) (lf 110514274869385) (lf 110514274869385)) (lf 16309182643) (lf 810740295393411088)) (node (node (lf 11068532857727317475340) (lf 130852286480440) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121510330671253) (lf 129756331606104) (lf 121510330671253) (lf 121510330671253)) (lf 2072769) (lf 6715371534432717832222)) (node (node (lf 134702322573461) (lf 936830095883141134) (lf 134702322573461) (lf 134702322573461)) (lf 16980353229) (lf 3522863) (lf 1116988376642601004)))) (node (node (node (node (lf 4630814725) (lf 1116998272247398444) (lf 4630814725) (lf 4630814725)) (node (lf 135801968320663) (lf 1071971070053826574) (lf 135801968320663) (lf 135801968320663)) (lf 1843423) (lf 3178821)) (node (node (lf 30238650327059) (lf 1117004869988352054) (lf 30238650327059) (lf 30238650327059)) (node (lf 1441187619047702584) (lf 96768029818916) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 9150634525732254580904) (lf 3383707)) (node (node (lf 100617059377319) (lf 747682759824424974) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912724082885) (lf 135251742343256) (lf 114912724082885) (lf 114912724082885)) (lf 9298276040563618513076) (lf 900815587817930768)) (node (node (lf 61026049777679) (lf 1108015261108060268) (lf 61026049777679) (lf 61026049777679)) (lf 1108007568553951430) (lf 3293449) (lf 1116992773749653534))) (node (node (node (lf 1188989885118226436) (lf 8264952088618760306734) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1007679) (lf 114359142121492) (lf 1007679) (lf 1007679)) (lf 7852597349) (lf 3408207)) (node (node (lf 1237141) (lf 8265096213702441074752) (lf 1237141) (lf 1237141)) (node (lf 125907840344261) (lf 1062963872275464228) (lf 125907840344261) (lf 125907840344261)) (lf 139104127639725) (lf 1008906378532118582)) (node (node (lf 57727112224777) (lf 891802896575283236) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449862215) (lf 1108015258624950328) (lf 7449862215) (lf 7449862215)) (lf 16577880279) (lf 136351656099856)) (node (node (lf 8781442908838841073806) (lf 8560036922513145774088) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1007711) (lf 3391773) (lf 9298122870339612098590))) (node (node (node (lf 81000834017446539126980612) (lf 8265060175009817395246) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 532541) (lf 1107982275423682582) (lf 532541) (lf 532541)) (lf 15369543845) (lf 3375457)) (node (node (lf 1288081174635470862) (lf 8265105227498765598796) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 57729259987013) (lf 91265371144230) (lf 57729259987013) (lf 57729259987013)) (lf 7449976937) (lf 774706000279355408)) (node (node (lf 3154485291) (lf 11812429912) (lf 3154485291) (lf 3154485291)) (node (lf 16309215443) (lf 114362497564742) (lf 16309215443) (lf 16309215443)) (lf 114852565098911132447113276) (lf 963886874261880848)) (node (node (lf 16308953267) (lf 1044949471886901256) (lf 16308953267) (lf 16308953267)) (lf 8389402717) (lf 3260711) (lf 7896107275837910876200))) (node (node (node (lf 9346855575561) (lf 8265042163909842763828) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362592303) (lf 1098960780235833366) (lf 4362592303) (lf 4362592303)) (lf 16040911015) (lf 3482023)) (node (node (lf 88255274414894044026257412) (lf 96767426232328) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 114912455598217) (lf 108863462883384) (lf 114912455598217) (lf 114912455598217)) (lf 68727329415221) (lf 963862685005709328)) (node (node (lf 97318390292621) (lf 1044942876092203076) (lf 97318390292621) (lf 97318390292621)) (node (lf 1098999269653364884) (lf 1062977069367787624) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16980582593) (lf 7084324430306089467934)) (node (node (lf 1098981675319574692) (lf 936831195394785294) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 778327) (lf 3424567) (lf 7527082324569524437036)))) (node (node (node (node (lf 1630345) (lf 8265060173910305767468) (lf 1630345) (lf 1630345)) (node (lf 1107986125593821334) (lf 8559964871516177481748) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 942183) (lf 3342661)) (node (node (lf 1252047979033059346) (lf 9298122883533751631926) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 175926223011896) (lf 1107982276363206692) (lf 175926223011896) (lf 175926223011896)) (lf 15906726091) (lf 117653515821072)) (node (node (lf 15503532199) (lf 1062934733740933134) (lf 15503532199) (lf 15503532199)) (node (lf 114912724033677) (lf 114362497417272) (lf 114912724033677) (lf 114912724033677)) (lf 1684411689229664310) (lf 819754091852234768)) (node (node (lf 11142328850567594819598) (lf 792723703497785352) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1108007568553853078) (lf 3162383) (lf 1116998271307874334))) (node (node (node (lf 1384585) (lf 8264961095818015064110) (lf 1384585) (lf 1384585)) (node (lf 1548467) (lf 792723704437309462) (lf 1548467) (lf 1548467)) (lf 7852564549) (lf 3391829)) (node (node (lf 10067542152) (lf 1117010368217661504) (lf 10067542152) (lf 10067542152)) (node (lf 125358554284229) (lf 1044925280483475492) (lf 125358554284229) (lf 125358554284229)) (lf 130307497500845) (lf 136352327295040)) (node (node (lf 128104984289447) (lf 1071946881670430756) (lf 128104984289447) (lf 128104984289447)) (node (lf 1504262753647902734) (lf 9076689904751377694788) (lf 1504262753647902734) (lf 1504262753647902734)) (lf 16577650871) (lf 963875879145439248)) (node (node (lf 97318524526761) (lf 96766150770696) (lf 97318524526761) (lf 97318524526761)) (lf 1810635) (lf 3522845) (lf 8264916056523206393896))) (node (node (node (lf 13691617421) (lf 8265105211006091182126) (lf 13691617421) (lf 13691617421)) (node (lf 8389107765) (lf 1107967979624529942) (lf 8389107765) (lf 8389107765)) (lf 7047274535) (lf 3514795)) (node (node (lf 1581215) (lf 8265105231896812109908) (lf 1581215) (lf 1581215)) (node (lf 57729259986953) (lf 936857585284857894) (lf 57729259986953) (lf 57729259986953)) (lf 24696963176) (lf 864777994168942608)) (node (node (lf 11745468587) (lf 134152231018612) (lf 11745468587) (lf 11745468587)) (node (lf 64327403610181) (lf 1098992671576195142) (lf 64327403610181) (lf 64327403610181)) (lf 1139544861982818492) (lf 1008923970718318608)) (node (node (lf 31339638464533) (lf 1107999866670202888) (lf 31339638464533) (lf 31339638464533)) (lf 761941) (lf 3375405) (lf 8265105207707556298792))) (node (node (node (lf 149534722326536) (lf 1117015864970575924) (lf 149534722326536) (lf 149534722326536)) (node (lf 4228243487) (lf 792724804888477732) (lf 4228243487) (lf 4228243487)) (lf 7047274569) (lf 3277175)) (node (node (lf 125906229502117) (lf 1044920334828765192) (lf 125906229502117) (lf 125906229502117)) (node (lf 936859236700815496) (lf 135251742343224) (lf 936859236700815496) (lf 936859236700815496)) (lf 136905641320629) (lf 810742494416699408)) (node (node (lf 103915728511117) (lf 1044943975603830854) (lf 103915728511117) (lf 103915728511117)) (node (lf 1761367) (lf 1108015258624950360) (lf 1761367) (lf 1761367)) (lf 3219847) (lf 9297933719155262193694)) (node (node (lf 1098981675319459988) (lf 747675609374965774) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 1843423) (lf 3359035) (lf 7084369473998944649260))))))
set_option maxRecDepth 524288 in
private def p21878 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x337610281129993189c664852299b711c42494cd98cce327c62c4cd78c320d84344864507593356040809e993f327c3134cd38926126422482fe99a3186434485930075333e5568cbd889232f2666c38f079d085629384308427084c10a825099970bb424a4cc188ca3302341c6090d05332632a8680998f11140928492998b11b42494cc3801610fc627803699830a9c1c28cc1059105de0bb80589983188431286870ce216442d880370002027a659c35b19653166074846718b132fe1478250997b0bb42484cbb893a135265cc46b09a9325664a84c2996f13942ac8514996b119c2a38abc990f03a40898463190d32ce1af82bf155932c62db85c2989f313c30c4caf83b6024a290c5491576138c2904cad801610fa655c0e908d2044a650c0e9040a044c65085d299530a9c074846902260b24100837f0a81328634385910079321e2b08ab88ccf0a9c2328383059103ce33389a5003e006c00e8019155e290c54380f313f2321c16d8ab2990f328455980e9054e0e1416486270caa17640888197190d199e3338ca782722a92333c66718ff0b9c5594c33840a078c6198c7e8ccf2adc333802b00522a1c6538a42990f321c55c4ca7954a31b622f820518fe313464d46678cce2abc22e82a7156600ec2cc85970c12195431485d9059231b41c28a4298db009c0108a8713f203a46364ca58b2200ea333caaf000e288c559845d054e31bc33386870c420b241c280b71485328e0bf817704a132860978aa4993f19542ec4c87990e158455e405d830201741878325155a002c1584c9d886a2adc21c8181155a0c9402e4c9b886a120a64cc3391571325e00380b7144532562178514887f0a9421f835f0565324e09f8a94873f076c28c439d873a0f0c1cf4c9186a60e6a647c4e508a610c2646c0bd1445322e1b082b29913027c000803a990f083463f4c85801200144f2409d854e0b2404e81ff0c49320e232838905913206637866d0076088632a8596843f087c1228220986f039c61b4c7f81d231ea63ec0e9025a0444628803a98f7117c0894c7981d202041028113013e31de2eb81ff8ce216c20fdc1ff047e07ea63ac0a708060e6a639c2f5089212423b5c76b10ea098c3fa476b84b2094c12a87fc899301a4035876a898f132421384c698e30d1c1f483308bc719dc2f14c6f88ba120a636c06b022131ae0ab819c820b115c0824c6986d60f3a633c4e50a2d3196143821898c701ac2678a1698c32dc45b684d716dd05a6304866e81e7117422f8ade801f039c007816901e5317e5868b0f09ae2c2a611c283184517de34285f698bb016c0c74c5b86aa13c262cc2070225315e0d381c898ab074c1284c5388ee10c2628c6130b21313e3448592989b184c3334c4b8072312631086870b21311e0af81b2974715345d14c45886213ac1e74c4388d6124a620c2a5056130fe3438620987b039c07945518a9a154261dc46b092130e626a815f04a1139e27383ce986f077c21d801301e930d621c82e1090530ce11585d30d0e17e2618c0a708060372613cc27081930be1f582b5065130b613f806f01ad301613b8c048a0314342808430985709641eb83f11853103c613c29b184b197432f86109847057c0e081b898430f842578ba2983f10341b180ca8aff164c2bec0030afe15f260ec28f0ad1306e225813d0929306621d80f2982f0a8c0e44c1588320d2a1b6c1f301250da61b4836d079d304e20380e498230d6c15f4c0f888e124a606c3eb0659302e285854a9813163c0694c0783a6086a602c259053517ee2e685fa8b07160c32383a89807059c0e34c01852603922fec6710bf92ffe1a983ce97fb099c0724bfb8b9a19a25fcc4570579173634485cc97ef036403a466b8cd62fc633886468b832fc42e04bf5867a2fce2c485c68b1f163c2e046358c6a2fc634b865697df057c0dc4bed87d60dd25f5c3f307b20cf42c7863497bb2f742074be98ae215cc2b588c497cf1a5c31a45ad8ce216b25f2c4e50a292f8e1f4832897c31a2430c46418d2e190231cc5b70cb116262c486388bc31a3c2f0458f8b1e2f7e32b840e97bb1a3432c4bdb897610c230ec61d0caa17425ecc3ef065d17ce1348bc68b7317cc34285b897af12742624bd582be06d25e9c46d0921126e0af84bf01f6061a24cc499084a126a5e8c5bd0d252f3e02484a9178d2f365dc84b10d222f2e26e86758b1219d25dcc26117712f2612581bc978f057c0c54bc584de13042af4ba98a9a2ea25e1c5890b4a01ea5e0c60d0b6f1a3c2db45a78c2201ec2c5c58b0b4d2efe07c826b03092e8630685f18d1e17c2270cba109c12ef604284f306ed2eee258817097730f942588554976f074c5d94bb580d20fec5cf4bb382be09ac1284bb187ca032a5d7c68d0c192eb603786e09757062c07c81c897530f942a94ba788a60afa309c6870ba516362c686128bdf16342f745eb8cee17aa2f3c6970bcd2e961a98376974713742aa8ba18ce61a36347868c973f09e414d8b9d81ae2e6e3058b998d2e17022e4c65f0b912e5e1358186972b09dc12b829b009e184406685bd8b1616f25c9c04f019a2e4603d8b8f8b6e1a3c2d14821971e2084028870c971f013c02a8752853f0fcc207429d853e08bc14e4b8d87b2095c0654b8b87ea09e406a4b89899e137a209c30b064d104620983af0821) (ReplayFast.packedGroup 6 0x2762228492802b11a415380e9010200542be806501392ae6223846d0a8a124a55bc28b04a12ad65f886249567199c1c1862517e20eaa323ccd70c8d2abe1f38374955b0fa419341138872044a552c44905790ca61ba83c906512a561b88ba6927311ac24a4697880a0372347c937079d000e0ff80028d13113c15e46878ae21262342c5db022119fe2d680028cef0f6460f467185be3202332c54d1841198e2a68bcc8cbf09845c94011854a004232ec263177517fe16d85fe8cab11ac2904653854e320a328c0e71831155e2a6855681ef039c07b40f181ce03c207ac0e701e904560748114821b03a408642c9854e0b22088c0e90221043e074810e893706fc24d464f8a9a2ee22a9c54d0aa515562a685548c8f0b8449c46158a86191a2dfc6150b7d16a630a85a88c07197c301463b8cbe1972318c65f0c75182632f86308b0f18242c345998c1216622c2c6550b09189e32a86268c5f19dc317462b8cee18aa2d2c6770b49020e34280828c031a3c30045818d1e1602302c6970c0917d634b85f48c9b19c433f459d8d1216722bdc6870af5108e33284228c97198c21143b98ca60ee2303c64f0771181632583b88c0719441dc46018c9a0ee211dc60704751776301823a8b57181411d45818c0208ea0aec5dd02b9020e2d5808280071604001457b8af6000a2c2c5850005161e2c38002950f11d4168443d85ba199a007c43d001d290e0608c3094470fec61649f9826a30da4f2c4711835037606080dc934b09945d4464387de2f120c7c31f0579044e22f80e90c86044a0c4c1890482063a30cc3b90476186432845f981d2335463b8c7a80bb0b842fc403780ba007c01b4939802a17e2447c49d098521461438bb68c33197c30345db8c12176a158c12f0c3100de02e80bd006d00460088053056119f62008c1c806f288c01b8aaf08ba2a94559888f150e04bc428867c911f007402e48518176017233eca43070a31e2337c12f1865190e62684828c7f15f4311405d806e2694653805c8b6716cc04f405d934a00dc63f805c8c431a3c31f45f9854a10e46454181801600ea02ec05d016e06022e9c0cf01c9017602e8029017d167e5e0829489fb0a9c27e4181934a2a9401b8a9508fa290c2cf8a87029e081430c8c6d0ba62adc34385910bf200ec1168c85052606040e5459f805601722cbc36f18d1017655989a5006e11f4557830300ba290c3108abd004e2a1c2cf80e9006e11742cc85970c12195433785d91936044455b81910cf9188601b845d0cce0e0c31386210caa1a1c3368643090630d41d4843318222ab202ecaaf15660e1402e468381d2065c08842b3854a0aca340c0e902251866074845f19b9017601b845d054e269416486210d0e164431186890c3200f401d805d190919f62678ab908e632ea079c0770071017654a89a5006e327402e80f28c8f113465b45ff886e31ba2d8c0070075167e64b803a89fb0e14164449f893e0f3a0b4c1690b310e4e6288034871f0e4c666437d87d60dda01bc4fd003e167c5438aa509fa00dc1698ab5134a04b40148a43040a0e3c55e846715660e1c171837d18f22ab455d8a2308920dc415f438f8b62269455a84fd08de00dc169893915660b8c5568449057e0af41f585ff071e0e4c29483cf0c8b0c2c21845ff89fa2ad401b82d3083d16c64d28037156a16c42248aad05c62aca2d8c4fd156a11bc01b82d309210df6096846706f9167e01584fd955e13f44d2801913f22ad42cf846b1931167e27e89a5155e00dc1698ab515660b545568a95089214860a3849489fb2abc01b82dd1565084e343859e82ff1a5c2ff823a806f2ad401b802b150e007c4d2802914862a940bf8cb50425107e23782d08427081409680e908de044c2e985d70d0e19c42c885b100763224005837f155a0bb4168417f950e2a940968a43040a05fc2338abd04262ab4005803b0b2e19542ec8c86842711bc65e417f825a0814074846f0226174c34385910076002c6674037956a2abc01b801d150e11a4552801b148608141538c8c82ef0e1427e4037934a2a945578037004e008405180ab01522a1c0968ab319b22af42a38aa5134a04b44fc8ab319b22af4236854109ca02dc55d8469154a288c0fd800703c61e340378c7c814310bc26a4037934a2a945578939148600dc649841f156602fc17f8385089213f45438023014227e403b8a9513ca05dc02c805b02fe060415a831b0126084c55e86670412189c32a86810a41084e2388545042607dc09184ed034616be253843089fb0a9c27e441f955e324c52189a5154a2acc20f8abd0a8e2abc4d28c9f150e02862388cd2806f290c4d28aa5155e0a9c649803715660e140508a8709fb04b434140a1955e290c5598385004627e424c8547157a0e7433382090c4a223c33881210b62214403380a0806f290c64f8a8708e22acc6508497006e2aec2a28abd083f08246604037870a0a9c65983a90c8a191c32186890ce21a1c33e86250b2a16bc164803d006e106c20f800109fa089404f4ca18892111c5568cc31575327e09684691941324e5218aa5054e0494559838519262a1c341c469193e148e1028caa86fb316427185230d06176a1bcc379077a0df22d9c5b30c121922646cab3070a0b2431286710b62027c0408c8c993f327c1644ce1884e135266fc24b0365)) (q (ReplayFast.packedGroup 6 0x50c2e6861315862adc0ef8191180517f651e85cf13c62cdc1008af5025a001c2fe8b83170a329c01d4b8584022bd42fe8b8308be2c6451e85cf13c62cdc0968a1b0022132c4cc85930b22173430989f918321a0456181910326065410181c702f627ac0618bcb0b5517f65be8b19147a173c4f18b3704022bd4096800714360e4c2c985910b9a184c2fe8191156d0e4e2e789e3072600ec03b82d3186627aa55bc20115ea173c4f1812d02220434234820516d200a453d45fd8392071c0a18167187a2b0a2fdc457057d116e27481d8866711540f981028403080458c422d88ae0b02100c2010022068c23b8ce10022068c23b8125024604942e789e3132e2cdc0998ac30202040c0bc817503a62ada100c011034611dc50d8333170604fc015812316d217ec22d85950bfa2cdc100822d052607222fdc5cf13c60b4c16c8c9b09290cce50d85cf13c60ccc22d82df0bf5116e2e789e301e627ac22d84a59586002401d445b8b9e278c09d817b0202115c0c08b54866700440d18477132e0ccc561813b024613541458427094a0404081817918a90cce21d85fb044219b42e789e305be31ba079c00501e5004622d8a7b0b9e278c5c28c8519662bd4661833313d6185c50d8cbd0b22184c0088b83183206445fb4cbd9986173c4f1833313d60014642803a88b7330c2e789e3066627ac0028c850076164461f861319862e140088b8308b62dfc27e8cbd16d1333627e8b7e998700445c18cc18b9e329c4f14cbd80222e0c5c285cf13c600ac0128af51982286a199c0111706173c4f18333194f0b9c5bf45ad8b5a03d2199c01117060ccc561843b197a2e1422d8c850b9e278c01d8c9d844219b42414333997a32142e789e300760ccc50d8ca716310cce1998c9c994f173c4f1801117062e142c882210c2619b46538af51983065c60c4cbd86662da42e789e300162d540048ac308ae2df4175818e994f2e140088b8308b632140bd813b020210cc24143db86e22dfc2ff8b868667173c4f1833300122b0c02c817b16310cce1998b5516fa0cde18f805a8667173c4f18c8519a200445c184390b9e278c0248b8508b632144cc803b0b2230fc1648333066e0f6a008c0111631310622482f5031d0f6e1598c4107b60d4418a862f0c0d32962248c889927164401a445983c2116261bc4470a9212421c9c5cf006a278a008cc85170a173c4f18c3713d60014008813f15ea118c6498c8b143601dc0cb83930221322e6458c9d804a2da2649cb85002204fc57a8463166e173c4f18c3713d6001464286171436324c6524c9988863102649c613022231ec660461788c6001403b8c98802300445be4459888203d2008cb7f0b9e278c65385cf13c630dc4f58005190a2e140088b55089232dc22c846f08e22da457a8339199a286a008c5cf13c630dc4f58005190a33446498ac30886185c2e789e3186e27ac0028c85087e32745c38593088e173424a8c3d08de004465e8b688c2f2df45bf82d319262b0c2e789e3186e27ac0028c85170a0bd41788b5516d2110c2308cbd00ee286c0118af51986172c30b80111879324e2e789e3186e27ac0028c85170a324c667845908de11c45b48af50672286c2e789e3199a2dfa667c44b092a2df464985cf13c630dc4f58005190a2e141788b7f16d2118465e80771436008c57a8ccd994a330e3098c3f022213f4660c19117ee29ea65ecb8508c2173c4f18c3713d6001464280390b220ce43098a1b00462bd42678110996f0bd424a4cb5812207e2649c44b1925328618584a6993f074c10e4c9d8b9e278c002803b006a0b6403b8b69004a286a61bc5cf13c6328461b800918fe2b0a61bcb7d194232145c285cf13c632cc57a8463193e164401d82d3186e2da42378025092a286c2258197158632740884c9f970a118c59b8c850c26327a659cb850046286c19c85fb80562da2115c5fb0455329e64982e3193516b62d6808e99432e1409f8af508c6050c5618b3716fa321464e8c9f822231ec0cb8a7b0042286a64ec5cf13c600242ec822100760b4c619cb7f05c630ca601cc0301e1326e2248b549933065c01c8c5198a2044264bcb550b9e278c1718b7e990b32145c24c9396fe0b4c2e789e305ba2da4646c46f0929322e2e789e3190f0b745bf4c858b9e278c6438b69190a173c4f18c8b158604a40158af4991711bc092844b16fa0bc424a4c8985da0af2643c3391906286a642cb8302722cda641c5cf13c6008c57a8c81825a2cda61bc5cf13c60b4c16c8c3698ff05ec62b459b8af6166c02b4c7b840a1a025fdc01705ae03d45fd8c6e98db09ac5e34c6981222e9262bc44b020131361b082b28b9f173c58c4c3796fa30ce5aa8449031d30c622b8102985b091c0c54c2188ae04022e7c5cf003a2bd2001c0810006027a60fc17b0201173e05d8a7b183e02f451e8b7f0b9e11a427e83850c4a07fc66a8205166d160e2c186248c7f0204023800d054e18fc27e45cf96fe173c5c182db183d173e5bf85cf16aa0b5460fc01f16d1173e16980191436112432a801f170a0ce45b445ad8b5a173a60dcb190546315a60cc45f02620442198c1310b610cae19583bf066130463b0876507461d6a5e6c2a301c92f1620686010cb12eee05d8a3e9773074c0fa4bb783ae316a5d4c16308612e4e21584c2957b12940b24abb88d6) (q (ReplayFast.packedGroup 6 0x69c03a4cfd8286256a01ec1390079314662880f299f72524096896c884303a41098613022204340388421012e15ea67cc9490262264266cc3e504ca15524c4c95905be254a4bfc3e50aa924762f1860e852f0f9414b490f923a243c03b88fc92fb030407246ed928204c44ac467f99b21bb2047c67f011d25de24e8249049a111455d8c530a560872101c385040525d62348c7882ef093c1e38249079624240bb891900ee23dc00d801d003e24a40d9895312ae0e641c28793928224a4124824d0182253410c82050f26019c41e417780320094011802111ee254c4a0892912ae0b740bb894c92e325c44bf82d705c225f24b8c97112ee0b6c4ba497f931225fa677c44f05ee33ba4c4c2d5131132e624e8cb899ef002400289069897312c21e4cf5893a314a679c95112aa33c62278cef863a0af2676c133007533ae096803a99d30b8c2c9859117c230fc656843d12be15144b04ce792320ce44ae466785c6164c2c88be1187e32b4333895f09ca2582672c3391231338e099894c99bb0b544c54c8787ea321a66cc06f1231335e021811d02a1160e1c185830ccd335602a80cc99a7045c0a84cd1874e1d32667c44f089a0dca666c4a3079d332e281850f0861330e1ec8c8499830f646428639081932f61f98cb387b23214653c639081d327603480d7193717042084c97882201ec645c5a90cc132261e483c50735321e06b81738b8210320b7c173046605ba642c261009e0332641c34b0655180e5a189d705b22d620ddc54d0c0506de0dd8247036d32061a8860498fb045c10f46038c061552624c53f1891315623d8122989302b410e4c4188a2040221bc19d086e0d022f7c0850bdd30d61f0855489d713ac1ac44ed89da076260dcc1b033930ce267819c983717242f64c19848208f411f8117036a158410d4c038bce067218ac30906290ffe1ff8568979704846324b878b0a192a5c2c4f313492e0e12f84fb0aa52dfe011821e96fb11c42484b6983a607e25aac3c506592cde22782be8c07180c3494b19823a086214bc29715eb2ebc2aa441b87920cb2188c41b06212b0e184831094f702441bb4a3d88a60af250dc477024527ae0948aca93c70614228810293330994344c3e509521552328c0f90c4e15640c3462781f207da304c67509bd17f61a983988bdf13cc0fc45dd86120d022e7c47905a1148e254818a894b092c0c3443f86a60dca20ec247030d0c4e20e8312886f17bc31e441d8c5e16ea20dc6090d250f6e0b084c2873f1a241b94393885e130a1b7c11703650cf62c4833c845716942e3420385ba11a401d8c49059108062248cca810711640f0822a8023111c1b74007966e020c1c9839f0022080c003846b0402173c4f1803b0b26173422c8c37170d020e64580828727020c0128b690b9e278c643800708362b0c59b8083004a2da409e8af5073e080421b85910c260e4a101c2d30402173c4f1820300760e7e003841b0b9e278c0048ac302862c62101c5910c26001c10182ed16d20804041802315ea2cdc1c9c523087d080e003841b091e1234169801108d6080404185cf13c62d540058b19034e050c59b8ac30886135421784370b262f842e682b308b203d41ad839f170d001e003841d16d1001e1c98ac31706173c4f182c3094a002c003800516aa28f44f5845704060f6c15f822d063e0c0a101cb8308ba173c4f182df010619b4010820314f50f6e10083da894b173c4f18b8305be10dc2c88c3f08ba3334041843f804229ea21bc2010b9e00ec4f143939706080404180630022132c2e789e31332002420e8b6905be008c57a803b087600242c985910b9a184c32880f51832096c0ab8392883b0094041439388be306434081cf04f60e4a20dc0111836020a1c9c5810bd206721b7c46b0a92124a1b5c00b19a210fa02ec0070b62313c02e42038c4e3332100cc830107080c04140f188be30d2041cb7d08322dfc2e789e316fa03c41b5808316aa002c1008af50076164430980b7166e29ec0bb82b116d22e0c178834a86d7325c041c20301062dfa101c20115ea173c64089e28107020c4f5820306d62e0a101c203010627ac2e789e305ce2c645be831f00be05ec252420386de080c5c1436f810627ac1b5cc4116f9080e2c8861304022bd422f8202810703c41008af51436173c4f18083170604c422f836b152a2e1c21b8b7f05ce3274079436b84022bd42e789e301062e0c22f8a1b02620b4c07985910c26080e3408203166d028621680a08407080457a80f1040a02dc53d408381060bd45be408381e22dfc2e789e304062da416e820115ea11a41538449002211ac50d8077008e001404280e913320af41878495024a03cc2c985910b3a15f43098c3f00ae044465584fd059209840c9819503a20e0404185dc84071124078801108d60bb415f836b04060f1416880290735080e078844905da0afc1b78c89002211ac0248997065a165c16883fd069503c607882a3163103c65be85fd083a106c51e85cf13c62cdc1008af5025a001c0748a1b13322c641c9803b18fa164c2c88191032606542e686130392071c3408167040603c4561817b01f227ac02380770afa030c043817f0e422ade305829a81e3077c0784393963228f42fe84330b9e278c59b820115ea04b40038a1b00220b4c6608b8308d60e4c24a85930b22) (ReplayFast.packedGroup 6 0x48c47d81a30672240a0c7c125012a11140798471092609241268547043903ce0618125002a063a078c0030186074407980f1032503ce47c80f311fd07460928014832b15640fc4113822623fc47a812f11f1063e0ca88f311ea049c47c41138226063a0cac195026604b44984195928604a449a419392d604dc49a40f1827203c20c7c96b0262250a089c139025a251a079c135027223ca078c8ff026624ea062c45103060402061c0bb017a030c02080c5088a007400c801f01e2245c4a289410caa0ce44a540f181e20f1c1e58399049a092410c8125049e081409380f30366255c4a98919070a1e4c39940f3888a005432a8937122a0ce449f40f1824a249c0938929002a2492062c041125625a41e383cb003e0e644b28385018a33bc4b340c592d224841e083cb06ea258c1b082d51195030e09280c312d6256400a893b024e00744a340c3818600744a0812f1299030e0928015018604d4095801d1285030e49a812f003a24c204bc32100b501762228c8c806b11cc26a401582fa3102001c987000600d449e805d12020bec4c88015026a25b200ac003130e017448082f313020bec4c8801512f200d449e844305a6025c5f0866918dd025e001898700ba2404179898105f626444c5801512f200d449e8443002e0b4c1598c4d06b6248c04981db17f501764c5801512f200d449e801700060b4c04b892d00ba33b44b6405d800601744c082d30b2230fc21e84fd132e11842b08992812f025c01a8d00812f00544bc8035127a110c00b800305a602dc4918c4d189e16c202ec01512f200d449e801700060b4c4c382f1132204dc01d805d124600d449e898700060bc44c88137002a25e4221801705a6164c5f085cd056603d41ad8cae80bb00d449e898700060bc44c88137131600544bc82d300b900d601a8991012e030c67e8332818700d44c88cfd00060b4c01a8991130e262c1788981012e248c00a897906c2030c2258583198a265a061c5450b06001a04bc0351322000c4c3898b05e2260417d890105a600544bc8995195a187c2cc861b17e20d7c005896d19d6025c1d44035800600d40208900812f0e144a48027125900d600a8979087211f400182d3001600d44c0802b131633e402e89230076164c5f082b3195a0d6c1b68994806b0054017847d00060b0c1804015930e18fc4c3800305ee240417a89910c46261c00182f71202262c00a8923000a0bac4c082a705ea264422e82d311da00ec2c985910c2630fc16484fd07ee0e044968021004e247c4a48047066a03a465581110afa07440ca8193018a030c30c4015802a24f44c3800305ee240400282eb1302262c17a899105a600d401d82210cda17fc4ca837106d900d64c3800305ee240417a8623132100564c3800305ee2404002898700060bdc48082f5132204dc21d82eb0ce22602001c0970006247c0128019002900c622081e50b59000e04b8003125a006c01480159202340c4c04003802a25e44c38003006224040048005127a244c22b818e8063000c0798097002a25e44c38031066e2404489800d0225000e04b801512f2261c0018035066e244c0bb80771202007c0a3898113160b6c4c84035800600fc4c3801512f20cdc48980470006049404a806301e2252404b83c70796240401680350b2210840cb899308ea0b444c5839b05ce14bc639899081e7007c0788981012a25241e38249049a0f2c4c5839912da08641c282050e65000e0798901003e260415380f1129203a400a8979130e0cdc4898047017a262c4b68923070a081400140f3802a25e44c380f300ee18fe19b891281e703c404a8063005e00b400a897901e633e4100c46f040103ce0788949002a25e44c383371226011c0798421192503ce060806f0da903c604b801512f2261c015801d1302240416f8991089211c465b813f12b5025e342802b13020a9c013892d0046247c31f890101e200544bc898701820cdc489800500ee03cc02386e10d3a1bd42c9811d0afa025c39746858c7e2404078801512f2261c4a48685123e00940108337130224b448980050406262a342c9490c7e240407880c1002a25e44c38685125a00a44c08469066e31444894685929218fc48080f1002a25e44c380c1066e244c002807701e6011c2c88bad084118fe07880c1078e0f2c00c801d003e006c48f8949130224b44c5839908d20e1427e87a30e9218a4033868481e300544bc898701e2240400c801d003e006c48f8949130224b419b898b017a03a423489130c7e248a078c62301e22642311c13912d903c6092801512f2261c2248cb708e233ea00ac95b19ba0f1c1e580f11202006400e801f0036247c4a48981125a262c1cc8469070a13f43a48623002a044e05e892281e325b40788949022604e4099899113ca24f2089c0f11292002c66e803b0b2230fc4c58027125a00ac4c083c707960e1427e839908ba1f5c09f899081e3002c66e898b12da044c0968ceb125a164c2c8822100522f843098c3f0cda26046568c5901e226544cb899108da13942a28ca88227025466e8d05020e0924126896d043204b410287cb0226050c4c84d0599ba24f409484430016262c01d859317c217341598c4d01ea0d6c657892299bb337448082e31315337600f8cdd1301314603b8bad18a1340e16e898a9a0324f4099896c99ff)))) (q (q (ReplayFast.packedGroup 6 0x1a12488cc210601243613a883e92130a3c5f7490783aa0942482c09b01a1235606d88d49207218c03387b8920310a4212854091ff16b40fe48fb84a2058421848f980d601a43c148f5860a007c17e48f3899615a2478c2b5064d23be03483fb01ad232e26587d7880a0a442b447a38fb61efc1ee84b10aa91b5660e869789a610c22d8c53908610d961b28578878b0fe434e4365910221c41b283c5106e12a443882590b6230121e2c8810fae1e8c43c84a904b212e425f80990d2e15542a883c507a20f74279848510f610c415a835506e51a5e34886950cea163436a829b080a1a5a1e2c55109e6152a1b2c7d710e209641e28837180a1834346862710f2183c33a85b707ca032c4d284f31196152c2b08365056e0264476c16119410d96279808506f221ec1b28363099e2d3a465c83708fa2e221e2c871078a1f5e2ec87f8878b09643eb860d0d1a09643d188790fae183c33a860d0b6e057c34783e5019a032c4d285550092021427983c50a8e02642b082b706f221ec1b28363169a135c5a743c5851e152c23e84df099615a41dd83c5065e0bd419647d7853609e413a878b10da0b4629882d08f9706fc66b47a384b212bc31386910d2a19d42c6829b04f209d43c5886d080a14c436a4793809203c23a4c3f901ad1bd613c80d68dab3074357c4cb09b91a760348b9e8d2f09e43c5468f89a23282342c06901ad19fe2c6829a8cd30584253466783a6080a323c09b07f20352270c4af09c2189a31fc3c9064d189e2578c348c470ad430fc09106f118661f28c848c2f074c052821c8bdf0ad41bc45d98c9e0f945e88c848b631834346897e8b5b092c0c6459d810a2ec2299c0ef02dd14ae29585330861014e02981708b33179c305459381f2054a2bec3f3193915ee17086468a4f0a2c62444fd84d6189a198c2e706610576075815c884306fc21043a984c20ea2078c26501e1129600b8c9888e70f745c1444185c632b221ec14518ad10ee17c8aa488430a3c269811b17a90f5654a8c8287870f5420743a987c633521c0c26507ca16dc34680cb0bde26921b8c26d012214440fc436f822e31921b6c3df1909036e1f180da86730a240e980a5043a14c42bc433587e20cce1ec840c8647089c14e42d1814a2dfc04b422b81ae08ac03e408f808e003404742b3850e0dba10ac3bb0786084e2858a7a84070294144821883a3092c11f80f9030d064e0da80230371053613584a503ed03c61f280cc81b7014406640998a5a085204bc2910d2d01c618c8323079d015e06d828f00e900e6004843b0ce100d62268c94800700d447b804100060f1c1e5807102ee007c00d83990072254c494895700ae0e143a4405792e233bc4aa4039800600e400f805680e3000c04b895480c302ec1cd405792a6257400c8ce48073111424e846b086200e4248403d823206ca01cc24d0796149c61b84f0806b2554001803d12a6015c01a8445018601844a8809712ae002c4a983c7079605dc01c8c4b0b2233a433389610c2630fc2368ca90926250408e802707321502030c2f519e1015e16982d919e500f6001803d12ae0b8c4aa82d112a100f60128919049200ac12781b3128200d423780c3000600f4484861700ad00f6124802b049e00940d98941006a11bc00180c3007a00ec2c8861303a2015e65d895c806b00d403080570005018602d803480af0c844aa403d801600244a88933064a060c0304035806a008c4a0803501e2026401080c312a624a41018956806b03c44a9807102ee030c4ac82df006a009c01e80050072164c2c8859d187e2464013800308a205dc12683cb008e0ce40a6892f093a11dc62984d50232040c080816700ae0c3c2618ccb0ac213c20a6c45d0ca613f44c68561131d00f622e82df120a00f42c88c3f09fa244201ec03d121900d601a8099800a242201ac91905be05dc0618249049e06cc001833912ba127401a89611896255a038c0f1049e09244c48953029a06440d98121004e04644ac82a702ee030c67b80390b22084c61f845d0592064c48a8907124a011c038809901361abc2bd419382ee030c01c8591187e117416482a70426164c0738919121224a4023857d013201c20a6c193005e053408f80f1056632ec00142b399ce254a0c9c1770186030433f86d481e3255401580f10492009412781b30186000c0c982d105662502168c2eb19e10ace4ae8cf702ee07442ec822100722564172895083a3118c0888197123103c61248025049e00ac0d980c3000625540c980f112ba25444a0891912b22424172861681e30bac0784193893a11d426a40f397ba1552078c31d17f1030e00180f101e6063c06188f6831f256409c894c81e7049422280f308da063c24e82151575063e4ae80c311ee063c015895300463392079c0f3018623dc013818e81e7064c07941a3831e23da0c9c0c311ee11c40c740f3824a11140798103018623dc1278249049a0f2c10e8cc7031e008c09181b9093a10c427f84f0831f2504096894c81e7030c47b8ce3126503c600180f101e604940d18193031e00540e841a388e2068c01389770245064e092801500460f341e383c10796064c48a802b0565064e015818f0266008c0c942b386721a3a0e8c93f026625ba0c9c9650672246a0c7c0f30186063c01388f0831f049407984710186008c477818f0056) (q (ReplayFast.packedGroup 6 0x1445c84c3381ca243412b829b0c1e169430685b70c16179c2bc8c4901f22fec13582910c8613042888c33031a0124497806300f530ce1488155049607d404289250196018c1ef8c3310b5312612b890d053618342db860b0af22fec4c982570c8614446248049019a0f7c4704c49898207244a785e704d624340c5815502fe312c0318c49186620fa625c291125d3126011820b81b22b141058a4e91ab095c46a80db06da207a61ac25701b5306e3f2810910c92fee06d88da9287045c10d46858bb21dea021c54f1286010a0d3c2591769010e2ec81a700860964403828f04ea0a6c3058b9912621a125e1c0bb19a52e0e05582cd07392d5630782948d0b1dec1fd8684961f0ef41e4832e957705ac4c7c0ef03f5214e0198275044e214c4e2806312cb02ec04b80e4927701242cec55517a203c20d3c54f008616744a1828f02be09ac12c891301820f9449d8bb30996134c26881d5174610c425480ff030e069c49749558d1a16dc1f280f10aaa01242548c6c8b3b096414d860d0b3a03921ddc3bb16a916762db82590b3a153c021828f018215e45f08949927624b626984d112451f6634685b704d60f941c08bb101e226942aa824b010a012427987d8922f0584128450984d603fc28481f681a32e642f380d102fd214e1138033052a20a648b807c8d1309644bc40438d12010c0e9852704b2080c4a488290535197632e877a905318342db88291735010e07284050522010c031892c80871a240e3854f03b6010c4b5890d04b20a6c30685b717060d2c5028af917ee133c529820517f51a26344820303a62524135825917860a6a3ecc4a912a91a26072840505221f6403180dd016e24341358259053618342db868d170a1a2412581f88fb30a4420287d912da132c486854f03b6010c12c898f10a60a6c30785a50cea01f426f802f006611f455d87c28fb3153c3eb89710af2151c2a18c1b121a096414d860d0d1a1f5c2a7857912e207244b286270fb1263e5878c05010a09644c7860c961f2c3c60284cb121a182c30685e70b6e1a340ce81550d111e4e07c818c8d1309ac12c8b8503f603e40e486890f252c3e2a787d712e215e42a38543099e2c3c60dc0f9029e02f40fd4b0f8a9e076c021834b03922c3a5fdc277033e16646024bef8c1a0a6a5f0c0ff0a1207ea414c60b0c1a2e642db882897870e04306420383a6080a5d6cbc30b8d20a65d5896f0c3220a25d5c6190ef52e6e30c87ec970718644034b4f812a32425a6c295173603523efc77112de1f7a1b2c04918190ce6021833906c92b3613f80d686730ce42ec881486730ce407244d983a6149c45e83f91096019c13f80d70b86074c26c4ab788fa137a26dc3e504ca29ec065422b80ce09f413583fb099e288c11589210b8e00bc0aa85a50bd619d403d819f0092041c08487d101f206340a784a908fa136a19cc3390522030455b8bb303aa24ec26984d108621584493857892770a440af840500e624ec06e4ab7852210144b68ab70af22b34425806b11121f440e48109158a27ec5678bf70412291a55bc84b099e158455b4acd891e2b3255bc8890fae15e42a38971156e2b360228abb81f2053a55bc84b0fa207240848acc954b280c0118ac4923f01a41fd891e952b01ac1f2865e92df019c13f87488407080c052896e94f72f444d249978bc616ea4cac063012d264e3f182271141215e06d8856932316dc1358968931f16dc5d8498d8702170a4c5c51503f1262612581b4930f2f0414d48f187d623c24c0cbb50f7125e65cc8ab692af07ec61083788d0b1a143bd4043808615e24a4c27704f21e0a3d1c49d030d14b6135824b03d6061226cc26b0701010e4a8836509b225242a185470a5a14c402181c70f4601144bb81508f470964486829b0c1a1a3431381230fb2188c3d185d90fda255c40340439292151c02181c901f201140a7897781ca25c6013896f8046025a021c9490a620964486829b0c1a1a3429686270086048c3ec89658a6209ac12c890d053618342db896512d1010e07c804302a5259625f84b901311efe5cc8a228aa3109467044d986ca25442b38561099609644b281c712ba243414d860f0cea154423e848f09b2286c25887ed100e255c3df455184b2243414d860d0d1a15442a5496d8046009c06e496b8bb21fb24b2c5670ac2132c12c826b12ba243414d860d0c1e16dc33a896508fa123c26c81c9095225a63c9896784960e023c9c79303151f6644a885712ae1f624b2c2590996243414d860b17ce1834346854b09e6142c2a983b1075e0f7442d896380d60d024aec1d312b70874013821a92b3074c1c049578212089c5624955975607ea087c613021d254649a80e49297092c12081f692931f5c072455189e6142c2a8494783aa13c22a8c5510aa612c41ee8822924f1224493494584ea0a6a4a1c33901c9250604c87d6927f155449ec67f0d2924ee01381bc926f016c0c6467d8a5e19f249ac28f126301cc49746098c12183a497c405125b028c06e492b89a2134c14780c11245249e284854a924b101405b80dc92472ecc0ea84308c7f0fac15a863f06e52486511827f183503460cc820b01a1247e30c827d123216d248dc62f062924665cc80d683fb13cc0fe45b18a7a16c248bc58b0c2124561858164922709e413a8794921b09dc486468584f2) (ReplayFast.packedGroup 6 0x16dc2d680f10daa01240bb41a98246057c09d8073036504ee3c98535024606fc3e887e503b615e4339888903521e7413e88ef0b8e169409d806900f906a629a8123035215e229ac1230fca14d40e088f28a6b048c33381210fca048c0e080df0a6a15cc333815f032600742d686d51886063a3b8c2d713a1199e09181c11206048c0e080df0ae6048c5ea87e509a2134c0af81b30042136400c8bd50a6a16b46218113124516b613580ff030e06142cec4bf00b514d63b887cd04fa099447789550b8513660e9821883fb09940fe44c9809216b223dc26507ca1672115c6950aad048e09180e512e21e4c091822b11120ce633380e4845708ac19c80f9029203e43f2826b017a23740fa43398f26048c425822b0fca1e4c3e88109158a230c0ed8339148e08245678547159604e44d6801900d6238a19cc0bb135a04ee0198339114d048e11587e511e61e5411587e501be09ac00e812303a6009c10e813b08f6008c26484d9092609ac42d44d991f2266c4898a028277074c29f813a8993074c13584d90a6a151c48b813b031f063c47b4123820e048c62a802308e2009c49687cd099227d45528209141124b647c899b154a244e09c8a068f2b08ac3ca890381f200fc0a448f381f209ac13288dd09fa07d42798085134a2f445d848dd87ca099412581d1177e12a449d47958f2a074c05482188277263409d47958456237447980df12061f343ca806700ea244a495cc43092624962368568920715cc48187e3021226b456289fb027204cc0108acb14fe291c07f8209198a2b3a489c9fb133604b45014909812a1f6246ec22b01be02ec00c88dc91e715cc43148e3940627d410289fa91bb15cc4818a0313ea27ec10288a091ab037c03a485b81fe111c0fb44d983a61362115c2a30455162e2c585ec90af07ac128422b845607223ecc085017d16b62de80f089b31424295422b8fca1e4c0e2884b0b5a1e7426c822a8b5b25c42d6422b84562222339c1d30a62086a2d6c1c501ca07143c984051186212c07c87e50cf6168c33985ad005e053c23e854711e6137a33dc2650fb116a626f85a90cf5214e2b988ea8fcb1e4c5f488ea8fbf16dc06447c385a6120a3c9c293008502be0578b188dab0a3c49646af86c6154a059c0b30439194662a802b004e0e722d6c06b00f907f65d889a5010a07f2058c0b107390ede12c855286db14fc2b442158a16255a0cac50b02df02440fd409984d616b40fa405384aa2512021c0530ad60654029828f0086074c298821d014a0392021c043114609d40ca805304ae0edc5f7882f009e16dc2f0882301b60db464288dd11c60f44285821506f20ddc0fd845706aa03bc0b7816b0952055434780990da914ce2698c1c876f065402980e503530a3c1db81a917c10ede14780c1129106560298043032a074c2b583b6897b261c06543b790ca0a2c293853104ee239c10e821b014a041c3dd806712de171c5cc85eb0c160664119829a832b06542b58052832b2434029804310ca06544178157009e095c14d8b950c1a0f7c2db85e111c6208c0b5850b131d065648680431146010c12b829b0c16183430785e70b6e19d406d88dd076e065402480cd07be238c28581fb0bde0de407c88d1063e214c3f243b7810a024406583df11c506560728be1032a12a425c80990d5e1f5a0cac26b10ca01ac267819d033e05543c98c1a81a32e6403380d1076e035a029c19500a50dc612b82770417261c06d41a187f22e7a0cac20301c904ee3ef87c280a7215c25e8579027609b4029819506e225f412b828f04a205540d0860d053609d448988071896013c2dd85e302d603bc0fa81a980e624920d0c2570b6e178441181f501de20b4027816a80a7095c5fd82570b7616dc2f1860d053608d413a8895100e12cc029419584ae264c0ca84b5097626040ea824b0862046c484419587de264c328898082770a7430685b70c1615e4136828f12fa095c42d88230a6604ec4a780e5034206541b882511896055413a892f02fe06a41054195849607540ca8651103f12d45ed4651849609b42af868f0ca1068614e860d0b6e095c411826d034207e40fa850f02010686136828f049607540ca819309a210c466584bb0abd065614784d3036a11ec3eb413b8af20a7430685b704ae208c299826d0396068409d81948a6716dc42d825701b6178413688d5103e1444027853282770a7430685b704ae208c0d08559096a12ec09d81fa90470214048882282770754125813b01ca2426147843100e6134c0de41a190b609b4147897d121209440d0892a9047032c06383df009e208a495c92f01c92426136855f04961a3c0728651851e332c269811b00e606f225ec8570af2057c1358c4f1212264c210865103a2075425bc4b7097a10c2484c28f0af225340728bb31866144404881fb00e603fc4958908989f0a3c2bc826b037e264c4be8bb31866144404883ed03f600542af4c33853a18342db825702be09ac5fd88e10c8613041ef81ed019a01240c648579866215a625c80706da226242dc3ef07da235242bc579121a095c14d860d0b6e1784625885707de216a625c90d04ae0a6c30685b70c1615e4416836d190a055c47083b31895216e13687ed009e0db4063885b010a1444299c55f03f612a42994c4b989605fa626c5110bdd312e0e683709893))) (q (ReplayFast.packedGroup 6 0x1d6a4cac1971629264e21684250a29263e0108019017d24f612c893d076d263607c814893170fd413c8989881e170406b4987844e1e5a4c0c27f190d25fe13a884092fb0e8c45c497783f2139411d898a905320a414e496d87522f041e8493184ca16dc34680f112fe0124498496b8152048410f47cd93fa28643378a12844b08943e687c904461f424abc229118524b6180834a8297052c496814892ab142c65a411598ee04524a7c12b13ad05962508164811b073c04641e984a607a22efc2590aa9096e0ab825b0b01155e12f855682e311440b845c78b86171c2c085eb039a177c0cc494b84ae2ed24a4c37d079224da0f2c1e5176124de1f5832f126e0cb24a2c185093a1144261408d84ba0234417493b8a5e324228fc64d0a3d152e2798ab70a9524de15a834a926312a40c449218a7e3242411c265104513be27781d88437230c49088a083af075c10d492f837e045c1438bd4925b0114248492584ae0a6a291c1550a45082e12b820a924720bc5e884728b730a6c5e0882e8b3316640cd408d811a16e2490c22310fd247e02280be8b4f169c14e491b814a265248cc0a5012d0c561f18314922b15bc072436d85160db20eec0a5132a01ea0b5c1dd02d506ae08b82b3036e092c0d54913891e0542485c0d3012a31f41b785611311240e5e1836e8d2b099434a48f984a206b60d68abc91e7041c1074587810e022c2c34235824206ca0cfc44b0205066e0cf82350335238e225818891bb2e44078485b869600da0f2c1e51349214e2e185b4905f09741ef808d01951a5e13283e50b6e1a3434b48238a6a2f44313464784fa191a40ac4250a2d1a5e0788bcf0aa91a562db868d1762078c4d2429584b21a5414a4225844a21b41148888844b089411388708b7316e40f4416d84aa05b204cc4d10d2d010e40a8043118615ac04c48158ade0262403c04f0b911f96136851107da157a3ddc0bd01a1129616984a48f3b10b4249479385960c0a3bdc2750529199e225844703f51866217842b0a8117961a985e3856a2fb20d5c561035516a62008568867304dc4dd40d183ea08ec080409981a2010c04c88150bb223120d5c1ab04350346429833903a61f9406882670c3207e405b8bca8673037c19c458b86a60fac15a8372867302642c585a911460ce42e4c069175a16d22d4c0990b521f9448f858a8b6b09f447745ab87d62ffa03bc9bd140a01dc4f343d184aa0a6a11dc1f508aa07e2057c289015d08ae2e4823a82e3052c00e81528247245412840d181a209b409180990f261e740e3877b04c2013c0ab85b50cce07341e8855f095205c42f285e30b7a32141d9822b04ee16aa1e8c157009e09841e883ef172a017c485822a8ef71e4c3bd479d8f3a1e4e2b780d08d0b246c2dd45df820e086a068c79301a1042e0858b868b6b09842da85df018e1a140b5466784c207dc0fc80ef010a199c0634685810a263a32ec40301b9034604c80d10cb90876298821c845707340e9817f04f62222068c0990f76099c09180df0b1609fc3f2826102ae08ac34281d301a2176445147e5813215cc41647bb92d62192342c04f04c202642da85df10462aea115c04f04c202640fb81f901de199c411412382461a143bd80431096144445b83df04551e76021884a8ef7026402188148d0b048c3424695975e2692342c09900861976462884b152a2052115c06b0cbd02ce0e980b2824715bc09141d1899e2482091c0df09e60264115812302ae1a143dd81d11756265c32e4685813213cc115815700ce09fc30c833904c21a145cc80d112de228c473852783a6149a342c5a100f5186627986188247026441780990ef609fc03384f3024515fe2bf803a82472694091868a8c3329ec30c4667932e05aa2d4c5d9100d08ae43287ed17360f9413284b10b7e08aa2c5c6850f750f560b282508673013c41741ef935e267409a89b683a3013c3bd412387f62462064c46b1249026619c80f90cce048c02180990c8607ec457808507c6014406485bb0c5e0744254831483a3048c04c8643067203e44a5826b126d026619c80f9024609ac0e884c10132057c0df81868133048c0e884c104d6199c07280c1067203e4148840512da1a5404c81ef017a245c651814f1996121c1ea40998246074433380e50672010c148840512da212c26080f901320124497803f00c6133c0a7807b08fa16a20e8c1230ab2199c02188af00a20ce40918511116e0f7c07c826b03a207d404280c918ba16ec0df85a50f2a212a0e8c0510cce010c19c81d303a222240df884b04f61e7406d823300d6133c03d858b03391e762dd85a50f2b01ac03d407f971e01fa339c673153227ac4e046738ce604c409b8a7e8673199c19c87950f3a199c49880e48f3b199c0e483388f2b039414681c88b5b006400e81b28a0f02a45e543398cce0ce4283815f01ca01cc4b881b28a0f0ce433385ac8673199c09180430fa2212c4bb83391112042446185070c860d24563469581f209ac0e88187029a07d40b085030a1e02f40a4815308e210c2339c99f025626b2333c56f0245032602880c88b5b0a34072453584ca036a091c123050a0a44072452989fe16fc34a8b8489ff02140d4c265176104ee1ab852909fe251a091c53512ee1e4c29a812302be1f9409d8bd5036606a43ce802109b2222413e88ef0b86) (q (ReplayFast.packedGroup 6 0x28f24a6c1471909110e1f78bb281ef110c07b48ed888e3172085c4b911d903a6074810a83cb09740f2463d848a2e520b8c44502e110de22289ae82c7100460e8163159d0ebe13b83af07620d0421b863d046619fa49dcc2508191efe3df86569273014423d41e98446073c0f4492d926e02145cf492984ba036a3f0cc4918691f7612b83e30195108e27c84f7084507d613581f48eab099411382988e0b0e9419a467787e2103a329c25704f20fd433b829a8b5b095c4bc459d84f22bd221cc3d7076d06062ce84390302293a21cc20d08722b122cecaff0872295a2baca8f137604a45624321864206122a9c223053914b6200893a864f151c249423b93520a72046c223011908d62888c6883d7045c603418f8eaa1c14257870e8307060c141815f04ce09340c981eb03f207d407c80110b5a0f0411a8561031e08ec06081b90aea15cc04c8c770a0a1f843e786fb0ee61f7413e83a30af906e61e383cb072d060e141815f03062e5c07f8ce683070a0c13381eb064e060c0fd815f120e11344c781b919ea06ca232c07d1916103a19bc0430e950c9e133815f0506241c0f58327131e154a193cc2303e7008c66941eb82be099c14181eb0a5a090c12841eb8506057c13381930b3a2e5c07f80f903d607cc12883c1064e24e41698c430a8e02dc4a6895312c2257c494846509c6082432943278506057c1e085ad064e106419b892c8783009401581b2864f057c2ce8b9704ce0a0c0f582510782016c1e683270b5a03fc1818091057d16762ce8ce8867327046758135067133ae4cf8139151d33a614184a90006057c673c6d5032533962188cc908d60bf20cac61f17f20652566c27912f22b3266ec3f7058a0d0a0b1c163177d2f962238be4977b322c03e4acf8a7614dc2184a4787ea2b3249fc259127d154e0af81b3178e33740c244838b6e1a340d48bbd0aa510e61048205159d060652b8207148d05a621c8131030205a42414cc9893a11d421841058656041401b4aa984b22aa2047c1a9011e03c25aac4e50a861502329c653071233222f5c2770bd62d5263cc2230ef52ace22f8c7893370b745594235850e057c4cd823499c70a142d44ce18a8e126266ec45119e927d64fa809899af095c66ac3d91851327e1408c9e99a70a0c0e08bd499a3021406549c185462a644e0813315f9333e151815299970f642074cc784f20f42662c0690cbd2f065e08410996f0f6414f4c478382311a492c279124932d612c862698a30f6412b8c5085bf0b7c4e64c25984a0a62502ca050cb132be13b829a995b132c1a04cab80d6197a654c5c30b6e330a651c2890c2d23e60ec88f89943099c5b4421d83a60a2c10e4a77871229da64ec0f903f5326632c868d08e52c16114829c8c3f142c30f45f3838217ca52aca551609311e1418c4698f7118c63d41ab851606aa28fc51f0bad27ae1fa827d13d51dc61728770990f321c0d44c9581d603b42c04c5384fe314a188c3e506223362649c3e5053d0c4e0288312991b0fcc2064c8797a2336258bc04908f5295658b838914a9321617d84989797127425081b8947b14445e5437784c612c41eb855486eb0dd451e83768cab0be4224865498ff1f8c24088ce98ef010c37c429784ca0a5a639c12d18b131be37880690edd31b621a867083030b940c0422d8bf60d1c1164c65895e03ca3aac4b309621d52241c45f090531762a28c6698a7019c6264c5184f20fd46144c4f84c612c40794c4d87ea0f5c4c44c4b87ea03ca33bc60d0c2216dc346863b0cee2692619c1e10f8f0d8c3e34c1b86160cb20a1c14318fd148617d8520981307845a440f7802e03da550caab15420d7c5534bff8b6e196414f49cb87460cd24e1c9c306be272a5fdc12713650efe1e483bf06e52f6e1f58372974b0f9c5d248ff84d603e447f449f999e127c2614bcf835232c406a4bcb83a632d257ac25909622bd41e84bc3853e2f0626e86750cb52efe25a8ca0976712ec286855e83a301bc0e84ac984ba032a482c58d053904de0488c4c807304dc01c468f84fa2412127c1630d1d090e12780030952090c0c54009801200da0ddc259037503ce1eb80f28b3f095c2cf4995932a2b225d8c2610199085604882148b3f167c066498180ce26024b3c96703152b360338acc975b196420749eb93d6103a5d5c13702522ba25cfc3c9077e0dda5cec26101952e6e136855e972b092c0c94a9583aa2a525c8c2e51681197e1ec865e971f095c06644d9815a13625c3c9bd025a2b1a0fbc447089607da5c2c3d707a622ea58cca5d1666083456b4b158f620e8c3da4acb84da332c2af49bf952e2b2409489be95770fd46044ab783a60a2c10c417387ea05cc0694aa984f20a6a552c51303ed2a562828c5a950309ac0fc4a7b83f607e4135810094330d5c29b839a941322c41d48816940b16dc1d449fd96ae2db416f89d48577113c15d49fb889e0b024c3c79f130e1dca4fac28b0a72075a4f5c5c101a927261fa817301a926a613c8b9c934316c42b441ef935227244d0812b026e07ba4e4c9a9027204bc0f749a1934204c454049a993522724093813303dd272656c8129139126a65548a8b025a26a24dbc4530a2926be07f8447029926764ce8ac5159604e44d6499d933a270409789ba933b04c40968afc92fb25f445f499b8042008c26c499799a2) (ReplayFast.packedGroup 6 0x248c10585c086470c8c07243b7997a20aa191c323008e0edc2058275197a174c40243b7876e0c8c20582750aae15e41eb82d107e60a7c26486590cc212a42db858d049e06a414e80850d2a11fc4354557808e155c2e9c2d10af10ede1db83e5008e010c43e82ab10be09dc4118c05127a248c49f85c191ae183427988df095216dc07881a90963012449643b781ca15e415583d7081609dc13a883d0a621f5c26583b71925102e12c895305350846074821085570aac191857311ca15cc258840b008d12c613481c10d2e12c22cec5850b390c8e19185788aff177420744cd853e17042da432386460aac0728047099a176440944cd917a0f5c1f9829f0992196425485b70d1a093c07881a9134a012404284f308fe21bc2398949116911fe0af828d018209ac4838be101322502191c5d3008d0c4e2db896885570aac06f857311ca011c18987b4855715e445e804706461e6c42484cf05560e3408482d1110d0aae02383d7109201ac155829e843b029410e42ab808e2374025804d0bb2204c42486b90cb2196c2db868d0b4a19d40d489a519b201f404284f3095212ac155886f0b0e021c152857f099a11fc26f45dd8cb216dc29a458f87ea163c52345d3904622b2211c3470c7d0a961528422811f0a94047457f854a15fa2c3c2a50b0d03a615280e88b3b0a943254585854a16122abc82311250f761ee84fb0aad166e5b782bb168108ce26782328a5b19643308695120912c632c8c9284c7098c25844db809224da205c5d910550e36649806b0cae179c0cd434584be3192191cc53109106ae08b81ab00c6242a189cc5310c10a9e1fd84cf00de288c5f985dc808f011c37380e1054d0aae2db80f1009209ac47f81c912cd0a9e15383f30ebd0a9e155875f008e0a9a159c15f125e0acc26580630bb90aae155856b0ec10aae1ec80470dce03043b183450e120c4c14f87250cb2198426485b70d1a163425481a901e22694042804909e623fc37b838d0e7e301419182ab0e310e362b98760868b313c3b1431387b20a7c32c868d134a13cc2db80f1009206a404284c909520994632874f080e248c4a48756808f011c2b685d30ade011e1fd8763008e0c4c3af433d8c1a2aa2189c0e30e7e09e4344831304f209940b3869f01ae0354036800d17dd011e0238762801b16dc346800c808f0f5c18981670d3e0cec38c829f0992195c32c84a9173216dc34680f1009217cc39f898b1716011c006433b84fe01bc626431386761cfc1898c510ada1d7a19dc56f06271c243b183130e7e0f942ce43138e121d8c4b08312801b0a9413283e5035203343138081001a166a189c0e30ebd0aae4288732855328141e141838382060a153c0e10dcd0a96152833d05220e3415382a908150a96155833b067a0e3415282a70d3a1b341d286c306261b1415a84db0a3625ca189c33b0d421afc18986a285570cf414886a1071a0f6415382a90d56103432b82ab068a1aec205c6a714850aae3558257071a0f6415582a908162f1219dc33d0a5a14bc19d418192e2060219dc33b0fad1aae1f9838c8677132c1c683d9067514b6296838d0d560fc42b586ad046e136a356c6a10d82095c66a838c8d5715ac36746a780c62faa352c3d917bd0cf619e86ab09b60cf42a6856b0d591a86296833d01be15bc356452d8a9a136e1c683d907e6136a205c237184d0cf619e80cf0a5a153411b840b0d4914b61c683f50a590cf6067833d122914b61ec84db89b62eb228dc029075f009404b438d867a0ebc369856b0da10d161fb82ab054e0aa45f38641071a025404b838b00c6146c4658344877f0a2c29c856887730d5c4a343af867a1a8419e83b90d921af413283e50a9a0aac15483af0fae1b4429785310d960efc35b43af867a132c368833d00861ad449186c707720f942a682ab054e0aa429686cb07ee0eba296c0a70a590ee619e86a7067a1b241dc86bc8d930cf42b986d08c6b0e1c59f4623974207a22a5c50b0c450ede32c865b0d1a19d42a583b686770a7c31a833a8d3b1b341d186c881670a4429f80b286770a9c15483f306751a6e1488a428c0f0be45b143af875e181a33fc0c90921162615e843e88171ab40348588877f0fdc13a840a867b15c419e80e10d550ca615a832909e618fc1df84a9162e30ba19ec56d06790c4e15282a9186a0f8c1894589854e0aa41fd8bf501ad0ebe2c4833a867b0ebc1dc83fb01c6153415582a705521a6c1f2833c8c7314fc1ce43af87f60eba1dcc3e505560aa42a683fb07721634554440b8cfe0ee219ec069067a181a1d8c4af19b10c462578310875f038c35286c104ae1a72119c06b04ee0fcc1d78c29053e08cc601865686830d041d8840a81bb01cc06e46018c7224a226dc2a905561802264c26501e50ca61f584db134a021434984c906512a0613b8c2894bf0e1c1c18a58866f0cdc43b49c783a62a024d3c9a7138e04a455349a7824e04b44d34a5d82be06f251ec245179125e625789789383296452f838314b926ee2368547092100c61b18013006126be29787d6896312c44d446118536184431d8cb693530f5c5d1497987c224fa4b0c3f3189d257e1fa8c4e92a7184431d8c92847701a41fd823a8abf0fbc2af42e9890200cc17440358ab200d2018c08100610dae171836a924310040568920887f0f9c21f426d84da))))) (q (q (q (ReplayFast.packedGroup 6 0xb7c0158171038a04842b9856f12e2009c0dc811f13ca124421b87b500921e1c24489970d420fd420686590b6e24c4205872a85bf00fc3af417182e2047416f417782ee135216fc171031314fc056821e82e31c2403a8171003a05c40228171094e0714203834d003e02ec1ce8121094e15cc20085610bfa265c3258a710d3e1c4a0b8c171031200ac2038349094e07141348303027a016c2b783da831305c425381c502a2121c0a480f901f609a4150873f03121004055839883130b340b8c121080e0d24384875f0dc200ac25381c50e4a0b7c0b880fb00b6062216fc2bd16fa0b7a370c7470e2e0a9c370475f894e07140a8814901f626ec392875f0e3302ac1ce464b932a28422f9c05b03061c6224bc1e306c621a21d0c12f15650e4e03580690f0907ce3cd849282ef05843d1406580ca1612090c4a7092e05dc081812103e5061e3648ce28243125c2538177020606bc0c1828302be09a4200856101560e6c1e5821f0d69040e62381211846311c23b81030b820d5c01580ab0309040e0e08c23188e060c141815f04d2061c05581190056040c0c283cb0c9505de24b81770a7e25aa0c2c4010ac20e820bbc4a7092e07040bb818302be09a42b7869d0be6016c0c2839303b1180e0d7821e82ef016c0bb44978ee2125c3b184a70c06010406f807505461efc328c02b0ca218e605686388f7f267417880ab00591ede4bb8c9e8f6b1114471479b859611b41ce47718ee2010424b4771894e0a8c24b87630e4a180c57c874f0f6600ac58582ff0892336a360c40106d9180e25387630e4a037c3cd459386060bfc2248c42892f129c46a8593094e1d8c39284990ade100424b80df0d8202ec05e801f003a0e641ce85fd06ae14ec2b083d9053e19643468c5f0952336430185c1006a1ef43b88aba892f101c1a584a70d821d8c39280df0f36125c57c479b87b21e6a24bc74f0f662c2c2388497089600dc09989bc8f6704e44de479b8f8a163c3b94763894e23543b1401b8036007c2fe4787838a02ac29b82cd0ebd14de20085fc816b14fc05a85368ec71e1c02287628f0f129c05580bf010a15bc25380df0e4a0f6414f86570cb22e642db83d9019606a411788ef0f791d8e3b18593880e0d2a29bc11d043d06e620082a1038a09a466781510b2603ec364811f037214da3afc02b0ebd1dc650587cd13dd053605580bf012603e42c9898d029a00ac5f2839c8ec7129c0e2803f00ee01241ec80ab053e02fc32c80850fbd1d8620083988ebf1adc23781508d6f054435b81488be7016c2f945378a6e0e823abc42702051d3e5c38af8825300dc3a789c502522b523a7c13317f50d863a7835f06c202f451c474f969202f41b18a308dcb1d3c3ab86e50ebe049c4d8835f13711d7e4d5835f13451d5e099812d151a2a241af8a828e9f2a843a789a70252270a3a7cadb15ae0d7c568473f879614da399c733026a049c5744733965604ac56a47258ae6129a38cc1c102be09a44f185f28e13037c25346f7884a2e4a373c3cb0d69130e141815f04d217cc0c28bcb0985180e63186028dcb269c4da46c18546129a0c2c18b08a2061235ac4ef04a114de1ab84ef11f512de17382e113990fb63df829e846b0fb411a44a78d82101c35a80e50d3615e406c86bb0a6e14ec1de84a7096e058456546d381221792313c47908da0c0a253c0a70d76189c1de83c90ac214ec25b84a715951b262b086c88da30d4c1cb802919211b3e00f80be8d9b11bc1ce46cb87de2b2a364c10b159d1b1e5ff882e8d8b0f6414f86590b6e20bc45c46c38132058a294c58b0a521792360c40701ca0f6414f865717ce0fcc34d8063014e14bc3eb839d09960b0c1a146b5880e1ad407246bf81560e6a35ac6b50d7b0d4c34d86bb814e100c35cc02507311ad635a869a8d6f112c24846b58126263a356c4070af11aae29780d98d36009406c839c8bbb17743ad46a792461da2351c82f0e411a8636d86e512461baa34fcae7040a2ca234ec15f197d192e2128429084e076461c463f87ea2622313c3af0739180e034878689f721cc46384fb11711786398871f17ba11ca2eec76909f61ca22e0c4bf097210c2244c3d707a61d72208cbbd08210b7e301877105be2ce2146c485091210c206ec28d01b9155e666810a89e30ae45ed44e986ae13c222aca1b18aa338a109c35307d6084a1edc185031211141ed43b781be0632155c20b0ade06320ebc11703ad096e1a382b505fd06360c681ed8ada082a0c6c18d03da082a0b5c5e104a609dc0ab816b04b507b62b588e4831b082c023818d0ad60eda0c6c557055603941ec815f041609bc023828f018215ac12885c10982190c5ff84e907b2057c5c78b8d009202145e3818d037e11540f68c310a32177464145c187b20a7c32c85b7186a2362155c557008e170415545dd961e178a2e0c56b0415155e105856b117d0aae119886084170aac071820a88ff04240cd420b84162304105804708fe252c3db447f81c20aaa205c25d01990aae10582ab0ae623a2155c20b11ce23041558c510f6d0aae1ec825707e630a413a889f05a223a2105c20b01c60aaa191c4a9161d0aae10580470ae2038445f81a70f69082e10582930555082e02382ab0646082c0d387b284170c8c155820b11ca09d4168889c8417011c1f2804310fa096414d893d127e) (ReplayFast.packedGroup 6 0x61e60980b38166061c10180df1069080e06f884d07b215ac427820305be0fc411942038e2a32f43f54181885a2052059c0b3030e080c0c082df07e208761ec840f0cb619d42d2865717ce179c03584cf0f2a11940cd84df09ba0d0c0268435026304c433841818166061c0c0820381be1c820c0c0b3030e037c0c041fd858e133c1a1418199561fd207fc2c516ad02ce06f8181030e02cc3a180b3099e09ac0fe809101fe1cb44b8856b12aa142c30f87450496327413281c90de604244d48665158e12a439d831f031503fe13580fe816707f405987e509520f642678bc28167080c0fe80b3031a0fc4203857907b2103c32b86590bce0244285867b193a22341bb87d483fb02cc0fe897d0e8602cc0c683f10406222c03584cf066608dc2088c971782195c2f68679009a2f9c0cd84df06820d0a0fec0b3031a08742b58b8507e207f41d188bb046719ec5d641fd8ad62e141f881fd0e8a102433d865883fb15ac5c283f1191a196c33a865717ce179c32c806b0cf622342678233192e2f040cd834309be01341a0418181be061c090821d016606341f8856b0872060422a8cab07460e944118811101a152c1be418187b210e422a8cab0466323403588dd0992133c3ff80050cae196c256838d17ce19d40fe40b3815a037c059812182421d0a059c0b3014e02b406f856b0a5e071c0c0872d0ffe1764446447f81fa2a92191c0f119b2012419144559956206221cc74504c61c0a1f7c8bf074a22a21bbc06b06cf133c23f4365874633021a0c10918d90cbe34f8a70846f18ec3188340846701ac5de8c8c83fb0d0c26f81090ce103fe07f8bb8830f142411988390a1208cc38d85090466061c0fe82df07e20f6414f86570cb216dc3108c35171e216402483ef0c861304279851110ba0e8c1a88367055a0cbc18384a7046e335a0feccbd0fdd061e284823310ce324c32c86610b6e1634144868d087213cc22a84a90b6e0f5c0fe8b8d171e21040428049030e23fc3e2428999861fba12cccc3106108ce2b5825904660b7c1b2883b185609d416888328467096411986ff0e561c441bb8baf02d108ce12c8233107617643f342598a1a0a2412c83d705be0fc414980f3081e12a432c85b70d1a26445c68439039202142798c9c8513143416f828907e20d94421850f84ea335a1b2c3f106c9143610e8293038e1424286850f04160fc46158c4f04ea1fa2287c527014e14bc4d781810996198c3f4450d8e3a32f43f8450984ee095c308436584ae0f64540428984d6030414481d31946142448b852a80db12a41b2400d80da0032195c32b181a0ae43224503896e2752278c7d70a8e15e225dc27104a112de25b8486896b275c4fe82db13a10ee6123824b043105ae23b8500818f16dc5d880c7076605aa0b1c163096a12ec3618acf0a060ee20b1c3ef1736093c365850f09a6058a1bdc50d09e1093622183ef09a2134c2b080990a020d5462d85650abe0dec1268070841f0a4c107887e898712d425d85b082db055c0b4891d02d907ce0f98498841f255c3f1415b85162572074c2650a9a073c04384f703c613e42c0820f02b603a2259c3e515e903b656783b881d703ac076817e894f0fdc640448384ca120a02ac3e30966015434283a8893b0f8c5c7448988322caa243cb4316da0b8c4eb4477860a11bc17f408f8102023a22ac3d70bbd0b1e163859c83fb074c07f826b03f910de6588a0887b708bc06d43d18c8e1ffa0d5c285038606aa0fec68d0b6e07f207fc26b0516074c060891701fe16c430b4241849609040fc42b3837e0aca1cdc8f303790e5e13a82790f210df64598961101d0db63468376869b09d46144339869e1812131c4cf04c50c4e659882483e307c442b41d7850e075a172c2ef0c0d0b7e05682aa83d70a1c0f542a185460ce2121c49d19c906e613c8b4c830f09d43aa418584ee09e43c2417787b2095c49d414d84d605320b4c27707a104866558816820709743b540b585ca05a2056c4a7016a048405681770206060e200836d0a7e180a0bbc4a7016a0484056853f18fa17ca09ec0ab0d710486253856f016a0a0c0e0815f027a040c09083cb0156064c01281848243129c06f806302420f6420080b503060a0c0af82690d6a1a74276839b012a116c05b837d15761a8209ec4a7016a0704134813d02ee1a7209ec4a7016a060c2b7812101be0fcc2b983d90dd204f4200818700c62aec2768b4e830f129c05a81830ade048406f83f30ae60f64374813d0802308c2b08c91012a27ac39b413d82420f6425380b5038204f413e863f00c6016c261417780b6090a0a6c68d029905462378396827b12242f0873880df01bc38d411f94461c6a05ac4a70ae6048408f8401016a194414280df080e2f340a886fb0036267208fc4a701be0a842038bcd016a04842b98401027a1bec0c38041023e26740bb80c9056e124a0c3c407132e0d2c5844177933a0324249844708961b943ad4171947604bc514411f880e047a0a8c4010932032424987b5088e162c02d414d93320c4a09ec269080211541b6853f08ee009c0bb84d5193e1d5a08fc3490e9d02d605a82df008a05c416f84a7029a00ac0e28269004e06e408f848d027a05dc0c3414d82e20b7c25381c5122605240a880fb090e07142b786c919c632ec3c3814c85bf02d416f801d094e)) (q (ReplayFast.packedGroup 6 0x272c32c85b700a6037c3514053808e272c330858d0cb216dc03f882f0dfe014c38f82d10e5103f606f873c81df037c03f818d0e420d943fa40d1814223e203fc1db00fe02cc20380e50ae6076c03f80b301a2061c0b981db023603461ec81db00fe061c068820301fa04dc0ed807f01de080a09bc27f06b60fc40bb82610ed2023c32740ef8b1e1c32068c1db00fe080c07e81870a221f94254856f0276034409b816d01de05ba09bc26d06fe0fbc4458137086e191a068c56f01a104ee0ed807f0666080a07ec1db00fe061c1f8837f016603f458a813b19821ba209dc1db023701fc059877c81fb046c1ec81db00fe061c1bf820304fe03f40e9813b02ee0ddc19a89c90cb2198404a85b70b1a2e740b480850e86099c3db4177995225ba09dc3d906fe17844c0870c81fb09fc1ec837f01fa32f41bb89c901361cda08dc1db00fe02cc203891481fb09fc1bf85e11302272404d870080ff24d42038c01080e24d403f828301fa15cc119407f862601fc07e89350236082c09d817387e232cc374413b81fa177a08dc07f01fa24d415583f1023632cc2b786de823715bc3bb407f827608d403f80fd126a05cc11940d784fa2212047c68b0d262e642de80d51732153406b80eb011d03f61fa8ccb126a101c600813b01fa08540f58255080e04ec07e8215032a082c32b8b990c8e19641fa811b0ae605da0cac091042606542478045181602fc1ca8349060506ae295870c81fb03f41fa8cca82e707e415084c681fb24d42038c010cae2e6403f83f5126a101c07e81ab01c903f607e86571732196403f825507ea04ec048811b04fa035404a803f017d046e346864f08a903f632b8b9900fe0fd407e81ab102d03f6120825507b201fc09d8173051e196434686571732099c0e182a10416191c40589a50702336427981d5095205bc12780fd0862046c1c642a1838602441a9840103f22fb4001c4a9000601c2120c6590b6e195c5cc807f04aa0fd412081ab04aa19642db8241098e195c5cc807f027607e4155864710161c0429a8800848320643818535101d07e6048826708360904150816f03f22e7c07e81d5013216ba150c1c3051e144c2828099023206d2120c3a90a0a0902141c57701c909561fa8935080e332c6008255027608d4155826d0cae2e64323856f197a1cb212ac3f50d4a04ec11a826d173215bc0bb42338eee25843d0417385421c0a0b1c255185104ee09d856f0a0d04ee0b1813b02e624d436b417787a2204a0b9c17307ea04ec1ec81db04ca05dc13c86530d6208ca11bc2650b6e1a3435780ca82ef04ec0b1870d0ae61c0a0b9c13b02c61c3a09dc9610276058c49a86ea827705cc09d83d907ea1034330858d02c6331c3a285730ed105ce09d83d907ea08da09dc13b02c624d44b086ea8277058c0b9857312c205dc1d183a718a2230409d88aa845f25843ae417386ee149c0b9417798a222ea0b9c3f5132e1cdc285804504fa1da41b6864e82c705dc1ec816307ea103432c85b70afa01a411781730822032c04a802f0fb107de2b980e482c705dc1ec81f708fe32f428680d104160a0c0b184cc83ef05dc1ec8cbd07ea3144154820b074620444138267081e07dc32c827d12b2200a154c5730a4e0a8209dc13b0a5e0aa433e417782ee15cc28342a9924e02620bbc935197a1df20b1c11709b101fe285807f01221f942888c4103f501fe2858935080e01fc0bb86e90e1a0fd460882a902c505de285856f02ed058e0b1875282ef01fc1ec817707ea1034330858d0e1a331c3a1417780fe142c25389350dae1b7c4c386dd02ee09d40c6896d02c61b8a03fc4a70a9601fa2f0c50d10550346628881680ff034401789350efa013c03f8cc28bbf24d43be450b88fe1c344b0876888ff142c283847f0a9732f4295c3d9099b1334404450d8746209223fc26708fe0342285c9350f7a25843be447f83a61eea1bbc40718210c4e1498506854313343ff417787e20a840bb83d9081a195c5cc8647111505de1f8827902ed0a861ec840d0cc2163414e877719821b7a0fbc0690c7d034649a8407122a141c151847f01a200ac4ce849918ae0bc409440d18a0e24d425380d1012202dc147840717fa0c4c200847f054207dc1ce431388fe101c10583f306ee267462b8313137d0dde203802b0542336c4808a5506270e8c1898c1085430ddc48882a081a302fc2838407126a2ff414782a301a2263c0138cde88ff0fcc37d8cb30f810dde203834b08fe0dda283c40712a1096612c8768894f074c283447f8f662c2a22ac7391966202a21cc6970b8507ae29881ea8837134c29d8ce283ef158431e81f688130ef420d43ed94e20e245ab43a9849611fc5d4438d8496075404c81b486fb2d4c1c48a6283ef07dc4954341891e054a0c3c1870555098e187818f0b6e1a341d48cd90e1d061e1a08187063e02cc2b9856f06fa02b4131877c86fb02b43758cbd0efd0dde1518af886db1a2c3498b990b7a035448481a886830c7c19ec3d907d90cce64d8a22863f080c19988350ae60c7a199c0b3040631443c0431f9072080e0c38573040508ce3448b8b0466035a101c187040602cc3c2826706661fbc16f83f507ae0c7c2074333998a1c6a18fc6570cb22e641c0864703a6210211bc40d06da1962119c08f0b6e0cf2047c08f0195080e0c3856f10cd) (q (ReplayFast.packedGroup 6 0x22cc065884f01460372065c3eb080a030403f806b099e032c66e82b51155048e28e859c8243196425485b70906102c1e484da82371d141a2873a81ff1d1408d873c815b014c0d581c3015a03fc1ec8187098209bc32182df07e2094c203840f1852195c32c866104ea2f9c2db858d053a08a42058049126e0c1c18585010242065421087ce8243110c48c85b100c632b43eb40ff8356070c0c380ad00fe101c02983d905be13041f8840f0cb216dc564840b010a012449b83c902ee178c18b80ff115102b60d5805300fe048412980ad031a0f6433b86590cc216dc2c68553024632bc61a8897035a2162091c07f015a063433b86610b1a154c32b8be704a60fc43a9873715021c6c1598122824302b40c683f107b21d0c09088b0838706ac03f86c500a60b7c1f8825307b230a413b8275081e19642db882f10ba226c0d6c073123103fe05183af01fd06ae03f8c12815b02b4029419584ee25fa0c9c52d081d061e356807f81be15bc03f805304d20b7c0e083f10ae6061c1ec840f0cb21a5c3de418f925e045c4fa418780a60b7c1ec83f1081e195c32c8b990c8e01fc0298269038215cc14281730ac225ac34b88a482e7057c0e0819282cb16dc0c1407f8ade01fa065c4cf0f2a059426e8049060e12a458783ce80ff037c02981730196061c2b980ad04160fc41eb857f063e046c12f807f04d20a14203878510b221742078c4b0cae196432d84a9173216dc315864701e2060c420804910aa320c1d282ad05720ba43e281c50316092c0b085b112b5061e2b9871a8197014c0b9818707ae02b410583f104ca132420784a90cae19642f385b70d1a03c406589a500920214279818f0ae60f5c2c7878d194223fc1c9879706ce1dca0c7c3f107ae103c32c868d134a09942db80cb01e2012c026865717ce132425684ab0b1e021c27b857307261aa40fe4187867615cc374417382e615cc433417380a602b410583f1043a0cf437540a79176029c43a416f863e248c423416d8ac21afa07fc3a501fd05a61f2823682cb0fcc4b140ed885203b2082c31f106d01fe0ed820280ef09ec108405380a605bc0b4810500fe05941fa8077078619642db82630a6a05b203bc16f00a601dc082816902ca0fd41ec807f0fee103c32c85b7081615cc410416d92521ff20b2c77f0ef2208c36b410582d20f640b683eb02de01fc08282b5196e19642db868d02ca060c0b987fc83070ad4564840b010a01240c185ef089a05da082c10500ee05bc2b9881c820b05b4029816f02ca04140b4820b0efa24840d5410582ca014c0b781690efa1c1432c868d0b6e0b4c03f8407069609641328c4b01e212a4024810503ca1fea0c1c5ef0bc60d5428b41738646120a0b7c17312be05ba0b9c16f07ea32cc0b281690ed105be0b4807700a615cc37485d90f7905b60b6816f00ee15cc412416f82de060c1fa83d302e5060e0b6816500fe1fea0b9cca7105d05be0b6805300fe029c3ba416d997a01dc0b6856f045d05b60b683f5196605a403f81650d4e1ca20b6c07f00a605a465e86eb12461b6a0b4c56f00ed05962b9807682c722e415788a88277188c63c4123960a1bea08dcc991395034614785311285029e1ec86c680ef014c609405f8672120a029c0df080a014c02f869b014e0d4c35c405f876e01fc09182710236017c49a82910182101c1a484c7038e2c34584818f00ee04ec2b080d1162602941c38a52827713c462f407792ca01da091c9350236017c20383490ad6071c41089e68237037c02986bd126a046c2038579080e01fc029816f04e20a44060853100b213b4091825102ca24da08dc11b00a615ac1db807f126a071c09d82b500b2058c2618b0f17b20dec18585b082c715ac14880c102e6156c0b6413b880e0d2c58483a507de142442a411b880e01fc02987d7076e0a44060813b038e028408d809702c606b415a805902d22dfc0ec416982d209440b6cbdb0aba2c3a08dc407076e1f5c050829106b6030401480b702da05a42f7834b023505a62ad8168827704ec0294177961e2fb20b9c61909da0f520b7c7d704e20a440608579014205a416881d882db02940ec4169957a094209dc7d7080a04ec05b80dc82c70ebc1a58b0316260e24529413b89a613441268501047e0de462d82b9013104de1a98403014e0e646488479018216ac185850117b61aec038865d047a157a090c601081d046e5848b0316260e942c140fd94a62c241c28b0281df29d45ba838516c1014e02980ef0276014c07e80ef81de02cc02981210eb60f6408d829e82431aac09040ef80a603bc09b813b81be204209bc05301de03f665e80fc81df014c03f81210d3603bc09b412180a60edc1f88121026f1d6c65e88248243014c16881211966143c401412187b21c1c398827502c5014e02980df026e04ec3558121109904ee06f869b00fe03bc3a18cbd102d04de1e981370d8e02ca09bc053014e1a6c1e9807f01de04dc363825700c6197c1e9807f07e630a413a81830fe504de0538137105e16dc306855303061cda09bc07f0e5103be06f856b04e203ba08dc2530cb219842db858d195e0a22077c29105a219f429781ad0dce31d2029c053076e0fc44e586590b6e20bc077405380a60f4c03f8293031a0fc41d189cb0cb216dc417825719821fec03f82d1069a1fca029c07f008e) (ReplayFast.packedGroup 6 0xaa412e80dc815b15cc2b7826906761a5c154885304c502962b9822a80cf037c03380af0ae615bc05280ad0d820aac5e68073024a0cec059822b03ca098c4b783e51246208c2e18283066a16dc34a818306f22bf2059c12508fa12640598267020a25bc2e1819f126102ce12f84e103ca098c19a896f07ca248c2e18165050502b605280670502037c0578565099601cc2b78573024a01d417c855112562f345018a07025e0794115833b03361a542f440a5814a15844b540a5850205ca033c0ad00ce037c2b981fd038215bc039826900b6029434b88230b860b7c2da826e814b09a424d80a50ade016c0af81c10ae602cc15582a90872191a059c285015e09a420086e70d921afa033c067015b15bc2b9833a80cf037c05280e9124601cc05682850ae609a407d82ab03ca07f40e2827f00ce02cc4b740fb815a24840c4811d041503a605680df0ade0a14057807304d2099c1098229020a019c0e2827f144602ce1f282650a9a170c2db868d126203342aa80fb009212a40c5815502c216c42e340ad81be15bc2b980af00e609a40fe81c501660aac15480ad023503761f280dc815b0cec13181e500ce191c13e83f9013602b42e185c5179e056434685f7011603a44d240b3855201cc059811b84ce08a408283e504ca03762e484cf03a201242918ba28167100403981e50676208c4918335050614a41a98075069605b463140af808601ce08d81f701be0dbc10e81f7052210141a6833904ea095c060856b03f215341f28187015e0a5414b82990b3e13cc254860b0c1a01242fa85b70d1a06a40428949016609ac64e8be1070205340e681c90b0201cc06e86d50279061e0fc834d067209d40c3822704060f9412b829b127a183427985b709fe32721b7c2d103ed08761b7854f043a09b40fb421d869a087413a85730671087610e81f701be0ce4259836f8ad607e21aec82f17a20f72057c3390a9e02bc14b433384ba095c11742f980d201ac1a2428780d607aa063c253009e031a136c0df0ba5098657b8385149d08fe021823e82ff09d42a98223039e167c30583b302fd092e2318682827b025409e423f845e0a1c49182608197095c0654239891e0ad4180423187c232d4348862f095e2b0c18486930b7a1f741ae81ba8437124c23b8498843300dc5d5894f1365077656785ce838f12d44fe82e705ba2d620d7ca5f164d067614589a083332b6c09580d080bf0f942a6860b00be18320abc239046217ac0ce413d82aa08e41cd41178dda23da06ac3c7079604f2057c1f9095e0cca052c57304c5014e10d824d014a071c08d805304ae0cd402880db06e216ec0f285a5022e06240ee80ae819709dc25e40af831a093410d811b00a6098c13c83f9159a079414d860b17321d2406a8063012a032a052c0e5049a095c10d80a51232018c05787d7043e132c08381af03ca166465740af84362464039824d04ae086c48c8063015e095c08d828303ca010c13b85b9045502be2bc821b0a7a0294126828b04da014c2b080af0b6214042218643047e0dbc10c81e5020e09dc657860b0bce06640ab8214815f2efc12580ae8437086c0e3c043023504ee0ec813b038d083e17c82be80a7014c107433780a60cda1bdc05313350de60298c7e844b014c112421b80a6086a1bbc05312190d9e029857a86cb014c5f4434d80a61cd21a4c0530fd90d160298782867b014c432433b80a623aa19cc0530e810cd602988da8667014c3a8432380a60eaa18fc05307590c4e029883e85d3014c43642df80a62252159c05311210abe02988888553014c45042a180a6228a14fc0530f5d0a260298898850f014c45b428380a6238213dc0530f4909be02987a884cf014c3c5426380a61ee2130c0531189096602988ae84ab014c453424d80a6230a120c0530d6508de02987f8846b014c43c423380a621ea117c05310e108ae029887e8453014c440421d80a61c2a10ac0531059084e02987c88423014c3e8420b80a61f6a101c0530df107f602987e283f3014c3b341eb80a6212a0f2c05310c5076602988d083ab014c46441d380a61d2a0e3c05310ed063e029881a80b706fc02d818f1832126a0e1c993186d06f609a812f151903465798ac1024e2cd202dc11700b624bc0df80d10f961ed44fa40d1837e016c49781c30f6a06f411f846b01a212420e1c05b125e06fc0de823f120506f60af8945178d06ae1ed88ee832b14ec2994193888a223a0c3c0530e821cd4111872682df08f4616400d801a035209dc05312462332098c2b511e215641b941218a0612dc5c884868237014c3b240ff80a6233a059c0530e4e02cc3b340f384a604ea065c287022e31f41dc85610379010e0298042816711cc3ac403b85a600ea056c25f0a9a073c115868e814f0b3c1ce407f8b6e09745648c950b0d014e02989350355014e02980b30355014e0d5807f126a0f6402982df07e2064c1ec80ad00a615ac12982df07e22a0466b827505a2210a03fc07f035602b42b580a7126a09741ec80ff00a60b7c1f8840701960fac0798121081d032e02982df07e20d1408d80cb108903fe02982df07e203fc0b780cb992601ac26780f30cae196c46e8465095a179c5f38675009a066c1a1813109bd029e03f81db015a014c2b583d905be10143a2829f014e195c32c865b17ce16dc2d286751252)))) (q (q (ReplayFast.packedGroup 6 0x31ec4fb40b3936602cc573424b8496276c0598b7084cb2b745a3824b141908ee2ea85cd01ea08ec2ea85cd187a059c07a800f04c627140598b2884c7078402c89e884bf11242468253028e07da129cb011606067c584423b98122c720e9c1d31601079e56381e7028e26ca110c0370012055c22c8b1d163e07060e089c4843b08f420e421798b2081c23384e30a3d07160e2821684371e5c45281a7111507160e289cf033e274a0e2c1c501662cf210bcb5116ca07044f041fd891a30520fbc1f7168227340e28b3883ef07dc05981c116ad07de4e8819f13a906b60d68b4483cf2b740e08ade83a726f40e08b02835b2d6c0e089d882e71064090415796be27740e08b48820b2a1c2e78568818f2dbc5bb81c316b5002601b8009002e2732031c42705720c3201cc07303a607dc01c80e51232018c3f08334807307dc0e9807300a608ec0e98039035a098a027c04f042900e60e980730af2031c32184f300a602bc0fb810504ee00e2082c1d303c900e612b829d0c1e19d42d2860d0be2182c5f3806b099e2e240b9807d02ae08ac01c81e6818f074c02981f700e60a7430585e7018e09dc03584cf18d60852063c1f703a6014c03980af04760a7430785a50c1a0d24082807303ee013c063807b12360d120fbc1d3049907ae4a881ea83a70b44072400580d6154c30786750b4a182c5f384cf171201f403d84dd02e610d4002867082a71064066414b86d226da0a4c62f023504e609c8a1081df03bc1f683870706299a09cca0f070a27da05cc0690f3d02d65a58b610382277a01dc1f10125009e17489230511002e2ed8648800302e44cf80b5147e2a3c000820514fe00ac11040018172267c5478027153204e454b819b016a28fc000803b0b2216543098bf10562075453f8385042d000605c899f004e2a6454b819b016a28fc000800b152204b41c28152825b16cc0ea40278172267c54b8027153e0dec549821d152e02e44cf8027153e0dec54980b3152200ac0a48200804f2a3c05c899f152e009c0968a7f04be02e44cf8027024a2a5c0a582ed04a62a420a5c0b90442267a013c0b9133e08840138ce10172267c54b82ed1522002c10d803b153a1654223854517e2052c0fe40278172052413280b90682123405c899f152e009c54982ed1522002c10d803b153a16545f881d302960d6c0fb42658172267c54b825f838a085e0158a92816b02e44cf8221152e02e44cf8217152202cc05a8a99043b0bc401b42178172267c54b821d0172085c4cf4221804e2a4a10ec1c500522a4a05ac0b9133e2a5c0cd847d043a2a44180802b016a29fa10ec0b9133e2a5c0cd8217804e054e54982eb006d02e601b8153152e0bec17982f715322a4c5488367144202e454b815305f62a64179825d152502e654b8385017228fa0a9c85b152e007c54981c31532067c548843b030e00dc18b893303b2054c15541d987fa16aa0a9cbbb03b22a5a013ca97038a009c01b414b89ca15140e9835b0ada1452013c14b15220bd420c8a97042e0e1451f821d005e2a6454781530272009c0fe8a7f04be19b41108331016e288212fca970bfe150c54e4217843a2a5c10b862517e2075212ec45d04ab075455a81d083ef13940fb421d953e0dec54b414b952e052c1bd8a9e82970b0c01782ad06022a5c0a585450439052e161802f055a0c04236800b152e0954092848d06d600ec54e859109ca30fc0a5821783a211842b08a9a82972a5c1bf83850a8228fc10b814a84ab0b0c01782ad06022a5c129cab9043b2a7410dc35f0882186c5f881d283ef02bc28c41af938206bc5908389166506be1c281ae82c307dc0b0421398422ab40628be282d70a7c2b887b082630ad40988373061601040b541f783ee29dc5c041cd839a1dca107c6df0f32208c3d0420b839a1bea03cc05100d201e42d085a3173216dc0d5420396be2d240cf8b7283f30f9c1ba418b84d6062a0fbc385070629f20f6c37d167507661c2801f15250756169832283a70b4c18f41d185a60b22059c2e30165073624080b2838f0b840594033806602ca0e2c2dd0165070e16d80b283830b6405941b385ae02ca0cfc2d50165066e17380b2832b15240e1418f81b215e2076c42f01d9061e224820e830710040ca408f87ca023a06cc5710a5e03640fb417386860ed419f416d8c1230120b2ca55070a0e0c52b416196d62d94537839d070e07b20acc46d064d05365288a55070e2c1a0a2ccdd016501be1c9806f0dd104f610d812182420c14059413b828a126208ecbf90bf60c5c2d540ff804a06ca074c2c50165033618181c7016501b61f583e504ca16dc3468483019a33641e4806c816702cc07f80e904a9046e028831481ff038c07f81d30bb215bc0ec40ff80ce063a07dc353093d003613c84b30c1618345cc800c816702cc074c57101d100361fd8279001a1bd2059c0b303b215ac07440b38a9e03ec13a8279016609b413d40fb866e0f942a7825303a6010c4bc813b03aa24fc14d83eb0952183424185b70792136c07840e981d203fc07d856d11a503ee07d874d0f4e069c45440fb81c603fa074c0e101fd037627784ba816702cc44180e3056502ce39780b312961e3a059c0e1056502b614783fe814b2e9c2298c8f06d20c2c15e406780ce037c057807304d215cc2b78bcd014a02b40f282630676) (q (ReplayFast.packedGroup 6 0xd4004808907f612a437b81931166027400b8cd9008a0db436080d68013021c06c805100c200d404782a707f6015438a870d02be02240c1828f03261d1404e80090d820ec4396827d06d9023e02884a9023618b43198b990b7e06aa01ac08700c2014406c8035005e01e645880790e8500d601a89fb024100d601a8353011b0b340a64035806a022c1a9839f029a156400f8157011900d6030808701b212a401a82bb024222c40b188b906c2166a030c06112960142030c14100a2022406c84a900c21da2046c09701f5018618483fb07c6095c13c8097190e33640dd8231062202141b6834f011e0ab403081db02fe14fc046405181b201fc04384a901aa014436f814101120c2409186eb0622321c156808502fe05ac01a814880a3035406c807f010e12a4044820f01ba01443d640dd90461eaa06ac0d900fe1ba40a880dd02c20b34033809705fe0c6419280d5079d058604b80bb003e0e6206ac0d5121d054604b80dd01b2052c0a6801f02ae01c4090414d8ec202ec066414b812e005c0b2815081bb036403f84a9012e0f241e5835306ae053406e80890f7a05ac23d8c8706ba012404280e50bf6052c0fd878c829b01fc1a9816b01b2021c25480350246022410781498dd201440a687ac80a301440a4414d87be321c49c835d127e02143c489c7072d052624e847b0b76052437541238112131a06ec3570792036403f84a901ba0b2c40f812305de039458b87bc824703641ab881f072201fc25480bf010a048a06ec0ab01ba01fc1ab80d9095202fc0b08085103e048e64387bc81bb0d4c1e583c901b2021c05e80bb008a0e740bb861505fa113c04485630c721b245678123094207ec06e408d8bba0534046875a82ff0d4c0844177888a07ca0b9c097143105863cd879282bb005c0b286cc81f7022c07d415580e604120a9cb7916e2070c5ae40f596822d5c0d98b6c800b03d4002414582e6001209bc423000904ce34380048247084c002411182c20012087c1f900090426557800481d7076400240e597c60012071caad000903862c4800481b7122400240cf887e0012057cba5000902b61168004814731c4002409787fa0012045c3e7000902262b68004810f038c002407f81c2001203dc347000901de2b8800480e7105c002406b882a0012033c3e90009014e20c8004809f02b4002404d851e04fa025c00507d211ac65c841309a9010e33587c28073054c002402784b600160028072802f12640038490800300042ba8127026626b2007cacf0da10016002856f002e003c19d4017800a003c03385d90429003e2b98005800a07ac0728027001e001400b81db06660d9401c863701b20aac2b58191000a08fc0de82870a36133c0a28045047100e61f285b70146025c668898e804f0014126400f807225c400282af002e076c1088225001e04245624017800a010c11780170ade08a200bc043000a08bc03385d9046d0016149804f031e0aac072803904ae010c002824105d208a413a882307ca0a6c49e893f046a182c30684f3095212b425586410b6e06a4078808500920134025894904660d440b484f501120fdc163812307150016149804f0086039401c80cf000a0a84013882307ca044449a8377021e24f449f806b019613cc0f184a90962169a002c29301ca028c0278293031e0aac029822301ca146c00b8935067a305c092800480a7095c111877b0c1a1a342db860b0bea09d40e7854d134a33642ec83e5035203c4075858109ee13e4255808b010e012c03f8585054a057428e8076809f02bc14983330ad6014c14e860d0b6e036c19a8c010072013c49a8376809f0a4c2b58053053a18342db8c01009e063409b807b0ad602bc115404f815e15ac115804f052615ac029829d0c1a16dc03dc82f0505013e600851b015e0a4c2b58053053a183c2d2860d05220ccc01c80c1126a07040aa8643009e01ec03581e482ab073c2f880af09e615642ad845b04a205540f4817f0b020214024893702ee0c5c15a80e912f507062b58c0100720aa20dec25910460d9207ac57104f2069c259870c81a303d40de80d0835b066c4de4189831218e20cccb23030e2c6a0c4c02b0311059624c800717a5029609080a502af260c4c2819b11f90536398871f06ba1ce20a0c7530ae201ca09fc67f000e1262088c26f00720b7a087c34500720c4a06fc15f01fd00e606f8038821b072404140f583322aaa05ac499000e30ea059c405079d020e0b2814c802f098457d400f926a0722004c147028206d2003c449091a07f4003813f028200ac0e94007889607f401b8449088a111c246812500122cb45a28b7b15d6005c22c85cb0c26003c00f802513b22854639824b0ac2001a007c1fd088a0024224848d035a051c129400983fa112c2248447091a02cc2a8856103220024041800f03cd020e57c8b1d163e051c0e0400f801e04940418147044202d42e5820708ce043a041c2171625003e588814702ad002605985510322158422581fd006e1124223848d091610942198125003e107c01480090d6e0dfc0df8083021a17542eb85cd0c9a003c07a8263165e296c598846709c60834292408395aa2bb45258aef0412020a086c10d0222119c598820514e902ce22581fd006e1124223848d0866049412f801f004a00a4004823b04ca02cc1258a0b142e) (ReplayFast.packedGroup 6 0x1254238812880d7006c01c8053006e0074399401b80d6006c015801f00f604a2053c1c900c70a3c03140a5805607ba051c0670862170460d406b824a006c051806a812f019c04b40a380f6019c23782ed089610c404bc30b08260314072406b803e021c00d807b00ce0494090802b056e3084089899d183e005420483bb0aae10c423a8479015d01a60be817b01450176218810b0201006e00f8069028a014c034812500ba006c0284069824a0804092806900d611d405280970156115c2fd8c1f0655025e5438097003e00ac0538113023901ae03580a78056007c0f7406b814e01a409280ad08ae01ac61840d1812e1b42035c087004a049401581c900c628f4124806b024a0c5c2cb836914f5029e0348125014e02ac22b85fb183e0cac23c80c7854602be02781c88157007c0158218814f049400f802b002a07ba034c01f00d20c7404e406980d2014c62f40698056007c03484570ce501a654380970056007c15f8069022e16aa052c44f1991027604e8b0a813f0bfc0fb409d835a2c22049c07f010e1f4c37d894b0ee5023603f80870fa61bec0468772802702f4009809d00a6024a04ec09d010e0bdc17780bb001203f40c6409d80a6004c5848b0b0386007c5814013810e027404f801f0025027e00f82fb017603f204ec0090319024e5848b0116160d9c516405988521e7200dc0e30036107c0148058811f01c4160408d84ae0f1203cc07916d90206063815309ae318403ccb59070a29ca034c30b059e10c2032c4a50c3a03da031c1cb14ba0722030c11f0dd101662a38c8880ab00ac06f404d83da01341c1838514c9013631a8a608087015407a40318106063200dc1f700b207dc155801b028e126405d854701dd006e0fb82ab0027004c24c80bb0a8e020a009c007137602ec041400b80e601dc02640098082004c005800900b202ec00f8537030e02f42fd8ba7003a2a145728a4915c22b8c51381350061004e005800900b202ec01f801f0a6e061c05e807f06fe007400d8043003217ec5d381fb0026070c5008a8b15e6077c1b180628027293457889ff15120204073801303be27e409a85d10dde01943b6404386fe02ec02c801f0a6e061c004801d05ee2b9c12e8ae8803728a4515825d0385002e020800900b202ec00f8537030e007456b8ad303862b62004c0bb00b2007c29b81870036002400580430386036a021c00900360dfc234825480170024234801b06fe0954004801b00b202ec01f801f0a6e061c05e807f06fe06240e180190bf62e9c0fd800b143e291453c81df024e1f1a005c1fb020e0814005812701a2125c512400b840a25d4378876f00d227ca004c01b00b202ec01f801f0a6e061c05e807f06fe01840048189003217ec5d381fb0016010c51a8ab116ce049c0184043840a04bc2fc86f10ede01a44f6400b943a29ac5208a6f025e30ca004c0610036016405d801f0a6e061c05e837f05ee00240058a6b14da117c097843500860752005c537030e0dfc102800b146a0204096400b8562002c0ea4061803602ec02c801f0a6e0ab405e8a2f14b2066403082f7163d01862fd8ba715462c9409580308037016400f80bb017a0184590809706fe01e400d801f030e2e9c5348a3316c619bc5b2407985de0b9453483a11465018605d806100a629c2030c05901760b0c29b818708d2041c01f80bd00fe0dfc0308205011a07440c480190bf6023c4ba8079024e2afa047c17118de27c2046c205020e189431481ff0bb6027c340808102e101860298b2880b3014c030801d00b202f405d837f00322b9c5b88a3714e20cbc50884630102065c08a809e80c3036405d808d003a016401f807f010e00bc2b0821f01120cbc10d8060811b002405d80e30ac23222030c21f00c21cdc37d8227163101e6097897480b3007c02080bb073a00fc670805300ab015402c8b4280c705ac034872280c301e43cf4059833e2d6202ac0f50386071c59c405188de005a01ac0350cce011601a80450e3100163748769000a1d0a022c46d02ca124c055891e806b003c0048097017a02dc3b0839d077a0f241e5846d0ac2057417f8449188a0b0433480590811003e1a9808b012e003c01a80bd016e324429b8479008a052c0ab80a5071e048403180e0808b00d405b82cd0a6d00d60078353021200d465280ab0a6d00d61a9808d06a6043c007c353012e003c2f280af02961b440a68479003e0292007c3530116025c05e80b701223244007858b056a04c44768120801f025c05e83530296055c09080eb05720c2c0074009812e03640048035008a0d4c2c58bdb015e052c03880bd02ad01160448051008a1114227801f024101460438009008a12fc01a8451088a113c09080bd03f6040c06c805105fa080c27d8bb50bb9011602a8061011e33241ab8044811f0024364871880c3002402a86c9006a16a412284e90b8202ac053405580aa13145eb80870d8212841388093008a1b9c2b180ab0d9e0e7202ac009006a03b405580550b821b240534055801202ac04380d9008a0f242938051095201640728b37008202fc0428055190e252c4468807103101566438768808b036404b80ab07320b3400f814b166e048201ac0d9089a156401a8515015605ca01ac097001203642ac844d06a61b4429d8c670da6052c00d80a48013018402880d9010e))) (q (ReplayFast.packedGroup 6 0x6c00880d9001a003c45c892310e6149c10d85b50b8616dc34681a901e233644d28085009212a427988ff01da00040494011800606341fc88230036014c0088019012a008403b80030172034c2e180171421006600180770436191c04d85c314e2005e03681691171004600188230036014c0c680a90022000c03b80b9001a03bc09c853900ea000401b808c8023000c0398823003600ac03b828b020a00ec45c8923156e21ca006c003118e176440b4007800600bc00a8032800b000c2ec877d052601f441485a30b4a1a542db868d0c1e1e340d489a5053609ac04284f304ea2da410d4003810e01dc3a1808900fe00140018141124a18343468cb500ee1da2002c0770dd1000e021800300ee0224149807f0009000e008800d000617ec00b800700860a4c03b805100562cdc012801f00a6317c0a780a6802f000c0038077001a159c543802902e6000400882bf0aa2016c02a4011800e000c03b801f00a20512003c07700e6003400180890022126409f8195000e091411e824709fa177415f8203038a253409d83210439004601c8003001a00445d38b370bf6022402980bb001202f402381fb0bba04442b080808023000c00c400d80e601dc04480110006005c0218499001a02d43eb813f048a00740c086d1008e11f4210804507f2014c03a8471024a107c12b8023007e02fc04a81b901d22d8456f821716bd008e05b80bd0059007607c809103e9004603b80730086000c00680d1002200e428d810504e60a3c2d680608023011c00f805300c5003603b800d001f014c007400d8006003400e80470b9e014c008401d8a8a0592006c053000601dc0b285630ac2042c00682b90d9207740238011819a02ec01f8077041601e2006c073019e041401a400380e601ec03b8003056a003401880110ac623d40648b550a820d54011401180060ad403d8011026e008c25c84bf06aa10c40208476802301cc008856904e609243eb810b00f6000c15a800d00b213cc01880470112019c020847708620d5454a84e70bc60c1c042804304ae0fdc14d860b003a2e6407986470db5007600e8738802301ec00182b500b2159c47a804b0022057c04c81bf06aa0f042f180bd004d00c615a807700f602240188561007a01340278059888e23d2027c15b0a2d013621680a103ae303c47a403d856a01ec09b8bb7097e090a018c07305160ad403d810b0ad20efc0ce853d11ea17042238136801b000c03b807b001d000e03f800d0ace15840018043052601dc03d80411706005404f804700ba00ac0af80ff037e0232006c07f000601dc03d80430526010400a8121009e001c37d4003856e000c00680590fae013a006c003001a0c6415b80670062013a001c073001a12a403b803d009a01c400180c300b706fc37d404d856e00f400684a9011201dc1e586d5009900f62b0800d063212e403384d5014211d401e8bf700ea0e741ac803080b31b24275400d856e003403f804f80b2013c02e405980860a4c03b8041002a1ba42b186c9008e016437d815f023206fc0da400d80ce1584006842f0946093c02d805d006202c41ac405d80ee2e0c02386e900b3010c12b807700b1016e021825700ee0b34023851b0dd2016603781a0801b01641778043052601dc2b3847509aa146c00a815f01120f040df86e90d321bf4006892480b300f403f8058807b159c03b807b008201cc0668593019213540af81bf0079016667f8561170600840418046809b1da43ad835d0e51004e009809c808b1bac36c84cf02d9010e04380770e8500ee03d8328806f022402d403585fa010a018c0c10165006e043801a8047022c1b9400d834e003200ec08b00bd006e03b88b0802b01ec00a401980a6010a00ac015024a000402c80a5019900560008429024a04f46108019039205d41478014803300040928059019a00ac4ce40158852019c0348c1f002a05e4618832d079a241a000c01b024a000401b807b00460bf404f8097089610f41468019003a00c40348c43036d008e01b807b0036008c02080cc8063021c09281c90025008e00d80870002115c0928c21006e0ad4011803100f6028c6188485006a11c4235812500e60324053824902de0d640474031806e0ad4000812508ae019c03d801b0636307c00980cd006209240398077008a0d641e74031806e01ec00d81250002115c60f8013019a01cc03b892a804700dc15a8001024a3084618845700f601fc043801b00ea057c02680cd00460194010806b028600ec0d8805d0c4e1e6c018403b817e068c01d406b82be019c196818b079a06940f8898e80cb00dc03d807f00ea00040928c21009a008c00d80cd002a1704235828f17a9013602080378002006c0928037003201342fd8c310122263a026c053013d00de00d812500a600dc0998042806f014c00080870036049422b85fb00ee12640078039031a007405d8037013215840864037810e049405380128003000400e800100260004035801b024a014c01b804c80c702ec077404d810e072400c8062806f021c0e580ab02ce00240c6830f026611ac32a828d006e303c2b080bb009a04440d781e100c902ae213842b0616042c25c85210caa038a000c01b015601ac029812500ee164c000809f089204940ac80c68003027c224812519b60002055c06b0036014c04f8449024a) (q (ReplayFast.packedGroup 3 0x2842003c07700060004149825701121ef4008877d000a00ec0b589230f1a09ac253879704ea0a6c3068697037e010400a8772800b01dc0018001052602243de80110efa014c00580130032001414781bf02aa1dcc0e68009000e275a002c0770002095c029800b01121ef40378075000a284c0cd8a10801702d400b800b00ae003c3c2401980ee0004149825700a602243de80110efa004c01c802f001202ec002818d00f201bc0df81cc8007000400680770f5601dc00180890f79005e039813e8007208c00140118bb2000a007cc63000500364a580028003021c044800100ee1e7a000c00100ee231a000c0031046) (ReplayFast.packedGroup 1 0xfe0004006800100ee000c04487bd07ca001403d803b02d6001c0c2806f0f0a01d449e80cb06c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21878 : (runProg 6 (evenMask 217) (s21878,get4 s21878 0) p21878).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h39 h40 h56 h60 h64 h67 h72 h76 h80 h92 h103 h108 h120 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s21878 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5445,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1360,Z7101,Z1360,Z1360⟩,(R u127 (R u109 Z2420 109) 127),Z3591⟩,⟨⟨(R u1 Z408 1),Z5645,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1580 93),(R Z7490 u92 92),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u56 Z2647 56),Z3856⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z6010,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R Z1868 u108 108),(R (R Z7644 u24 24) u40 40),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2978,(R Z4801 u72 72)⟩,⟨⟨Z1137,Z6582,Z1137,Z1137⟩,⟨Z2191,(R Z7830 u108 108),Z2191,Z2191⟩,Z3323,Z5222⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R Z5478 u60 60),(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R Z1411 u92 92),(R Z7203 u24 24),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u49 Z2497 49),Z3642⟩,⟨⟨(R (R Z537 u3 3) u12 12),(R Z5699 u60 60),(R (R Z537 u3 3) u12 12),(R (R Z537 u3 3) u12 12)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z7512 u92 92),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,(R u113 Z2714 113),(R Z4031 u72 72)⟩,⟨⟨(R u67 Z979 67),(R Z6190 u92 92),(R u67 Z979 67),(R u67 Z979 67)⟩,⟨Z1966,(R (R Z7698 u92 92) u108 108),Z1966,Z1966⟩,(R (R Z3022 u60 60) u63 63),(R Z4827 u72 72)⟩,⟨⟨Z1177,(R Z6795 u92 92),Z1177,Z1177⟩,Z2241,Z3392,Z5266⟩⟩,⟨⟨⟨(R u76 (R u67 Z176 67) 76),(R Z5529 u60 60),(R u76 (R u67 Z176 67) 76),(R u76 (R u67 Z176 67) 76)⟩,⟨(R u93 Z1486 93),Z7311,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2531 49),Z3716⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5741,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1763 u66 66) u97 97),Z7554,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,Z2780,Z4547⟩,⟨⟨Z1025,(R Z6402 u24 24),Z1025,Z1025⟩,⟨(R (R u39 Z2001 39) u40 40),(R (R Z7741 u40 40) u108 108),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,Z3049,(R Z4854 u72 72)⟩,⟨⟨Z1229,(R Z6823 u24 24),Z1229,Z1229⟩,(R u109 Z2317 109),Z3460,(R Z5324 u60 60)⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),(R Z5574 u60 60),(R (R (R Z298 u66 66) u69 69) u78 78),(R (R (R Z298 u66 66) u69 69) u78 78)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z7353,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u49 Z2587 49),Z3764⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z5844 u60 60),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1832,(R Z7598 u108 108),Z1832,Z1832⟩,(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R Z4774 u72 72)⟩,⟨⟨(R u93 Z1077 93),(R Z6486 u24 24),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2151,(R Z7774 u40 40),Z2151,Z2151⟩,(R u128 (R u127 Z3242 127) 128),(R (R Z4891 u60 60) u72 72)⟩,⟨⟨Z1322,(R Z6866 u108 108),Z1322,Z1322⟩,(R u45 Z2337 45),Z3528,(R Z5405 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5451 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1370,(R Z7116 u24 24),Z1370,Z1370⟩,(R (R Z2456 u40 40) u64 64),Z3613⟩,⟨⟨(R u14 Z466 14),Z5658,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1591 93),(R Z7494 u108 108),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2668,Z3868⟩,⟨⟨Z941,(R Z6054 u24 24),Z941,Z941⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R (R Z7660 u24 24) u40 40) u108 108),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2987,(R Z4807 u72 72)⟩,⟨⟨Z1144,(R Z6630 u108 108),Z1144,Z1144⟩,Z2209,Z3335,Z5238⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z5494,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1424,(R Z7220 u108 108),Z1424,Z1424⟩,(R u113 Z2508 113),Z3651⟩,⟨⟨(R u76 (R u67 Z546 67) 76),(R Z5714 u60 60),(R u76 (R u67 Z546 67) 76),(R u76 (R u67 Z546 67) 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7516 u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2734,(R Z4241 u60 60)⟩,⟨⟨Z992,(R Z6246 u24 24),Z992,Z992⟩,⟨Z1972,(R (R (R Z7705 u40 40) u92 92) u108 108),Z1972,Z1972⟩,Z3028,(R (R Z4835 u60 60) u72 72)⟩,⟨⟨Z1186,Z6800,Z1186,Z1186⟩,(R (R Z2266 u12 12) u60 60),Z3399,Z5280⟩⟩,⟨⟨⟨Z247,Z5536,Z247,Z247⟩,⟨(R u93 Z1491 93),Z7323,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2551 113),Z3732⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5756,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R Z1789 u3 3),(R (R Z7571 u24 24) u108 108),(R Z1789 u3 3),(R Z1789 u3 3)⟩,(R Z2786 u120 120),(R Z4663 u60 60)⟩,⟨⟨(R Z1036 u92 92),Z6430,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z7745 u40 40),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R u128 Z3089 128),(R Z4862 u72 72)⟩,⟨⟨(R (R Z1252 u72 72) u120 120),(R Z6833 u92 92),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,(R u109 Z2322 109),Z3465,Z5347⟩⟩,⟨⟨⟨(R u39 Z309 39),Z5591,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u93 Z1528 93),(R Z7363 u108 108),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2591 49),Z3794⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5860 u60 60),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1844 u40 40),(R Z7606 u40 40),(R Z1844 u40 40),(R Z1844 u40 40)⟩,(R u113 Z2928 113),(R (R Z4781 u60 60) u72 72)⟩,⟨⟨Z1114,(R (R Z6506 u92 92) u108 108),Z1114,Z1114⟩,⟨Z2170,Z7789,Z2170,Z2170⟩,(R u127 (R Z3263 u125 125) 127),(R (R Z4901 u60 60) u72 72)⟩,⟨⟨Z1330,(R Z7013 u40 40),Z1330,Z1330⟩,(R u109 Z2357 109),Z3538,Z5419⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5457,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1382,(R (R Z7145 u40 40) u108 108),Z1382,Z1382⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3618⟩,⟨⟨(R u76 Z501 76),Z5667,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z7502 u24 24),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R Z2675 u120 120),Z3877⟩,⟨⟨(R Z959 u3 3),(R Z6074 u108 108),(R Z959 u3 3),(R Z959 u3 3)⟩,⟨(R Z1945 u40 40),(R (R Z7664 u24 24) u40 40),(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z2991,(R Z4813 u72 72)⟩,⟨⟨Z1148,Z6654,Z1148,Z1148⟩,Z2230,Z3351,Z5249⟩⟩,⟨⟨⟨Z154,(R Z5506 u60 60),Z154,Z154⟩,⟨(R u29 Z1469 29),(R Z7249 u40 40),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3677⟩,⟨⟨(R u67 Z556 67),(R Z5722 u60 60),(R u67 Z556 67),(R u67 Z556 67)⟩,⟨Z1735,Z7533,Z1735,Z1735⟩,(R u56 Z2749 56),Z4341⟩,⟨⟨Z999,Z6350,Z999,Z999⟩,⟨Z1976,(R (R Z7710 u40 40) u92 92),Z1976,Z1976⟩,(R u127 Z3032 127),(R Z4842 u72 72)⟩,⟨⟨Z1194,Z6808,Z1194,Z1194⟩,(R u45 Z2299 45),Z3427,(R Z5295 u60 60)⟩⟩,⟨⟨⟨(R u14 Z262 14),Z5545,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z7334 u24 24),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u113 Z2555 113),Z3739⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5781,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z7578 u92 92),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u127 Z2828 127),(R Z4699 u60 60)⟩,⟨⟨(R Z1040 u92 92),(R Z6454 u24 24),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u45 Z2084 45),(R Z7751 u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z3180 u64 64),(R Z4871 u72 72)⟩,⟨⟨(R u29 Z1266 29),(R Z6848 u40 40),(R u29 Z1266 29),(R u29 Z1266 29)⟩,Z2329,Z3495,Z5368⟩⟩,⟨⟨⟨(R Z321 u3 3),Z5603,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R Z1552 u78 78),(R (R Z7370 u40 40) u108 108),(R Z1552 u78 78),(R Z1552 u78 78)⟩,(R u113 Z2605 113),Z3823⟩,⟨⟨Z904,Z5966,Z904,Z904⟩,⟨Z1850,(R Z7612 u108 108),Z1850,Z1850⟩,(R Z2942 u125 125),(R Z4787 u72 72)⟩,⟨⟨(R Z1119 u24 24),Z6534,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2182,(R (R Z7799 u40 40) u108 108),Z2182,Z2182⟩,(R u128 (R u127 Z3296 127) 128),Z5203⟩,⟨⟨Z1350,(R Z7046 u108 108),Z1350,Z1350⟩,(R u45 Z2383 45),Z3564,Z5429⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z5462,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R Z1407 u92 92),(R Z7149 u40 40),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u128 (R u80 Z2481 80) 128),Z3633⟩,⟨⟨Z525,Z5688,Z525,Z525⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z7506 u24 24),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R Z2679 u120 120),(R Z3985 u72 72)⟩,⟨⟨(R u67 Z968 67),(R Z6122 u24 24),(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z1956,(R Z7680 u24 24),Z1956,Z1956⟩,Z2996,(R Z4820 u72 72)⟩,⟨⟨(R Z1169 u24 24),Z6683,(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R Z2237 u108 108),Z3359,Z5259⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z5518 u60 60),(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u29 Z1477 29),(R Z7269 u40 40),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2525 49),Z3684⟩,⟨⟨(R u76 Z593 76),(R Z5735 u60 60),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1755,(R Z7542 u40 40),Z1755,Z1755⟩,Z2770,Z4529⟩,⟨⟨Z1009,(R Z6370 u40 40),Z1009,Z1009⟩,⟨(R u39 Z1996 39),(R Z7733 u40 40),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u127 Z3038 127),(R Z4847 u72 72)⟩,⟨⟨Z1198,Z6815,Z1198,Z1198⟩,(R u45 (R Z2312 u13 13) 45),Z3454,(R Z5304 u60 60)⟩⟩,⟨⟨⟨(R (R (R (R Z294 u66 66) u69 69) u72 72) u78 78),(R Z5556 u60 60),(R (R (R (R Z294 u66 66) u69 69) u72 72) u78 78),(R (R (R (R Z294 u66 66) u69 69) u72 72) u78 78)⟩,⟨(R u29 Z1504 29),(R Z7344 u92 92),(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2575,Z3759⟩,⟨⟨(R u80 Z755 80),(R Z5804 u60 60),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1822,(R Z7582 u92 92),Z1822,Z1822⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z4770 u72 72)⟩,⟨⟨(R u29 Z1056 29),(R Z6470 u24 24),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7770 u40 40),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,(R u128 Z3195 128),(R Z4884 u72 72)⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R Z6858 u40 40),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,(R u45 (R u14 Z2333 14) 45),Z3505,Z5385⟩⟩,⟨⟨⟨(R (R Z375 u16 16) u40 40),Z5620,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u29 Z1556 29),Z7385,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2615 113),Z3831⟩,⟨⟨Z920,(R Z5986 u92 92),Z920,Z920⟩,⟨Z1860,(R (R (R Z7635 u24 24) u40 40) u92 92),Z1860,Z1860⟩,Z2964,(R Z4794 u72 72)⟩,⟨⟨Z1132,Z6550,Z1132,Z1132⟩,⟨(R Z2186 u108 108),(R Z7804 u40 40),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u128 (R Z3316 u120 120) 128),Z5213⟩,⟨⟨(R Z1356 u92 92),(R Z7087 u40 40),(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u45 Z2395 45),Z3581,Z5438⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z5447,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1362,(R (R Z7107 u24 24) u92 92),Z1362,Z1362⟩,(R u109 Z2421 109),Z3593⟩,⟨⟨(R Z429 u13 13),Z5653,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u93 Z1581 93),Z7491,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R Z2652 u60 60),Z3857⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z6014,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R Z1869 u108 108),(R (R Z7652 u24 24) u40 40),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2979,(R Z4802 u72 72)⟩,⟨⟨Z1140,(R (R Z6602 u40 40) u108 108),Z1140,Z1140⟩,⟨Z2197,Z7835,Z2197,Z2197⟩,Z3324,Z5230⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z5489,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1414,(R Z7207 u40 40),Z1414,Z1414⟩,(R u49 Z2505 49),Z3644⟩,⟨⟨(R u76 (R u67 Z543 67) 76),Z5700,(R u76 (R u67 Z543 67) 76),(R u76 (R u67 Z543 67) 76)⟩,⟨(R u128 (R u80 Z1652 80) 128),(R Z7513 u92 92),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,(R u113 Z2719 113),(R (R Z4039 u60 60) u72 72)⟩,⟨⟨(R Z984 u81 81),Z6214,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1967,(R Z7699 u92 92),Z1967,Z1967⟩,(R Z3023 u60 60),(R Z4831 u72 72)⟩,⟨⟨Z1181,Z6796,Z1181,Z1181⟩,Z2243,Z3393,Z5271⟩⟩,⟨⟨⟨(R u67 Z177 67),Z5530,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨(R u93 Z1487 93),(R Z7312 u40 40),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2532 49),Z3725⟩,⟨⟨(R u14 Z688 14),(R Z5744 u60 60),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1765,Z7559,Z1765,Z1765⟩,(R Z2781 u120 120),(R Z4579 u60 60)⟩,⟨⟨Z1028,(R Z6406 u92 92),Z1028,Z1028⟩,⟨(R (R u39 Z2002 39) u40 40),(R Z7742 u40 40),(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,(R u128 Z3079 128),(R (R Z4856 u60 60) u72 72)⟩,⟨⟨Z1232,(R Z6829 u92 92),Z1232,Z1232⟩,(R u109 Z2318 109),Z3462,Z5335⟩⟩,⟨⟨⟨Z300,(R Z5578 u60 60),Z300,Z300⟩,⟨(R u29 Z1509 29),(R Z7355 u108 108),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2588 49),Z3773⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5845,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1833,Z7599,Z1833,Z1833⟩,(R u49 Z2895 49),(R Z4775 u72 72)⟩,⟨⟨(R u93 Z1083 93),(R Z6494 u92 92),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2152,(R Z7776 u108 108),Z2152,Z2152⟩,(R u128 (R u127 Z3244 127) 128),(R Z4892 u72 72)⟩,⟨⟨Z1323,Z6876,Z1323,Z1323⟩,(R u45 (R u14 Z2338 14) 45),Z3531,(R Z5409 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5452,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1374,(R (R Z7120 u40 40) u92 92),Z1374,Z1374⟩,(R (R Z2457 u16 16) u40 40),Z3614⟩,⟨⟨(R u14 Z476 14),(R Z5660 u60 60),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z7495,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,Z2669,Z3873⟩,⟨⟨Z954,(R Z6055 u24 24),Z954,Z954⟩,⟨(R u109 Z1905 109),(R (R Z7661 u24 24) u40 40),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2988,(R Z4808 u72 72)⟩,⟨⟨Z1145,(R Z6634 u108 108),Z1145,Z1145⟩,Z2210,Z3337,Z5242⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R Z5496 u60 60),(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨(R (R Z1437 u12 12) u60 60),Z7221,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,(R u113 Z2511 113),Z3656⟩,⟨⟨(R u76 (R u67 Z547 67) 76),Z5715,(R u76 (R u67 Z547 67) 76),(R u76 (R u67 Z547 67) 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7519 u92 92),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u56 Z2736 56),(R Z4243 u60 60)⟩,⟨⟨Z993,(R Z6250 u92 92),Z993,Z993⟩,⟨Z1973,(R (R Z7706 u40 40) u92 92),Z1973,Z1973⟩,Z3029,(R Z4836 u72 72)⟩,⟨⟨Z1187,Z6803,Z1187,Z1187⟩,(R (R Z2267 u12 12) u60 60),Z3405,(R Z5282 u60 60)⟩⟩,⟨⟨⟨(R u14 Z249 14),Z5537,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u93 Z1493 93),(R Z7324 u40 40),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2552 113),Z3733⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5768,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1799,(R Z7572 u24 24),Z1799,Z1799⟩,Z2787,Z4675⟩,⟨⟨(R Z1037 u92 92),Z6434,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z7746 u40 40),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,(R (R Z3102 u92 92) u108 108),(R Z4863 u72 72)⟩,⟨⟨(R (R Z1253 u72 72) u120 120),(R Z6836 u92 92),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,(R u109 Z2324 109),Z3488,Z5353⟩⟩,⟨⟨⟨(R u39 Z310 39),Z5592,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u93 Z1531 93),Z7364,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2602 113),Z3797⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5866 u60 60),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1845,(R Z7607 u40 40),Z1845,Z1845⟩,(R u113 Z2933 113),(R Z4782 u72 72)⟩,⟨⟨(R Z1116 u24 24),(R Z6510 u92 92),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2171,Z7794,Z2171,Z2171⟩,(R u128 (R u127 Z3291 127) 128),Z5194⟩,⟨⟨Z1341,Z7029,Z1341,Z1341⟩,(R u109 Z2360 109),Z3540,Z5420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5458,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1401,(R Z7146 u40 40),Z1401,Z1401⟩,(R (R (R Z2461 u16 16) u40 40) u64 64),Z3619⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u78 78),Z5674,(R (R (R Z510 u66 66) u73 73) u78 78),(R (R (R Z510 u66 66) u73 73) u78 78)⟩,⟨Z1606,(R Z7503 u24 24),Z1606,Z1606⟩,(R Z2676 u120 120),Z3878⟩,⟨⟨(R Z960 u3 3),Z6082,(R Z960 u3 3),(R Z960 u3 3)⟩,⟨(R Z1946 u40 40),(R (R Z7665 u24 24) u40 40),(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z2992,(R Z4814 u72 72)⟩,⟨⟨Z1160,Z6674,Z1160,Z1160⟩,Z2232,Z3352,Z5252⟩⟩,⟨⟨⟨Z160,Z5509,Z160,Z160⟩,⟨(R u29 Z1470 29),(R Z7258 u108 108),(R u29 Z1470 29),(R u29 Z1470 29)⟩,Z2522,Z3679⟩,⟨⟨Z557,Z5723,Z557,Z557⟩,⟨Z1736,(R (R Z7539 u40 40) u108 108),Z1736,Z1736⟩,(R u56 Z2750 56),Z4449⟩,⟨⟨Z1003,(R Z6354 u24 24),Z1003,Z1003⟩,⟨(R u39 Z1989 39),(R (R Z7716 u92 92) u108 108),(R u39 Z1989 39),(R u39 Z1989 39)⟩,Z3034,(R Z4843 u72 72)⟩,⟨⟨Z1195,(R Z6810 u40 40),Z1195,Z1195⟩,(R u45 Z2300 45),Z3430,Z5298⟩⟩,⟨⟨⟨Z263,Z5546,Z263,Z263⟩,⟨(R u29 Z1501 29),(R (R Z7335 u24 24) u40 40),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2556 113),Z3741⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z5786 u60 60),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1818,(R Z7579 u92 92),Z1818,Z1818⟩,(R u127 Z2831 127),Z4703⟩,⟨⟨(R Z1041 u92 92),(R Z6458 u24 24),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u109 Z2110 109),(R Z7752 u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z3181 u64 64),(R (R Z4873 u60 60) u72 72)⟩,⟨⟨(R u93 Z1281 93),Z6853,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u45 Z2330 45),Z3498,(R Z5370 u60 60)⟩⟩,⟨⟨⟨(R u67 Z343 67),(R Z5605 u60 60),(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1553,(R Z7371 u40 40),Z1553,Z1553⟩,(R u113 Z2612 113),Z3827⟩,⟨⟨Z906,Z5974,Z906,Z906⟩,⟨Z1851,Z7620,Z1851,Z1851⟩,Z2946,(R Z4788 u72 72)⟩,⟨⟨(R Z1121 u24 24),Z6535,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z2183 u108 108),(R (R Z7800 u40 40) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u128 (R u127 Z3297 127) 128),(R Z5205 u60 60)⟩,⟨⟨Z1353,Z7047,Z1353,Z1353⟩,(R u45 (R u39 Z2384 39) 45),Z3566,Z5431⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z5468,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨(R Z1408 u92 92),Z7165,(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u49 Z2490 49),Z3637⟩,⟨⟨Z531,(R Z5690 u60 60),Z531,Z531⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z7508 u24 24),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R Z2680 u120 120),(R Z4007 u72 72)⟩,⟨⟨Z969,(R Z6126 u92 92),Z969,Z969⟩,⟨Z1957,(R Z7688 u92 92),Z1957,Z1957⟩,Z2999,(R (R Z4823 u60 60) u72 72)⟩,⟨⟨(R Z1171 u24 24),(R Z6736 u24 24),(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R Z2238 u108 108),Z3372,Z5262⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),Z5519,(R (R Z165 u3 3) u12 12),(R (R Z165 u3 3) u12 12)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z7272 u108 108),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,(R u49 Z2526 49),Z3686⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5736,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R Z1759 u97 97),(R Z7543 u40 40),(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2777,Z4531⟩,⟨⟨Z1016,Z6378,Z1016,Z1016⟩,⟨(R (R u39 Z1998 39) u40 40),(R Z7734 u108 108),(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,(R u127 Z3042 127),(R Z4850 u72 72)⟩,⟨⟨Z1199,(R (R Z6818 u24 24) u92 92),Z1199,Z1199⟩,(R u109 Z2313 109),Z3455,Z5305⟩⟩,⟨⟨⟨(R (R (R (R Z295 u66 66) u69 69) u72 72) u78 78),Z5567,(R (R (R (R Z295 u66 66) u69 69) u72 72) u78 78),(R (R (R (R Z295 u66 66) u69 69) u72 72) u78 78)⟩,⟨(R u29 Z1505 29),(R (R Z7345 u40 40) u92 92),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2576 49),Z3761⟩,⟨⟨(R u80 Z758 80),(R Z5808 u60 60),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1826,(R Z7585 u92 92),Z1826,Z1826⟩,(R u56 (R (R Z2863 u24 24) u40 40) 56),(R Z4771 u72 72)⟩,⟨⟨(R u29 Z1057 29),(R Z6474 u24 24),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2136,(R Z7771 u40 40),Z2136,Z2136⟩,(R u128 Z3197 128),(R (R Z4886 u60 60) u72 72)⟩,⟨⟨Z1307,(R Z6859 u40 40),Z1307,Z1307⟩,(R u45 Z2334 45),Z3506,Z5398⟩⟩,⟨⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z5633,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R u29 Z1564 29),Z7390,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2616 113),Z3832⟩,⟨⟨Z922,Z5994,Z922,Z922⟩,⟨Z1863,(R (R (R Z7636 u24 24) u92 92) u108 108),Z1863,Z1863⟩,Z2965,(R (R Z4796 u60 60) u72 72)⟩,⟨⟨Z1133,(R Z6571 u40 40),Z1133,Z1133⟩,⟨Z2187,(R Z7809 u40 40),Z2187,Z2187⟩,Z3317,Z5217⟩,⟨⟨(R Z1357 u92 92),(R Z7095 u24 24),(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u45 (R u39 Z2397 39) 45),Z3582,(R Z5440 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z5448,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1368,(R (R Z7110 u24 24) u40 40),Z1368,Z1368⟩,(R u127 (R u109 Z2424 109) 127),Z3594⟩,⟨⟨Z459,Z5654,Z459,Z459⟩,⟨(R u127 (R u93 Z1583 93) 127),Z7492,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,Z2662,Z3861⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z6038,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R Z1870 u108 108),(R (R Z7653 u24 24) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2982,(R Z4804 u72 72)⟩,⟨⟨Z1142,(R Z6606 u40 40),Z1142,Z1142⟩,⟨Z2198,Z7844,Z2198,Z2198⟩,Z3325,(R Z5232 u60 60)⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R Z5491 u60 60),(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1415,Z7209,Z1415,Z1415⟩,(R u113 Z2506 113),Z3647⟩,⟨⟨(R u76 Z544 76),(R Z5705 u60 60),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7514 u40 40) u92 92),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2720 113),(R Z4043 u72 72)⟩,⟨⟨Z989,Z6238,Z989,Z989⟩,⟨Z1969,(R Z7702 u92 92),Z1969,Z1969⟩,(R Z3025 u63 63),(R Z4832 u72 72)⟩,⟨⟨Z1182,(R Z6798 u40 40),Z1182,Z1182⟩,Z2247,Z3395,Z5272⟩⟩,⟨⟨⟨(R u76 Z187 76),Z5533,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u93 Z1489 93),Z7314,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2549 113),Z3726⟩,⟨⟨(R u14 Z689 14),Z5745,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R u39 Z1770 39),(R (R Z7567 u24 24) u92 92),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R Z2782 u120 120),(R Z4611 u60 60)⟩,⟨⟨Z1031,Z6414,Z1031,Z1031⟩,⟨(R u39 Z2003 39),(R Z7743 u40 40),(R u39 Z2003 39),(R u39 Z2003 39)⟩,Z3080,(R Z4857 u72 72)⟩,⟨⟨Z1238,(R (R Z6831 u40 40) u92 92),Z1238,Z1238⟩,(R u109 Z2319 109),Z3463,(R Z5337 u60 60)⟩⟩,⟨⟨⟨Z302,Z5579,Z302,Z302⟩,⟨(R u29 (R u14 Z1510 14) 29),Z7360,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,(R u49 Z2589 49),Z3774⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R Z5854 u60 60),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨Z1834,Z7602,Z1834,Z1834⟩,(R u113 Z2921 113),(R Z4777 u72 72)⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R Z6498 u92 92),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z2156,(R Z7779 u108 108),Z2156,Z2156⟩,(R u128 (R u127 Z3245 127) 128),(R (R Z4895 u60 60) u72 72)⟩,⟨⟨Z1327,(R Z6951 u40 40),Z1327,Z1327⟩,(R u45 (R u14 Z2339 14) 45),Z3533,Z5410⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5454,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1380,(R Z7129 u40 40),Z1380,Z1380⟩,(R (R Z2458 u16 16) u64 64),Z3615⟩,⟨⟨(R u14 Z478 14),Z5661,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1593 93),Z7498,(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2670,Z3874⟩,⟨⟨(R Z957 u3 3),(R Z6058 u92 92),(R Z957 u3 3),(R Z957 u3 3)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u103 103),(R (R Z7662 u24 24) u40 40),(R (R (R Z1920 u69 69) u97 97) u103 103),(R (R (R Z1920 u69 69) u97 97) u103 103)⟩,Z2989,(R (R Z4810 u60 60) u72 72)⟩,⟨⟨Z1146,(R Z6638 u108 108),Z1146,Z1146⟩,Z2211,Z3339,(R Z5244 u60 60)⟩⟩,⟨⟨⟨(R u67 Z139 67),(R Z5500 u60 60),(R u67 Z139 67),(R u67 Z139 67)⟩,⟨(R (R Z1438 u12 12) u60 60),(R (R Z7230 u24 24) u40 40),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,(R u113 Z2512 113),Z3671⟩,⟨⟨(R u76 Z548 76),Z5719,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1712,(R Z7523 u40 40),Z1712,Z1712⟩,(R u56 Z2745 56),Z4247⟩,⟨⟨Z997,Z6274,Z997,Z997⟩,⟨Z1974,(R (R Z7707 u40 40) u92 92),Z1974,Z1974⟩,(R u127 Z3030 127),(R Z4838 u72 72)⟩,⟨⟨Z1190,(R Z6806 u24 24),Z1190,Z1190⟩,(R (R Z2268 u12 12) u60 60),Z3417,Z5283⟩⟩,⟨⟨⟨(R u14 Z258 14),(R Z5539 u60 60),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u93 Z1494 93),(R Z7325 u108 108),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2553 113),Z3735⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5769,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u67 Z1800 67),(R Z7574 u24 24),(R u67 Z1800 67),(R u67 Z1800 67)⟩,(R u56 Z2794 56),(R Z4683 u60 60)⟩,⟨⟨Z1038,(R (R Z6450 u24 24) u92 92),Z1038,Z1038⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z7748 u108 108),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,(R u45 (R u29 Z3115 29) 45),(R (R Z4865 u60 60) u72 72)⟩,⟨⟨Z1254,(R Z6840 u40 40),Z1254,Z1254⟩,(R u109 Z2326 109),Z3489,Z5358⟩⟩,⟨⟨⟨(R u39 Z315 39),Z5593,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u93 Z1533 93),Z7365,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2603 113),Z3799⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5935,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1847,(R Z7609 u40 40),Z1847,Z1847⟩,(R u113 Z2934 113),(R Z4785 u72 72)⟩,⟨⟨(R Z1117 u24 24),(R Z6514 u92 92),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2179,(R (R Z7797 u40 40) u108 108),Z2179,Z2179⟩,(R u128 (R u127 Z3293 127) 128),Z5195⟩,⟨⟨Z1342,Z7044,Z1342,Z1342⟩,(R u109 Z2361 109),Z3542,Z5426⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5459,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1404,(R Z7147 u40 40),Z1404,Z1404⟩,(R u80 Z2470 80),Z3620⟩,⟨⟨Z512,Z5675,Z512,Z512⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z7504 u24 24) u40 40),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R Z2677 u120 120),Z3879⟩,⟨⟨(R Z962 u3 3),Z6114,(R Z962 u3 3),(R Z962 u3 3)⟩,⟨(R Z1948 u40 40),(R (R Z7669 u24 24) u108 108),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z2993,(R Z4815 u72 72)⟩,⟨⟨Z1165,Z6678,Z1165,Z1165⟩,Z2235,Z3355,Z5253⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),Z5510,(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨(R u29 Z1474 29),Z7259,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2523 49),Z3680⟩,⟨⟨(R u67 Z558 67),Z5732,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨Z1749,(R Z7540 u40 40),Z1749,Z1749⟩,Z2768,Z4451⟩,⟨⟨Z1004,(R Z6358 u92 92),Z1004,Z1004⟩,⟨(R u39 Z1990 39),(R Z7720 u92 92),(R u39 Z1990 39),(R u39 Z1990 39)⟩,Z3035,(R Z4844 u72 72)⟩,⟨⟨Z1196,(R Z6811 u108 108),Z1196,Z1196⟩,(R u45 Z2303 45),Z3451,(R Z5300 u60 60)⟩⟩,⟨⟨⟨(R u14 Z267 14),(R Z5548 u60 60),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u29 Z1502 29),(R (R Z7336 u24 24) u108 108),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2557 113),Z3756⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5797,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1820,(R (R Z7580 u40 40) u92 92),Z1820,Z1820⟩,(R (R Z2836 u103 103) u120 120),(R Z4768 u72 72)⟩,⟨⟨Z1042,(R (R Z6462 u24 24) u40 40),Z1042,Z1042⟩,⟨(R u109 Z2115 109),Z7761,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z3182 u64 64),(R Z4874 u72 72)⟩,⟨⟨(R u93 Z1287 93),(R (R Z6856 u40 40) u108 108),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u45 Z2331 45),Z3500,Z5371⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z5606,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R u29 Z1554 29),(R Z7375 u40 40),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2613 113),Z3829⟩,⟨⟨Z907,Z5978,Z907,Z907⟩,⟨Z1856,Z7625,Z1856,Z1856⟩,Z2952,(R Z4789 u72 72)⟩,⟨⟨Z1122,(R Z6542 u108 108),Z1122,Z1122⟩,⟨(R Z2184 u108 108),(R (R Z7801 u40 40) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u128 (R u127 Z3300 127) 128),Z5209⟩,⟨⟨(R Z1354 u92 92),(R Z7056 u24 24),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u45 Z2386 45),Z3572,Z5432⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R Z5470 u60 60),(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨(R Z1409 u92 92),Z7179,(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u49 Z2493 49),Z3639⟩,⟨⟨(R (R Z534 u3 3) u12 12),Z5693,(R (R Z534 u3 3) u12 12),(R (R Z534 u3 3) u12 12)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z7509 u24 24),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2708 113),(R Z4009 u72 72)⟩,⟨⟨(R u67 Z970 67),(R Z6138 u40 40),(R u67 Z970 67),(R u67 Z970 67)⟩,⟨Z1962,(R (R Z7689 u40 40) u92 92),Z1962,Z1962⟩,Z3019,(R Z4824 u72 72)⟩,⟨⟨(R Z1172 u24 24),Z6793,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R Z2239 u108 108),Z3373,Z5263⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u12 12),Z5526,(R (R Z166 u3 3) u12 12),(R (R Z166 u3 3) u12 12)⟩,⟨(R u93 Z1484 93),Z7285,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2529 49),Z3688⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5738,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z7544 u40 40),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,Z2778,Z4535⟩,⟨⟨Z1019,Z6382,Z1019,Z1019⟩,⟨(R (R u39 Z1999 39) u40 40),Z7738,(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,(R u127 Z3043 127),(R Z4852 u72 72)⟩,⟨⟨Z1200,(R (R Z6821 u24 24) u40 40),Z1200,Z1200⟩,(R u109 Z2314 109),Z3456,(R Z5310 u60 60)⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),(R Z5569 u60 60),(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z7346 u92 92) u108 108),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R u49 Z2578 49),Z3762⟩,⟨⟨Z776,Z5809,Z776,Z776⟩,⟨Z1827,(R Z7589 u40 40),Z1827,Z1827⟩,(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R Z4772 u72 72)⟩,⟨⟨Z1065,(R Z6478 u24 24),Z1065,Z1065⟩,⟨Z2145,(R Z7772 u40 40),Z2145,Z2145⟩,(R u128 Z3199 128),(R Z4887 u72 72)⟩,⟨⟨Z1315,(R Z6860 u40 40),Z1315,Z1315⟩,(R u45 Z2335 45),Z3524,(R Z5400 u60 60)⟩⟩,⟨⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z5638,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u29 Z1565 29),Z7395,(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2628,Z3843⟩,⟨⟨Z924,(R Z5998 u40 40),Z924,Z924⟩,⟨(R Z1865 u108 108),(R (R Z7637 u24 24) u92 92),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R Z2970 u60 60),(R Z4797 u72 72)⟩,⟨⟨Z1134,(R Z6574 u108 108),Z1134,Z1134⟩,⟨(R Z2188 u108 108),(R Z7810 u40 40),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3319,(R Z5219 u60 60)⟩,⟨⟨Z1358,(R Z7099 u40 40),Z1358,Z1358⟩,(R u109 Z2409 109),Z3585,Z5441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z5449,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1369,(R Z7112 u24 24),Z1369,Z1369⟩,Z2435,Z3595⟩,⟨⟨(R u14 Z465 14),Z5657,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1590 93),(R Z7493 u40 40),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2664,Z3866⟩,⟨⟨Z936,Z6046,Z936,Z936⟩,⟨Z1871,(R Z7658 u24 24),Z1871,Z1871⟩,Z2985,(R Z4806 u72 72)⟩,⟨⟨Z1143,(R Z6610 u40 40),Z1143,Z1143⟩,⟨Z2199,Z7846,Z2199,Z2199⟩,Z3327,Z5233⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z5492,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1418,Z7218,Z1418,Z1418⟩,(R u113 Z2507 113),Z3649⟩,⟨⟨(R u76 Z545 76),Z5712,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7515 u92 92) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2731 u125 125),Z4235⟩,⟨⟨Z991,Z6242,Z991,Z991⟩,⟨Z1971,(R Z7703 u92 92),Z1971,Z1971⟩,(R u127 Z3026 127),(R Z4833 u72 72)⟩,⟨⟨Z1184,(R Z6799 u108 108),Z1184,Z1184⟩,Z2253,Z3397,(R Z5274 u60 60)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5535,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1490 93),(R Z7320 u24 24),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2550 113),Z3729⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z5750 u60 60),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u39 Z1782 39),(R (R Z7570 u24 24) u40 40),(R u39 Z1782 39),(R u39 Z1782 39)⟩,(R Z2784 u120 120),Z4655⟩,⟨⟨Z1034,Z6426,Z1034,Z1034⟩,⟨Z2067,(R Z7744 u40 40),Z2067,Z2067⟩,(R u128 Z3083 128),(R Z4859 u72 72)⟩,⟨⟨(R (R Z1251 u72 72) u120 120),(R (R Z6832 u92 92) u108 108),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,(R u109 Z2321 109),Z3464,Z5345⟩⟩,⟨⟨⟨Z308,(R Z5584 u60 60),Z308,Z308⟩,⟨(R u93 Z1527 93),(R Z7362 u40 40),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2590 49),Z3793⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5855,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1838,(R (R Z7605 u40 40) u108 108),Z1838,Z1838⟩,(R u113 Z2927 113),(R Z4778 u72 72)⟩,⟨⟨Z1095,(R (R Z6502 u40 40) u92 92),Z1095,Z1095⟩,⟨Z2157,Z7784,Z2157,Z2157⟩,(R u128 (R u127 Z3246 127) 128),(R Z4896 u72 72)⟩,⟨⟨Z1329,(R (R Z6974 u24 24) u40 40),Z1329,Z1329⟩,(R u109 Z2356 109),Z3536,Z5418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5455,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1381,(R Z7137 u40 40),Z1381,Z1381⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3617⟩,⟨⟨(R Z483 u12 12),Z5666,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z7501 u24 24) u92 92),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,Z2674,Z3875⟩,⟨⟨Z958,(R Z6070 u40 40),Z958,Z958⟩,⟨Z1924,(R (R Z7663 u24 24) u40 40),Z1924,Z1924⟩,Z2990,(R Z4811 u72 72)⟩,⟨⟨Z1147,(R Z6646 u108 108),Z1147,Z1147⟩,Z2229,Z3341,Z5248⟩⟩,⟨⟨⟨Z141,Z5501,Z141,Z141⟩,⟨(R u29 Z1468 29),(R Z7239 u92 92),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2515 113),Z3675⟩,⟨⟨(R u67 Z555 67),Z5720,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨Z1723,(R Z7531 u40 40),Z1723,Z1723⟩,(R u56 Z2748 56),Z4265⟩,⟨⟨Z998,Z6278,Z998,Z998⟩,⟨Z1975,(R (R Z7709 u40 40) u92 92),Z1975,Z1975⟩,(R u127 Z3031 127),(R Z4839 u72 72)⟩,⟨⟨Z1193,(R Z6807 u92 92),Z1193,Z1193⟩,(R u45 Z2297 45),Z3422,Z5293⟩⟩,⟨⟨⟨(R u14 Z261 14),Z5540,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1496 93),(R (R Z7332 u24 24) u92 92),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2554 113),Z3738⟩,⟨⟨Z724,(R Z5780 u60 60),Z724,Z724⟩,⟨(R u67 Z1811 67),(R Z7576 u24 24),(R u67 Z1811 67),(R u67 Z1811 67)⟩,(R u56 (R u39 Z2797 39) 56),Z4687⟩,⟨⟨(R Z1039 u92 92),(R (R Z6451 u24 24) u92 92),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2083,(R Z7750 u108 108),Z2083,Z2083⟩,Z3158,(R Z4870 u72 72)⟩,⟨⟨(R u29 Z1255 29),Z6845,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R (R u109 Z2328 109) u125 125),Z3493,(R Z5360 u60 60)⟩⟩,⟨⟨⟨(R u39 Z320 39),Z5602,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1535 93),Z7367,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2604 113),Z3800⟩,⟨⟨Z883,Z5958,Z883,Z883⟩,⟨Z1848,(R Z7610 u40 40),Z1848,Z1848⟩,(R u113 Z2939 113),(R Z4786 u72 72)⟩,⟨⟨(R Z1118 u24 24),(R Z6518 u92 92),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2180,(R (R Z7798 u40 40) u108 108),Z2180,Z2180⟩,(R u128 (R u127 Z3294 127) 128),Z5196⟩,⟨⟨Z1343,(R Z7045 u40 40),Z1343,Z1343⟩,(R u109 Z2363 109),Z3543,(R Z5428 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z5461 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1406,(R Z7148 u40 40),Z1406,Z1406⟩,(R u128 (R u80 Z2471 80) 128),Z3632⟩,⟨⟨Z524,(R Z5677 u60 60),Z524,Z524⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z7505 u24 24) u108 108),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,Z2678,Z3881⟩,⟨⟨Z967,Z6118,Z967,Z967⟩,⟨Z1951,(R (R Z7671 u24 24) u108 108),Z1951,Z1951⟩,Z2994,(R Z4816 u72 72)⟩,⟨⟨Z1167,Z6682,Z1167,Z1167⟩,(R Z2236 u108 108),Z3357,(R Z5255 u60 60)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z5516,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R u29 Z1476 29),(R (R Z7265 u40 40) u108 108),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u49 Z2524 49),Z3682⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5733,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1750,(R Z7541 u40 40),Z1750,Z1750⟩,Z2769,Z4495⟩,⟨⟨Z1005,Z6366,Z1005,Z1005⟩,⟨(R u39 Z1994 39),(R Z7725 u92 92),(R u39 Z1994 39),(R u39 Z1994 39)⟩,(R u127 Z3037 127),(R (R Z4846 u60 60) u72 72)⟩,⟨⟨Z1197,Z6812,Z1197,Z1197⟩,(R u45 Z2304 45),Z3452,Z5301⟩⟩,⟨⟨⟨Z270,Z5554,Z270,Z270⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z7341 u24 24),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R u113 Z2558 113),Z3758⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5802,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1821,(R (R Z7581 u92 92) u108 108),Z1821,Z1821⟩,(R u56 Z2841 56),(R Z4769 u72 72)⟩,⟨⟨(R u29 Z1044 29),(R (R Z6466 u24 24) u108 108),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2121 109),(R (R Z7769 u40 40) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3183,(R Z4883 u72 72)⟩,⟨⟨(R u93 Z1293 93),(R Z6857 u40 40),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u45 Z2332 45),Z3503,Z5376⟩⟩,⟨⟨⟨Z354,Z5612,Z354,Z354⟩,⟨(R u29 Z1555 29),(R Z7380 u108 108),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2614 113),Z3830⟩,⟨⟨Z908,(R Z5982 u24 24),Z908,Z908⟩,⟨Z1857,(R (R Z7634 u24 24) u92 92),Z1857,Z1857⟩,Z2953,(R Z4793 u72 72)⟩,⟨⟨Z1124,Z6546,Z1124,Z1124⟩,⟨(R Z2185 u108 108),(R Z7803 u40 40),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u128 Z3303 128),Z5211⟩,⟨⟨(R Z1355 u92 92),(R Z7060 u40 40),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u45 (R u39 Z2393 39) 45),Z3575,Z5434⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z5476,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨(R Z1410 u92 92),Z7182,(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u49 Z2496 49),Z3641⟩,⟨⟨(R (R Z536 u3 3) u12 12),Z5696,(R (R Z536 u3 3) u12 12),(R (R Z536 u3 3) u12 12)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z7510 u24 24),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u113 Z2713 113),(R Z4025 u72 72)⟩,⟨⟨(R u67 Z972 67),Z6150,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨Z1963,(R (R Z7697 u40 40) u92 92),Z1963,Z1963⟩,(R (R Z3021 u60 60) u63 63),(R Z4826 u72 72)⟩,⟨⟨(R Z1173 u24 24),(R Z6794 u24 24),(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R Z2240 u108 108),Z3382,(R Z5265 u60 60)⟩⟩,⟨⟨⟨(R u76 (R u67 Z175 67) 76),Z5527,(R u76 (R u67 Z175 67) 76),(R u76 (R u67 Z175 67) 76)⟩,⟨(R u93 Z1485 93),(R Z7308 u24 24),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2530 49),Z3708⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z5740 u60 60),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z7546 u108 108),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,Z2779,(R Z4543 u60 60)⟩,⟨⟨Z1022,Z6386,Z1022,Z1022⟩,⟨(R (R u39 Z2000 39) u40 40),Z7739,(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,(R u127 Z3044 127),(R Z4853 u72 72)⟩,⟨⟨Z1228,(R (R Z6822 u24 24) u108 108),Z1228,Z1228⟩,(R u109 Z2315 109),Z3458,Z5322⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),Z5572,(R (R (R Z297 u69 69) u72 72) u78 78),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,⟨(R u29 Z1507 29),(R Z7351 u92 92),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2579 49),Z3763⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5838,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1828,(R Z7597 u40 40),Z1828,Z1828⟩,(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R Z4773 u72 72)⟩,⟨⟨(R u93 Z1070 93),(R Z6482 u24 24),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2150,(R Z7773 u40 40),Z2150,Z2150⟩,(R Z3209 u125 125),(R Z4889 u72 72)⟩,⟨⟨Z1321,(R Z6861 u40 40),Z1321,Z1321⟩,(R u45 (R u14 Z2336 14) 45),Z3527,Z5403⟩⟩,⟨⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R Z5644 u60 60),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u29 Z1567 29),(R Z7489 u24 24),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u56 Z2634 56),Z3855⟩,⟨⟨Z927,Z6006,Z927,Z927⟩,⟨(R Z1866 u108 108),(R (R Z7641 u24 24) u92 92),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2976,(R Z4800 u72 72)⟩,⟨⟨Z1135,Z6578,Z1135,Z1135⟩,⟨Z2189,(R Z7825 u108 108),Z2189,Z2189⟩,Z3320,Z5220⟩,⟨⟨(R Z1359 u92 92),(R Z7100 u108 108),(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u127 (R u109 Z2411 109) 127),Z3589,Z5443⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21878 ok21878)
