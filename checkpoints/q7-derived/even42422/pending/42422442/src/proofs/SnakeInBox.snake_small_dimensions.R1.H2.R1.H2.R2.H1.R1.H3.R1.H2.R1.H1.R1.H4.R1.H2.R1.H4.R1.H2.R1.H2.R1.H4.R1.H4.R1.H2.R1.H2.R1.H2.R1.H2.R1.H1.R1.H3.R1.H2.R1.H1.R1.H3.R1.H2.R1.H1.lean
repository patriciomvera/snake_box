import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s32411 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 129749620490288) (lf 57349)) (node (lf 127005875364007) (lf 7896125281440327368728) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821732469624815622) (lf 1062934733740933134) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 140746884251660) (lf 16577781927) (lf 16577781927))) (node (node (lf 4899086345) (lf 819744752580083736) (lf 1098987168514834502) (lf 4899086345)) (node (lf 131404458746023) (lf 112163608428616) (lf 131404458746023) (lf 131404458746023)) (node (lf 130856783528134) (lf 107762541953072) (lf 130856783528134) (lf 130856783528134)) (node (lf 1657386792527724592) (lf 1071938082557001748) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 26939175837705) (lf 963870386754863158) (lf 26939175837705) (lf 26939175837705)) (node (lf 93696104730989123407757334) (lf 7379517383576880857140) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287348821) (lf 630578717843881992) (lf 53332287348821) (lf 53332287348821)) (node (lf 115457101795695841518534718) (lf 8707754997987748134934) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3825410071) (lf 8264925050528321617936) (lf 3825410071) (lf 3825410071)) (node (lf 1548349) (lf 1144024264971616328) (lf 1548349) (lf 1548349)) (node (lf 17114587351) (lf 7969876220142187741192) (lf 17114587351) (lf 17114587351)) (node (lf 3375405) (lf 1153040262869221412) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1204363) (lf 3211631) (lf 140753863868464) (lf 1204363)) (node (lf 1333096278577676296) (lf 100067101294636) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 44535120437257) (lf 882790749182656534) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234301610) (lf 8781388847497343172622) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1138699) (lf 13087703092) (lf 1108016358136594512) (lf 1138699)) (node (lf 4362477613) (lf 1015892) (lf 4362477613) (lf 4362477613)) (node (lf 12396644407632368042000) (lf 882806692436803640) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8389566517) (lf 1062930883168305172) (lf 8389566517) (lf 8389566517))) (node (node (lf 1204243) (lf 112163272949836) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 963869284625989684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509769) (lf 7231799291609604079624) (lf 123709622509769) (lf 123709622509769)) (node (lf 141303352131776) (lf 6789149506826970382372) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 84122774184073) (lf 918813497142902800) (lf 84122774184073) (lf 84122774184073)) (node (lf 516151) (lf 738675560167014408) (lf 516151) (lf 516151)) (node (lf 876647) (lf 1098953083654373384) (lf 876647) (lf 876647)) (node (lf 3359035) (lf 828753596270444582) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074084997) (lf 3539321) (lf 1107986671322398776) (lf 11074084997)) (node (lf 59926672416781) (lf 117659421818926) (lf 59926672416781) (lf 59926672416781)) (node (lf 13490495625) (lf 891802896575283236) (lf 13490495625) (lf 13490495625)) (node (lf 1080994218402152652) (lf 1098956382189256718) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 95117487743109) (lf 14362001475) (lf 95117487743109) (lf 95117487743109)) (node (lf 1482805) (lf 7527082324569524437036) (lf 1482805) (lf 1482805)) (node (lf 102762089264516544363790356) (lf 1071964473856475204) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140204310323415) (lf 738672807629848598) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 99516071190661) (lf 139646433460291) (lf 99516071190661) (lf 99516071190661)) (node (lf 466969) (lf 918834385179476022) (lf 466969) (lf 466969)) (node (lf 2056413) (lf 8707601867903835865096) (lf 2056413) (lf 2056413)) (node (lf 3326217) (lf 1071946878650023972) (lf 3326217) (lf 3326217))) (node (node (lf 188431) (lf 112160387203096) (lf 188431) (lf 188431)) (node (lf 141300197744825) (lf 1062934733338279944) (lf 141300197744825) (lf 141300197744825)) (node (lf 8929278100447367282850) (lf 5534689831825006821388) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293509) (lf 1071947978161913894) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764852231) (lf 3539327) (lf 1098986069003206724) (lf 4764852231)) (node (lf 1062952877763674252) (lf 109963377180726) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928820162573) (lf 891803996086911014) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203907735727) (lf 1153003977911222292) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 9731956871) (lf 819749701120606252) (lf 9731956871) (lf 9731956871)) (node (lf 6936804533563976614036) (lf 8855446056262632734764) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215052822) (lf 138005084799056) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 206716105588792) (lf 1107967979624464406) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 118207768879239) (lf 109960827043856) (lf 118207768879239) (lf 118207768879239)) (node (lf 11585104751533025017898) (lf 963875879145603136) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6241820749) (lf 972852292208689160) (lf 6241820749) (lf 6241820749)) (node (lf 3408159) (lf 1153029267752779812) (lf 3408159) (lf 3408159))) (node (node (lf 1400995) (lf 7896017195049270280216) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 828747552983023628) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 972854491231944716) (lf 15369543845) (lf 15369543845)) (node (lf 3178833) (lf 1107986671322202160) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286731) (lf 3473761) (lf 17180524592) (lf 286731)) (node (lf 1035927981061849222) (lf 1008889885857841176) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490512007) (lf 1130493676355878932) (lf 13490512007) (lf 13490512007)) (node (lf 131956832239816) (lf 1153051256375050252) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 110510650499207) (lf 107212584943640) (lf 1153040265150922822) (lf 110510650499207)) (node (lf 1071952929991475342) (lf 131954818023496) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130856783495310) (lf 10402529328) (lf 130856783495310) (lf 130856783495310)) (node (lf 17248952557) (lf 7969822183543728963604) (lf 17248952557) (lf 17248952557))) (node (node (lf 44533509398541) (lf 1144021519950659638) (lf 44533509398541) (lf 44533509398541)) (node (lf 105015777091751) (lf 8265006135112823734324) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288983) (lf 8707502788712033533960) (lf 6510288983) (lf 6510288983)) (node (lf 9445881521099734106334) (lf 1107967979624726550) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 48932092846103) (lf 810727106085814288) (lf 48932092846103) (lf 48932092846103)) (node (lf 4094074925) (lf 8855446073854818779212) (lf 4094074925) (lf 4094074925)) (node (lf 6510288977) (lf 9076680864566774104072) (lf 6510288977) (lf 6510288977)) (node (lf 3440943) (lf 1153055656032239652) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1597587) (lf 3309935) (lf 7969876246530466807864) (lf 1597587)) (node (lf 3154485291) (lf 11543412780) (lf 3154485291) (lf 3154485291)) (node (lf 99135164195684672269221896) (lf 972862741730230294) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129722466349) (lf 747675608838094862) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13624254603) (lf 12885450816) (lf 9076861052532334362712) (lf 13624254603)) (node (lf 4362477585) (lf 14362312790) (lf 4362477585) (lf 4362477585)) (node (lf 101553901350691461164236816) (lf 1062950677531951160) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 134706416615604) (lf 140747421122580) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 12013707411) (lf 1144026463994478659) (lf 12013707411) (lf 12013707411)) (node (lf 3825655861) (lf 1080962874937835572) (lf 3825655861) (lf 3825655861)) (node (lf 123159866687688) (lf 8707538817509052563464) (lf 123159866687688) (lf 123159866687688)) (node (lf 3318163) (lf 7969741127546529169444) (lf 3318163) (lf 3318163))) (node (node (lf 119309428007063) (lf 8265105194513416765456) (lf 119309428007063) (lf 119309428007063)) (node (lf 1040447) (lf 85221278351368) (lf 1040447) (lf 1040447)) (node (lf 1990885) (lf 9002983960264349253640) (lf 1990885) (lf 1990885)) (node (lf 3522875) (lf 9076626837863919976486) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221601413) (lf 3391869) (lf 9003074058645175894072) (lf 13221601413)) (node (lf 90673421184014633310388236) (lf 139649654702126) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1679563) (lf 1130533259848810532) (lf 1679563) (lf 1679563)) (node (lf 1067481769849749676) (lf 9076861011850404134926) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 774698310208405636) (lf 15033983072) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64325255864341) (lf 810742499248603180) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400518164) (lf 140754334285892) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1144050111280365782) (lf 9002749780780306956310) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 810731505810817156) (lf 7084234350616960499728) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 106115288703129) (lf 1008906378532257846) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056415) (lf 6789149491433807593480) (lf 2056415) (lf 2056415)) (node (lf 3162383) (lf 7231952429390097743908) (lf 3162383) (lf 3162383))) (node (node (lf 794649) (lf 131951596797976) (lf 794649) (lf 794649)) (node (lf 1153027620231151800) (lf 1107970729612066824) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693605) (lf 9076473701182937939980) (lf 7315693605) (lf 7315693605)) (node (lf 3227975) (lf 1153040263003439142) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9597689991) (lf 783715955024183312) (lf 9002983993249698086980) (lf 9597689991)) (node (lf 26941189316623) (lf 123157516910646) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939107644646129676) (lf 972868789379727398) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911023) (lf 8707601874500905631764) (lf 16040911023) (lf 16040911023))) (node (node (lf 783705509597364358) (lf 1144008874291871788) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002857884217955877012) (lf 8264952088618760306734) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 1130533263338471512) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089211) (lf 828744800177422358) (lf 2089211) (lf 2089211))) (node (node (lf 819738705199775878) (lf 123154966773776) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1548443) (lf 8855446067257749012544) (lf 1548443) (lf 1548443)) (node (lf 15034196172) (lf 1107960283043069960) (lf 15034196172) (lf 15034196172)) (node (lf 3309861) (lf 9002902910864219226148) (lf 3309861) (lf 3309861))) (node (node (lf 88255274414894044026257412) (lf 7896026202248525037592) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115941660810297348) (lf 137998105182220) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927719) (lf 140746883989516) (lf 7449927719) (lf 7449927719)) (node (lf 3391829) (lf 972885277557686320) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138821) (lf 3195235) (lf 1108004263508508720) (lf 1138821)) (node (lf 2617548809) (lf 963853891463200792) (lf 2617548809) (lf 2617548809)) (node (lf 1646665) (lf 1130504671472320532) (lf 1646665) (lf 1646665)) (node (lf 16108011720) (lf 6125057700878335901710) (lf 16108011720) (lf 16108011720))) (node (node (lf 110511187370117) (lf 1143997876692082712) (lf 1153055658313941062) (lf 110511187370117)) (node (lf 35737416622125) (lf 117661435084876) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535388905489) (lf 129752774836272) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443662547) (lf 7969876226739257507860) (lf 16443662547) (lf 16443662547))) (node (node (lf 5436219409) (lf 109956800512067) (lf 5436219409) (lf 5436219409)) (node (lf 135802102669463) (lf 8855337974269622157364) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288981) (lf 6789068426640514777096) (lf 6510288981) (lf 6510288981)) (node (lf 9408965512754617893054) (lf 9076770944255903072278) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 31337759285257) (lf 864770298930003984) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559213) (lf 131949717749844) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564942040) (lf 8707754990291166740488) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391797) (lf 91264834207782) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409359877) (lf 3457393) (lf 891813886658396216) (lf 1409359877)) (node (lf 11745452171) (lf 11543740460) (lf 11745452171) (lf 11745452171)) (node (lf 119310502125765) (lf 747687708499165220) (lf 119310502125765) (lf 119310502125765)) (node (lf 110016824881924623227781164) (lf 140747018207246) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1155085) (lf 13423370312) (lf 1153055659521900632) (lf 1155085)) (node (lf 1466419) (lf 139653010145376) (lf 1466419) (lf 1466419)) (node (lf 16309182611) (lf 140754334187576) (lf 16309182611) (lf 16309182611)) (node (lf 2023543) (lf 9076861015148939018260) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 8322187331) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 466999) (lf 864791189650931766) (lf 466999) (lf 466999)) (node (lf 123159866572952) (lf 1153003977105915912) (lf 123159866572952) (lf 123159866572952)) (node (lf 3482023) (lf 9076545771971115532324) (lf 3482023) (lf 3482023))) (node (node (lf 119309428007049) (lf 9371954874934276915216) (lf 119309428007049) (lf 119309428007049)) (node (lf 12819292335) (lf 882790748243132424) (lf 12819292335) (lf 12819292335)) (node (lf 1990887) (lf 9076861008551869251592) (lf 1990887) (lf 1990887)) (node (lf 3440961) (lf 9002893904764476096550) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7231862348606289805445) (lf 3506557) (lf 7969885260326791331908) (lf 7231862348606289805445)) (node (lf 130303739125925) (lf 112162266251316) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663115) (lf 1130538757407031332) (lf 1663115) (lf 1663115)) (node (lf 13503584177088541573222) (lf 675621311187435540) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 918828891447050372) (lf 1015875) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568007182266614972436) (lf 8265042159511796252716) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 65426915254295) (lf 1130533262130511942) (lf 65426915254295) (lf 65426915254295)) (node (lf 1144050110474928310) (lf 7305658333195195957270) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 3691192343) (lf 8855121781696298680336) (lf 3691192343) (lf 3691192343)) (node (lf 105565532897432) (lf 9371954895824997842998) (lf 105565532897432) (lf 105565532897432)) (node (lf 1728667) (lf 7969741112153366380552) (lf 1728667) (lf 1728667)) (node (lf 3195157) (lf 8707691955289546227748) (lf 3195157) (lf 3195157))) (node (node (lf 4362280977) (lf 7527046284777389129752) (lf 4362280977) (lf 4362280977)) (node (lf 565315) (lf 698139315498287116) (lf 565315) (lf 565315)) (node (lf 2007269) (lf 7305649320498383061004) (lf 2007269) (lf 2007269)) (node (lf 3424585) (lf 9076897053841562697766) (lf 3424585) (lf 3424585)))) (node (node (node (lf 10134610055) (lf 963877532305375248) (lf 9076861041537218084932) (lf 10134610055)) (node (lf 91276186993368266130636814) (lf 109964048269376) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1062970472097464460) (lf 1071947981182058534) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856946257) (lf 7231871355800711905300) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 26939175854093) (lf 1080959579020197934) (lf 26939175854093) (lf 26939175854093)) (node (lf 65424767508519) (lf 8265042160611307880494) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116066455) (lf 1130537662727225452) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020088513050675347516) (lf 9076626829067826954262) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 963870386017198214) (lf 6420241635954756255760) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1564827) (lf 1008916274136907848) (lf 1564827) (lf 1564827)) (node (lf 794719) (lf 828737103596027912) (lf 794719) (lf 794719)) (node (lf 3260711) (lf 1062939679261327396) (lf 3260711) (lf 3260711))) (node (node (lf 810742502000967812) (lf 7896071238244798824472) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 918844288368394372) (lf 1071941932861472780) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1958119) (lf 9002893890470824935436) (lf 1958119) (lf 1958119)) (node (lf 3408215) (lf 140750642249776) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138823) (lf 3178861) (lf 140753326932016) (lf 1138823)) (node (lf 3825606693) (lf 9371954879332323426328) (lf 3825606693) (lf 3825606693)) (node (lf 48933703852103) (lf 738675561106538518) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906726091) (lf 7305649321597894688782) (lf 15906726091) (lf 15906726091))) (node (node (lf 900799099506311300) (lf 11678277678) (lf 140751984590928) (lf 900799099506311300)) (node (lf 3288719377) (lf 139651667968076) (lf 3288719377) (lf 3288719377)) (node (lf 62128917192777) (lf 135250333057072) (lf 62128917192777) (lf 62128917192777)) (node (lf 16309182643) (lf 8707754996888236507156) (lf 16309182643) (lf 16309182643))) (node (node (lf 79724123619464) (lf 1080973869248479299) (lf 79724123619464) (lf 79724123619464)) (node (lf 7010591510958326464662) (lf 918833288352202804) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288969) (lf 8707529810309797806088) (lf 6510288969) (lf 6510288969)) (node (lf 141303419248833) (lf 1153052356557783062) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 5972893705) (lf 8855337954478412857360) (lf 5972893705) (lf 5972893705)) (node (lf 4362592303) (lf 1144037459111149664) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668568) (lf 1153030365385375752) (lf 140752589668568) (lf 140752589668568)) (node (lf 3424567) (lf 1107976775717486630) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630683653) (lf 3408249) (lf 9076689898154307928120) (lf 4630683653)) (node (lf 1417261) (lf 105564793733166) (lf 1417261) (lf 1417261)) (node (lf 119310502125705) (lf 828752501791981604) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507057823949) (lf 891790796914212878) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9887797121270329483274) (lf 1335380) (lf 1153056760375722092) (lf 9887797121270329483274)) (node (lf 16308936883) (lf 7084333445201925619756) (lf 16308936883) (lf 16308936883)) (node (lf 48933972254741) (lf 972885282054144068) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 738672805482364950) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981044251920580612) (lf 117656066375747) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 466997) (lf 7896107283534492270646) (lf 466997) (lf 466997)) (node (lf 12765696389844770111562) (lf 7231862342004387381256) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 3211529) (lf 891802890870849572) (lf 3211529) (lf 3211529))) (node (node (lf 972878684850667656) (lf 98966247473176) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1581121) (lf 85221278613512) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 1153056753664835592) (lf 1925315) (lf 1925315)) (node (lf 3178821) (lf 8707755006783841157158) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2617319431) (lf 3408255) (lf 1153030369411907652) (lf 2617319431)) (node (lf 130303739076749) (lf 131953475846196) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388921869) (lf 137999849750566) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194347) (lf 675621313334919188) (lf 16175194347) (lf 16175194347))) (node (node (lf 9961448974183116652550) (lf 17047249022) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 103916265447573) (lf 1008900880974118956) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151174) (lf 129752774836304) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852466233) (lf 828744798566744086) (lf 7852466233) (lf 7852466233))) (node (node (lf 84023517546404981246148614) (lf 95667175669776) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 499755) (lf 8265042170506912530496) (lf 499755) (lf 499755)) (node (lf 1810525) (lf 828737101985349640) (lf 1810525) (lf 1810525)) (node (lf 3227927) (lf 7305793448880598712356) (lf 3227927) (lf 3227927))) (node (node (lf 303139) (lf 774702707113295896) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 747682759690207244) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 747674509326467084) (lf 15906676933) (lf 15906676933)) (node (lf 3375437) (lf 101160438923312) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13355901063) (lf 13087473688) (lf 1153056757691367492) (lf 13355901063)) (node (lf 91277957943850287122137102) (lf 123158187999296) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13624729743) (lf 1130538757541249062) (lf 13624729743) (lf 13624729743)) (node (lf 1657386792662171728) (lf 882786895388868628) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 3288473615) (lf 107214463991860) (lf 3288473615) (lf 3288473615)) (node (lf 93694038668630720082395158) (lf 1008901980485746734) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076770979996205891734) (lf 140754334679156) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089087) (lf 8707745990788493377558) (lf 2089087) (lf 2089087))) (node (node (lf 13745439023113) (lf 8264916043329066860560) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056371) (lf 8855446071655795523656) (lf 2056371) (lf 2056371)) (node (lf 15101321431) (lf 9002839845076273135624) (lf 15101321431) (lf 15101321431)) (node (lf 3424553) (lf 140748494864420) (lf 3424553) (lf 3424553))) (node (node (lf 1368103) (lf 8855337958876459368472) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 738675560569667598) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 1062926485121794060) (lf 16577847527) (lf 16577847527)) (node (lf 3359067) (lf 1098987168514752560) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 90117) (lf 3375457) (lf 130849266335792) (lf 90117)) (node (lf 819750800901554310) (lf 8855355973274968883224) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12027736550504384708614) (lf 140754333843470) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503777959) (lf 8707836057283482812428) (lf 15503777959) (lf 15503777959))) (node (node (lf 4899151881) (lf 864774695835664408) (lf 1107994367903793222) (lf 4899151881)) (node (lf 131403384938639) (lf 13422461000) (lf 131403384938639) (lf 131403384938639)) (node (lf 122059348295822) (lf 138001863180336) (lf 122059348295822) (lf 122059348295822)) (node (lf 16175194349) (lf 140747420860436) (lf 16175194349) (lf 16175194349))) (node (node (lf 44531361882121) (lf 963877534855512118) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717107957927) (lf 819754093865517108) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106603593) (lf 630578719991365640) (lf 48934106603593) (lf 48934106603593)) (node (lf 141304358953199) (lf 1153030366324899862) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 5972893719) (lf 783705508321542160) (lf 5972893719) (lf 5972893719)) (node (lf 4362575925) (lf 963882476215369804) (lf 4362575925) (lf 4362575925)) (node (lf 2089183) (lf 8707745983091911983112) (lf 2089183) (lf 2089183)) (node (lf 3391789) (lf 9003074047650059616292) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335435) (lf 3244399) (lf 140753998102576) (lf 1335435)) (node (lf 1333096279248781320) (lf 105564659515436) (lf 1333096279248781320) (lf 1333096279248781320)) (node (lf 48933166948361) (lf 1130511268676403222) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941613) (lf 9002749776382260445198) (lf 1941613) (lf 1941613))) (node (node (lf 1006739467) (lf 12215148598) (lf 140753863868496) (lf 1006739467)) (node (lf 3288702993) (lf 17046683732) (lf 3288702993) (lf 3288702993)) (node (lf 12396716465226405969936) (lf 1130511270958104632) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7852433461) (lf 1071938082557263892) (lf 7852433461) (lf 7852433461))) (node (node (lf 1543675923) (lf 963882476215304259) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 8855446060660679245876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509721) (lf 7305586267904576503816) (lf 123709622509721) (lf 123709622509721)) (node (lf 3162371) (lf 7231871364596804927524) (lf 3162371) (lf 3162371))) (node (node (lf 101715094462613) (lf 9371864802941729341456) (lf 101715094462613) (lf 101715094462613)) (node (lf 8523341879) (lf 1130493675550572552) (lf 8523341879) (lf 8523341879)) (node (lf 106994141370981130044981282) (lf 1107960283043332104) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391803) (lf 7969822193439333613606) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 140749837041720) (lf 13221568645)) (node (lf 59926403915789) (lf 123156980039726) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564270217) (lf 90170356006948) (lf 14564270217) (lf 14564270217)) (node (lf 1080994218402152620) (lf 1107963581578215438) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 112709673787525) (lf 14362894422) (lf 112709673787525) (lf 112709673787525)) (node (lf 64324987412517) (lf 810742496564248620) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632852) (lf 1107993270875504708) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204310323383) (lf 7969732112650693017622) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 810731505810817156) (lf 83572547584016) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 106115288719541) (lf 7896125297933001785398) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810587) (lf 9002749773083725561864) (lf 1810587) (lf 1810587)) (node (lf 3178765) (lf 1098968476816900132) (lf 3178765) (lf 3178765))) (node (node (lf 1288081174635397134) (lf 10201235480) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 141300197728441) (lf 1130533257969762312) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876069) (lf 666609716033650700) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 1107976775717748774) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617434119) (lf 10939924496) (lf 1107993268392165444) (lf 2617434119)) (node (lf 8707709974640019669132) (lf 112162400469046) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551661581) (lf 1130512369261789222) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194287) (lf 738671705970737172) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745239183) (lf 918828892922937388) (lf 11745239183) (lf 11745239183)) (node (lf 9002857885867424759972) (lf 1008900882853265452) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748167) (lf 138005219033168) (lf 119311441748167) (lf 119311441748167)) (node (lf 206715971371064) (lf 140747555078166) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 118209782161559) (lf 112159850332176) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564861) (lf 105561438453824) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 1062924286098276360) (lf 8389369941) (lf 8389369941)) (node (lf 3440927) (lf 891802891542118436) (lf 3440927) (lf 3440927))) (node (node (lf 1466531) (lf 8264952076524132401176) (lf 1466531) (lf 1466531)) (node (lf 46734412161093) (lf 882790748511567884) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 1062926485121531916) (lf 1892455) (lf 1892455)) (node (lf 3211601) (lf 140749836845104) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 286739) (lf 3490145) (lf 1062968266563715120) (lf 286739)) (node (lf 8486322024707295297670) (lf 83571205898264) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503909063) (lf 747682760227078164) (lf 15503909063) (lf 15503909063)) (node (lf 16108011748) (lf 6051198666989325418510) (lf 16108011748) (lf 16108011748))) (node (node (lf 110511187370119) (lf 963853888912908312) (lf 9003074066341757288518) (lf 110511187370119)) (node (lf 1071961176664260750) (lf 13422788680) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1071978770662473870) (lf 16844980272) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 140753663541484) (lf 8707691946493453205524) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 3288473609) (lf 105558753960000) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091735) (lf 864790092823658548) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973401673) (lf 1152999579059339272) (lf 5973401673) (lf 5973401673)) (node (lf 9445881521099734106302) (lf 140747555340310) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1677893641) (lf 819734305340571664) (lf 1677893641) (lf 1677893641)) (node (lf 8389107765) (lf 1008918475039309900) (lf 8389107765) (lf 8389107765)) (node (lf 12986944728738600517712) (lf 1153029265873731592) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457327) (lf 1153056755543883812) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7158066364012550996100) (lf 3342703) (lf 9002893914660080746552) (lf 7158066364012550996100)) (node (lf 11745468587) (lf 117659287601196) (lf 11745468587) (lf 11745468587)) (node (lf 12101460469257547055112) (lf 1107970730551590934) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 68726792233005) (lf 1153012773601722382) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11476787339) (lf 13087801408) (lf 1153051261475323992) (lf 11476787339)) (node (lf 7583834161) (lf 139652339056726) (lf 7583834161) (lf 7583834161)) (node (lf 5839167571) (lf 1071957876786708536) (lf 5839167571) (lf 5839167571)) (node (lf 16443654324) (lf 8707836061681529323540) (lf 16443654324) (lf 16443654324))) (node (node (lf 14161191059) (lf 117653516222531) (lf 14161191059) (lf 14161191059)) (node (lf 4362543159) (lf 1144013269855338548) (lf 4362543159) (lf 4362543159)) (node (lf 123159866687640) (lf 8781325793804024987656) (lf 123159866687640) (lf 123159866687640)) (node (lf 3350935) (lf 8707610890496253411364) (lf 3350935) (lf 3350935))) (node (node (lf 101715094446217) (lf 8855401004873196158992) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575607) (lf 137997836484616) (lf 12953575607) (lf 12953575607)) (node (lf 1876163) (lf 1153040260990173192) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 7305793449980110340134) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3416479) (lf 9076861034940148318264) (lf 11074183301)) (node (lf 90673421238059478307651596) (lf 100067638165556) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15772262603) (lf 1071946881670430756) (lf 15772262603) (lf 15772262603)) (node (lf 1080994217999302828) (lf 1153052356020912142) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 918813498284261508) (lf 16107462768) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64324987297813) (lf 7527091331768779194412) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 108862053679174) (lf 1761367) (lf 1761367)) (node (lf 1144050111280365750) (lf 9076536757075279380502) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 98966046916740) (lf 7526956208386795044880) (lf 98966046916740) (lf 98966046916740)) (node (lf 105565532897460) (lf 8265105215404137693238) (lf 105565532897460) (lf 105565532897460)) (node (lf 1826971) (lf 7231871349203642138632) (lf 1826971) (lf 1826971)) (node (lf 3211535) (lf 7305739405685070168100) (lf 3211535) (lf 3211535))) (node (node (lf 532497) (lf 10201563160) (lf 532497) (lf 532497)) (node (lf 140750441922748) (lf 140747891343368) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852564549) (lf 1153003977374351372) (lf 7852564549) (lf 7852564549)) (node (lf 3260743) (lf 9003074048749571244070) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10134560903) (lf 810737552788455440) (lf 9076770969544670511172) (lf 10134560903)) (node (lf 61026184060967) (lf 131953610063926) (lf 61026184060967) (lf 61026184060967)) (node (lf 1062970472097464516) (lf 1130522264866586662) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17114718383) (lf 9002749779680795328532) (lf 17114718383) (lf 17114718383))) (node (node (lf 1187857) (lf 810743601377476654) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424645268) (lf 8265006131814288850990) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415255) (lf 1108004265991782488) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056435) (lf 7969822184643240591382) (lf 2056435) (lf 2056435))) (node (node (lf 963853893275631750) (lf 131951059927056) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 2056381) (lf 9371954901322555981888) (lf 2056381) (lf 2056381)) (node (lf 1826911) (lf 140746615554056) (lf 1826911) (lf 1826911)) (node (lf 3326245) (lf 9076689887159191650340) (lf 3326245) (lf 3326245))) (node (node (lf 99517413499013) (lf 8264961083723387158552) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943859833552900) (lf 972862741059141644) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798663) (lf 8707691942095406694412) (lf 7986798663) (lf 7986798663)) (node (lf 3424597) (lf 1062957271447273520) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204357) (lf 3228003) (lf 140751984590896) (lf 1204357)) (node (lf 3825606695) (lf 9371909843336049639448) (lf 3825606695) (lf 3825606695)) (node (lf 44535120453701) (lf 882790749048438804) (lf 44535120453701) (lf 44535120453701)) (node (lf 16107995336) (lf 738668407435853838) (lf 16107995336) (lf 16107995336))) (node (node (lf 110511187435657) (lf 11544059948) (lf 1062968266563715152) (lf 110511187435657)) (node (lf 26941189365777) (lf 123158993305676) (lf 26941189365777) (lf 26941189365777)) (node (lf 62128917192781) (lf 138004547862576) (lf 62128917192781) (lf 62128917192781)) (node (lf 16443662515) (lf 9002893894868871446548) (lf 16443662515) (lf 16443662515))) (node (node (lf 79724190736521) (lf 963880282359513160) (lf 79724190736521) (lf 79724190736521)) (node (lf 135801968418983) (lf 900818889842688052) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973385289) (lf 7305577260705321746440) (lf 5973385289) (lf 5973385289)) (node (lf 141304358904033) (lf 9076861016248450646038) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 48929945329673) (lf 8265006115321614434320) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685058221) (lf 9371954913417183887446) (lf 12685058221) (lf 12685058221)) (node (lf 123709958095064) (lf 8781541966586139164680) (lf 123709958095064) (lf 123709958095064)) (node (lf 3424565) (lf 972868784883105830) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 7969885253729721565240) (lf 4630585349)) (node (lf 15772016811) (lf 139649520484396) (lf 15772016811) (lf 15772016811)) (node (lf 13490512069) (lf 1130494776941264932) (lf 13490512069) (lf 13490512069)) (node (lf 132507057873101) (lf 828740402130911246) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 42334217707533) (lf 13691543628) (lf 9076870070726705397868) (lf 42334217707533)) (node (lf 3691421747) (lf 16107143280) (lf 3691421747) (lf 3691421747)) (node (lf 1089988771729391762) (lf 1130512371275055172) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8523800663) (lf 1153051256911921172) (lf 8523800663) (lf 8523800663))) (node (node (lf 1220629) (lf 13087244372) (lf 1220629) (lf 1220629)) (node (lf 3825655833) (lf 7896071254737473241142) (lf 3825655833) (lf 3825655833)) (node (lf 778333) (lf 6125057697579801018376) (lf 778333) (lf 778333)) (node (lf 3547567) (lf 1153012775078117412) (lf 3547567) (lf 3547567))) (node (node (lf 828746454143238280) (lf 1080943083728535568) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 17114325175) (lf 1130511267736879112) (lf 17114325175) (lf 17114325175)) (node (lf 1892547) (lf 1153051256106614792) (lf 1892547) (lf 1892547)) (node (lf 3473729) (lf 9076680881059448520742) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1105927) (lf 3539325) (lf 8707755023276515573828) (lf 1105927)) (node (lf 130303739125901) (lf 12080283700) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772246155) (lf 140748495478820) (lf 15772246155) (lf 15772246155)) (node (lf 13503521126143666995246) (lf 6789077440436839301140) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 918828891648401540) (lf 1597564) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 93091568025198314593222676) (lf 918828887621337132) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 47834326425623) (lf 140750777180230) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986913369) (lf 747680006884605974) (lf 7986913369) (lf 7986913369))) (node (node (lf 5838675991) (lf 684626316519211024) (lf 5838675991) (lf 5838675991)) (node (lf 105565532881048) (lf 9372026953419035902006) (lf 105565532881048) (lf 105565532881048)) (node (lf 2056395) (lf 8707610875103090622472) (lf 2056395) (lf 2056395)) (node (lf 3277077) (lf 8781478931584518651940) (lf 3277077) (lf 3277077))) (node (node (lf 6509764625) (lf 774702704428941336) (lf 6509764625) (lf 6509764625)) (node (lf 581699) (lf 698140415009931276) (lf 581699) (lf 581699)) (node (lf 1876165) (lf 738667310071709708) (lf 1876165) (lf 1876165)) (node (lf 3457353) (lf 1153055656166457382) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11208351879) (lf 1080953530431176720) (lf 1153051260133146692) (lf 11208351879)) (node (lf 91277957943850287122169894) (lf 112163071557696) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854107422429315212) (lf 1130534359494672422) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856946225) (lf 747678907372978196) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 44531361898509) (lf 1144009973803499566) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424767508503) (lf 900815591307804718) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571270) (lf 1108015261108060268) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020088513050675216444) (lf 7305793441184017317910) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 963870385950048390) (lf 7084324422609508073488) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056383) (lf 109959484964936) (lf 2056383) (lf 2056383)) (node (lf 8523604055) (lf 7969822176946659196936) (lf 8523604055) (lf 8523604055)) (node (lf 3309863) (lf 1071946878650286116) (lf 3309863) (lf 3309863))) (node (node (lf 1026919682631049378) (lf 900803493995544600) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8412634141899923931268) (lf 1098963530625744908) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2023655) (lf 1153029266142167052) (lf 2023655) (lf 2023655)) (node (lf 3424599) (lf 108857020432432) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 1108016358136594480) (lf 1204359)) (node (lf 3288637449) (lf 1080947481775046680) (lf 3288637449) (lf 3288637449)) (node (lf 44535120453641) (lf 1130493676490096662) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726059) (lf 738668409583337486) (lf 15906726059) (lf 15906726059))) (node (node (lf 900803497552822404) (lf 11677491246) (lf 1099008059235991632) (lf 900803497552822404)) (node (lf 7583703087) (lf 14362001492) (lf 7583703087) (lf 7583703087)) (node (lf 62127843385361) (lf 138005219033136) (lf 62127843385361) (lf 62127843385361)) (node (lf 9224480056519836713138) (lf 9002902902068126203924) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731948684) (lf 109959484866627) (lf 9731948684) (lf 9731948684)) (node (lf 9076653869361651925158) (lf 963869282075836468) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288921) (lf 9002677715489687502856) (lf 6510288921) (lf 6510288921)) (node (lf 141304291786976) (lf 9076897045045469675542) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 5973155865) (lf 918813494458548240) (lf 5973155865) (lf 5973155865)) (node (lf 532543) (lf 698134917183275016) (lf 532543) (lf 532543)) (node (lf 140752589652184) (lf 972852292208951304) (lf 140752589652184) (lf 140752589652184)) (node (lf 3473719) (lf 140748628820006) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4630814725) (lf 3424633) (lf 1153030368606601272) (lf 4630814725)) (node (lf 24741897609229) (lf 109962840309806) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490512009) (lf 1130504672546062372) (lf 13490512009) (lf 13490512009)) (node (lf 132507057823917) (lf 8707754993589701623822) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9887797121270329483268) (lf 688195) (lf 1153056760912593012) (lf 9887797121270329483268)) (node (lf 12282388627) (lf 7527055302971760164908) (lf 12282388627) (lf 12282388627)) (node (lf 64327403610133) (lf 1130522266879852612) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826975031351) (lf 6789140491931134230550) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 83418980840614172431630340) (lf 1144031961552699459) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825639449) (lf 8265042165009354391606) (lf 3825639449) (lf 3825639449)) (node (lf 1827037) (lf 7305649318299359805448) (lf 1827037) (lf 1827037)) (node (lf 3227913) (lf 90165322580004) (lf 3227913) (lf 3227913))) (node (node (lf 972878684850651272) (lf 100065759117336) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362575921) (lf 137997836746760) (lf 4362575921) (lf 4362575921)) (node (lf 1925283) (lf 6051171644292049518604) (lf 1925283) (lf 1925283)) (node (lf 3195205) (lf 9076689888258703278118) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4764803079) (lf 3441023) (lf 972885277557784644) (lf 4764803079)) (node (lf 846771849111306380) (lf 12080611380) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928551710789) (lf 828753601303609382) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507192090799) (lf 7969669061156398088212) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 96216999387275) (lf 783720904101576748) (lf 96216999387275) (lf 96216999387275)) (node (lf 101716973625493) (lf 94566322176044) (lf 101716973625493) (lf 101716973625493)) (node (lf 103366625961301253300994070) (lf 138004547862608) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 206716105818200) (lf 891795194289455126) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 100615582834835) (lf 98965710602256) (lf 100615582834835) (lf 100615582834835)) (node (lf 516147) (lf 918839882737614912) (lf 516147) (lf 516147)) (node (lf 6510321749) (lf 882780298319101960) (lf 6510321749) (lf 6510321749)) (node (lf 3277079) (lf 882795692287361060) (lf 3277079) (lf 3277079))) (node (node (lf 319523) (lf 6641611576436974796824) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 1130494775330652172) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 828739301008605196) (lf 15906676901) (lf 15906676901)) (node (lf 3440973) (lf 972878680487821360) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13356032135) (lf 774708756306296856) (lf 972886377069412422) (lf 13356032135)) (node (lf 96218744414351) (lf 131954281152576) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040681615) (lf 140754334040102) (lf 16040681615) (lf 16040681615)) (node (lf 1657386792662171696) (lf 81369229557780) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 5435957263) (lf 98966986260532) (lf 5435957263) (lf 5435957263)) (node (lf 93696104730989123407855654) (lf 8855446057362144362542) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061472918) (lf 140753998405750) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14093884496544902529086) (lf 9076680872263355498518) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 31337759301653) (lf 8855211853688846254096) (lf 31337759301653) (lf 31337759301653)) (node (lf 1400987) (lf 1008916276016054344) (lf 1400987) (lf 1400987)) (node (lf 1843423) (lf 1153022668803866632) (lf 1843423) (lf 1843423)) (node (lf 3457321) (lf 8707836070477622345764) (lf 3457321) (lf 3457321))) (node (node (lf 3691372583) (lf 900803496679899160) (lf 3691372583) (lf 3691372583)) (node (lf 12027736550504451858498) (lf 1130493675953225742) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040911047) (lf 1071933684510752780) (lf 16040911047) (lf 16040911047)) (node (lf 3391835) (lf 1107994367903711280) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155653) (lf 3408225) (lf 134148203872304) (lf 155653)) (node (lf 1035927981531652258) (lf 918817895189413912) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14430052551) (lf 698140415546802196) (lf 14430052551) (lf 14430052551)) (node (lf 16175128777) (lf 1153040261258608652) (lf 16175128777) (lf 16175128777))) (node (node (lf 79791760533807327459983364) (lf 89620398899224) (lf 140750776565830) (lf 79791760533807327459983364)) (node (lf 855780147877691534) (lf 117661166649416) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130855441318030) (lf 108862053597232) (lf 130855441318030) (lf 130855441318030)) (node (lf 141303419363565) (lf 7231952420594004721684) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3288473613) (lf 1008906383028650038) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957911) (lf 8264961099116549947444) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973401685) (lf 639585917098639368) (lf 5973401685) (lf 5973401685)) (node (lf 141304358953151) (lf 972859988790345750) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 31337759301641) (lf 810727103401459728) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362575917) (lf 112158508220492) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 8781532959386884407304) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 9076861023945032040484) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3260783) (lf 7305793459875714990136) (lf 1597579)) (node (lf 1333096279248764936) (lf 109962706092076) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 48933703852041) (lf 891797948437413910) (lf 48933703852041) (lf 48933703852041)) (node (lf 68727060930637) (lf 9076536752677232869390) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9597722763) (lf 13087719478) (lf 140753998102608) (lf 9597722763)) (node (lf 7583703085) (lf 123159664394326) (lf 7583703085) (lf 7583703085)) (node (lf 12396716473473078755344) (lf 1130512370469748792) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 68727329169461) (lf 1098959680724140052) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3422740499) (lf 1080976073842098252) (lf 3422740499) (lf 3422740499)) (node (lf 1515577) (lf 1008905280899776564) (lf 1515577) (lf 1515577)) (node (lf 119311441666201) (lf 675614716265152520) (lf 119311441666201) (lf 119311441666201)) (node (lf 3187075) (lf 7305658340891777351716) (lf 3187075) (lf 3187075))) (node (node (lf 101715094462601) (lf 963849490866536464) (lf 101715094462601) (lf 101715094462601)) (node (lf 516143) (lf 747682759421771784) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 140746615816200) (lf 1892581) (lf 1892581)) (node (lf 3440955) (lf 8707691956389057855526) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 8707836081472738623544) (lf 10000375941)) (node (lf 90671650296583557193433100) (lf 131953073193006) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 972888033719779464) (lf 1130522264732368932) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8855504637150434525356) (lf 140747018469390) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112711552868493) (lf 15033720928) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339638464533) (lf 8264952087519248678956) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974708232082422267924) (lf 1107993268728021060) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140204310192311) (lf 8707601875600417259542) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 83572884127876) (lf 6346364587667236257808) (lf 83572884127876) (lf 83572884127876)) (node (lf 101717107974297) (lf 918834387863830582) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827027) (lf 1153011673687425032) (lf 1827027) (lf 1827027)) (node (lf 3195149) (lf 1107975676205858852) (lf 3195149) (lf 3195149))) (node (node (lf 204817) (lf 117657945423896) (lf 204817) (lf 204817)) (node (lf 106115624304824) (lf 1071941932593037320) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852630117) (lf 6051207673089068548108) (lf 7852630117) (lf 7852630117)) (node (lf 3162439) (lf 140748629082150) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764917767) (lf 9664225296) (lf 140750642348100) (lf 4764917767)) (node (lf 1062952877763625100) (lf 12214501430) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344827939109294114947140) (lf 91269867634726) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718443) (lf 7305649324896429572116) (lf 17114718443) (lf 17114718443))) (node (node (lf 11745222795) (lf 918841537910636588) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424759956) (lf 9371954890327439704108) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881991) (lf 17181139024) (lf 122610110881991) (lf 122610110881991)) (node (lf 1024123) (lf 7231952421693516349462) (lf 1024123) (lf 1024123))) (node (node (lf 118209782145171) (lf 9664364560) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548467) (lf 8265105220901695832128) (lf 1548467) (lf 1548467)) (node (lf 8389369933) (lf 1071931485487235080) (lf 8389369933) (lf 8389369933)) (node (lf 3490079) (lf 7969885242734605287460) (lf 3490079) (lf 3490079))) (node (node (lf 1351717) (lf 810731504132325400) (lf 1351717) (lf 1351717)) (node (lf 97926681115943860034904130) (lf 1130511268005314572) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986864231) (lf 1098955282677366796) (lf 7986864231) (lf 7986864231)) (node (lf 3244369) (lf 891820483057057840) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 1071975465952673840) (lf 77978150488493595035746308)) (node (lf 3288653861) (lf 8265105198911463276568) (lf 3288653861) (lf 3288653861)) (node (lf 14430036103) (lf 85222083657748) (lf 14430036103) (lf 14430036103)) (node (lf 131956832239816) (lf 6051207674188580175886) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 84122371432581) (lf 83571205759000) (lf 9076861042636729712710) (lf 84122371432581)) (node (lf 1071961176664227982) (lf 139651399532616) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750395977) (lf 118757658394672) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986913395) (lf 9002839851673342902292) (lf 7986913395) (lf 7986913395))) (node (node (lf 5435957257) (lf 963875879145463872) (lf 5435957257) (lf 5435957257)) (node (lf 101717107859607) (lf 900818887158333492) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401625) (lf 5534689829625983565832) (lf 5973401625) (lf 5973401625)) (node (lf 9445881521099733975230) (lf 8707836062781040951318) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3825410069) (lf 9371765723749927010320) (lf 3825410069) (lf 3825410069)) (node (lf 8389107757) (lf 1008923970718318676) (lf 8389107757) (lf 8389107757)) (node (lf 141302345490649) (lf 891787498379329544) (lf 141302345490649) (lf 141302345490649)) (node (lf 3309873) (lf 828753594659766310) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1089541) (lf 3375473) (lf 9076680890955053170744) (lf 1089541)) (node (lf 11611234443) (lf 123156845821996) (lf 11611234443) (lf 11611234443)) (node (lf 12101460473106039095304) (lf 1130538756467507222) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 110016382146554406048989228) (lf 828740400520232974) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13624270987) (lf 13423108168) (lf 9076870059731589120088) (lf 13624270987)) (node (lf 7583703057) (lf 131956428636256) (lf 7583703057) (lf 7583703057)) (node (lf 16309215443) (lf 1130537659237564472) (lf 16309215443) (lf 16309215443)) (node (lf 134706416615604) (lf 9002983966861419020308) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 12013723795) (lf 131948912214083) (lf 12013723795) (lf 12013723795)) (node (lf 4362543159) (lf 7379562420672666271798) (lf 4362543159) (lf 4362543159)) (node (lf 119311374549144) (lf 9002686722688942260232) (lf 119311374549144) (lf 119311374549144)) (node (lf 3416479) (lf 8781397866791225835556) (lf 3416479) (lf 3416479))) (node (node (lf 119307280490633) (lf 8855446040869469945872) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953575599) (lf 828747552714588168) (lf 12953575599) (lf 12953575599)) (node (lf 1876131) (lf 8781713103371979554824) (lf 1876131) (lf 1876131)) (node (lf 3375425) (lf 882796791798988838) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221666949) (lf 3441021) (lf 1153051259327840312) (lf 13221666949)) (node (lf 90673421238059478307602444) (lf 105565196386356) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13758980235) (lf 1130534359360454692) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 9076897040647423164430) (lf 1957999) (lf 1957999))) (node (node (lf 7527046280383705464964) (lf 16107044931) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93091568025198314593337380) (lf 8264961094718503436332) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426915254343) (lf 138001997496390) (lf 65426915254343) (lf 65426915254343)) (node (lf 1144050111280234678) (lf 1153011674626949142) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 98966248267908) (lf 684626313834856464) (lf 98966248267908) (lf 98966248267908)) (node (lf 864792845495992472) (lf 8855401025763917086774) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1728715) (lf 7305658325498614562824) (lf 1728715) (lf 1728715)) (node (lf 3244303) (lf 828752496758816804) (lf 3244303) (lf 3244303))) (node (node (lf 794641) (lf 139648178307096) (lf 794641) (lf 794641)) (node (lf 140750441922744) (lf 140754333794312) (lf 140750441922744) (lf 140750441922744)) (node (lf 6778560549) (lf 738667307924226060) (lf 6778560549) (lf 6778560549)) (node (lf 3293511) (lf 9076861025044543668262) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208302727) (lf 900799095143424016) (lf 1153040265016705092) (lf 11208302727)) (node (lf 61026184060943) (lf 12214829110) (lf 61026184060943) (lf 61026184060943)) (node (lf 990904631520952460) (lf 1062940781927301158) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9372026984762366017710) (lf 1153011674492731412) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 9346855575561) (lf 819750800632234030) (lf 9346855575561) (lf 9346855575561)) (node (lf 1499191) (lf 9371810776238875213870) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 140754334449752) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056427) (lf 8707691947592964833302) (lf 2056427) (lf 2056427))) (node (node (lf 963870386017198226) (lf 9664692240) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1564851) (lf 918844280784126024) (lf 1564851) (lf 1564851)) (node (lf 6510338135) (lf 7231952413996934955016) (lf 6510338135) (lf 6510338135)) (node (lf 3211559) (lf 1153030367264423972) (lf 3211559) (lf 3211559))) (node (node (lf 125906229502117) (lf 819738703387082776) (lf 125906229502117) (lf 125906229502117)) (node (lf 112713432342661) (lf 1062934733606715404) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986798631) (lf 882782498147827724) (lf 7986798631) (lf 7986798631)) (node (lf 3473749) (lf 1098986069003108400) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335429) (lf 3309923) (lf 1099008059235991600) (lf 1335429)) (node (lf 3288653833) (lf 8855446045267516456984) (lf 3288653833) (lf 3288653833)) (node (lf 48933166964805) (lf 1130537656821645332) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449976939) (lf 6789140487533087719438) (lf 7449976939) (lf 7449976939))) (node (node (lf 684626317392527492) (lf 11543273516) (lf 1098997064119550032) (lf 684626317392527492)) (node (lf 62125695688749) (lf 131955086458956) (lf 62125695688749) (lf 62125695688749)) (node (lf 53331750395921) (lf 138004682096688) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880275) (lf 1153029266679037972) (lf 16577880275) (lf 16577880275))) (node (node (lf 79724123619464) (lf 963880277192015939) (lf 79724123619464) (lf 79724123619464)) (node (lf 135802505322663) (lf 9371846808334429126708) (lf 135802505322663) (lf 135802505322663)) (node (lf 48933972287513) (lf 666607517010395144) (lf 48933972287513) (lf 48933972287513)) (node (lf 141304358904001) (lf 1153051257046138902) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 48932092846101) (lf 900799095949033488) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564735) (lf 9372026971011221946454) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942040) (lf 9002902895471056437256) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3473717) (lf 1062940778772693030) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 8707755016679445807160) (lf 1409392645)) (node (lf 15771984011) (lf 98967723868206) (lf 15771984011) (lf 15771984011)) (node (lf 110514274869385) (lf 90170355744804) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057873069) (lf 8707745986390446866446) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9887797105876965343236) (lf 13690830915) (lf 9076897092324469669996) (lf 9887797105876965343236)) (node (lf 12282405043) (lf 139654083887216) (lf 12282405043) (lf 12282405043)) (node (lf 46734814781461) (lf 107762542051396) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523800631) (lf 1153055654958497812) (lf 8523800631) (lf 8523800631))) (node (node (lf 46732801155093) (lf 139646433132611) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543157) (lf 8265006136212335362102) (lf 4362543157) (lf 4362543157)) (node (lf 761939) (lf 738665108900970504) (lf 761939) (lf 761939)) (node (lf 3383707) (lf 828752495148138532) (lf 3383707) (lf 3383707))) (node (node (lf 972861642219094152) (lf 94568200896536) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 17114325167) (lf 891797947497889800) (lf 17114325167) (lf 17114325167)) (node (lf 1892515) (lf 9076897037348888281096) (lf 1892515) (lf 1892515)) (node (lf 3522881) (lf 1153029267886997542) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1006706695) (lf 3359103) (lf 9002902928456405270596) (lf 1006706695)) (node (lf 103915460010125) (lf 117659824472116) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 140754334023716) (lf 1679437) (lf 1679437)) (node (lf 13503584177088541573166) (lf 7231799298206673846292) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 1171471) (lf 17046986878) (lf 1171471) (lf 1171471)) (node (lf 101716973740197) (lf 8265060173910305767468) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232641372183) (lf 140754334302278) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986913337) (lf 8707610882799672016918) (lf 7986913337) (lf 7986913337))) (node (node (lf 5838659591) (lf 9371630615761105649680) (lf 5838659591) (lf 5838659591)) (node (lf 516157) (lf 1144014369366966326) (lf 516157) (lf 516157)) (node (lf 1663131) (lf 9002758780282980319240) (lf 1663131) (lf 1663131)) (node (lf 3162391) (lf 9002839860469435924516) (lf 3162391) (lf 3162391))) (node (node (lf 6510092313) (lf 7895981166252251250712) (lf 6510092313) (lf 6510092313)) (node (lf 614467) (lf 738675560435449868) (lf 614467) (lf 614467)) (node (lf 1876133) (lf 7969732107153134878732) (lf 1876133) (lf 1876133)) (node (lf 3490121) (lf 1153056755678101542) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13355835527) (lf 10939990040) (lf 9076897070334237114436) (lf 13355835527)) (node (lf 91277957880799342247591950) (lf 12885590080) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1062970472097415308) (lf 1098969578946330662) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129856716849) (lf 9002758786880050085908) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 26939175854089) (lf 819754099167117364) (lf 26939175854089) (lf 26939175854089)) (node (lf 65424633258007) (lf 9371846805035894243374) (lf 65424633258007) (lf 65424633258007)) (node (lf 8191327264458147414166) (lf 1130538762238869612) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14020088513050138345532) (lf 882787995705966614) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1253401) (lf 7379472327789397770256) (lf 1253401) (lf 1253401)) (node (lf 1466539) (lf 8265105225299742343240) (lf 1466539) (lf 1466539)) (node (lf 778327) (lf 8707691939896383438856) (lf 778327) (lf 778327)) (node (lf 3326247) (lf 1098968476817162276) (lf 3326247) (lf 3326247))) (node (node (lf 1026915284114751620) (lf 7896107267041817853976) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1026930679425286276) (lf 1107970729880502284) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892551) (lf 8707754992490189996044) (lf 1892551) (lf 1892551)) (node (lf 3490135) (lf 972886377069330480) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335431) (lf 3309933) (lf 140753461166128) (lf 1335431)) (node (lf 3825508361) (lf 95669054717996) (lf 3825508361) (lf 3825508361)) (node (lf 48933166964745) (lf 85222217875478) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943819) (lf 7969732108252646506510) (lf 16040943819) (lf 16040943819))) (node (node (lf 900803498022609030) (lf 12080930868) (lf 1108015258624950352) (lf 900803498022609030)) (node (lf 62126769446959) (lf 15033172052) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192721) (lf 17181138992) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007157) (lf 1153030366190682132) (lf 2007157) (lf 2007157))) (node (node (lf 9731948680) (lf 1144024264971190339) (lf 9731948680) (lf 9731948680)) (node (lf 9076653869361651925142) (lf 1008905279020630068) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973286937) (lf 1153002877594271752) (lf 5973286937) (lf 5973286937)) (node (lf 141304291786944) (lf 1153056754604359702) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 48932092846089) (lf 7896125277042280857616) (lf 48932092846089) (lf 48932092846089)) (node (lf 8523358271) (lf 698139315229851656) (lf 8523358271) (lf 8523358271)) (node (lf 843877) (lf 1062924286098538504) (lf 843877) (lf 843877)) (node (lf 3506487) (lf 7231952430489609371686) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 972878680488017976) (lf 9463472261)) (node (lf 26941055082509) (lf 112161863598126) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564270277) (lf 882795697320525860) (lf 14564270277) (lf 14564270277)) (node (lf 132507057627309) (lf 1062927584633421838) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 95117487743115) (lf 1597524) (lf 95117487743115) (lf 95117487743115)) (node (lf 16308920467) (lf 8264925065921484406828) (lf 16308920467) (lf 16308920467)) (node (lf 64327135043605) (lf 1062957274601717828) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310421719) (lf 7231862349700968775702) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10182981059645284720644) (lf 1144031966183538774) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 532537) (lf 8855337975369133785142) (lf 532537) (lf 532537)) (node (lf 1810643) (lf 738665111048454152) (lf 1810643) (lf 1810643)) (node (lf 3260681) (lf 972867685371478052) (lf 3260681) (lf 3260681))) (node (node (lf 1269907) (lf 105563317338136) (lf 1269907) (lf 1269907)) (node (lf 4362543153) (lf 972862740790706184) (lf 4362543153) (lf 4362543153)) (node (lf 1990851) (lf 639588116121894924) (lf 1990851) (lf 1990851)) (node (lf 3227973) (lf 1153030367398641702) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1543626759) (lf 3473791) (lf 1062957271447371844) (lf 1543626759)) (node (lf 1062952877763674276) (lf 139650057355316) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928820162629) (lf 882796796832153638) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175194343) (lf 8707538824106122330132) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956875) (lf 878297596391964716) (lf 9731956875) (lf 9731956875)) (node (lf 134702591025317) (lf 8265105209906579554348) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151126) (lf 130852286480464) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 206716105818168) (lf 82468741185558) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 118207768879251) (lf 100065222246416) (lf 118207768879251) (lf 118207768879251)) (node (lf 516139) (lf 7896125303430559924288) (lf 516139) (lf 516139)) (node (lf 6510321741) (lf 891787497708060680) (lf 6510321741) (lf 6510321741)) (node (lf 3490073) (lf 7969876235535350530084) (lf 3490073) (lf 3490073))) (node (node (lf 1351843) (lf 783709906368053272) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 85221546786828) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 891789696731316236) (lf 16443547845) (lf 16443547845)) (node (lf 3457357) (lf 1062950674377408560) (lf 3457357) (lf 3457357)))) (node (node (node (lf 7305658333200028598407) (lf 783715955561054232) (lf 1062958370958999622) (lf 7305658333200028598407)) (node (lf 131403384971431) (lf 12885917760) (lf 131403384971431) (lf 131403384971431)) (node (lf 14966907023) (lf 101165472088112) (lf 14966907023) (lf 14966907023)) (node (lf 13577312605488510795824) (lf 972858889278455828) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 44533509398543) (lf 107214464319540) (lf 44533509398543) (lf 44533509398543)) (node (lf 93696104730989123407855638) (lf 1008901982364893230) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 140754334695542) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14093884496544902398014) (lf 1153029266813255702) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 48929945346069) (lf 774698309066784784) (lf 48929945346069) (lf 48929945346069)) (node (lf 2056363) (lf 9371954905720602493000) (lf 2056363) (lf 2056363)) (node (lf 17114603743) (lf 7305793433487435923464) (lf 17114603743) (lf 17114603743)) (node (lf 3506473) (lf 9002983975657512042532) (lf 3506473) (lf 3506473))) (node (node (lf 88859811120685952352403462) (lf 9371846792941266337816) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027664485213765386246) (lf 85221681004558) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040911015) (lf 1098955282677628940) (lf 16040911015) (lf 16040911015)) (node (lf 3440987) (lf 140750776483888) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 90119) (lf 3440993) (lf 135247849717808) (lf 90119)) (node (lf 1035923583015338118) (lf 963853888913047576) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15503794375) (lf 738675560972320788) (lf 15503794375) (lf 15503794375)) (node (lf 16175112393) (lf 9076861010750892507148) (lf 16175112393) (lf 16175112393))) (node (node (lf 84122371432583) (lf 83568521404440) (lf 9002983994349209714758) (lf 84122371432583)) (node (lf 1071961176664260774) (lf 123158724870216) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130856783528078) (lf 138001997414448) (lf 130856783528078) (lf 130856783528078)) (node (lf 17248952559) (lf 828743700665794580) (lf 17248952559) (lf 17248952559))) (node (node (lf 5435957261) (lf 1144014371850010678) (lf 5435957261) (lf 5435957261)) (node (lf 135802102669491) (lf 864790090139303988) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106603545) (lf 639585919246123016) (lf 48934106603545) (lf 48934106603545)) (node (lf 141304358887615) (lf 1062931982679932950) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 48929945346057) (lf 8264952072126085890064) (lf 48929945346057) (lf 48929945346057)) (node (lf 8389140541) (lf 1144026463994544204) (lf 8389140541) (lf 8389140541)) (node (lf 6510321745) (lf 9002893888271801679880) (lf 6510321745) (lf 6510321745)) (node (lf 3359023) (lf 9076897052742051069988) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1335443) (lf 3285391) (lf 882806687403638840) (lf 1335443)) (node (lf 1400875) (lf 112161729380396) (lf 1400875) (lf 1400875)) (node (lf 12101460473106039095364) (lf 85222218137622) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 68727060930605) (lf 1153011674090078222) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476770955) (lf 12886237248) (lf 9003074076237361938520) (lf 11476770955)) (node (lf 62126769446957) (lf 131955757547606) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396716473473078722576) (lf 138001057972280) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16443654372) (lf 1107966880113098772) (lf 16443654372) (lf 16443654372))) (node (node (lf 10134659219) (lf 112158508154947) (lf 10134659219) (lf 10134659219)) (node (lf 3825655861) (lf 9371954894725486215220) (lf 3825655861) (lf 3825655861)) (node (lf 123709622395033) (lf 7969669054559328321544) (lf 123709622395033) (lf 123709622395033)) (node (lf 3195139) (lf 747687703466000420) (lf 3195139) (lf 3195139))) (node (node (lf 119307280507017) (lf 79173159387152) (lf 119307280507017) (lf 119307280507017)) (node (lf 8523341871) (lf 1130494775062216712) (lf 8523341871) (lf 8523341871)) (node (lf 1925349) (lf 8707836055084459556872) (lf 1925349) (lf 1925349)) (node (lf 3473723) (lf 9002839861568947552294) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074117765) (lf 3375485) (lf 8781623057767711047736) (lf 11074117765)) (node (lf 90673421238059478307651620) (lf 11677958190) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663051) (lf 1062939682415673380) (lf 1663051) (lf 1663051)) (node (lf 1080994218401956012) (lf 9002983963562884136974) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 112711552835717) (lf 15033172035) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864357) (lf 8855247897879028072492) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726246480931749908) (lf 140750642962500) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 135805189939383) (lf 8781388851895389683734) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 98966248267922) (lf 6715299469142098378768) (lf 98966248267922) (lf 98966248267922)) (node (lf 106115288719513) (lf 9371864823832450269238) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827019) (lf 747672308155727880) (lf 1827019) (lf 1827019)) (node (lf 3244301) (lf 140748494602276) (lf 3244301) (lf 3244301))) (node (node (lf 532505) (lf 123155503644696) (lf 532505) (lf 532505)) (node (lf 1153027620231151800) (lf 1130534357481406472) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693637) (lf 675616915288408076) (lf 7315693637) (lf 7315693637)) (node (lf 3211591) (lf 9002983976757023670310) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4765048839) (lf 13087408144) (lf 8707836088069808390212) (lf 4765048839)) (node (lf 1433647) (lf 117659958689846) (lf 1433647) (lf 1433647)) (node (lf 100344237589254090412032012) (lf 137999850012710) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17114718439) (lf 738671708118220820) (lf 17114718439) (lf 17114718439))) (node (node (lf 11745222791) (lf 94568939749420) (lf 11745222791) (lf 11745222791)) (node (lf 9002839869819446395028) (lf 1144008871808827436) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415303) (lf 17181925456) (lf 135804250415303) (lf 135804250415303)) (node (lf 1040507) (lf 7305739397988488773654) (lf 1040507) (lf 1040507))) (node (node (lf 118209782145159) (lf 117657408552976) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548459) (lf 9371909865326282195008) (lf 1548459) (lf 1548459)) (node (lf 15101305037) (lf 1098953083654111240) (lf 15101305037) (lf 15101305037)) (node (lf 3195173) (lf 8707755005684329529380) (lf 3195173) (lf 3195173))) (node (node (lf 3557138469) (lf 7084369463003828371480) (lf 3557138469) (lf 3557138469)) (node (lf 97926681079912863791333380) (lf 85221547048972) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927751) (lf 1107962482066325516) (lf 7449927751) (lf 7449927751)) (node (lf 3375445) (lf 107757508788272) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1106053) (lf 3162467) (lf 1098997064119550000) (lf 1106053)) (node (lf 3825524773) (lf 8855401009271242670104) (lf 3825524773) (lf 3825524773)) (node (lf 8486466154191170060422) (lf 137998641790996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15436906696) (lf 675618014800035854) (lf 15436906696) (lf 15436906696))) (node (node (lf 110510650499205) (lf 1144003925751349272) (lf 9076897071433748742214) (lf 110510650499205)) (node (lf 3288719405) (lf 13690896460) (lf 3288719405) (lf 3288719405)) (node (lf 62127843418185) (lf 138003205521456) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577896691) (lf 882786896194338836) (lf 16577896691) (lf 16577896691))) (node (node (lf 44533509398537) (lf 1008913531800387648) (lf 44533509398537) (lf 44533509398537)) (node (lf 135802102669479) (lf 8265042163909842763828) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287332425) (lf 666607514862911496) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445881521099197104318) (lf 9002983967960930648086) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 5972893717) (lf 7527136352371890192400) (lf 5972893717) (lf 5972893717)) (node (lf 12953559221) (lf 123153624596564) (lf 12953559221) (lf 12953559221)) (node (lf 141302345474265) (lf 7969885227341442498568) (lf 141302345474265) (lf 141302345474265)) (node (lf 3375413) (lf 882796790993518630) (lf 3375413) (lf 3375413)))) (node (node (node (lf 872488965) (lf 3408241) (lf 1153029269094957112) (lf 872488965)) (node (lf 15772000427) (lf 131952938975276) (lf 15772000427) (lf 15772000427)) (node (lf 12101460473106039078920) (lf 140754333909014) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 110016824881924623630434348) (lf 78070694674446) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 7453250302387237781643) (lf 13422362691) (lf 9076897081329353392216) (lf 7453250302387237781643)) (node (lf 91882494649641645491191824) (lf 15033401440) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14430134419) (lf 140749837656120) (lf 14430134419) (lf 14430134419)) (node (lf 16443539636) (lf 9003074038853966594068) (lf 16443539636) (lf 16443539636))) (node (node (lf 14161207443) (lf 10939760724) (lf 14161207443) (lf 14161207443)) (node (lf 3825655833) (lf 7527136373262611120182) (lf 3825655833) (lf 3825655833)) (node (lf 1008925627905540248) (lf 9076473698983914684424) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3449251) (lf 9002758795676143108132) (lf 3449251) (lf 3449251))) (node (node (lf 119309428007061) (lf 1008885489690476560) (lf 119309428007061) (lf 119309428007061)) (node (lf 17114341567) (lf 1130504670667014152) (lf 17114341567) (lf 17114341567)) (node (lf 1925351) (lf 9003074032256896827400) (lf 1925351) (lf 1925351)) (node (lf 3408193) (lf 7969876236634862157862) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221798021) (lf 3473789) (lf 891820483728162884) (lf 13221798021)) (node (lf 95119232770189) (lf 109963242962996) (lf 95119232770189) (lf 95119232770189)) (node (lf 1925323) (lf 1130537657895387172) (lf 1925323) (lf 1925323)) (node (lf 69826572574767) (lf 6051207677487115059220) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 918828891648401546) (lf 1335420) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 93091568025198314593337364) (lf 7527172396562072010796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 1130522267014070342) (lf 48934106488855) (lf 48934106488855)) (node (lf 1112522164304265398) (lf 747680004737122326) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1237015) (lf 7895891089861657165840) (lf 1237015) (lf 1237015)) (node (lf 101717040857240) (lf 1008906380411404342) (lf 101717040857240) (lf 101717040857240)) (node (lf 2056403) (lf 747672310303211528) (lf 2056403) (lf 2056403)) (node (lf 3326223) (lf 7969822192339821985828) (lf 3326223) (lf 3326223))) (node (node (lf 794689) (lf 6641602569237720039448) (lf 794689) (lf 794689)) (node (lf 140750441906360) (lf 698136016963354636) (lf 140750441906360) (lf 140750441906360)) (node (lf 1941733) (lf 6789140486433576091660) (lf 1941733) (lf 1941733)) (node (lf 3342663) (lf 1153052357631524902) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355786375) (lf 107212048072720) (lf 9003074065242245660740) (lf 13355786375)) (node (lf 61026049777679) (lf 139650191573046) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062962225558880396) (lf 1130533259983028262) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1974385) (lf 747678905225494548) (lf 1974385) (lf 1974385))) (node (node (lf 1140973581) (lf 864786796906020910) (lf 1140973581) (lf 1140973581)) (node (lf 31339772698647) (lf 900815588623450158) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164759) (lf 1071986464089030764) (lf 135804116164759) (lf 135804116164759)) (node (lf 14020088513050675347548) (lf 8781478923887937257494) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 7896026202252887867526) (lf 139647641436176) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564843) (lf 963880277192114248) (lf 1564843) (lf 1564843)) (node (lf 8523620447) (lf 7305739390291907379208) (lf 8523620447) (lf 8523620447)) (node (lf 3227943) (lf 972867685371740196) (lf 3227943) (lf 3227943))) (node (node (lf 125906229436549) (lf 864774696976515096) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026932878649893058) (lf 1130533258238197772) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 6912794663) (lf 7969876222341210996748) (lf 6912794663) (lf 6912794663)) (node (lf 3359063) (lf 1107993268392067120) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597573) (lf 3342691) (lf 1108015258624950320) (lf 1597573)) (node (lf 3825524745) (lf 1008889887736987672) (lf 3825524745) (lf 3825524745)) (node (lf 40136939708425) (lf 140754333892628) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 7231862345302922264590) (lf 16040960235) (lf 16040960235))) (node (node (lf 7379382255801213173892) (lf 13087637548) (lf 1108004263508508752) (lf 7379382255801213173892)) (node (lf 4362477615) (lf 13691224140) (lf 4362477615) (lf 4362477615)) (node (lf 62127843418129) (lf 138005084799024) (lf 62127843418129) (lf 62127843418129)) (node (lf 16577880243) (lf 891794095449096212) (lf 16577880243) (lf 16577880243))) (node (node (lf 79724123619464) (lf 1008916280780783688) (lf 79724123619464) (lf 79724123619464)) (node (lf 135801968320663) (lf 8855355988668131672116) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973385241) (lf 7969660047360073564168) (lf 5973385241) (lf 5973385241)) (node (lf 141304358772929) (lf 9076870023447705403414) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 3825410057) (lf 8265042144118633463824) (lf 3825410057) (lf 3825410057)) (node (lf 4362592311) (lf 1080987064193646688) (lf 4362592311) (lf 4362592311)) (node (lf 140752589668572) (lf 9076689871766028861448) (lf 140752589668572) (lf 140752589668572)) (node (lf 3359031) (lf 1098969576328527910) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630618117) (lf 3375481) (lf 9002902921859335503928) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 100067235512366) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14564270279) (lf 137999715532836) (lf 14564270279) (lf 14564270279)) (node (lf 130307900154029) (lf 1153029266276384782) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 81000834017446539126980612) (lf 13691805772) (lf 1153055660864077932) (lf 81000834017446539126980612)) (node (lf 12148170899) (lf 17046683772) (lf 12148170899) (lf 12148170899)) (node (lf 64327403610181) (lf 138001863278660) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986798679) (lf 6125057705276382412822) (lf 7986798679) (lf 7986798679))) (node (node (lf 46732801122309) (lf 1080981565829988419) (lf 46732801122309) (lf 46732801122309)) (node (lf 4362543157) (lf 9371810780636921724982) (lf 4362543157) (lf 4362543157)) (node (lf 680011) (lf 6789140484234552836104) (lf 680011) (lf 680011)) (node (lf 3178761) (lf 882795691481890852) (lf 3178761) (lf 3178761))) (node (node (lf 972878684850667668) (lf 95667712540696) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1144019871287656622) (lf 1130512367248523272) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1990891) (lf 1153055654153191432) (lf 1990891) (lf 1990891)) (node (lf 3547567) (lf 891803991053746214) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543577607) (lf 3383707) (lf 9076689904751377694788) (lf 1543577607)) (node (lf 130304812884133) (lf 123157382692916) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388921925) (lf 91269867372582) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203907735787) (lf 7305586274501646270484) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3154255887) (lf 17046683715) (lf 3154255887) (lf 3154255887)) (node (lf 103916265447589) (lf 9371864818334892130348) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426780905495) (lf 138003205521488) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986683961) (lf 9076545764274534137878) (lf 7986683961) (lf 7986683961))) (node (node (lf 5838921751) (lf 94567664025616) (lf 5838921751) (lf 5838921751)) (node (lf 499763) (lf 900825484228100160) (lf 499763) (lf 499763)) (node (lf 9224371956932425629850) (lf 1153012773199069192) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3211543) (lf 9076626836764408348708) (lf 3211543) (lf 3211543))) (node (node (lf 6510092305) (lf 8264916047727113371672) (lf 6510092305) (lf 6510092305)) (node (lf 680003) (lf 1130493675819008012) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 9002749775282748817420) (lf 16443613413) (lf 16443613413)) (node (lf 3539273) (lf 882806686598234160) (lf 3539273) (lf 3539273)))) (node (node (node (lf 11208417415) (lf 10201096216) (lf 1153055658179723332) (lf 11208417415)) (node (lf 91277957943850287122169870) (lf 117660629778496) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040681671) (lf 1130537658029604902) (lf 16040681671) (lf 16040681671)) (node (lf 62129722499121) (lf 828743699055116308) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 44531361898505) (lf 98966985932852) (lf 44531361898505) (lf 44531361898505)) (node (lf 65424633159703) (lf 918829987132964910) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571222) (lf 1108016360619688046) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852565098911132447113276) (lf 7969876227838769135638) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1677910037) (lf 7527046280379342618640) (lf 1677910037) (lf 1677910037)) (node (lf 1466523) (lf 963880279742267464) (lf 1466523) (lf 1466523)) (node (lf 1040479) (lf 8781478916191355863048) (lf 1040479) (lf 1040479)) (node (lf 3375401) (lf 1107975676206120996) (lf 3375401) (lf 3375401))) (node (node (lf 1026919682161262724) (lf 8265042148516679974936) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1026932878448541828) (lf 140747891376140) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892519) (lf 972854491232206860) (lf 1892519) (lf 1892519)) (node (lf 3277145) (lf 1062958370958917680) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1597575) (lf 3342701) (lf 1108019656671526960) (lf 1597575)) (node (lf 3825606665) (lf 98967589650476) (lf 3825606665) (lf 3825606665)) (node (lf 48933703852101) (lf 137998776008726) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040943787) (lf 8707601871202370748430) (lf 16040943787) (lf 16040943787))) (node (node (lf 900803498022609028) (lf 12080144436) (lf 140753326932048) (lf 900803498022609028)) (node (lf 62125695688721) (lf 16107044948) (lf 62125695688721) (lf 62125695688721)) (node (lf 12396716473473078755400) (lf 17181925424) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 8389566549) (lf 972858889278717972) (lf 8389566549) (lf 8389566549))) (node (node (lf 9731932296) (lf 112155823800387) (lf 9731932296) (lf 9731932296)) (node (lf 9076626847213796245654) (lf 1144013269855010868) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103971162662587912732344344) (lf 6789077433839769534472) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 141304291655872) (lf 747687701318516772) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 84628054252196339615170568) (lf 8855355968876922372112) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4228309039) (lf 698140414741495816) (lf 4228309039) (lf 4228309039)) (node (lf 876645) (lf 1071931485487497224) (lf 876645) (lf 876645)) (node (lf 3522871) (lf 7305739406784581795878) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000343173) (lf 3506553) (lf 1098979471933440056) (lf 10000343173)) (node (lf 59926672416805) (lf 11677630510) (lf 59926672416805) (lf 59926672416805)) (node (lf 119310502109321) (lf 1130511269615927332) (lf 119310502109321) (lf 119310502109321)) (node (lf 130307497500845) (lf 1071934784022380558) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112709673787531) (lf 14362632278) (lf 112709673787531) (lf 112709673787531)) (node (lf 8929043885775664726162) (lf 7084360466799689891884) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400632900) (lf 1130533261996294212) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140204310421687) (lf 7305649325995941199894) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 99516071190675) (lf 131949717749827) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543129) (lf 900819989354315830) (lf 4362543129) (lf 4362543129)) (node (lf 1810635) (lf 7969732104954111623176) (lf 1810635) (lf 1810635)) (node (lf 3293449) (lf 1062939679261065252) (lf 3293449) (lf 3293449))) (node (node (lf 1269899) (lf 109961363914776) (lf 1269899) (lf 1269899)) (node (lf 11806208975238779568176) (lf 1130522262853320712) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990819) (lf 639588118269378572) (lf 1990819) (lf 1990819)) (node (lf 3260741) (lf 972868784883367974) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2617368583) (lf 3506559) (lf 1071964470836330564) (lf 2617368583)) (node (lf 1062944631225090188) (lf 105565330604086) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535388872717) (lf 1130511269750145062) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114734831) (lf 9002686729286012026900) (lf 17114734831) (lf 17114734831))) (node (node (lf 96216999387271) (lf 810742501865848876) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702591025301) (lf 963864886579478572) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511405016791359471638) (lf 138004682096720) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1693418338862694456) (lf 972859988790083606) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 100615582834823) (lf 105562780467216) (lf 100615582834823) (lf 100615582834823)) (node (lf 417835) (lf 918839885421969472) (lf 417835) (lf 417835)) (node (lf 8389402717) (lf 74772159791112) (lf 8389402717) (lf 8389402717)) (node (lf 3359007) (lf 9002893903664964468772) (lf 3359007) (lf 3359007))) (node (node (lf 1368227) (lf 7084360455804573614104) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 137998104920076) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 76971183046668) (lf 16443547813) (lf 16443547813)) (node (lf 3490125) (lf 1098979471933243440) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1122313) (lf 810737553325326360) (lf 1071965570347958342) (lf 1122313)) (node (lf 131403384971407) (lf 139650862661696) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040648847) (lf 138001057775664) (lf 16040648847) (lf 16040648847)) (node (lf 1657386792661942320) (lf 1062930883168043028) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1140957193) (lf 1144013272338382900) (lf 1140957193) (lf 1140957193)) (node (lf 93696104703966975552176150) (lf 9371954891426951331886) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1777753) (lf 5239505895649074839560) (lf 1777753) (lf 1777753)) (node (lf 14093884496544365527102) (lf 891795194960723990) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1677910025) (lf 7084333429808762830864) (lf 1677910025) (lf 1677910025)) (node (lf 9224227824150015983770) (lf 1080973870054113352) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827031) (lf 882780299124572168) (lf 1827031) (lf 1827031)) (node (lf 3522857) (lf 9076770951952484466724) (lf 3522857) (lf 3522857))) (node (node (lf 100617059360903) (lf 918817892505059352) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736542807803314182) (lf 828747553117241358) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781959) (lf 1107962482066587660) (lf 16577781959) (lf 16577781959)) (node (lf 3490139) (lf 118753162035248) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p32411 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf6490d52358d12182a8fed1fd0c8148ce30592318d123de2917cf770da647b47ba522d8ba6183a32ac66f0df2197c7b9861504d61952913c3d100660fa48c384b9244e3dd416f8e66a457038c08e52298066461a913c033230e3dd4368c5d10da148962e886aca437013490d52178b461a1c90b52238bee450a910c1df0411487e2fb81df062e082290ec02d00663d6c1ec85d3243710f41fa52198d0e3de290bc6151ee548561e985eb099a1002909cec12423070470d520fa2161f1a906c7ab0f9d482e16f8148a41301a470d806b240f070476052058a8e11aa901c5f90e0646d68da92018b6e19b28ffc3111eed47f62db86a6a30f0f442e584b707d113ee1ed8435230d13e627c854509f547ee0718e1aa3e747c48f98158a3f314c4202852aa3ef037408d51f58bba46223dac3d90f6947ce8f287caa3e317ac26b8400a3df069c035809a864317fc037840e863f0c7c1b68320819b00f408980cca3db1744307474d906a1d328f5c4e9081d47a6009800f02d1479e007816aa3cb209c3ad42eb8886027a173c2eb06ca0b9a8f1c57f080a13ca884c07b221147862bd8596a3bf160c32f8708a2370ed488d41718a8214ec1d9870c82db05c400d816c93bf077402381f08d5f0d0419e89de8d571124241464b8d5e16a435546478c96169c32351dd8dca159405991570c56092c8edc84f0f0b20cc3c24b638d421a8c5b140ad8912120405680e8a3b304c401551d7814a03228eac3b10631474e2df802aa3a3049c0b551cf8b4a169c33651cd8a92120a86bc2770dce435a8e5c19b031e3a1a8e4c511138546be0938148a35346a48d78dbf020a38ba8e3c0a501d1033605280cca38b1ba438f46d18d1e1ab2366c6cd0b621b428e1c1c513ad47060e281cd1429082e0ef8601041546fe2b3915ea37b0eb488e51b98a7646e28ddc57b0b2646e629f84808b370f642b383f683af07340eb45998b3614ec2cc47a990c20d843db87a8a36f0bf442d8799907a1e628dac5f90e061b2a8d9c3d90bba0fda0ebc1c5138d074e18884f4829b05340eb81d3137946c60e581c5137946be07c80ef1bbd46b605280caa35706fc06551a981f6041c0888dbca34f0784116802aa34b0eb41e251a381c20472392c7250f8a0ffa8d0c01d0b81467e2f783ff87a60ffa1f7c3d907dd46761e980670801466e0ef85fd0b811ca63b987290f9a100a8ccc4410c11465e2bd8482a32b17f40368206a327026c04f8069023526268c989890d3e26128c9c6a10d46269a8c8c111020a37f28c7d17b0fc146363e288430e6d215642a88570fcd32b61158284982b32b41628c14a31712fc42687eb907a1faa866c6e5219946261ec843f230f010c1fa51858be2182a349c6930d4d460e0ec876903d146061cc83be9077213436f872f8e5e20ea8bfc55f0ddd45f61e883e687f70f4c1fd517b90861f128bcc1c9136d45de2a1855508d945d653881c7137d1bc637286f0a2e703fc086810b1bbd45c60c5817f032e394a8b7c06900de120a377c6e50ddd253e4a78157128d45b60399164a2d745ac5cf8177173945ae0c5817f180945a6372838b0de1459e2f88608a2cb01ec24151638d4e4576375915ca2c3063c25c8a08a2bf15ec2c9515d8d22155a8adc22b015603a2069c1270289033e067801101a5456637485810d8a1c328abc38d0c561bd28a9c57d22a545562b286252199454e374871722a30ebc387514fa20a1d8a0e8c1c5139105364e381d114f1051e0a3801302990f3e0ee80410bbe0b740fb43cd879e0d8c1e6409f813e003c04e514d809a0fc28a5d0c5100544ee278913aa2930ed438851478ba60fba8a2c7f70e79450e0ef830d0411450618e82b5029544fe273840ea27b077c2fb8206a2770c5c3b55139815609ec07451378ba2182a89ac68f06221b3a899c2b5063544c6010816aa25f049c0b747118dd21c42896c3d903ba013c015512b908a1d421f9c5e1009e0fca894c8010f811d9e42287668ed71a3c367472b8e561daa057c1bf015d1fde41387f6a24f159c892c44908d9448e0108172a243077c105511f824e05a288ec22b0515446e37485830cd61c3a88cc1df0c06082a88bc7bd222b20d43a351138f7e44464138752a21f1a3c353510d8ace11b2885c8450f75442630182088fdf215c3f7478390961e0a883c7ef10ae211a3fac80d0fe9441639787f2a2071fd4406879c8ed31f044008768a2030e44876470b8dd21c2a87fc6a107161bca87ec6170c8543ee416867ca1f31e4c41e884c9093215442b878e906308ac14346138b4a1b2a308c6110b4a184a417c5f90d951cb642486270e5a20bc340482d90aa215c41647318e6220c287bd0c5108d43d61c883c4a1e70d2486050f186ae0bf2877c1e103c60dfa876c22b04c11cd639a879705f943ae86d83be8f23212c3c850e987ba0f7c2ab50e78a0a12ac26150e589561372865d0cb0d01438e15a90dea1c30e1c54550df84560e4c1bf50dd8dca0cdc35083bf0de2436e86487aea1b30acc17e47b58bba0fd2399c7330f69203e392880f0b45435e86986fea1ab057c0dc50d390ba1e2e419878aa1a309dc416878790ae1e1a867c1270055433633e86f5219720bc864c84b10911d7e42b875ea18f217c3b2c80d0ec9431642b8854a1870d9418d50c1871e0f1285fc62106f6155a85ec44f0901) (ReplayFast.packedGroup 6 0x3d6c1e88f7502ea06c40d58f6f1cce12dc01c899507d21efc413875303821e5470d81131ba51ed67a685f50876183c2e88f75055e0b4636c8f6e855f3dd47a68829249904f60168043230e3d6a09cc3bd054a27c487a89d4813b0e4412d40359ec6001469e82af006a05d404e8ec124463c9c09e844308823dbc7ad8139012a00fc0c78e66827317bc033817507a6023c0c78e67024e04e420087c7108a1eec1688dd3006e461c9058f7485a3019c0898f3b1c3609a49038168827b02747608175013600fc733813d031e3dba09ed2231e4e184479d809b007a374c0218f5b005a17bc03383d324ba10043e387cd108a20043a28773027a0bb48f4413d8bde019c0ed81fd04d60a3c7b9925f0175027604e844303063dba04ec175013600fc0bb8e66806b001469e82af1ec600d422184411ede3d6c04e8125034a025401f8e670972253209cc4cb099a47fc0b741259ede001469e8f6307a63b0403284cf024a17bc20087c7108a1d4409c8095005a00fc1688e668273133c1e9806508021f1c42287510356399c0918039027104967b18f6f1d82133c03280051a7a0f4c793812503be17dc10481ab05da0c3c7338f77024647ca04ec0051a7a3d8c157803508823d6c2218f6f012602743da8f3b24463c9c2f780671ba600dc1e98f79069e0b0409e82df225e3dd4200920f230d04f62f780671ba600dc1e98e67097204f43a988270f961004265816c9ef3019c18892071eee09ac90a8f730f8e21143dd91871eea3de4906c5d113c31a1c8c247b5800a34f47b182af006a11047ad809d1ba600dc047809308863dbc1e98ec100ca133c09285ef08021f1c3e58845104e1eec3a8875b230e3dd43ca8e6705be0d3c176814982b204840a44795806e0b460918139897204e2092cf631ede3b042678065000a0c941e98f2703be17dc10482ed061e3ddc27c91f10f96088436988270ef63dd43ad883302b21e54092812305a2399c16f89e0813b3d8c1578035012611047ad84431ede044c79d8e1b00c2027479385ef04d2070476087b5240e0d3c160920d223e399a906c06107a600e425c91871eea483420087c7108a1d4409e520d899613347bb85f30ed5481e2f781db05da0c440fe8f770eea483490a47b59c360184922409d9c3617dc8a19206806b00d404c809d008600fc0d88f5b1cce3dbc25c8994806b00d476081a5137d00d690b8f270bde019c9308dd3137e0f4c0d881ab011a3dbc73384cf024600d420087c7108a1d4409c84bb09723dd43da8f5aa4c70f641fa52618226484290bc61107a6077c2fb91430412183c8f68ec105da0c3c2e185cf1eea01947bb8f710d1a17ac26b91f10f8e1f2c422882710221d6c0ac800b242e3de292fc4630d063dc292ec4cb0a590abe7a682af0b86497422184411ede3d6c2e38f710dae3de47bb868924b1497630785f724a1496e2e892598be6182a91cc1df0bee48e410452578a9a151c27952558daa3dd2157c2af24a33c9c9288f4ca49f0dd414242af9ec6493c6e98f4d055e110c7b7878d8db21b5c7ba8f770cb7174488743e78c161704119865b05150abe9238f5b006e17dc0ef820704ce0f4c308860f0cde173c7b8846307ce1f04400878d1e7609041de82aea49f3d3492792539e4e49461098f3aa4871eec42280672485493e7a681df0bee082492784431ede49447609239862e48e2928cf63249e110c7b785f703be081c1338f4d2497133c03283d30db23dd47bc85d10c1619bc34486871ee23dcc2f3861524961002927c5f703be082401e8f4d0132183c08985d11c363dd40e08ec1062e493636a8f76a43348647b952478bee0026220922c800b0024002523f862205ba919c54d09e548c6275831102d9489e16f8352a43b112424351fb8c2a18b28f5c5f507b610dc8f5513f8b6616d40154305860a0dfa436c4bd1ee920a61ed85f3086e44fa3aac5e707fd00260858f3a800b002400292468e7f16c435340058b86077c2fb82090c16183c176873f1eee48fc7a691431d8200147ad85c70e9f48c47b84005887a10cc7b780051ec51cfe2fb874e862b016c90a431386260c541bf46518e7e20a43284005830e17ac0024009801248cc2fb92468013491c90e800910da3ddc4158f5b1ede17d47b881df041248e41768f4d22863b04268875490db20ac7ad80331ede21b47938059042e3d3491387bb108a1ce40cc808490db17d43a7c1df0e9e0822415c5f5086648b23aac18700ae0f4401980850e721cdc42288430f761d548c383e707d205647ba8463097204846e98e67008a0b7c0a5474f861e48fc7a64009a43a17d41ed8f71086e103c307861123da13a427385ad0ba63dd47608f771eb61a3402b83d10012081c92340098cde099c3318f730c2a17943298821105621143d588110e9e168c004886d01b247ea925c7cd0ca620a64008828a43b3d8c91f921d1e99492616f86aca43b4874923cf270f8b085479d400580b60f4c26784010f8a1f2c42188270e6e1d6c00252458f762114921c7c7233d487602d83d303be17dc8a182091d820bb41878f7723e2135c3e287cb1086209c39b875b243a3dbc0c38005810a00140ac521d80b648740bf8084a4830084068523f843e3cea91ec5cf0c1548ee7b9847f1c3548ce2e79232a4731b5c7bb5237861e0822897c4cb099e3b040d1912ea437)) (q (ReplayFast.packedGroup 6 0x81a102c1df040907de0ee81f683e707740f941f583ba07d2101c1df04050fc61ec83f087ef0f641fb46218dda1882207c3db081d0afe0f182be89670f7c25941f183ba07c2413c077243d00d62c18034844317fc110482580ee488a411c3b322b1208603d911887e70f641f9481b86ea0dbc18d4811869e0e3c1a84265805616cc103425f84be0d9c13247f38a7e121a3f4c133036d1f5e01080c88fab038c08d432188720f6c27383208f8b185c32047c185be192a3ddc53b0f6b14fc241478d8762438a104c06d03be46542fe827d050208223bfc06d02491dd63d58774841308243bec30306fd1dc6224847089e317e4278476f808610fc8f7475b8c2e42f23acc54d09f91d5e186816c8ea3077c187860104091d3e2248480824b077c092472790961fa21fac3d307e9195690086c887d30f441f444f18e061b22112c1df044910b6072802a87eb133c200430789b214e43f9883d0ff90896186910882b31a3c2ee9248824b180491b40838d6a27f201ac66b2291002e091817d02b1001601a85f5000a10448f68f75044a3dbc0058ec10442020a005cf3b000a104401a82251ede17d48f68f7501060014208812507ea34f401a806f0912399c1128f6f02fa048c00580630bea183c2e78f710b5220ac7ad83db081e132c308830702b20bb4365865f0caa1a2c4108715108a0d2c3a882c1240d0c1e01a85f5000a10441ed83f51a7a01bc20784ed024a122473381230016018c0a7882b1eb600e430785cf1ee20f442d685a90c22076c62187570eb6211441387bb0e4e20943da800d0caa118c05086cb1ba60c1c01e91d8844b0014208812507ea34f401a806f0912399c4158f5b07a20c942fa83f909fe06c4216809b0faa00f44068dd30efa1f0411244898356491a1fac7c500150b4636785a90c1d0abe03c91ea84f711f42ab422187b601e4278840e801700d42fa800508223c9c03d812503be082418783f900160c94110877f0f6e1f5c917842c81071b4c7bb400b800a020c01a807b0bea04948a18ec100ae10448f68f7503be08241878f770d1a0bb4103826707b6103c265882b0c22183c7ad866f0cc6170c2e783d11ee63dc42f286150ca620844118845106a20443ac800a824b04947b7878d1e99049601a812500de09ea092c125006a001420885f500f63d3430785d11eea0b440028411006a17d4157427b9e9a17d40028411105209ea005c5a30016056201ac03500a63d8c1e983f51a7a01ac03680691d823c9c70d81db0bde1d3c2f885f31ee63ddc13784d705ee12223a7cf3b07ea34f40028f630822183c2e78f710c2200d40348e1b00da3c9c0358ec100a6486413485ef03b60f4c3a78823106a1f243b7840302ae07f23a7c6150ce6194a1fac035000a3d8c20b8f5b0822174c00f800f07e91ca6422881a89131ca40fe4485890a151c24440359ec60f4c0028411006a1d3c7b7841d082a484469e8f5b1e4e010c00480670bde026c2f98175034a06ac7bb8ec11cce133409182f702b21d6c41387cb08051d2642187488edb20d4411474f87a600142088f3b247606c4308924b013619bc7338013008600f47ad8dd30f82178c2fb85f10be63c9c7b98f7703b609ac3b880671d8249340fe876d108a206c3a792518482171c23191faa49b0bb40b4477183b6019409182f709ae07f43b888270eb605dc0ac47c1800a1044308866f0c1e170c2e78f710482118c3da87c1100220743168615243148ee79d8d3d247617dc10a8f26a47748ec69e5231835248c201ac0351ec5492e0d69247807e026a90dc5d3243549161ec804907e948ee00284171eb6174c90447b58ba63d6c2e187b500720faa91cc713242f15f42cb4035a4a2484401a8f6ea427038c04f5211800a107420a8d3d248e3d6a01acf4d242200d49095211a43e3ddc90885d124a948462fb80052413104430747a190ae1e841b0427b9eee47b492a40359e7617dc0ef8f4d000a104401a860f040e47b42e7827b1eea3dc4908803f007a4822908c5cf1ee23dd479d8f4d000a104404c809b022606b4904cdd304be399c17382410f6a0b2456140359e9a087c69e4005800a482401a520b875e1c541e55207824605f425c8039027500d601a8004a3ff0e4c174486d8d1e1b2201ac0351e4e1f1469e47b58ba617444368f5a806b01dc01a8ec08c8b173c30b86830c891e5616484bd02750ff62ce83fe827b0f4c1fe41259e4e3d3410b8d3c806b01cc9084005800a34f401a80eb024a17d421d87b523da027c04c8f7502ea06940d881ab008600f47608f6f1cce3d6c6e9813d22261e52157d1ed055d1d1e01f8096824b00d407580051a7a04943a351f38c163de62d78640824b001469e80351ef203ac0ba81a5036247cc04c8441024947ce0028d3d006a3de40d281b102ea03ac0218125824a3d6a3a3c747012944be221852c9ef33de4221912f1e9a3dbc91c9252a25f3d347bc844324a63d347608f631ede17dc0ef820704ce492a7bcc0eb01321d1e01e8dd3020a3cea01ac0051a7a1d1c01a499583be44223a3c5f507b610ec207874723d613c49178f6e8ea7068404d47478bea10ec76087b523da20ac308860f1eea3d6c33785c30b9e0f447b88753013600b401f803d1cce374c25e846307d21f043de8801106a20743a3899504823cea4cac62d016e1854051923a8ea7) (ReplayFast.packedGroup 6 0x3cdc2c4925508ba3cfc56885ef00c2210c1378e4f1e811d2e2e380a3006e090405b911722f9017e13480fd00be028c01b845f01b21d2c3a487450fc202dc15284a29ccb028421d923b01422694221843b088201ac8e88f591eca00148ee8e650f6a4582568c1c11d71210e42181fc934b0284049800501f62694221843b1e523c942c489a9099e133475b8f31034a3c8436c91571e5d269600280fb0142024c0ba841115a206c40d281ab0876110491d91f11e761f2c3fb87c90fca1f1c88589a51d79393e2f885cf0d06182a568c00501f602840498411088610ec22091551e76393c3e487e515a2162479e82131e9d2b4600292551352129c22e866f15a2084c33a8f511ea649362e7918495a32b449298f3e9c9f3cdc1098f48934b00144d29255094e11743378e4f0a3e121425c91850b9e39a2727c4cf248e393c2f9924d0c1526962848511134926a63da89a8a4b719bc92d483d907a3b2a92ed21109453af60e08ebca4ab3cec8c784a0a4a717cc91e525187660dfa764c7e5095120f67638ecd107a3b228abcf33107a12127bbc6950d9d1d362b3846a81430284036874d13eb027c42bc09b007a046a425d18f094520f634784f081433ddc70991d91c3238440508e0d10ae1d3479d87c90fca027c0758005107a060c9288e1c907b386400289f5099e121470e85f1107a212a7bbc0a122ae494c002874d0142215c0e08f3b0f921f9404f80eb1eee4946308852f0cde4942929d1d9014248ea928c585094d492679e84d11e8947ae02183f09d77198c2424e238ba646222a3c5470b2d36ee036809a96eb17cc307499780de026a3a6c857132e06b40d8874d1c1638545ba85f723da0b9c71182c9149d2dd670a8e13042638423a6c997036247643a6803d01422dd40438dbb24912dd68f581c103623aea4cbd1d9132e38640508e0d1c3a133c42b8b74a49b174c2e88ebd1d92461e01c9186932f476442b80a1132e021c9268dbb8bee081c6dd8484a49b028442b91d9132e03ac002923b03823dde7618eb70b123dda924c1c11d773aec75b82131d71491e76184cd1d9548ee0e08ebe932f00143da80fb132d48de2438449245f02a40655223856e04c290fc03d013136ee331861090af00146dd885723b212143dd85290c2215ec34385968c131a1c30451eb80da02628a8c5f310d9385e0ef802a9b8b0aec0984dbb8e9a00f48ac474d814200148f5915123b21d346dd8e1708be1eec8928a808e9b00148f5874d014245448ec81c11b8a3afc75e80a3006e117c03080b50e8644548bd87bd07f9454690f91d922a1487e8ec81c11d7e104c75e52198a8e164a908c7e50f79215e8ec885696eb00142c487b516e947c60e08ec2932f265c0e085891d8547ae88480430f76498c1f891df8bb21dc28eec5891ec94426021806f221147660378816a33f17c42425195808645662e99262a2af070475b514d83823aea1fec3fd22f90286050914ca28f01ac0b540a1a2ae028401e91470009455e03588170142010c009800510ae069c0b551559e4a3d2c1098f38a2a338642098e16a29b01ac050801302d5451e046874d12c10286050806b000a205c04c809b23de03ac0d287b51e9e3d2c2c4841916ea13347ab88271eee3c828a1c57b0a5d44e6284851b13e943fe87f8f3aa23317ec2075109881e169493150ffa31e129a87ac1a5013520f63378677107a387a85fc5450a9a120a7b9c45100553dc648b861095a342fc79e49178e320f323a6c0fb020e36ea050c06b000a026404d91ef01d6046c7b881df104e20d424287b50bfa081c91082670cc6056c7b98857122e38747b28f7f00c217ac1ff87c90e9a0364050802b0b56183248bc58916ea245c5bc802b017a2b441528f39217f13347a24f7387b200ac05f83f09ee3001440b84850f6a3dc47b983250b1242fc78f83bd16b20f34871c6870c2142fe1098f391eef3cec3e487e5094e3dd633786109ee33dc47b9cf2904263cf27b8c4191e72084c7924f6fa2be15ec3f94f638bfa081a42bc8571eca104c7ae4857883e10647ac484b894e161429748458af61aaa421c2ed02d920f62e78608906b180c207483381f6044470948178bea103a3dad15f0af61ed240ac6e522a919562fc865490270e348ee480d8dda42fa405c67324a120061e991f08fff1b948ab46f78dca1bda0f4c1d903d10f961e883e487d70f441f541fd83b607f2200c3d308011bee37386fa8e031b9c38046fd8dce1bf23dbc6e521fd1bce37286f288070f4c20146f58dca1bd237fc6e70dfd1e7e3db879e8f4f20343d347df901a202a3d5c80d0fbd1d76406875c8e831eac3a047cd90021f323eec8330fb91f4e41987d28ef720cc3bd47d1907a1f423c9c83d0f251de641e87788f4b212c3d2472390961c8a3fcc8570ff11e5e42b87968fcb20d43f24745908a1d12006c8430019168e40b85a28ffb20542d147fb9026168a29cc7fd0a711fe63fc85388f4f1ffc29c47a58ff614e21b0c7a506c11e8e3d383608e471e8c1b0400d8e4600323aac0610ea90bae0d882ea862b107418a4f5b83be46527a6c6e923bd3cee033919e9e4f0f648a64ec1875a43d2733c6e922a1386e1ec91469ba701dc8a14d3d80e644e2621c567152d04c60de81308d371bac34d423783c208da384c6e90e111c36374870c8e1f1ba4387420783be))) (q (q (ReplayFast.packedGroup 6 0x28a724c5d50c1d387e016800d1b62405c10a821f043604047e6904b1f0a2094027804b1e2641c4758805702f2021439d87e5213a00346d881010cea117c2514cf58bea33ce21b860e900317dc30740b7816e42340068db1105641c4210909c8eab01dc70c474386160d4223ac603040d01762f3805b005e040c02e83fe816f00346d8841b2139017e0068db100be028e7c2821b202d017e0068db10146412c02f8fcd042a405a051c00d1b62087c80b405fa166405c84e800d1b6233d4679810f0baa386441281f700a601ec0398f1305b642347248eb1083600c40bc875500bb4634042400d88ea110c006803d08ea3cb482581b1202e026c037806d00d23f341068f850baa467c307400da13a11d4796904b03620034021843f2325003680b8e0702122004789907107a200dc22f8f3b1c3e3924051805d001a01bc036908d1f9a104c02f400d90023c4c70384751e5a412c0d890170912026c758804102463e140ec823d001a1d0c05b4e1f88ea3cb482581b110023c4c034848901363ac402081771c3e3e1279dc44308e9200623a844308ea405c8f7804110023e12796d0171e5a08647c24f2da02e33d46798e2704263f32792c0690226069c04b4f23888601048f74ec98bbe07da763c2b507620c72507c53b09ed11d623a8a0f1f0a3b162ea843b0bea183a761c0c507e938960ae813088eb423485484750832427223accf319ea283c7c28e271f9a010423a90171d863924034809b1c4a11d484690a9034a3c4c27c84cf15093b0e6798cf5141e3e147138fcd008211d480b81c104263c4c8258ebd80d643d2713c04100da386235bc5d503e911d684684750112283c7c28041202e33d46798e190baa3f340fb86b71c4b084c82546b7888241c42088a0f1f0a42a41e782db216a3ac42e580390d6d283e5078e21808611048ac4acf8ba613ea507ca0f1e2642a48388183202e079423a909d083e070472481131c0e097c1fa8e1f047a117c0498ace9c3f41c40f290171c0e097c1fa823d08be2742507c801202d11d6507847497f712e41f44a0f80d6405c67a8cf310023e140208bfb2096084c70f4801841a08647e68825209511d623a88011e2511d623a8e07007a3c4c854901700d2026404a8411141e3f34031843b211a133c2f784010f8e442c109904b03563ac41068f85079e110485a918720e1283e03484751c0e00f404c8e2500d2052485984751c0e00f404c84111e2642a467a8cf300ca133c2f384010f8e442c2208e1920e23e142e6803b22fa11548d646098be2182223ad0a9141e3924710847492eb010412f447580d202c480b8099008601048388f8504be08f423a810512e938867108e2588764232710d0a91e2638841fc84cf09f202c42209071213a0fd422f899c9c43041480b4e1f9f9a38662fb85d52442081c0fb878d03e938562f081f69c1b0e441e28e0b86de09825fdc06b034a02525fcc04103e1283e0e08f12935315fc27949a580de10ec04c48018382392235bc4b924860fa22cec095002203a223ac41f213911be390871b07821c421fac46f0a7e11d216cc60301c6081a140d125089214ec24042538bfa44820a4c2831ec502860508833000904e603283f481431adc2ce80a10822388470c8253134a383403289a91c3a133c09c877f1c4a20043e591e5090a2fec5fc806d0bfa082491082ed0016382c01f82d90306052209cc6b71c4238644d28e0d13523874267859d04a638540c484851c2a01b42fe82071c260a0470f8139141d387e3438e269353110c05049a58d6e167405089a5104e389441286d71c29094e05086b7134a1adc1298e0d0142024c7108e19000a13fc2c484cf135138461a383c484a71adc05080931c4238642ce8005034e209c70e8e111c49029e129861b014d2b461d583c687fb128c3f187e1221645ec1fe490f856a0b82425c601040d20f61458375046200ac09887578a8a153424346b78b3a20f43bf890f00c2001405084110886209456887570f920ffc09e86b7248e133c7bf4757904a03ec3f28ebd03823b0c0d28756907b243c2ce80a10886212c35888271c3e19348f8914d0db2070441e484b814210442ce890f088611042fb800501f601847628e4f1d8e3d747bf8f3d1ef617ac22e867710960ffa763ce4f0b123b1c7ab8f351e923d4490a845d0cee3b243e44ec78db21b5c7c38f8b0ba21a1c3054ec59c3e243a75bd18f07fd39962a585550905387e1fc84849c2313342c489a8921f02844878e1e814f029c11b490f8b3a384400285891c4217dc0369221040e0ec40ef8eb71cca1b6436b8f691eda3dac2e891510d1e182c38a83e70e26243a75bc3bd1ccb3d2c412923a9c4310ec0504e1f8876110c7b24e11814210ec79c484388ae1fe22cec005106616740508843134b110c70e4843800a0284208859d1c22384c21d8e191086162487f48438cee19d470f8e4f1c4116767328061000a028420880fb10863c7c22184411e523c8c2c489a5094e1f8c3f0910b22f60ffc3aa813d0b3a3cb42828e4f07ca117479549a5800a19dc33a8f2b1c9e3cb2421c00501f6399403089a5014210442f78f3b0f9e1dd422184411d6e09a442191f100c23cec3e787750bde09a43e488430fca3af675e8589094d3af633b86751d7a07047278ec49d7b07047634eb79e761f3c3ba80fb1e7a) (ReplayFast.packedGroup 6 0x4a0a98bca4f028e192c4df8a8b15061a8475ac1351d69431e36f92550df91c060ab8701218e070a90bc717242d40667a39019262b176c0f95313937e07245435279a4f226fa951c1fb06c11e8e37386e517010d861d083610f461e643c592a2a62307ec138530f8ace4782986c2b303ce1a843db90f9a1f20b32985c65f22a54c262b39238a60f189c1c686a10de2213442787930f0a0a940f38247260b0d7c16653038c9e1bea980c64d01c60a2a97fc2b306520b3297ec7310cf54bee24b929ca5f3156c288858aa5ef145c36f51938ade464a97ac229052a092a979c1e705994bc62b287fea5df112423552ed8cc6038c24352d7854e4b5a975c5050d3e1b7a974c4ab0a0a1372952c5790b2d1eb61df87ad218a4a92973c7eb09854b4e22892d2a3ab07fc8ea52e58c9642c2971c6bf0d864b8631d86350b814b7e046811ea5bb15cc9524e118756384296dc22b01c60a1296cc797106e1b820cfc56f233d05c60cf817114e1215625585050d66130c42a86fc8fd3053c3f452b98ace164a955c0c125710eee11580e30cd60ed41454171877605c2870c33505560efa1ddca830d3e2a2a0b8c19f167e45d41cd92ab09fe148c5428a8321c20eec1de86111516158c379884d0e5e1b7c35886b90d662984546857d0e2605c42cb50e1951643842b186f310a61ccc96bc33d077d4b5632786fea57302f401552ab833e45d459f92b9073615ec8af853d0ab22a2c87086f3108e431430892bb151a1bf48cf86b10d664aac53052b98aee4ae454652d381ba02ba968c2b505c94b3e2cc85930afa1c726d8c2b31b614b363fc87eb08af115c25f52cb8bb2498a964c7a710a14b1e87586f2a58b0acc352929ea58715dc8cf52c189fe148c5428a830d721a7c8aac5630dbe455437952bf877e436c37a4db1874213fc2918a85150615d40ab86b9095636c23d5c7ab08c94af6062811ea5771c4c2cc52b98b321c4c30852b78c4a119295ac14f03694a7e1c5929ea347021c8d147638f321d8a959c2051042199c24252b18bfa0812957c6b50dfa4ab692a86dca5572a140b184f6a553198c14352a783fe037c14252a58d661bf259fca71039e2a1a0cfc391033e2cfc1d79269078a43cc1928a871516293c94486a1109a1cbc371851115054a8e17c81c104e12cfe59f8a8ca543096c2ed81f6a53f0b3c3c9884d0de54a761568680a537432c377529987220f2a94bc71b079946d62fc91b4a5270e4491d4b7783f63f4a59fcb3f033e2ddc1a3834914c24a4c54552958d461b7a949c577233e21648648a872513157c3db8a4e96ef0e441e283ab14c22a2c2bb919f0d6a216c3978b77150542ee0fd82fa96ef1a7c543851106621b7a59fc19f25122cfa5b9c2b30d6a07ec17d879910b6467a59fc391213a0f341a485990df2148c0d486cd0c962cfc59cd27b21761acc35a8b38967f2cfc5898b7716e61ad40ab86a31e354a4635086dca51f1a8c5b9528d82c6148c27b928b8a7a457a944c7190c214a1e90c8470a50b148c8af528180e600aa87dc64f21f542e62d490b88b2b15ec2ca527b8d3e1a84586479b8f161e6a0cfc19f137d020e34f8082a4eb21444fec7df0b15020e4fe808324be467a878d19f0d3e2164864917e833f05d40e4927524f245d4878819f150d1d7619986b5233e1a7c28b925e833f05d493d8719079648ec1b6836f07564a0406080bd0e32166427f8917064a15dc1d488b1115a28ec530815125061e743b2875d0386035408e807f0af647843dd819f0a7a14fc0378133090e00ac88c84e902614a0e0fd83250d6a0c02940c11b023e096c034914ca4ff18f40628260a1e343c40628a89150e49ec1d4857724fe046c06a86ff10b2217c86487650386054453090b51506293c545927d8ac61eda878ca8124fa2a2493f857707521bfc42c885b21921e6494083c507562a2c53085650c4a054419986b521e21bd2940c3a9064a2a2c2b286250f6e1bd45278357216a29840a886b505f949fe326864f1476038c8de527d950e49ee9348a8ca1f743ec37f5279838a258293bc71923c149d61c89174a4e7476c123527190b243243db526f85d249b61ba825ca4d70dbc12e5269875e1c5c1e552678ac61a7c37952658c562aca930d0f70de5497e36f92558e5e216a929c7eb097d491e1f1850320d548ee1d683caa3bb0eb414551d98d761bf28cfc3a323271ad437e518785661e828abc5f704094556397884ca29b010404d47f58fea217a3d5c7ab10a1445e42690f58e5e1b8a867c22f0c8143062eb86a9217316dc32050b587560d0c86050b38752070c37e814f0d620c72854c5d503e542761d58347079142362ea9071808207d2825c43b23b1405e2e885d320dd3f3603890ce898f1fe43f384c69f0b049c27b414980e605227a9c5e1009e07d2789c04703e936c617e910309b9017e0258f12801b3d4c0068db1202e017c7e6821b1f093f362ea9184935701140a54999933210144d54f7f8fe213627b5c04907e13d9621883f09ec7178402783f69ebb0eac8794f5380be1a1c85c461f8c3e08da7a7c2dd03ed3d2e2f0804f24c53d2627284e30aad3cee0278e1884f711e413d4f2d8fca1cea789c5d51d630b6c0fb4e1f8b9a45f2225c44b0c41381e15a831c816f174c21e860e814717d421991ec80bf42cc0068db100be02dc70f8e07008e)) (q (ReplayFast.packedGroup 6 0x2dfc5be804311c630f42318abb04d644f461848e380860834513846311c52dfe625820d16fd23961b4837b04c215540de8543037e44b423988e519822fc4638c4630482289a5bfd13d18e123962a18555037e06f4896847304ca0104016836906f609844728b9b042a278689e8bd891cb090447284630b8e202c55d881d04d644a48be913d174a108463248e597620854471d13d18b909961b4837b04c223944f0836906f609840de8371037e45d49418b7d11c6099414381df00560f6465a83d917da2dfc65e48dd84362f02132cb7d11c606f40df88dd24f63374677826b18da077c1324cdd91ba238c2aa81bd0a9606fc2308cdd090209ac1ed8e1718c949ee46e81bd037e2fb45f8826b17b2077c01583d919692df693d8b7d17d94a0e2aa854308e149ee11e8241188d45d61b4837b04c215542a18c9124f62f724f0c36906f609842aa854313c232445ee917524f711c461a824311c61184644519384222ea28bac36906f6098447251498a962dee1ed848291cb06f40df88e493c32dec1b4837b04c227842aa854308e245245ec820d0d6e2f528a4c1bd037e09044718cb508c244b46328db1841a0012392c4110e4923960fa81dd0b5600aa471c1bd037e238c472802a996b32d4230845d17c532d65f3846319692e065c0820d04362e925c0cc31042a2e825bdc36906f609844f081bd037e31b45bd802b03ba2e025bdc36906f609844f08c6d16f62e061068c4693c315540de8543037e077c01583d90b5611cc4f08bed170207d46234b8187b232f411e88e516ff117c66c49e18a8615541ec847316fe150c2aa83d908e608fc4728b810b5627845fb4b8187b2118c2308cb496ff16ac1ec8b7f0482239423181f518792dfe0fa8bd491bb06f40df88dd11b600aa5bec23f17a92dee2d581f483e70b740f946338c6618e42e04b798f321ec230ec6ed0c3a155a59fc23105151ab61ec83dd08d509362d885a50d590926126835904911d662bf875909152cee0e6895e9673104c2108d6e962b0384206848482e30e1496b4083810645d40418171167d0bd61c282a707360bd2589c36716212c061c2829116010a3603a84fc85130a341b782889623038c331828a961f01d420747ff8aba49d43ff4b018452092a3c7c0b1022d05c604181710f1d2bd638987ad8cc21eb2579c6c526312bc60a78a8381aa070a458c6fd24aa0cdc94a48ad8d664ba23d6c3b50e1d1e3e538839b0f5a1e3c5468577115a211c86286fd0d621acc5428579251922b65388a8b144a0e14456478f94e22a2c5128385115a29c41cd833d10a61ccc426872f0afa29c45458a25070a1e3c1df8523054e0a445418a85151228ec97586610d6245223d6ca71151628941c2839b14c20cb43d692c3151a4b043c747ad94e22a2c1c292828f1f29c45458a25070a4aec54482a7077e22c43d743618aee1eb217ac62721b9020e0b880831eea0bd41b0838f15121c6457883470f1d2bc60b880831eea2a2448b82f486c3020c0b88f7505ea0d841a48f7090930ebc38b83c88f471c642cc478f8b320c943c743619eea2a241b08a8d010605c47ba82f50e3242742cc85230d9a2a2c3258b388f1f293c6d88a6086c3020c0b88f7526160bd651282f506ca0d8c1c0838f15160d845308347079a2a1c2b892891512211c38a90c5151a0ea498d4361949e2a1c15983290d422c4c94442f5944a384458882f5079a0f2c1928349072a0eb41b08b7d16762bc4587857716e50d863c78b0085eb384417a833114c10bd67088849075a0f045bc839514c238443d18af317022bd41c68229051e07ec58a83611f1a0bd410180771db12bce35a919310b2432458a8af3071a499c5774b7996fa2cec57886b506622c5614781fb1fc23e34102c6010409212670883c521e60c9458083890f1e2dec5be8b3b0d4215dc15981e7059a21248cf478f94c22c541c483a105664bcc3c78793218a21348c98b81167b157c3db4b158d424a3a588ce11075e482c1e290f316f22cf45bf832516220e342af930c9627079c87c4b01961e2c545898b010ae20e342af919f24f64982409c2290526204a994c4af02614c6e37e86b10d664c6a993c57f081a1aaa992c03f01311c062bb83a90d761c021e4c38f06920f22991c07304054c864ca8484a63f4b9c426531d8c9e4c5a98dca852633058c18e5317875215dc37f53138af64872169c38903ce0ce416952fd88a202ba93cc3ad21e548062d89200a30f159437a49f3a5fa21723d4c6e70d6a0acc3d486fc937f07fc1a7483d8a2227ca041c08302e226fc5128a8b24f20e343139187107a4a0e42c88b1a19222b69338a82907b22b4458857707524c4c93c86ff0dfa467c326864f0d6629848af8a3b150a0eac07190b5051a046c08e8485028e07fc01e84e91079461e2bb83a90a7614fc2ac86f5108e431437f864d0c9e121c0718a3a937f4c4c041866f02e226fc5128a8d075e1c5c2be8a8b0e1a0e3431386b123c215642b386f50c8e2a0c42685170d3e1cbc85b86df0c960c941c783c8810705c49898a8901061c642cc8a25151a454c984920b24722a2c3308a8107020e3c2ac86e5147618ac527927b0a5a0e9411486f71046211c8c38a60810715dc37c93130e32166448b84ff064a4c5c1c783432476298494189fb010627ca941c3250752054451d86b525b2) (q (ReplayFast.packedGroup 6 0x2dec0ee914900552dee5bd85550a96120c648806917822b4c10a8c6c96fb08545e04b7b80de2f045be8ad38aaa152c8b6800717da011c0ee8555037a152c0df802b07b6120c0038bed037e011c2aa81bd03ba00ac1ed854b02921202003c0b1000e30045cd8ad316f62f025cfc5f50c1504ee350813a973731b4039802c95a7001c60080b115a5001e2aa80b117362f042a580d5090601bc0034b9b81aa1554058854b16fa45940164b7d98da2dee10a8c9095a701a400349a38836020a4c9c9a313252aee0ab86bb185507560de81bf0106023c049802b114e21d40ea88c488eb01ec23a49a3839e25a24cec02d133a2f7407f80ef175201a45fe499d8216041407c8b9b00d22f3a4c9cb3b132522262d585ad00551d2e5bd802a8c8b0f6c240402d8c8a001c016874b0b9e222421d860e8c8b001c1b4837b133a096c01685cf0e961914341919922ed26760168007037e06f40ee804100560f6c3b9499b86f60dc40df80e908fe0a1a4ccc5cf0d06459a016c02d000e1dce2aa854b1c9e1202016c0071c9e001c2e781bf037a0f6c4cd81df005600b430187730aaa0dec2a583710a861544415846d16fa089423a8cf5024a0a2c27b881705b22aec56989990c161a246724999882226746608cb91986308433a84d113321a24663499d8a96154427b83710e22268c5f58ceb08be26724d1c41106e2152c38889a317ea33dc615845f0cea015c0c384a31e5a02124d1c411133a117c5f88bd30cea13444cc868917ed26764ce86b313452aee2a5855109ee15542a1846d17362ee45d88b9f15762ef45e4845f09a226725bec773000e2df45d08689043e32ba5d0c99b0c0648f40034b7d800e173c4cd860316fa182a5cecb7509ed2dfe1b8837710520abc18e4b7d8d122f2a4cdc99b174a2ee45cd80070b9e1dcc2aa837b037a0dc42a181bf04262e045d6912d00be33d42368bb1173a2ef422f84b91c9e0a1c5e2826b15ed266e00385cf0ee615540de8543037e2b4c10a821f17022f646328c5b225a017c67a846d18ba302c634845f0972047c4cd48718bee182a437c8710a0221ba2dbc5b70c912b4e087810117cd22262aa854b090122160de81bf19022b0c60684b902fa2224442802a958706f40a249e1837a13a40b548e583d6096a400c1bd037e16f48e947cd837a06fc89f4773800e1d2c2e7805d80ba182a3a5c5550a9611ce2f885f509010996209808283e716bc32441ef8b9e183a05ac7730f9a100a051c425010501763448c9c800f0dec1b4826104ca01746488bdd000e32040278043186a2ea4051821118ae174c21e88008147010c5d48c8d009e30d4121854b0aa208741088c7d18ae04944128c9909ee2e8460e400780ba2f74648826506d20dec13085550a860f842e3846308e6028c1218c35009630340038c8d09722a3a003d0a900822ea40f78007082e33d4642400780822ea4016917d0f7a1f0c88a874103e603fc0428007016907ce0258c0d0082062c5d440a38a8615541f0847300ba2f74648846306d20dec1308a2680bb01741b4837b04c209940f98cbd01462f040208b7d0a8615542398bed19b2117c51343e78362484a051c05d06d20dec1308265002a005c10d8c470baa15541bd8371042a087c6368ca90bee081c05185c10c4205241f341f3809e010c46e8c4680bb0da41bd826104ca01740f988e5048215542a189e108e22ee423081090e9527864728241008600fc56189e1182604144ab808d136a083410c817718ba32844128c209587150c2aa804308e631c2472c5550a862e6c0218041007e11cc5be85f111ca32d4561844323d92b0e5e88be317d612e456948e597a22f545f1836906ee2b0a471d25d22f907ce0f9805d11c617c41328015002e0da41bd826106e2085410d821f17b22f545f082070baa2392471c21502922f623a5c11f12ed07ce10d874b00fe2e04120826506d20dec1308555037a150c0df912d00961754239821f11c607cc10a8c5d181631d423184bd15a5238e10a8c5a8e97087c02e85f1020209041328015002e0da41bd826106e2052410388e30baa1d2c472c5b707cd238e0a4807f06d20dec13085550a8611c408c800508c225da3a5c1490be2005c0de81bf225a17548cd80a317fe328423192090e95028e1bb8551024a028a02ec265002a005c1b4837b04c215542a583710a860ddc2a8880d11c60a1c5bf821b043e2f8402e8c4b11ca32aa5f0c3770aa22f545f088e58baa17dc09288e480bb150c2aa82650a961544406837b06e2238c1438b7f0436087c02e847305160da41308101196a0904071897697e72074894917c91cb1704051c1f30d35017600a801706ee1544027804d17aa30e460385f70ba6049447285c10d3647b40518411188201740024b7f86f60dc447182870a86152c2aa8551101a099400a801706ee2dfc5f983e113c208645d685f70ba604942e0869b014612025f9cb7f173609041b4837b04c20dc4471828b0aaa150c2398bb108c6038c55d8976974313445154b7f86f609940208b7d0a861554021847306d2098465a8a2695872fcc17484bd05962b0a55dcb9b02122ee24f0c9e1009e010c5d049e19762010461e48e5837a05d40c8817918723064186816891c7238c472913d1701238e47288e317aa08344f048e38a861554132804308e60da41bd826111ca) (ReplayFast.packedGroup 6 0x912999c04923ad4cc61d787150791471e8e3800f23ad4cbe22e8c26a65b1ae4255850502ae1372716c1fb1c594cae38a9154a51317c4944531ba38e003c8d65319a5623e6a8eac15f23a94c3635a86dea61749ac1e35187873e461a983cd6b1f3608447a3529587260b5494a530587ee3d8c024825aa607160c387870d0cca316a8fec5f323fa1b2a97bc2131a954bce2038484a5c74b8496bccc10b814b56224927aa5831acc5a552b38cd600d43008caea55f0ad418c529584a20dfa6dec03d012934166828dbd020638ba947c6b91fc103ce6828d0101e6357a946d1850c164a262f98710a507456c8e38260a50307ec1988f8ca4f71014936c57f090149761ba825aa4831a9c17451758afe45d22cec0690b391c2e30591850be61c2a91ac5f30d9545b6326916ca45312cc2ab5213874e4b72904c5f30d9e47f62d4860aa3bf07b45f64e2d866238b28ecd2b1040a1c2a8e9c06d10954396036922084a701b4129408181022f32283c50721c946860fc86b1029e0c8a8cdc57f07661b14317475980ee1d628ccd0bf09e944fe89f8b4ea3270e1c37946318d8a1c42317c65f0e21167e318859f0c5d461e35a9302a2ef18f412f4233846633028baccb509e945b63588710889f113c3328620a2cb07ec8b25167880a11128b2d1571f19458641583f4a2ab197c86f5149829e06ca89fc1fb15f944e62028484a25b078c65e51158dda08bc1bf50f180d20262587cb0f090d437e2c1870e885b039c21650dd837a0adc86f50178a4a06e27a7c69f0a2e4552716ce2d26463e32796d3232565387e1af82709c2f07ac8d64cf78d4e0b8a67ac077040d33be35382e499d704fc0154cdd85721a6a66cc2e305ca012c0fa4ad58c4e2b52661c565152533062278620997b0adc0154cb98d3e4bda62dc6c318b532d62a68480995f0a1c654828a96f7150c2aa8b7b08e132ae02386b6824b01cc0924ca980e64882650c65f0b060ecc9718710993b0ed488e4c9985720dfa648c5a90b4a1b3a131c26305d132361bf90ef045e1702322c3dd0c8931861c98c60990b07b412f4c8180920fda63ec6950b8131d62c1870898e301b41014c6d86be09ca634c0ab046d31968ab8f9a98c3097462ec2d506fd312e625871098b71afc2e0444b845e112a580c7851601315e31284972196314e312918698971934139426386ea098a32cc6590cba1702623c57f090d31061d192ae987b15bc8784c39874e4b52600c44918012fd62b68bf497b307145ec4ad380b62b4a579c3b315e530c619c930685b301ec16c4bfb80722fea615c5192271302e2bb8c0a980f0e8c6034bfd8af62ff2614c5670ee11dce2c28772984f00ec70f49e180f22782610c5cf202d3076211922898330e1c86e4be18bba2f82609c44123d520d603d8834981b4c141224c0b87521bf2603c57323b130162be83b30e1930068ef846c97ff1c8488d4bfd8ace16425fbc29d23012fd628090e497e30a1c14580a525012fb61c9926d05c52fae1c3926686b70d6c2434be79e960fd25abc51116ad0d6e8e3807509010c061da86610e150bfe180835b05fd2f8e022924113552f8602683f697bb00ec2e683e888e706f40df84728baf175c8fe4bd9839225a25eac6bd0b812f4e0388172975b01a45d64bd1818a19025e7c4fd0b2e14ba4cdc07513352f2600f91a0978b256c09a894288e70774023802a83ab001c02ec5550a9611cc5e2805d0e9600b400786b70b9e0754305860f0c7a3d8c2048444978b173c2aa854b1c9e183c21b84808e97011c3a5405d83aa2e042fb805d17822f2a02ec1d5170201742fb8c531783173c91a405d8bee173c10d805c97032e0462b919318692ec639f860a8bb317641f74b9d82c606da4c9c1a1012907565d881d48e97176c12c81f483ab0dc43a58369078a152c2a1802d007a264c04d809508220754221859283ab2ef40ea4993805a00f444287cd06e21d2c1b483c50aaa152c5ce844313252ef645581cf11912e7604c860d175a1a0c2434993837a152c2a181bf0126164c4c98773118a00ac0e588aa8ee707344c9474b8e9606940d8854b0aa21dcc2e7843b173a412a5d6c11300591d2e2aa854b0e9601a40378bbc8e971d2c0de802d007a026c220844315862f040b5816906222eb25e0c5430a96164c6138c21185230142c49160977b393c2454bad8a96154421d844309e52e968d889429113173c67a474b8e96003c01e802c910b06f40df88888e972ec45de8bad029e152c2a8809b012a00b4089874b0876110c27a8ac3174a0284106888519191d2e2aa81bd0a9606fc0ef874a977b2ec4220809a976315542a5916e975b15542a585db03ea09648b7802c975310540414ba58aa2152c0a784f518d2318462e8c0b099e12e40be8a0681ff03fc0424ba18bbe3d3a5cdc37b06d206fc06580cf008e0972569c41707fd237620b8082800f15542a588dd09062e6c0038bed15a601241ec81bd037e01bc21a802b0b5a498a569cad30a861554235800717da2e845cdcb9b17812e861bd8369037e00f412e80d097372b4c623821b19212df612e8b7a91bb32445698c47000e2fb41bd836904ba2dec08988dc96f715542a181bf019e0324024846a95a7001c5f68555037a150c0df804715a631b45bd912d08d646ac6488b9b02262df25cdc00717da06fc0238555037a))))) (q (q (q (ReplayFast.packedGroup 6 0x1112806c6070c0a197c37481dd08e6011c015827b0d6e12c412792e280a305040284651a01a402c7c98fe91ac218542f4803300b219440425251870a0e1c518524186ce0dd40d783450ed60ba24d8c51b1361488e03780410131476638a877298bb316c38849b18a1226c216bc2d718b944fe37482b524a1436e911802a84c70e4c024804d04c542ee32f858323360ecc20786c30e212d86284851116c1411e7c98d6104223cf27d1c0750bfe00b4276840e9cfb0adc73e44ed89da09ea73ec13f026133de2ea8b74997b01c403992ae92e312343ff479b92e21e6a5afc55f0aba2d7a55cd0ef197a0dfa4bfc1bb036613a4294479b8f362ae4151897e8d274d8c07985d10d2525c6154897099df16c42d286a698cb07740f185bf0b5a33da5ccc08308463f9a5c2c08316ef3ffc6b084211fd12dce315824a96af37841218f3c964f146404149ef8a3627ba591cfdb1f4609ac8234aff8a322d5a574c39f217525262af855d0ab62e120a6c585029a07244a44acd83ea49024f7c51113dd25260e7894889171534245468f85ca1a3c4b949b18a22281a4c0cedf1ac205e473e4971852e0a844b849738bbe33ba3ebc28f1c591e6e14c828f12e51a6e29e869a8f03006c007814a8e1715d40ab81c286c30e741b042fb8f024bd213aca5704ea0ebc94c8aad04ea446c4c08aad05361f5c13a911b0b060ebc3868e670c9a0ce435883a50e162d3c571913f056608a4139879b05f51c2e13a911b075e2ab43eb870b0b5247646188acd244a1a845bb4981957a30c457e4979851e25e226ec4dd0f6d09d64d8827516462c9c5828981158a4a4c5cc8ae8930309d45918b2713622c1415286b523fa408a4bcc22904e509d64d88275155a26045a8897916e64a4c57f829b18c92dce0fc81fb15fe0eb496d4981936229a4570857713024a4c5b98a42a0330d3c1e64981955a26045164b998536193c86d4b73864e2dca4d8c7d714ad26be7a9931513be0fd24d6c34707991f5e556898707221f5a4c0c1e7054a26024c3c3ab079526067a390191ea64c544ef83f515a908061008669051125e65cc8ae48faf25e455747818fae1e024bccc31145909d613a89ad13024a4c4d78987186225e24c0c275135a26c44c0864f053640749d4d1cf23094e9e61c90f718a54e5e87b86f4a7270dfc1818284a6b7079c7aa4b8f8c964084592d35b171e2c929adc6a1272534f669e831297934e5c5e485c097a743a45e9531986220d3213ac27521a50f268b98d03020a357a13ac3c904ea49561d79298a1d3008400d80e898fb43a463e855697932f2401280e88793434c0eb8275075e0f2452b8aaf145a30c455651c3829e070a13ac275156131b60fd833118da42ea86dd01d03f64c6213ac27521a7072c53c49eba1b6460213ac3cd13d64a4c55690d3148629a4327829904e9434e1a381d6963b49543704a198d42310213ac1fb01ae4c5c869827493d72ab44f583cd064a0d1c1a48a19169e2c942bb8b8f1881286658e8ac50aee286258ecc31160a4d6458e4a198d424d6a4f5caad23864e9c1e68325275227ac0e28a18a7530d0c61881c513c54e9e0e28a1693d707144f553a586920f329d1c327074e2dca5cccc311731315e1c58c568de3189c37853a184de3e6a60cc62718312b6693e8ad8a73f1244804407d881a01f29cec3870de92e5e25685569717153c0984b8989560f8c25f4ae187420ea45a846f78aca1eda378c6a10de10b0e1c586f6848f1e0c39182c3048d2b5656a8b8b15c618a45cb4ad595c2189456a4ae197122b829cdc12f0aad4e662ed8640a72f008c00e80e8a72b1ae428286de971f1a8c5c753938d3e2c7234cc5830b82316c3338710857f1a6425782bea7230acc16647f38a761fca9c7c4b10d353916722900901ea36929c6c6eb057a0dfa9c5c0210026032a9c4c02101954e1e09a8a9ca70b0e2c6295383807a032a9c0c5a50cd94dfe15d831c972715d45c9537d8d1e1b2a318c3b30c614dee2fa85c093570d9418e47d7a18a30e213fc0450fae26aa055c27f01554de612d93778bb609e29bac1ff050943b611590ed26e709749b8c04706bb17540fb4279808207da13ac27906ba09d29b7d0f725b94db62ea825ea6d7198c34553698bee32a29b3c20525621c4270ac04f1c292c265848b05066a2cd2584c32706562c221e3c3ad078d3b26130825d008e3b229b2c04505d14d8e023804505c14b069b192c116a14d8e35a86b917254d8635a925ea6bf003c0a2535d804a005c064535b98822b32613d34100820b825b8c411184d27de4fb851d0a2e2dc24fbca090a2627da9a8d35124cd286650c8a0926b315dc34f8c40a6af17445d853558b62182a9a9c66324394d4628b869f222d2e263158b8889bb14d426e534f8baa1744173534d880a46662bf9198a6434c84144479f8f3e21029a5c6010d9d4d2611892fca68f07840ef8286993310b464c53458b021c429a1cfdd1e6a090c6ed47638ec60be29a0c2e10bbe07d2682c375051532661448b3f03fe00aa30fc6eb193103ce022804705cd02ae055861e81db03cc68280ed01ee377a99fc51717194cf63fa84d8a67712bc2ab533985ca177c8b14f138bbe3c4c17051db908e499a2efc2e10bbe0b920b7c07902dd092e1c6824b23b61bda99bc38d24cd4cd60388168a6570ebc99542458452) (ReplayFast.packedGroup 6 0x1c403a8bd909fe45d4615834903712f66796814d001e0fc403980e71a021dc43448bd9263638325ecc585069214c40418b771a7e3c442468bd912953cb66808771216a3cb41d6936910613cb668083930d124a0a794c5ad0c1d3c465bb8fbf042a366a1efc3df0b7a16cc36584fc9c4b078412e4d619fb6358410e8f3c97ab12bc5ea4a818a322a026a8c51914753406348814d01e6161438f838f069243cc39fc36d0e7d3366991884b1c0d32d60b192ae98c332d427e4acd847e08f46fc499b87e60fbc79385dd05cd26066af82171f211cfe4a3860f0e7e33624a3c5d10baa0b8a348c5851241098e344915908d508ce35c8f10809f013c131414d8ee21a441c98233029a46e42c286890c0a251c1b783c1075a098494180a5019601c4224846b087a06e4490c1d71241251e2c290b519520e4c8dc83c521e6251c2248471090249ec2a4854b0a5626c4630824f129d251e2c291ad079224865ec8942901b1ad4533477181e6161438f46938aba156c49046918466475c0a691b901e61a243b883c90ee642d43494233846607ac1c9800f0d12456c12e42338b0a03cc00a800f0026005c34486050c0e13ec11985c105721c7c1c7880d087a0fb4026804f05d20b84348910f06920d0c8f181cd02d6251a406c58501e6053427d871f075a111485a90f30a5649ec22481cd0d2725bc4b6896512c6255c61e895c829b0534349877287930f248b9810702223402349c40500ea10dc1a4838f1c2219420b7c55b12c90536202840708fa11e4079814d02de1a2485a899513360e3c03a83db0c0e20ac34983c506da0eb48749283028a4d02349d0b50d9a0e3c2c283c10d2611ac1fa8541014a475c8ad8ab88d2746b42b486930d6e2604566814502560b7c013938f101a17024c0c2b71aa11a4e8ad826082df1a240a690b5080a004c0b78011132a266c07989b10b0a47e41c7807508fa11e4303882b0d260f04074883113020fd4023894e930326c42c281d7128e012c4a7c955208d251e4d88981128e366c74f8f050316253a4c0cedf1302253a2dbc5a90b6d238e22e85c711c51a4e009869322c215a46a8933900963cb26a8c379057248a269fc1110216366a4aac9551aa2083469f4955843608547944947822207244aa8953129a25144a58947187b18ac61e4c8da6c6034263ec0c300552f5615b8e2483e716940f9488582da04c23ebc07317a913ee008800f01d10b661c98c8c81e747642c1865f01e64874070844909020b6485d92ed01ba03543228715110a044c8b0863d0c7213ec236853d18fa073c5118a5f0fae28e263ec48918fa073c4534885a3b2160c32f80f3243a0384224848105b203743228715023e030c34485f51056183c40b846b0b5a14f40158801056e2f847124651837606e409f817285b3197c8ec80f30df21c5407585830892120490e840505b22004049811f018a05d49768689082219bc21b882b16c219440e788849e5b458c1714ceb8abe156c5504acd85d245745664c7d86a2069404690da81e7197c8ec8c7d0b0603cc2438451090a191438a8ceb00de42ec03786890bea183c2d685d50ba24c541738ac306a20234068811a99d703cc08e91d898fb4764079871510022fb6049811c97c301146754bd58b063cb442583b30e211c160e78a7286ef2f8417140f38d121c548ec880101ba03842c285690b06197c32286e906ee1c1429480f30e220db41b1837117aa12042a684fd034e06a40ae811f18ca1a4c01540f389fe020c4008b750baa174407981af1586073c2b88a7d14e625c45114ac3872649ba382c65f1c36200406e80e10b0a15a42c186450dd21c14388836d06c60dc41d98ac317aa48cc2404bd58bea09ec30784af0b5a17542e8802b02820ba2561c083039e29d452f8a77248e29ca382c65f1002037407080e30b0a15a42c18645109617cc30785ad0baa1c14240854d01e60d1464884f5034a057408f92ab039e2bfc823888594460a3c51c40f38ba217542d6934f01e64c5408f47058ba217542d680e10b06197c32286e92176205c1108fa31eee2fb40da804511090dde8ec865f0e2a200406e80e101c603542c285691292160c322860706ee1204223854d18fa110c08f80b10e0a1c441b6836306de0e542928ac304ba03440e7804505d21a745118a3914fa29cc114828f16e52b0e40081dd008e00ac09f8131029e073c2b881c314ea29dc53e876109561b943d24705a3b2197c38a86050c0e16142b4837718fa110c08f85830902155485e80e301c2081c06e86450dd21c14887900d158614943678bd501e6490463081cf14ea288c52f8a3914fa29cc34f81fb0c563f2a5eac5bf008e03440158393049e4e32561c58515862f54295500da336316c29581dd068a03ca63ed2db012620025b0c1cf16c12b0e0e488749003073c0e489bc86ef197c303860501ba03842c186450dd211e4202843b023e40341bb836306ce0da41c98711198231f400a80d086ef11e42c186e906ee1c441b6836f06e2097413d80d100260114259915d05d10dde88780f315863ddc367837726ca2002561c2b5068a0ba40228145158604ac13d4f7784f617fc2768f76a48f1ae49235315807e33ac04d52f5856e0ba25f6c0dd01c2160c3748113175a3e8c13d8711095e0db41b1802b007e0ba2079c0f317da034296dc11f1902)) (q (ReplayFast.packedGroup 6 0x24243598902a33b1bac3749234a3071dcc86989689bab20044e381c714f126ce2c991c48bc31bb437581dd07b217842e043e58b8a12dc22e83e4934308fc6ea499f934226cc315899e934318a431389a08003104c22e85c707fe00048be4c5d876231727e1c5cd1f851d4e035803f0ea545fe1078f9a81ff10cc110402f805e03fa5f9c5ef233900de231803717e6202a8b1c005207e45861658e86a2b7060c68f511f807607a285dcf611f1212dc7c04335866a0efa3c0c781264942ce823921ea01b087c10e8f3e9f9744a41f54fc3a3060faa7c2c06d040d3dde00d935e9ac30e449854d0386621b8a661c83b2325116e288869f0aca1b94255856d25f2200c4028727219212fc377845b0ff133061c88e1098c30a9c1df4c2b83ce0012606c33706c12fc61d492dc97b349f4352931e96ef01cc89e4b738752070a270c6b309c122c6806848490f315d4996470b87421c2a42ac55f19851ea607293488ca30dec0ea862306d209822d7c577216514be9a38bf08a570e2460643fd8ae621521bbc3a30f510b6620983fc857301c48e84237873a22c20a6c5ab0c1d03d6295814d01ea0e3c1a183c1023e047407082370b5e13fc0a6837701ea03cc34386891c4a14bc3028607057209741ba837b06fa456c27f92ab05b212c44d8840523c633fc9be911f158514be71284ff1ac230ac29785a90b5616942e8857f0d964aac56184af1f0916be0a68343064a0ddc0798571039227342d3c9cb1376270c2a5c6b5233e1a7c92f42b9849e0ae466085490dd619142e0452f8baa0ae430785f51a7d0ae616a824f06fe152c3228472846f03d408f8687023a03741bb82370a5e112415c8b268a5f13fc068804921762c9a15cd27b136108de07a814d068604740719323023e32ac5c086890d0e037407083c1071e0ddc2c2852f046e181c15c8d03129d0ae605880d1002e011415c82e90d3a07242d389b7045226d22d3c9490392270443c89b516e6272a11bc60f0b56169c2e982370b5e030c9778541157116be0418571039227044da8971139514be5c085b30b5e18142fa8651046e020c69f852f157225540248b768ca315fc32285af0bea194411b8d3f23d22ae243cc9b5051e26da0a6c687029914ae1bb8800829b03cc2c2871f06ee05341cac1c910f1053607980f506ee3184071814d0d123234070913d1eee031485a83931c4a0f141b78fc30c0a0e541b9837101aa16149558fcb09624c142b4827b088a14ac2bf8bd926fa07244e589b71376270c19881fb0d3e3e9a5ecc4fd029e2f627e1c60f010617cc0e489cd136e27044dd86b503f612347e14bd98ae207240e189cd13761d945ec515b87b20f6c22250bba2ce26c26b0c4ff0c1e30ac2d985f50be615fc8ba92ab025e13ca646c5d123bd0536343814c8ee313a485d473fa2c603420a6c7710d1203d463080e322b60ddc0a68c8d0e7e458420280c30d6e26c40e489b7136a0a3c6b04c8d81ea05342fa83db18c203741c7873f0c0e0ae4646811e829b03d463080e101c6456c1bb91b9029a112497784810afe44f47a989b1129d05361c7915b0e7e1814303844507b23d4c15c814c8e7f0e3c39f83c4a2e70e343795163804205128aec55f11a5456e34480f30b0a1c7c1c780f518c203741bb85851eee0f141b693630a62340c0684f77823e03d21bbc68706ed3dce9788a2298c3047407a405183d601425f0c019001e03421bbc0f30b0a0ddc38f4bd990be067a5eac13f17a925fe6af82111f2119462bf85f50be631821bbc0f5071e0d2408f90b5023a02940708377037619446328bd917c10dde1c780f5023e0d2408e80e1014a16141bb844918ca3dcc2bf85250c8a12045f0897e9ee714a43448d03889210f421b91b908d50dde1c780f5023e0d241e2836d26c6047407080d5072a029485a927901e60344632837704b218ec7bb82e10d4e16f45f043779a0644847b98c6509fe251c30780b70a4a0dda7b9cc650d3a0b945f08f29917a1a7c46943778ae225241bb814f036604cc5f088bd11b2215446143778d9a25241bb858b1ee63ca454b915d22b600328aeca6d0d722aa2794c1c30ec21d94864885f22fe3ca48adc45d21b7436c7ce82151ad9436e10f92f69ee73dcc7884f8f9f2a3f7410b8d629ee71b340e187610eca432442f8f2908ba3e540068fdd22fe0bc45364f2995224b7454c4f119ab63e3c10b8fd69a0731942d885b317c225ca1bbc8030ebe070a0a6c37705c103d63438f11029a16147ed85f5055e10dc68180f50366050409f85291e523dca681c0f30b0a436c07acf11029a3f6c21b85850a6103c607680f501e203f46814f7387b6311c2068f72a1d315242a98486a1b70d2438f4fdb8d0e121267fc57f09e90426087810919fd3c463488f11037604fc0a081b9029a1a1c24283db00f21dcc1c78e1118ca3f6c328448b8a8a122a85dc079081d411e00c800f01910ae60f182b8a01b311c2074fdb8056114462342b986ea0ae496b4621904e13ca11ac2350c41013e02783f09f97170411792e29f4716942074f7786da0d8c1714f2d841a086c6a74e2583ba389270bc39304ba385c130414d8d0e0532788c77106921a4269fc5490aa61202680c38f23492f662bf864484c7086c002414d9a020e4c0a68bd91e5a039c31e844909f64a0c131807523712f663b8814d1e5a) (ReplayFast.packedGroup 6 0x230c2bf83de87b3035401483db09090a268a5819e83eb0d0c703414d829a3cfc7a8821f1a8105360a68d7504363f720a6d00d0432358a012c7b70a1249d200fc0e30511005e2d583db002e16f41ec814d117a0094049844509fe149487d8cb30d4e07d400f838f263e47ba00fc8971192457400f8e110702234c47c86f3109a1cbc37183391141007e2d985bd0d92007c91089030b5616f435388f91b6a350a012c02907b200941ed935d050122f644b8f12916f26ac7084025804a0532433c243047a40021cacd5f043235c2012c017004a034443383950886047a433c89724dd0e5644b88c910ce0f6c1ec8445112e23240498394915700046228c3f096e313a44bc0290c8921be1be92d68d5b031423645b98842020a1eec0051e5a25fa074d0f725e100a607488c90052159c87d86ad0d0a4782014c8b7005243ec07488c910de1c642d585bd07b21a9c79490b720ee11748514029a1f603a4464886f0e32336432685b90b560f6c014801f0c924b6c94c83ab0af60f7406a91cd0a4605a41ef486f90de22aa1eec3db07ba465a437c86f0c9a22f442390c5262e2362437c65f21f51a4e7908f35042a34da074d0fb0cc6225c349864d265a4c2c66683db003e0f7401280e9090615fc4374ccd999a0e52104c3910411333644b8693265a4c2c2b7864d262e217c3ef858b029a13fc6665339868e3b02996c3952616193498b885b0e5e4cb424680830b12219c666852511863ca435986daa65b225c45b4dc19b82117c72a531f86da43ca7c4c1e71f114c2e87d8cb311b14c161c78ad0a5ef0e4493592989d870f8c83b489787ba0f6497b846b10ce3b0c4698897071a234c87d8cb311b21564326931710b2432479486f2a5ef43ec31e86231966193446c88d3112e157c1c688fda72e4c5a47cc8f911f94b8e14d867ea5b70e44934493d818a449a481c9030d6a1ae449e52d780020972104ccad04123b02963c71b247549fe000837d06d60972437c56f039a4c5c437914aa4df2324433c1cd10cd491e0c88e5aa4870e1c629524181e6455245ec8d317d622f27e9cf89204208347e94cb387b60f742c18cb295a30d0c568523585ee40e2919c69f2451407e19881fb1f513cbe19c935a9b6b407c10d8db49a873d0c79782151a8548a61c392c6a1d70e2c875927ca3f7024c0dd48f98d3e23e28fac2b506860eac18c48f98d4223e28f7c2e9035e0b8a8a5d14b0b1533361ed83d91999336687d8cd90b3142be28290aea39b23644618701114943ee2d985ab0c153fd687b8bea9807300c7fa50db8af213d26eecff71e72090c6ee4fc386de0f12656c3ad19593c4e1ca88c89e230e449054edf847a380a0a6c5b3029924ce01d8fc291fb24cc35188fc9d634d848cf4cd98d0e1912356c5670d5919162bd864499a315ec2ab4ccf9afa10646bf4cb5868a32d2666c093088932ee1c783ca9967197c2404ca7a1b63c42611c4bd07d5300e80884d71dbd1df66fb8005047a3ffa30dc1c913910c26184877c8517185c30d828a976f01b424449b3871a189c2af86f49327123438249258826490c99747758c2e4e043204749853643ea316c03b07d117862a485411365000600085e1245232ea06cc67123f5000606c8c23000207742ea9229196618b43a48cd108ba34fc37686eb0be21704492868719a91d260009229184633643448cd48c5b00049148c8701b2308c337867719b233422d0c1b10135128e035899281b300049148ccc80030fe469f80010baa46143438ce68003329c61187750dda1bac0ee8eb10baa17c42e080170d6e03648c2801706fa0dac337868704c2168422e8c9f0002300c0a48bb709462f322d0c0171926333c0a48c6f042a2f0c251c1132359036637686830c8100062e3806101fa128c16c87e30fc2000c394910b22f61d2400080d90b420a3c3164cd98dda4e62653cc2307f21bb42ea8cd9194e32fa66cccd91d630fe469f4cd9999e188c2ea86ed06fa1bac1b581dd0be2170400b81f504c217540ee86eb0dda17c42e0801703ee07d40a48c5f18460df464182151766044c70b4ccf87f2154c8e64cbb8be234fa653c6410d0634fa652c1cd12a5328e37586e90c020c3c3654c6380963ac25dbcc7b042a327a3bac4110eea318c1f98bb71946106c20b8cb699472eec2098bb2976f1dd42088c6307e648a45db8cb308423332631c4111e96308e2a9854108da1d2c23547758eea01a42a492290aa6120a3bac0412452104404d8c2307b216ac2d981f708220dac1bc8cbb23da1dd2611c4110082026c1b583791846333c8fa8e149847104402080992466008404d922906d60de40ee8cbb249606c461192ab1e2607c2611c0410822026c914855306fa02649198cbb036247bc1b980af01b648d466c92af194e308c2098c63194a084c6434c2386d60dcc1e28c5f1906328c61183bd05de297a653cc8b194e084c6335233808210441bc854f03ba00ac9198ccf8822010404c922906fa0dac65d8f5307e649fc3084cbb99764904667841319ad490620f8415199932ee6598cb7083232ea91ac37d06d607c40fb85db04c148ce8f7924b026147d68fa8775a49606c417245a383b61a3417b85a30eea07f2914c1dd0baa242290fc5eb07fd47e637586e90c021b228efc6eb0dd217fc27386c8a3b313ac36449098dda1bac1ed937a9207))) (q (q (ReplayFast.packedGroup 6 0x17022d9c37906d600042d94acb8ace165a564c15b02be240a364c6cf227e1b2200bc0171f992b1e00b8c5c9583005c8964ab9802e2ae255fc01726291a6600b8698930b005c64c4659802e1962489c017260510b600b842c9157005c62d48a1802e3282297c0170a5d212e00b92e08c67005c3194819802e4aaa407c017234d170600b85c08057005c015404b80963862405c03d1e4917869b78bea8a93158c5ec42cb90960c7410141dba1ee302a01bc03703b62b043128ac683b718ac3138b16806f2c6456486291651002e01b800b019a000463f8c37043a2eaa066c001019a2ebc10c8ba2819b000410d821f1875002e01b800106d60de40058d3705c5002e005803706e60dac1e285e1232a002c01b82cb06e60dac1e2897f0d1215042a9846b0d0e1524240800106fa0dac005897f0d12097434386e90e3e154c2fa806f2096148c45880cd03b6273c0e38abe85970dcc1b583c500020df437585490a9e0b0491282cb1016203c90d876f035a25fc6da8689233a097440c88a100de01a427e89130141228692582ca903300fc8d7480f86e60dac1e285e09017000463f8c37058e325a165c001059630ec62782c918110b2e60a82c7059630423fec5cf0bc9076e00081db186e2f7c1218c928f971f2c643476f80da492a2f4c5f721c9179634486428b670b8435443e7918628b20edc00103b616cc62441db847e08f45f74081807a026a01bc01700160004376837d0dd60dac01b81df0bee328c2e08611178247b42e185d30d0e09740408b7703b6020c2a0855308d60f9c65b8cbf0bca03342f4846117c917960008c3f04362eca1f3c0170a82154c23586eb0dda077c2e085c319460f9c66d8ce119c61a3466f8001000a07641e886150bca203c40c880b17d2086c0668bba87cf108420f876f19d20f9c5e1476f8002154c2a4845d0bd22e8c11f92ed022225da2f4c001019a289c11f85b384822f5a0edc001191630dc64a8c931906325c64d81d90076185422e83d10bca1a343fe9129265e308c2108c0f176e2eaa040c00b0c221a1c87440378016020487185f50aa615040ed882b178247b42358037191e322c6498c83192e117420f84b716d900de1be8373050e17d430785c300020dac12e85410aa620ac23585b300de22c406685e9006e00141068c66806f000401b8c4d041a31ca01bc001006e09ac10688ab189230fc22e8af6806f31bc62f8bdb083e00da2f4c001188a083463545b386fa0dcc14388a10b6617a43b78cd708422efa3b7c423083e2eea2f4c76f000230cc455826b15dd16ce00085b31899076e8ef82af0bea00041be836b10562f048f6860f04ba170c0ed8913189a30cc6248c51183630fc627826b0bd2185403183d10b45244e2a0855308d60de41b983230dd208346338c7918de317c11f845d15ae1ad456541db8a82154c235837906e60c8c0008c591916324c61b8c951936320c60f8c9703b617a430a845d00760f4417b868d168a1ff434f8fca9143317c10a8bb28f9731646458c93124a320a3b7c20d04362e9a05bc00118b230dc1088baa8103002c30886871a7d002e0008c550102335463e8c17001633242e680b719da10545fd87b922f61dbc63d806717e648542658b0319f91dbe658808119aa02dc6768c7d182e000462a800b1992173420a8bfb0f7245ec3b78bcd097220944c2877f185e22845b7476f80023154108831518f6328c67e40b7801602dc6598bcc816f32c4040800118aa06c464f820d18f62614296400b810232c40008c550a9215042a785d316ea002c05b85f718f608445e6876f03622f3a005c0170102335465885d316ea33f42f58c7d182e000462a86ed0dd615242a78ced09e613345868adb12261f2c2e091e50bee31ec1088067179a010c75e8c2f05ee002a586cced0102335420c8ce696071bac37485f30d9126162a4854f13092b6e5f9840118f601944128c2e930b209465184fc85d71a8c56d408198fa305c65e8cfd1962000462a855306d615241b986e906f217d48f68cf905d20b2c6668cc9097a2c7c58686d319da0abc30886b516060c8c03d913d25da0bac0408984999b005c60b800118aa33e4165837906d60ba437686eb0ba602dc2e08ced097623da65ec08323be33b44158cbc996332c40008ccd18a936d637583730dd20de418d83190be6476269bc6eb0ba21a9a66cc5a50d9131f60008c5518fa32c4666c219193d32f6664841f19cd31f600b800118aa1bb43758c7d179a084463d81df0bee17042e98cb3999216e46734c7d8aa615248b78488978f11cc12e478d802e0ec411582b50f1a43740df865126c600ac65e9374977b0ebc9a249ab919228b24bfc6e90e3909260f382489207005c05f8c7c91f345c468881771a3d11ce00b84730059236600991e688c723642318df708ba37ba231c46108c6416a46cd0931c06117c83348d38e0a2a4a464c1cf1445230e0e489b48c8b0d14763423787064382014c6b3046d005e01480170c8a232200bc585002e2ef245ec7eb0fb5229634f856307f9228626b8cfc912f12648a58c38906315f438445bd8a8215242cb45b3992a086c5e34017802e43ea0fac3ab03e916ae1a1913287bf15bc61c43db9c624e8480e43d9875a20c200bc897119232cc2b88017072222f470883db07b22364452819f10be1d945b9870b029e) (ReplayFast.packedGroup 6 0x159445941e384de228c19688cf072e16b42df82e30d4e077c0f181dd11721a7c91482a10592224c0d591fe85c709bc1dc834a84df233c2d681df03c216fc0ee826f117e058c1cd82f10d52227419b870905c648a4150829705520aac5e682c91126226443188cb07620a1414381130d0a097a178c1df068a4abc1b18c6484df233c1c385ad0b7e0e6c1378325068a1aa444e8709039e231417886f32452211c15590c5179a232c96e871311a90bc646782e38ac622e2137c39b119e16b40ef85bf03ba09bc354889d066e1c247d38f5511720cdc10690ea84df233c2d685bf03ba22e4353856309562fac34f850505ce213409992e684db14842cc416984de09b47c841098ade1bfa05bc2e3021202dc1d683ab075e0d8c2da801d004e16fc365855511d223cc14782f102d20d2463242f183be0bc41a487fd111d15562df80b7075e0eac2da86cb05c604241d6801d004e15541a481690bca077c0ee86b510f621f40a88ecb041a3b5a43dc1df051e07ec43d81511dad179635a85e48ffb07ec0a88ece8bcb077c7cc8ee103f6054443e45558b7e02dc1d783ab0b6a1b2c17185550bc90bc63fe888105e23b62440c2f715de3e323fecfe115de3b822f2c6b506623f822aac0b70b7e0ebc1d585b50d960b8c0ef81dd0d6a0cc47d4820d1ead0b8e08480b707560b8c47042e983be07747a3917f1fc50b8e1d583ad11da0a3c1d7890706c616d40ef801d0b7e078c0ee86cb11021ff417182e90bca0f041a493072046122436986b30aaa404c290890091030eac2df83af0b6a1b2c2d681df03ba3c7c7a28f4707823cd430782170dae34d42218f3c90d71a0c7a047fd875616fc1d785b50d960eb4476828f120e077c00e802703ba1ff4108820f10d64c1c7f1902306921acc8f68169120210ec22184f890d70eac1d688ed0b6a16b40ef83c11ab2182c906860f08861c647ec8b230b1224123fec5bf075e0eac2da86cb0b5a077c7cd8f9907823e34307821d0dae351c2218f928bcb0d8c0f181dd05c60f048104109816e0eb41d585ad0b7e077408486a90bca238447a88ed0f970a3c0f38f428bcb02dc1d683af0f9623fc2f288e88f9716b42df86a9016e0ebc1d585b50d9604241d681dd0f96236c47581e70d6a3e1a3e5c5ad0b7e1aa40ef81fb0d6a3f422f2c8f303be077414781fb03ce3c7a2aac905039222020a1c64d07b609b41358e2a8193193434540b78b5a16fc064836b016e1aa40a183cb021216ec0ee8c4f192e08fc3fe8cf08287077405b85ad0b7e032435488df189e325c0ef820d18ed02de064836b078a0d241a180c902861ba4447890711d216d42d6860b03be078400e8027016e0a3c47982870d0e05a40a88c2e828716fc37485b50d9616b430581df03ba02dc0a18c7b041a31520a1c5bb0b5a077c0f081dd0d0e17941438143189a30cc628826b0d6a23b20a1c1df041a31e463786b5047e238205bc5b50b5a183c2dd81df03ba30dc05b8c9f001210ec2f287ca819316b42df8143177e224c064838f07861aa42da85ad0c1e0024221886b113903260a180c903c2078c1bf86230aaa00740168543002a008c068846b0b6a00225e6c1df03ba3f4a5dfc893078a0e3c2df9225177d2f2619c8f34977f22740f381dd06721c247aa487f90fe090c1208f4290ff375c11f8de4828707840f1814306fe07740ef8b8082870e3c2df922503ba077c08482c88193075487780c902850b266a18bbf1f2e08446b34143871e16b42df86a9113a224c38481df03ba079c6a140c983aa43bc064838f0b6a16b42df814307861aa4307800908860b24449886b83ba22e40f390ba85930e3c44e4143828621ac19c82c88c873d447ee823d1bd5050e0a182c9879a16ec2d681df03ba17947a88fa5041a3f720a1c3cd0b7616d42d685bf0bca48940a180930c1d050e00a802703ba050c164864311390b260ee818d10fe0b141648f8291ef1a4c6ac82111f19190e7458eaf058e39a2064c015004603ac0648bcf179a005401180eb019246a42dd85ad0c8616ec2da85ad0b7e2f240ef81e111ed2f3e00a802301d603242dd85ad179e190c341811103be04146ec81e1050e37ec1358898979f04140888df8979b378c083900080bb07840f183911c4a01741bf4bbf843608346aa4bbb831a34324cfc99f031e06640cd8d10933f267c6b9818d1a2d267e0cb818b1d1125f64be899f02fe062c72d499f92fa345c0bb8d2692fb063c0cc81831a1924be0cb817f1dd523ee2b39286916746fc45948e7914e072c43141098e12042447d47098d421c2246fc8df0d42239a47bc683050d1c26351892e82131a7c47b41018d821c22078c6610e2103b607680f10212341c0808dbe92f702cc519497792ee4114369904892ef1b5436b90a690df267c4bb897b0c4a25f2297c99507b10df6000837d10de096c342852e976f006400780ca976715fc20286aa975f055c19486b9074243625d5c6e50ac61e925d3c51307c615842644ba3870630325b7c29123012db62b08b2988ae1fe258cc66b23792c5e36086bd0b812c362028cfe960715f438b83af0e192bde3358c9c8e13160438446658d420cdc66142578cce19942e0425184a2095c1bf4aef85e60bbc7cc42f19dc20bc47674adb8122022c0154ad7a17e478a00bc0a5008a005a316c5cd097218b22fdc6170bf6)) (q (ReplayFast.packedGroup 6 0x246249ac935098e24742898abe959b13fc564c8bb11062342563c82d1efd2afe49a8883128127ce1f883ef001e3e8a4c9c92d110624fa04bc04300de025a45ec3d107ae0f542b0850308ca22f425f490d898e020a3d5c4550f55241e19e86e28f5723444818387098e0f441ea88af116a314c312848f0f552406290889b8e3a1662448c3d707a61acc96e85732679222e15a834515e5219629e8b0c8f4b1a7c8c5456b8e324a62263c88b098e2342264c40524ae49ea263c56b098e15dc46b44c789921e9426388ba8f4b063c29a456b8df213240e388fe89931324483856b0b321c64454456b91a2241c26491bf0ad5131e37283d107ae0f542b1869f098d15ae2bd88650ad6224437284c907ae0f542c985590ff21e9445a884710b222a4480838b113e233443b88d724f230e444d49019326314c49648918992166437c88fe8ad713242cc856b0aea164c29e853f121a13242b585930a7e14f42ba85770b32224449d840523c649ec3da84f501c6058c8da48658992457c2cc855912022192486c71712122432432c6e507a20f5c1ea87f90fb222d443288cd092e4ada483c4c9120e16624c9c6e507ae0f542b189858ff2476a489c6e507ae0f543fc87a5108e21648c986d31815241e4688913120e13248af85590a7e0ee438e89850d0e49ea4c2c6e507ae0f54495893b17d615dc9644913920e13248af853f0a7a2424460490b8126047a484d27b0e06478a483c4c922be156437283d707aa15d43fc884723261a7c45d49058126045a481c565116924062bb88ff915223d638b88d6911b243449587170a6615dc49d488b89921662441c3d107ae1a7c2b1918b17d514d629988ba89b71c5c2cc44c989fe148429384db099114ce2b1853489b714842998727110613fc2ba84db038e441442d888b0ab22234485921717e224d2446c3d707aa2eac468488b8aea20b437288d0910713fc1e883d7125624e429cc69f0ac612fa299c52109fe1fc429c853309b6230229cc5210a7215d446045398fe213fc26d892b127214d61e883d707aa1b9434f92530a71136e1eb83d302a6136a264c3d707a60f5444588870aea13243f884d90d621acc4488b03110622343728beb0ac64b22264c3d707aa2eac44644c5898a14d4264462f8b0618ba465c24f05ad20b61ea83d70f4919fe33f882d262d22ae03a881690cf2b3443348a19326020a20ac067082a48549078bdc828b01149c4814490eb0e14630484b8abe49c40cf4819842a086c79847b9842635323c6c57b0e9d04ae0898dbc8013002409546998012232a00bc009002d19660048ada8c67002456445fb801217ea12bc00904ad18b60048b168b8300243c645bf8012240a2ddc009158d16d600489088b5b002455f442d80121a621edc0090cb1050e004814285d3002421641df801222aa0eec009114104e6004884a816f0024319409d8012206204ac0090b8100ae0158009801221d202ec72f0a71002600485b5016e0e442df40238436355a00ec2151a8900562cc91e108721eea004c875016e0e447128239013a077c00a801d03ba008c1749307001206ac04a85bb0226017434183da804f084c10c8d3280133a0c0ef81dd260e0ba47cd8f470b6a16b400e80270c1e0024208844308763fc48098ffd0c5a019c2f787b922f604e420092151dc6132c81181a5247d07861d390d6813b07840ee809d016d1abe19c86ae91e70e34978862b24e523c62af927524f923be19e923291db0e4c89f48eba4c22fc2474c52722bd239e19c8f5491c30cdc9144621932a188246fc6b325ba143458e48db83d62b023a9c2bb265104ae01f8753005604ac27b48d58abe1a8441d87b6919f0d1c36648cb837a206432848c59c2a0fd243ece8902f235ca433c8671bbd13862b984e08b670ec443e42518dd616ca000c00104a1012e000804a917f00e461143e5883e0f9245cc0011e751d5600087549167000470c44a3807e128a1e3c391078d03c61da80f08b570eac2d5476f88861dba453c5cd223d228e2bb8b72913b000471342798baa09e2225c637089522660008c4e9127000461b42478712091a447c3b1272522061cf8c6c90fb4d1c4c24873876a4aca027c5d9009d1bc61c486f090d30a9c60c469987661a622aac00125290df62e78c8c85af000416b41e3839a434a0a1c3b31225008e011889303be07840f1837d06c60e44954814286fb21d402ec015004e226491d83ad06fa01720f1c0231126078c2dd88e70aaa23c4156886883c7077c0f083630722050c14280e311cd050e0f188ee819703148bb4023912621d41c88e2510e61a240ee81e10722389412d88730c7a008c1e583ab1146077c0ee81fb1e661a0c10d81430226355a011c0150046032a439c3910b760a6414d88728287050c72582691f9d21ee1da837e8b7716ec2d681e103ba096c5e88e2490eb078c45348638a4e1662349c693041a086c6a4405d875a01723fec40515ad1c26290915e8de706940d884f68d53101404d45e593e64c5a1b0c33d06c116fe5e08e248aab0e440ef83d91c9e3892178c48f0105078e0f181c710e909be2be8af483c709bc4518397119e16b40ef85bf03ba0cb40f188b90d4e158c34f8fa71eaa083491441e3919e09bc451832d03c622fc35c88b905c7158c34f85051985078e0f181cf1189078e467852303c6) (q (ReplayFast.packedGroup 6 0xdfa2a9c55324f6002a499c52516190b0e87c82c28203199c080493196622cbc1f18b2c925b15fc7a6865f09ce1d3a495c3db08161d3a494d1e901a5013e1f785dd009d249e202917481e3160407849238ab629d248fcf4b04bd03de8048e3101ee35aa48ec38712d9246e36a90a4923306f499d4915978a2592489c4450ba60fda43dc6e9045621ea486cd711f4208547ec49038cbe46e20b3c16702ca00aa47fcb6316161a7c58348f58a7a283a474c5110a362532466c2b5064518de31f86370129130e34f84c2917709ec67f489f84f613f2322c1630c8914d60b0889e82df07342c28921230608e446683af1e2216044b5816f12b649e41a488bb12b2257429a896c82df07344b681cd067205bc3db86a1109a1cbc371851112c923360e68585230624844b788cd24f24ce44ad88e192ba212c4b648cd839a25b40e68959119a25ba46bc6b5110123362c2918312420e44708895d033e1ad442c885b21921e64466835711a30cc457448cda4ce2592463c1fb05f1230699c87d88a6b0cc40fd8535117b4ac41028bbc91771b140b181f4916b19343588bbc915f04e493f48a9a5122f0244fc15d005522560e4895091230ce487a488d8d46067c35a832924bd221e19c9116910715bc93e88f1108e13fc28790c50852020a43bc25b04be173c867402380463cca424c9b1267e2832416d33325dd20566fe8ded097a370a3fcc5130dff1a8c371401b8036103a34ac695025e12ca24dc49b12ce1bfc1518a2a8fb72d9c35a8b328dff1bfc24d8967102a1f6c1d6856b0ff11f6e24d87db12cd204e5ca86b516991fe61568aa68fb70a6452047d984561fe2189c3130d2e4d2a24dc49b15511b2603581728cff4304764467d8a4e4ae224dc6ff078e20544b3867d0d92126c553826f0e32245c1a388cf0fda408a24dc56709822aac4748a851536126c2b1869f0cfe4a6c32686270f1a28ac41a83d88d93259c1e386ff102a19f41d68a910fb22a9c38c92990d911f6693c8c5714a919f637f83c7102a259c33e87db14822aac2b3930f11d21c64542882d154d19f637f83c7102a259c33e8a4115562a4406b88130fb2149c5538a850e324e7a416c64f093619fa409c7d90f462a9a33ec3af22a619345208a9101ae19f44098aa70ad628aa40aca770396259a406c32d17ed1bfe37f8aa48ff71a8434f8b1a8d93259c06786c91bd11eb638a87ac8ff319ac43983d8876b0ed492047ed901a2aaa3b6c3390dc51b2654880b31455194e33183090d1518d6329876d0c69168e098802a82f305e42d1463582f21fea1e3c6c913890ba63318bfd086e1e32063c0c705d10c161d6839104560c1476043098c4607542e78391078e08ac8de83d90c6a17dc65480950dd60c223edc717261d1f66327867d8c4a125c14f88150cfa0d641aa90d08f570ecc38991548d9307144b3461f8c3e1b2237fc1cd12cd14e621c84848a6b4a2430585cf0ba2174c2ea8fa51f4e3e7479086250d421a7c49945338d422382281c2a121d5137e06a8cac8993144434f84c786623ac2262d26721ee067a195c1fb06560a5c7c644c18e2e446a233c69f1d8511961d986c507a50f5e1d986bf0e2103c636280f087a7160c1eb417987a605e446343d387a6144445d44298dfa1bfc358864d0991109e0a788a287af1c34388865f0e410f56978829113d50f4e4688179118e15c429a43d183f60bfa183c135098905e621388c108ce235c41685330a062c0c35883071176131c1e883d707a60f5445788d10ac64c3c99588b5119a189423288bd0fb21f6c35287ef0fa21fac44f84df08521304424817910ed140e56b88ba88cf0c1c98788d1116a14e428183070a6620b41e883d50fda1f6423284670c4618ac058889507221d8670592988a730c1c45d85610ac6220a281c42711810c1e21388c10a7222ec26388af11a2140c2b183068a7323d441645339176109c26385330ac61d8429c89388ec320b42998559242e22ec2b189408a671eac29988ff1176109c3d584c70ec2245449c851311191d8645d8505060d14ce21384c70b3213fc29989150ec20c1c48e4761884e131c29989150b3213fc4168b030ec2246a299d1e1084e23042cc84ff060e159c3fc859909fe20b42998929124e2c0c3b0c6e50d621d82299c5670ff2166427f848f1176221c2998940910f20b4581932b0d6224fc37287618aea1d823fcc82d084e24ec491848f265624da299c5750a651fb61eb83d50dce15cc3fc476187ae0f4c563453992360ea444843078dce0f5c1e983d50ae61acc1834427905a15e43d584270ec214e43f387eb218a213445a88bb15961c6447f88d1119a158c34f86ef0ce24c5a3b0c82d084e1d8427f84c7117622bc2478886884f14e43f687d30ec213fc26383d107a6109c45745398ec213fc45d88d107a20f5c29c4887919a4cac46b88d10aee14ca416c7ab11511d863d588a90ec2136c46b4761a37e221c3738577105a21643b083a90aee15e48af853d0dfa4c5c358864d09ee2bc47b7488792062342441d30f124d131635184c48f571eac4438927110e1eac486891f0a26220a443cac909fe46fa3d5c7ab110e24b426389191325221e4438acd25752246285889092231a948c54887926a2b2456b84c71222142c495851d110e15dc94289310ab2244a56bc4c7157f144c04149198a26) (ReplayFast.packedGroup 6 0x27044e589cd0e2e166429687170b32446c60c89c30d3e26dc2b289c9136a26041254c198c8e27244c0909f08be10f483944c38956130a60bce011ed641924c2c4ab130905c60b889bc81d303a496e417182e22e924e7c56525e21edc4e745e1873a178260ac4ff22bd25d63f991190f75234604e8975023d05c64e3817111a226dc5fd89cd073a272c4e18beb108e431496e8bab138923464e589c317d6214c3998387052e23425fdc71324724aec32f8f4d0fe646e40708828960318ac9788b01109d05c64e3817117f62e92608cbf10d66142c607c85b181b1cbc36d4bfb93922fec4de4c098e12148429e853f1212166222bc5750a0a12ac22b4bfb939627045fd871d070e314c42390c50c4a15948f0853f070e0e6c4e692dd11fa4c744e2864d136e038c6234bfb870e314c4298733077626dc19e8bf69737020c24792e2959b123c33c4171938227244de89cb0aca2b344298733073605c44da48d1867a4602430d31d07060cdc4304661866207ec1e888d10382387a180c3ab0e2a19845cd8300950b3fd496148d790ba1e2c42d879911ad2186542886097e722ac243469ba3c21a6c1ed488584b6047c08d854f25a60104034914d18c600ac2908884802b046c5b7811d17c2004400a809a97df1acc4e246c38d1622248dc46bf8a4210a232bc57d0e260ecc602870f0d7e1b0c32b894d01290b462f982d097d3077c3884be58a42459a5efc5f508892f7635083391fbd2f6e4a180b313692f6614d888097af4324377869f1385082610491bc93ff432493389fe97a31ae446a4bbd94a204d4547473f808a1cfa122c28f04892e6e91d83cd06ce0c3c14347a7908e4b3442645b38cc616ca22bc4570f4d0cbe1cf832e88b729f422d8a74911f0ecc92041ff872208ac142888f03fe1a62317c3b30c5d187e2fc861e918f0dd41b382e4865f0cbc4634b2d8c9a1fca586c0e117ad27e641180f10e41254e0f382a50c4e3cfa474cb2d11072ef40e685710392220c0b78b0d0f2a254c47487fe9107220c0e48bd9177a27e42b8858513962f441f387ff0a322e6c0414bd99002220c5de81c9139627242c2871b24764a4c1c783e7186226e25decbbd0d212f5e044811c93f3220c2468493173627e25e8c3bb110509261518248979f25740598a20979b038c75d4bc581c64c825dfc0db01be00aa064c62301912e6e3358b9a977b220c5d5c0e30cc6047408d8b9b162a0202340c4930d012e6e0719138972b038c33193208d0318a415286808f5b16043d64b7389261ffa5b7c11b023a00f40684b33875a08ac588488391062cb60e489c09107220c8bc424b84520a5412548839002220c0e48b2c966318944278b2f8e620a6c3404b2d965a4cac2c2861b1396124c3128b2f07ce0a5486589b2965f272c31289bb075e160492a88bd053607ec454c8a91f292cb699586310c9a157430d89cb0926189485a89b907160a6c8664979873e25e2591c38d09892c6e14a81e092f307ec4bc48838392220c4e048958b0a470444a4883910645e258bc50f11e12c360e68944961715fc202927b227246e45854883961a0724441858507ce27344dd89cb187a270a441cb0d100216141f390b50ad2272c4dc89c325e218ac42381d50ebe43144e6856f074e15fc441848d01064c5c605864d0d62154c93d8b0b22712c360e48b0d0ae2272c4e189cd099226ea586c1c910020e442c283ab216a0f14192856902de15c41d289cb138626e44e6851111e249f446a848d108e1ac42bf80830ebe431498b864d0aa62c5493d91390d322c2e2a680d52386227a583c48d0a32162a57ac62924c92bc619783d0815702ac85e8c6893271a7c514426b8c7632120b4c99302d238bc1358e2895df17f467a49818c4a18a44ec4667875e1b1431889810686381c3338cf495b725640598a1c92f725ec4b74993a0063f041348e3e907b146c28c883c8f2b124c24a89508c131a1c30443098d120c220bcc0390f29018e03181788bf748042fd46538e32194a183c517060d10d621a9108812f10d404b412b80d204aa45fc5cb117d1ff6760822b075a19441c889928bdb099c71641798bda05e23a4c3a70e9117061c985c08bb744e42ed85f90ff92b5e34f8a74959b18949ce4ac99ee629f2563c38516dd0f561c383d4950b1ccc5fb44538236047c070809a851315bc144423588a608d22fdd1cf0bf526c60ea89b10ca1283e8098fc9041a3e02506c4f302c647f24f5c2030afe11d43a8830d09f9176e2028e65080a15fc89c8753217e176a07ec40501f922be37588ae92731a2c24285cf080a102c3074933927213e2336c5351265185e30b85f10d0619b207ec525127503de72280f7021e03f468549878722261a163c2c722c126c63118b9a93270b5c12d49818d8a16aa4a6c5cf26d9250629d9204927f0dd4098880e8c631604318493b888a174c8c247d782921f5a309c5a90c2524e625686ca926f291c3db8a348ea710143dd416582ca1d4a486d37304c118764868981043e18723dcc7b91ab924d67ff8fe70846357a410c38b14b119061158391254244022a8c5a51ef10afe2a882be8a5f11fc2974609a39e1822145c3ad04560e44880854f051619023acc55f0aba2812102c65d0271080e41093232562080c10287588c3b084c6a745db8c3a19b22a7c2610bb6096a15fc54f057e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26ca217c08d0ca9042600b81b881e7073c0178a7680fb01f44fd402f839e15c40848b2f0b0a29d4288842f14fe29f401780f3135500be382858523061ffc01788a0885f29d428887050b0a460c5af857111d200bc45080830b160a241f1880914be1f4c1a2899b20ca03d403f842e805f23a40ba84110a4a024c20280f5211223246d5805b027a4634017410182c6176a079c0f30cbe3d34080868b0d7a04e2464c525012638148b38607190104260e7810914ed1bf6114828f2621042660b83a50ae22cbc2c281cf0ee637542bf892314fa307c53a89ef11921a7c1c69173108e43144968a7f098a042437e8a5f0c9a1ac40b183451835307e062890b0195306e3a78475063d24b60798f4d125a196c8584c19811a00aa597cc170ee6073c53d8a7716d216142b88a7d0abe306446984930c4a162c59788089833200407e861097eb031412f448381ba120a4f7c4ff13de2bfc5ea840501262ecc22280e101ba2fd207ec09301fa4b5260bcbd714693036062890a980f1c544d6450f8a1e2f625fac3ed00552f9e15a88d697af45e45238bd7071e384451b90f3075e2924961885b0e5e0cc451f8bdb8a221a7c9864bd98abe26cc24c927497af073c51c4b9b839a25625c9d14b17e12c6e327822916352e2e35c833125b20f423edc6b30fb5263635c898c96d3144453a4b5586664c32501c6b916a90b8e19682e28197031431e8be70195146e28d91c8893b1aac2df921d120a4462171c6b905c5125624e849514052bee01e91d6918b1aec60387f517e91b7e062863d118a032a26ec6a10dbe20dc41c87ef219213723cfcbaf0f3e4e522d1c08d0356168a577d0a91e8d1d8e0ab87630e152b360ad937e822f1a9c08b4a0b8026003c0b94a059aea062c7454a0188ea1f5c24249ff811e022401549fb83fe00aa165c2cb063127b64f682ab052e2bea4f6caeb05362da2424c175109121760dc82df036913f62bf853509f901f65ea807d010e02723c5c85d0f16216c3cc8bd880fb02f45ea8535040601f404e41d1a30e0a6c0e849eb90ba1e2c42d879907420a3c33049e58cc6007a4edc0db167d274648c85be939f1a8c35449818be62f024a8cbed0c21251e4ef8bf90229250e19c88848f1f1e3c0cb81811a551e3e6bb817f1ddd16ae1a182b5128e182c43885f30b551bfe28b86fe878f0f1c45142fb84520a540f080d50f1e0bea493c50d0d51235e61381b2910b42a479a473586ae1cd2424c50d10911916358864490eb15dc5c9482f8b06038c417408588220212417c66b24390c8e9278322902321e48a7870a8e03024c80b46a98d66497c90946a781c200aa227c6b90662055c43c910307a108be117844e8cab021c015407d81c201f22edc525124d169e1d991331c0e2bbc388454b866e21d2233c33717ed0f1e8a4822d827e050401541ff845a4b4a0b8c525269901b637184d10db900564e38171002a27040ff806d0e32270c3d189cb0a42020c1f1869f128612448518c1720ca192c0278bda80db27044e1856100da272c34f86250dde213c39892fb128507fe0ff89c0840b15cc35992e9220e499a0ffc2050f4613fc4e581ff078e273c2b5891707560c942b985a6840b08144e0442787522292145c6a1071623aa125c15713750816036849b049608148f08559093627344e189cb16061a7c31286b10dde213439792eb064a0f32102c49b00da0814125c9c30ac2141435989cb0c4a1a7c3778c0d1099081638b89cc83a3193c46b406d83a2254200ac171138e01b400a81ff0e321664290808313821c642cc85211c36081438c85990a4215e42cb856b06de0eac12592930a7a0f341a789eb13860f8c2338ff11f6a0b741068f6084974a4c1c883cd13ba282c4f683e30d6a07ec29e89eb0d863ecc3418cf704b9081638c85790b2e15642cc85211c36272c18186c30c9a19748f6846713a618ac47e40158496271c0b8806d0df2081400a89c0840b1c642cc852d161a478429e83cd072215ac1b6836f075622140b686cd013a04c40a382df05b6337412e82050d85005638c91e1079a0c942cc84ff05164c1436180150c9a03542bb84271422281c2a589e8884f273c38089ec851726044e5424b82e201b40ffd32b139901b64e489c1049607fc0b889c70caa01b4145862513ba4c74327885d10be1cc43b28b9b0df215e429084050e12176c29e80d5084e13d2145c28b136e159498e8bd710b10a2e37c857913ba282c98e864f10ba1cc456689fb0a42101414587090cd21a8c29e920113ca13cc85a882e8cd310148dc87088cab092c4e381ff0af21954071811b023a00f45b78be101521aa4241465593960c0c6298847218a4c744db4303871a26d2125c1ff02e2092c4e3428b880a1c248dc91cf24021dd4353829b2029092e4e68717104649a440883cc83ff05c412589d1138201b432a89c880db0eb476080e3237a0a2c656811d0cd2030405e806d1ba6488401590b503fe0c0c0a38b8a8cab27fc4e589db0c4a1be432a8bef001927fe37c877513b7272c37c89c513b642d40b686cd1376055c35d8f091e2e19d477049db8aee15944ff93a713b61a8447549ff871626e21d3c3a701d127461258c1914022744502838d17e227fc42c4c199396092c4e289cf875203a44da4981875227149b789ce849705c44e3824b25b62732125c9c702e2) (ReplayFast.packedGroup 6 0x193e080888f093a193c5538c311551193e080888f093a192c2c3864f068e1a8c447833903ce42a47aa464f94da30c4535449d8ae233ac52d8a5114a629541c692670d3e143c423884d11d6024c3af87ef0fd6297443c84c3149604cc1a3882f0b0606cc60b814f02be056c1d281c301aa127217dc64f05f51e0e06a86b1159a195229bc84d0f260dda287ca5314b2143c527452b94ba294c52a88c5149512d619c81e7054614aa234c33911a908ee29b92f1109e1f744268793108e18ac1c686e507420ca415992c525fe1e8425a823b08d11626350864b216d161e35183290f3d11963518b8886ef0e240f392fe866b119438f424792224bc2122c2a1066907861d483a515d904063b981011426073c2c38a730aba15c44478a4d14460e244d58a7d15921b943508847109a21443f580e314720e9411487a10566297c8cd89d5004a115c53a4101839e29fc0e78a231356038c51c82290ae2223c526838906ee297c1d486e70b0e29cc06a81e7051e0ce40f0864d13de1624450810113aa4b743548859048e1e0c230824493df223c0e78a4d1446079c8548004939f273c53a462fa4fa29d22c3c1cf1356284c2c38a2301c628e4114888f149a0e244f7828f0672162453e86e511aa2b44358862f14bd161e0e78a23111e29342c289ef135e079c2c38589067229f438f87b70d423e0486489fc95a30acc19392a29427073c4d580e31472288c53d8295111e2934447858503ce1c845774a1196d2162a4d5c9ab0ee5281e0f38a5c93f7146454649ab940e223c4f48585135627ec4f789af03ce162470e811d0caa02840ae91f0940f223c4f4858513562fb445081e7128e00124fdc1cf111e27a453a86a3067227ec4fec4ff10721b8a4fdd0c924fa29f24f7c9e90b0a26ac4d78c2a93d71ccc11b49e9839e29324eac1cf14ed26ce7849097099e420a4cdc9fd0f3925c61cc839d149122de1a388b692671424499494b8d661ae4537493386522f42496caab156e29bc35283290d72199a491c1571715223e675817891032bd454b483b8b120f7237aca0b17c2448c0684645828202440dd45db815e22020cfc331251d05e60e785db033e16144d58645058205e45eb80f30cf729d4227888f14bd05e62ed8179033d199e41d91728c8b073c53e82c10b0a1c8453d86271366213c39882a50cf619340bc90df17ae03cc1d984c914bd176e0cf82c1071e191412581c90b0a272c34883e724761c5430d82a50bb6124c41789c08c8b199c0cf43b5815e195406f85bf25be00aa0cfc19f039e29fc2c289ab14fa0e34160871f076a03cc56b88ea876b16144d581cf14fa0e346ea83b510b2432437a89b30c464dac53d43b5a5862fc46058a5f0c8a29da0cfc38f058216140cf824b0d2248ec85a8b950e35067e1c7858506920ed45eb8923079a43cc708836d033e0b045eb80f3074a03d4613844f026629bc4528a6c92470b042c283b501e62f5c1c7871b213a248c0cfca291546067c532492392460e9422788e526de29ba491ca33118a28821dac349076a0f32462c157118923f60ab8a5e91cb29b44d98a6a8c03038c30048c988924bb2214c3a90851220e2888a288c0319ac3f9444d8d3e29921dacd010e3d08c64ca8601244105e62c283b517fd036e81884d7208102fe45f911302f102be11880db089a02fc057488193fe047408f80df0b7d180630084f8907f038c5d947959e0a135c83d44958f2a12544a5478ba0d6135c77b46e188861842134c93309e9094e115839311c9092e0798c17099607243708801139a14245f886b310b6217c88287650f1642d40b686cd1376092c38584e11e3a3b8406a826907f203d424282531dad1e2e400838f0b0a272438d8ad1139a193c5f886b30f1626ea119c15704651b86400838f2416200485a81c9139226ec4e584c98abe0a6c284856d0d720cc43708837107220fc3c3879721921f7c4408ae90b1619c41ab86f484e7491c69340f3982e03cc03e84c904e63c4485a86cd0fa60d241e687ed14ce03d4638901e84e709cc99890b514562aac0cf8a6684e70e3c90590b504e51f4e0e489c484e7072413989d5142227a45918a06899301f40798c17039227148798aa7075e2aac1ef90f3075e2aac32790b514ce1fb43c542738392284a0fac67b22da1b6a03ec0f3071e305c139845511060d243e9933103ea4e947ae83c506e20dcc03e83a50ae2232449188fd1452132451048fd8ae215741c692f10c56211c47e875f218a193460586b11616020c5938970924728c40cf8a6c919328cc53780f518e20a3c94041f588aa220c99881cd03e91f4e22a8883069216143e99296833f067c35a89ea8fa71154333888280fb2f5407a808d010e01f2139c0f3182e09cc5ea87d32662232454c93a51eba43cc531836f25861ad40e6896301ea0234043802b25a627ac04e8a26919307345ea88c9274a195407a80e101ba3062464d33103eb05bc4b7895712da0e344b281f5098a25720fac38f0756058c84e8cb503ea474c07a47d38cce0d242c292968e5b12640414667875e43ca32ac11d0236021c2df427381e6305c0e48273139a42d44e589bb2586216c39789c306622f6a139c38f2416072430d829b1396157c1d285711386146c34f86671376340c0fd8837107220fc3c390c90fbe499c377858b06b219c413945db8e5a)) (q (ReplayFast.packedGroup 6 0x3f4249857104060ebc92a90f314b6292c312829b099207ec52a88bd0b0222a2101c71b079a0d2452d8625040503f60b88c17020200bc2c280fd075e43cc5288253818a242c30840fd99820e4438d80fd079a0f2c062834906de047c9bc826084071d2452e4171820200bc66083910b0a1f649634117895e19b207eca6303a22a6203ec1ff022d00be0e780fd1472080c2b8807d0e0a29ec249802f0aba094c53b8b690b1605c440486310e62193497141718406073c52f832900fa1c1453d80fd1472094c53b82c1092605c2129c57109261574284858b100e1cbc12943c792162c3404e425396c61db211dc5710a12266c5d74203839e01f43828a7b092603f422d8b2e82e30d2c10181fb1f4103f61e3802f80fa1c142ae81cf14f615c453f8493005e03f451c83df10be1f7c50840fd892615740718bed15fe162c40290c901f900be0e7807d0e0a29ec11d8a77020207fc526802f04a6038c29a81710c2108ee53f84930aba04da07ed38514f901f62d781cf14ea29ec2b8807d24fa1a94426872f047629c407e8b610ed908ee24c8b1680fb04040e78a7b047629d40ff862f018a16145268b2f00fa0e4c3908501093229c448280d501c220441168a5f056a0d142ef81428a03140408080c50b0a426448585288c5f08ec1e3c3bb020108ee08085af0abe03143ea81cf147229ec53f83df10b24324317810114fe29ec06287d5147229345978a7507be217c3b2810103fe23142808a5f04760d14049890501aa03841e340298a0a00a23acc3a10ec51cb637c87da8dff0cec37f45ab871e16aa261c563098502ee8fc80ba88d311a45564495892a005237ec39f0df9119e2b988ac87070e0c23343098d060c22354c83d13ed07861cd81e084a70304129468183921d6203ec4cb00f919e607093268c9f15c443a45ed8eb20052125c2c1049503ce16080f283ff02f40ff43138afe227a004d24b001102ee1ba831281730bb42f640038176000c05c45af839e29f22b6c56d0049161e24981368ab7219c00245118cb24354015450f92ee0032166c519059912d60f382a5179110a6071894685a7079c1528f3c82030404514810105a604044418a310d46221c93e42d3911e287a123c247234904de2b88509172504060e6813712ca073428784b50a4a223c3258587026e040426282d30d4a49f442390c50ae214448588715085225ba25ac137093614042b685870ab6131429b86a524fa23c4426884f020e1e4c3c284b48ab7156c080888f05a61314145932b12dd161e09b888f05a611a461884c48a6f223c169450f8a22073409b850f0202223c4ad896d167a211c99590c512de23841d492dd18160eac4b386b102c622da287c96112d625b42b88bd889b32f3c53144c5839a25b2234c1cd12d50ed61da8b57048226821dacf7b1dbe402a169c1cd12b504de080813709fe223c169809317da047c1da834726d2277c41d4109821206ea1dac093021247ea1c4c09317da047c05280d1008a01240da916714150b4e5938136848f0d9c123413785a604049958136859b126436d88b50cf104de1c4810105a604dc44783b5167a21343c986a1071a079c19c8c3106ee0b3453582b1068e2bca1daca530ae20e34933884f0e622964287868101fa29421c4c10105a64cac169813702020e241a38af306ca38421c4c137111e192c52d83890a4a0ed43238469093b1a8c55044699102429a1dac137111e296c07e838999d60ed44028389219223921c4caa10d460e221dac5710b161cb455943898f220dda169c101026e0b4c1a38163075638441b2831d0d620e242348ab718160ce458e438982020b4c1d5813702c60d1c708838106ca0c74358888f05b3296c0edca5314ba076c93342d399d6223c32581370ae2131424e82d30d422cf442388510ebe43143ef858b05b2298c537862b091a0ea4605931703ce075404186b10c9a226458542d9967a21343c986a106ed0b4e262849d111e192c09b89af05a61a843e582d885a70ed40ae86a1167a21343c9838903ce0ce416982cd02660ac499444c5911e296c1c68a5314ba1314525449d956e2a844468a6c85b3292451b888d147d091e07191dc847715bc44b8082826f040416c932b111e040416c81370c9e15c42ae8455093a1a843ff848d0106024c5f6811f01aa0294068804504762a6c1458aa284774bc442687eb108e1d7c428824707fa08ec5558a6711460d1c8a4449d8ae215745548aa1156e1a8c3738bf110b2217c39387df08ae162a1fec6e50d3e115a16cc13708aa191c44782d90ae22bd424e83fd0926192c351909a893b2a7c5b98aa087fb157455987ff048e12ac5534247a5e2211c3728843048d0b662b88a5b16e629620aac6a30b0e29bc3548a36826f223c080849d0c9e33ac09b8aa1153624cc1458a65180e2a8a09bc88f0202127432786a3026e2a445548b3d108e1d7c862815514ce0d1c4d683ab1c221c541b28aab18161e0c2d741558a6e2cf209bc88f0202127432786a30cde192c67580eb0f3e0d1c4d68715026e2a644d78a0711cd04de255856d0d460ea45f886b307fa216442d885f026e1c9c88287df097e22b426c92f902aa0b623cfc58719d629b4145932b1259193e6758a5b14a629541c692670d3e23ac4238a5d0fde1c5443c89ad14951276080888f093a193c54f8c311541) (ReplayFast.packedGroup 6 0x28b455880250dbe21543db88470f2e2ebc53483b307a602f43588a870a16199215fc64b0d420afc5198a2f14521c4c98485750ac612ac28290a30676289a15fc3370736115c1dd8bfb153e0afc52244578aea1a8455a8aa3183e158c255850517d62a6419d884d212a1fac29384651519077652d8a55004a295c50f83870dca192c529869f0ac6499c0ee884d10a2111c3f584ab0a0a12fc1f0846914a2115c1f190950a4e293a234c5670d59116e22d846909262aa424986f90cde1c7424a8847218a0094552886114824c5c8f080e31659125693e8a9a89270cdc1ce86b30ae64b74014885b0e5e4a44550448d804a295a22dc45b08d3295437c86b314b60e1c0ed445b88b628ac2b980291451116e22d8469066e0e7454d8aa921d60a5c0b48a4088d31b7c2b9802915422a3c2b2828a88b72a9c225c57300522a7a216caa3073602ee28286a3017608da1fec09d023d0f7e0128ac515b22b8a1ebcf0f0382391a11ac703046a18b2193c68912190b0e0e08f1a857f0a5c8754275804a2e3a117c6b3165507762ba86e50ac626120e7c3390d660ea486341cd821a00120e4c6b3131905be01292c0826f12ac28285488203141426140f58d4614143b640bb91221ec2017c275004b073c117802f017603d434881dd057e009409b888e81eb072407a40bb900200be19381cd005e259401780bb12de04041c8816f0936231416143a1897e1174377433b8dca49f435287a6864f00bc59d422f839a25b4017822e863f038c2bf86790892274408d42f981c648ac41f867910ad05560718154859b188c062910085130cec49340bb851202ec4004289817600bc3b940bb851202ec4178024857f07244dc40bb859a0a240b78391006a19ac15f83d9136202ec43d42cd8a6e0724144932b059a0be4460810085f323a465285ed092a15b424d42cd85124cac15f8101112a32940e681011862251215fc22b07221ba42c18b19006a19ac07383d9089621cc2dd8d3d0c7e2f1a144c1c9057e0a2407ac0f503bb146c0ee42bf845e0a260178b9b057e00bc144816f093607341c8802f0b0a4cac23484c9058738444ae42bf805e1312144c101111e4cac4dc88c3045e30c430d42538bee0c7a126c94b0fd9092e7218e0f09ae38e211dc24d23d908be0e489ca844f08a439142038d661ae459b417987c6020a0b4c9e501c6198c2428bed106904de06287fc81eb092c4dc4025805e23a43e980f502d204dc01781c90bda15c430d89c1092600944dc83bb02f105a601781c9049605a44dc41dd8d42221c59e4169805e03d40e485ed0ae2186c4e08493004903d609b932b01e904de01788e90fa605a4017813682d300bc47487d3005e07242f680f5139627344e083a9051603a44dc88c31666092a0aac0a1245504de0e4861b0d0227342c389c081eb00bc4004025804a272a079c06b023902f632f858303ba0f5c1178607085900be080802f01e6024c08f80c501ea252478880c1017a0f1c08b80fd039e15c451c8a7714fa19ec53989e9167a009442688510fd605a207ac0f3020200bc049811f018202f41e3811701fa03145f680d501ea28f454c8a91074a4b7442f87650e0a1c2c6608a6281eb03cc080802f0126047c06080bd078e045c07e81cf02aa305c09b8cc101ea14aa09bc55d14fe29dc909813710b2217c3938a7d02d30ff453a40f581ea4e920aac02f01e6024c0808bed01aa03f408f80c1017a0f1c08b81cf0ae205a4660815514922aac53781fb040505560aa8a412746299a0aac3a90a124b7442d8799175e0ce40aa8a6482d329fc51c8a770a120ce44e740f3820200bc1138f11183e1c140418101005e307c113894907763c44246865f140214640e78a3914fa15c41d281690b16035440188050ebe43240e18b3d149a490407983b311f9089e0418101005e307c1138a99150215bc080802f183e03f451e81cf14e6330453193a3124603cc5284227820200bc07e855d091a089c4fd85710b16201486481011492073c53f8cc114de248c0798a5d167a2ada113c101005e03f40e7856f091a15740808519044e162c40381370e5e03cc11d8a4b06721fe4532423b9982293419c87f914e9089e246855d0a320a22101c2b3064e1d6207ec22b0cc6038c58883b1264100be080802f198203f4535839115661b942af8203075e43cc52c8821056624cc3508b3d154e211c42688510f261f7c97f8571074207943d08227057e096c06280c1017a2a543368b071511080e55985850e362ad41e6884b069229620b8c1ff0d4d03f60b88101005e330407e8203092608ec51b8a6d16622cf211dc2030aba03f4159832904a60be412982030926157407e8171020200bc66083df053607ec11d8aa9117a3e42129c0fd06520acc101855d08aa0b040b88101005e33041c88a47126e1b941c586a1126618944258847109a213c52082c314921cbc39882cd03ca28ec1d08093117a1e8416482270cfd080e07e8101005e33041018a6314da03143508b3d12162134530872f0a321db2101c20301fa0404159832904a6157c17cc6a1167a4a7c423884d02661e5c3bc872f073e0a6c0fd8d0304460be427f807f2569094e1298a9687bf2adc2b893a2840703f40b88101005e33045238a37147a1a8459e8329018a2134485872f1aa21b8a07ec171020200bc6608585182e))) (q (q (ReplayFast.packedGroup 6 0x474070811707fa12bc34c807d036a33fc20f840b115d11de0058918883f12bc0d7856911750af62579329127e0d9412e41178502047408f80c103fe038401581170c210a060ff8093010e0234217848903622f542579329127e33fc1b282bd08160a04308400983fe10bc0468535095e021c3088009265224fc1b282bd050304e4486400983fe10bc046853500fa15a430880fd0c5e0fc425780870d3200240d6812919fe0a0493f855708ee1a2c32d85ed0633107c1b183910631107e193836f078a0c6618c858b2056412481f837588ba234a140c63b0c1d04fe20f8082819712bc00481ad0ad213b467f407d981a032c03e85a90b62183203ecc0d027e4af40468c0d018a169403e9263224907de1b2925c80fb4af4046807d0b4a07dc04380c5089207fc29e8281017a0e4412d837506de0f14236c1a50b450a0620584fd0bf249b209fc637018a18c41fa407d818a047c0628093011a18fc03e92cb13320a0203ec1ff018a046c0708093085e2f5420785b100fa02345608393089210d4236853d1cfa3af44b9407d83fe050409f842f00f919961c392be8c87158c249463f818a0fd448586319e962fd2317c087040d18b621088e28c3715f42cd8592804b00949c34607804a27b200ac025002917b60128b248b77009457045af804a2b522c5c0251611161e01290fe8b0b00945a54581804a275a2b8c025157915be0128afc89430094250456d804a2aba28fc0250a3d12a601284a8894f0094253455f804a2e322aec02514d1152e0128b048a93009459a4537804a2d3a297c02516a114ae0128a088a5300945a4451b804a2be228cc02515b914260128aa48a0700945b24501804a2d6226cc0251589132601289e2898b009450a44bf804a271a252c025142d127e0128a2c8933009453c4495804a2a4a249c025153911ee012896888d30094252442b804a127a1d0c02515d50cfe0128aac853f00945b54277804a2b92064c0250dca29a406487eb04ee299c19f8a5f07421c4c7a68c910aea1664532844d221e4c2427f856317d612ac851829f14c50e8619f8a5f04ee299c53785e114c90cfe012827714d21c6499587a3004a1b34533894b214a29bc2b986e501921fac53484ff23c24c3c2ac8a6314ca113425583a1053f2ca44234277804a29a413b829f24ee297a14fc02501921cbc534829f09fe148c22689bb067e1b8a14fc02504ee457c5344277804a29a429e853f0ab2113414f8a5f2326211c862827714c2148420291e324f6240c358864d0cc629bc4b886fa84ef0a7c52f844d14ca144c13b429f804a29a42268a650ace298c06487eb0f4614842918a6113762e9c0c6829e84ef0094534857b01921cbc3e886e30db60c9419f86b11376148c2348a6308f614f427991e307f229841f1842b00fe09da23dc025250a29a2234c02514d20d6629191be853f03243978a65089a144c3714277804a03243f58a69250a148c2b381bb14c604cc5d340c9909a29b4064846914bd03260128a6d109a216c53480c914d61c649958a6f262e1934532844d0ac61bbc311868a81930094536884d10b629a40648a6f263a4c5c51b864d14ca11342b193370dde288431291bd14c614bc3c640c9804a29b4064895d0f12213453484c122a628dc32683a501ae0a7c13b835924ce2992064c02514da213453480c914de1c5c96d930f14424bc453140c9819229ac42d931d262e28dc3268bc481930094534857b14da213442d87192656165c5378559089a4c5c06486ee88d32fac5324465838e29ea22dc0a502264e0a22cc1c714f909ae135868b0cba183a22bc5210af24ae2225c47b0e2110b62e787c486c31bac3768094867703ac26c43378baa182a153c3631c150a76037840e83eb009455841dd804a290a0edc643047e09046e740f588f23d2205ec02514f201b603680bd14aa0e6c55483370a062a6a05ec06d005212340128337155e2a741cd8502805301b401480bd03b60e6c2a587b10e5e03d44348aa083b715f41538a530a0a296c313869f266e0b8c426884f14961cbc39883b303e902f60368029017a0a9c5d1839b0a961ec439780f5154502f6014806d054e0e141b08a5c805301b401480bd03b62acc38992bb2472218c27f855918862a8454584650fce1e5c5d787ab14d9076e05e81db073602f419b8503153d076e19b826f0e264aec91c84ff0ab21edc33288530d621ae43998c05158e28da014c06d03b602f40ee8ab70aea2e8c014829102d228fa0edc06d017a076c0eec44b1569076e1c2839b03b607740b48a4883bb0cdc14890eb1545076e2ba839b0d420cdc35988eb218e156460a40bd817a296c372838514b209bc3899239261215d451a855914a2192c529898516021a7c22c90a2817b296c1c28a5d0d66076a036c06d017a077422d8aa9155628ac1cd833b053a0eec520433b866e43ac54d40bb81261842036c06d017a07741cd80bb154101b605e866f00da1c84155827480db0cec0ee806d01790f4e51482e3144101b62be806d07a6020a036c57507361a8419b85270126164c2ac87b7108e21343af872f023a035403681c287a70e6c35083370a161b8c4f588408677116c05e842d03b902f622d80bd004a2a945558bfb154d02f601280bd155e02f422d8ab317f62ada05ec1dd08b602f215fc08d07f902f601282bf155a) (ReplayFast.packedGroup 6 0xc1e24f8863144a16641a282b5067a410c1838d7b034e06b446b934f06c62dd418e43078836108481d882b205d0b860e58a22850f09ec4da828704a2191c5178a27146218941708349260a41341988a2085c328c42c48a1e850f4c3c24f427b838e288c1288611038e288c24f827b14661c5c2cc81c71446127c13d8a3314622c0c35884ff0a4228ac514857502a6141c3f887ef0e4e20dc261818d25d509ee24f827b050e14845158a2905ab054c15fcbf1057b1fd42334287893e09ec0e38a2304a215dc1d48a31050e28ac0a9850d17e2216c42f91050eca13840e183f901aa1ed2143c49f145e15e438492b914521564513869f0c4a1bbc42390c50d7d09ee1d48a3104f628ac1a088de84f7127c51481c7144609445178a25001615dc3ae869f0ac628841438a270ace09ec31186ef108e431461c81c5143a0c7c4ab42878ac61a7c31283e30dde213485a87eb060e287a13dc49f0ace30a4977827380924562135c57b093d09665178a25093e4ae45188647144e1894247909284a309444da8a311452127c38c8863144a144c34f932b146615dc12c9305098e288212cca290d3e158c24f8a1f0c960a2c85885231455094624f871902ea28c4128932b146509462bb8a29136a1a7c3ae8a21260a287c0a3864b1d69082e5188625144d07de19f8c310919075624f819d83ce12320cad1b7181505be224857b108a17ec24341658ace20b461441618ace4bba0aec8f922e22eea09cc13904e606740ca8d0c8273347c77581931ca503f60d59226819325ec54c40c7944e189c54b40bd945e2bd454a400f817a06f41b483ad018e2efc06f8bad005a0f1402285bf002a45ac99a8343061a003a063c1bd019226c406386508193032c05e8369208e248408b899d03aa188c5bd886e801f2e04064800f08e502f607e834706f60eb405e82870bee32ba05ec0bd0c220eb41b486870795045e38c923a81fb0da48d240cb805a11cc1bd836903aa188c5be40bd86d20eb41e280e3069206f40df8659017a00ac03980c986ba2e0205ec1d50c460dec1b4800f005a11cc5be40bb9cfe062c6b140b99ad205fc770407d940a065c0c68d1880a316bc3239000805f0e4c1bf8ab911b603040fb4009a16a0d2476081dd0aba0a6406b80b8800300bc00480bd00a20e4c05d8009005e000403e81ff023a047c07180e1018202741168ac103660b840ad83f322ae032430e8ca70826205c59c84210f7103262808a3b06562982028c393017600bc000807d03fe03ac2088bed161a0f1c48580e3045a1a6400982b7021215a40d982e505c2177c347812f02b646cc128825904f6455c30e8ca700a219bc25387e122f60324469845d001a032c10985872069032e7dc8d5300b6487a064c3751f1d01461168393087a4d3c028860b158233bc17240518182014205dc093010e07fc0178009017a16b41c98001011a2b0417285df009f33bc3074009800207fc2bf804f0e0202ec046842f17aa12bc00485a508162dd427e40bb83fe00040278701005e01f40d98f270ad202ec07e811d023e038404e822d0d3212bc09485ed0c9603248e2871f06262bcc35e86c1041604e418c40c9a14636dc2dc90768177000402781650371013e0ff80ba805f07fc017804f0177058429a815d057d013e017839100020f141b681ff009e4ca421781b2809f07fc0008391078a0dbc1d783cd0e36013c08e80e1045a0c9a027c001005e1c041c883c50afe0dcc1b8807d03fe021c21780cb035a16b48cc840b001100be1c88001078a0ebc1e691a519821c6c0b786cd22ae032480f81dc800301f408b802f0176000466083492656233c8ab816f009e14dc2a5852f0b0a2154145404f8a12193c2dd815703ba0c940fd83d11dae1e740d2876515060472000c0bb005e045c05e8345064a0004027826b0193032429b426b8a121ae40ab856d03ba0f441c3829716f24602027c3a10a92140c1cf81570aea1ae41e8879d0eca070c06a8bec80030af401780010cbe160c08b80bd00fa0b5406083fd02e20de445584810a9a39f40d4804f11a6020c1358425042a3f9449a84191fd110966678d80883f33bc8f643fd857a04721bcc2d501820af401780010cbe160c05d8117017a0d148ab807d02e222ac240854d1cfa06a4027837911a6020c1fe8d4f1aa611746a543fd87fa3eb42128fae87fb108420b8fb686f318ec3448b751e990b5608f82bd805e000432f8583022e02f40ff8093010e02342178489034a2b04098854d2096120213ac3a103f61522135c3e30925000605d802f022e02f41a29157076e1c7c0b786cd1faa33ec8118215041a36e47c5809305aa232c000826a817703f4017c117057a0ff405d875104ea330401792b106f10ff61dd871b005e02f205dc0bb07f90a1611580e3195a0a141d8834a84eb1c84303827487fb0af41fe85d10baa17b416443fd857a045c8c29259017a00bc1bcc71b0b0611ba15ec117068a0d243908379017648244a880e30c0e4c1c81181ed057a05ba1bcc34503fe26541bc842f034a31c48728e7d01c617f424543798bee32a408e42bda30a31d2140c60b230a4bca08bc11702c206940ae83fc82cb14943084117850201f408f811d0182038c07083fd0d322f542578117035e4ca40b2864b0bda15a41bc83130416107c1ae82bc883f096416441178502)) (q (ReplayFast.packedGroup 6 0x8bc41c90c918a62a62117c3390db9082e00f803501c615ec91591bf06421aaa0aac115067200d4358811518161a8495641178d462e4208ad0b514b642d408a8a59003e00d408b87170d8a4b6c2be8029135a0f345658a550c4e26e4188864702a63c5208bd0b514ba42d408a8a59075a045c76083c500520d9c31382a52602179208bd0b5022a296401a86b118160c941a382cd1371045600f80350d6242d408b830107020b62079c5271216024c143811c803f007c01bd0b50919007e00f81f50ada00d43588c0b10b24324191401f803e0f34180801f006a4a4c36290b5061e26b40118bf90c2249642e78443022a2124507401f806a1c0c01b830f003d00de01a8703048d00d601b80350ad900de01a803715660eb4589811681bf08bc5904037806e00d41a389cb160600d401b8f75216a037c0f8832501e60a0c10581e702a9082e595820b16410a0e573820b15bd03ce2908aa10052296c28b82d281bf00dc58180351eea037c1a38325216a1a64079801505062adc1058aa8850714843848541060a23d2079c5db018a004c32040df81be03cc1414023a15200760119307041a007201ac037068e0c9485a83b1006a2c0c1b48719063e0dac166842114ba0f9c55142cd90b2216c864872f084a00a421486a1270a49f48b482cd151d10a652985170d3e1b8a212c6f1266e294a210d3170c9a276c07182f9223a2dba1f3c38b26a10dae17c8014863f296435089c910422a7c28b888724cd0be607182f9237e2114915831f26250da601b8347064a42d41d89293079600a41c0842906d226e49a88a5286d31a843258f8884170ea446f41f183e2277c020811e806b00d410583b116260f2a105c035216a07dc9498028806b082c33780350e35082e19f803704160d1c25f815306d1082e01b83c324160d1c19290b5097e12340fa820b06d32eac2844323a4fa124a141c037068e42d44df80df064500de01b824683b71c5c57381e7054a250a01bc037079906760ed9342822b1324252858112a6131201bc425089e0ec485a91a506ca0da41b5839106360c741418037015e108408a8947023a046c01e8167014206741f341158c662b3421781148843046c2df812f029b159c2248cd0806f42d41d891a506ca0c6c1418391128e10842448037029a3dc421d84430f6900de8d2836507220ec418d828309121c6485a8947006e02f425a802889131a1c01a9296889f0ec4953442584fa206a210c6850c8d0c8e1d88322882f1a8c24940b388f602cc24a4413831605fc730440d9a3a05dc698440ba37247821fed0272062105c6b843e38e3e17b497243d38c7224ac05b42a7816600a2011c0231f35096e12d9377054d0f4641381490e210f1e3058bdf0c21015602a8eb7083612821c1c1c711fd0dee384926286f310f4308437587662fa21b9c40d081214b21b8c9e122d50d660a98a768657071c539431f80de10e488c431997062d0435d8b86862724ec8dc430d8ac623ba0f0c1e103850c1e29f8546857f01b447f42098a7e4862080c8f5250903a610480e9038e29ec1c79305247629ac0a8833f154e29142cc857903f604041d78b0325b64d9c27580bd0c8e3b52104c1c714f60cfc85a8a6b02a2082213dca9f0d3e2aca104c71702032a7c5598ab50a2e0402074c1c512d6071c54a8307067e29ec0a984cb02ea1c5c15f8b91156a0ea43598bf101d2216c42f827b0f321d9445190b501aa29ac0b686cd15e204746168abb0412291215fc71702a60afc55a4307953e071c53d838f260a48ec535844f14890b860e38014857b0af496e413594b204d454f42038e5a080c5b3426ba03619dc850425999764062128c5d9123d04061998100841715cc359850d09b9040635a83a30d3e2d547a78735106d00a624f80290202255c1058a330e2e0b82105c27b136a127c5148251145e28c434f856304b22884961885910b6432488286ef10f2082c1ac8a2a84b328a424f8259144628c42b1827b136a0eac1a3826b143e49f4145884714564314291816318162e740dc86b1007e2b348a0426b84b242d4511425982020c4a128c10112ae094417041019452127c0148101145e28c43898a3304a2288c13d89b5150a2fac2f08a21108e28ac0b190c50a464a1460586b111e9040613d89b5005204041aa838104b228cc2bb826b144628c41c58a1f24f20d2450e8c3910b644141838a2b1452229423388790266053c5f38a20860f00a424f826b144628c40808259146615dc13d89b50716287c93c8a1d1872216486485790a464ae451386250aca264c377426ba4a2040212cc49f0e2e4944511410184f626d424f802904b228cc2be8717144628c41358a250a4e19f40498593144e28a4921884d10a61fac39981010c022872080c029093e28c438b8a2304f626d44068bf7070628841928a1f111606ec5158133020109ae014849f14621c5c5118a290a262fac34f884d0e5e241a12cc307144a09ac3378a2904b228ac608869f14610966512849f04f626d451485130a460962183c307144e15dc13d89b5012628c49d3922b14390c1e1d4849f0ace09ec4da928514564b7442c90c91452499c518428782260422014c287144609ec4da849f060e0c3451580290627072c4ab4307860e0c3624f827b136a148c2cc849e860f0a1c511827b136a28ac18383d31461) (q (ReplayFast.packedGroup 6 0xa2c42f8a4d0eca0d1452f86cd02ae1c2c0778dc8835709ec4af839b07c608c405481a5036206ac8af853d074225b413a8659061a1ea40ea43e384ee116c11880a9036210ec3da43df8ea6457a118c27b046209dc05481b1077e0f7c1d0806f0132010c0e58a73092205e482d43df80de026401e804312c617d42cc8bc108c50f5e0e58a72877f2afc1d0c965070f072c53a423184ee47ac0d881a5015209dc13d928b21b60c241c3849b19de192c1a2876b083608cc118893103962572184c30903962b5c53e430992ca1a7c4b6429f91fe072c4c4427b84ee02a40d281b10356024c043827b06124a2c13a842f053e0afc8f5864b070f0e1c1d09061175242521d0c41304ca41a21c3d08720aa04fc84043358af6120a14fd119053d0c2613d80a9034a0c241a586c502010c2604980a9035606940d892850b324a2c08082750efe1c7421789e501ba18243f9429f81ba3dba120c55b076a104c12042618726098213dc093015206c413d8bd5050b10bc8af859901ba438c3f9427b810e024c05481a50362457c9458e7d085e03744ba4277815206c48df42759cfa37141a5425983960ab453d42318f1641420eac29712b102a6054834703aa024c8c141fb822a2dd20eac0a9068e0d140d881d5066a208c1f18abf0925075612c80a9068a06c432585ed20963884843906904ca4252054c1b103aa11ec04981fb00120d245fc80a90c9617b412c85e90461096655f841b0abd02a60ea847b04ea10bc05491f684633df47e3820d201d02a60ea847b04ea10bc0d881a503f60d24049811301521844118827709f209642fa854525da4cac3ab91ed0bda1824851813f07ad08c60ea847b012607ec13b81b103aa11ec04981fb00120d245fc8087034a08c413a85bf1ed613e42fa91ed0bda3d7c7f6820d1f6109de3088b752656184a13ac1d508f607ec04981a503564ca4257836506da0f2c3088715061209662bf86f283f7075423d800103aa11ec04981fb172a18420fdc1d508f60c9403f81fb14fa152451183a104ea0a14114828f04461ddc3c386fd12f2193406a90c5073e1b9496187a1053e0ac42c18757090e114412c41fb864a01fc1cd842904f607ec13b427b8ade0c3428d41fb885207ec1cd856d070e0efc3d9877b044509de29b830d0a5107560f1855d064a00241a481d505460ab414c84d9067e15b42b886a104f6213439786dd0d6a1ae413b87ad0a3109ee00483de83ab0d240048bf903aa0d2413d41d5869200240ea44118822128225ac4110a3d12a620884a8894f104425343e988220fa2215c41122f91006208840087ff10441ff43fb88220fea09ec4110279108e208842a8107108c04144918922020a20ec51d0105106e28580828833107404144138832020a206c41308190406291810080ab106c02a40b58bde02d2252c43d1c350f4e2bf83d283cb07940f142519ed60942247c0330c590af61ce82bc89170ee4036448982262bea216c68308590cde2fb833688db13bc34a41fd874a198205ac067016a07f2227c713106110a615082970ae1109628a8082851b01c414641d788f643cc0eb44219806133c2668ee0882f3b6c60184d11ff50dee2cd837a85db17d407ac0f5081d06168d881c712bd05760dd899f002904e609c818502b9061e0da82ec827304e443e817d030e344218fc31f010506261ee8ba10c3906160bd8189030a345a1fecd9f03163a8a05dc0bb07fa19c46af818b1cf50ff66b2818b1d010f9e0d682e70bd90f66746818b1af10dae34f86a1163d082e38c820a86d307244b343678af6232205bc639016e0d845cb42419bba09046e8823f1be9090611e82411ecd009635485310c96051c2f680251d590ce61a0833d0662279a18fc3fd167235b420d90248613184c5ba430586824d42180c2a7151d0bb64be801485d7370472c4025897e009424642d9a51613ca135c11d2305099e995833e83cb03ac24f8009124107461c890ed1c9e173c135400999820794004855d03a207743ec855d091a0ce40fa8577082e31020f2c009091a0ce41c8833f1e2238440fa856d0aba0a0c60585770d420e2c42c93a30f2207740f2939083a3099c000847b055a07ec0e881f5075e0bb433780090b064d9c94491370bda3e5a004c001001211ea169c71910c5045e08b8a58805f1a6401742cd8aba07ec0ee4285870e0e3451142838aba1ad40fa41e584560e440f2830904b909ee32585ed1e8500d601a801484d721c41ec4259810e11b2123c6b3140508be006826b0ce619c4803420b875a007c12c41db8d4212720aace5f02fe346a011c17f1a31007e00f84c1004504562d48cd8806b051c4cf4023803e008c7608155022a42d40f889170c9600d208bc6a1022d00d6014827b1e5d008e01a90b5061e0a1401481db068e055485a831f022a076c3508325003e00d435887190b3213fc33385590045076e08a90b5003e05540f8803506220d1c0f381db15661c64766814702ee39b2011d0b5003e0d1c01a830f0045076e85a8347003e00d418780151436159c011c719254a008c897859882ab082c0aa8115003e42d41238ec1079a076c85a811502aa091c76080350d620ce41418c0b10b61cbc175822e85070a940f38884848f055455b8347002a045401a86b11816216c39786ff1541055608a80350d620e2c35081550416) (ReplayFast.packedGroup 6 0x1479c83150f9e1d0416f40318062115402a8f3d01de3d143698f430ba2014c69a83e10066001402680eb010a1cec3f284a90cde0f1a026c13b08f6014c0868d34806304ec0298d35002a00141f380531a6a013479c84331e6e00140d28eb90066015479e80ef1e8a1b4c7a186d71e6a00c407580850e7a1fdc07f812a8277015479e80ef1e8a1b4c7a186d71e6a04ec79c84331e6e00140be8015034a1f0402a8053036906960298d350066015479e80ef1e8a1b5c79a80310346398c25c810d096a4514042417d886617d42b380551e8e2f04104846a8277015479e80ef1e8a1b4c7a18f4700a634d41fc804d002a48343c640ef80a634d409d8f39009a005422a803102fa174c92c80050cde04f407787c882fb014c02a8444827700c40298d3500aa3cf42198f370cb63d0c60e84b70f7e1fdc25a410789420ffa029c0530882014c21d810682571f0473141079e6e00c4002805300aa3cf479c810707f61f1c885812b1e861b4c1f28f451e8e260479f412b9e72014c083803107f61f243f28f370ba204ec79a80a9025619bc5d8412b800a014c21184a708be04ac419413b8ba2015479e86d7221e3d12083c0551e7a17ac2f385ef1e8a3d0478f877f1e6a1b647a1920d1e8d03fe25c817d0969014e02a8f3d00a63ce4209800480a7001402a8f3d027e2b3c79b403180aa3cf4286841b0a0a132c018813b01420014295809308f6041c8c18dcd00121222018c0551e7a106c26581cd0062014c75c84cf1e7210ec69a80ff042d014e02a8f3d00a634d40d282179e6a1b6432d8f428063073402a8f3d0a1a106c7a29249099a1b5c3698eb91e723cd47a181a3087617d44128e631a6a001478f8031021a0164042873b0fca129c3379136839b015479e850d02b346fc00a413b80aa3cf428685050a5634d402a8f3d0a1a106c0268f3908663cdc002803302763d1492486d71d723cd47a388251e3e043402c808508f61cec08e87e508fe11f4253866f08dd04ee02a8d350996014c0dc80ff809a3ce402a8f3d01fe3cdc21981218146001207fc0531d72015c0268f390bea05d402a8f3d010600cc07f80051e8604340908c1c81ff1dac1a286d080a7013479c82210276013479c80ff1e6e00cc002822102ea015479e8053021a021439c873b22161f9460e84a724b63d0a026c0551e7a013420c4053824e014c02c8f1f062e05ca09dc04d1e7210cc79b8033000a17d403f817500aa3cf40dd810d226a20947a18f1f183a0164090c7c30e820212026c07f02ea015479e805b05023cdc16c81590996133c75c88271e3e085c2e985f31e6a00140269259062244d473186cd1e8600c40ab810d097611ec2b6808517da047c39c80a500e20124895802b024204ea0acc2d900b605d40028159104e3c7c10b85ef1e6a100402687cf1cc61d04018810d0109056603f8055037206d4026c2d905023cdc02a8f3d009a068c0ac8eb91e86133c0e685d324b20dec30d85990e32126c3668345057d073616c82811e6e073479a80551e7a174c36c910f1e8507367a382d905023cdc02d84111e86073407585ed06921c7c39087030cde3d0400285e7080212868c784a6839b073423d44118bba443a16cc05b02ea015479e8f45062a1f3c36b86d30e823cd47a1800505b20b7e16f83e7821a11ea16fc0eb010a192c01882df1cc50b661408f371e8a015479e8005099a0c543698f430ba21f243f283f905b2126c075890b00920fdc22a841085b315e416c428180aa0fe403f83e1088904ae0958dcc820705fc00a405580aa34d422183e71e7200141328e211e6d015600280551b9a040c1f38f39134610f479b845f095e0a0430585e315a6463c208428187ce3ce44d180551b9a040c21e8f3708be00cc2e1842b09861ef202ac3e71e72268c2508527095e10f479b810d098a05fc0cb818b1d723cd47318825002e3c7c70985ef00aa117479f85cf0501131601989a300b6021400a873b08aa130e3f2841089430f9c79c89a3087a3cdc019805b00fe043423d811d0942130c04287250e6d12be1f38f39134610f479b810d095d130e2f385ef1e82052478f44af8cde123c2578f3f0bce21aa257c66f1346129c8c78ad287cf10dc1f38d35095e00121f3cc3507ce224c037843709860bb42c78f4689870f9c825806f086e148c4fa43e7800a10dc1f38d35095f16e44158f3687cf10dc2fa853123da06c41f38f42894334d408e811f031605fc73180171d71124696e8859219209ec9334483822a49621d3c96d0052258c4ac83a712dd11467a9874d0e964432214c71923c21e8c33186c287c704fc6b9438d83ba1574491850884f70e3401442778f4a2faa12dc523091503be3f28422815303bc0ea825b04f609dc0d881a501520754945843b21b509de0498349068e06c419288cf049a126c32582770d4642ba13dc0a901de06c426d425b81de02a412d871706920d1c1928a5314b6292c9ac8a5c84ef29945518aa10aee28620eac1d50c21096e0d88599015108c61b7825a83ab03bc05481b10f4506ae30f870e81df02a40d281b1046203bc07dc86522bd03be13d823104ee02a40d283e30356126c0e58a7314fa15940ea80ef14be0d1452686f7109e1cc407d8a7b02af1c4c43140fb892e189494e40ef82ae03bc40883a081df03ec0778dc683ab072c53f8bf10d66))))) (q (q (q (ReplayFast.packedGroup 6 0xde000852302c614f429d834509ea06e45ce806f2649002629d853d0011009620f90688013074c2794001801200a40738001016500260049183016600940718bed006e157410080d7091a0d1415a91d50472002408d826b007a01445b7842f0c662f5473e840f217d01460048499006e15741508239004202bc2d98495067e0bc4028402581ae123401b855d016608e40ee8025092a468c058802101ba1952058c22d0162056c319842f023d02c61a282b511ae0d8c1654025801200940fa8499052208a41ce856d25e20f5458088f3108e02c43c3811b01aa083c13840b380123752012c009093202cc00480370aba460c01281dd13f205a4004802517fe0772012c00909320cf400484990ada009456340d782fa048419f80370aba00240eb81dd01e2035c8c141d7801212641488399001212642b686430a6505f6004849903ea0e741c2817d10a61ccc122417d864615b2090c00909320bd42b640e788f600240f140d78582002424c848b0167071c25f40378ada002424c839705420c3424940258f5e4324059400981ae099c073848d004a1574194866f0ada00dc0ee825903ee00241a740e7806e077406b838f24160cfc1d7829b004a0b3487984bf0aba0e7c13780e70eee1e1c3cb81fd065e1ac41af85831895039e01280d7075e43cc25f826f071e482c19f803703ba0a6c16683c5064a088c0cc818b071a22f476789291cdd035e012855d0662035a004c0090051035e012855d01ae15b41ab81f50aee467c42c90c924ce124a06bc56d03ea15dc37380250aba00dc0ee839f0506467c42c885b0f320bf413784bf001200a413d8226806f00942ae80d7091a0acc2b680e7006e2134397879306521a841678121097e063c3b641218ada00dc4268793004a157406b848d00120ddc01440d7875a43cc25f856d01ae039e2b683ad004a15741aa835707020e2c13d83c5091a002419284bf03ae09bc1dd812103e900de05980291d820c9400484bf004a157401b8f1103ea0a0c1d1826f258615dc42d885f0f321d9417f81c303f2137a01bc0b300524a4c38d800907762482012c037004a15b41c580d7860a124a012c4bf0ada009419f800900523d7485481e7091902ce99b8492804b009400f80b301ce00a2059cf1103ea002425f8025003e077485a83410aee0e9424686df0d42215414487b70a12211c426875f218a1cbc60593170d62193458a85530d322c2c20e86e2804b11ec012823903c90096014847b004a077414980d7051500961d581d7091a00a4059847b0892198c140850924f60094325817d068e2f72059c47b092a02cc978862b109e1e14124428b80520774114932b03ea0ea42bb86e7075609ec2499267108e1d7c86287870f42070c605827105624682140d32b03ea0eac00f81d7091a15b4321828a81cf42d40ee848d047207c4073426f82a2157212cc29b22c909560a38eac8497369446e908484434c4c00a4165897e00540b2930e83a301d41764165802a159c38c8717139a07448af852d04420be40b24221802a1c5c4e681d10ace457c10b80c5075215dc38c89c901aa044c07189c50442092c3138b1b13b9092e4e5857706060bec4db422193b212444e941d1802a46fc27f89cb09362fbc5f8885b0e5e270c34f86da82df159c08e811f00e216fc2bd8449037a4e6a0b2c57b0ace1aac0b7843125dd039e14781d0801f15ec2b383670ca64d4c33187190b2a0ba4073800f02ca1d3c31c85b505d9085e8928c012312047a0f3c2a503a3079c01941cf821e19dc24741078bce19d408341cd93661e5426884cd1dfd06961628ea4832b29d40bc8a728213184c3074105884a05e46c040f981f205f406687a30c2205f406691bf0f4603ac082845b26360424067834903a104160be80cd2516218c38b87a3039a044408280eb07920694054819521e60e3c680836d17a61a3c8f141958c9606548c841cd82fa03340e687a30c21073607580cd02fa03e40858111020a0f2405484a3079a1c5c0d2c0fb1bee371c366849b09a237fa085c045237e46b207cc11101f2042c05485e91c66084c714410b822203e40858d06832b0ab408b417d82fa078a090c2830329033607580cd0a4e460c066852702f90336066812102fb0024151849e8243033409081b11ee1048608880f9021603343088d070852048209dd29907220dbc486412b839629ea090c0eb09f645641e4931b238e159c31e92ee821b36241328d9681ff418c84188dd1b4503be6ca82651b4103360f182a904b213fc0758523093603fc13780cd010a15d452681cf14fd03361c380eb0a46126c07782a901fe03e44088a5f05460d1401480cd0b8103fe14c8a3881df03fc07581e30a46126c0d881a7035a03e4082811104b20e1c20f82e701de010491191a9013242cc12a8bb725a24c24366824a81ff06b407c81050222192c1c380eb01de0a7c72040efa1e200f40218814810b0aa447f40598af6015c88c923680af15ec355922f232d015635c86b316a5013602680a3027e356a026cb991abd00ce02a8f3d00a634d409080318066014c69a80551e7a0664018403380a634d402b80591d723c7c01988251e6900ce0298d3500b23c7c02d8f390c06015c75c80551e7a1b6436b8f4322763d12018c0531a6a015479e80ef1e8a1b5c3698f351e8604ec0188f370866) (ReplayFast.packedGroup 6 0x2085c10b0001016602c800080af015c00043df87be000219ac335000105be0b78000891b245c000445788ae0002105c20b000111f63a68000889f113c000447ba376000223bd197000105360a6800081e703cc000440b88160002238d2a500010dee1bd800084db09b40004307860e0002237d28b00010826104800088d7226c000445189b60002218c669000110be5f280008857302400044298d360002212c6530001108e2b580008843130400044178f460002208c9010001103e3c6800087fb211400043fba57200021f6c70900010f9e47d800087cb2c0c00043d7a61e00021eacacb00010f162de800087774b6c00043b5a62600021d7cbfd00010eb69428000874b48e400043a38b2a00021cfd2bb00010e76967800087333dc400043979ede00021c6c7b500010e2e2cd8000870b457c0004381a24e00021bbc57900010dd62c6800086cf148c00043638a4200021afc57b00010d5e293800086ab1c4c00043438afa000219fc71900010cbe38b80008653166400043278b2e0002191c59300010c5e2c88000862b163c000430d8ace0002182c093042d0c0e09f9024842f00042cc90e32375046608c89c8836b06dc05481b482f70c940a7813302f606dc00a41f1800246fc0f89127042e044c88c931285ff00042b38709221a11c415192ca844346fc00042178002159c8928113108907c60008567086a21140898216823304640ac811f1c46000400a91270233000400a856722be088408e866f01c6000400a811d0ace038498781f10b7e05940de897f0a5a10f421b92ef0f1a173c08c861682b30564000422180020054110857b25722b2c22190e284430004089822085fb000400a820908a2098a17dcc2900010be61a1891485eb011406942ed86d20a22174d1e100010b7e3b483e885b300ec2e683e8859b05dc75040338756430c7084027804e00cc16688f6804f1a4c10f8026859f154491e42cd841e08746a340739a820854795404b80e6012a05bc4490afe02da165d00704ca3fba162d1590547010c15142b388ea2ddc24242ad84ca348a118c1811ae106660cc892e83e3159c224857b0cf21c2423b85be820304ac4b5408587ae258a01bc001010a00dc94240858002148c0128163010a06e43c08b9c810b000429191bf02c602a40da8f27004a0d1c080830f19ee196c026808502522552012c0010a4615fc0b1928b237e040486d80af0d8a08c423a80250152013467b814b92aa0f74051813f1a7208346a54129855a089a012c57f0002148c0b1928502021b1411886c7004a468c2cc81b9173a02340a58021025207c2118c209003e4bb444d41f1a37e0b2c1b1836f0756226c0f8832701a107c61b191bf015e08c40f8868900a7192c3078053048600a42ad819d077a04fc47f887f1841090e1da802880a7014c15982c504863782162c2c5027e090c6ef42c58c963fb436c8fd68567402c7f5813f2001094e3078b7504a50ac60518413027e35f2156c0a3027e361a042c0851311092e0ee824a85530d1c48b42a5a10a07748ac82a38092047a150c98f02f2264214dc25f00510a6629186cd06d226243258e4c8527061400a401980320262148c5210a4e005498489cd138a270c2658165139617844de411984ae1a1c21690fd018a24f41f6814d023212c40b8428b89524844215428990de191c00642858842105a0fec07d1aea005c0bf8eec83d707ac0fe42839ada062c74242818502065c0c68d0e850335640c58e7684ef2edc9c5816a84e325ac137c9630c4a25b2135cdfd0487090c0144267a04e40f40418d70844f089c83041e583ca367a122c2451a9d088e1118fe68497092c832425986c649aa124c24920b635fc20c904e8493092404188dd20f509266c68ba91b3507f60fe905c848b3eb446e8fb683cb079482f422989ca450a113cda101064252111cd5f11ba3fca100c3fd0ce602ea0fed07d11ba36720fcc62508b107b6847826520e907ae0f582651346360a0f5d0530b7236420efc2b507760e4c1d9857d0ca2047c08d913f222a01a40fc81ed03d60dd40ef880f0b4e095c5d084b119b907e61c986570afa21dc2b38217257107de0bc906483eb3c2c0bf8da483cf071c53b41e591ba16e483f41e391ba3bfa0eec1dd04ca268c6c541dd9b3216e482c40c7818e42046d088dd20c105f671e81c102f9075e3598c0f25b9074e2b28179095609da0d5c49d14b503be2dc80a320cd013e9a7804f05cd031e06390551346361a063c5b901dd015602a8812817b02f40148629018d008e011818b02ee34a2011c0231cb9064e0d5870c82fb424c83e87711e0d048601b8147002a04840c58e9f0b72386c74841218326020c0518e1b1d1d02ce059906d213216e46d540b3816641940518d8a816704fc0418da4806f00042b38037002a071c05940f186c644ca059c0b3006e42d406bd1b112bd02ce00090b50ace00dc00a80250b1e02bc059832b01ae05e4073c1c714e9035e00a832b0a7e419482c89a31b1649b43dd842d022641cc2308df281670094000858f006e035c037809b007a02cc08d40d7804a00042c7811d016711fc361861081634d3c30740af9ed647ac08f4025800242d42b38037002a386c22c841d038e065456b802480a306340c781771dd500de0008523068a2f540b18037050a06e2026c04d1709)) (q (ReplayFast.packedGroup 6 0x19dc05d8d6b065e07aa141c3530d5e0a0c33b8d58851704d432581171a350a0633b828085070e8c6b84273826a192c14f8117039e3a4a108c17f0316394200ec43d003901f60c58e6a803b05f408e801d00fa19bc003836306ae03ac108848f04e61234357817f05060ae47724273823a047c1a9834f067e0eac34583070846052423e8be3031608547384211823a047c0c8833f0d16082e0a4937107b906461a986af02760ae40bf8ee88277062c0cb8e86803b0d5c08f811d0276082c19f937116ee007209dc357028e04ec0be864b07060f640c68d1a82770d5c1a9407d86ae051c337800701d601f4687812f9cf6123c21e8e7880fb19bc003836306ae03ac21e807d025e123c09d818b02c904ee1a986af1fb104be0c5816506a61abc7eb407d81d6357c6ad845d0b8e00e4145400786ae051c003407386ae051a003c17d0886047c108800680470644826400780e604ec221800706ae047403e8023014a0d3498c807100560c2c0978273062a1c741ba897f0896155a139cdb303163aca039c13b08860d8c1ab8073023a008c1e2816f014a05b44c380d08277110c139833f060e047421e813b014a11f4068427388860d5c1a9807c8423110c1b1835711b2008a0bec35702f907f61ab811f023a07f40be407386ae04640a3807d04e6047408f835726e20d3c00f8b7700e63e54108803084e7192c6d78117065e04746b18d9d0cea36b40f5c0e3275105f614881188107020c17581ea81df3c9c0ae408381de09cc0be80831b3a04fc6d383151b65020e077827302fa020c2dc9093062a427a139cbc30b72336a0bec385055e001c0e8817d1a520704684417d800e0e140e880ef0b7213fc2fa83f902f903be07782fb04e6058200dc16108920c347a4801a81df386c1b5905d01de0abc158836b20ba22ac71a80ef055e070477c42b186ce0ac400a436b9b060bae2e983ef0ba6491417d401b85f6053402492630b52169400d84b285633be40bf8d82844f191c00a8147044e008c1758e5d031e0ac42218f0c85d700540bb81830dc23aaa166c43f23d5089e1668f06836f0d5c0db41ab802a06040cd81971cb6343422180150302065c68682271cae06ac72c4227802a066c0c08e5b032e343402183250c221234113803d05d60caa113c0150302065c4cb8d0c8087010c7b241ab84ca304c72a40ff81fe043608685b91346415a094cd5d1b2208fc69d4121938a0544533410586a623341a8402586be00941fd80ae814704140518d9908263692051c0a308324212082d0991b56268c844406b841a34ea012c61104120ca4344847d004a005419f841d077e01ac107838501ce0cac0828179031605fc0908e9112523bda012c329067e0e7c1818235041e107c02680250252089c0d586a106d611345428a52877f0824194868708f611f403785f51d8a22c422d814a83f30cac0fc846485e33bf41328f0a83ef0bc40fb437186e200521d6c01311a10e8e0c68d1486f7068424d42c7831605dc69640f580ea03d2158c13505e22ef214fc117026a3a92143c18d1d3d09a6344861084931a241944243a3720e8a11ac249056201ae124806b1b0209946c7420fa09622ac08e41a58d6627320c2c18517490686359804e821317c4207406b8492268c2dc9050802300441fc836706ee11bc2288a0d09e9013e4b781cb14fd006604283a102f2006201bc2390c8e033c0ce40198c960efc14f9068802300441b3801908de0ddc143804f00823b1404c803709e5013e1b380191c42124c0548377050e01ac21d89a50bea4c9401e804e80d70d9c1bb846f1c4202a427984f5204a3d64413820e80230d9c1bb832908de02a41438011012210ec27984f50cb606840b1803705ce022c8fe845100d5022e343843080d70e8414f8e9b0972421a01bc35d0baa0504169925880230d9c00c8e2106ee0a1c01b8099264a010403583670412124c23e8377050e00449c180a90bea013a029c2c70349013e308804f0c1e12344a6805280d70ca4237837709e618442f9810880330d9c1bb806b00de022c67f80370a7a006418b420f841e3eaa00cc0190c21052e12f8242803313e42f9837706aa09a2008c011003101ce039821b041a354a0a0c04d080a0502026c1410bea183c0a0836706ee0134054806f269e0a1c992404d828200dc1b385d3132a17540a5804c82830f8c1b3837708de0eb427a84f3061a196c0a08e211ec60dec151862106120b220a0c37706ce11bc279832902820f8c11a934f0c2602a41aa84450c2108d61bb836708de13cc1948bd5092612541aa82350c221964222449586ee0d9c23784f30cb617cc0a083e30d961a5c307844501520b9c172839320e105061f1836706ee0504237832909ea13cc0d085f306f61114308810986aa04221bdc5d306f50f8e1b3816308de33fa133c267092a16e41f144959ada028c81442278c9623fc094c227025236a42dc906889270d9c19483ad061a124634482ce860b242c052811c86070d7c14342a985520c142098302860b409c5d49030850f0a1c08d846f060a024c046904b0bea037401b85350c2213dc1cf8108850f0ca404990e301520a1c1cb42a9a06640f4132902880030aa40004299853200020b0c1610001077e0ef800085230a44000425b84b600020abc157000103ee07d800085a70b4c000400f801e) (q (ReplayFast.packedGroup 6 0xd9c1ab800b00a60c54031806b053a01bc21a801b224a00f43e6406b80c60d5c05a401b80de446421a801b224a0ed431e848880c7014c1aa801d03621234031806b059a06c41b3849b06ae06848209063200e03341de82a080d701ac029406380a6018c035c36706aa0d5c0fd406386ae0d9c029801d04d20d540d8848d0936069c82580630d3a068416684ff001a01ac82b8ffb2072117408883bd131d01ae13282cb0db640b477d8cc50246044441b883909aa134c4c889630e4e2db2031c36706ae412c166830906f607b2029c3672096014c00e81b1091a018c1ab836707ae0b3424d81a1074202140bc907880c7014c00e835706ce0454887918903621234184815080a7014c1908f4c80a7197c205401d86ae0d9c03180532096069405781b1003a01ac0ca81fb2086246c0a8406b80da0d5c1b3806300a606b40d883a50a86107c1a188c700d60d941b6819280db018c0d8848d011a00741b3864b06ba001415f9005043240fa029c35700c606c40d681a7003a0d9c1aa806d0226021c325820f04f207ec0d480a100a6037c0d5903f1dd2036c3fd41ab8daa086480241a984f207ec05090410432401a043c06300da06c404381ad032a0b9c035908d056e02720cac357083d01b60d2835704d2018c0d8848d011a06b4036841f05ce231c13086b680db0d5c057801d06ce192c03682bf032a41820d2c063010e0d5c1b381f080c70d5c08e836711560d5c03180b587ae438c207406386ae0d9c057820f00c6107c063406380c60d5c0578367041e092c19f82be80c70d9c1ab80af041e092c1b38357015e083c00e833f06aa438c34481e5010618542e2835706ce083c039811d003a07ec07f86d5063e06a41a280b504064da414b806304890646224835f17e6103a0a8d07721220994851413582a605445a6412f802a06340d5405380a6458a05ac0b51dea078c69240b5816a268c2dc8ef282530bc478141258a0a2592086c5cf067e47ca06cc1db14a61a7c52d40c386be120205ac2ad1a4101ce0398222816302d405881e6816b06944f84081823a046c037808081631acc53f407d8c321922035c2e505ce0e4c846404b8ede17dc058401d86ae0d9c025801d01860b1410780bf091a01ac0d681a70bd20b44086807d067a3f5c77290251f3a0a5c17b84d7016901f606c85f100f90436162902d021a048e1de8fee821b123406c85f31f66084c7f740d98c1e47b42ea934f01b101ae00e80bf091a0d5c1b3820f058a030c039806b077a048c168810c824704bc03e40c3803a02fc246804b06ae0b1406181ad034e094c2e8934f0baa096c06cc8ff1ebe40ac10c8fec81870d5c1b3820f058a0074025807300d6036412985d5018503661ab82c500960d9c1078073003a01ac08f811d014a057c0ad802b008e030e10f82191a71007600e80be80fb1ac42278202803b0d5c0d8807d015e0d9c107801d068a07741aa86cd049a043200ec35700fa02bc0d88367041e030c00e81dc818709a40ee40bf86ae184205dc33f07ad01f61ab861100fa0d5c1b3820f0d06103a03ec1b1023e030c1ab915902c1012e1f080bb02c203641ab83670176083c2dc826507c202fc091811f00e619dc54a804b035e344c03e83e10baa011c67b8ba126e2183c08680c7068a17c425e844f063101f602581af06ae099405d8367041e036409185b9025200a403e841f1585012e06c835704ca0d9c10783e1024601cc2dc8d6f0096086469d404b81b20d5c13280bb06ce083c05f83e1024601cc33b8a95091a16e46b783bd16ba047c08e80a5176a011c09281b31a4604d449882ef0096353209ac35704ca02ec1b3820f01b2048c08e811f014a02fc1f080730cee2a5424685b91ade0ef45ae8047024a1754129412fa1c60772092cb5b01aa01c4015815b102224c2091c1b1034e048c6128edb1dce08641098ebf113a3b42091c1b1035a048c2e8934f0baa0d5c0d8839906ce0afc81b8f6904323fe2091c35703620e6430881a706ce183c5ba82530be217dc2278123024a0bcc1778fba824b48d47cf412392622d1c5a08b430bc22d1205fc35702ea020c7fb81b1035a069c81a8e991e020e641de8123017e0cc484589310ba2094a06cc35706ce02ec107826508ba117c0418df5034e044c78081c11c7502ee1ab826906ce083c4cc840a80fb0d5c1328367003a083c152406b80d609942dc8d6e80d735b44d19024803b001c18a800b023a0b1400e85f5055e22ac1b380f502c200540a3916a803b001c162811d21c6020c00e807300d609944d18d850c2a179c03e8d3903b21724308823b067e031c47f8219041a0a5c6b68d4b0c6a0494346810c80fb4dc408f406b858a01cc08f806b1afa086c9b88f5880d70b14039811f21c6020c2e385b908ba364c32580c700d639240948d3b01b200ec40e881f22521cac1f586a303d101ae2fb8d4d26e201aa039c07304ca16e46ae40739ab6268c7f2401d9eea001e2218357028e01cc1ab801d0232001c07580bb026a04bc08c821b0c9609cc08b8e1500f902ee039811d06ae007408c800706c602ec0c88353050102ee039811f023a02941ab801d0232001c1b182010cee084405d88d9087a07ac0b083bb01a1080608e811f06ae007408c8201000d01ce1ab801d0232001c039828b0506047408f82910403082c1004291823a) (ReplayFast.packedGroup 6 0x17c2ea8ba1026248c421440c984da13a406c80c6817f111411a40af9dc2206469740a9860e11da049c0cf084a4c6a048ce6b1cea3abc74d8e93124a3a9203ec35f0022090c34584850186173c2a6807d0a5a2dd41468425015901e636680551a5d006e0198303004a0c1408e890b0022000400d81b5008a01e4116807512260c341ce40798066006c0da8079026600442458a7d14ea293409b8a7680f300cc012820908de0ca400880011212104200dc03301b6004403c8163003501e601983290412000403c9137241a17d406140798066036c03c8345004a242c181811d002e0044000839d061a0b3c50586f51586244c2ea8b9e80f300cc18180db104a0094485801126e20afc164406b8066088403c806b0152024401980370002269406f846f19fe126c04981cd09e211ea049c00101be00440808085092e11ec216920d09e209c4287403780f20f5c1948357006d01e6049806a806f0b34000801102020e840fb808480670d5c0354011800202fc00880790606000424d8033006e02bc7088391005225ac11089630c8e033c437812501da402c14a8ada815f00dc0008079060600cc4b5801101520f3424d832f0d9a0da41108963015e049480880c9215a1dd4706800d271618943648233131503263398491001900de03c8303006602a47608d0100220f34197800104422fe42418036815f0cbc36680ae80670884019801100f20c0c05483cd09360cbc9c580cf0722384436680f90d92412c142403380f2000401980910c2100ce0088079060602a41e6849b000200cc1348e0d0192106c076c0bd1c0503260088079060602a41e6849b065e0284064827b0602109c3f48204806701e400880a9079a0cbc07680f300661b3407c80ee806701e4054800124b221c401940f3802201e418180a9079a126c19780f309223832079c0a101920c0413d8427040a04cc0a781b681db01e4008830301520f3424d832f022a03b407c80ef01e6067c19d40f387223f0c2a740ef9bce378436b8dda81db004403c80a9079a0cbc08a85a507562b3401985110f523e1206fc5a926a900de32380cf00520a240a586d7006d01e603c806b00020c4c1c2407980220004035843308a201e408a83c680f317d4000923d0022037c0dc80790376049c06d849b000203b470885ab00660e4413f8337079204940a540ed802205ca06fc3e500d6082419484330bea00440008349068e2f049ab83c7132a11f42ea80ed08fe4ea45f68cad01bd03b600080ed05921b4c4a740ed845e045c16440df815e033c1e4406b80021842008c0010c220004008806b0861036e0798024816b02d407d850d019b145c54d40b5844206648ad91eb0332456c0128175055201bc05a8747027e472a05ad15b012e060c77240af867e0f9417640a788760e32050c96d054e2a5a046c4ad0a59021e6978819017101b6296802480c7097c031406b8c2246142e9842e80c70674014405d81a22f84898405980020612026c04d0009014e1cf83550cbe00be21b840a803b15942b089a68033173416f88a6800300040ab805d005e00041698019003a0d5c53f86b3181629f442d91050e5e0e1c213846702f64baa017c0190396007200cc0010032126c079802f068a014a017c00100320b4c1ab839f15362aac5548a67150a29da00ec00106ae0e140008357003a0c0c5f680f300a60d1406a846f12160c141cf82d300320c340b483890182244c03a802b045a09d40a7802f00d6211a017c063003a014c0008357061a03cc1a2801902d20e241c9890b018208e4169839f076e0c0c18280590ab215045f693690d9a19bc0d1807102e200bc97a80a70d3a46cc8c98247001a062425387e30e52167c22e8fb31b1208547f74063800200741ab80f300a60d1400c8169064a2fb406a839f06060b4c10180630d3a21740a7806b106e1b72035c75f0aea0782031c00105a600740798053068a00641ab839f14fa0c0c182890b02d201645f6936915ae0b2202cc30d0a860d1402380d1076e232a029c00112160d5c5f6830305a6006432582bf02d22ddc9b882c8803b25b400e80530bc22592029c00102ae25ba00ec00105a6257a000c05300020074194806303aa08d434483e707e60162031c00100320ca445590e3072d0176000822080b3090414d40538002009402c801d0032014c24d841b209617d4059860f04d217540a5405980b2000460980ee80b30164084922c80b30004110801913e5014e0008216809b09ac84d401d8002007401e9159009a0c3412489410645013600e803d003200945db845b00b1007600c801d009a014c194404d9ed608d200ec019044200945db881680330ddc1b383fb0032007470d401986ce105c2498161003a00940268018803b0d5c0458328803705041a5400186ce00741ab84ff0936018c02e830700da0004184804f0752075a000c05d060e0d5c0318367003622ac00e806b102e2edc07682af00da126c000848d0692233c0e48299083e2624161406d86be3d3432f85ff161d0176031835700d60d9c00e849b067e0d540d08355067e126c1af84ff1156438c1848487010a0e8402786db088e12ac2b086e70ae60172035c36706ae014c1eb406386ae02d41b3801d0936006c1ab84a500c60cfc1aa81a101fe454418480c680c7006c1ab84a50495014e87181908037)))) (q (q (ReplayFast.packedGroup 6 0xd8c00180310036110c41280cb07ba047c01cc05b26e100c600581bf037a27fc5dc40038062000c01c807f023a01c408f801b104a00fc02386b726e211cc46583c10e8500fe03f83dc807300fc01880411dba062c72c805f04c5000e01880410096000c026803900360d441a9807f06163f141ee82151912016e4658caa809b01fc01c83c5023a05bc0094003808200c44128002809701fc08f40399dba085476940318036012c08c8015006200e48214031809600b4005804d00fe02fc30e821f043a01dc64488b9006101360208edd043e3ba2025c19700823ba403f811d023e005c09d404182fe00fe01683290036046400a80398d0e103a016c17d0015006600c8d8d1fe6002c00d811d023e00b40be8015018a0bf2016c17f03163bfc00b8e968033002c221907b001600f400d8441209e00fc0258e9700323edc020802d000a1efc2ea827905ba44441609081240e3bfc369908324b20c4419f8350803341ec0058441209e012c74b84b9007200fc0478089007a3fcc665801b227a17a42fb88b3003e2f04002907d047e0062025c00b007e41ec044805f000a01043bf913d0bd2420c00f80fd0da64202020cff3041a3eda01fd031007e40c483d86d9210100fe83d865b0dae420a016cff3001608341098005206209e402f82dd1d2e420401c84b90b960fa2012c11d001614e41cb400b8c22002c012803d005a044c7ed402d8c22009401e833f0d12006c20f82c50236114c1fa806900820eb400a80e7065602640bc906f009a11846f840258016184416280250d0e092a012c611083e0b1400580c70036103c2058015067e0262005c00b004a184406482c5007e006c2fa808109c633cc03a847f0b9e034406e84790d160c5448c81d1005600b45d6804506e100fe00d837700d9006600c82c106a500f61948443003601b401b80a3007a0234132801b09d600fc0258dbb1f79012e01b80a3011a00f41328f231eda08347fe403f806e028c01e808d009600fa01ec083006e028c046803d00de03ac82c8e3700c23dd423487e122f6184405284cb09d6100c2f59078807b00dc791808d014611546098ff11ec2016c10c803c80b700dc22a8c131e463d8402d8ff08147006c274806c811b402401b8f23000a02348218825041a3f12046c0371e46001410c900880df00dc405801b0a5a0c1c17f801509d601bc132803f031a012c0698e9c80df00dc405801b0a5a0c1c17f91eb002a13ac7f8806f031a012c0698e9480df00dc7918f61007a016e412820d1f6900fe1f08329088600dc01e82651e4620947fe8fbd041a3db201ed03b04ca40ba01bc037004a00fc01e847f0c222224345403d80b600fc037803d023500fe00d806d0036016c0018377007e02341ea8014811b009400d817701463a7201fc3770036023402d800307aa00540bb8181007d028e7bb924a8133039c34f8458807f0094051806901660994754803f013102ce9258e9481471eec2384099804a006c75490431eee1682046c05b006e020e041837707aa47aa041c0c9004900de02d8037013e016e0518da500b617d404d808c80b707bc051805b1b4a02646cc8e1b1b16020c22e80b308fe03dc08e896281671a2c308409987f2023670d81dc80b7028c02d8bcb1b4a002c04c81dd0ba6023204cc05b061a00cc04c40a380b6028c05980b781361292059c05b04961844019822919ca02cc0fa80148147016c00180a30066092c11486110b72331c08180b38bea0c340b084490d0602dc5f940a39346016c00585d31c36028c669808d8066103c0a68611011a0f6a051c0331c360c3404cc229064d016e05180b300b60ddc18b830d1c35016e1d789f2808700440b240039e160f5c194805b000634c42dc8e1b1df9000e02d80ef00de010c77e80e51d8a3b8c76680f101d6000c6e5803d807a0262001c45f047a11a43f18745000503c6019809e81df304c094405b888610dc21e8ee31a623c0c02d8efd039e043c0838f151c9e3c62072cee30cde19dc33a8f15249a3c62068c381029a19e40de85be80970c94020803f00660f3419c86af009603c448740a9819202fa052c00100d901ee01385f701520acc07780f300f626541d880a5062a10dc41482af16fe002c18e80f51a0902960548027056603cc4ca83b101ca03bc34480a50002034412f911d01c6042c0ae40d19056009c0528015068200541338063080a034402288d9027103960728b3e81e7009c05482b3179a03bc19f80588153009c34381490cc611d405440ef804e17dc34585cf081633cc19440ed838a2592070c0e714ee0b5453f40cb861605b2064c0330a59026e064882b0195026604d801b0131032e186816101920d7c2fa85cf19e60c8a064c40f0192393c0b040c987ae103c110868706f103060de802d0b7e032a052c0a51056029430181610b9e33cc11040a587fa0524207409d81b20b22024c1530241004e1e6801306ca0db41e5401388b60ca400880a5013a0e3c1c88be30c962f84068801300920304064816a8183192c00880db0029027622d8011014a0274068873f01820f2a06dc0d9058e0552060c011075647a42068014813b4a4c98d80e1013a03041e583ab06de0eec174853d065200441a780db08fe1b0c076813105b60b3c12c4079826a01e2076c4e902d9036e174853d065246e421681eb04ba) (ReplayFast.packedGroup 6 0x6c00387610006024c0238056800f000c005800700260064006833f000a197c30b801b003e032421e849b000200546b0825f012605145db8277040e03dc0a9802123ea0be432589890121008600186cd06d202ba00fc36304a2092a00dc33f19e6175497b400b882e0032002c001000a002c19f802f082d002e001800b0032004c1af83290c1e09a42ea825f04120d6a005c2b30032000400980070192183c2ea863b00160abc1b984e700360964082807a8037000c009833f07224a0c49c400b8006002c19f807c8033001c32e860500060d7c2f985f509021214056854d09f60a341f880a88027000c00380130cba005c3cd80190bea121430284fb07e201ca00cc0130cba0d7c2fa874e802f19742d8833f0d1618140f983d30321004e00680bb0006004c00b8029051e256200bc003019e001c1e44013800e003420b833f094a004c0398771006d004e0018417019e4cac1b1849b07920e9a006c09b001500261af85b70b9e0254679875a800f000c000859d013e0024003843906be1aac005c00300020a4a004c0030002167404f800708720d7c3dd833f064d001e20b80030002027c0038097081236f41c08004800f000c000859d071900161498003800a000c005808b04d90016005800300a6006c04d8015038e001419f80e0800b002c00180530036026c00a803d023a047c00980e08007026c0028007000600f408f811d0012050c009911b003600542e885d50fae005a004c003000a001c04d80090aa242e421686cf18e9002604d8003007a047408f801300360ca401e801500160ce41a881f903f9000e00280070036026c00a800b065e002408f82cf001a00b400c833906a2119447c873f008a0df4305918507ee101c3c78bdf000619c40fe401986be001400383b3251a1754004811d01c61f5c04d82cf001a00b4466865b065e006c00a801781320b22006c005000e002408e80e30fae047c197801b0136002c1af8b0d02da23648e8816b00ba0ecc096928d0ba217548ff8353004d00260028007001a002c07187d702260024197801b01360054221843b059e037c23d825709e21c1c2ea81050296066c031400d8016110c053400980160014003832f0036026c586816d23a205ac1d982bb004206f4004811b004a2dbc33587031eb60c6c1a988cb241a47fa004c00b0886002c21d800b000a001c00d816d07660d7c1e8811301c62c340b581bd05760cbc04d801508f61c0c18d835303be191c05582d7029614340f3400580160d8c1368405086203ec1ef846f041200144d4833501c6023c0b39202800f001c01e8329060e0474071800b275210dc06140078e3a026c167800b06be006c006816d216a192c586816b037a0eac09688d90136001c1918541002e047c004803500ba08941e1837f049e027200bc01b02da42d400580070412007c005843b2752030a006c01b0136002c00b8019001a051c003846f00620d3c6e289ff03fe02f411340318c96051c00a805101b204bc746400d8036026c00a90b501d21b34006801b0136012400a400d849a003477086771e11006604d82ce802f026c00b810d0036026c00a802d216a1b341268018805b026c005801b028e001c0c34019823a08bc00680b908fe19dc0014017a456006c04d801500162c3400b8cef0c9621b485a813500f2015489081971de20b7404340178036026c00a80e9028e036a004c01b000a2364489800a800b012c05f85d3000a0a8c1c54005800a00241f6800a8013002c00d88d91225001608e80bf0ba617cc1b0846d00e203040a64003805a00240a7801900ca00fc001800b002e366c7ff8441030205dc82d903d1d3e017c0028031039a1dfc1068fbe80630014005801b027a1f1c885876716e211540a382c1114e08e439f877c802f00240c1803e801300b4237803f0006016c0048d2519fe3c14020818f1cb2017c002803b1da61dfc0e680cc8013005c016801b0016000c6cd80410012451c0938e9f003220947df80670bde0ffc3e3910b1ffe00c422080cb0072044c6d8905b079e013413c8555212a118c45f40399ffe046c01c8db0802f00fc0c78016801311bc194800b00360fb44d4800906a20cbc8fe40178006018408e811f002e3452030c00b0036018409382f523ee27fa030c041104a39ec739820d000a17541e792591d4a1b4c753405b805a00fc001806100d235c481e805b239501a6016803f000601a46cd805b050d01a60cd803e80c33ba40cd8f0480b7002c047801b01a501368468f53017d00ee00c800b088200fc01d8517082a08347f3403b809a006401f851700ce002c2f784010f8e442c220803b05b2418a01dc067001617bc20087c72216110492c85c3041a3f9c01d83e8809b143401f404b88de26a2020c02d007e012c1a08040809700b401f846f082e006c1a881c700960c4467f81e706b21434782404b807e00b40e3801b0016105c02989a903ce02c428690968083002c047801b207a472c06980b4807f00b400d8158805b00b400c8003007e0104692804d009635c40058363003605dc68a814702ee345485a82db03ce135c6d1830f07b9013619282310059012e0168d711a4a006c08e81771a2a0d3c16d936907b90106221800a807f00fc001800b008200142218394808300fc001803100160d8c00d84430c3a23643aa403f8016)) (q (ReplayFast.packedGroup 4 0x2edc0a28dbd1d6636cc17c8022800b000c000800907ca1ac4197809b002200544b5800d005221bc32380cf084200144c180a1052a378a002c0030136033c4b192f11c122134002872f066632e44b2400d87760026001895f003600041dc803308d6000c000896b0136258c4b6924310a61ccc1cd8009046e256a004c00106be000c1dc839b12d6026c4b1896d248621343f588470fde1d7c2b2826f00320e84184801f12ba0ad41a283b3111600244b3814f02be056c2ba92e9002e439c0e186b1001e04cc06a8711063600ac0068f5b04fa4bf200fc001000625ac04d89630aca0cb415586648033000400183b912d6026c4b180cf004200644b6924310a61ccc012895b003e0e844ae82e3101a126c4ac842b0456446c57b82691c2d0096000800312d6026c4b1896d2486214c399839b046d008600083b9006611aa00fc00301360ee4067839327162edc15a834507424d8c00491ab101e053c0b188ed12ce0af4027401b81360b8200cc0031239005e55f81d280270004208400f80661912006c03303750026019800880170004308400980d606e2003c003010900160018bce80030014000800f0019000600180050002109402c400180060004149833f000a198c345800b002e0022002c09b00260064002865f001a0cfc1c8800b0c2e) (q (ReplayFast.packedGroup 3 0x1894007800d000600cc1108005003a141484a80172125000600480010022006a009c42b0025000e00180d6800b0e1c00240018002272200ec0030611006e002800102550066001849a802f00042eb400f892e0012006c1cb000900260e280058006026c0048011002a001428b80ec800b000400180090016026c0088015000a258c4b5801d001a18944b2869f0dde21343978b5512ba42d43258915001e109c1b18966801f000c004801113120952006c00312d90016001896f000625b41af8009065e026c733842d0002000c4b5809b12c61894004832f000a004400a83e50d8a259c28690ab213e02dc839845f1c12) (ReplayFast.packedGroup 1 0x120004001800b0026115c0088014800700340218019000600cc1108a7d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32411 : (runProg 6 (evenMask 217) (s32411,get4 s32411 0) p32411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h16 h20 h60 h64 h78 h79 h80 h84 h88 h103 h104 h106 h116 h124 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s32411 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R (R Z7662 u88 88) u104 104),(R u1 Z3 1)⟩,⟨Z980,Z5023,Z980,Z980⟩,⟨Z1789,Z6150,Z1789,Z1789⟩,⟨(R u113 Z2616 113),(R (R Z7015 u64 64) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u20 Z160 20),Z4074,(R Z7773 u104 104),(R u20 Z160 20)⟩,⟨Z1192,(R (R Z5148 u14 14) u78 78),Z1192,Z1192⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6454 u88 88),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R (R Z2866 u52 52) u64 64),(R Z7234 u88 88),(R (R Z2866 u52 52) u64 64),(R (R Z2866 u52 52) u64 64)⟩⟩,⟨⟨Z365,Z4490,Z365,Z365⟩,⟨Z1385,Z5588,Z1385,Z1385⟩,⟨Z2243,(R Z6719 u88 88),Z2243,Z2243⟩,⟨Z3237,Z7365,Z3237,Z3237⟩⟩,⟨⟨(R u16 Z571 16),Z4821,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1500,(R Z5788 u126 126),Z1500,Z1500⟩,⟨(R u109 Z2420 109),Z6841,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3527,(R Z7551 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3820,(R (R Z7686 u64 64) u88 88),(R u65 Z28 65)⟩,⟨(R (R u20 Z1013 20) u52 52),(R (R Z5090 u14 14) u78 78),(R (R u20 Z1013 20) u52 52),(R (R u20 Z1013 20) u52 52)⟩,⟨Z1831,Z6254,Z1831,Z1831⟩,⟨Z2731,Z7091,Z2731,Z2731⟩⟩,⟨⟨Z194,(R (R Z4140 u14 14) u78 78),(R Z7813 u104 104),Z194⟩,⟨(R u20 Z1212 20),(R (R (R (R Z5176 u14 14) u78 78) u106 106) u126 126),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R Z2052 u39 39),Z6494,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u60 Z2959 60),(R Z7267 u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z406,(R Z4596 u106 106),Z406,Z406⟩,⟨Z1411,(R Z5641 u126 126),Z1411,Z1411⟩,⟨Z2273,Z6769,Z2273,Z2273⟩,⟨(R (R Z3316 u124 124) u126 126),Z7490,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z593,(R Z4874 u126 126),Z593,Z593⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5974,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2495 49),(R Z6860 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3589,(R Z7580 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3864,(R Z7710 u104 104),(R u65 Z64 65)⟩,⟨Z1111,(R (R Z5109 u14 14) u78 78),Z1111,Z1111⟩,⟨(R u116 Z1860 116),Z6366,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2781 u126 126),(R Z7149 u104 104),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z285,(R (R Z4167 u14 14) u78 78),Z285,Z285⟩,⟨Z1307,Z5434,Z1307,Z1307⟩,⟨Z2158,Z6554,Z2158,Z2158⟩,⟨Z3042,(R Z7312 u104 104),Z3042,Z3042⟩⟩,⟨⟨Z499,(R Z4731 u126 126),Z499,Z499⟩,⟨(R u60 (R u20 Z1433 20) 60),(R Z5673 u106 106),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u109 Z2316 109),Z6801,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3359,(R Z7508 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R (R Z4912 u14 14) u78 78),(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨Z1639,Z6010,Z1639,Z1639⟩,⟨(R u113 Z2521 113),Z6901,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3639,(R Z7608 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3886,(R Z7745 u104 104),(R u1 Z101 1)⟩,⟨(R Z1145 u88 88),(R (R Z5128 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1940,Z6414,Z1940,Z1940⟩,⟨Z2822,(R Z7187 u64 64),Z2822,Z2822⟩⟩,⟨⟨(R u103 Z333 103),Z4322,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1354,Z5499,Z1354,Z1354⟩,⟨Z2214,(R Z6620 u104 104),Z2214,Z2214⟩,⟨(R (R u60 (R Z3077 u52 52) 60) u64 64),(R Z7341 u88 88),(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩⟩,⟨⟨Z547,(R (R Z4758 u14 14) u78 78),Z547,Z547⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5732 u106 106),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2334 45),(R Z6822 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3462,(R Z7530 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4985,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,Z6058,Z1712,Z1712⟩,⟨(R u113 Z2558 113),(R Z6975 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3689,(R Z7641 u88 88),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3761,(R (R (R Z7666 u64 64) u88 88) u104 104),(R u1 Z13 1)⟩,⟨(R Z986 u84 84),(R Z5037 u106 106),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u103 Z1798 103),Z6180,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R (R u116 Z2675 116) u124 124),(R Z7030 u64 64),(R (R u116 Z2675 116) u124 124),(R (R u116 Z2675 116) u124 124)⟩⟩,⟨⟨Z174,(R Z4096 u106 106),(R Z7781 u64 64),Z174⟩,⟨(R Z1197 u88 88),(R (R Z5153 u14 14) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z6462 u88 88) u104 104),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u116 Z2877 116),Z7241,(R u116 Z2877 116),(R u116 Z2877 116)⟩⟩,⟨⟨Z369,Z4512,Z369,Z369⟩,⟨Z1391,Z5603,Z1391,Z1391⟩,⟨(R u60 Z2248 60),Z6743,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3258,(R Z7375 u104 104),Z3258,Z3258⟩⟩,⟨⟨Z575,(R Z4836 u126 126),Z575,Z575⟩,⟨(R u29 Z1505 29),Z5807,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u16 Z2453 16),Z6846,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3539,(R Z7565 u64 64),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3824,Z7690,(R u65 Z32 65)⟩,⟨(R u29 Z1044 29),(R (R (R Z5095 u14 14) u78 78) u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1840,Z6266,Z1840,Z1840⟩,⟨Z2750,(R Z7099 u104 104),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4147 u14 14) u78 78),Z7825,(R u65 Z227 65)⟩,⟨(R u20 Z1218 20),(R (R (R Z5181 u14 14) u78 78) u126 126),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2056,Z6514,Z2056,Z2056⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7271 u64 64) u104 104),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4619,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1417 60),(R Z5648 u126 126),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6774,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3326,Z7494,Z3326,Z3326⟩⟩,⟨⟨Z601,Z4889,Z601,Z601⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5982 u88 88),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2508 113),Z6866,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3596,Z7586,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,Z7724,(R u65 Z68 65)⟩,⟨Z1118,(R (R Z5114 u14 14) u78 78),Z1118,Z1118⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6384,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2785 u126 126),Z7165,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4172 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1323,(R Z5441 u126 126),Z1323,Z1323⟩,⟨Z2162,(R Z6568 u64 64),Z2162,Z2162⟩,⟨(R Z3046 u124 124),Z7317,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z509 u106 106),Z4740,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1451,(R Z5688 u106 106),Z1451,Z1451⟩,⟨(R u109 Z2320 109),Z6807,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3382,Z7512,Z3382,Z3382⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),(R (R Z4917 u14 14) u78 78),(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R Z1655 u80 80),Z6022,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2529 49),Z6930,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3645,(R Z7617 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3994,Z7751,(R u65 Z115 65)⟩,⟨Z1154,(R (R Z5133 u14 14) u78 78),Z1154,Z1154⟩,⟨Z1949,Z6422,Z1949,Z1949⟩,⟨(R u103 Z2832 103),Z7210,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z347 u79 79),Z4366,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1358,Z5516,Z1358,Z1358⟩,⟨Z2224,Z6636,Z2224,Z2224⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7345 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z4763 u14 14) u78 78),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1487 93),Z5743,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R Z2381 u78 78) u106 106) u126 126),(R Z6827 u88 88),(R (R (R Z2381 u78 78) u106 106) u126 126),(R (R (R Z2381 u78 78) u106 106) u126 126)⟩,⟨Z3495,Z7536,Z3495,Z3495⟩⟩,⟨⟨Z908,Z4996,Z908,Z908⟩,⟨Z1736,(R Z6072 u104 104),Z1736,Z1736⟩,⟨(R u49 Z2588 49),(R (R Z6981 u64 64) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3708,(R Z7645 u88 88),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3767,(R Z7671 u88 88),(R u65 Z20 65)⟩,⟨(R u20 Z992 20),(R Z5045 u126 126),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1818,Z6192,Z1818,Z1818⟩,⟨(R (R u116 (R Z2679 u84 84) 116) u124 124),Z7082,(R (R u116 (R Z2679 u84 84) 116) u124 124),(R (R u116 (R Z2679 u84 84) 116) u124 124)⟩⟩,⟨⟨Z182,Z4119,(R Z7795 u64 64),Z182⟩,⟨Z1203,(R (R Z5159 u14 14) u78 78),Z1203,Z1203⟩,⟨Z2043,(R Z6474 u88 88),Z2043,Z2043⟩,⟨(R u113 Z2927 113),Z7250,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u16 Z373 16),(R Z4563 u106 106),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1396,Z5613,Z1396,Z1396⟩,⟨(R u60 Z2254 60),Z6753,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3263,Z7381,Z3263,Z3263⟩⟩,⟨⟨Z579,(R Z4852 u106 106),Z579,Z579⟩,⟨(R u93 Z1528 93),(R (R Z5848 u106 106) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2482 u104 104),Z6851,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3564,(R (R Z7570 u88 88) u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3829,(R Z7697 u104 104),(R u1 Z37 1)⟩,⟨(R u93 Z1082 93),(R (R (R Z5100 u14 14) u78 78) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1846,Z6350,Z1846,Z1846⟩,⟨Z2760,(R (R Z7117 u64 64) u88 88),Z2760,Z2760⟩⟩,⟨⟨Z247,(R (R Z4152 u14 14) u78 78),(R Z7831 u64 64),Z247⟩,⟨Z1254,(R (R Z5186 u14 14) u78 78),Z1254,Z1254⟩,⟨(R u109 Z2128 109),(R Z6532 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2999,Z7285,Z2999,Z2999⟩⟩,⟨⟨Z455,(R (R Z4667 u106 106) u126 126),Z455,Z455⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z5656 u106 106),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6778 u64 64),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3335,Z7499,Z3335,Z3335⟩⟩,⟨⟨Z611,Z4897,Z611,Z611⟩,⟨(R u93 Z1590 93),Z5990,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2512 113),Z6876,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3616,Z7594,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z87,Z3878,Z7734,Z87⟩,⟨Z1128,(R (R Z5118 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6396,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2808 u39 39),(R Z7176 u88 88),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R Z298 u78 78),(R (R (R Z4183 u14 14) u78 78) u126 126),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1331,Z5468,Z1331,Z1331⟩,⟨Z2199,Z6584,Z2199,Z2199⟩,⟨(R Z3050 u124 124),Z7323,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u15 Z518 15),Z4747,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5701,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2324 109),Z6811,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3413,Z7517,Z3413,Z3413⟩⟩,⟨⟨(R u16 Z794 16),Z4957,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6034,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z6950,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,⟨Z3654,Z7630,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4028,Z7761,(R u65 Z125 65)⟩,⟨Z1169,(R (R Z5138 u14 14) u78 78),Z1169,Z1169⟩,⟨(R Z1974 u104 104),Z6434,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2843,Z7217,Z2843,Z2843⟩⟩,⟨⟨Z356,Z4406,Z356,Z356⟩,⟨Z1369,Z5546,Z1369,Z1369⟩,⟨Z2235,Z6680,Z2235,Z2235⟩,⟨(R Z3180 u64 64),Z7351,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z563 u79 79),Z4799,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1491 93),(R Z5769 u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R Z6831 u104 104),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3503,(R Z7541 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R Z930 u84 84),Z5006,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1760 u106 106),Z6086,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u116 (R u113 Z2602 113) 116),Z6998,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,⟨Z3718,(R (R Z7651 u64 64) u88 88),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3810,(R (R Z7681 u64 64) u88 88),(R u65 Z24 65)⟩,⟨(R u20 Z1000 20),Z5050,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1823,Z6238,Z1823,Z1823⟩,⟨(R u113 Z2713 113),Z7086,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4134 u14 14) u78 78),(R (R Z7802 u64 64) u104 104),(R Z190 u84 84)⟩,⟨(R u20 Z1207 20),(R (R Z5164 u14 14) u78 78),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2047,(R Z6486 u88 88),Z2047,Z2047⟩,⟨(R u113 Z2939 113),Z7260,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4575,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1407,(R Z5623 u126 126),Z1407,Z1407⟩,⟨(R u60 Z2259 60),Z6759,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3310,(R Z7394 u64 64),Z3310,Z3310⟩⟩,⟨⟨(R u16 Z583 16),Z4864,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 Z1555 29),(R Z5868 u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6855 u64 64),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3575,(R Z7576 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3859,Z7703,(R u1 Z44 1)⟩,⟨Z1095,(R (R Z5104 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1853,Z6358,Z1853,Z1853⟩,⟨Z2772,(R Z7137 u104 104),Z2772,Z2772⟩⟩,⟨⟨(R Z271 u14 14),(R (R (R Z4162 u14 14) u78 78) u106 106),(R Z7848 u64 64),(R Z271 u14 14)⟩,⟨(R u93 Z1287 93),Z5420,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2151,Z6542,Z2151,Z2151⟩,⟨(R u60 Z3009 60),(R Z7308 u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z481 u14 14),(R Z4687 u126 126),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5666,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6796,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3352,(R Z7503 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4908 u14 14) u78 78),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1606,(R Z5998 u104 104),Z1606,Z1606⟩,⟨(R u113 Z2516 113),(R Z6883 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3632,Z7600,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3882,(R Z7740 u64 64),(R u1 Z91 1)⟩,⟨Z1140,(R (R Z5123 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1928,(R Z6404 u88 88),Z1928,Z1928⟩,⟨(R u103 Z2816 103),(R Z7180 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4188 u14 14) u78 78),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1345,(R Z5489 u106 106),Z1345,Z1345⟩,⟨Z2210,(R Z6610 u104 104),Z2210,Z2210⟩,⟨(R u60 Z3068 60),(R Z7332 u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z536,(R (R Z4754 u14 14) u78 78),Z536,Z536⟩,⟨(R u29 Z1470 29),Z5712,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2329,(R Z6818 u88 88),Z2329,Z2329⟩,⟨Z3425,Z7522,Z3425,Z3425⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4964 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6050,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2554 113),(R Z6963 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3671,(R (R Z7635 u88 88) u104 104),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4052 u14 14) u78 78),(R Z7768 u64 64),(R u65 Z129 65)⟩,⟨Z1173,(R (R Z5143 u14 14) u78 78),Z1173,Z1173⟩,⟨(R u103 Z2016 103),Z6444,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2861 u52 52) u64 64),(R Z7228 u88 88),(R (R Z2861 u52 52) u64 64),(R (R Z2861 u52 52) u64 64)⟩⟩,⟨⟨(R u16 Z361 16),(R Z4444 u106 106),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1381,(R Z5567 u106 106),Z1381,Z1381⟩,⟨Z2239,(R Z6708 u64 64),Z2239,Z2239⟩,⟨Z3211,Z7357,Z3211,Z3211⟩⟩,⟨⟨Z567,Z4808,Z567,Z567⟩,⟨(R u93 Z1495 93),Z5779,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2409 109),Z6836,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3510,(R (R Z7545 u64 64) u104 104),Z3510,Z3510⟩⟩,⟨⟨Z936,Z5017,Z936,Z936⟩,⟨Z1765,Z6114,Z1765,Z1765⟩,⟨(R u113 Z2612 113),(R Z7011 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3733,(R Z7657 u88 88),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3758,(R (R Z7663 u88 88) u104 104),(R u1 Z4 1)⟩,⟨(R Z983 u84 84),Z5025,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1791 u39 39),(R Z6168 u64 64),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2617 113),Z7017,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u20 Z161 20),Z4079,(R Z7774 u104 104),(R u20 Z161 20)⟩,⟨Z1193,(R (R (R Z5150 u14 14) u78 78) u106 106),Z1193,Z1193⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6456 u88 88),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u116 Z2867 116),(R (R Z7237 u64 64) u88 88),(R u116 Z2867 116),(R u116 Z2867 116)⟩⟩,⟨⟨Z366,Z4492,Z366,Z366⟩,⟨Z1388,(R Z5591 u106 106),Z1388,Z1388⟩,⟨Z2244,(R Z6723 u104 104),Z2244,Z2244⟩,⟨Z3242,(R Z7369 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u16 Z572 16),(R Z4824 u126 126),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u29 Z1501 29),(R Z5796 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6843,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3528,Z7558,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3821,(R (R Z7687 u64 64) u88 88),(R u65 Z29 65)⟩,⟨(R (R u20 Z1014 20) u52 52),(R (R Z5091 u14 14) u78 78),(R (R u20 Z1014 20) u52 52),(R (R u20 Z1014 20) u52 52)⟩,⟨Z1833,Z6256,Z1833,Z1833⟩,⟨Z2734,Z7092,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4142 u14 14) u78 78),(R (R Z7816 u64 64) u104 104),(R u1 Z195 1)⟩,⟨(R u20 Z1213 20),(R (R (R Z5177 u14 14) u78 78) u106 106),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R Z2053 u39 39),Z6496,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u60 Z2962 60),(R Z7268 u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4599,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1412,Z5643,Z1412,Z1412⟩,⟨Z2275,Z6770,Z2275,Z2275⟩,⟨Z3317,Z7491,Z3317,Z3317⟩⟩,⟨⟨Z594,Z4875,Z594,Z594⟩,⟨(R u29 Z1566 29),Z5976,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2505 49),(R Z6861 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3591,Z7581,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R (R Z7711 u64 64) u104 104),(R u65 Z65 65)⟩,⟨Z1114,(R (R Z5110 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u116 Z1864 116),(R Z6370 u104 104),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R Z2782 u126 126),(R Z7150 u104 104),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z286,(R (R Z4168 u14 14) u78 78),Z286,Z286⟩,⟨Z1316,(R Z5436 u106 106),Z1316,Z1316⟩,⟨Z2159,Z6562,Z2159,Z2159⟩,⟨Z3043,Z7313,Z3043,Z3043⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4733 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1440,Z5674,Z1440,Z1440⟩,⟨(R u109 Z2317 109),Z6803,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3372,(R Z7509 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R (R (R Z4914 u14 14) u78 78) u106 106),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨Z1645,Z6012,Z1645,Z1645⟩,⟨Z2522,(R Z6909 u104 104),Z2522,Z2522⟩,⟨Z3641,(R Z7610 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3978 u14 14) u78 78),(R Z7746 u104 104),(R u1 Z102 1)⟩,⟨Z1146,(R (R Z5129 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1943,Z6416,Z1943,Z1943⟩,⟨(R u103 Z2823 103),(R Z7203 u88 88),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u103 Z336 103),Z4334,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1355,(R Z5501 u126 126),Z1355,Z1355⟩,⟨Z2217,(R Z6624 u104 104),Z2217,Z2217⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R Z7342 u64 64) u88 88),(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩,⟨⟨Z548,(R (R Z4759 u14 14) u78 78),Z548,Z548⟩,⟨(R u93 Z1484 93),(R (R Z5736 u106 106) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2335 45),(R Z6824 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3463,(R Z7531 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4986,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1723,Z6062,Z1723,Z1723⟩,⟨Z2575,(R Z6977 u88 88),Z2575,Z2575⟩,⟨Z3690,(R (R Z7642 u64 64) u88 88),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R Z7668 u88 88),(R u1 Z15 1)⟩,⟨Z988,(R (R Z5040 u106 106) u126 126),Z988,Z988⟩,⟨(R u103 Z1808 103),Z6182,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R u116 (R Z2676 u84 84) 116) u124 124),Z7039,(R (R u116 (R Z2676 u84 84) 116) u124 124),(R (R u116 (R Z2676 u84 84) 116) u124 124)⟩⟩,⟨⟨Z176,Z4099,Z7788,Z176⟩,⟨(R Z1198 u88 88),(R (R (R Z5155 u14 14) u78 78) u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2029 103),(R (R Z6464 u88 88) u104 104),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R Z2890 u88 88) u104 104),Z7243,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u16 Z370 16),(R Z4527 u106 106),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1392,(R Z5606 u126 126),Z1392,Z1392⟩,⟨(R u60 Z2250 60),(R Z6747 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3259,(R (R Z7376 u64 64) u104 104),Z3259,Z3259⟩⟩,⟨⟨(R u16 Z576 16),(R Z4847 u126 126),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1507 29),(R Z5809 u126 126),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2456 u64 64),(R Z6847 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3540,(R Z7566 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3825,Z7694,(R u65 Z34 65)⟩,⟨(R u93 Z1070 93),(R (R Z5096 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1842 u52 52),Z6286,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2754,(R Z7106 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4148 u14 14) u78 78),(R Z7826 u64 64),(R u65 Z232 65)⟩,⟨(R u20 Z1219 20),(R (R Z5182 u14 14) u78 78),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u45 Z2084 45),Z6518,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z7273,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4651 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u20 Z1418 20),(R Z5652 u126 126),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6775,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3328,Z7496,Z3328,Z3328⟩⟩,⟨⟨Z605,Z4890,Z605,Z605⟩,⟨(R u93 Z1580 93),(R Z5984 u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2509 113),(R Z6868 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3613,Z7588,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,Z7725,(R u65 Z69 65)⟩,⟨Z1119,(R (R Z5115 u14 14) u78 78),Z1119,Z1119⟩,⟨(R u109 Z1905 109),Z6386,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2786 u126 126),(R Z7169 u64 64),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4174 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1327,Z5445,Z1327,Z1327⟩,⟨Z2189,(R Z6570 u104 104),Z2189,Z2189⟩,⟨(R Z3047 u124 124),Z7318,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4742,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5693,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2321 109),Z6808,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3384,Z7513,Z3384,Z3384⟩⟩,⟨⟨(R u16 (R u15 Z785 15) 16),(R (R (R Z4919 u14 14) u78 78) u126 126),(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6026 u64 64),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2530 49),(R Z6931 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3647,Z7624,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3998,Z7752,(R u65 Z116 65)⟩,⟨Z1155,(R (R Z5134 u14 14) u78 78),Z1155,Z1155⟩,⟨(R Z1971 u104 104),Z6424,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u103 Z2833 103),Z7212,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z353,Z4370,Z353,Z353⟩,⟨Z1359,Z5537,Z1359,Z1359⟩,⟨Z2225,Z6646,Z2225,Z2225⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7346,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z4764 u14 14) u78 78),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1488 93),Z5746,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2382,(R (R Z6828 u64 64) u88 88),Z2382,Z2382⟩,⟨Z3496,Z7537,Z3496,Z3496⟩⟩,⟨⟨Z926,Z4997,Z926,Z926⟩,⟨Z1737,Z6074,Z1737,Z1737⟩,⟨(R u49 Z2589 49),Z6987,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3710,(R Z7647 u88 88),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3769,(R (R Z7672 u64 64) u88 88),(R u65 Z21 65)⟩,⟨(R u20 Z994 20),Z5046,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1819,Z6194,Z1819,Z1819⟩,⟨(R (R u116 (R Z2680 u84 84) 116) u124 124),(R Z7083 u88 88),(R (R u116 (R Z2680 u84 84) 116) u124 124),(R (R u116 (R Z2680 u84 84) 116) u124 124)⟩⟩,⟨⟨Z185,(R (R Z4130 u14 14) u78 78),(R Z7798 u104 104),Z185⟩,⟨Z1204,(R (R Z5160 u14 14) u78 78),Z1204,Z1204⟩,⟨Z2044,(R Z6476 u88 88),Z2044,Z2044⟩,⟨(R u113 Z2928 113),Z7254,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z380,Z4566,Z380,Z380⟩,⟨Z1401,(R Z5615 u126 126),Z1401,Z1401⟩,⟨(R u60 Z2256 60),Z6755,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3298,Z7390,Z3298,Z3298⟩⟩,⟨⟨Z580,Z4854,Z580,Z580⟩,⟨(R u93 Z1531 93),Z5856,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6852,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3566,(R Z7571 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,Z7698,(R u1 Z39 1)⟩,⟨(R u93 Z1083 93),(R (R Z5101 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u116 Z1847 116),Z6352,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2763,(R Z7120 u104 104),Z2763,Z2763⟩⟩,⟨⟨Z263,(R (R Z4154 u14 14) u78 78),Z7844,Z263⟩,⟨(R u29 Z1255 29),(R (R (R Z5188 u14 14) u78 78) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2133 u106 106),Z6536,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u60 Z3005 60),(R Z7286 u64 64),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z459,(R (R Z4668 u106 106) u126 126),Z459,Z459⟩,⟨(R u60 Z1423 60),Z5657,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2297 45),Z6793,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3339,(R Z7500 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R Z612 u80 80),(R Z4899 u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1592 93),Z5992,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2513 113),(R Z6877 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3617,Z7595,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z88,Z3879,Z7736,Z88⟩,⟨Z1131,(R (R (R Z5120 u14 14) u78 78) u106 106),Z1131,Z1131⟩,⟨(R u109 Z1917 109),(R Z6398 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2810 u39 39),Z7177,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z299 u78 78),(R (R (R Z4184 u14 14) u78 78) u126 126),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1333,(R Z5474 u106 106),Z1333,Z1333⟩,⟨Z2204,(R Z6598 u64 64),Z2204,Z2204⟩,⟨(R u60 Z3055 60),(R Z7324 u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4749 u126 126),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5704,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2325 109),Z6813,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3417,Z7518,Z3417,Z3417⟩⟩,⟨⟨(R u16 Z795 16),(R Z4959 u106 106),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6038,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z6951 u104 104),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,⟨Z3656,(R Z7631 u64 64),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4034,(R Z7762 u64 64),(R u65 Z126 65)⟩,⟨Z1170,(R (R Z5139 u14 14) u78 78),Z1170,Z1170⟩,⟨Z1975,Z6436,Z1975,Z1975⟩,⟨Z2844,(R Z7219 u104 104),Z2844,Z2844⟩⟩,⟨⟨Z357,Z4418,Z357,Z357⟩,⟨Z1370,(R Z5549 u126 126),Z1370,Z1370⟩,⟨Z2236,Z6682,Z2236,Z2236⟩,⟨(R Z3181 u64 64),Z7353,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z564 u79 79),Z4802,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1492 93),(R (R Z5772 u106 106) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2394 45),Z6832,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3505,(R Z7542 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R Z931 u84 84),(R Z5014 u106 106),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1761,Z6090,Z1761,Z1761⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z7000 u64 64),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,⟨Z3719,(R (R Z7652 u88 88) u104 104),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,(R Z7683 u88 88),(R u65 Z25 65)⟩,⟨(R u20 Z1001 20),(R Z5052 u126 126),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1825,Z6240,Z1825,Z1825⟩,⟨(R u113 Z2714 113),(R Z7087 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4135 u14 14) u78 78),(R Z7809 u104 104),(R Z191 u84 84)⟩,⟨(R u20 Z1208 20),(R (R (R Z5172 u14 14) u78 78) u106 106),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2049,(R Z6488 u88 88),Z2049,Z2049⟩,⟨Z2942,Z7262,Z2942,Z2942⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4583 u126 126),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1408,(R Z5632 u106 106),Z1408,Z1408⟩,⟨(R u60 Z2261 60),Z6761,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R Z3311 u124 124) u126 126),Z7395,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z584 16),(R Z4869 u106 106),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5954,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6856 u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3577,(R (R Z7577 u64 64) u88 88),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,(R Z7704 u64 64),(R u1 Z45 1)⟩,⟨Z1101,(R (R Z5105 u14 14) u78 78),Z1101,Z1101⟩,⟨(R u116 Z1854 116),Z6360,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2773,Z7140,Z2773,Z2773⟩⟩,⟨⟨(R Z273 u14 14),(R (R (R Z4163 u14 14) u78 78) u106 106),(R Z7852 u64 64),(R Z273 u14 14)⟩,⟨(R u93 Z1292 93),Z5422,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2152,Z6544,Z2152,Z2152⟩,⟨Z3018,Z7309,Z3018,Z3018⟩⟩,⟨⟨Z483,Z4691,Z483,Z483⟩,⟨(R u60 Z1429 60),Z5667,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2313 109),Z6797,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3353,(R (R Z7504 u88 88) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4909 u14 14) u78 78),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u16 Z1620 16),(R Z6000 u104 104),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2517 113),Z6887,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3633,Z7603,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3883,(R Z7741 u104 104),(R u1 Z92 1)⟩,⟨(R Z1142 u88 88),(R (R (R Z5125 u14 14) u78 78) u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1930,Z6406,Z1930,Z1930⟩,⟨Z2817,Z7181,Z2817,Z2817⟩⟩,⟨⟨Z329,Z4314,Z329,Z329⟩,⟨Z1347,(R (R Z5492 u106 106) u126 126),Z1347,Z1347⟩,⟨Z2211,(R Z6612 u104 104),Z2211,Z2211⟩,⟨(R (R u60 (R Z3073 u52 52) 60) u64 64),(R Z7334 u88 88),(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩⟩,⟨⟨Z541,(R (R Z4755 u14 14) u78 78),Z541,Z541⟩,⟨(R u29 Z1473 29),(R Z5718 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2330 45),(R Z6819 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3427,(R Z7523 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4966,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6052,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2555 113),(R Z6971 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3674,(R Z7636 u88 88),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4062,(R Z7769 u104 104),(R u65 Z130 65)⟩,⟨Z1186,(R (R Z5144 u14 14) u78 78),Z1186,Z1186⟩,⟨(R u103 Z2019 103),(R Z6448 u64 64),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R Z2862 u52 52) u64 64),(R (R Z7230 u88 88) u104 104),(R (R Z2862 u52 52) u64 64),(R (R Z2862 u52 52) u64 64)⟩⟩,⟨⟨(R u16 Z362 16),(R Z4462 u126 126),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1382,Z5577,Z1382,Z1382⟩,⟨Z2240,(R Z6710 u64 64),Z2240,Z2240⟩,⟨(R Z3233 u64 64),Z7360,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z568,Z4809,Z568,Z568⟩,⟨(R u93 Z1496 93),(R Z5781 u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6838 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3512,Z7547,Z3512,Z3512⟩⟩,⟨⟨(R u20 Z941 20),(R Z5019 u126 126),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1786 u39 39),Z6116,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2613 113),(R Z7012 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3735,(R Z7658 u88 88),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,(R (R Z7664 u88 88) u104 104),(R u1 Z5 1)⟩,⟨(R Z984 u84 84),(R Z5027 u126 126),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u103 Z1796 103),Z6170,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u116 Z2660 116),(R Z7021 u64 64),(R u116 Z2660 116),(R u116 Z2660 116)⟩⟩,⟨⟨Z163,(R Z4094 u106 106),(R (R Z7775 u64 64) u104 104),Z163⟩,⟨(R Z1195 u88 88),(R (R Z5151 u14 14) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6458 u88 88),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2868,Z7238,Z2868,Z2868⟩⟩,⟨⟨(R u16 Z367 16),Z4494,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1389,Z5593,Z1389,Z1389⟩,⟨(R u60 Z2245 60),(R Z6736 u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3244,(R Z7370 u104 104),Z3244,Z3244⟩⟩,⟨⟨Z573,(R Z4831 u106 106),Z573,Z573⟩,⟨(R u29 Z1502 29),(R (R Z5800 u106 106) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,Z6844,Z2435,Z2435⟩,⟨Z3531,Z7559,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3822,Z7688,(R u65 Z30 65)⟩,⟨(R (R u20 Z1015 20) u52 52),(R (R Z5092 u14 14) u78 78),(R (R u20 Z1015 20) u52 52),(R (R u20 Z1015 20) u52 52)⟩,⟨Z1836,Z6258,Z1836,Z1836⟩,⟨Z2748,Z7093,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4144 u14 14) u78 78),(R (R Z7817 u64 64) u104 104),(R u65 Z221 65)⟩,⟨(R u20 Z1214 20),(R (R Z5178 u14 14) u78 78),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R Z2054 u39 39),Z6500,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2965,(R Z7269 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z420 1),Z4608,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1413,(R Z5645 u126 126),Z1413,Z1413⟩,⟨Z2277,(R Z6771 u104 104),Z2277,Z2277⟩,⟨Z3318,Z7492,Z3318,Z3318⟩⟩,⟨⟨Z599,(R Z4883 u106 106),Z599,Z599⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5978,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2506 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3593,Z7583,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,Z7713,(R u65 Z66 65)⟩,⟨Z1116,(R (R Z5111 u14 14) u78 78),Z1116,Z1116⟩,⟨(R Z1866 u104 104),Z6376,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2783,(R (R Z7151 u64 64) u104 104),Z2783,Z2783⟩⟩,⟨⟨Z289,(R (R Z4170 u14 14) u78 78),Z289,Z289⟩,⟨Z1321,Z5438,Z1321,Z1321⟩,⟨Z2160,Z6563,Z2160,Z2160⟩,⟨Z3044,Z7315,Z3044,Z3044⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4736,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨Z1442,(R Z5678 u126 126),Z1442,Z1442⟩,⟨(R u109 Z2318 109),(R Z6805 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3373,(R Z7510 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u16 (R u15 Z782 15) 16),(R (R Z4915 u14 14) u78 78),(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6014,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2527 49),Z6918,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3642,(R (R Z7611 u64 64) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3979 u14 14) u78 78),(R (R Z7747 u64 64) u104 104),(R u1 Z103 1)⟩,⟨(R Z1147 u88 88),(R (R (R Z5131 u14 14) u78 78) u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1945,(R Z6418 u104 104),Z1945,Z1945⟩,⟨(R u103 Z2827 103),Z7206,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u103 Z342 103),Z4336,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1356,Z5502,Z1356,Z1356⟩,⟨Z2220,(R (R Z6626 u64 64) u104 104),Z2220,Z2220⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7343,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z554,(R (R (R Z4761 u14 14) u78 78) u106 106),Z554,Z554⟩,⟨(R u93 Z1485 93),Z5738,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2337 45),(R Z6825 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3465,Z7532,Z3465,Z3465⟩⟩,⟨⟨Z883,(R Z4989 u126 126),Z883,Z883⟩,⟨Z1733,Z6064,Z1733,Z1733⟩,⟨(R u49 Z2586 49),(R Z6979 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3691,(R Z7643 u88 88),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R Z7669 u88 88),(R u1 Z18 1)⟩,⟨(R u20 Z990 20),Z5042,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u103 Z1809 103),(R Z6186 u88 88),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u116 (R Z2677 u84 84) 116),Z7054,(R u116 (R Z2677 u84 84) 116),(R u116 (R Z2677 u84 84) 116)⟩⟩,⟨⟨Z178,(R Z4115 u126 126),Z7789,Z178⟩,⟨(R Z1199 u88 88),(R (R Z5156 u14 14) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2041,(R Z6466 u88 88),Z2041,Z2041⟩,⟨(R u49 Z2895 49),Z7245,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 Z371 16),Z4531,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1394,(R Z5610 u106 106),Z1394,Z1394⟩,⟨(R u60 Z2252 60),Z6748,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3260,Z7378,Z3260,Z3260⟩⟩,⟨⟨(R u16 Z577 16),Z4848,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1509 29),(R Z5838 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2467,(R Z6848 u104 104),Z2467,Z2467⟩,⟨Z3550,(R Z7567 u88 88),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z35,Z3826,Z7695,Z35⟩,⟨(R u93 Z1076 93),(R (R Z5097 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1843 u52 52),Z6288,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2757,(R Z7107 u88 88),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4150 u14 14) u78 78),Z7828,(R u65 Z233 65)⟩,⟨(R u20 Z1220 20),(R (R Z5183 u14 14) u78 78),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u109 Z2121 109),Z6524,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2996 u106 106) u124 124),Z7275,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4659 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1420 60),Z5653,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6776,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3331,Z7497,Z3331,Z3331⟩⟩,⟨⟨Z606,Z4894,Z606,Z606⟩,⟨(R u93 Z1581 93),Z5986,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2510 113),Z6874,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3614,(R Z7589 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R Z7726 u64 64),(R u65 Z70 65)⟩,⟨Z1121,(R (R Z5116 u14 14) u78 78),Z1121,Z1121⟩,⟨(R u109 Z1906 109),Z6388,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2787,Z7170,Z2787,Z2787⟩⟩,⟨⟨Z296,(R (R Z4175 u14 14) u78 78),Z296,Z296⟩,⟨Z1329,Z5449,Z1329,Z1329⟩,⟨Z2197,(R Z6572 u104 104),Z2197,Z2197⟩,⟨(R Z3048 u124 124),(R Z7319 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),(R Z4744 u106 106),(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨(R Z1462 u124 124),Z5694,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2322 109),Z6809,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3385,(R Z7514 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u16 (R u15 Z786 15) 16),(R (R Z4920 u14 14) u78 78),(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6028 u64 64),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),(R Z6947 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3649,Z7625,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4009,(R Z7753 u64 64),(R u65 Z117 65)⟩,⟨Z1158,(R (R (R Z5136 u14 14) u78 78) u126 126),Z1158,Z1158⟩,⟨(R Z1972 u104 104),Z6430,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2835,(R Z7214 u64 64),Z2835,Z2835⟩⟩,⟨⟨Z354,Z4374,Z354,Z354⟩,⟨Z1360,Z5541,Z1360,Z1360⟩,⟨Z2229,(R Z6652 u64 64),Z2229,Z2229⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7348,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z561 u79 79),(R (R (R Z4766 u14 14) u78 78) u126 126),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1489 93),(R Z5754 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2383 45),Z6829,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3500,(R Z7538 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z927,(R Z5000 u126 126),Z927,Z927⟩,⟨Z1751,Z6082,Z1751,Z1751⟩,⟨(R u49 Z2590 49),(R Z6993 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3712,(R Z7649 u88 88),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3773,(R Z7679 u88 88),(R u65 Z22 65)⟩,⟨(R u20 Z995 20),Z5047,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1820,Z6224,Z1820,Z1820⟩,⟨(R u49 Z2682 49),Z7084,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4131 u14 14) u78 78),(R Z7800 u104 104),(R Z188 u84 84)⟩,⟨Z1205,(R (R Z5161 u14 14) u78 78),Z1205,Z1205⟩,⟨Z2045,(R Z6480 u88 88),Z2045,Z2045⟩,⟨(R u113 Z2933 113),(R Z7256 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4567,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1404,Z5616,Z1404,Z1404⟩,⟨Z2257,(R Z6756 u104 104),Z2257,Z2257⟩,⟨Z3299,(R Z7391 u64 64),Z3299,Z3299⟩⟩,⟨⟨Z581,(R Z4861 u106 106),Z581,Z581⟩,⟨Z1553,Z5859,Z1553,Z1553⟩,⟨(R Z2484 u80 80),Z6853,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3568,(R Z7573 u88 88),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,Z7700,(R u1 Z40 1)⟩,⟨(R u93 Z1088 93),(R (R Z5102 u14 14) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1848,(R Z6354 u88 88),Z1848,Z1848⟩,⟨Z2764,Z7132,Z2764,Z2764⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4155 u14 14) u78 78),Z7846,(R Z269 u14 14)⟩,⟨(R u93 Z1281 93),(R (R Z5189 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2145,(R Z6538 u104 104),Z2145,Z2145⟩,⟨(R u60 Z3006 60),(R Z7291 u64 64),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z475,(R Z4671 u106 106),Z475,Z475⟩,⟨(R u20 Z1424 20),Z5658,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2298 45),(R Z6794 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3341,(R Z7501 u88 88),Z3341,Z3341⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4906 u14 14) u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1594 93),Z5994,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2514 113),Z6881,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3619,(R Z7596 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3880,Z7738,(R u1 Z89 1)⟩,⟨Z1138,(R (R Z5121 u14 14) u78 78),Z1138,Z1138⟩,⟨Z1924,(R Z6400 u64 64),Z1924,Z1924⟩,⟨(R Z2811 u39 39),Z7178,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z300,(R (R Z4186 u14 14) u78 78),Z300,Z300⟩,⟨Z1335,Z5476,Z1335,Z1335⟩,⟨Z2207,(R Z6600 u64 64),Z2207,Z2207⟩,⟨(R u60 Z3056 60),Z7327,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u15 Z530 15),Z4750,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u29 Z1468 29),(R Z5707 u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2326 109),Z6815,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3422,Z7519,Z3422,Z3422⟩⟩,⟨⟨(R u16 Z796 16),Z4960,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6046,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6952,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,⟨Z3658,(R Z7632 u64 64),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4050 u14 14) u78 78),Z7766,(R u65 Z127 65)⟩,⟨Z1171,(R (R (R Z5141 u14 14) u78 78) u106 106),Z1171,Z1171⟩,⟨(R Z1976 u104 104),Z6438,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2850,Z7224,Z2850,Z2850⟩⟩,⟨⟨Z359,Z4422,Z359,Z359⟩,⟨Z1376,Z5550,Z1376,Z1376⟩,⟨Z2237,Z6684,Z2237,Z2237⟩,⟨(R Z3182 u64 64),(R Z7354 u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z565,Z4803,Z565,Z565⟩,⟨(R u93 Z1493 93),Z5774,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6834,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3506,(R Z7543 u104 104),Z3506,Z3506⟩⟩,⟨⟨(R Z932 u84 84),Z5015,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1762 u106 106),Z6094,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z7004,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,⟨Z3722,(R Z7653 u88 88),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3816,(R (R Z7684 u64 64) u88 88),(R u65 Z26 65)⟩,⟨(R u20 Z1003 20),(R (R Z5088 u14 14) u78 78),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1827,(R Z6246 u88 88),Z1827,Z1827⟩,⟨(R u113 Z2719 113),Z7088,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4138 u14 14) u78 78),(R Z7810 u104 104),(R Z192 u84 84)⟩,⟨Z1210,(R (R (R Z5173 u14 14) u78 78) u106 106),Z1210,Z1210⟩,⟨Z2050,(R (R Z6490 u64 64) u88 88),Z2050,Z2050⟩,⟨Z2946,(R Z7264 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4587,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1409,(R Z5633 u106 106),Z1409,Z1409⟩,⟨(R u60 Z2262 60),(R Z6763 u64 64),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R Z3312 u124 124) u126 126),(R Z7397 u64 64),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨Z585,Z4870,Z585,Z585⟩,⟨(R u29 Z1557 29),Z5962,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2490 49),(R Z6858 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3578,Z7578,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R Z7705 u104 104),(R u65 Z62 65)⟩,⟨Z1107,(R (R Z5106 u14 14) u78 78),Z1107,Z1107⟩,⟨(R u116 Z1858 116),Z6362,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2776,(R Z7147 u104 104),Z2776,Z2776⟩⟩,⟨⟨Z276,(R (R (R Z4164 u14 14) u78 78) u106 106),Z276,Z276⟩,⟨(R u93 Z1299 93),Z5426,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2156,Z6550,Z2156,Z2156⟩,⟨Z3037,Z7310,Z3037,Z3037⟩⟩,⟨⟨(R Z485 u14 14),Z4692,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5668,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u109 Z2314 109),(R Z6798 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3355,(R Z7505 u88 88),Z3355,Z3355⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4910 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u16 Z1623 16),Z6002,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2518 113),(R Z6889 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3635,(R Z7604 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3884,(R Z7743 u104 104),(R u1 Z99 1)⟩,⟨(R Z1143 u88 88),(R (R Z5126 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1936,Z6410,Z1936,Z1936⟩,⟨(R u103 Z2819 103),Z7183,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u103 Z330 103),Z4316,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1348,Z5494,Z1348,Z1348⟩,⟨Z2212,(R Z6614 u104 104),Z2212,Z2212⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R Z7335 u88 88) u104 104),(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩⟩,⟨⟨Z542,(R (R Z4756 u14 14) u78 78),Z542,Z542⟩,⟨(R u29 Z1474 29),Z5719,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2331 45),(R Z6820 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3437,Z7524,Z3437,Z3437⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4977 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6054 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6973 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3675,(R Z7638 u88 88),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z139,Z4066,(R Z7771 u104 104),Z139⟩,⟨Z1187,(R (R (R Z5146 u14 14) u78 78) u126 126),Z1187,Z1187⟩,⟨(R u103 Z2021 103),(R Z6450 u88 88),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2864 u64 64),(R Z7231 u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z363,(R Z4464 u126 126),Z363,Z363⟩,⟨Z1383,(R Z5579 u126 126),Z1383,Z1383⟩,⟨Z2241,(R Z6712 u64 64),Z2241,Z2241⟩,⟨(R Z3234 u64 64),(R Z7361 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z569,(R Z4811 u126 126),Z569,Z569⟩,⟨(R u93 Z1497 93),Z5782,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2411 109),Z6839,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3514,Z7549,Z3514,Z3514⟩⟩,⟨⟨Z962,Z5020,Z962,Z962⟩,⟨(R Z1787 u39 39),(R Z6122 u88 88),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2614 113),(R Z7013 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3737,(R (R Z7659 u64 64) u88 88),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3760,(R (R Z7665 u88 88) u104 104),(R u1 Z8 1)⟩,⟨(R Z985 u84 84),(R Z5036 u106 106),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u103 Z1797 103),Z6178,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u116 Z2666 116),Z7029,(R u116 Z2666 116),(R u116 Z2666 116)⟩⟩,⟨⟨Z172,(R Z4095 u106 106),Z7779,Z172⟩,⟨(R Z1196 u88 88),(R (R Z5152 u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6460 u88 88),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u116 Z2871 116),(R Z7240 u104 104),(R u116 Z2871 116),(R u116 Z2871 116)⟩⟩,⟨⟨(R u16 Z368 16),Z4510,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1390,(R Z5601 u106 106),Z1390,Z1390⟩,⟨Z2246,(R Z6740 u104 104),Z2246,Z2246⟩,⟨Z3246,(R Z7372 u104 104),Z3246,Z3246⟩⟩,⟨⟨Z574,Z4833,Z574,Z574⟩,⟨(R u29 Z1504 29),(R Z5801 u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u16 Z2450 16),Z6845,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3536,Z7564,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R Z7689 u104 104),(R u65 Z31 65)⟩,⟨Z1042,(R (R Z5093 u14 14) u78 78),Z1042,Z1042⟩,⟨(R Z1839 u52 52),(R Z6262 u104 104),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2749,(R Z7094 u64 64),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4146 u14 14) u78 78),Z7824,(R u65 Z226 65)⟩,⟨Z1216,(R (R Z5179 u14 14) u78 78),Z1216,Z1216⟩,⟨(R Z2055 u39 39),(R Z6504 u104 104),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z7270 u104 104),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4615 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1415 20),Z5646,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2286,Z6772,Z2286,Z2286⟩,⟨Z3319,(R Z7493 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z600,(R (R Z4887 u106 106) u126 126),Z600,Z600⟩,⟨(R u29 Z1568 29),Z5980,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2507 113),Z6864,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3594,Z7585,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,Z7714,(R u65 Z67 65)⟩,⟨Z1117,(R (R (R Z5113 u14 14) u78 78) u126 126),Z1117,Z1117⟩,⟨Z1871,Z6382,Z1871,Z1871⟩,⟨(R Z2784 u126 126),Z7155,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z292,(R (R Z4171 u14 14) u78 78),Z292,Z292⟩,⟨Z1322,Z5439,Z1322,Z1322⟩,⟨Z2161,(R Z6566 u64 64),Z2161,Z2161⟩,⟨Z3045,Z7316,Z3045,Z3045⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z4739,(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨Z1445,Z5679,Z1445,Z1445⟩,⟨(R u109 Z2319 109),(R Z6806 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3375,(R (R Z7511 u64 64) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),(R (R Z4916 u14 14) u78 78),(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R Z1654 u88 88),Z6016,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2528 49),(R Z6924 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3644,Z7615,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3980 u14 14) u78 78),Z7749,(R u1 Z104 1)⟩,⟨Z1148,(R (R Z5132 u14 14) u78 78),Z1148,Z1148⟩,⟨Z1946,(R Z6420 u104 104),Z1946,Z1946⟩,⟨(R u103 Z2830 103),(R Z7207 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4362 u126 126),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1357,(R Z5508 u126 126),Z1357,Z1357⟩,⟨Z2223,(R (R Z6628 u64 64) u104 104),Z2223,Z2223⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7344,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z558,(R (R Z4762 u14 14) u78 78),Z558,Z558⟩,⟨(R u93 Z1486 93),Z5742,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2357 109),(R Z6826 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3489,Z7534,Z3489,Z3489⟩⟩,⟨⟨(R u20 Z894 20),Z4991,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1735,(R Z6070 u104 104),Z1735,Z1735⟩,⟨(R u49 Z2587 49),(R Z6980 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3707,(R (R Z7644 u88 88) u104 104),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3765,(R Z7670 u88 88),(R u65 Z19 65)⟩,⟨(R u20 Z991 20),Z5043,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1815,(R Z6188 u88 88),Z1815,Z1815⟩,⟨(R (R u116 (R Z2678 u84 84) 116) u124 124),(R Z7060 u104 104),(R (R u116 (R Z2678 u84 84) 116) u124 124),(R (R u116 (R Z2678 u84 84) 116) u124 124)⟩⟩,⟨⟨Z180,Z4118,Z7794,Z180⟩,⟨(R u20 Z1202 20),(R (R (R Z5158 u14 14) u78 78) u106 106),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2042,(R Z6468 u88 88),Z2042,Z2042⟩,⟨(R u113 Z2921 113),(R Z7249 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z372,Z4536,Z372,Z372⟩,⟨Z1395,Z5612,Z1395,Z1395⟩,⟨Z2253,(R Z6752 u88 88),Z2253,Z2253⟩,⟨Z3261,Z7380,Z3261,Z3261⟩⟩,⟨⟨(R u16 Z578 16),Z4850,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1527 93),(R (R Z5845 u106 106) u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2473,Z6849,Z2473,Z2473⟩,⟨Z3563,(R Z7568 u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3827,(R Z7696 u64 64),(R u1 Z36 1)⟩,⟨(R u93 Z1077 93),(R (R Z5098 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1844 u52 52),(R Z6292 u64 64),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2758,(R (R Z7110 u88 88) u104 104),Z2758,Z2758⟩⟩,⟨⟨Z244,(R (R Z4151 u14 14) u78 78),Z7830,Z244⟩,⟨Z1225,(R (R (R Z5185 u14 14) u78 78) u126 126),Z1225,Z1225⟩,⟨(R u109 Z2122 109),(R Z6530 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7284,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4666 u106 106) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1421 20),Z5654,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R Z2293 u124 124),Z6777,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3333,Z7498,Z3333,Z3333⟩⟩,⟨⟨Z607,(R Z4896 u126 126),Z607,Z607⟩,⟨(R u93 Z1583 93),Z5988,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2511 113),Z6875,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3615,Z7590,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,(R Z7733 u104 104),(R u65 Z71 65)⟩,⟨Z1127,(R (R Z5117 u14 14) u78 78),Z1127,Z1127⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6392,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2796,Z7174,Z2796,Z2796⟩⟩,⟨⟨(R Z297 u78 78),(R (R (R Z4182 u14 14) u78 78) u126 126),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1330,Z5464,Z1330,Z1330⟩,⟨Z2198,Z6576,Z2198,Z2198⟩,⟨(R Z3049 u124 124),(R Z7320 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z512,Z4745,Z512,Z512⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5700 u126 126),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2323 109),(R Z6810 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3390,Z7515,Z3390,Z3390⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4953,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6030,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u116 (R u113 Z2549 113) 116),Z6948,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,⟨Z3651,(R Z7629 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4024 u106 106),Z7760,(R u65 Z118 65)⟩,⟨Z1167,(R (R Z5137 u14 14) u78 78),Z1167,Z1167⟩,⟨(R Z1973 u104 104),Z6432,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2840,(R Z7215 u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u16 Z355 16),Z4378,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1368,(R Z5544 u106 106),Z1368,Z1368⟩,⟨Z2231,Z6674,Z2231,Z2231⟩,⟨(R Z3179 u64 64),Z7349,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z562,(R (R Z4767 u14 14) u78 78),Z562,Z562⟩,⟨(R u93 Z1490 93),(R Z5768 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2385 45),Z6830,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3501,(R Z7539 u104 104),Z3501,Z3501⟩⟩,⟨⟨Z929,(R Z5005 u106 106),Z929,Z929⟩,⟨(R Z1759 u106 106),Z6084,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2591 49),Z6994,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3716,(R Z7650 u88 88),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3774,(R Z7680 u88 88),(R u65 Z23 65)⟩,⟨(R u20 Z997 20),(R Z5049 u126 126),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1822,(R Z6232 u64 64),Z1822,Z1822⟩,⟨(R u113 Z2708 113),Z7085,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z189,(R (R Z4132 u14 14) u78 78),(R Z7801 u104 104),Z189⟩,⟨(R u20 Z1206 20),(R (R (R Z5163 u14 14) u78 78) u126 126),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2046,(R Z6484 u88 88),Z2046,Z2046⟩,⟨(R u113 Z2934 113),(R Z7257 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4572,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1406,Z5621,Z1406,Z1406⟩,⟨(R u60 Z2258 60),Z6757,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3300,Z7393,Z3300,Z3300⟩⟩,⟨⟨(R u16 Z582 16),Z4863,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1554 29),(R Z5864 u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6854,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3572,(R Z7575 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,Z7702,(R u1 Z42 1)⟩,⟨Z1091,(R (R Z5103 u14 14) u78 78),Z1091,Z1091⟩,⟨(R u116 Z1852 116),(R Z6356 u88 88),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2770,(R Z7136 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z270,(R (R Z4156 u14 14) u78 78),(R Z7847 u64 64),Z270⟩,⟨(R u93 Z1286 93),(R (R (R Z5192 u14 14) u78 78) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2150,(R Z6540 u104 104),Z2150,Z2150⟩,⟨(R u60 Z3007 60),Z7307,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z479,Z4679,Z479,Z479⟩,⟨(R u60 Z1426 60),Z5662,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2306 45),Z6795,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3351,(R Z7502 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4907 u14 14) u78 78),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1604 u79 79),Z5996,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2515 113),(R Z6882 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3620,(R Z7597 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3881,Z7739,(R u1 Z90 1)⟩,⟨Z1139,(R (R Z5122 u14 14) u78 78),Z1139,Z1139⟩,⟨Z1925,(R Z6402 u88 88),Z1925,Z1925⟩,⟨Z2815,Z7179,Z2815,Z2815⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4187 u14 14) u78 78),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1344,Z5480,Z1344,Z1344⟩,⟨Z2209,(R Z6604 u104 104),Z2209,Z2209⟩,⟨(R u60 Z3062 60),Z7330,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4753 u14 14) u78 78),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 Z1469 29),(R Z5710 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2328 109),(R Z6817 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3424,Z7520,Z3424,Z3424⟩⟩,⟨⟨(R u16 Z797 16),Z4961,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6048,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2553 113),Z6956,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3660,(R Z7633 u88 88),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4051 u14 14) u78 78),(R Z7767 u64 64),(R u65 Z128 65)⟩,⟨Z1172,(R (R Z5142 u14 14) u78 78),Z1172,Z1172⟩,⟨(R u103 Z2015 103),Z6440,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2856,(R Z7227 u88 88),Z2856,Z2856⟩⟩,⟨⟨Z360,(R Z4442 u106 106),Z360,Z360⟩,⟨Z1380,(R Z5552 u106 106),Z1380,Z1380⟩,⟨Z2238,Z6694,Z2238,Z2238⟩,⟨Z3183,Z7355,Z3183,Z3183⟩⟩,⟨⟨(R u16 Z566 16),Z4804,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1494 93),(R Z5777 u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6835,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3508,(R Z7544 u104 104),Z3508,Z3508⟩⟩,⟨⟨(R Z933 u84 84),Z5016,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1763 u106 106),(R Z6098 u64 64),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z7009 u104 104),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,⟨Z3729,(R Z7655 u88 88),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3817,(R Z7685 u88 88),(R u65 Z27 65)⟩,⟨(R u20 Z1006 20),(R (R Z5089 u14 14) u78 78),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1829,(R Z6248 u88 88),Z1829,Z1829⟩,⟨(R u113 Z2720 113),Z7090,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4139 u14 14) u78 78),(R (R Z7811 u64 64) u104 104),(R Z193 u84 84)⟩,⟨Z1211,(R (R (R Z5174 u14 14) u78 78) u106 106),Z1211,Z1211⟩,⟨(R Z2051 u39 39),(R (R Z6492 u64 64) u88 88),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u60 Z2958 60),(R Z7265 u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4595 u106 106),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1410,(R Z5637 u106 106),Z1410,Z1410⟩,⟨Z2264,Z6768,Z2264,Z2264⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7489 u88 88),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨Z589,Z4872,Z589,Z589⟩,⟨(R u29 Z1564 29),Z5966,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2491 49),(R Z6859 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3579,Z7579,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,(R Z7709 u104 104),(R u65 Z63 65)⟩,⟨Z1108,(R (R (R Z5108 u14 14) u78 78) u106 106),Z1108,Z1108⟩,⟨Z1859,Z6364,Z1859,Z1859⟩,⟨Z2779,(R Z7148 u104 104),Z2779,Z2779⟩⟩,⟨⟨Z277,(R (R Z4166 u14 14) u78 78),Z277,Z277⟩,⟨Z1304,Z5432,Z1304,Z1304⟩,⟨Z2157,Z6552,Z2157,Z2157⟩,⟨Z3038,Z7311,Z3038,Z3038⟩⟩,⟨⟨Z488,(R Z4715 u126 126),Z488,Z488⟩,⟨(R u60 Z1432 60),(R Z5670 u126 126),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2315 109),Z6799,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3357,(R Z7507 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4911 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1628 u64 64),Z6004,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2519 113),(R Z6893 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3637,(R Z7605 u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3885,(R Z7744 u104 104),(R u1 Z100 1)⟩,⟨(R Z1144 u88 88),(R (R Z5127 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1937,Z6412,Z1937,Z1937⟩,⟨(R u103 Z2821 103),Z7185,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z332,Z4318,Z332,Z332⟩,⟨Z1349,(R Z5497 u126 126),Z1349,Z1349⟩,⟨Z2213,(R Z6616 u104 104),Z2213,Z2213⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7336 u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z546,(R (R Z4757 u14 14) u78 78),Z546,Z546⟩,⟨(R u29 Z1477 29),(R Z5723 u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2332 45),(R (R Z6821 u88 88) u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3460,Z7528,Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4980,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6056 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2557 113),(R (R Z6974 u88 88) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3677,(R Z7640 u88 88),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z141,Z4070,(R Z7772 u104 104),Z141⟩,⟨Z1190,(R (R Z5147 u14 14) u78 78),Z1190,Z1190⟩,⟨(R u103 Z2022 103),(R Z6452 u88 88),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2865 u52 52) u64 64),(R Z7233 u88 88),(R (R Z2865 u52 52) u64 64),(R (R Z2865 u52 52) u64 64)⟩⟩,⟨⟨(R u16 Z364 16),Z4466,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1384,Z5580,Z1384,Z1384⟩,⟨Z2242,Z6713,Z2242,Z2242⟩,⟨(R Z3235 u64 64),(R Z7362 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u16 Z570 16),Z4815,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1499 93),(R Z5784 u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6840 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3515,Z7550,Z3515,Z3515⟩⟩,⟨⟨Z979,(R Z5022 u106 106),Z979,Z979⟩,⟨(R Z1788 u39 39),Z6126,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2615 113),(R Z7014 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3739,(R (R Z7660 u88 88) u104 104),Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32411 ok32411)
